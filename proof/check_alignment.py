#!/usr/bin/env python3
"""Run unchanged original proof checker, then every additive alignment module.

No numerical/native code, dependency update or network call is performed here.
The original check.py validates the pinned Mathlib/dependency revisions and uses
--trust=0, warningAsError and one Lean worker for each compiler invocation.
"""
import argparse
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
ADDITIONS = ["OriginalBackward", "ManuscriptSign", "ManuscriptScalar",
             "AlignmentNonvacuity", "OrderedBlocked", "FirstOrder", "AlignmentAudit"]


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, default=ROOT / ".lake/packages/mathlib")
    parser.add_argument("--evidence-dir", type=Path, default=ROOT / "build/alignment-check")
    args = parser.parse_args()
    output = args.evidence_dir.resolve()
    output.mkdir(parents=True, exist_ok=False)
    mathlib = args.mathlib.resolve()
    before = {p.name: sha(p) for p in ROOT.glob("*.lean")}
    before["check.py"] = sha(ROOT / "check.py")
    command = [sys.executable, str(ROOT / "check.py"), "--mathlib", str(mathlib)]
    with (output / "original.log").open("w") as log:
        original = subprocess.run(command, cwd=ROOT, text=True, stdout=log,
                                  stderr=subprocess.STDOUT)
    if original.returncode:
        raise SystemExit("Original checker failed; inspect " + str(output / "original.log"))
    receipt = ROOT / "build/receipt.json"
    base = json.loads(receipt.read_text())
    if not base["complete_build"] or len(base["checks"]) != 63:
        raise SystemExit("Original full 63-module result is incomplete")
    shutil.copy2(receipt, output / "original_receipt.json")
    extra_command = command + ADDITIONS
    with (output / "alignment.log").open("w") as log:
        extra = subprocess.run(extra_command, cwd=ROOT, text=True, stdout=log,
                               stderr=subprocess.STDOUT)
    if extra.returncode:
        raise SystemExit("Alignment checker failed; inspect " + str(output / "alignment.log"))
    new = json.loads(receipt.read_text())
    if [r["module"] for r in new["checks"]] != ADDITIONS or any(r["exit_code"] for r in new["checks"]):
        raise SystemExit("Alignment module coverage is incomplete")
    shutil.copy2(receipt, output / "alignment_receipt.json")
    after = {p.name: sha(p) for p in ROOT.glob("*.lean")}
    after["check.py"] = sha(ROOT / "check.py")
    if before != after:
        raise SystemExit("Proof sources changed during the checks; preserve this attempt")
    result = {"status": "PASS_ORIGINAL_AND_ALIGNMENT_CHECKS", "old_modules": 63,
              "new_modules": len(ADDITIONS), "commands": [command, extra_command],
              "source_sha256": before, "old_checker_unchanged_during_run": True,
              "checker_sha256": sha(__file__), "mathlib": str(mathlib),
              "source_bootstrap": False, "cpp_or_numerical_runs": False}
    (output / "COMPLETE.json").write_text(json.dumps(result, indent=2) + "\n")
    print(json.dumps({"status": result["status"], "modules": 63 + len(ADDITIONS),
                      "evidence": str(output)}))


if __name__ == "__main__":
    main()
