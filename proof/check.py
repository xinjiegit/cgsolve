#!/usr/bin/env python3
"""Check only Lean sources; never invokes the C++ solver or numerical experiments.

Pass --mathlib PATH to reuse a built checkout at the pinned revision read-only.
Otherwise use this package's Lake-installed mathlib. Custom objects are rebuilt.
"""
import argparse
import hashlib
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parent
REV = "71a80585ee495fc24472fd0eaffc89d94e4fd8d6"
MODULES = ['TheoremTarget', 'GeneralTarget', 'BinaryRounding', 'GridArithmetic', 'RoundingSpecification', 'ConcreteSolver', 'ExecutionFacts', 'ScalarProof', 'ErrorFreeTransforms', 'KernelBounds', 'QuotientBound', 'StateInvariants', 'Triangularity', 'HaarStructure', 'NormFacts', 'CommonMap', 'GateFacts', 'PhysicalMap', 'LocalDefects', 'VectorBounds', 'DeferredRHS', 'HaarWeights', 'HaarLocal', 'PairEmbedding', 'DisjointPairs', 'RowPairs', 'HaarLevel', 'HaarSeed', 'HaarSchedule', 'HaarPrefixBounds', 'CommonTransport', 'HaarMatrixTransport', 'RhsTransport', 'EliminationLocality', 'EliminationSchedule', 'LayerGrouping', 'PairNorms', 'EliminationLayer', 'LayerRhsGrowth', 'LayerMatrices', 'LayerRhsTransport', 'RhsAllowance', 'PreparationGeometry', 'PhysicalCharges', 'ColumnTransitions', 'RankedZeros', 'LayerColumns', 'ColumnLifetimes', 'MatrixTransport', 'MatrixAllowance', 'MatrixCompletion', 'ScalarBudgets', 'ScalarDomains', 'RhsEnvelope', 'ScalarClosure', 'SubstitutionTrace', 'SubstitutionAccumulation', 'SubstitutionResidual', 'SubstitutionPerturbation', 'FullPerturbation', 'GeneralForward', 'OpenObligations', 'Audit']

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--mathlib", type=Path, default=ROOT / ".lake/packages/mathlib")
    parser.add_argument("modules", nargs="*")
    args = parser.parse_args()
    mathlib = args.mathlib.resolve()
    actual_rev = subprocess.check_output(["git", "-C", str(mathlib), "rev-parse", "HEAD"], text=True).strip()
    if actual_rev != REV:
        raise SystemExit(f"mathlib revision mismatch: {actual_rev}")
    if subprocess.run(["git", "-C", str(mathlib), "diff", "--quiet", "HEAD", "--"]).returncode:
        raise SystemExit("mathlib has tracked changes; use a clean pinned checkout")
    toolchain = (ROOT / "lean-toolchain").read_text().strip()
    if (mathlib / "lean-toolchain").read_text().strip() != toolchain:
        raise SystemExit("mathlib toolchain mismatch")
    manifest = json.loads((mathlib / "lake-manifest.json").read_text())
    paths = [mathlib / ".lake/build/lib/lean"]
    pins = {"mathlib": REV}
    for package in manifest["packages"]:
        name = package["name"]
        candidates = [mathlib / ".lake/packages" / name, mathlib.parent / name]
        dep = next((p for p in candidates if p.exists()), None)
        if dep is None:
            raise SystemExit(f"Missing dependency {name}")
        rev = subprocess.check_output(["git", "-C", str(dep), "rev-parse", "HEAD"], text=True).strip()
        if rev != package["rev"]:
            raise SystemExit(f"Dependency {name} revision mismatch: {rev}")
        if subprocess.run(["git", "-C", str(dep), "diff", "--quiet", "HEAD", "--"]).returncode:
            raise SystemExit(f"Dependency {name} has tracked changes")
        pins[name] = rev
        paths.append(dep / ".lake/build/lib/lean")
    out = ROOT / "build"
    out.mkdir(exist_ok=True)
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join(map(str, [out, *paths]))
    lean = ["lean", "+" + toolchain]
    version = subprocess.check_output(lean + ["--version"], cwd=ROOT, text=True)
    records = []
    modules = args.modules or MODULES
    for module in modules:
        source = ROOT / (module + ".lean")
        for old in out.glob(module + ".olean*"):
            old.unlink()
        cmd = lean + ["--trust=0", "-DwarningAsError=true", "-j1", "-o", str(out / (module + ".olean")), str(source)]
        result = subprocess.run(cmd, cwd=ROOT, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
        (out / (module + ".log")).write_text(result.stdout)
        print(f"{module}: exit {result.returncode}", flush=True)
        if module == "Audit" and result.returncode == 0:
            print("\n".join(line for line in result.stdout.splitlines()
                            if not line.startswith("AUDIT ") or line.startswith("AUDIT PASSED")), flush=True)
        elif result.stdout:
            print(result.stdout, flush=True)
        objects = {p.name: hashlib.sha256(p.read_bytes()).hexdigest()
                   for p in out.glob(module + ".olean*")} if result.returncode == 0 else {}
        records.append({"module": module, "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
                        "command": cmd, "exit_code": result.returncode, "objects_sha256": objects,
                        "log_sha256": hashlib.sha256(result.stdout.encode()).hexdigest()})
        if result.returncode:
            break
    receipt = {"lean": version.strip(), "pins": pins, "mathlib_path": str(mathlib),
               "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
               "external_tracked_sources_clean": True,
               "checks": records, "complete_build": modules == MODULES and len(records) == len(MODULES)
               and all(r["exit_code"] == 0 for r in records),
               "matrix_endpoint_proved": modules == MODULES and len(records) == len(MODULES)
               and all(r["exit_code"] == 0 for r in records),
               "cpp_or_numerical_runs": False}
    (out / "receipt.json").write_text(json.dumps(receipt, indent=2) + "\n")
    raise SystemExit(0 if records and all(r["exit_code"] == 0 for r in records) else 1)

if __name__ == "__main__":
    main()
