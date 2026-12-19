#!/usr/bin/env python3
"""Replay the recorded GCC builds of the measured Linux libraries and drivers.

Libraries: one shared object per entry of builds.json, written to <out>/<study>/<recipe>.so.
Drivers: native_csg and native_qr (QR-timing study) and the LU-study driver, written to <out>/.
The recorded builds used /usr/bin/x86_64-linux-gnu-g++-11 (GCC 11.4.0, Ubuntu 22.04.5) on an
AMD EPYC 9354; -march=native makes the code generation host-dependent.

Usage: python3 solver/linux/build.py [--out DIR] [--cxx g++-11] [--dry-run]
"""
import argparse, json, shlex, subprocess
from pathlib import Path

HERE = Path(__file__).resolve().parent
REPO = HERE.parents[1]
DRIVER_FLAGS = ['-std=c++20', '-O3', '-march=native', '-ffp-contract=off', '-fno-fast-math', '-pthread']

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('--out', default=str(REPO / 'build' / 'linux'))
    ap.add_argument('--cxx', default='g++-11')
    ap.add_argument('--dry-run', action='store_true', help='print the commands without running them')
    a = ap.parse_args()
    out = Path(a.out)
    cmds = []
    for b in json.loads((HERE / 'builds.json').read_text())['builds']:
        cmds.append([a.cxx, *b['options'], str(HERE / b['source']), '-o', str(out / b['study'] / f"{b['recipe']}.so")])
    drivers = REPO / 'experiments' / 'linux'
    for name in ('native_csg', 'native_qr'):
        cmds.append([a.cxx, *DRIVER_FLAGS, str(drivers / 'drivers' / f'{name}.cpp'), '-ldl', '-o', str(out / name)])
    cmds.append([a.cxx, *DRIVER_FLAGS, str(drivers / 'lu_study' / 'driver.cpp'), '-ldl', '-o', str(out / 'lu_driver')])
    for c in cmds:
        print(shlex.join(c))
        if not a.dry_run:
            Path(c[-1]).parent.mkdir(parents=True, exist_ok=True)
            subprocess.run(c, check=True)

if __name__ == '__main__':
    main()
