# Linux experiments (AMD EPYC 9354)

Experiments of appendix `app:linux`, on the same 56 test systems as the Apple M4 Pro: the inputs are
byte-identical to those of [`../inputs/generate.py`](../inputs/generate.py). Results are in
[`../../results/linux/`](../../results/linux/README.md).

| File | Content |
| --- | --- |
| [`drivers/native_csg.cpp`](drivers/native_csg.cpp) | times our solver: loads a library of [`../../solver/linux/`](../../solver/linux/) with `dlopen`, reads the input, and times complete solves |
| [`drivers/native_qr.cpp`](drivers/native_qr.cpp) | the same for Householder QR (`xGEQRF`, `xORMQR`, `xTRTRS`) from a LAPACK library |
| [`lu_study/driver.cpp`](lu_study/driver.cpp) | default-baseline study: our solver, default AOCL QR and LU, and the specialized Frank solver ([`lu_study/structural.hpp`](lu_study/structural.hpp)) |
| [`summarize.py`](summarize.py) | computes the numbers quoted in the paper from `results/linux/` |

`python3 solver/linux/build.py` builds the solver libraries and the three drivers.

## Platform

Dual-socket AMD EPYC 9354 (2 × 32 cores, 128 logical CPUs, about 1.5 TiB), Ubuntu 22.04.5, Linux
kernel 5.15, GCC 11.4.0. The host was shared with other users and was not idle; the load during each
phase is recorded in `results/linux/provenance/CAMPAIGN_CONTEXT.json`.

Householder QR backends: Intel oneMKL 2026.2, AMD AOCL 5.3.2, SciPy OpenBLAS 0.3.30, system OpenBLAS
0.3.20 and OpenBLAS 0.3.34 built from source. Vendor libraries are not redistributed; the SHA-256 of
every library used is recorded with its configuration in `results/linux/data/qr/HISTORICAL_CANONICAL.json`.

## QR-timing study

- **Systems.** The 48 non-Frank systems (six families, four sizes, float32 and float64).
- **Configurations.** Our solver uses one build per precision and size (see
  [`../../solver/linux/README.md`](../../solver/linux/README.md)); each QR backend uses its own thread
  count, 4 to 32 threads. All are pinned to the cores of one socket and bound to its NUMA node. The
  configurations, including the CPU lists, are recorded in the data.
- **Timing.** A timed call is a complete solve with a reusable workspace. Each configuration is timed
  in two blocks of five calls, each after two warmups, and the median of the ten calls is reported.
  The whole study was run twice (primary and repeat). The paper's baseline is the fastest QR backend
  for each system and session.

## Default-baseline study

- **Systems.** All 56 systems.
- **Methods.** Our solver; AOCL 5.3.2 QR and LU with default settings (default thread placement); the
  specialized Frank solver with and without compensation.
- **Accuracy.** Exact forward errors, compared through reduced rational squared errors. A failed LU
  (nonzero `INFO` or non-finite output) is recorded as a failure, never as an error value.
- **Timing.** Our solver against AOCL default LU, primary and repeat sessions.

The phases ran in the order QR primary, default-baseline accuracy and primary timing, QR repeat,
default-baseline repeat timing.

## Driver usage

```
native_csg  <library> <n> <bits> <repeats> <threads> <input> <truth>          (output file in BENCH_OUTPUT)
native_qr   <library> <prefix> <n> <bits> <repeats> <threads> <input> <truth> (output file in BENCH_OUTPUT)
lu_driver   <raw input> <n> <bits> <method> <library> <output> <reps> <warmups> <threads> <panel> <flags>
```
