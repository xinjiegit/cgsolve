# Linux compensated scaled-Givens without Haar

Fresh 48-case QR primary/repeat; no Frank general path, held-out population, or first-pass timing reuse.

## Fastest measured QR per case

|Session|Precision (bits)|Attempted pairs|Successful pairs|CSG faster|Time ties|CSG slower|A: arithmetic mean of paired ratios|G: geometric mean of paired ratios|
|---|---|---|---|---|---|---|---|---|
|primary|32|24|24|7|0|17|1.3718990408299931|1.265165505922895|
|primary|64|24|24|16|0|8|0.9796031586728902|0.9178240514230637|
|repeat|32|24|24|8|0|16|1.367820077167949|1.249210694079773|
|repeat|64|24|24|15|0|9|0.9960423108898733|0.9301949960083796|

## Default AOCL LU, non-Frank

|Session|Precision (bits)|Attempted pairs|Successful pairs|A: arithmetic mean of paired ratios|G: geometric mean of paired ratios|CSG accuracy wins|Error ties|CSG accuracy losses|Error pairs unavailable|
|---|---|---|---|---|---|---|---|---|---|
|primary|32|24|20|0.16449871130045612|0.11551204474160975|20|0|0|4|
|primary|64|24|20|2.4906293566211035|2.343101681343529|20|0|0|4|
|repeat|32|24|20|0.1632331116970331|0.11282727755088053|20|0|0|4|
|repeat|64|24|20|2.1036460300171775|2.0252707529926486|20|0|0|4|

Accuracy geometric means and valid denominators:

[
  {
    "attempted": 24,
    "valid": 20,
    "wins": 20,
    "ties": 0,
    "losses": 0,
    "unavailable": 4,
    "positive_error_ratio_pairs": 19,
    "geometric_mean_error_ratio": 0.09365181010956418
  },
  {
    "attempted": 24,
    "valid": 20,
    "wins": 20,
    "ties": 0,
    "losses": 0,
    "unavailable": 4,
    "positive_error_ratio_pairs": 16,
    "geometric_mean_error_ratio": 0.0490959028904659
  },
  {
    "attempted": 24,
    "valid": 20,
    "wins": 20,
    "ties": 0,
    "losses": 0,
    "unavailable": 4,
    "positive_error_ratio_pairs": 19,
    "geometric_mean_error_ratio": 0.09365181010956418
  },
  {
    "attempted": 24,
    "valid": 20,
    "wins": 20,
    "ties": 0,
    "losses": 0,
    "unavailable": 4,
    "positive_error_ratio_pairs": 16,
    "geometric_mean_error_ratio": 0.0490959028904659
  }
]

## Actual execution, load, identity checks, deviations

{
  "status": "COMPLETE_PRIVACY_REVIEWED",
  "schema": "linux-campaign-context-v1",
  "campaign_identity": {
    "timing_epoch": "linux_nohaar_paper_20261212_v1",
    "qr_analysis_sha256": "368a9d0ca9e5d79b28461dc9d27e287a31d7e7e0f41b178f892817b2cc346aab",
    "qr_cohort_sha256": "8ecdcfd8c2b862b7f937197d14adbd9cfc1659f9c162d85a7f975260ded95afe",
    "qr_execution_index_sha256": "b63a9e2dda9897684cb1ef5194790a63ecc9c2e4217c05655a1b7874a2de7f72"
  },
  "execution_order": {
    "observed_saved_invocation_ranges": [
      {
        "phase": "qr_primary",
        "start_ns": 11726362357229973,
        "end_ns": 11796870707750971
      },
      {
        "phase": "lu_accuracy",
        "start_ns": 11796998727352133,
        "end_ns": 11797275144127797
      },
      {
        "phase": "lu_primary",
        "start_ns": 11797275159870393,
        "end_ns": 11797899121675867
      },
      {
        "phase": "qr_repeat",
        "start_ns": 11797974032022971,
        "end_ns": 11821334885588526
      },
      {
        "phase": "lu_repeat",
        "start_ns": 11821407770526093,
        "end_ns": 11822033494363604
      },
      {
        "phase": "lu_compensation",
        "start_ns": 11822112745866187,
        "end_ns": 11822298456621029
      }
    ],
    "adjacent_range_checks": [
      {
        "first": "qr_primary",
        "second": "lu_accuracy",
        "saved_invocation_ranges_do_not_overlap": true
      },
      {
        "first": "lu_accuracy",
        "second": "lu_primary",
        "saved_invocation_ranges_do_not_overlap": true
      },
      {
        "first": "lu_primary",
        "second": "qr_repeat",
        "saved_invocation_ranges_do_not_overlap": true
      },
      {
        "first": "qr_repeat",
        "second": "lu_repeat",
        "saved_invocation_ranges_do_not_overlap": true
      },
      {
        "first": "lu_repeat",
        "second": "lu_compensation",
        "saved_invocation_ranges_do_not_overlap": true
      }
    ],
    "scope": "Saved aggregate invocation monotonic endpoints on this host; not native complete-solve timer values."
  },
  "load_ranges_by_session": {
    "lu_accuracy": {
      "expected_registered_jobs": 184,
      "recorded_load_jobs": 184,
      "absent_load_jobs": 0,
      "metrics": {
        "configured_cpu_busy_fraction": {
          "observed": 16,
          "unavailable": 168,
          "minimum": 0.0037593984962406013,
          "maximum": 0.10612244897959183
        },
        "configured_logical_cpu_count": {
          "observed": 368,
          "unavailable": 0,
          "minimum": 0,
          "maximum": 32
        },
        "host_busy_fraction": {
          "observed": 184,
          "unavailable": 0,
          "minimum": 0.10768437338834451,
          "maximum": 0.6848504645760743
        },
        "load_average_15min": {
          "observed": 368,
          "unavailable": 0,
          "minimum": 38.513671875,
          "maximum": 40.36279296875
        },
        "load_average_1min": {
          "observed": 368,
          "unavailable": 0,
          "minimum": 15.18505859375,
          "maximum": 52.91650390625
        },
        "load_average_5min": {
          "observed": 368,
          "unavailable": 0,
          "minimum": 30.5869140625,
          "maximum": 39.9521484375
        },
        "socket_0_busy_fraction": {
          "observed": 184,
          "unavailable": 0,
          "minimum": 0.07769720290069558,
          "maximum": 0.6721883173496077
        },
        "socket_1_busy_fraction": {
          "observed": 184,
          "unavailable": 0,
          "minimum": 0.10943025540275049,
          "maximum": 0.6992
        }
      },
      "completion_status_counts": {
        "0": 184
      },
      "method_counts": {
        "aocl_qr": 56,
        "mkl_qr": 56,
        "aocl_lu": 56,
        "structural": 8,
        "plain": 8
      },
      "inherited_parent_logical_affinity_size_counts": {
        "128": 184
      },
      "configured_thread_choices": {
        "4": 4,
        "16": 4,
        "32": 8
      },
      "invocation_monotonic_start_ns": 11796998727352133,
      "invocation_monotonic_end_ns": 11797275144127797
    },
    "lu_compensation": {
      "expected_registered_jobs": 160,
      "recorded_load_jobs": 160,
      "absent_load_jobs": 0,
      "metrics": {
        "configured_cpu_busy_fraction": {
          "observed": 120,
          "unavailable": 40,
          "minimum": 0.003286770747740345,
          "maximum": 0.3827930174563591
        },
        "configured_logical_cpu_count": {
          "observed": 320,
          "unavailable": 0,
          "minimum": 0,
          "maximum": 32
        },
        "host_busy_fraction": {
          "observed": 160,
          "unavailable": 0,
          "minimum": 0.12399540757749714,
          "maximum": 0.47226121623898026
        },
        "load_average_15min": {
          "observed": 320,
          "unavailable": 0,
          "minimum": 55.8056640625,
          "maximum": 61.3212890625
        },
        "load_average_1min": {
          "observed": 320,
          "unavailable": 0,
          "minimum": 23.68310546875,
          "maximum": 39.2734375
        },
        "load_average_5min": {
          "observed": 320,
          "unavailable": 0,
          "minimum": 47.11376953125,
          "maximum": 60.45361328125
        },
        "socket_0_busy_fraction": {
          "observed": 160,
          "unavailable": 0,
          "minimum": 0.10620949195065858,
          "maximum": 0.6414325308407152
        },
        "socket_1_busy_fraction": {
          "observed": 160,
          "unavailable": 0,
          "minimum": 0.125,
          "maximum": 0.6376447876447876
        }
      },
      "completion_status_counts": {
        "0": 160
      },
      "method_counts": {
        "structural": 40,
        "plain": 40,
        "csg": 40,
        "aocl_qr": 40
      },
      "inherited_parent_logical_affinity_size_counts": {
        "128": 160
      },
      "configured_thread_choices": {
        "4": 30,
        "16": 30,
        "32": 60
      },
      "invocation_monotonic_start_ns": 11822112745866187,
      "invocation_monotonic_end_ns": 11822298456621029
    },
    "lu_primary": {
      "expected_registered_jobs": 224,
      "recorded_load_jobs": 224,
      "absent_load_jobs": 0,
      "metrics": {
        "configured_cpu_busy_fraction": {
          "observed": 112,
          "unavailable": 112,
          "minimum": 0.007017543859649123,
          "maximum": 0.6950025432349949
        },
        "configured_logical_cpu_count": {
          "observed": 448,
          "unavailable": 0,
          "minimum": 0,
          "maximum": 32
        },
        "host_busy_fraction": {
          "observed": 224,
          "unavailable": 0,
          "minimum": 0.10752207443835923,
          "maximum": 0.8447210696173352
        },
        "load_average_15min": {
          "observed": 448,
          "unavailable": 0,
          "minimum": 40.36279296875,
          "maximum": 54.67822265625
        },
        "load_average_1min": {
          "observed": 448,
          "unavailable": 0,
          "minimum": 44.07421875,
          "maximum": 92.8154296875
        },
        "load_average_5min": {
          "observed": 448,
          "unavailable": 0,
          "minimum": 39.9521484375,
          "maximum": 69.9892578125
        },
        "socket_0_busy_fraction": {
          "observed": 224,
          "unavailable": 0,
          "minimum": 0.05300970873786408,
          "maximum": 0.8457179007301578
        },
        "socket_1_busy_fraction": {
          "observed": 224,
          "unavailable": 0,
          "minimum": 0.11613626970537876,
          "maximum": 0.848730246088529
        }
      },
      "completion_status_counts": {
        "0": 224
      },
      "method_counts": {
        "aocl_lu": 112,
        "csg": 96,
        "structural": 16
      },
      "inherited_parent_logical_affinity_size_counts": {
        "128": 224
      },
      "configured_thread_choices": {
        "4": 28,
        "16": 28,
        "32": 56
      },
      "invocation_monotonic_start_ns": 11797275159870393,
      "invocation_monotonic_end_ns": 11797899121675867
    },
    "lu_repeat": {
      "expected_registered_jobs": 224,
      "recorded_load_jobs": 224,
      "absent_load_jobs": 0,
      "metrics": {
        "configured_cpu_busy_fraction": {
          "observed": 112,
          "unavailable": 112,
          "minimum": 0.007352941176470588,
          "maximum": 0.726493848857645
        },
        "configured_logical_cpu_count": {
          "observed": 448,
          "unavailable": 0,
          "minimum": 0,
          "maximum": 32
        },
        "host_busy_fraction": {
          "observed": 224,
          "unavailable": 0,
          "minimum": 0.11395767286436466,
          "maximum": 0.8573517273906379
        },
        "load_average_15min": {
          "observed": 448,
          "unavailable": 0,
          "minimum": 51.92626953125,
          "maximum": 65.86474609375
        },
        "load_average_1min": {
          "observed": 448,
          "unavailable": 0,
          "minimum": 25.4814453125,
          "maximum": 95.9033203125
        },
        "load_average_5min": {
          "observed": 448,
          "unavailable": 0,
          "minimum": 45.70654296875,
          "maximum": 76.41357421875
        },
        "socket_0_busy_fraction": {
          "observed": 224,
          "unavailable": 0,
          "minimum": 0.08839423571796191,
          "maximum": 0.8519881137682185
        },
        "socket_1_busy_fraction": {
          "observed": 224,
          "unavailable": 0,
          "minimum": 0.1120595316261764,
          "maximum": 0.8750552071371787
        }
      },
      "completion_status_counts": {
        "0": 224
      },
      "method_counts": {
        "aocl_lu": 112,
        "csg": 96,
        "structural": 16
      },
      "inherited_parent_logical_affinity_size_counts": {
        "128": 224
      },
      "configured_thread_choices": {
        "4": 28,
        "16": 28,
        "32": 56
      },
      "invocation_monotonic_start_ns": 11821407770526093,
      "invocation_monotonic_end_ns": 11822033494363604
    },
    "qr_primary": {
      "expected_registered_jobs": 1344,
      "recorded_load_jobs": 1344,
      "absent_load_jobs": 0,
      "metrics": {
        "configured_cpu_busy_fraction": {
          "observed": 1344,
          "unavailable": 0,
          "minimum": 0.35294117647058826,
          "maximum": 0.9958888474167357
        },
        "configured_logical_cpu_count": {
          "observed": 2688,
          "unavailable": 0,
          "minimum": 4,
          "maximum": 32
        },
        "load_average_15min": {
          "observed": 2688,
          "unavailable": 0,
          "minimum": 16.0615234375,
          "maximum": 45.03662109375
        },
        "load_average_1min": {
          "observed": 2688,
          "unavailable": 0,
          "minimum": 15.42529296875,
          "maximum": 56.11572265625
        },
        "load_average_5min": {
          "observed": 2688,
          "unavailable": 0,
          "minimum": 16.49755859375,
          "maximum": 47.28515625
        },
        "socket_logical_cpu_busy_fraction": {
          "observed": 1344,
          "unavailable": 0,
          "minimum": 0.12871287128712872,
          "maximum": 0.7136906396136483
        }
      },
      "completion_status_counts": {
        "COMPLETE_CHILD_INVOCATION": 1344
      },
      "method_counts": {
        "candidate:CSG__staged_898d305a81591c8ff59f__placement_M": 24,
        "baseline:CSG__staged_8e237d87852c3842d5b8__placement_M": 24,
        "QR:QR__staged_23d714c56e32f72e313f__placement_M": 24,
        "QR:QR__staged_addc94a9c7587903d7b6__placement_M": 72,
        "QR:QR__staged_c596325f36277d1fda2f__placement_M": 24,
        "QR:QR__staged_c5a3b7051bf46d4d2bcb__placement_M": 48,
        "QR:QR__staged_d08e9a33ac7a1df4e9c4__placement_M": 24,
        "QR:QR__staged_51acf9cd701add08d752__placement_M": 24,
        "QR:QR__staged_53126d7c04e32561116c__placement_M": 24,
        "QR:QR__staged_7e88a4d8433cf05cb431__placement_M": 48,
        "candidate:CSG__staged_6c81a3a4401f73965c51__placement_M": 24,
        "baseline:CSG__staged_915613d3689a70c54817__placement_M": 24,
        "baseline:CSG__staged_29f6b63ffe6f30d2b04f__placement_M": 24,
        "QR:QR__staged_1699a2795fa166f05795__placement_M": 24,
        "QR:QR__staged_1df625c044e073c68de6__placement_M": 24,
        "QR:QR__staged_5776179aac92dd51adfd__placement_M": 48,
        "QR:QR__staged_bebd2fc28a2a51f34d39__placement_M": 96,
        "candidate:CSG__staged_12faaead765f9fed9a1d__placement_M": 24,
        "QR:QR__staged_c017958d33249f902877__placement_M": 24,
        "candidate:CSG__staged_035574414b1ca314053a__placement_M": 24,
        "baseline:CSG__staged_84dcd1799dbdaa432799__placement_M": 24,
        "QR:QR__staged_64c2276e7a87589230b0__placement_M": 24,
        "QR:QR__staged_92bbd316f8bc1f637a6f__placement_M": 24,
        "QR:QR__staged_9f7e70bfaeb62865e17d__placement_M": 72,
        "QR:QR__staged_91c186dd578d17911b9a__placement_M": 24,
        "QR:QR__staged_ca7383e82dc49a2c335d__placement_M": 48,
        "candidate:CSG__staged_d4cdf143324d81cb3bac__placement_M": 48,
        "baseline:CSG__staged_ee2129c67fee8d7dffca__placement_M": 48,
        "QR:QR__staged_5ad3ac8d1b3ad6e7a006__placement_M": 24,
        "QR:QR__staged_4efd2c0230ab8d94c81c__placement_M": 24,
        "QR:QR__staged_57890dc67120096586ec__placement_M": 24,
        "candidate:CSG__staged_329ea3af2059e9066149__placement_M": 48,
        "baseline:CSG__staged_4b1ac327d8a59249041f__placement_M": 48,
        "QR:QR__staged_22eebb4562aed5ddc93e__placement_M": 24,
        "QR:QR__staged_05258c9efd964b1bda7c__placement_M": 24,
        "QR:QR__staged_4b2fbd4f2e2f089b0fdb__placement_M": 24,
        "QR:QR__staged_e8ba120fb7329567f9c5__placement_M": 24,
        "QR:QR__staged_f184f10932b1f0caefed__placement_M": 24,
        "QR:QR__staged_f197850711ebfc6f70d0__placement_M": 24,
        "QR:QR__staged_6a127a7dec6c86e3cb27__placement_M": 24,
        "QR:QR__staged_b7e91a9b3545f32fc2f0__placement_M": 24
      },
      "inherited_parent_logical_affinity_size_counts": {},
      "configured_thread_choices": {
        "4": 432,
        "8": 72,
        "16": 144,
        "12": 72,
        "32": 504,
        "24": 120
      },
      "invocation_monotonic_start_ns": 11726362357229973,
      "invocation_monotonic_end_ns": 11796870707750971
    },
    "qr_primary_retained_nonselected_attempts": {
      "expected_registered_jobs": 14,
      "recorded_load_jobs": 7,
      "absent_load_jobs": 7,
      "metrics": {
        "configured_cpu_busy_fraction": {
          "observed": 7,
          "unavailable": 0,
          "minimum": 0.6605605732943222,
          "maximum": 0.9789284965001621
        },
        "configured_logical_cpu_count": {
          "observed": 14,
          "unavailable": 0,
          "minimum": 24,
          "maximum": 32
        },
        "load_average_15min": {
          "observed": 14,
          "unavailable": 0,
          "minimum": 43.595703125,
          "maximum": 44.33203125
        },
        "load_average_1min": {
          "observed": 14,
          "unavailable": 0,
          "minimum": 43.02294921875,
          "maximum": 49.91015625
        },
        "load_average_5min": {
          "observed": 14,
          "unavailable": 0,
          "minimum": 45.091796875,
          "maximum": 46.81591796875
        },
        "socket_logical_cpu_busy_fraction": {
          "observed": 7,
          "unavailable": 0,
          "minimum": 0.4020496835741948,
          "maximum": 0.6019119882656108
        }
      },
      "completion_status_counts": {
        "COMPLETE_CHILD_INVOCATION": 7
      },
      "method_counts": {
        "QR:QR__staged_f184f10932b1f0caefed__placement_M": 1,
        "QR:QR__staged_f197850711ebfc6f70d0__placement_M": 1,
        "candidate:CSG__staged_329ea3af2059e9066149__placement_M": 1,
        "baseline:CSG__staged_4b1ac327d8a59249041f__placement_M": 1,
        "QR:QR__staged_6a127a7dec6c86e3cb27__placement_M": 1,
        "QR:QR__staged_b7e91a9b3545f32fc2f0__placement_M": 1,
        "QR:QR__staged_e8ba120fb7329567f9c5__placement_M": 1
      },
      "inherited_parent_logical_affinity_size_counts": {},
      "configured_thread_choices": {
        "24": 2,
        "32": 5
      },
      "invocation_monotonic_start_ns": 11738046236471079,
      "invocation_monotonic_end_ns": 11738326999983458
    },
    "qr_repeat": {
      "expected_registered_jobs": 1344,
      "recorded_load_jobs": 1344,
      "absent_load_jobs": 0,
      "metrics": {
        "configured_cpu_busy_fraction": {
          "observed": 1344,
          "unavailable": 0,
          "minimum": 0.36363636363636365,
          "maximum": 0.9936320897718585
        },
        "configured_logical_cpu_count": {
          "observed": 2688,
          "unavailable": 0,
          "minimum": 4,
          "maximum": 32
        },
        "load_average_15min": {
          "observed": 2688,
          "unavailable": 0,
          "minimum": 39.21875,
          "maximum": 59.5966796875
        },
        "load_average_1min": {
          "observed": 2688,
          "unavailable": 0,
          "minimum": 19.5,
          "maximum": 136.91650390625
        },
        "load_average_5min": {
          "observed": 2688,
          "unavailable": 0,
          "minimum": 34.45947265625,
          "maximum": 82.79345703125
        },
        "socket_logical_cpu_busy_fraction": {
          "observed": 1344,
          "unavailable": 0,
          "minimum": 0.11710526315789474,
          "maximum": 0.6782568452744212
        }
      },
      "completion_status_counts": {
        "COMPLETE_CHILD_INVOCATION": 1344
      },
      "method_counts": {
        "QR:QR__staged_f197850711ebfc6f70d0__placement_M": 24,
        "candidate:CSG__staged_329ea3af2059e9066149__placement_M": 48,
        "baseline:CSG__staged_4b1ac327d8a59249041f__placement_M": 48,
        "QR:QR__staged_6a127a7dec6c86e3cb27__placement_M": 24,
        "QR:QR__staged_b7e91a9b3545f32fc2f0__placement_M": 24,
        "QR:QR__staged_e8ba120fb7329567f9c5__placement_M": 24,
        "QR:QR__staged_f184f10932b1f0caefed__placement_M": 24,
        "QR:QR__staged_ca7383e82dc49a2c335d__placement_M": 48,
        "candidate:CSG__staged_d4cdf143324d81cb3bac__placement_M": 48,
        "baseline:CSG__staged_ee2129c67fee8d7dffca__placement_M": 48,
        "QR:QR__staged_05258c9efd964b1bda7c__placement_M": 24,
        "QR:QR__staged_4b2fbd4f2e2f089b0fdb__placement_M": 24,
        "QR:QR__staged_9f7e70bfaeb62865e17d__placement_M": 72,
        "QR:QR__staged_bebd2fc28a2a51f34d39__placement_M": 96,
        "QR:QR__staged_57890dc67120096586ec__placement_M": 24,
        "QR:QR__staged_22eebb4562aed5ddc93e__placement_M": 24,
        "QR:QR__staged_4efd2c0230ab8d94c81c__placement_M": 24,
        "QR:QR__staged_5776179aac92dd51adfd__placement_M": 48,
        "QR:QR__staged_5ad3ac8d1b3ad6e7a006__placement_M": 24,
        "QR:QR__staged_91c186dd578d17911b9a__placement_M": 24,
        "QR:QR__staged_c017958d33249f902877__placement_M": 24,
        "candidate:CSG__staged_035574414b1ca314053a__placement_M": 24,
        "baseline:CSG__staged_84dcd1799dbdaa432799__placement_M": 24,
        "QR:QR__staged_64c2276e7a87589230b0__placement_M": 24,
        "QR:QR__staged_92bbd316f8bc1f637a6f__placement_M": 24,
        "QR:QR__staged_addc94a9c7587903d7b6__placement_M": 72,
        "baseline:CSG__staged_29f6b63ffe6f30d2b04f__placement_M": 24,
        "QR:QR__staged_1699a2795fa166f05795__placement_M": 24,
        "QR:QR__staged_1df625c044e073c68de6__placement_M": 24,
        "QR:QR__staged_7e88a4d8433cf05cb431__placement_M": 48,
        "candidate:CSG__staged_12faaead765f9fed9a1d__placement_M": 24,
        "QR:QR__staged_53126d7c04e32561116c__placement_M": 24,
        "QR:QR__staged_c5a3b7051bf46d4d2bcb__placement_M": 48,
        "candidate:CSG__staged_6c81a3a4401f73965c51__placement_M": 24,
        "baseline:CSG__staged_915613d3689a70c54817__placement_M": 24,
        "QR:QR__staged_51acf9cd701add08d752__placement_M": 24,
        "QR:QR__staged_d08e9a33ac7a1df4e9c4__placement_M": 24,
        "candidate:CSG__staged_898d305a81591c8ff59f__placement_M": 24,
        "baseline:CSG__staged_8e237d87852c3842d5b8__placement_M": 24,
        "QR:QR__staged_23d714c56e32f72e313f__placement_M": 24,
        "QR:QR__staged_c596325f36277d1fda2f__placement_M": 24
      },
      "inherited_parent_logical_affinity_size_counts": {},
      "configured_thread_choices": {
        "32": 504,
        "24": 120,
        "16": 144,
        "12": 72,
        "4": 432,
        "8": 72
      },
      "invocation_monotonic_start_ns": 11797974032022971,
      "invocation_monotonic_end_ns": 11821334885588526
    }
  },
  "deviations": [
    "Prospectively excluded every Frank QR job and skipped heldout experiments; LU retained its historical Frank policy.",
    "QR uses the unchanged selected policies with a symmetric 32-physical-core resource ceiling. Default AOCL/MKL LU-study calls inherit the recorded 128-logical-CPU parent affinity; their library-default placement/thread policy is distinct from the QR comparison.",
    "Shared-host load and frequency/thermal behavior were observed; no idle-host admission or fixed CPU-frequency lock is claimed.",
    "Storage reserve interruption retained the failed whole-batch attempt and restarted the entire batch in a new attempt namespace. Selection uses earliest complete coverage, never numerical quality. The 40GiB temporary-space floor was unchanged.",
    "Fresh Linux build used the unchanged numerical sources and command options with the current compiler revision; archived binary equality was not asserted. Sixteen native/header/build source pins were checked before and after compilation.",
    "The current system OpenMP runtime identity was separately attested after the build; it was not claimed observed during compilation. Exact five-vendor and input identities were preserved.",
    "Source-only paper-scope, metadata, load-recording and lifecycle-controller adaptations were reviewed. The lexical analysis-environment Python launch correction preserved the intended interpreter prefix.",
    "Privacy projection occurs after measurements: exact reviewed nonsecret code declarations and nullable retry-provenance file references are classified explicitly. Scientific numeric/status literals and recorded SHA values in the report inputs are preserved. The separate full raw export still requires complete solution-byte and coverage verification; original numerical code, measured settings and archived receipts remain unchanged.",
    "The default AOCL LU timing comparison uses its original library-default thread and placement settings. It is distinct from the symmetric 32-physical-core QR comparison; MKL QR appears in the LU accuracy study, not as an MKL LU timing baseline."
  ],
  "identity_checks": {
    "fresh_build_receipt_sha256": "7f2ae8cb9b9640fd792a9c8db92d5d98626451bed5270e9260d87f071d069705",
    "fresh_runtime_attestation_sha256": "b32d6e7dfba8d66505215f223cb530ef820c7de059f347d4a95015ab85d8ee14",
    "runtime_observed_at_compile": false,
    "materialization_receipt_sha256": "4850d3dcd2ae38e71f0fb2ae9adeef7594d62155f39f6621c2007fda3bbfca41",
    "sixteen_source_freeze": "Recorded by successful fresh-build receipt; not independently rehashed here.",
    "native_code_and_vendor_input_scope": "Source/options-preserving current build and separately recorded runtime environment; no algorithm or compiler-option change claimed.",
    "closure_counts": {
      "qr_selected_batches": 128,
      "qr_selected_jobs": 2688,
      "qr_selected_calls": 18816,
      "lu_native_jobs": 632,
      "lu_native_calls": 3504,
      "auxiliary_jobs": 160,
      "auxiliary_calls": 320
    },
    "retained_nonselected_qr_attempts": [
      {
        "attempt_name": "s0_b0030_a000001",
        "logical_phase": "percore_M_primary",
        "classification": "CLOSED_FAILED_OR_INCOMPLETE_RETRY_WHOLE_ONLY",
        "complete_coverage": false
      }
    ],
    "load_metadata_input_manifest_sha256": "435f10053a5c46913d224f2812110d5d6f297dd2f28808fed6092c5f2bb39c1d",
    "accuracy_output_identity": {
      "native_jobs": 184,
      "native_calls": 368,
      "selected_csg_cases": 48,
      "all_reference_hashes_matched": true,
      "default_AOCL_LU_numerical_failure_cases_preserved": 8,
      "identity_pass_is_not_all_solves_success": true
    },
    "original_measurements": {
      "original_LU_regular_files": 9474,
      "all_bytes_and_stat_unchanged_after_separate_copy_analysis": true,
      "original_recheck_sha256": "ad4a96b056d21d19d415d1b4ed6d8e469198cbd443888a148a622c94ebdcb2bd"
    }
  },
  "observation_scope": "Ranges span complete saved child invocations including startup, warmups and diagnostics. Busy fractions are aggregate CPU counter deltas, not utilization of an individual solve. No matrix/vector or solve-time/error value was used.",
  "original_and_public_identities": {
    "original_qr_analysis_sha256": "3e05bd5ec9abba03e4db4ff9e752bb410d40cddb88b5aedaba3599d1d67a4385",
    "public_qr_analysis_sha256": "368a9d0ca9e5d79b28461dc9d27e287a31d7e7e0f41b178f892817b2cc346aab",
    "report_input_projection_index_sha256": "d1048ef0defa9a6e31483c99b4505731d46ce53591822761b11585cb4bcce27b",
    "projection_scope": "Three complete analysis JSON files for full reported case populations, not the separate complete raw corpus.",
    "source_context_draft_sha256": "1d2e04392a6518b1bba6a26aad8d58ec292124a0e56d2ca743e1394d783e93c2",
    "source_context_review_sha256": "37342a3e4e6bb8c2ba2eda32759836c9566e8e89a9202d1f5baba8bd91c99767",
    "source_canonical_qualification_flags": "Preserved unchanged; the independent postrun assessment supports scoped descriptive comparisons with documented repeat variability, not global publication/record certification."
  },
  "postrun_assessment": {
    "original_assessment_sha256": "1940d5940d0fae39f47ae75c661362039d6ec4d88ecfdacf1ec0f4f0ad8ee006",
    "descriptive_scope": "All primary/repeat and cross-block pairs retained. CSG geometric-mean repeat/primary ratio rounds to 0.9995; fastest-QR reusable speed outcomes agree on 46/48 cases. SciPy variability is large and retained; its cause is unknown.",
    "no_uniform_superiority_or_global_fastest_claim": true,
    "retrospective_QR_envelope_not_deployable_backend_policy": true
  },
  "provenance_note": "Full native/auxiliary calls and reductions are complete. The report-input projection is self-consistent and separate from the full raw-data package. Original and public transport hashes are distinct."
}
