# Performance report

- machine: Apple M1, 8 cores, 8 GiB, macOS 27.2
- engines: rust_native, rust_api, lean_api

| scenario | rust_native ms | rust_api ms | lean_api ms | lean/rust_api | lean vs baseline |
|---|---|---|---|---|---|
| layered_small | 0.483 | 0.582 | 0.280 | 0.48x | +0.0% |
| layered_medium | 3.442 | 3.913 | 2.042 | 0.52x | +0.0% |
| layered_large | 17.101 | 19.062 | 10.286 | 0.54x | +0.0% |
| layered_xlarge | 298.063 | 309.638 | 137.133 | 0.44x | +0.0% |
| force_medium | 3.205 | 3.436 | 1.540 | 0.45x | +0.0% |
| force_large | 13.742 | 15.343 | 6.775 | 0.44x | +0.0% |
| force_xlarge | 151.440 | 155.362 | 56.904 | 0.37x | +0.0% |
| stress_medium | 3.871 | 4.232 | 2.276 | 0.54x | +0.0% |
| stress_large | 16.265 | 17.102 | 9.535 | 0.56x | +0.0% |
| stress_xlarge | 186.072 | 191.279 | 94.369 | 0.49x | +0.0% |
| mrtree_medium | 0.225 | 0.462 | 0.217 | 0.47x | +0.0% |
| mrtree_large | 0.910 | 1.873 | 0.891 | 0.48x | +0.0% |
| mrtree_xlarge | 5.454 | 10.648 | 4.813 | 0.45x | +0.0% |
| radial_medium | 1.488 | 1.713 | 0.157 | 0.09x | +0.0% |
| radial_large | 3.248 | 4.335 | 0.933 | 0.22x | +0.0% |
| radial_xlarge | 14.054 | 19.489 | 11.293 | 0.58x | +0.0% |
| rectpacking_medium | 0.180 | 0.277 | 0.101 | 0.37x | +0.0% |
| rectpacking_large | 0.720 | 1.088 | 0.434 | 0.40x | +0.0% |
| rectpacking_xlarge | 5.318 | 7.324 | 2.761 | 0.38x | +0.0% |
| routing_polyline | 3.085 | 3.525 | 1.854 | 0.53x | +0.0% |
| routing_orthogonal | 3.332 | 3.897 | 2.068 | 0.53x | +0.0% |
| routing_splines | 3.951 | 4.612 | 2.372 | 0.51x | +0.0% |
| crossmin_layer_sweep | 3.356 | 4.006 | 2.037 | 0.51x | +0.0% |
| crossmin_none | 1.874 | 2.499 | 1.249 | 0.50x | +0.0% |
| hierarchy_flat | 1.707 | 1.982 | 1.129 | 0.57x | +0.0% |
| hierarchy_nested | 0.952 | 1.163 | 0.678 | 0.58x | +0.0% |

- geometric mean lean/rust_api: 0.44x over 26 scenarios
- regression gate (5%): pass
