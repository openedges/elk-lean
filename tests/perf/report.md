# Performance report

- machine: Apple M1, 8 cores, 8 GiB, macOS 27.2
- engines: rust_native, rust_api, lean_api

| scenario | rust_native ms | rust_api ms | lean_api ms | lean/rust_api | lean vs baseline |
|---|---|---|---|---|---|
| layered_small | 0.483 | 0.582 | 0.376 | 0.65x | +0.0% |
| layered_medium | 3.442 | 3.913 | 2.644 | 0.68x | +0.0% |
| layered_large | 17.101 | 19.062 | 12.235 | 0.64x | +0.0% |
| layered_xlarge | 298.063 | 309.638 | 156.382 | 0.51x | +0.0% |
| force_medium | 3.205 | 3.436 | 1.759 | 0.51x | +0.0% |
| force_large | 13.742 | 15.343 | 7.644 | 0.50x | +0.0% |
| force_xlarge | 151.440 | 155.362 | 60.397 | 0.39x | +0.0% |
| stress_medium | 3.871 | 4.232 | 2.612 | 0.62x | +0.0% |
| stress_large | 16.265 | 17.102 | 10.567 | 0.62x | +0.0% |
| stress_xlarge | 186.072 | 191.279 | 100.982 | 0.53x | +0.0% |
| mrtree_medium | 0.225 | 0.462 | 0.265 | 0.58x | +0.0% |
| mrtree_large | 0.910 | 1.873 | 1.027 | 0.55x | +0.0% |
| mrtree_xlarge | 5.454 | 10.648 | 5.509 | 0.52x | +0.0% |
| radial_medium | 1.488 | 1.713 | 0.194 | 0.11x | +0.0% |
| radial_large | 3.248 | 4.335 | 1.077 | 0.25x | +0.0% |
| radial_xlarge | 14.054 | 19.489 | 12.084 | 0.62x | +0.0% |
| rectpacking_medium | 0.180 | 0.277 | 0.124 | 0.45x | +0.0% |
| rectpacking_large | 0.720 | 1.088 | 0.518 | 0.48x | +0.0% |
| rectpacking_xlarge | 5.318 | 7.324 | 3.027 | 0.41x | +0.0% |
| routing_polyline | 3.085 | 3.525 | 2.264 | 0.64x | +0.0% |
| routing_orthogonal | 3.332 | 3.897 | 2.495 | 0.64x | +0.0% |
| routing_splines | 3.951 | 4.612 | 2.778 | 0.60x | +0.0% |
| crossmin_layer_sweep | 3.356 | 4.006 | 2.502 | 0.62x | +0.0% |
| crossmin_none | 1.874 | 2.499 | 1.564 | 0.63x | +0.0% |
| hierarchy_flat | 1.707 | 1.982 | 1.418 | 0.72x | +0.0% |
| hierarchy_nested | 0.952 | 1.163 | 0.868 | 0.75x | +0.0% |

- geometric mean lean/rust_api: 0.52x over 26 scenarios
- regression gate (5%): pass
