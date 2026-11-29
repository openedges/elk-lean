# Performance report

- machine: Apple M1, 8 cores, 8 GiB, macOS 27.2
- engines: rust_native, rust_api, lean_api

| scenario | rust_native ms | rust_api ms | lean_api ms | lean/rust_api | lean vs baseline |
|---|---|---|---|---|---|
| layered_small | 0.507 | 0.611 | 0.281 | 0.46x | -7.8% |
| layered_medium | 3.321 | 4.117 | 1.917 | 0.47x | -30.5% |
| layered_large | 16.051 | 23.480 | 9.590 | 0.41x | -33.6% |
| layered_xlarge | 267.571 | 288.386 | 127.487 | 0.44x | -47.5% |
| force_medium | 2.985 | 3.367 | 1.497 | 0.44x | -43.3% |
| force_large | 13.026 | 14.566 | 6.394 | 0.44x | -42.1% |
| force_xlarge | 143.823 | 151.836 | 56.011 | 0.37x | -54.4% |
| stress_medium | 3.628 | 4.013 | 2.251 | 0.56x | -38.8% |
| stress_large | 16.935 | 16.945 | 10.047 | 0.59x | -33.2% |
| stress_xlarge | 176.519 | 180.518 | 94.929 | 0.53x | -48.1% |
| mrtree_medium | 0.230 | 0.455 | 0.224 | 0.49x | -6.2% |
| mrtree_large | 0.874 | 1.784 | 0.855 | 0.48x | -12.7% |
| mrtree_xlarge | 5.119 | 9.480 | 4.678 | 0.49x | -8.3% |
| radial_medium | 1.404 | 1.637 | 0.152 | 0.09x | -17.5% |
| radial_large | 3.126 | 3.961 | 0.896 | 0.23x | -12.1% |
| radial_xlarge | 13.098 | 18.019 | 10.741 | 0.60x | -5.3% |
| rectpacking_medium | 0.169 | 0.262 | 0.104 | 0.39x | -13.3% |
| rectpacking_large | 0.704 | 1.030 | 0.440 | 0.43x | -12.5% |
| rectpacking_xlarge | 4.985 | 6.723 | 2.854 | 0.42x | -7.7% |
| routing_polyline | 2.849 | 3.317 | 1.991 | 0.60x | -17.7% |
| routing_orthogonal | 3.135 | 3.685 | 2.190 | 0.59x | -20.7% |
| routing_splines | 3.793 | 4.268 | 2.559 | 0.60x | -13.4% |
| crossmin_layer_sweep | 3.170 | 3.676 | 2.190 | 0.60x | -20.8% |
| crossmin_none | 1.787 | 2.349 | 1.299 | 0.55x | -17.8% |
| hierarchy_flat | 1.620 | 1.921 | 1.248 | 0.65x | -5.8% |
| hierarchy_nested | 0.902 | 1.099 | 0.594 | 0.54x | -5.0% |

- geometric mean lean/rust_api: 0.45x over 26 scenarios
- regression gate (5%): pass
