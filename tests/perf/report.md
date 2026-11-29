# Performance report

- machine: Apple M1, 8 cores, 8 GiB, macOS 27.2
- engines: rust_native, rust_api, lean_api

| scenario | rust_native ms | rust_api ms | lean_api ms | lean/rust_api | lean vs baseline |
|---|---|---|---|---|---|
| layered_small | 0.507 | 0.611 | 0.363 | 0.59x | -11.4% |
| layered_medium | 3.321 | 4.117 | 2.322 | 0.56x | -29.2% |
| layered_large | 16.051 | 23.480 | 11.417 | 0.49x | -33.7% |
| layered_xlarge | 267.571 | 288.386 | 141.785 | 0.49x | -48.9% |
| force_medium | 2.985 | 3.367 | 1.659 | 0.49x | -40.2% |
| force_large | 13.026 | 14.566 | 7.141 | 0.49x | -38.0% |
| force_xlarge | 143.823 | 151.836 | 56.890 | 0.37x | -54.1% |
| stress_medium | 3.628 | 4.013 | 2.424 | 0.60x | -37.0% |
| stress_large | 16.935 | 16.945 | 9.960 | 0.59x | -37.3% |
| stress_xlarge | 176.519 | 180.518 | 96.430 | 0.53x | -48.1% |
| mrtree_medium | 0.230 | 0.455 | 0.256 | 0.56x | -12.5% |
| mrtree_large | 0.874 | 1.784 | 0.984 | 0.55x | -15.1% |
| mrtree_xlarge | 5.119 | 9.480 | 5.195 | 0.55x | -13.0% |
| radial_medium | 1.404 | 1.637 | 0.185 | 0.11x | -17.6% |
| radial_large | 3.126 | 3.961 | 1.018 | 0.26x | -14.5% |
| radial_xlarge | 13.098 | 18.019 | 11.322 | 0.63x | -5.9% |
| rectpacking_medium | 0.169 | 0.262 | 0.119 | 0.45x | -20.8% |
| rectpacking_large | 0.704 | 1.030 | 0.501 | 0.49x | -18.6% |
| rectpacking_xlarge | 4.985 | 6.723 | 2.931 | 0.44x | -17.6% |
| routing_polyline | 2.849 | 3.317 | 2.100 | 0.63x | -27.8% |
| routing_orthogonal | 3.135 | 3.685 | 2.322 | 0.63x | -30.4% |
| routing_splines | 3.793 | 4.268 | 2.584 | 0.61x | -24.6% |
| crossmin_layer_sweep | 3.170 | 3.676 | 2.328 | 0.63x | -29.1% |
| crossmin_none | 1.787 | 2.349 | 1.463 | 0.62x | -23.2% |
| hierarchy_flat | 1.620 | 1.921 | 1.305 | 0.68x | -21.4% |
| hierarchy_nested | 0.902 | 1.099 | 0.771 | 0.70x | -6.4% |

- geometric mean lean/rust_api: 0.50x over 26 scenarios
- regression gate (5%): pass
