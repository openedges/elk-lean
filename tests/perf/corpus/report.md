# Corpus performance report

- machine: Apple M1, 8 cores, 8 GiB, macOS 27.2
- models: 1447 (1447 on both engines)

| engine | total ms | models |
|---|---|---|
| rust_api | 3596.1 | 1447 |
| lean_api | 3035.6 | 1447 |

- total lean/rust_api (paired models): 0.84x (3035.6 ms vs 3596.1 ms)
- per-model ratio: geometric mean 0.78x, median 0.78x, min 0.40x, max 1.48x

| ratio | models |
|---|---|
| 0 – 0.8 | 835 |
| 0.8 – 1.0 | 561 |
| 1.0 – 1.2 | 49 |
| 1.2 – 1.5 | 2 |
| 1.5 – 2.0 | 0 |
| 2.0 – 3.0 | 0 |
| ≥ 3.0 | 0 |

| slowest by ratio | lean ms | rust_api ms | ratio |
|---|---|---|---|
| realworld_ptolemy_flattened_ptolemy_brewery_BreweryWireless.json | 2.091 | 1.411 | 1.48x |
| realworld_ptolemy_flattened_ptides_multiplatformtdma_MultiPlatformTDMA.json | 3.874 | 3.207 | 1.21x |
| realworld_ptolemy_flattened_ptides_trex_TREXPtidesMulticoreDirector.json | 2.713 | 2.391 | 1.13x |
| realworld_ptolemy_flattened_backtrack_trialmodule_TrialModuleNonBacktrack | 2.106 | 1.891 | 1.11x |
| realworld_ptolemy_flattened_continuous_continuousinsidede_ContinuousInsideDE.json | 1.586 | 1.425 | 1.11x |
| realworld_ptolemy_flattened_ptolemy_electricpowersystem_GeneratorContactorLoadFMU | 0.915 | 0.824 | 1.11x |
| realworld_ptolemy_flattened_ptolemy_electricpowersystem_GeneratorRegulatorProtectorWithBusNotAsAspect.json | 1.896 | 1.719 | 1.10x |
| realworld_ptolemy_flattened_de_printingpress_PrintingPress-Validation | 26.585 | 24.351 | 1.09x |
| realworld_ptolemy_flattened_backtrack_trialmodule_TrialModule.json | 2.045 | 1.893 | 1.08x |
| realworld_ptolemy_flattened_de_ramprollback_RampRollback | 1.271 | 1.177 | 1.08x |
| realworld_ptolemy_flattened_pn_countermachine_CounterMachinePrelim.json | 4.740 | 4.397 | 1.08x |
| realworld_ptolemy_flattened_backtrack_trialmodule_TrialModuleNonBacktrack.json | 2.027 | 1.887 | 1.07x |
| realworld_ptolemy_flattened_ptides_multiplatformtdma_MultiPlatformTDMA | 3.493 | 3.279 | 1.07x |
| realworld_ptolemy_flattened_continuous_continuousinsidede_ContinuousInsideDE | 1.528 | 1.438 | 1.06x |
| realworld_ptolemy_flattened_ddf_LoopSyntactic2 | 1.373 | 1.298 | 1.06x |

| largest absolute gap | lean ms | rust_api ms | ratio |
|---|---|---|---|
| realworld_ptolemy_flattened_de_printingpress_PrintingPress-Validation | 26.585 | 24.351 | 1.09x |
| realworld_ptolemy_flattened_ptolemy_brewery_BreweryWireless.json | 2.091 | 1.411 | 1.48x |
| realworld_ptolemy_flattened_ptides_multiplatformtdma_MultiPlatformTDMA.json | 3.874 | 3.207 | 1.21x |
| realworld_ptolemy_flattened_pn_countermachine_CounterMachine.json | 22.694 | 22.270 | 1.02x |
| realworld_ptolemy_flattened_pn_countermachine_CounterMachinePrelim.json | 4.740 | 4.397 | 1.08x |
| realworld_ptolemy_flattened_ptides_trex_TREXPtidesMulticoreDirector.json | 2.713 | 2.391 | 1.13x |
| realworld_ptolemy_flattened_pn_countermachine_CounterMachineWithException | 24.243 | 23.924 | 1.01x |
| realworld_ptolemy_flattened_ptides_trex_TREX.json | 10.713 | 10.420 | 1.03x |
| realworld_ptolemy_flattened_ptides_trex_TREXNoNetworkAllDigital | 10.956 | 10.666 | 1.03x |
| realworld_ptolemy_flattened_pn_countermachine_CounterMachine | 22.708 | 22.433 | 1.01x |
| realworld_ptolemy_flattened_pn_countermachine_CounterMachinePrelim | 4.715 | 4.462 | 1.06x |
| realworld_ptolemy_flattened_pn_countermachine_CounterMachineWithException.json | 24.288 | 24.049 | 1.01x |
| realworld_ptolemy_flattened_backtrack_trialmodule_TrialModuleNonBacktrack | 2.106 | 1.891 | 1.11x |
| realworld_ptolemy_flattened_ptides_multiplatformtdma_MultiPlatformTDMA | 3.493 | 3.279 | 1.07x |
| realworld_ptolemy_flattened_de_linefault_LineFault | 5.971 | 5.767 | 1.04x |

- lean_api total vs baseline (1447 common models): -2.2%
- regression gate (5%): pass
