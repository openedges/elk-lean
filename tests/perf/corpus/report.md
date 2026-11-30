# Corpus performance report

- machine: Apple M1, 8 cores, 8 GiB, macOS 27.2
- models: 1447 (1447 on both engines)

| engine | total ms | models |
|---|---|---|
| rust_api | 3844.6 | 1447 |
| lean_api | 3233.0 | 1447 |

- total lean/rust_api (paired models): 0.84x (3233.0 ms vs 3844.6 ms)
- per-model ratio: geometric mean 0.79x, median 0.79x, min 0.52x, max 1.16x

| ratio | models |
|---|---|
| 0 – 0.8 | 760 |
| 0.8 – 1.0 | 651 |
| 1.0 – 1.2 | 36 |
| 1.2 – 1.5 | 0 |
| 1.5 – 2.0 | 0 |
| 2.0 – 3.0 | 0 |
| ≥ 3.0 | 0 |

| slowest by ratio | lean ms | rust_api ms | ratio |
|---|---|---|---|
| tickets_layered_213_componentsCompaction | 1.533 | 1.322 | 1.16x |
| realworld_ptolemy_flattened_ptolemy_test_auto_GeneratorRegulatorFMUProtector.json | 1.585 | 1.418 | 1.12x |
| realworld_ptolemy_flattened_syntactic_LoopSyntactic2 | 1.499 | 1.353 | 1.11x |
| realworld_ptolemy_hierarchical_ddf_LoopSyntacticC | 1.986 | 1.822 | 1.09x |
| realworld_ptolemy_flattened_ptolemy_test_auto_GeneratorRegulatorFMUProtector | 1.562 | 1.441 | 1.08x |
| realworld_ptolemy_flattened_pthales_adaptivebeamforming_AdaptiveBeamForming | 1.340 | 1.256 | 1.07x |
| realworld_ptolemy_hierarchical_syntactic_LoopSyntacticC | 1.959 | 1.840 | 1.06x |
| realworld_ptolemy_hierarchical_ptolemy_electricpowersystem_GeneratorRegulatorProtectorSimXFMU | 1.505 | 1.432 | 1.05x |
| tests_layered_compaction_oned_selfloop_selfloop_crash | 0.297 | 0.282 | 1.05x |
| realworld_ptolemy_flattened_unit_staticunits_StaticUnits2 | 1.347 | 1.284 | 1.05x |
| realworld_ptolemy_hierarchical_pn_countermachine_CounterMachineWithException.json | 22.816 | 21.924 | 1.04x |
| realworld_ptolemy_flattened_ddf_eratosthenes_Eratosthenes.json | 1.371 | 1.322 | 1.04x |
| examples_user-hints_model-order_modelOrderCrossingMinimization | 4.021 | 3.910 | 1.03x |
| realworld_ptolemy_flattened_de_ramprollback_RampRollback.json | 1.196 | 1.166 | 1.03x |
| realworld_ptolemy_hierarchical_continuous_hierarchicalexecution_HierarchicalExecution.json | 1.350 | 1.316 | 1.03x |

| largest absolute gap | lean ms | rust_api ms | ratio |
|---|---|---|---|
| realworld_ptolemy_hierarchical_pn_countermachine_CounterMachineWithException.json | 22.816 | 21.924 | 1.04x |
| realworld_ptolemy_hierarchical_pn_countermachine_CounterMachineWithException | 22.499 | 22.064 | 1.02x |
| tickets_layered_213_componentsCompaction | 1.533 | 1.322 | 1.16x |
| realworld_ptolemy_flattened_ptolemy_test_auto_GeneratorRegulatorFMUProtector.json | 1.585 | 1.418 | 1.12x |
| realworld_ptolemy_hierarchical_ddf_LoopSyntacticC | 1.986 | 1.822 | 1.09x |
| realworld_ptolemy_flattened_syntactic_LoopSyntactic2 | 1.499 | 1.353 | 1.11x |
| realworld_ptolemy_hierarchical_wireless_personalareanetwork_Bluetooth2devices.json | 5.759 | 5.628 | 1.02x |
| realworld_ptolemy_flattened_ptolemy_test_auto_GeneratorRegulatorFMUProtector | 1.562 | 1.441 | 1.08x |
| realworld_ptolemy_hierarchical_syntactic_LoopSyntacticC | 1.959 | 1.840 | 1.06x |
| examples_user-hints_model-order_modelOrderCrossingMinimization | 4.021 | 3.910 | 1.03x |
| realworld_ptolemy_hierarchical_ptides_multiplatformtdma_MultiPlatformTDMA.json | 5.210 | 5.112 | 1.02x |
| realworld_ptolemy_flattened_pthales_adaptivebeamforming_AdaptiveBeamForming | 1.340 | 1.256 | 1.07x |
| realworld_ptolemy_hierarchical_pn_stack_Stack | 4.246 | 4.167 | 1.02x |
| realworld_ptolemy_hierarchical_ptolemy_electricpowersystem_GeneratorRegulatorProtectorSimXFMU | 1.505 | 1.432 | 1.05x |
| realworld_ptolemy_flattened_unit_staticunits_StaticUnits2 | 1.347 | 1.284 | 1.05x |

- lean_api total vs baseline (1447 common models): +0.0%
- regression gate (5%): pass
