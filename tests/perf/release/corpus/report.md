# Corpus performance report

- machine: Apple M1, 8 cores, 8 GiB, macOS 27.2
- models: 1447 (1447 on both engines)

| engine | total ms | models |
|---|---|---|
| rust_api | 3596.1 | 1447 |
| lean_api | 2490.6 | 1447 |

- total lean/rust_api (paired models): 0.69x (2490.6 ms vs 3596.1 ms)
- per-model ratio: geometric mean 0.62x, median 0.62x, min 0.29x, max 0.89x

| ratio | models |
|---|---|
| 0 – 0.8 | 1400 |
| 0.8 – 1.0 | 47 |
| 1.0 – 1.2 | 0 |
| 1.2 – 1.5 | 0 |
| 1.5 – 2.0 | 0 |
| 2.0 – 3.0 | 0 |
| ≥ 3.0 | 0 |

| slowest by ratio | lean ms | rust_api ms | ratio |
|---|---|---|---|
| realworld_ptolemy_flattened_backtrack_primetest_PrimeTest.json | 2.180 | 2.461 | 0.89x |
| realworld_ptolemy_flattened_backtrack_ramprollback_RampRollback | 0.981 | 1.129 | 0.87x |
| realworld_ptolemy_flattened_backtrack_primetest_PrimeTest | 2.137 | 2.476 | 0.86x |
| realworld_ptolemy_flattened_pn_stack_Stack | 3.042 | 3.544 | 0.86x |
| realworld_ptolemy_flattened_ptolemy_electricpowersystem_GeneratorRegulatorProtectorWithBusNotAsAspect.json | 1.474 | 1.719 | 0.86x |
| realworld_ptolemy_flattened_pn_countermachine_CounterMachineWithException | 20.505 | 23.924 | 0.86x |
| realworld_ptolemy_flattened_pn_countermachine_CounterMachine.json | 19.059 | 22.270 | 0.86x |
| realworld_ptolemy_flattened_pn_countermachine_CounterMachineWithException.json | 20.521 | 24.049 | 0.85x |
| realworld_ptolemy_flattened_backtrack_trialmodule_TrialModule | 1.631 | 1.920 | 0.85x |
| realworld_ptolemy_flattened_backtrack_ramprollback_RampRollback.json | 0.952 | 1.121 | 0.85x |
| realworld_ptolemy_flattened_pn_countermachine_CounterMachine | 19.043 | 22.433 | 0.85x |
| realworld_ptolemy_flattened_pn_stack_Stack.json | 3.024 | 3.573 | 0.85x |
| realworld_ptolemy_flattened_pn_countermachine_CounterMachinePrelim.json | 3.707 | 4.397 | 0.84x |
| realworld_ptolemy_flattened_ptolemy_electricpowersystem_GeneratorRegulatorProtectorWithBusNotAsAspect | 1.450 | 1.730 | 0.84x |
| realworld_ptolemy_flattened_ptolemy_test_auto_GeneratorRegulatorFMUProtector | 1.160 | 1.389 | 0.84x |

| largest absolute gap | lean ms | rust_api ms | ratio |
|---|---|---|---|
| examples_user-hints_interactive-constraints_interactiveRectpacking_hierarchy | 0.022 | 0.047 | 0.48x |
| examples_user-hints_interactive-constraints_interactiveRectpacking_oneBigNode | 0.027 | 0.053 | 0.51x |
| examples_user-hints_interactive-constraints_interactiveLayout_mixedHierarchy | 0.095 | 0.126 | 0.75x |
| tickets_core_489_paddingAndMinSize_Small | 0.031 | 0.064 | 0.49x |
| tickets_core_489_paddingAndMinSize_Large | 0.032 | 0.066 | 0.49x |
| tickets_core_457_boxLayouterIgnoresMinimumSize | 0.033 | 0.067 | 0.49x |
| tickets_core_269_portAlignmendIsIgnored | 0.029 | 0.066 | 0.44x |
| tickets_core_475_fixedLayoutWithLongLabels | 0.024 | 0.061 | 0.39x |
| tests_layered_interactive_layout_lastLayer | 0.051 | 0.089 | 0.57x |
| tickets_core_245_surroundingPortSpace | 0.031 | 0.070 | 0.44x |
| tests_layered_interactive_layout_firstPosition | 0.052 | 0.092 | 0.57x |
| tests_layered_interactive_layout_firstLayer | 0.058 | 0.099 | 0.59x |
| tests_layered_self_loops_label | 0.046 | 0.089 | 0.52x |
| tests_layered_edge_label_placement_edge_label_spacing | 0.075 | 0.118 | 0.64x |
| tests_core_label_placement_node_labels_variants | 0.040 | 0.083 | 0.48x |

- lean_api total vs baseline (1447 common models): -1.6%
- regression gate (5%): pass
