# Corpus performance report

- machine: Apple M1, 8 cores, 8 GiB, macOS 27.2
- models: 1447 (1447 on both engines)

| engine | total ms | models |
|---|---|---|
| rust_api | 3844.6 | 1447 |
| lean_api | 2691.5 | 1447 |

- total lean/rust_api (paired models): 0.70x (2691.5 ms vs 3844.6 ms)
- per-model ratio: geometric mean 0.64x, median 0.64x, min 0.40x, max 0.99x

| ratio | models |
|---|---|
| 0 – 0.8 | 1365 |
| 0.8 – 1.0 | 82 |
| 1.0 – 1.2 | 0 |
| 1.2 – 1.5 | 0 |
| 1.5 – 2.0 | 0 |
| 2.0 – 3.0 | 0 |
| ≥ 3.0 | 0 |

| slowest by ratio | lean ms | rust_api ms | ratio |
|---|---|---|---|
| tests_layered_compaction_oned_labels_edgeLabelAndSplines | 0.328 | 0.331 | 0.99x |
| tickets_layered_213_componentsCompaction | 1.272 | 1.322 | 0.96x |
| realworld_ptolemy_flattened_ptango_chat_ChatServer.json | 2.322 | 2.467 | 0.94x |
| realworld_ptolemy_flattened_algebraic_rlc_RLC | 1.094 | 1.176 | 0.93x |
| realworld_ptolemy_flattened_algebraic_heateropentank_HeaterOpenTankRefactored.json | 1.911 | 2.067 | 0.92x |
| realworld_ptolemy_flattened_de_decg_DECGPi | 2.092 | 2.278 | 0.92x |
| realworld_ptolemy_flattened_modal_abp_ABP.json | 2.033 | 2.255 | 0.90x |
| realworld_ptolemy_flattened_backtrack_primetest_PrimeTest.json | 2.340 | 2.600 | 0.90x |
| realworld_ptolemy_flattened_pn_stack_Stack.json | 3.486 | 3.891 | 0.90x |
| realworld_ptolemy_flattened_algebraic_heateropentank_HeaterOpenTankRefactored | 1.868 | 2.100 | 0.89x |
| realworld_ptolemy_flattened_ptolemy_test_auto_GeneratorRegulatorFMUProtector.json | 1.246 | 1.418 | 0.88x |
| realworld_ptolemy_hierarchical_pn_stack_Stack.json | 3.670 | 4.182 | 0.88x |
| realworld_ptolemy_flattened_de_primetest_PrimeTest | 2.303 | 2.637 | 0.87x |
| realworld_ptolemy_flattened_aspect_cartrackingattackmodeling_CarTrackingAttackModelingAllAttacksInOneModel | 4.872 | 5.592 | 0.87x |
| realworld_ptolemy_flattened_backtrack_primetest_PrimeTest | 2.274 | 2.621 | 0.87x |

| largest absolute gap | lean ms | rust_api ms | ratio |
|---|---|---|---|
| tests_layered_compaction_oned_labels_edgeLabelAndSplines | 0.328 | 0.331 | 0.99x |
| examples_user-hints_interactive-constraints_interactiveRectpacking_oneBigNode | 0.036 | 0.057 | 0.64x |
| examples_user-hints_interactive-constraints_interactiveRectpacking_hierarchy | 0.022 | 0.048 | 0.46x |
| tickets_core_475_fixedLayoutWithLongLabels | 0.033 | 0.061 | 0.54x |
| tickets_core_489_paddingAndMinSize_Large | 0.037 | 0.066 | 0.57x |
| tickets_core_489_paddingAndMinSize_Small | 0.034 | 0.064 | 0.53x |
| tests_layered_node_placement_flexible_ports_graph01 | 0.129 | 0.161 | 0.80x |
| tickets_core_457_boxLayouterIgnoresMinimumSize | 0.034 | 0.068 | 0.51x |
| tickets_core_269_portAlignmendIsIgnored | 0.030 | 0.066 | 0.45x |
| examples_user-hints_model-order_modelOrderNoCrossingMin | 0.155 | 0.191 | 0.81x |
| tickets_layered_318_overlappingHorizontalEdgeSegments | 0.093 | 0.130 | 0.71x |
| tickets_core_245_surroundingPortSpace | 0.032 | 0.069 | 0.46x |
| tests_layered_edge_label_placement_headLabelMarginCalculation | 0.061 | 0.100 | 0.61x |
| examples_user-hints_interactive-constraints_interactiveLayout_mixedHierarchy | 0.099 | 0.138 | 0.72x |
| tickets_layered_445_feedbackEdgeTailLabel | 0.094 | 0.133 | 0.70x |

- lean_api total vs baseline (1447 common models): +0.0%
- regression gate (5%): pass
