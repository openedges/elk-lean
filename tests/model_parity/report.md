# ELK Model Parity Report

- manifest: `tests/model_parity/merged.tsv`
- total rows: 1448
- compared rows: 1447
- matched rows: 1446
- drift rows: 1
- skipped rows (java/rust non-ok): 1
- compare errors: 0
- abs tolerance: 1e-06
- max diffs per model: 20
- total diffs across all models: 2

## Drift Classification Summary

| Category | Count | Percentage |
|----------|------:|-----------:|
| label | 2 | 100.0% |

### Top Diff Path Prefixes

- `children[*]/edges[*]/labels[*]`: 2 (100.0%)

## Drift Samples

- `tickets/layered/273_insideSelfLoopsWithLabels.elkt`: diffs=2 [label=2], first: children[0]/edges[0]/labels[0]/x: number mismatch (32.0 != 44.0)
