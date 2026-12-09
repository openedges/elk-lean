# ELK Model Parity Report

- manifest: `tests/model_parity/merged.tsv`
- total rows: 1448
- compared rows: 1447
- matched rows: 1445
- drift rows: 2
- skipped rows (java/rust non-ok): 1
- compare errors: 0
- abs tolerance: 1e-06
- max diffs per model: 20
- total diffs across all models: 22

## Drift Classification Summary

| Category | Count | Percentage |
|----------|------:|-----------:|
| coordinate | 10 | 45.5% |
| structure | 10 | 45.5% |
| label | 2 | 9.1% |

### Top Diff Path Prefixes

- `children[*]/children[*]/x`: 10 (45.5%)
- `children[*]/children[*]/y`: 10 (45.5%)
- `children[*]/edges[*]/labels[*]`: 2 (9.1%)

## Drift Samples

- `tickets/layered/213_componentsCompaction.elkt`: diffs=20 [coordinate=10, structure=10], first: children[0]/children[0]/x: number mismatch (13.5 != 12.5)
- `tickets/layered/273_insideSelfLoopsWithLabels.elkt`: diffs=2 [label=2], first: children[0]/edges[0]/labels[0]/x: number mismatch (32.0 != 44.0)
