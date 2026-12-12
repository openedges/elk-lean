// Lasm experiment (docs/wasm-lasm-experiment.md): per-model time ratio of two runs in the
// realworld.mjs TSV format (column mean_ms, rows matched by index; models without a time in either
// run are skipped).
//
//   node ratios.mjs BASE.tsv OTHER.tsv [label]
// SPDX-License-Identifier: EPL-2.0 OR GPL-3.0-or-later
import { readTsv } from './backends.mjs';

const [baseFile, otherFile, label] = process.argv.slice(2);
const base = new Map((await readTsv(baseFile)).map((r) => [r.index, Number(r.mean_ms)]));
let sumB = 0;
let sumO = 0;
const q = [];
for (const r of await readTsv(otherFile)) {
  const b = base.get(r.index);
  const o = Number(r.mean_ms);
  if (!(b > 0) || !(o > 0)) continue;
  sumB += b;
  sumO += o;
  q.push(o / b);
}
if (q.length === 0) {
  console.log(`${label ?? `${otherFile} / ${baseFile}`}: no model with a time in both runs`);
  process.exit(1);
}
q.sort((x, y) => x - y);
const at = (p) => q[Math.min(q.length - 1, Math.floor(p * q.length))];
const geomean = Math.exp(q.reduce((s, x) => s + Math.log(x), 0) / q.length);
console.log(`${label ?? `${otherFile} / ${baseFile}`}: ${q.length} models, total ${(sumO / 1000).toFixed(3)} s / ` +
  `${(sumB / 1000).toFixed(3)} s = ${(sumO / sumB).toFixed(3)}x; per model geomean ${geomean.toFixed(3)}x, ` +
  `median ${at(0.5).toFixed(3)}x, p90 ${at(0.9).toFixed(3)}x, max ${q[q.length - 1].toFixed(2)}x`);
