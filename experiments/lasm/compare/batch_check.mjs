// Lasm experiment (docs/wasm-lasm-experiment.md): checks a run of the Node target build
// (batch/Main.lean: `<batch>/<i>.json|.err` and `<batch>/report.tsv`) against the native CLI
// outputs and writes the realworld.mjs TSV format, for ratios.mjs.
//
//   node batch_check.mjs --models LIST --native DIR --batch DIR --label TEXT --out FILE.tsv
// SPDX-License-Identifier: EPL-2.0 OR GPL-3.0-or-later
import { existsSync } from 'node:fs';
import { exit, parseArgs, readList, readOutput, readTsv, writeTsv } from './backends.mjs';

const a = parseArgs({ models: '', native: '', batch: '', label: 'batch', out: '' });
const files = await readList(a.models);
if (!existsSync(`${a.batch}/report.tsv`)) {
  console.log(`${a.label}: no ${a.batch}/report.tsv (the run did not finish)`);
  exit(1);
}
const times = new Map((await readTsv(`${a.batch}/report.tsv`)).map((r) => [Number(r.index), r]));
const counts = { identical: 0, different: 0, sameError: 0, otherError: 0, missing: 0 };
const rows = [];
let total = 0;
for (let i = 0; i < files.length; i++) {
  const nativeErr = `${a.native}/${i}.err`;
  let status;
  if (existsSync(`${a.batch}/${i}.json`)) {
    status = !existsSync(nativeErr) && await readOutput(`${a.batch}/${i}.json`) === await readOutput(`${a.native}/${i}.json`)
      ? 'identical' : 'different';
  } else if (existsSync(`${a.batch}/${i}.err`)) {
    const msg = await readOutput(`${a.batch}/${i}.err`);
    status = msg !== '' && existsSync(nativeErr) && (await readOutput(nativeErr)).endsWith(msg) ? 'same-error' : `error: ${msg}`;
  } else status = 'missing';
  const t = times.get(i);
  const meanMs = t ? Number(t.mean_ms) : 0;
  total += meanMs;
  if (status === 'identical') counts.identical++;
  else if (status === 'different') counts.different++;
  else if (status === 'same-error') counts.sameError++;
  else if (status === 'missing') counts.missing++;
  else counts.otherError++;
  rows.push([i, files[i], status.replace(/[\t\n]/g, ' '), t ? Number(t.first_ms).toFixed(3) : '', meanMs.toFixed(3)]);
}
await writeTsv(a.out, ['index', 'model', 'status', 'first_ms', 'mean_ms'], rows);
console.log(`${a.label}: ${counts.identical}/${files.length} identical to the native CLI, ${counts.different} different, ` +
  `${counts.sameError} same error, ${counts.otherError} other error, ${counts.missing} missing; ` +
  `sum of means ${(total / 1000).toFixed(3)} s`);
exit(counts.identical + counts.sameError === files.length ? 0 : 1);
