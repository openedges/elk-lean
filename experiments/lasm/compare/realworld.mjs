// Lasm experiment (docs/wasm-lasm-experiment.md): lays out every model of a list with one backend,
// compares the first result with the native CLI output (`<native>/<i>.json` from
// `elk layout MODEL --sort-keys`, trailing newline removed; `<native>/<i>.err` for a failure) and
// times the mean of N calls after one warmup. Runs on Node and Deno.
//
//   node realworld.mjs --backend current|lasm|lasm-text [--jspi true|false] --dist DIR --lasm DIR
//        --models LIST --native DIR [--iterations 3] --out FILE.tsv
//
// current: the current WASM build's `layout_json` (object path) on JSON.stringify of the parsed
// model; lasm: the lasm edge build's `layout_json_object` (same path, same string); lasm-text: its
// `layout_json` (the text API of the native CLI) on the file's text.
// SPDX-License-Identifier: EPL-2.0 OR GPL-3.0-or-later
import { existsSync } from 'node:fs';
import { readFile } from 'node:fs/promises';
import { errorText, exit, loadCurrent, loadLasm, parseArgs, readList, readOutput, writeTsv } from './backends.mjs';

const a = parseArgs({ backend: 'current', jspi: 'true', dist: '', lasm: '', models: '', native: '', iterations: '3', out: '' });
const iterations = Number(a.iterations);
let layout;
if (a.backend === 'current') {
  const { backend } = loadCurrent(a.dist);
  layout = async (text) => backend.layout_json(text, '{}');
} else {
  const lasm = await loadLasm(a.lasm, { jspi: a.jspi !== 'false' });
  layout = a.backend === 'lasm-text' ? (text) => lasm.layout_json(text, '') : (text) => lasm.layout_json_object(text, '{}');
}
const files = await readList(a.models);
const rows = [];
const counts = { identical: 0, different: 0, sameError: 0, otherError: 0 };
let total = 0;
for (let i = 0; i < files.length; i++) {
  const raw = await readFile(files[i], 'utf8');
  const text = a.backend === 'lasm-text' ? raw : JSON.stringify(JSON.parse(raw));
  const nativeErr = `${a.native}/${i}.err`;
  let status;
  const t0 = performance.now();
  try {
    const out = await layout(text);
    status = !existsSync(nativeErr) && out === await readOutput(`${a.native}/${i}.json`) ? 'identical' : 'different';
  } catch (e) {
    const msg = errorText(e);
    status = msg !== '' && existsSync(nativeErr) && (await readOutput(nativeErr)).endsWith(msg) ? 'same-error' : `error: ${msg}`;
  }
  const firstMs = performance.now() - t0;
  let meanMs = 0;
  if (iterations > 0 && (status === 'identical' || status === 'different')) {
    try {
      await layout(text);
      const t1 = performance.now();
      for (let k = 0; k < iterations; k++) await layout(text);
      meanMs = (performance.now() - t1) / iterations;
    } catch (e) {
      status = `error in a timed call: ${errorText(e)}`;
    }
  }
  total += meanMs;
  if (status === 'identical') counts.identical++;
  else if (status === 'different') counts.different++;
  else if (status === 'same-error') counts.sameError++;
  else counts.otherError++;
  rows.push([i, files[i], status.replace(/[\t\n]/g, ' '), firstMs.toFixed(3), meanMs.toFixed(3)]);
}
await writeTsv(a.out, ['index', 'model', 'status', 'first_ms', 'mean_ms'], rows);
const engine = globalThis.Deno ? `Deno ${globalThis.Deno.version.deno}` : `Node ${process.versions.node}`;
console.log(`${a.backend}${a.backend === 'current' ? '' : ` (jspi ${a.jspi})`} on ${engine}: ` +
  `${counts.identical}/${files.length} identical to the native CLI, ${counts.different} different, ` +
  `${counts.sameError} same error, ${counts.otherError} other error; sum of means ${(total / 1000).toFixed(3)} s ` +
  `(mean of ${iterations} after 1 warmup)`);
exit(counts.different === 0 && counts.otherError === 0 ? 0 : 1);
