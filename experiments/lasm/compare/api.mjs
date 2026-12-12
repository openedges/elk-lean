// Lasm experiment (docs/wasm-lasm-experiment.md): every function of the npm WASM backend in the
// lasm edge build vs the current WASM build, output for output: the three metadata functions, the
// object-path layout of every listed model and `convert_elkt` of every `.elkt` under a directory
// with flags 0 and 1 (`--defaults`). Errors match when one message ends with the other.
//
//   node api.mjs --dist DIR --lasm DIR --models LIST --elkt DIR
// SPDX-License-Identifier: EPL-2.0 OR GPL-3.0-or-later
import { readdir, readFile } from 'node:fs/promises';
import path from 'node:path';
import { errorText, exit, loadCurrent, loadLasm, parseArgs, readList } from './backends.mjs';

const a = parseArgs({ dist: '', lasm: '', models: '', elkt: '' });
const cur = loadCurrent(a.dist).backend;
const lasm = await loadLasm(a.lasm);
const run = async (f) => { try { return { ok: await f() }; } catch (e) { return { err: errorText(e) }; } };
const same = (x, y) => (x.ok !== undefined && x.ok === y.ok) ||
  (x.err !== undefined && y.err !== undefined && x.err !== '' && y.err !== '' && (x.err.endsWith(y.err) || y.err.endsWith(x.err)));
const tally = {};
const diffs = [];
const check = async (kind, what, current, other) => {
  const x = await run(current);
  const y = await run(other);
  tally[kind] ??= { same: 0, total: 0, errors: 0 };
  tally[kind].total++;
  if (x.err !== undefined) tally[kind].errors++;
  if (same(x, y)) tally[kind].same++;
  else if (diffs.length < 20) diffs.push(`${kind} ${what}: current ${JSON.stringify(x).slice(0, 120)} lasm ${JSON.stringify(y).slice(0, 120)}`);
};

await check('version', '', () => cur.version, () => lasm.version);
for (const k of ['known_layout_algorithms', 'known_layout_options', 'known_layout_categories'])
  await check(k, '', () => cur[k](), () => lasm[k]());
for (const f of await readList(a.models)) {
  const text = JSON.stringify(JSON.parse(await readFile(f, 'utf8')));
  await check('layout_json_object', f, () => cur.layout_json(text, '{}'), () => lasm.layout_json_object(text, '{}'));
}
const elkt = [];
const walk = async (d) => {
  for (const e of await readdir(d, { withFileTypes: true })) {
    const p = path.join(d, e.name);
    if (e.isDirectory()) await walk(p); else if (p.endsWith('.elkt')) elkt.push(p);
  }
};
await walk(a.elkt);
elkt.sort();
for (const f of elkt) {
  const text = await readFile(f, 'utf8');
  for (const flags of [0, 1]) await check('convert_elkt', `${f} ${flags}`, () => cur.convert_elkt(text, flags), () => lasm.convert_elkt(text, flags));
}
for (const [k, t] of Object.entries(tally)) console.log(`${k}: ${t.same}/${t.total} same (${t.errors} of them errors in the current build)`);
console.log(`lasm instance restarts: ${lasm.state.restarts}`);
for (const d of diffs) console.log('  DIFF ' + d);
exit(Object.values(tally).every((t) => t.same === t.total) && lasm.state.restarts === 0 ? 0 : 1);
