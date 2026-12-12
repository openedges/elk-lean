// Lasm experiment (docs/wasm-lasm-experiment.md): startup cost of one backend (loading and
// instantiating the module, then the first layout of a two-node graph, which on both backends also
// pays the lazy initialisation of the layout metadata) and its Wasm linear memory
// after each round of the listed models (object path; WebAssembly memory never shrinks, so growth
// after the first round means leaked objects).
//
//   node memory.mjs --backend current|lasm --dist DIR --lasm DIR --models LIST [--rounds 3]
// SPDX-License-Identifier: EPL-2.0 OR GPL-3.0-or-later
import { readFile } from 'node:fs/promises';
import { exit, loadCurrent, loadLasm, parseArgs, readList } from './backends.mjs';

const a = parseArgs({ backend: 'current', dist: '', lasm: '', models: '', rounds: '3' });
const tiny = JSON.stringify({ id: 'r', children: [{ id: 'a', width: 10, height: 10 }, { id: 'b', width: 10, height: 10 }],
  edges: [{ id: 'e', sources: ['a'], targets: ['b'] }] });
let layout;
let memoryMiB;
let restarts = () => 0;
const t0 = performance.now();
if (a.backend === 'current') {
  const c = loadCurrent(a.dist);
  layout = async (t) => c.backend.layout_json(t, '{}');
  memoryMiB = c.memoryMiB;
  console.log(`current: load and instantiate ${(performance.now() - t0).toFixed(1)} ms`);
} else {
  const l = await loadLasm(a.lasm);
  layout = (t) => l.layout_json_object(t, '{}');
  memoryMiB = l.memoryMiB;
  restarts = () => l.state.restarts;
  console.log(`lasm: compile ${l.state.compileMs.toFixed(1)} ms, start ${l.state.startMs.toFixed(1)} ms`);
}
const t1 = performance.now();
await layout(tiny);
console.log(`${a.backend}: first layout of a two-node graph ${(performance.now() - t1).toFixed(1)} ms, ` +
  `Wasm memory ${memoryMiB().toFixed(1)} MiB`);
const texts = await Promise.all((await readList(a.models)).map(async (f) => JSON.stringify(JSON.parse(await readFile(f, 'utf8')))));
const sizes = [];
for (let r = 1; r <= Number(a.rounds); r++) {
  const t = performance.now();
  let errors = 0;
  for (const text of texts) { try { await layout(text); } catch { errors++; } }
  sizes.push(memoryMiB());
  console.log(`${a.backend} round ${r}: ${texts.length} models (${errors} errors) in ${((performance.now() - t) / 1000).toFixed(2)} s, ` +
    `Wasm memory ${sizes[r - 1].toFixed(1)} MiB, process RSS ${(process.memoryUsage().rss / 1048576).toFixed(0)} MiB`);
}
const known = sizes.every((x) => Number.isFinite(x));
const grew = known && sizes[sizes.length - 1] > sizes[0];
console.log(`${a.backend}: memory ${!known ? 'UNKNOWN (no memory size)' : grew ? `GREW by ${(sizes[sizes.length - 1] - sizes[0]).toFixed(1)} MiB` : 'stable'} after round 1` +
  (restarts() > 0 ? `, ${restarts()} instance restart(s)` : ''));
exit(known && !grew && restarts() === 0 ? 0 : 1);
