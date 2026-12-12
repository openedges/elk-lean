// Lasm experiment (docs/wasm-lasm-experiment.md): deep recursion. The input is the mrtree chain of
// plugins/org.eclipse.elk.js/test/testDeepRecursion.test.mjs (a few Wasm frames per node). Every
// mode × size runs in a fresh process; the output is compared with the native CLI's
// (`elk layout --sort-keys`).
//
//   node deep.mjs --dist DIR --lasm DIR --batch DIR --elk PATH --work DIR [--sizes 2000,4000,…]
//
// Modes: current-main / lasm-main / lasm-main-nojspi (Node's main thread, ~1 MB stack; lasm-main
// runs Lean on a JSPI stack, lasm-main-nojspi on the main thread's own), current-worker64 /
// lasm-worker64 (a worker_threads Worker with `resourceLimits.stackSizeMb: 64`, the stack of the
// npm package's Worker mode), lasm-worker64-nojspi (the same without JSPI stacks), lasm-node (the
// Node target build of batch/, wasm64 with pthreads).
// SPDX-License-Identifier: EPL-2.0 OR GPL-3.0-or-later
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { mkdirSync, readFileSync, writeFileSync, existsSync } from 'node:fs';
import { fileURLToPath } from 'node:url';
import path from 'node:path';
import { Worker, isMainThread, parentPort, workerData } from 'node:worker_threads';
import { errorText, loadCurrent, loadLasm, parseArgs } from './backends.mjs';

const sha = (s) => createHash('sha256').update(s.endsWith('\n') ? s.slice(0, -1) : s).digest('hex');
const self = fileURLToPath(import.meta.url);

/** One layout of `file` with the current build or the lasm edge build. */
async function layoutOnce({ backend, jspi, file, dist, lasm }) {
  const text = readFileSync(file, 'utf8');
  try {
    const run = backend === 'current'
      ? ((b) => async () => b.layout_json(text, '{}'))(loadCurrent(dist).backend)
      : ((l) => () => l.layout_json_object(text, '{}'))(await loadLasm(lasm, { jspi }));
    const t = performance.now();
    const out = await run();
    return { ms: performance.now() - t, sha: sha(out) };
  } catch (e) {
    return { err: errorText(e) };
  }
}

if (!isMainThread) {
  parentPort.postMessage(await layoutOnce(workerData));
} else if (process.argv.includes('--child')) {
  const a = parseArgs({ child: '', file: '', dist: '', lasm: '' });
  const backend = a.child.startsWith('current') ? 'current' : 'lasm';
  const job = { backend, jspi: !a.child.endsWith('-nojspi'), file: a.file, dist: a.dist, lasm: a.lasm };
  let result;
  if (a.child.includes('worker64')) {
    const w = new Worker(self, { workerData: job, resourceLimits: { stackSizeMb: 64 } });
    result = await new Promise((resolve) => { w.on('message', resolve); w.on('error', (e) => resolve({ err: errorText(e) })); });
    await w.terminate();
  } else {
    result = await layoutOnce(job);
  }
  console.log(JSON.stringify(result));
  process.exit(0);
} else {
  const a = parseArgs({ dist: '', lasm: '', batch: '', elk: '', work: '', sizes: '2000,4000,8000,16000,32000,64000' });
  mkdirSync(a.work, { recursive: true });
  const sizes = a.sizes.split(',').map(Number);
  const native = new Map();
  for (const n of sizes) {
    const file = path.join(a.work, `chain${n}.json`);
    const children = [];
    const edges = [];
    for (let i = 0; i < n; i++) {
      children.push({ id: 'n' + i, width: 20, height: 20 });
      if (i > 0) edges.push({ id: 'e' + i, sources: ['n' + (i - 1)], targets: ['n' + i] });
    }
    writeFileSync(file, JSON.stringify({ id: 'root', layoutOptions: { 'elk.algorithm': 'mrtree' }, children, edges }));
    const r = spawnSync(a.elk, ['layout', file, '--sort-keys'], { maxBuffer: 1 << 30, encoding: 'utf8' });
    native.set(n, r.status === 0 ? sha(r.stdout) : `native error ${r.stderr}`);
  }
  const verdict = (n, r) => r.err !== undefined ? `error: ${r.err.slice(0, 100)}`
    : `ok ${r.ms.toFixed(0)} ms, ${r.sha === native.get(n) ? 'same as native' : 'DIFFERENT from native'}`;
  for (const mode of ['current-main', 'current-worker64', 'lasm-main', 'lasm-main-nojspi', 'lasm-worker64', 'lasm-worker64-nojspi', 'lasm-node']) {
    for (const n of sizes) {
      const file = path.join(a.work, `chain${n}.json`);
      let r;
      if (mode === 'lasm-node') {
        const list = path.join(a.work, `list${n}.txt`);
        const out = path.join(a.work, `node${n}`);
        writeFileSync(list, file + '\n');
        const t = performance.now();
        const p = spawnSync(process.execPath, [path.join(a.batch, 'dist/main.mjs'), list, out, '0', '1'], { encoding: 'utf8', timeout: 600000 });
        r = existsSync(path.join(out, '0.json')) ? { ms: performance.now() - t, sha: sha(readFileSync(path.join(out, '0.json'), 'utf8')) }
          : { err: existsSync(path.join(out, '0.err')) ? readFileSync(path.join(out, '0.err'), 'utf8') : `exit ${p.status} ${(p.stderr ?? '').slice(-200)}` };
        if (r.ms !== undefined) r.note = ' (process total)';
      } else {
        const p = spawnSync(process.execPath, [self, '--child', mode, '--file', file, '--dist', a.dist, '--lasm', a.lasm],
          { encoding: 'utf8', timeout: 600000, maxBuffer: 1 << 26 });
        const last = (p.stdout ?? '').trim().split('\n').pop();
        try { r = JSON.parse(last); } catch { r = { err: `exit ${p.status} ${p.signal ?? ''} ${(p.stderr ?? '').slice(-200)}` }; }
      }
      console.log(`${mode.padEnd(21)} ${String(n).padStart(6)}: ${verdict(n, r)}${r.note ?? ''}`);
    }
  }
}
