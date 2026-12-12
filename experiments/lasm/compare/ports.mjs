// Lasm experiment (docs/wasm-lasm-experiment.md): the memory ceiling. The input is the node with n
// ports of plugins/org.eclipse.elk.js/test/testWasmMemory.test.mjs (orthogonal routing, O(n²)
// segment dependencies); every backend × size runs in a fresh process, and the outputs of the two
// builds are compared by SHA-256.
//
//   node ports.mjs --dist DIR --lasm DIR [--sizes 5000,8000,10000,12000]
// SPDX-License-Identifier: EPL-2.0 OR GPL-3.0-or-later
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { fileURLToPath } from 'node:url';
import { errorText, loadCurrent, loadLasm, parseArgs } from './backends.mjs';

function ports(n) {
  const g = { id: 'root', layoutOptions: { 'elk.algorithm': 'layered' }, children: [], edges: [] };
  const hub = { id: 'hub', width: 40, height: 40, ports: [] };
  g.children.push(hub);
  for (let i = 0; i < n; i++) {
    hub.ports.push({ id: 'p' + i, width: 4, height: 4 });
    g.children.push({ id: 't' + i, width: 20, height: 20 });
    g.edges.push({ id: 'e' + i, sources: ['p' + i], targets: ['t' + i] });
  }
  return JSON.stringify(g);
}

if (process.argv.includes('--child')) {
  const a = parseArgs({ child: '', n: '', dist: '', lasm: '' });
  const text = ports(Number(a.n));
  let result;
  let memoryMiB = () => NaN;
  const t = performance.now();
  try {
    let out;
    if (a.child === 'current') {
      const c = loadCurrent(a.dist);
      memoryMiB = c.memoryMiB;
      out = c.backend.layout_json(text, '{}');
    } else {
      const l = await loadLasm(a.lasm, { jspi: false });
      memoryMiB = l.memoryMiB;
      out = await l.layout_json_object(text, '{}');
    }
    result = { s: (performance.now() - t) / 1000, mib: memoryMiB(), sha: createHash('sha256').update(out).digest('hex') };
  } catch (e) {
    result = { err: errorText(e) };
  }
  console.log(JSON.stringify(result));
  process.exit(0);
} else {
  const a = parseArgs({ dist: '', lasm: '', sizes: '5000,8000,10000,12000' });
  for (const n of a.sizes.split(',').map(Number)) {
    const r = {};
    for (const backend of ['current', 'lasm']) {
      const p = spawnSync(process.execPath, [fileURLToPath(import.meta.url), '--child', backend, '--n', String(n), '--dist', a.dist, '--lasm', a.lasm],
        { encoding: 'utf8', timeout: 900000 });
      const last = (p.stdout ?? '').trim().split('\n').pop();
      try { r[backend] = JSON.parse(last); } catch { r[backend] = { err: `exit ${p.status} ${p.signal ?? ''} ${(p.stderr ?? '').slice(-200)}` }; }
    }
    const show = (x) => x.err !== undefined ? `error: ${x.err.slice(0, 160)}` : `ok ${x.s.toFixed(1)} s, Wasm memory ${x.mib.toFixed(0)} MiB`;
    const same = r.current.sha && r.lasm.sha ? (r.current.sha === r.lasm.sha ? ', outputs same' : ', outputs DIFFERENT') : '';
    console.log(`${String(n).padStart(6)} ports: current ${show(r.current)} | lasm ${show(r.lasm)}${same}`);
  }
}
