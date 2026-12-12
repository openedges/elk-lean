// Lasm experiment (docs/wasm-lasm-experiment.md): shared helpers of the comparison scripts — the
// two backends, argument parsing, model lists and TSV files. Runs on Node and Deno.
// SPDX-License-Identifier: EPL-2.0 OR GPL-3.0-or-later
import { readFile, writeFile } from 'node:fs/promises';
import { createRequire } from 'node:module';
import { inspect } from 'node:util';
import path from 'node:path';
import { pathToFileURL } from 'node:url';

const require = createRequire(import.meta.url);

/** `--key value` pairs over `defaults` (every key of `defaults` is a known option). */
export function parseArgs(defaults, argv = globalThis.Deno ? globalThis.Deno.args : process.argv.slice(2)) {
  const a = { ...defaults };
  for (let i = 0; i < argv.length; i++) {
    const k = argv[i].replace(/^--/, '');
    if (!argv[i].startsWith('--') || !(k in a) || i + 1 >= argv.length) throw new Error(`bad argument ${argv[i]}`);
    a[k] = argv[++i];
  }
  return a;
}

/** The message of a thrown value: `Error.message`, else a short inspection of the value. */
export function errorText(e) {
  if (e instanceof Error) return e.message;
  return typeof e === 'string' ? e : inspect(e, { depth: 2, breakLength: Infinity }).slice(0, 300);
}

/** The non-empty lines of a model list. */
export async function readList(file) {
  return (await readFile(file, 'utf8')).split('\n').filter(Boolean);
}

/** A file without its trailing newline (the native CLI ends its output with one). */
export async function readOutput(file) {
  const s = await readFile(file, 'utf8');
  return s.endsWith('\n') ? s.slice(0, -1) : s;
}

/** Rows of a TSV file with a header line, as objects keyed by the header. */
export async function readTsv(file) {
  const [head, ...rows] = (await readFile(file, 'utf8')).split('\n').filter(Boolean);
  const keys = head.split('\t');
  return rows.map((r) => Object.fromEntries(r.split('\t').map((v, i) => [keys[i], v])));
}

/** Writes rows (arrays) under a header (array) as TSV. */
export async function writeTsv(file, header, rows) {
  await writeFile(file, [header, ...rows].map((r) => r.join('\t')).join('\n') + '\n');
}

/**
 * The current elk-lean WASM build (scripts/build_wasm.sh, `<dist>/wasm-node/elk_lean.cjs`): the
 * emscripten module and its synchronous backend (plugins/org.eclipse.elk.wasm/js/elk_lean_api.js;
 * `layout_json` is the object path `elk_lean_layout_json_object`).
 */
export function loadCurrent(dist) {
  const module = require(path.resolve(dist, 'wasm-node/elk_lean.cjs'));
  const backend = module.createBackend();
  return { module, backend, memoryMiB: () => module.wasmMemoryBytes() / 1048576 };
}

/**
 * The lasm edge build of experiments/lasm/api (`<dir>` = its `deno/` output): starts the Lean
 * instance as the generated deno/main.mjs does and returns its default export. A stopped instance
 * (a Wasm trap, the engine's stack overflow, running out of memory) is replaced on the next call,
 * as deno/main.mjs does for a server; `state.restarts` counts the replacements. `jspi: false` runs
 * the program without JSPI stacks (what lasm's browser loader does): Lean then runs on the calling
 * thread's stack, so a Worker's `stackSizeMb` applies.
 */
export async function loadLasm(dir, { jspi = true } = {}) {
  const t0 = performance.now();
  const { default: createProgram } = await import(pathToFileURL(path.resolve(dir, 'lasm/program.mjs')).href);
  const { startLean } = await import(pathToFileURL(path.resolve(dir, 'lasm/edge-start.mjs')).href);
  const wasmModule = await WebAssembly.compile(await readFile(path.resolve(dir, 'lasm/program.wasm')));
  const compileMs = performance.now() - t0;
  const quiet = () => () => {};
  const start = async () => {
    delete globalThis.__lasmDefaultExport;
    const lean = await startLean({ createProgram, wasmModule, env: {}, modules: {}, args: [], jspi,
      exit: () => {}, writers: { 1: quiet(), 2: quiet() } });
    return { lean, api: globalThis.__lasmDefaultExport };
  };
  const t1 = performance.now();
  let cur = await start();
  const state = { restarts: 0, compileMs, startMs: performance.now() - t1 };
  const fn = (name) => async (...args) => {
    if (cur.lean.lasmEdge.stopped) { cur = await start(); state.restarts++; }
    return cur.api[name](...args);
  };
  const memoryMiB = () => {
    const m = cur.lean.wasmMemory ?? cur.lean.HEAPU8?.buffer;
    return m ? (m.buffer ?? m).byteLength / 1048576 : NaN;
  };
  return {
    version: cur.api.version, state, memoryMiB,
    layout_json: fn('layout_json'), layout_json_object: fn('layout_json_object'), convert_elkt: fn('convert_elkt'),
    known_layout_algorithms: fn('known_layout_algorithms'), known_layout_options: fn('known_layout_options'),
    known_layout_categories: fn('known_layout_categories'),
  };
}

/** Process exit on Node and Deno. */
export function exit(code) {
  if (globalThis.Deno) globalThis.Deno.exit(code); else process.exit(code);
}
