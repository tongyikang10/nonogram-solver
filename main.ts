// Nonogram solver: exact line solving by DP over block placements, propagation
// to a fixed point, probing with intersection (try a cell both ways: a
// contradiction fixes the other value, and cells both branches agree on are
// fixed too), then depth-first search that probes at every node and branches
// on the cell whose two values both propagate furthest. On big puzzles, where
// line solving alone deduces almost nothing, a belief-propagation phase runs
// first: weighted line-counting DP gives per-cell fill marginals, the most
// confident cells are fixed in batches (verified by probing, with
// backtracking on contradiction), and the exact search finishes the rest.
// All budgets are counted in work units (line-solve calls, BP line passes
// charged at 3), never the clock, so two executions write the same bytes.
// Written from scratch for make.fun's nonogram bounty.
import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';

const UNKNOWN = 0, FILLED = 1, EMPTY = 2;
let WORK = 0; // line-solve call counter (the work budget unit)

function readPuzzle(text) {
  const lines = text.trim().split('\n');
  const [width, height] = lines[0].trim().split(/\s+/).map(Number);
  const clue = (l) => {
    const t = l.trim();
    return t === '0' || t === '' ? [] : t.split(/\s+/).map(Number);
  };
  const rows = lines.slice(1, 1 + height).map(clue);
  const cols = lines.slice(1 + height, 1 + height + width).map(clue);
  const mk = (blocks) => {
    const base = new Int32Array(blocks.length + 1);
    for (let j = 0; j < blocks.length; j++) base[j + 1] = base[j] + blocks[j] + 1;
    return { blocks, base, S: base[blocks.length] + 1, k: blocks.length };
  };
  return { width, height, rows, cols, rowA: rows.map(mk), colA: cols.map(mk) };
}

// Exact line deduction via forward/backward reachability on the block
// automaton. States (j, r): r=0 between blocks (next block j), 1..b[j] inside
// block j. Returns false on contradiction; out[pos] gets deduced values.
function lineDeduce(A, cells, n, out, FWD, BWD) {
  WORK++;
  const { blocks, base, S, k } = A;
  FWD.fill(0, 0, (n + 1) * S);
  BWD.fill(0, 0, (n + 1) * S);
  FWD[0] = 1;
  for (let pos = 0; pos < n; pos++) {
    const c = cells[pos], ro = pos * S, no = ro + S;
    for (let j = 0; j <= k; j++) {
      const b = j < k ? blocks[j] : 0, bj = base[j];
      for (let r = 0; r <= b; r++) {
        if (!FWD[ro + bj + r]) continue;
        if (r === 0) {
          if (c !== FILLED) FWD[no + bj] = 1;
          if (c !== EMPTY && j < k) FWD[no + bj + 1] = 1;
        } else if (r < b) {
          if (c !== EMPTY) FWD[no + bj + r + 1] = 1;
        } else {
          if (c !== FILLED) FWD[no + base[j + 1]] = 1;
        }
      }
    }
  }
  const eo = n * S;
  const acc1 = base[k], acc2 = k > 0 ? base[k - 1] + blocks[k - 1] : -1;
  if (!FWD[eo + acc1] && (acc2 < 0 || !FWD[eo + acc2])) return false;
  BWD[eo + acc1] = 1;
  if (acc2 >= 0) BWD[eo + acc2] = 1;
  for (let pos = n - 1; pos >= 0; pos--) {
    const c = cells[pos], ro = pos * S, no = ro + S;
    for (let j = 0; j <= k; j++) {
      const b = j < k ? blocks[j] : 0, bj = base[j];
      for (let r = 0; r <= b; r++) {
        let ok = 0;
        if (r === 0) {
          if (c !== FILLED && BWD[no + bj]) ok = 1;
          else if (c !== EMPTY && j < k && BWD[no + bj + 1]) ok = 1;
        } else if (r < b) {
          if (c !== EMPTY && BWD[no + bj + r + 1]) ok = 1;
        } else {
          if (c !== FILLED && BWD[no + base[j + 1]]) ok = 1;
        }
        BWD[ro + bj + r] = ok;
      }
    }
  }
  for (let pos = 0; pos < n; pos++) {
    if (cells[pos] !== UNKNOWN) { out[pos] = 0; continue; }
    const ro = pos * S, no = ro + S;
    let canFill = false, canEmpty = false;
    for (let j = 0; j <= k && !(canFill && canEmpty); j++) {
      const b = j < k ? blocks[j] : 0, bj = base[j];
      for (let r = 0; r <= b; r++) {
        if (!FWD[ro + bj + r]) continue;
        if (r === 0) {
          if (BWD[no + bj]) canEmpty = true;
          if (j < k && BWD[no + bj + 1]) canFill = true;
        } else if (r < b) {
          if (BWD[no + bj + r + 1]) canFill = true;
        } else {
          if (BWD[no + base[j + 1]]) canEmpty = true;
        }
      }
    }
    if (!canFill && !canEmpty) return false;
    out[pos] = canFill && !canEmpty ? FILLED : canEmpty && !canFill ? EMPTY : 0;
  }
  return true;
}

function propagate(p, grid, seedLines, sc) {
  const W = p.width, H = p.height;
  const inQ = sc.inQ, queue = sc.queue;
  queue.length = 0;
  inQ.fill(0);
  const push = (id) => { if (!inQ[id]) { inQ[id] = 1; queue.push(id); } };
  if (seedLines) for (const id of seedLines) push(id);
  else for (let i = 0; i < H + W; i++) push(i);
  const { lineCells, ded, FWD, BWD } = sc;
  let head = 0;
  while (head < queue.length) {
    const id = queue[head++];
    inQ[id] = 0;
    if (id < H) {
      const off = id * W;
      for (let x = 0; x < W; x++) lineCells[x] = grid[off + x];
      if (!lineDeduce(p.rowA[id], lineCells, W, ded, FWD, BWD)) return 'contradiction';
      for (let x = 0; x < W; x++) if (ded[x] && grid[off + x] === UNKNOWN) { grid[off + x] = ded[x]; push(H + x); }
    } else {
      const x = id - H;
      for (let y = 0; y < H; y++) lineCells[y] = grid[y * W + x];
      if (!lineDeduce(p.colA[x], lineCells, H, ded, FWD, BWD)) return 'contradiction';
      for (let y = 0; y < H; y++) if (ded[y] && grid[y * W + x] === UNKNOWN) { grid[y * W + x] = ded[y]; push(y); }
    }
  }
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) return 'stuck';
  return 'solved';
}

function countUnknown(grid) {
  let c = 0;
  for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) c++;
  return c;
}

function makeScratch(p) {
  const maxN = Math.max(p.width, p.height);
  let maxS = 0;
  for (const A of [...p.rowA, ...p.colA]) maxS = Math.max(maxS, A.S);
  return {
    lineCells: new Int8Array(maxN),
    ded: new Int8Array(maxN),
    FWD: new Uint8Array((maxN + 1) * maxS),
    BWD: new Uint8Array((maxN + 1) * maxS),
    inQ: new Uint8Array(p.width + p.height),
    queue: [],
  };
}

// Belief propagation on the row/column factor graph. For one line, the
// forward/backward DP over the block automaton is weighted by the incoming
// per-cell messages (wF/wE from the perpendicular lines); the outgoing
// message for a cell is the total weight of placements filling / emptying
// it. Layers are renormalized to avoid underflow. Charged 3 work units.
function lineBP(A, cells, n, wF, wE, mF, mE, F, B) {
  WORK += 3;
  const { blocks, base, S, k } = A;
  F.fill(0, 0, (n + 1) * S);
  B.fill(0, 0, (n + 1) * S);
  F[0] = 1;
  for (let pos = 0; pos < n; pos++) {
    const c = cells[pos], ro = pos * S, no = ro + S;
    const wf = c === EMPTY ? 0 : wF[pos], we = c === FILLED ? 0 : wE[pos];
    for (let j = 0; j <= k; j++) {
      const b = j < k ? blocks[j] : 0, bj = base[j];
      for (let r = 0; r <= b; r++) {
        const v = F[ro + bj + r];
        if (!v) continue;
        if (r === 0) {
          F[no + bj] += v * we;
          if (j < k) F[no + bj + 1] += v * wf;
        } else if (r < b) {
          F[no + bj + r + 1] += v * wf;
        } else {
          F[no + base[j + 1]] += v * we;
        }
      }
    }
    let mx = 0;
    for (let s = 0; s < S; s++) if (F[no + s] > mx) mx = F[no + s];
    if (mx > 0) for (let s = 0; s < S; s++) F[no + s] /= mx;
  }
  const eo = n * S;
  const acc1 = base[k], acc2 = k > 0 ? base[k - 1] + blocks[k - 1] : -1;
  B[eo + acc1] = 1;
  if (acc2 >= 0) B[eo + acc2] = 1;
  for (let pos = n - 1; pos >= 0; pos--) {
    const c = cells[pos], ro = pos * S, no = ro + S;
    const wf = c === EMPTY ? 0 : wF[pos], we = c === FILLED ? 0 : wE[pos];
    for (let j = 0; j <= k; j++) {
      const b = j < k ? blocks[j] : 0, bj = base[j];
      for (let r = 0; r <= b; r++) {
        let v = 0;
        if (r === 0) {
          v += we * B[no + bj];
          if (j < k) v += wf * B[no + bj + 1];
        } else if (r < b) {
          v += wf * B[no + bj + r + 1];
        } else {
          v += we * B[no + base[j + 1]];
        }
        B[ro + bj + r] = v;
      }
    }
    let mx = 0;
    for (let s = 0; s < S; s++) if (B[ro + s] > mx) mx = B[ro + s];
    if (mx > 0) for (let s = 0; s < S; s++) B[ro + s] /= mx;
  }
  for (let pos = 0; pos < n; pos++) {
    const c = cells[pos], ro = pos * S, no = ro + S;
    let mf = 0, me = 0;
    for (let j = 0; j <= k; j++) {
      const b = j < k ? blocks[j] : 0, bj = base[j];
      for (let r = 0; r <= b; r++) {
        const fv = F[ro + bj + r];
        if (!fv) continue;
        if (r === 0) {
          me += fv * B[no + bj];
          if (j < k) mf += fv * B[no + bj + 1];
        } else if (r < b) {
          mf += fv * B[no + bj + r + 1];
        } else {
          me += fv * B[no + base[j + 1]];
        }
      }
    }
    if (c === FILLED) me = 0;
    if (c === EMPTY) mf = 0;
    mF[pos] = mf; mE[pos] = me;
  }
}

function makeBP(p) {
  const W = p.width, H = p.height;
  const maxN = Math.max(W, H);
  let maxS = 0;
  for (const A of [...p.rowA, ...p.colA]) maxS = Math.max(maxS, A.S);
  const F = new Float64Array((maxN + 1) * maxS);
  const B = new Float64Array((maxN + 1) * maxS);
  const cells = new Int8Array(maxN);
  const wF = new Float64Array(maxN), wE = new Float64Array(maxN);
  const mF = new Float64Array(maxN), mE = new Float64Array(maxN);
  const rowMsg = new Float64Array(W * H).fill(0.5);
  const colMsg = new Float64Array(W * H).fill(0.5);
  const damp = 0.5;
  // Runs `iters` damped BP sweeps (messages persist across calls, so later
  // calls warm-start) and returns per-cell fill marginals.
  function iterate(grid, iters) {
    for (let i = 0; i < W * H; i++) {
      if (grid[i] === FILLED) { rowMsg[i] = 1; colMsg[i] = 1; }
      else if (grid[i] === EMPTY) { rowMsg[i] = 0; colMsg[i] = 0; }
    }
    for (let it = 0; it < iters; it++) {
      for (let y = 0; y < H; y++) {
        for (let x = 0; x < W; x++) {
          const i = y * W + x;
          cells[x] = grid[i];
          wF[x] = colMsg[i]; wE[x] = 1 - colMsg[i];
        }
        lineBP(p.rowA[y], cells, W, wF, wE, mF, mE, F, B);
        for (let x = 0; x < W; x++) {
          const i = y * W + x;
          if (grid[i] !== UNKNOWN) continue;
          const s = mF[x] + mE[x];
          const nm = s > 0 ? mF[x] / s : 0.5;
          rowMsg[i] = rowMsg[i] * damp + nm * (1 - damp);
        }
      }
      for (let x = 0; x < W; x++) {
        for (let y = 0; y < H; y++) {
          const i = y * W + x;
          cells[y] = grid[i];
          wF[y] = rowMsg[i]; wE[y] = 1 - rowMsg[i];
        }
        lineBP(p.colA[x], cells, H, wF, wE, mF, mE, F, B);
        for (let y = 0; y < H; y++) {
          const i = y * W + x;
          if (grid[i] !== UNKNOWN) continue;
          const s = mF[y] + mE[y];
          const nm = s > 0 ? mF[y] / s : 0.5;
          colMsg[i] = colMsg[i] * damp + nm * (1 - damp);
        }
      }
    }
    const marg = new Float64Array(W * H);
    for (let i = 0; i < W * H; i++) {
      if (grid[i] === FILLED) { marg[i] = 1; continue; }
      if (grid[i] === EMPTY) { marg[i] = 0; continue; }
      const a = rowMsg[i] * colMsg[i], b = (1 - rowMsg[i]) * (1 - colMsg[i]);
      marg[i] = a + b > 0 ? a / (a + b) : 0.5;
    }
    return marg;
  }
  return { iterate };
}

function solve(p, budget) {
  const sc = makeScratch(p);
  const W = p.width, H = p.height;
  const startWork = WORK;
  const over = () => WORK - startWork > budget;
  let grid = new Int8Array(W * H);
  if (propagate(p, grid, null, sc) !== 'stuck') return grid;

  function trial(g, idx, v) {
    const g2 = g.slice();
    g2[idx] = v;
    const y = Math.floor(idx / W), x = idx % W;
    const st = propagate(p, g2, [y, H + x], sc);
    return { status: st, grid: g2 };
  }

  // One probing pass over unknown cells (in index order): fix cells by
  // contradiction or by agreement of both branches. Also tracks the cell
  // whose two values both resolve the most, for branching.
  function probePass(g, maxCells) {
    let fixed = 0, bestIdx = -1, bestScore = -1, bestFirst = FILLED;
    const before = countUnknown(g);
    let tried = 0;
    for (let idx = 0; idx < g.length; idx++) {
      if (g[idx] !== UNKNOWN) continue;
      if (over()) break;
      if (++tried > maxCells) break;
      const tf = trial(g, idx, FILLED);
      if (tf.status === 'solved') { g.set(tf.grid); return { solved: true, fixed, bestIdx, bestFirst }; }
      const te = trial(g, idx, EMPTY);
      if (te.status === 'solved') { g.set(te.grid); return { solved: true, fixed, bestIdx, bestFirst }; }
      if (tf.status === 'contradiction' && te.status === 'contradiction') return { dead: true, fixed, bestIdx, bestFirst };
      if (tf.status === 'contradiction') { g.set(te.grid); fixed++; continue; }
      if (te.status === 'contradiction') { g.set(tf.grid); fixed++; continue; }
      const gainF = before - countUnknown(tf.grid), gainE = before - countUnknown(te.grid);
      const score = Math.min(gainF, gainE) * 1000 + Math.max(gainF, gainE);
      if (score > bestScore) { bestScore = score; bestIdx = idx; bestFirst = gainF >= gainE ? FILLED : EMPTY; }
      let added = false;
      for (let i = 0; i < g.length; i++) {
        if (g[i] === UNKNOWN && tf.grid[i] !== UNKNOWN && tf.grid[i] === te.grid[i]) { g[i] = tf.grid[i]; added = true; fixed++; }
      }
      if (added) {
        const st = propagate(p, g, null, sc);
        if (st === 'solved') return { solved: true, fixed, bestIdx, bestFirst };
        if (st === 'contradiction') return { dead: true, fixed, bestIdx, bestFirst };
      }
    }
    return { solved: countUnknown(g) === 0, fixed, bestIdx, bestFirst };
  }

  function dfs(g, depth) {
    let cur = g;
    for (;;) {
      if (over()) return null;
      // At the root probe every cell; deeper, probe a bounded prefix.
      const r = probePass(cur, depth === 0 ? Infinity : 48);
      if (r.solved) return cur;
      if (r.dead) return null;
      if (r.fixed > 0) continue;
      let idx = r.bestIdx;
      if (idx < 0) { for (let i = 0; i < cur.length; i++) if (cur[i] === UNKNOWN) { idx = i; break; } }
      if (idx < 0) return cur;
      for (const v of [r.bestFirst, r.bestFirst === FILLED ? EMPTY : FILLED]) {
        const t = trial(cur, idx, v);
        if (t.status === 'solved') return t.grid;
        if (t.status === 'stuck') { const rr = dfs(t.grid, depth + 1); if (rr) return rr; }
        if (over()) return null;
      }
      return null;
    }
  }

  // BP decimation phase for big puzzles: fix the most confident cells in
  // batches, verify each batch by probing, backtrack (splitting batches down
  // to single cells, flipping the last one) on contradiction, and hand the
  // reduced puzzle to the exact DFS once few unknowns remain.
  if (W * H > 900) {
    const bp = makeBP(p);
    let marg = bp.iterate(grid, 40);
    const stack = []; // {snap, cells:[[idx,val],...]}
    let backtracks = 0, rounds = 0;
    const FINISH = 500;
    function backtrack() {
      backtracks++;
      while (stack.length) {
        const top = stack.pop();
        grid = top.snap;
        if (top.cells.length === 1) {
          const [i, v] = top.cells[0];
          grid[i] = v === FILLED ? EMPTY : FILLED;
          const y = Math.floor(i / W), x = i % W;
          if (propagate(p, grid, [y, H + x], sc) !== 'contradiction') { marg = bp.iterate(grid, 8); return true; }
        } else {
          const [i, v] = top.cells[0];
          stack.push({ snap: grid.slice(), cells: [[i, v]] });
          grid[i] = v;
          const y = Math.floor(i / W), x = i % W;
          if (propagate(p, grid, [y, H + x], sc) !== 'contradiction') { marg = bp.iterate(grid, 8); return true; }
        }
      }
      return false;
    }
    while (!over() && backtracks <= 300 && rounds <= 300) {
      rounds++;
      const unk = countUnknown(grid);
      if (unk === 0) break;
      if (unk <= FINISH) {
        const r = dfs(grid, 0);
        if (r) { grid = r; break; }
        if (!backtrack()) break;
        continue;
      }
      const batch = [];
      for (let i = 0; i < grid.length; i++) {
        if (grid[i] === UNKNOWN && Math.abs(marg[i] - 0.5) >= 0.42) batch.push(i);
      }
      batch.sort((a, b) => Math.abs(marg[b] - 0.5) - Math.abs(marg[a] - 0.5));
      let take = batch.slice(0, Math.max(1, Math.min(250, batch.length)));
      if (take.length === 0) {
        let bestIdx = -1, bestConf = -1;
        for (let i = 0; i < grid.length; i++) {
          if (grid[i] !== UNKNOWN) continue;
          const conf = Math.abs(marg[i] - 0.5);
          if (conf > bestConf) { bestConf = conf; bestIdx = i; }
        }
        if (bestIdx < 0) break;
        if (bestConf < 0.05) {
          marg = bp.iterate(grid, 20);
          let c2 = -1;
          for (let i = 0; i < grid.length; i++) if (grid[i] === UNKNOWN) c2 = Math.max(c2, Math.abs(marg[i] - 0.5));
          if (c2 < 0.05) { const r = dfs(grid, 0); if (r) grid = r; break; }
          continue;
        }
        take = [bestIdx];
      }
      stack.push({ snap: grid.slice(), cells: take.map((i) => [i, marg[i] >= 0.5 ? FILLED : EMPTY]) });
      for (const [i, v] of stack[stack.length - 1].cells) grid[i] = v;
      const st = propagate(p, grid, null, sc);
      if (st === 'contradiction') { if (!backtrack()) break; continue; }
      if (st === 'solved') break;
      const pr = probePass(grid, 64);
      if (pr.dead) { if (!backtrack()) break; continue; }
      if (pr.solved) break;
      marg = bp.iterate(grid, 8);
    }
    if (countUnknown(grid) === 0) return grid;
  }

  return dfs(grid, 0) ?? grid;
}

const ids = readdirSync(I).sort();
const puzzles = ids.map((id) => ({ id, p: readPuzzle(readFileSync(join(I, id, 'puzzle.txt'), 'utf8')) }));
// Smallest first, so cheap wins land before big puzzles spend the budget.
// Per-puzzle work budget scales with area; a global cap keeps the whole run
// inside the 60 s wall (calibrated locally; deterministic, no clock read).
const order = [...puzzles].sort((a, b) => a.p.width * a.p.height - b.p.width * b.p.height || (a.id < b.id ? -1 : 1));
const GLOBAL_CAP = 600000;
for (const { id, p } of order) {
  const area = p.width * p.height;
  let budget = Math.round(15000 + area * 55);
  const remaining = GLOBAL_CAP - WORK;
  if (budget > remaining) budget = Math.max(3000, remaining);
  const grid = solve(p, budget);
  const out = [];
  for (let y = 0; y < p.height; y++) {
    let row = '';
    for (let x = 0; x < p.width; x++) row += grid[y * p.width + x] === FILLED ? '#' : '.';
    out.push(row);
  }
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), out.join('\n') + '\n');
}
