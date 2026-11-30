'use strict';
/*
 * Rubik's Cube solver for make.fun bounty rubiks-cube-solver-01.
 * From-scratch Kociemba two-phase algorithm:
 *  - cubie representation, move tables derived at startup from a 3D facelet model
 *  - phase-1 / phase-2 coordinate move tables and pruning tables built at startup
 *  - multi-candidate phase-1 enumeration, optimal phase-2 per candidate,
 *    plus solving the inverse cube; the shortest merged result wins.
 * Deterministic: all search cut-offs are node budgets, never clocks or randomness.
 * Plain JavaScript (Node >= 22 type stripping runs this .ts directly), no deps.
 */
const fs = require('node:fs');

/* ================= facelet geometry (derives the move tables) ================= */
// Face order U,R,F,D,L,B. Facelet index = face*9 + row*3 + col, row-major as
// viewed from outside the face. Each facelet gets a 3D cubie position + normal.
const FACE_AXIS = [
  [0, 1, 0],  // U
  [1, 0, 0],  // R
  [0, 0, 1],  // F
  [0, -1, 0], // D
  [-1, 0, 0], // L
  [0, 0, -1], // B
];
function faceletPos(face, r, c) {
  switch (face) {
    case 0: return [c - 1, 1, r - 1];       // U
    case 1: return [1, 1 - r, 1 - c];       // R
    case 2: return [c - 1, 1 - r, 1];       // F
    case 3: return [c - 1, -1, 1 - r];      // D
    case 4: return [-1, 1 - r, c - 1];      // L
    default: return [1 - c, 1 - r, -1];     // B
  }
}
const FL_POS = [], FL_NRM = [];
for (let f = 0; f < 6; f++)
  for (let r = 0; r < 3; r++)
    for (let c = 0; c < 3; c++) {
      FL_POS.push(faceletPos(f, r, c));
      FL_NRM.push(FACE_AXIS[f]);
    }
function key3(v) { return (v[0] + 1) + (v[1] + 1) * 3 + (v[2] + 1) * 9; }
const FL_LOOKUP = new Map();
for (let i = 0; i < 54; i++) FL_LOOKUP.set(key3(FL_POS[i]) * 27 + key3(FL_NRM[i]), i);
// Rotate v by -90 degrees about unit axis a (right-hand rule): v' = a*(a.v) - (a x v)
function rotCW(v, a) {
  const d = a[0] * v[0] + a[1] * v[1] + a[2] * v[2];
  const cx = a[1] * v[2] - a[2] * v[1];
  const cy = a[2] * v[0] - a[0] * v[2];
  const cz = a[0] * v[1] - a[1] * v[0];
  return [a[0] * d - cx, a[1] * d - cy, a[2] * d - cz];
}
// destOf[i] = index the sticker at i moves to, for a clockwise quarter turn of `face`.
function faceletPerm(face) {
  const a = FACE_AXIS[face];
  const destOf = new Int8Array(54);
  for (let i = 0; i < 54; i++) {
    const p = FL_POS[i];
    if (p[0] * a[0] + p[1] * a[1] + p[2] * a[2] !== 1) { destOf[i] = i; continue; }
    const np = rotCW(p, a), nn = rotCW(FL_NRM[i], a);
    destOf[i] = FL_LOOKUP.get(key3(np) * 27 + key3(nn));
  }
  return destOf;
}
function applyPerm(colors, destOf) {
  const out = new Int8Array(54);
  for (let i = 0; i < 54; i++) out[destOf[i]] = colors[i];
  return out;
}

/* ================= cubie extraction from facelets ================= */
// Corner positions: URF,UFL,ULB,UBR,DFR,DLF,DBL,DRB ; edges: UR,UF,UL,UB,DR,DF,DL,DB,FR,FL,BL,BR
// Facelet tables are derived from the geometry above: a cubie's center is the
// sum of its faces' normals, and its facelet on face f is the sticker there.
const CORNER_COLOR = [
  [0, 1, 2], [0, 2, 4], [0, 4, 5], [0, 5, 1],
  [3, 2, 1], [3, 4, 2], [3, 5, 4], [3, 1, 5],
];
const EDGE_COLOR = [
  [0, 1], [0, 2], [0, 4], [0, 5], [3, 1], [3, 2],
  [3, 4], [3, 5], [2, 1], [2, 4], [5, 4], [5, 1],
];
function faceletsFor(colorFaces) {
  const center = [0, 0, 0];
  for (const f of colorFaces) {
    center[0] += FACE_AXIS[f][0];
    center[1] += FACE_AXIS[f][1];
    center[2] += FACE_AXIS[f][2];
  }
  return colorFaces.map((f) => FL_LOOKUP.get(key3(center) * 27 + key3(FACE_AXIS[f])));
}
const CORNER_FACELET = CORNER_COLOR.map(faceletsFor);
const EDGE_FACELET = EDGE_COLOR.map(faceletsFor);
function cubieFromFacelets(colors) {
  const cp = new Int8Array(8), co = new Int8Array(8);
  const ep = new Int8Array(12), eo = new Int8Array(12);
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    for (; ori < 3; ori++) {
      const col = colors[CORNER_FACELET[i][ori]];
      if (col === 0 || col === 3) break;
    }
    co[i] = ori;
    const c1 = colors[CORNER_FACELET[i][(ori + 1) % 3]];
    const c2 = colors[CORNER_FACELET[i][(ori + 2) % 3]];
    for (let j = 0; j < 8; j++)
      if (CORNER_COLOR[j][1] === c1 && CORNER_COLOR[j][2] === c2) { cp[i] = j; break; }
  }
  for (let i = 0; i < 12; i++) {
    for (let ori = 0; ori < 2; ori++) {
      const c1 = colors[EDGE_FACELET[i][ori]];
      const c2 = colors[EDGE_FACELET[i][(ori + 1) % 2]];
      let found = false;
      for (let j = 0; j < 12; j++)
        if (EDGE_COLOR[j][0] === c1 && EDGE_COLOR[j][1] === c2) { ep[i] = j; eo[i] = ori; found = true; break; }
      if (found) break;
    }
  }
  return { cp, co, ep, eo };
}
// compose(a, b): apply b after a.
function composeCubie(a, b) {
  const cp = new Int8Array(8), co = new Int8Array(8);
  const ep = new Int8Array(12), eo = new Int8Array(12);
  for (let i = 0; i < 8; i++) {
    cp[i] = a.cp[b.cp[i]];
    co[i] = (a.co[b.cp[i]] + b.co[i]) % 3;
  }
  for (let i = 0; i < 12; i++) {
    ep[i] = a.ep[b.ep[i]];
    eo[i] = (a.eo[b.ep[i]] + b.eo[i]) & 1;
  }
  return { cp, co, ep, eo };
}
function inverseCubie(a) {
  const cp = new Int8Array(8), co = new Int8Array(8);
  const ep = new Int8Array(12), eo = new Int8Array(12);
  for (let j = 0; j < 8; j++) {
    const pos = a.cp[j];
    cp[pos] = j;
    co[pos] = (3 - a.co[j]) % 3;
  }
  for (let j = 0; j < 12; j++) {
    const pos = a.ep[j];
    ep[pos] = j;
    eo[pos] = a.eo[j];
  }
  return { cp, co, ep, eo };
}

/* ---- the 18 moves: index = face*3 + kind, kind 0=CW, 1=half, 2=CCW ---- */
const MOVE_CUBIE = [];
{
  const solved = new Int8Array(54);
  for (let i = 0; i < 54; i++) solved[i] = (i / 9) | 0;
  for (let f = 0; f < 6; f++) {
    const q = cubieFromFacelets(applyPerm(solved, faceletPerm(f)));
    const h = composeCubie(q, q);
    const t = composeCubie(h, q);
    MOVE_CUBIE.push(q, h, t);
  }
}
const INV_MOVE = [];
for (let m = 0; m < 18; m++) {
  const f = (m / 3) | 0, k = m % 3;
  INV_MOVE.push(f * 3 + (k === 1 ? 1 : 2 - k));
}
function oppFace(f) { return f < 3 ? f + 3 : f - 3; }

/* in-place apply of a move (scratch arrays, non-reentrant) */
const _tcp = new Int8Array(8), _tep = new Int8Array(12);
const _tco = new Int8Array(8), _teo = new Int8Array(12);
function applyMove(s, m) {
  const mc = MOVE_CUBIE[m];
  for (let i = 0; i < 8; i++) { _tcp[i] = s.cp[mc.cp[i]]; _tco[i] = (s.co[mc.cp[i]] + mc.co[i]) % 3; }
  for (let i = 0; i < 12; i++) { _tep[i] = s.ep[mc.ep[i]]; _teo[i] = (s.eo[mc.ep[i]] + mc.eo[i]) & 1; }
  s.cp.set(_tcp); s.co.set(_tco); s.ep.set(_tep); s.eo.set(_teo);
}

/* ================= coordinates ================= */
const BINOM = [];
for (let n = 0; n <= 12; n++) {
  BINOM.push([]);
  for (let k = 0; k <= 12; k++) {
    if (k > n) BINOM[n].push(0);
    else if (k === 0 || k === n) BINOM[n].push(1);
    else BINOM[n].push(BINOM[n - 1][k - 1] + BINOM[n - 1][k]);
  }
}
function twistCoord(co) { let v = 0; for (let i = 0; i < 7; i++) v = v * 3 + co[i]; return v; }
function flipCoord(eo) { let v = 0; for (let i = 0; i < 11; i++) v = v * 2 + eo[i]; return v; }
const SLICE_GOAL = 494; // positions {8,9,10,11} under the encoding below
function sliceCoord(ep) {
  const p = [];
  for (let i = 0; i < 12; i++) if (ep[i] >= 8) p.push(i);
  return BINOM[p[3]][4] + BINOM[p[2]][3] + BINOM[p[1]][2] + BINOM[p[0]][1];
}
function decodeSlice(coord) {
  const pos = [];
  let rem = coord, maxP = 11;
  for (let k = 4; k >= 1; k--) {
    let p = maxP;
    while (BINOM[p][k] > rem) p--;
    pos.push(p); rem -= BINOM[p][k]; maxP = p - 1;
  }
  return pos.reverse();
}
const FACT = [1, 1, 2, 6, 24, 120, 720, 5040, 40320];
function permCoord(arr, n) { // Lehmer code of arr[0..n-1] (a permutation of 0..n-1)
  let v = 0;
  for (let i = 0; i < n - 1; i++) {
    let cnt = 0;
    for (let j = i + 1; j < n; j++) if (arr[j] < arr[i]) cnt++;
    v += cnt * FACT[n - 1 - i];
  }
  return v;
}
function decodePerm(coord, n) {
  const arr = new Int8Array(n);
  const used = new Uint8Array(n);
  let rem = coord;
  for (let i = 0; i < n; i++) {
    const f = FACT[n - 1 - i];
    let idx = (rem / f) | 0;
    rem -= idx * f;
    let c = -1;
    for (let j = 0; j < n; j++) if (!used[j]) { c++; if (c === idx) { arr[i] = j; used[j] = 1; break; } }
  }
  return arr;
}
function cornerPermCoord(cp) { return permCoord(cp, 8); }
function edgePermCoord(ep) { return permCoord(ep.subarray(0, 8), 8); }
function slicePermCoord(ep) {
  const a = Int8Array.of(ep[8] - 8, ep[9] - 8, ep[10] - 8, ep[11] - 8);
  return permCoord(a, 4);
}

/* ================= move tables for coordinates ================= */
function buildTwistMove() {
  const t = new Int32Array(2187 * 18);
  const co = new Int8Array(8);
  for (let coord = 0; coord < 2187; coord++) {
    let rem = coord, sum = 0;
    for (let i = 6; i >= 0; i--) { co[i] = rem % 3; sum += co[i]; rem = (rem / 3) | 0; }
    co[7] = (3 - (sum % 3)) % 3;
    for (let m = 0; m < 18; m++) {
      const mc = MOVE_CUBIE[m];
      let v = 0;
      for (let i = 0; i < 7; i++) v = v * 3 + ((co[mc.cp[i]] + mc.co[i]) % 3);
      t[coord * 18 + m] = v;
    }
  }
  return t;
}
function buildFlipMove() {
  const t = new Int32Array(2048 * 18);
  const eo = new Int8Array(12);
  for (let coord = 0; coord < 2048; coord++) {
    let sum = 0;
    for (let i = 0; i < 11; i++) { eo[i] = (coord >> (10 - i)) & 1; sum += eo[i]; }
    eo[11] = sum & 1;
    for (let m = 0; m < 18; m++) {
      const mc = MOVE_CUBIE[m];
      let v = 0;
      for (let i = 0; i < 11; i++) v = v * 2 + ((eo[mc.ep[i]] + mc.eo[i]) & 1);
      t[coord * 18 + m] = v;
    }
  }
  return t;
}
function buildSliceMove() {
  const t = new Int32Array(495 * 18);
  const occ = new Int8Array(12);
  for (let coord = 0; coord < 495; coord++) {
    occ.fill(0);
    for (const p of decodeSlice(coord)) occ[p] = 1;
    for (let m = 0; m < 18; m++) {
      const mc = MOVE_CUBIE[m];
      const p = [];
      for (let i = 0; i < 12; i++) if (occ[mc.ep[i]]) p.push(i);
      t[coord * 18 + m] = BINOM[p[3]][4] + BINOM[p[2]][3] + BINOM[p[1]][2] + BINOM[p[0]][1];
    }
  }
  return t;
}
const P2_MOVES = [0, 1, 2, 9, 10, 11, 4, 13, 7, 16]; // U,U2,U',D,D2,D',R2,L2,F2,B2
function buildCornerPermMove() {
  const t = new Int32Array(40320 * 10);
  const ncp = new Int8Array(8);
  for (let coord = 0; coord < 40320; coord++) {
    const cp = decodePerm(coord, 8);
    for (let mi = 0; mi < 10; mi++) {
      const mc = MOVE_CUBIE[P2_MOVES[mi]];
      for (let i = 0; i < 8; i++) ncp[i] = cp[mc.cp[i]];
      t[coord * 10 + mi] = permCoord(ncp, 8);
    }
  }
  return t;
}
function buildEdgePermMove() {
  const t = new Int32Array(40320 * 10);
  const ep = new Int8Array(12), nep = new Int8Array(8);
  for (let coord = 0; coord < 40320; coord++) {
    const p = decodePerm(coord, 8);
    for (let i = 0; i < 8; i++) ep[i] = p[i];
    for (let i = 8; i < 12; i++) ep[i] = i;
    for (let mi = 0; mi < 10; mi++) {
      const mc = MOVE_CUBIE[P2_MOVES[mi]];
      for (let i = 0; i < 8; i++) nep[i] = ep[mc.ep[i]];
      t[coord * 10 + mi] = permCoord(nep, 8);
    }
  }
  return t;
}
function buildSlicePermMove() {
  const t = new Int32Array(24 * 10);
  const ep = new Int8Array(12), a = new Int8Array(4);
  for (let coord = 0; coord < 24; coord++) {
    const p = decodePerm(coord, 4);
    for (let i = 0; i < 8; i++) ep[i] = i;
    for (let i = 0; i < 4; i++) ep[8 + i] = p[i] + 8;
    for (let mi = 0; mi < 10; mi++) {
      const mc = MOVE_CUBIE[P2_MOVES[mi]];
      for (let i = 0; i < 4; i++) a[i] = ep[mc.ep[8 + i]] - 8;
      t[coord * 10 + mi] = permCoord(a, 4);
    }
  }
  return t;
}

/* ================= pruning tables (BFS from goal) ================= */
function buildPruning(sizeA, sizeB, tableA, tableB, nMoves, goalA, goalB) {
  const size = sizeA * sizeB;
  const dist = new Int8Array(size).fill(-1);
  const queue = new Int32Array(size);
  let qh = 0, qt = 0;
  const start = goalA * sizeB + goalB;
  dist[start] = 0; queue[qt++] = start;
  while (qh < qt) {
    const cur = queue[qh++];
    const a = (cur / sizeB) | 0, b = cur % sizeB;
    const d = dist[cur] + 1;
    const aOff = a * nMoves, bOff = b * nMoves;
    for (let m = 0; m < nMoves; m++) {
      const nidx = tableA[aOff + m] * sizeB + tableB[bOff + m];
      if (dist[nidx] < 0) { dist[nidx] = d; queue[qt++] = nidx; }
    }
  }
  return dist;
}

const twistMove = buildTwistMove();
const flipMove = buildFlipMove();
const sliceMove = buildSliceMove();
const cpMove = buildCornerPermMove();
const epMove = buildEdgePermMove();
const spMove = buildSlicePermMove();
const pruneTS = buildPruning(2187, 495, twistMove, sliceMove, 18, 0, SLICE_GOAL);
const pruneFS = buildPruning(2048, 495, flipMove, sliceMove, 18, 0, SLICE_GOAL);
const pruneTF = buildPruning(2187, 2048, twistMove, flipMove, 18, 0, 0);
const pruneCPSP = buildPruning(40320, 24, cpMove, spMove, 10, 0, 0);
const pruneEPSP = buildPruning(40320, 24, epMove, spMove, 10, 0, 0);

/* ================= searches ================= */
function h1(s) {
  const sl = sliceCoord(s.ep);
  const tw = twistCoord(s.co), fl = flipCoord(s.eo);
  return Math.max(pruneTS[tw * 495 + sl], pruneFS[fl * 495 + sl], pruneTF[tw * 2048 + fl]);
}
function h2(s) {
  const sp = slicePermCoord(s.ep);
  return Math.max(pruneCPSP[cornerPermCoord(s.cp) * 24 + sp], pruneEPSP[edgePermCoord(s.ep) * 24 + sp]);
}
function isPhase1Goal(s) {
  return twistCoord(s.co) === 0 && flipCoord(s.eo) === 0 && sliceCoord(s.ep) === SLICE_GOAL;
}
function snapshot(s, path) {
  return {
    state: { cp: Int8Array.from(s.cp), co: Int8Array.from(s.co), ep: Int8Array.from(s.ep), eo: Int8Array.from(s.eo) },
    moves: path.slice(),
  };
}
const path1 = [];
function dfs1(s, depth, lastFace, budget, collect, limit) {
  if (budget.nodes <= 0 || collect.length >= limit) return;
  budget.nodes--;
  const sl = sliceCoord(s.ep);
  const tw = twistCoord(s.co), fl = flipCoord(s.eo);
  const h = Math.max(pruneTS[tw * 495 + sl], pruneFS[fl * 495 + sl], pruneTF[tw * 2048 + fl]);
  if (h > depth) return;
  if (h === 0) { collect.push(snapshot(s, path1)); return; }
  if (depth === 0) return;
  for (let m = 0; m < 18; m++) {
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (lastFace >= 0 && face === oppFace(lastFace) && face < lastFace) continue;
    applyMove(s, m);
    path1.push(m);
    dfs1(s, depth - 1, face, budget, collect, limit);
    path1.pop();
    applyMove(s, INV_MOVE[m]);
    if (budget.nodes <= 0 || collect.length >= limit) return;
  }
}
function collectPhase1(state, maxExtraDepth, budget, limit) {
  const collect = [];
  const start = { cp: Int8Array.from(state.cp), co: Int8Array.from(state.co), ep: Int8Array.from(state.ep), eo: Int8Array.from(state.eo) };
  const lb = h1(start);
  const maxDepth = Math.min(lb + maxExtraDepth, 14);
  for (let depth = lb; depth <= maxDepth; depth++) {
    dfs1(start, depth, -1, budget, collect, limit);
    if (collect.length >= limit || budget.nodes <= 0) break;
  }
  return collect;
}
const path2 = [];
function dfs2(s, depth, lastFace, budget) {
  if (budget.nodes <= 0) return false;
  budget.nodes--;
  const sp = slicePermCoord(s.ep);
  const h = Math.max(pruneCPSP[cornerPermCoord(s.cp) * 24 + sp], pruneEPSP[edgePermCoord(s.ep) * 24 + sp]);
  if (h > depth) return false;
  if (h === 0) return true;
  if (depth === 0) return false;
  for (let mi = 0; mi < 10; mi++) {
    const m = P2_MOVES[mi];
    const face = (m / 3) | 0;
    if (face === lastFace) continue;
    if (lastFace >= 0 && face === oppFace(lastFace) && face < lastFace) continue;
    applyMove(s, m);
    path2.push(m);
    if (dfs2(s, depth - 1, face, budget)) return true;
    path2.pop();
    applyMove(s, INV_MOVE[m]);
    if (budget.nodes <= 0) return false;
  }
  return false;
}
function solvePhase2(state, maxDepth, budget) {
  const s = { cp: Int8Array.from(state.cp), co: Int8Array.from(state.co), ep: Int8Array.from(state.ep), eo: Int8Array.from(state.eo) };
  const lb = h2(s);
  for (let depth = lb; depth <= maxDepth; depth++) {
    path2.length = 0;
    if (dfs2(s, depth, -1, budget)) return path2.slice();
    if (budget.nodes <= 0) return null;
  }
  return null;
}

/* ================= combine helpers ================= */
function moveQuarters(m) { const k = m % 3; return k === 0 ? 1 : k === 1 ? 2 : 3; }
function moveFromQuarters(face, q) { return face * 3 + (q === 1 ? 0 : q === 2 ? 1 : 2); }
function mergeAdjacent(seq) {
  const stack = [];
  for (const m of seq) {
    const face = (m / 3) | 0, q = moveQuarters(m);
    const top = stack[stack.length - 1];
    if (top && top.face === face) {
      const nq = (top.q + q) % 4;
      stack.pop();
      if (nq !== 0) stack.push({ face, q: nq });
    } else stack.push({ face, q });
  }
  return stack.map((x) => moveFromQuarters(x.face, x.q));
}
function invertSequence(seq) {
  const out = [];
  for (let i = seq.length - 1; i >= 0; i--) out.push(INV_MOVE[seq[i]]);
  return out;
}

/* ================= whole-cube rotations (axis relabelling) ================= */
// Two-phase is defined around the U/D axis. Conjugating the cube by a whole-cube
// rotation re-runs the same search around a different axis (F/B or R/L), which
// often yields a shorter solution. If C' = A^-1 * C * A and S' solves C', then
// A * S' * A^-1 solves C, and each conjugated move is again a single face move.
function rotPlus90(v, a) {
  const d = a[0] * v[0] + a[1] * v[1] + a[2] * v[2];
  return [
    a[0] * d + (a[1] * v[2] - a[2] * v[1]),
    a[1] * d + (a[2] * v[0] - a[0] * v[2]),
    a[2] * d + (a[0] * v[1] - a[1] * v[0]),
  ];
}
function rotationCubie(axis) {
  const destOf = new Int8Array(54);
  for (let i = 0; i < 54; i++) {
    const np = rotPlus90(FL_POS[i], axis), nn = rotPlus90(FL_NRM[i], axis);
    destOf[i] = FL_LOOKUP.get(key3(np) * 27 + key3(nn));
  }
  const solved = new Int8Array(54);
  for (let i = 0; i < 54; i++) solved[i] = (i / 9) | 0;
  return cubieFromFacelets(applyPerm(solved, destOf));
}
function cubieEqual(a, b) {
  for (let i = 0; i < 8; i++) if (a.cp[i] !== b.cp[i] || a.co[i] !== b.co[i]) return false;
  for (let i = 0; i < 12; i++) if (a.ep[i] !== b.ep[i] || a.eo[i] !== b.eo[i]) return false;
  return true;
}
const IDENTITY_CUBIE = (() => {
  const cp = new Int8Array(8), co = new Int8Array(8), ep = new Int8Array(12), eo = new Int8Array(12);
  for (let i = 0; i < 8; i++) cp[i] = i;
  for (let i = 0; i < 12; i++) ep[i] = i;
  return { cp, co, ep, eo };
})();
const ROTATIONS = [IDENTITY_CUBIE, rotationCubie([1, 0, 0]), rotationCubie([0, 0, 1])].map((A) => {
  const Ainv = inverseCubie(A);
  const map = [];
  for (let m = 0; m < 18; m++) {
    const target = composeCubie(composeCubie(A, MOVE_CUBIE[m]), Ainv);
    let found = -1;
    for (let j = 0; j < 18; j++) if (cubieEqual(target, MOVE_CUBIE[j])) { found = j; break; }
    map.push(found);
  }
  return { A, Ainv, map };
});
function conjugateCube(A, Ainv, c) {
  return composeCubie(composeCubie(Ainv, c), A);
}

/* ================= per-cube solve ================= */
const CUBE_NODE_BUDGET = 160000000;
const PHASE1_CANDIDATES = 1024;
function solveCube(cubie) {
  let best = null;
  const budget = { nodes: CUBE_NODE_BUDGET };
  for (const rot of ROTATIONS) {
    const relabelled = conjugateCube(rot.A, rot.Ainv, cubie);
    for (const inv of [false, true]) {
      if (best && best.length <= 16) return best;
      if (budget.nodes <= 0) return best;
      const target = inv ? inverseCubie(relabelled) : relabelled;
      const candidates = collectPhase1(target, 7, budget, PHASE1_CANDIDATES);
      const seen = new Set();
      const uniq = [];
      for (const cand of candidates) {
        const key = cand.moves.join(',');
        if (seen.has(key)) continue;
        seen.add(key);
        uniq.push(cand);
      }
      uniq.sort((a, b) => (a.moves.length + h2(a.state)) - (b.moves.length + h2(b.state)));
      for (const cand of uniq) {
        const d1 = cand.moves.length;
        if (best && d1 + h2(cand.state) >= best.length) continue;
        const cap = best ? Math.min(best.length - d1 - 1, 18) : 18;
        if (cap < h2(cand.state)) continue;
        const seq2 = solvePhase2(cand.state, cap, budget);
        if (seq2) {
          let full = cand.moves.concat(seq2);
          if (inv) full = invertSequence(full);
          full = mergeAdjacent(full);
          full = full.map((m) => rot.map[m]);
          if (!best || full.length < best.length) best = full;
          if (best.length <= 16) return best;
        }
        if (budget.nodes <= 0) return best;
      }
    }
  }
  return best;
}

/* ================= I/O ================= */
const FACE_LETTERS = 'URFDLB';
function parseFacelets(text) {
  const chars = text.replace(/[^URFDLB]/g, '').slice(0, 54);
  if (chars.length < 54) return null;
  const colors = new Int8Array(54);
  for (let i = 0; i < 54; i++) colors[i] = FACE_LETTERS.indexOf(chars[i]);
  return cubieFromFacelets(colors);
}
function moveName(m) {
  const face = FACE_LETTERS[(m / 3) | 0], k = m % 3;
  return face + (k === 1 ? '2' : k === 2 ? "'" : '');
}
function main() {
  for (let n = 1; n <= 10; n++) {
    const id = 'i' + String(n).padStart(3, '0');
    let text;
    try { text = fs.readFileSync('/input/' + id + '/cube.txt', 'utf8'); } catch (e) { continue; }
    const cubie = parseFacelets(text);
    if (!cubie) continue;
    const sol = solveCube(cubie);
    if (!sol) continue;
    fs.mkdirSync('/output/' + id, { recursive: true });
    fs.writeFileSync('/output/' + id + '/solution.txt', sol.map(moveName).join(' '), 'utf8');
  }
}
main();
