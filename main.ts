// rubiks-solver: a two-phase (Kociemba) Rubik's Cube solver that hunts for SHORT solutions.
//
// Why this beats a plain two-phase entry: the house baseline takes the FIRST solution its search
// finds (at most 22 moves). This solver instead treats the two-phase search as an anytime
// optimiser, budgeted by node counts (never the clock, so two runs of the same set answer byte
// for byte the same):
//   1. it keeps searching after its first solution for shorter ones;
//   2. it searches the cube under whole-cube rotations that put a different axis on the U/D
//      phase-1 axis (the phase-1 subgroup differs per axis, so the decompositions differ), and
//      on the inverse cube, keeping the best solution found anywhere;
//   3. it tidies the phase boundary: when phase 1 ends in a quarter turn of R, F, L or B and
//      phase 2 opens with the half turn of the same face, the pair merges into one move;
//   4. its pruning is stronger than the classic tables: a flip-by-twist table joins the
//      slice tables in phase 1, and full corner-permutation-by-slice and UD-edge-
//      permutation-by-slice tables join the parity tables in phase 2, whose candidates
//      are tried in order of increasing lower bound;
//   5. phase 2 ends in a meet-in-the-middle table: every G1 state within 7 phase-2 moves
//      of solved (883,485 states, breadth-first at startup) is hashed with its exact
//      distance and first solving move, so the last 7 moves of any phase 2 are a lookup.
//
// The two-phase coordinates, move tables and pruning tables follow Herbert Kociemba's algorithm
// as implemented by cubejs 1.3.2 (MIT; see NOTICE), reworked here on typed arrays with a
// different driver. Tables are generated at startup; nothing is read but /input (and /bot).
//
// I/O (the starter's contract): instances are the sorted entries of $MAKEFUN_INPUT_DIR (default
// /input); instance <id> holds cube.txt, a 54-letter facelet string in Kociemba's order (faces
// U, R, F, D, L, B). The answer for <id> is written to $MAKEFUN_OUTPUT_DIR (default
// /output)/<id>/solution.txt as space-separated moves in the half-turn metric (U, U2, U').

import { mkdirSync, readdirSync, readFileSync, writeFileSync } from 'node:fs';
import { join } from 'node:path';

// ============================================================ the cube in cubie form
//
// Corners URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB and edges UR, UF, UL, UB, DR, DF, DL, DB, FR,
// FL, BL, BR, numbered 0..7 and 0..11. A cube is four plain arrays: cp[i] is the corner cubie
// sitting at corner position i, co[i] its twist (0, 1 or 2, measured from the U/D face); ep/eo
// the same for edges, eo a flip bit. A move number is face * 3 + power, face in U R F D L B
// order, power 0 a clockwise quarter turn, 1 a half turn, 2 a counter-clockwise quarter turn.

const FACES = 'URFDLB';
const [URF, UFL, ULB, UBR, DFR, DLF, DBL, DRB] = [0, 1, 2, 3, 4, 5, 6, 7];
const [UR, UF, UL, UB, DR, DF, DL, DB, FR, FL, BL, BR] = [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11];

// The six clockwise quarter turns as cubie permutations and orientation changes.
const QUARTER = [
  { cp: [UBR, URF, UFL, ULB, DFR, DLF, DBL, DRB], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UB, UR, UF, UL, DR, DF, DL, DB, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // U
  { cp: [DFR, UFL, ULB, URF, DRB, DLF, DBL, UBR], co: [2, 0, 0, 1, 1, 0, 0, 2], ep: [FR, UF, UL, UB, BR, DF, DL, DB, DR, FL, BL, UR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // R
  { cp: [UFL, DLF, ULB, UBR, URF, DFR, DBL, DRB], co: [1, 2, 0, 0, 2, 1, 0, 0], ep: [UR, FL, UL, UB, DR, FR, DL, DB, UF, DF, BL, BR], eo: [0, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0] }, // F
  { cp: [URF, UFL, ULB, UBR, DLF, DBL, DRB, DFR], co: [0, 0, 0, 0, 0, 0, 0, 0], ep: [UR, UF, UL, UB, DF, DL, DB, DR, FR, FL, BL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // D
  { cp: [URF, ULB, DBL, UBR, DFR, UFL, DLF, DRB], co: [0, 1, 2, 0, 0, 2, 1, 0], ep: [UR, UF, BL, UB, DR, DF, FL, DB, FR, UL, DL, BR], eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0] }, // L
  { cp: [URF, UFL, UBR, DRB, DFR, DLF, ULB, DBL], co: [0, 0, 1, 2, 0, 0, 2, 1], ep: [UR, UF, UL, BR, DR, DF, DL, BL, FR, FL, UB, DB], eo: [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 1] }, // B
];

type Cubie = { cp: number[]; co: number[]; ep: number[]; eo: number[] };

const solvedCubie = (): Cubie => ({
  cp: [0, 1, 2, 3, 4, 5, 6, 7],
  co: [0, 0, 0, 0, 0, 0, 0, 0],
  ep: [0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11],
  eo: [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
});

/** c := c * m (apply m after c), corners only / edges only / both. */
function mulCorners(c: Cubie, m: Cubie): void {
  const cp = new Array<number>(8);
  const co = new Array<number>(8);
  for (let i = 0; i < 8; i++) {
    const from = m.cp[i];
    cp[i] = c.cp[from];
    co[i] = (c.co[from] + m.co[i]) % 3;
  }
  c.cp = cp;
  c.co = co;
}
function mulEdges(c: Cubie, m: Cubie): void {
  const ep = new Array<number>(12);
  const eo = new Array<number>(12);
  for (let i = 0; i < 12; i++) {
    const from = m.ep[i];
    ep[i] = c.ep[from];
    eo[i] = (c.eo[from] + m.eo[i]) % 2;
  }
  c.ep = ep;
  c.eo = eo;
}
function applyMove(c: Cubie, move: number): void {
  const q = QUARTER[(move / 3) | 0];
  for (let k = 0; k <= move % 3; k++) {
    mulCorners(c, q);
    mulEdges(c, q);
  }
}
const isSolved = (c: Cubie): boolean => {
  for (let i = 0; i < 8; i++) if (c.cp[i] !== i || c.co[i] !== 0) return false;
  for (let i = 0; i < 12; i++) if (c.ep[i] !== i || c.eo[i] !== 0) return false;
  return true;
};

/** The inverse cube: c * invert(c) is solved. */
function invert(c: Cubie): Cubie {
  const inv = solvedCubie();
  for (let i = 0; i < 8; i++) inv.cp[c.cp[i]] = i;
  for (let i = 0; i < 8; i++) inv.co[c.cp[i]] = (3 - c.co[i]) % 3;
  for (let i = 0; i < 12; i++) inv.ep[c.ep[i]] = i;
  for (let i = 0; i < 12; i++) inv.eo[c.ep[i]] = c.eo[i];
  return inv;
}

// ------------------------------------------------------------ facelets <-> cubies

const at = (face: string, n: number) => 9 * FACES.indexOf(face) + n - 1;
const CORNER_FACELET = [
  [at('U', 9), at('R', 1), at('F', 3)], [at('U', 7), at('F', 1), at('L', 3)],
  [at('U', 1), at('L', 1), at('B', 3)], [at('U', 3), at('B', 1), at('R', 3)],
  [at('D', 3), at('F', 9), at('R', 7)], [at('D', 1), at('L', 9), at('F', 7)],
  [at('D', 7), at('B', 9), at('L', 7)], [at('D', 9), at('R', 9), at('B', 7)],
];
const EDGE_FACELET = [
  [at('U', 6), at('R', 2)], [at('U', 8), at('F', 2)], [at('U', 4), at('L', 2)], [at('U', 2), at('B', 2)],
  [at('D', 6), at('R', 8)], [at('D', 2), at('F', 8)], [at('D', 4), at('L', 8)], [at('D', 8), at('B', 8)],
  [at('F', 6), at('R', 4)], [at('F', 4), at('L', 6)], [at('B', 6), at('L', 4)], [at('B', 4), at('R', 6)],
];
const CORNER_HOME = ['URF', 'UFL', 'ULB', 'UBR', 'DFR', 'DLF', 'DBL', 'DRB'];
const EDGE_HOME = ['UR', 'UF', 'UL', 'UB', 'DR', 'DF', 'DL', 'DB', 'FR', 'FL', 'BL', 'BR'];

function cubieFromFacelets(s: string): Cubie | null {
  if (!/^[URFDLB]{54}$/.test(s)) return null;
  for (let i = 0; i < 6; i++) if (s[9 * i + 4] !== FACES[i]) return null;
  const c = solvedCubie();
  const seenC = new Set<number>();
  for (let i = 0; i < 8; i++) {
    let ori = 0;
    while (ori < 3 && s[CORNER_FACELET[i][ori]] !== 'U' && s[CORNER_FACELET[i][ori]] !== 'D') ori++;
    if (ori === 3) return null;
    const want = s[CORNER_FACELET[i][ori]] + s[CORNER_FACELET[i][(ori + 1) % 3]] + s[CORNER_FACELET[i][(ori + 2) % 3]];
    const j = CORNER_HOME.indexOf(want);
    if (j < 0 || seenC.has(j)) return null;
    seenC.add(j);
    c.cp[i] = j;
    c.co[i] = ori;
  }
  const seenE = new Set<number>();
  for (let i = 0; i < 12; i++) {
    const a = s[EDGE_FACELET[i][0]];
    const b = s[EDGE_FACELET[i][1]];
    let j = EDGE_HOME.indexOf(a + b);
    let o = 0;
    if (j < 0) {
      j = EDGE_HOME.indexOf(b + a);
      o = 1;
    }
    if (j < 0 || seenE.has(j)) return null;
    seenE.add(j);
    c.ep[i] = j;
    c.eo[i] = o;
  }
  return faceletsFromCubie(c) === s ? c : null;
}

function faceletsFromCubie(c: Cubie): string {
  const out = new Array<string>(54);
  for (let i = 0; i < 6; i++) out[9 * i + 4] = FACES[i];
  for (let i = 0; i < 8; i++) for (let n = 0; n < 3; n++) out[CORNER_FACELET[i][(n + c.co[i]) % 3]] = CORNER_HOME[c.cp[i]][n];
  for (let i = 0; i < 12; i++) for (let n = 0; n < 2; n++) out[EDGE_FACELET[i][(n + c.eo[i]) % 2]] = EDGE_HOME[c.ep[i]][n];
  return out.join('');
}

const moveName = (m: number): string => FACES[(m / 3) | 0] + ['', '2', "'"][m % 3];

// ============================================================ coordinates
//
// Kociemba's coordinates. Phase 1 drives three of them to zero: twist (corner orientation,
// 3^7 = 2187), flip (edge orientation, 2^11 = 2048) and slice (which four edge positions the
// FR/FL/BL/BR slice edges occupy, C(12,4) = 495; the full FRtoBR coordinate, 495 * 24 = 11880,
// also tracks their order for phase 2). Phase 2 then drives URFtoDLF (the permutation of the
// six U/D-layer corners, 20160), URtoDF (the six U/D edges among the eight U/D positions,
// 20160) and the slice order (24), with the permutation parity (2) matching throughout.

const binom = (n: number, k: number): number => {
  if (k < 0 || n < k) return 0;
  if (k > n - k) k = n - k;
  let s = 1;
  for (let i = n, j = 1; j <= k; i--, j++) {
    s *= i;
    s /= j;
  }
  return s;
};
const fact = (n: number): number => {
  let r = 1;
  for (let i = 2; i <= n; i++) r *= i;
  return r;
};

const twistOf = (c: Cubie): number => {
  let v = 0;
  for (let i = 0; i < 7; i++) v = 3 * v + c.co[i];
  return v;
};
const flipOf = (c: Cubie): number => {
  let v = 0;
  for (let i = 0; i < 11; i++) v = 2 * v + c.eo[i];
  return v;
};
function setTwist(c: Cubie, v: number): void {
  let sum = 0;
  for (let i = 6; i >= 0; i--) {
    c.co[i] = v % 3;
    sum += c.co[i];
    v = (v / 3) | 0;
  }
  c.co[7] = (3 - (sum % 3)) % 3;
}
function setFlip(c: Cubie, v: number): void {
  let sum = 0;
  for (let i = 10; i >= 0; i--) {
    c.eo[i] = v % 2;
    sum += c.eo[i];
    v = (v / 2) | 0;
  }
  c.eo[11] = (2 - (sum % 2)) % 2;
}

/**
 * A permutation coordinate over the cubies lo..hi of the corners or the edges: the index packs
 * the combination rank of the positions those cubies occupy (counted from the front, or from
 * the end when fromEnd) with the factorial-base rank of their order. set() rebuilds a cube
 * whose tracked cubies sit as the index says (untracked positions are left -1; only the
 * tracked arrangement is meaningful, which is all a move table needs).
 */
function permCoord(corners: boolean, lo: number, hi: number, fromEnd = false) {
  const count = hi - lo; // tracked cubies minus one
  const perms = fact(count + 1);
  const top = corners ? 7 : 11;
  const key = corners ? 'cp' : 'ep';
  const scratch: number[] = new Array(count + 1).fill(0);
  return {
    get(c: Cubie): number {
      const perm = c[key];
      let a = 0;
      let x = 0;
      if (fromEnd) {
        for (let j = top; j >= 0; j--) {
          if (lo <= perm[j] && perm[j] <= hi) {
            a += binom(top - j, x + 1);
            scratch[count - x] = perm[j];
            x++;
          }
        }
      } else {
        for (let j = 0; j <= top; j++) {
          if (lo <= perm[j] && perm[j] <= hi) {
            a += binom(j, x + 1);
            scratch[x] = perm[j];
            x++;
          }
        }
      }
      let b = 0;
      for (let j = count; j >= 0; j--) {
        let k = 0;
        while (scratch[j] !== lo + j) {
          // rotate scratch[0..j] left by one
          const t = scratch[0];
          for (let i = 0; i < j; i++) scratch[i] = scratch[i + 1];
          scratch[j] = t;
          k++;
        }
        b = (j + 1) * b + k;
      }
      return a * perms + b;
    },
    set(c: Cubie, index: number): void {
      let b = index % perms;
      let a = (index / perms) | 0;
      const perm = c[key];
      for (let i = 0; i <= top; i++) perm[i] = -1;
      for (let i = 0; i <= count; i++) scratch[i] = i + lo;
      for (let j = 1; j <= count; j++) {
        let k = b % (j + 1);
        b = (b / (j + 1)) | 0;
        while (k-- > 0) {
          // rotate scratch[0..j] right by one
          const t = scratch[j];
          for (let i = j; i > 0; i--) scratch[i] = scratch[i - 1];
          scratch[0] = t;
        }
      }
      let x = count;
      if (fromEnd) {
        for (let j = 0; j <= top; j++) {
          const cb = binom(top - j, x + 1);
          if (a - cb >= 0) {
            perm[j] = scratch[count - x];
            a -= cb;
            x--;
          }
        }
      } else {
        for (let j = top; j >= 0; j--) {
          const cb = binom(j, x + 1);
          if (a - cb >= 0) {
            perm[j] = scratch[x];
            a -= cb;
            x--;
          }
        }
      }
    },
  };
}

const frToBr = permCoord(false, 8, 11, true); // slice edges: combination * 24 + order
const urfToDlf = permCoord(true, 0, 5); // phase-2 corners
const urToDf = permCoord(false, 0, 5); // phase-2 U/D edges (values stay < 20160 in phase 2)
const urToUl = permCoord(false, 0, 2); // UR, UF, UL placement, tracked through phase 1
const ubToDf = permCoord(false, 3, 5); // UB, DR, DF placement, tracked through phase 1
const cornerPerm = permCoord(true, 0, 7); // full corner permutation, 40320
const udEdgePerm = permCoord(false, 0, 7); // UD edges among UD positions (phase 2 only)
const cornerParity = (c: Cubie): number => {
  let s = 0;
  for (let i = 7; i >= 1; i--) for (let j = i - 1; j >= 0; j--) if (c.cp[j] > c.cp[i]) s++;
  return s % 2;
};

// ============================================================ tables
//
// Move tables give each coordinate's value after each of the 18 moves; pruning tables give a
// lower bound on the moves still needed (breadth-first distances over combined coordinates).
// All are built once at startup from the coordinate definitions above.

const N_TWIST = 2187;
const N_FLIP = 2048;
const N_FRTOBR = 11880;
const N_SLICE = 495;
const N_SLICE2 = 24;
const N_URFTODLF = 20160;
const N_URTODF = 20160;

/** Phase 2's move set: U, U2, U', R2, F2, D, D2, D', L2, B2 — the moves that keep G1. */
const MOVES2: number[] = [0, 1, 2, 4, 7, 9, 10, 11, 13, 16];
const IN_MOVES2 = new Uint8Array(18);
for (const m of MOVES2) IN_MOVES2[m] = 1;
/** Whether a move flips the permutation parity (quarter turns do, half turns don't). */
const PARITY_FLIP = new Uint8Array(18);
for (let m = 0; m < 18; m++) PARITY_FLIP[m] = m % 3 === 1 ? 0 : 1;

/** Moves that may follow a move of face `last` (6 = none yet): never the same face twice, and
 *  opposite faces only in the fixed order U before D, R before L, F before B. */
function nextMoves(last: number, phase2: boolean): number[] {
  const out: number[] = [];
  for (let m = 0; m < 18; m++) {
    if (phase2 && !IN_MOVES2[m]) continue;
    const face = (m / 3) | 0;
    if (last === 6 || (face !== last && face !== last - 3)) out.push(m);
  }
  return out;
}
const NEXT1 = Array.from({ length: 7 }, (_, l) => Int8Array.from(nextMoves(l, false)));
const NEXT2 = Array.from({ length: 7 }, (_, l) => Int8Array.from(nextMoves(l, true)));

type Tables = {
  twist: Int32Array;
  flip: Int32Array;
  frToBr: Int32Array;
  urfToDlf: Int32Array;
  urToDf: Int32Array;
  urToUl: Int32Array;
  ubToDf: Int32Array;
  merge: Int32Array;
  pruneSliceFlip: Uint8Array;
  pruneSliceTwist: Uint8Array;
  pruneFlipTwist: Uint8Array;
  pruneSliceUrfParity: Uint8Array;
  pruneSliceUrParity: Uint8Array;
  sliceMove: Int16Array;
  cornerPermT: Int32Array;
  udPermT: Int32Array;
  pruneCornerSlice: Uint8Array;
  pruneUdSlice: Uint8Array;
};

function buildMoveTable(corners: boolean, get: (c: Cubie) => number, set: (c: Cubie, i: number) => void, size: number): Int32Array {
  const table = new Int32Array(size * 18);
  const cube = solvedCubie();
  for (let i = 0; i < size; i++) {
    set(cube, i);
    for (let face = 0; face < 6; face++) {
      for (let k = 0; k < 3; k++) {
        if (corners) mulCorners(cube, QUARTER[face]);
        else mulEdges(cube, QUARTER[face]);
        table[i * 18 + face * 3 + k] = get(cube);
      }
      if (corners) mulCorners(cube, QUARTER[face]);
      else mulEdges(cube, QUARTER[face]);
    }
  }
  return table;
}

// Fast BFS for a product coordinate a*B+b where each part moves by its own table.
function buildPruning2(sizeA: number, sizeB: number, moveA: Int32Array, moveB: Int16Array | Int32Array, moves: number[]): Uint8Array {
  const dist = new Uint8Array(sizeA * sizeB).fill(255);
  dist[0] = 0;
  const queue = new Int32Array(sizeA * sizeB);
  let head = 0, tail = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const i = queue[head++];
    const d = dist[i] + 1;
    const a = (i / sizeB) | 0, b = i % sizeB;
    const a18 = a * 18, b18 = b * 18;
    for (let k = 0; k < moves.length; k++) {
      const m = moves[k];
      const j = moveA[a18 + m] * sizeB + moveB[b18 + m];
      if (dist[j] === 255) { dist[j] = d; queue[tail++] = j; }
    }
  }
  return dist;
}
// Phase-2 pruning: (coord*24+slice)*2+parity over MOVES2.
function buildPruningP2(coordT: Int32Array, frT: Int32Array): Uint8Array {
  const size = N_URFTODLF * 24 * 2;
  const dist = new Uint8Array(size).fill(255);
  dist[0] = 0;
  const queue = new Int32Array(size);
  let head = 0, tail = 0;
  queue[tail++] = 0;
  while (head < tail) {
    const i = queue[head++];
    const d = dist[i] + 1;
    const parity = i & 1;
    const slice = ((i >> 1) % 24);
    const coord = (i / 48) | 0;
    const c18 = coord * 18, s18 = slice * 18;
    for (let k = 0; k < MOVES2.length; k++) {
      const m = MOVES2[k];
      const j = (coordT[c18 + m] * 24 + frT[s18 + m]) * 2 + (parity ^ PARITY_FLIP[m]);
      if (dist[j] === 255) { dist[j] = d; queue[tail++] = j; }
    }
  }
  return dist;
}

let T: Tables;
let Tflip: Int32Array, Ttwist: Int32Array, Tslice: Int16Array;
let PSF: Uint8Array, PST: Uint8Array, PFT: Uint8Array, PSUP: Uint8Array, PSRP: Uint8Array;
let Tur: Int32Array, Turf: Int32Array, Tfr: Int32Array;
let Tcp: Int32Array, Tud: Int32Array, PCS: Uint8Array, PUS: Uint8Array;
let UD_BASE = 0;
// Phase-2 meet-in-the-middle table: BFS from solved over phase-2 moves to depth MITM_D.
// Key (cp*24+fr, ud) in an open-addressing hash; value dist + first solving move.
const MITM_D = 7;
const MITM_SIZE = 1 << 23;
const mitmK1 = new Int32Array(MITM_SIZE).fill(-1);
const mitmK2 = new Int32Array(MITM_SIZE);
const mitmDist = new Uint8Array(MITM_SIZE);
const mitmMove = new Int8Array(MITM_SIZE);
let mitmCount = 0;
function mitmSlot(k1: number, k2: number): number {
  let h = (Math.imul(k1, 2654435761) ^ Math.imul(k2 + 1, 40503)) & (MITM_SIZE - 1);
  while (mitmK1[h] !== -1 && (mitmK1[h] !== k1 || mitmK2[h] !== k2)) h = (h + 1) & (MITM_SIZE - 1);
  return h;
}
function buildMitm(): void {
  const qCp = new Int32Array(2_000_000), qUd = new Int32Array(2_000_000), qFr = new Int8Array(2_000_000), qD = new Uint8Array(2_000_000);
  let head = 0, tail = 0;
  qCp[tail] = 0; qUd[tail] = 0; qFr[tail] = 0; qD[tail] = 0; tail++;
  const s0 = mitmSlot(0, 0); mitmK1[s0] = 0; mitmK2[s0] = 0; mitmDist[s0] = 0; mitmMove[s0] = -1; mitmCount++;
  while (head < tail) {
    const cp = qCp[head], ud = qUd[head], fr = qFr[head], d = qD[head]; head++;
    if (d === MITM_D) continue;
    for (let k = 0; k < MOVES2.length; k++) {
      const m = MOVES2[k];
      const ncp = Tcp[cp * 18 + m], nud = Tud[ud * 18 + m], nfr = Tfr[fr * 18 + m];
      const k1 = ncp * 24 + nfr;
      const slot = mitmSlot(k1, nud);
      if (mitmK1[slot] !== -1) continue;
      mitmK1[slot] = k1; mitmK2[slot] = nud; mitmDist[slot] = d + 1;
      mitmMove[slot] = ((m / 3) | 0) * 3 + [2, 1, 0][m % 3];
      mitmCount++;
      qCp[tail] = ncp; qUd[tail] = nud; qFr[tail] = nfr; qD[tail] = d + 1; tail++;
    }
  }
}
function initTables(): void {
  if (T) return;
  const twist = buildMoveTable(true, twistOf, setTwist, N_TWIST);
  const flip = buildMoveTable(false, flipOf, setFlip, N_FLIP);
  const frToBrT = buildMoveTable(false, (c) => frToBr.get(c), (c, i) => frToBr.set(c, i), N_FRTOBR);
  const urfToDlfT = buildMoveTable(true, (c) => urfToDlf.get(c), (c, i) => urfToDlf.set(c, i), N_URFTODLF);
  const urToDfT = buildMoveTable(false, (c) => urToDf.get(c), (c, i) => urToDf.set(c, i), N_URTODF);
  const urToUlT = buildMoveTable(false, (c) => urToUl.get(c), (c, i) => urToUl.set(c, i), 1320);
  const ubToDfT = buildMoveTable(false, (c) => ubToDf.get(c), (c, i) => ubToDf.set(c, i), 1320);
  const cornerPermT = buildMoveTable(true, (c) => cornerPerm.get(c), (c, i) => cornerPerm.set(c, i), 40320);
  // UD edge perm: coordinate value minus the solved offset, only meaningful in phase 2.
  const udBase = (() => { const c = solvedCubie(); return udEdgePerm.get(c); })();
  UD_BASE = udBase;
  const udPermT = new Int32Array(40320 * 18);
  {
    const c = solvedCubie();
    for (let i = 0; i < 40320; i++) {
      // rebuild a cube whose UD edges sit as rank i says: use permCoord set with offset index
      udEdgePerm.set(c, udBase + i);
      for (let face = 0; face < 6; face++) {
        for (let k = 0; k < 3; k++) {
          mulEdges(c, QUARTER[face]);
          udPermT[i * 18 + face * 3 + k] = udEdgePerm.get(c) - udBase;
        }
        mulEdges(c, QUARTER[face]);
      }
    }
  }

  // merge[x][y]: the URtoDF coordinate of a cube whose UR/UF/UL placement is x and whose
  // UB/DR/DF placement is y, or -1 when the two overlap (impossible after phase 1).
  const merge = new Int32Array(336 * 336).fill(-1);
  {
    const a = solvedCubie();
    const b = solvedCubie();
    for (let x = 0; x < 336; x++) {
      urToUl.set(a, x);
      for (let y = 0; y < 336; y++) {
        ubToDf.set(b, y);
        let ok = true;
        for (let i = 0; i < 12; i++) {
          if (a.ep[i] !== -1) {
            if (b.ep[i] !== -1) {
              ok = false;
              break;
            }
            b.ep[i] = a.ep[i];
          }
        }
        if (ok) merge[x * 336 + y] = urToDf.get(b);
      }
    }
  }

  const all18 = Array.from({ length: 18 }, (_, m) => m);
  const sliceMove = new Int16Array(N_SLICE * 18);
  for (let sl = 0; sl < N_SLICE; sl++)
    for (let m = 0; m < 18; m++) sliceMove[sl * 18 + m] = (frToBrT[sl * 24 * 18 + m] / 24) | 0;
  const pruneSliceFlip = buildPruning2(N_FLIP, N_SLICE, flip, sliceMove, all18);
  const pruneSliceTwist = buildPruning2(N_TWIST, N_SLICE, twist, sliceMove, all18);
  const pruneFlipTwist = buildPruning2(N_FLIP, N_TWIST, flip, twist, all18);
  const pruneSliceUrfParity = buildPruningP2(urfToDlfT, frToBrT);
  const pruneSliceUrParity = buildPruningP2(urToDfT, frToBrT);
  const pruneCornerSlice = buildPruning2(40320, 24, cornerPermT, frToBrT, MOVES2);
  const pruneUdSlice = buildPruning2(40320, 24, udPermT, frToBrT, MOVES2);

  T = {
    twist,
    flip,
    frToBr: frToBrT,
    urfToDlf: urfToDlfT,
    urToDf: urToDfT,
    urToUl: urToUlT,
    ubToDf: ubToDfT,
    merge,
    pruneSliceFlip,
    pruneSliceTwist,
    pruneFlipTwist,
    pruneSliceUrfParity,
    pruneSliceUrParity,
    sliceMove,
    cornerPermT,
    udPermT,
    pruneCornerSlice,
    pruneUdSlice,
  };
  Tflip = flip; Ttwist = twist; Tslice = sliceMove;
  PSF = pruneSliceFlip; PST = pruneSliceTwist; PFT = pruneFlipTwist;
  PSUP = pruneSliceUrfParity; PSRP = pruneSliceUrParity;
  Tur = urToDfT; Turf = urfToDlfT; Tfr = frToBrT;
  Tcp = cornerPermT; Tud = udPermT; PCS = pruneCornerSlice; PUS = pruneUdSlice;
  buildMitm();
}

// ============================================================ the search
//
// IDA* over the two phases. Phase 1 enumerates move sequences that reach the subgroup
// G1 = <U, D, R2, F2, L2, B2> (twist = flip = slice = 0), shortest first; for each, phase 2
// finishes inside G1's moves. A phase-1 sequence whose last move is itself a phase-2 move is
// skipped: that split is enumerated with a shorter phase 1 instead. The search is bounded by a
// node budget, never by the clock, so it is deterministic.

type Coords = {
  flip: number;
  twist: number;
  frToBr: number;
  urfToDlf: number;
  urToUl: number;
  ubToDf: number;
  parity: number;
};
const coordsOf = (c: Cubie): Coords => ({
  flip: flipOf(c),
  twist: twistOf(c),
  frToBr: frToBr.get(c),
  urfToDlf: urfToDlf.get(c),
  urToUl: urToUl.get(c),
  ubToDf: ubToDf.get(c),
  parity: cornerParity(c),
});

const dist1 = (flip: number, twist: number, slice: number): number => {
  const a = PSF[N_SLICE * flip + slice];
  const b = PST[N_SLICE * twist + slice];
  const c = PFT[N_TWIST * flip + twist];
  return a > b ? (a > c ? a : c) : (b > c ? b : c);
};
const dist2 = (urToDfV: number, urfToDlfV: number, frToBrV: number, parity: number, cpV: number, udV: number): number => {
  let d = PSRP[(N_SLICE2 * urToDfV + frToBrV) * 2 + parity];
  const b = PSUP[(N_SLICE2 * urfToDlfV + frToBrV) * 2 + parity];
  if (b > d) d = b;
  const c = PCS[cpV * 24 + frToBrV];
  if (c > d) d = c;
  const e = PUS[udV * 24 + frToBrV];
  if (e > d) d = e;
  return d;
};
// Full corner / UD-edge permutation coordinates at a phase-1 endpoint, derived from the
// partial coordinates plus parity (the two untracked cubies are forced by parity).
function endpointPerms(ur: number, urf: number, fr: number, parity: number): [number, number] {
  const c = solvedCubie();
  urfToDlf.set(c, urf);
  const restC: number[] = [];
  for (let i = 0; i < 8; i++) if (c.cp[i] === -1) restC.push(i);
  c.cp[restC[0]] = 6; c.cp[restC[1]] = 7;
  if (cornerParity(c) !== parity) { c.cp[restC[0]] = 7; c.cp[restC[1]] = 6; }
  const cpV = cornerPerm.get(c);
  urToDf.set(c, ur);
  const c2 = solvedCubie();
  frToBr.set(c2, fr);
  for (let i = 0; i < 12; i++) if (c2.ep[i] !== -1) c.ep[i] = c2.ep[i];
  const restE: number[] = [];
  for (let i = 0; i < 12; i++) if (c.ep[i] === -1) restE.push(i);
  c.ep[restE[0]] = 6; c.ep[restE[1]] = 7;
  let epPar = 0;
  for (let i = 0; i < 12; i++) for (let j = i + 1; j < 12; j++) if (c.ep[j] < c.ep[i]) epPar ^= 1;
  if (epPar !== parity) { c.ep[restE[0]] = 7; c.ep[restE[1]] = 6; }
  const udV = udEdgePerm.get(c) - UD_BASE;
  return [cpV, udV];
}

type Search = {
  c0: Coords;
  nodesLeft: number;
  stop: boolean;
  first: boolean;
  bestLen: number;
  best: number[] | null;
  path: Int8Array;
  phase2Root: number;
  capLeft: number;
  capHit: boolean;
  margin: number;
};

function spendNode(st: Search): boolean {
  if (--st.nodesLeft < 0) {
    st.stop = true;
    return false;
  }
  return true;
}

function record(st: Search, len: number): void {
  st.best = Array.from(st.path.subarray(0, len));
  st.bestLen = len;
  if (st.first) st.stop = true;
}

/** Phase 2 IDA*: complete the cube from a G1 state within `togo` moves. When `forced` >= 0,
 *  the move at the phase boundary is prescribed (the boundary-merge probe). */
const P2M = new Int8Array(64 * 10);
const P2UR = new Int32Array(64 * 10);
const P2URF = new Int32Array(64 * 10);
const P2FR = new Int32Array(64 * 10);
const P2D = new Int8Array(64 * 10);
const P2CP = new Int32Array(64 * 10);
const P2UD = new Int32Array(64 * 10);
function phase2(st: Search, depth: number, togo: number, urToDfV: number, urfToDlfV: number, frToBrV: number, parity: number, last: number, forced: number, cpV: number, udV: number): number {
  if (--st.capLeft < 0) { st.capHit = true; return -1; }
  if (!spendNode(st)) return -1;
  const d = dist2(urToDfV, urfToDlfV, frToBrV, parity, cpV, udV);
  if (d > togo) return -1;
  if ((togo <= MITM_D || d <= MITM_D) && !(forced >= 0 && depth === st.phase2Root)) {
    const k1 = cpV * 24 + frToBrV;
    const slot = mitmSlot(k1, udV);
    if (mitmK1[slot] === -1) {
      if (togo <= MITM_D) return -1; // exact phase-2 distance exceeds MITM_D >= togo
    } else {
      const md = mitmDist[slot];
      if (md > togo) return -1;
      // reconstruct the stored solving tail (may be shorter than togo)
      let cp = cpV, ud = udV, fr = frToBrV, dep = depth;
      while (true) {
        const sl = mitmSlot(cp * 24 + fr, ud);
        const mv = mitmMove[sl];
        if (mv < 0) break;
        st.path[dep++] = mv;
        cp = Tcp[cp * 18 + mv]; ud = Tud[ud * 18 + mv]; fr = Tfr[fr * 18 + mv];
      }
      return dep;
    }
  }
  if (togo === 0) return d === 0 ? depth : -1;
  const base = depth * 10;
  let n = 0;
  const candidates = forced >= 0 && depth === st.phase2Root ? [forced] : NEXT2[last];
  for (const m of candidates) {
    const ur = Tur[urToDfV * 18 + m];
    const urf = Turf[urfToDlfV * 18 + m];
    const fr = Tfr[frToBrV * 18 + m];
    const cp = Tcp[cpV * 18 + m];
    const ud = Tud[udV * 18 + m];
    const cd = dist2(ur, urf, fr, parity ^ PARITY_FLIP[m], cp, ud);
    if (cd > togo - 1) continue;
    let i = n++;
    while (i > 0 && P2D[base + i - 1] > cd) {
      P2M[base + i] = P2M[base + i - 1]; P2UR[base + i] = P2UR[base + i - 1];
      P2URF[base + i] = P2URF[base + i - 1]; P2FR[base + i] = P2FR[base + i - 1];
      P2D[base + i] = P2D[base + i - 1]; P2CP[base + i] = P2CP[base + i - 1]; P2UD[base + i] = P2UD[base + i - 1]; i--;
    }
    P2M[base + i] = m; P2UR[base + i] = ur; P2URF[base + i] = urf; P2FR[base + i] = fr; P2D[base + i] = cd; P2CP[base + i] = cp; P2UD[base + i] = ud;
  }
  for (let i = 0; i < n; i++) {
    const m = P2M[base + i];
    st.path[depth] = m;
    const found = phase2(st, depth + 1, togo - 1, P2UR[base + i], P2URF[base + i], P2FR[base + i], parity ^ PARITY_FLIP[m], (m / 3) | 0, forced, P2CP[base + i], P2UD[base + i]);
    if (found >= 0) return found;
    if (st.stop || st.capHit) return -1;
  }
  return -1;
}

/** A phase-1 sequence of length d1 sits in st.path: try to finish it, first at lengths that
 *  beat the incumbent, then (when the boundary pair could merge) at the incumbent's length. */
function startPhase2(st: Search, d1: number): void {
  let urf = st.c0.urfToDlf;
  let fr = st.c0.frToBr;
  let parity = st.c0.parity;
  let ul = st.c0.urToUl;
  let ub = st.c0.ubToDf;
  for (let i = 0; i < d1; i++) {
    const m = st.path[i];
    urf = T.urfToDlf[urf * 18 + m];
    fr = T.frToBr[fr * 18 + m];
    parity ^= PARITY_FLIP[m];
    ul = T.urToUl[ul * 18 + m];
    ub = T.ubToDf[ub * 18 + m];
  }
  const urToDfV = T.merge[ul * 336 + ub];
  if (urToDfV < 0) return; // unreachable at a true phase-1 endpoint
  const last = d1 === 0 ? 6 : (st.path[d1 - 1] / 3) | 0;
  st.phase2Root = d1;
  const [cpV, udV] = endpointPerms(urToDfV, urf, fr, parity);
  const lb = dist2(urToDfV, urf, fr, parity, cpV, udV);
  if (d1 + lb < st.bestLen - st.margin) {
    for (let d2 = lb; d1 + d2 < st.bestLen; d2++) {
      const found = phase2(st, d1, d2, urToDfV, urf, fr, parity, last, -1, cpV, udV);
      if (found >= 0) {
        record(st, found);
        return;
      }
      if (st.stop || st.capHit) return;
    }
  }
  // Boundary merge: phase 1 ended in a quarter turn of R, F, L or B (the only moves it can end
  // in, given the skip rule) and phase 2 might open with the half turn of the same face; the
  // pair is one move, so a phase 2 of length bestLen - d1 still improves the total by one.
  if (d1 > 0 && !st.stop) {
    const lastMove = st.path[d1 - 1];
    const face = (lastMove / 3) | 0;
    const togo = st.bestLen - d1;
    if (lastMove % 3 !== 1 && face !== 0 && face !== 3 && togo >= 1) {
      const foundM = phase2(st, d1, togo, urToDfV, urf, fr, parity, last, face * 3 + 1, cpV, udV);
      if (foundM > d1) {
        const merged = face * 3 + (lastMove % 3 === 0 ? 2 : 0);
        const moves = Array.from(st.path.subarray(0, d1 - 1));
        moves.push(merged);
        for (let i = d1 + 1; i < foundM; i++) moves.push(st.path[i]);
        st.best = moves;
        st.bestLen = moves.length;
        if (st.first) st.stop = true;
      }
    }
  }
}

function phase1(st: Search, depth: number, togo: number, flip: number, twist: number, slice: number, last: number): void {
  if (--st.nodesLeft < 0) { st.stop = true; return; }
  if (togo === 0) {
    if (flip === 0 && twist === 0 && slice === 0 && (depth === 0 || !IN_MOVES2[st.path[depth - 1]])) startPhase2(st, depth);
    return;
  }
  const f18 = flip * 18, t18 = twist * 18, s18 = slice * 18;
  const cand = NEXT1[last];
  st.nodesLeft -= cand.length;
  if (st.nodesLeft < 0) { st.stop = true; return; }
  for (let i = 0; i < cand.length; i++) {
    const m = cand[i];
    const nf = Tflip[f18 + m], nt = Ttwist[t18 + m], ns = Tslice[s18 + m];
    // prune the child here, before paying for the recursive call
    if (PSF[495 * nf + ns] > togo - 1 || PST[495 * nt + ns] > togo - 1 || PFT[2187 * nf + nt] > togo - 1) continue;
    st.path[depth] = m;
    phase1(st, depth + 1, togo - 1, nf, nt, ns, (m / 3) | 0);
    if (st.stop) return;
  }
}

/** One view's search: solutions of at most maxLen moves, the shortest found within budget. */
function runSearch(c0: Coords, budget: number, maxLen: number, first: boolean): Search {
  const st: Search = {
    c0,
    nodesLeft: budget,
    stop: false,
    first,
    bestLen: maxLen + 1,
    best: null,
    path: new Int8Array(64),
    phase2Root: 0,
    capLeft: 1e18,
    capHit: false,
    margin: 0,
  };
  const slice0 = (c0.frToBr / 24) | 0;
  for (let d1 = 0; d1 < st.bestLen && !st.stop; d1++) {
    phase1(st, 0, d1, c0.flip, c0.twist, slice0, 6);
  }
  return st;
}

// ============================================================ views: rotations and inverse
//
// A whole-cube rotation changes which physical axis the phase-1 subgroup hangs on, so the same
// cube decomposes differently and often shorter. Rotations are applied to the facelet string
// through a permutation computed from the facelets' 3D positions; a solution found in a rotated
// frame maps back by sending each move's face through the inverse rotation. Solving the inverse
// cube and inverting the solution (reverse order, quarter <-> counter-quarter) is the fourth
// classic view; the driver tries all three axes, each plain and inverted.

type Vec = [number, number, number];
const FACE_NORMALS: Vec[] = [
  [0, 1, 0], // U
  [1, 0, 0], // R
  [0, 0, 1], // F
  [0, -1, 0], // D
  [-1, 0, 0], // L
  [0, 0, -1], // B
];
const NORMAL_TO_FACE = new Map<string, number>(FACE_NORMALS.map((n, i) => [n.join(','), i]));

function faceletGeom(face: number, r: number, c: number): { pos: Vec; n: Vec } {
  switch (face) {
    case 0: return { pos: [c - 1, 1, r - 1], n: [0, 1, 0] }; // U: F along the bottom row
    case 1: return { pos: [1, 1 - r, 1 - c], n: [1, 0, 0] }; // R: F along the left column
    case 2: return { pos: [c - 1, 1 - r, 1], n: [0, 0, 1] }; // F
    case 3: return { pos: [c - 1, -1, 1 - r], n: [0, -1, 0] }; // D: F along the top row
    case 4: return { pos: [-1, 1 - r, c - 1], n: [-1, 0, 0] }; // L: F along the right column
    default: return { pos: [1 - c, 1 - r, -1], n: [0, 0, -1] }; // B: R along the left column
  }
}

/** perm[i] = the facelet index the sticker at i moves to under the rotation. */
function rotationPerm(rot: (v: Vec) => Vec): Int32Array {
  const where = new Map<string, number>();
  for (let f = 0; f < 6; f++)
    for (let r = 0; r < 3; r++)
      for (let c = 0; c < 3; c++) {
        const g = faceletGeom(f, r, c);
        where.set(g.pos.join(',') + '|' + g.n.join(','), f * 9 + r * 3 + c);
      }
  const perm = new Int32Array(54);
  for (let f = 0; f < 6; f++)
    for (let r = 0; r < 3; r++)
      for (let c = 0; c < 3; c++) {
        const g = faceletGeom(f, r, c);
        const dest = where.get(rot(g.pos).join(',') + '|' + rot(g.n).join(','));
        if (dest === undefined) throw new Error('rotation does not permute the facelets');
        perm[f * 9 + r * 3 + c] = dest;
      }
  return perm;
}

const rotateFacelets = (s: string, perm: Int32Array): string => {
  const out = new Array<string>(54);
  for (let i = 0; i < 54; i++) out[perm[i]] = s[i];
  return out.join('');
};

type View = { coords: Coords; mapBack: (moves: number[]) => number[] };

function buildViews(cube: Cubie, facelets: string): View[] {
  const rotations: { rot: (v: Vec) => Vec; inv: (v: Vec) => Vec }[] = [
    { rot: (v) => v, inv: (v) => v },
    { rot: ([x, y, z]) => [-y, x, z], inv: ([x, y, z]) => [y, -x, z] }, // about F-B: U/D axis <- L/R
    { rot: ([x, y, z]) => [x, -z, y], inv: ([x, y, z]) => [x, z, -y] }, // about R-L: U/D axis <- F/B
  ];
  const views: View[] = [];
  for (const { rot, inv } of rotations) {
    const perm = rotationPerm(rot);
    // Rotating the cube moves the centres, and the cubie model names colours by the centre at
    // each face: so after permuting the stickers, rename each letter X to the face the
    // rotation carries X's centre to. The result is the same physical cube, re-expressed in
    // the standard frame, with a different face playing the U/D role.
    const letterMap = FACE_NORMALS.map((n) => NORMAL_TO_FACE.get(rot(n).join(',')));
    const spun = rotateFacelets(facelets, perm)
      .split('')
      .map((ch) => FACES[letterMap[FACES.indexOf(ch)] ?? 0])
      .join('');
    const rotated = cubieFromFacelets(spun);
    if (rotated === null) throw new Error('rotated cube does not parse');
    const faceBack = (m: number): number => {
      const f = NORMAL_TO_FACE.get(inv(FACE_NORMALS[(m / 3) | 0]).join(','));
      if (f === undefined) throw new Error('rotation does not permute the faces');
      return f * 3 + (m % 3);
    };
    const rotBack = (moves: number[]) => moves.map(faceBack);
    views.push({ coords: coordsOf(rotated), mapBack: rotBack });
    views.push({
      coords: coordsOf(invert(rotated)),
      mapBack: (moves) => rotBack(moves.slice().reverse().map((m) => ((m / 3) | 0) * 3 + [2, 1, 0][m % 3])),
    });
  }
  return views;
}

// ============================================================ the driver
//
// Node budgets (work, not time): a first-solution pass on the plain view, then one
// improvement pass over all six views, each capped, drawn from a per-cube pool
// (48M charged nodes per cube, about 18 s for a set of ten including table generation).
// A cube
// already at STOP_LEN moves is left alone: that is at or under par for most pars, and the
// time is better spent on the rest of the set.

const FIRST_NODES = 400_000;
const VIEW_NODES = 8_000_000;
const POOL_NODES = 48_000_000;
const STOP_LEN = 15;
function solveCube(cube: Cubie, facelets: string): number[] {
  initTables();
  const views = buildViews(cube, facelets);
  let pool = POOL_NODES;
  let best: number[] | null = null;
  let bestLen = 23;

  const first = runSearch(views[0].coords, Math.min(pool, FIRST_NODES), 22, true);
  pool -= FIRST_NODES - Math.max(0, first.nodesLeft);
  if (first.best) {
    best = views[0].mapBack(first.best);
    bestLen = best.length;
  }

  for (let v = 0; v < views.length && pool > 0 && bestLen > STOP_LEN; v++) {
    const budget = Math.min(pool, VIEW_NODES);
    const st = runSearch(views[v].coords, budget, bestLen - 1, false);
    pool -= budget - Math.max(0, st.nodesLeft);
    if (st.best) {
      const mapped = views[v].mapBack(st.best);
      if (mapped.length < bestLen) {
        best = mapped;
        bestLen = mapped.length;
      }
    }
  }

  if (best === null) {
    // Should not happen (a first solution at 22 always exists for a legal cube); fall back to
    // an unbounded first-solution search rather than leave the instance unanswered.
    const st = runSearch(views[0].coords, 100_000_000, 22, true);
    if (st.best) best = views[0].mapBack(st.best);
  }
  return best ?? [];
}

// ============================================================ main

const I = process.env.MAKEFUN_INPUT_DIR ?? '/input';
const O = process.env.MAKEFUN_OUTPUT_DIR ?? '/output';
initTables();
for (const id of readdirSync(I).sort()) {
  const facelets = readFileSync(join(I, id, 'cube.txt'), 'utf8').trim();
  const cube = cubieFromFacelets(facelets);
  if (cube === null) throw new Error(`${id}/cube.txt names no cube`);
  const moves = solveCube(cube, facelets);
  mkdirSync(join(O, id), { recursive: true });
  writeFileSync(join(O, id, 'solution.txt'), moves.map(moveName).join(' ') + '\n');
}
