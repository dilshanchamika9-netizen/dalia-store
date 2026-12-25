/* DALIA twin engine: a parametric body, and garments cut from size tables and draped over it.
   Every measurement is real: a garment's circumference comes from its size chart, never from the wearer. */
const Twin = (() => {
const T = THREE, PI = Math.PI, TAU = PI * 2;
const lerp = (a, b, t) => a + (b - a) * t, clamp = (x, a = 0, b = 1) => Math.min(b, Math.max(a, x));
const smooth = (a, b, x) => { const t = clamp((x - a) / (b - a)); return t * t * (3 - 2 * t); };
const bell = (x, c, w) => Math.exp(-(((x - c) / w) ** 2));
const wrap = p => { while (p > PI) p -= TAU; while (p < -PI) p += TAU; return p; };
const kf = k => PI * (3 * (1 + k) - Math.sqrt((3 + k) * (1 + 3 * k)));
const circ = (a, b) => a * kf(b / a);

/* monotone cubic through rows [y, ...values], ascending y */
function curve(rows) {
  const n = rows.length, m = rows[0].length - 1, S = [];
  for (let c = 1; c <= m; c++) {
    const d = [], s = [];
    for (let i = 0; i < n - 1; i++) d.push((rows[i + 1][c] - rows[i][c]) / (rows[i + 1][0] - rows[i][0]));
    for (let i = 0; i < n; i++) s.push(i === 0 ? d[0] : i === n - 1 ? d[n - 2] : d[i - 1] * d[i] <= 0 ? 0 : 2 * d[i - 1] * d[i] / (d[i - 1] + d[i]));
    S.push(s);
  }
  return y => {
    if (y <= rows[0][0]) return rows[0].slice(1);
    if (y >= rows[n - 1][0]) return rows[n - 1].slice(1);
    let i = 0; while (y > rows[i + 1][0]) i++;
    const h = rows[i + 1][0] - rows[i][0], t = (y - rows[i][0]) / h, t2 = t * t, t3 = t2 * t;
    return S.map((s, c) => (2 * t3 - 3 * t2 + 1) * rows[i][c + 1] + (t3 - 2 * t2 + t) * h * s[i] + (3 * t2 - 2 * t3) * rows[i + 1][c + 1] + (t3 - t2) * h * s[i + 1]);
  };
}

/* ---------- body: real human anatomy, reshaped to the shopper's measurements ---------- */
const AD = [0, .045, .28, .47, .52, .63, .735, .815, .845, .87, 1];
const HB = (() => { const s = atob(HUMAN.b64), a = new Uint8Array(s.length); for (let i = 0; i < s.length; i++) a[i] = s.charCodeAt(i); HUMAN.b64 = ''; const C = { i2: Int16Array, u2: Uint16Array, u1: Uint8Array }, o = {}; for (const k in HUMAN.H) { const [at, n, t] = HUMAN.H[k]; o[k] = new C[t](a.buffer, at, n); } return o; })();
const NS = HUMAN.ns, NT = HUMAN.nt, NV = NS + NT;
const B = { hips: 0, spine: 1, chest: 2, head: 3, uaL: 4, faL: 5, haL: 6, uaR: 7, faR: 8, haR: 9, thL: 10, shL: 11, ftL: 12, thR: 13, shR: 14, ftR: 15 };
const PW = (() => { const w = new Float32Array(NV * 4); for (let i = 0; i < NV; i++) for (let k = 0; k < 4; k++) { const b = HB.si[i * 4 + k]; w[i * 4 + (b < 3 ? 0 : b === 3 ? 1 : b < 10 ? 2 : 3)] += HB.sw[i * 4 + k] / 255; } return w; })();
const interp = (xs, ys, x) => { if (x <= xs[0]) return ys[0]; let i = 0; while (i < xs.length - 2 && x > xs[i + 1]) i++; const t = Math.min(1, (x - xs[i]) / (xs[i + 1] - xs[i] || 1)); return ys[i] + (ys[i + 1] - ys[i]) * t; };
const mixD = (a, L) => Array.isArray(a) ? a.map((v, i) => mixD(v, L.map(([q, t]) => [q[i], t]))) : a + L.reduce((n, [q, t]) => n + (q - a) * t, 0);
const FACE0 = { base: 'M', age: 0, wide: 1, jaw: 1, nose: 1, lips: 1, brow: 1, eye: '#3b2416', shape: 'almond', lip: '', beard: 'none', glasses: 'none' };
const bodies = new Map();
function makeBody(b) {
  const f = { ...FACE0, ...b.face }, key = [b.kind, b.h, b.bust, b.waist, b.hip, f.base, f.age, f.wide, f.jaw, f.nose, f.lips, f.shape].join();
  if (bodies.has(key)) return Object.assign(Object.create(bodies.get(key)), b);
  const k = b.kind, H = b.h / 100, c = k === 'k' ? clamp((165 - b.h) / 50) : 0, P0 = HUMAN.prof[k], cm = .01 / H;
  /* choose a build, then correct chest, waist and hip exactly */
  const S = [], fat = HUMAN.prof[k + '_f'], gW = b.waist * cm / P0.C[1], gF = fat.C[1] / P0.C[1], tf = clamp((gW - 1) / (gF - 1), 0, 1.7);
  if (tf) S.push([k + '_f', tf]); if (k !== 'k' && gW < 1) S.push([k + '_t', clamp((1 - gW) / (1 - HUMAN.prof[k + '_t'].C[1] / P0.C[1]), 0, 1.2)]); if (k === 'k') S.push(['k_s', clamp((132 - b.h) / 38, -.2, 1)]);
  const pr = mixD({ v: 0 } && [P0.LM, P0.C, P0.tor, P0.arm, P0.leg, Object.values(P0.J), P0.er], S.map(([n, t]) => { const q = HUMAN.prof[n]; return [[q.LM, q.C, q.tor, q.arm, q.leg, Object.values(q.J), q.er], t]; }));
  const [LM, C, tor, armT, legT, jv, er] = pr, J = Object.fromEntries(Object.keys(P0.J).map((n, i) => [n.replace('l-', ''), jv[i]]));
  const L = q => interp(AD, LM, q) * H, Li = y => interp(LM, AD, y / H);
  const rH = clamp(b.hip * cm / C[0], .8, 1.4), rW = clamp(b.waist * cm / C[1], .75, 1.6), rB = clamp(b.bust * cm / C[2], .8, 1.45), nar = { m: .885, w: .91, k: .92 }[k], rS = nar * (1 + (rB - 1) * .45), rA = ({ m: .95, w: .97, k: .97 }[k]) * (1 + (rB - 1) * .7);
  const sT = curve([[LM[2], 1 + (rH - 1) * .55], [LM[3], rH], [LM[4], rH], [LM[5], rW], [LM[6], rB], [LM[7] - .012, lerp(nar, 1, .3) * (1 + (rB - 1) * .62)], [LM[8], 1 + (rB - 1) * .3], [LM[9] + .02, 1]]);
  const tab = (T, a, z, q) => { const x = clamp((q - a) / (z - a)) * (T.length - 1), i = Math.min(T.length - 2, Math.floor(x)), t = x - i; return T[i].map((v, n) => lerp(v, T[i + 1][n], t)); };
  const sLg = y => lerp(1 + (rH - 1) * .3, rH, smooth(LM[2] * .5, LM[3], y)), lxk = y => lerp(1, rH, smooth(0, LM[3], y) * .8);
  const torso0 = tab(tor, .48, .90, .48);
  const torso = y => { const q = Li(y), u = y / H; if (q >= .48) { const [a, b2, z] = tab(tor, .48, .90, q), s = sT(u)[0]; return [a * s * H, b2 * s * H, z * H]; } const t = interp([.40, .448, .47, .48], [.2, .45, .86, 1], q), s = sT(u)[0]; return [torso0[0] * s * H * t, torso0[1] * s * H * t, torso0[2] * H]; };
  const leg = y => { const u = y / H, q = Li(y), r = tab(legT, .03, .47, q), s = sLg(u) * (q > .47 ? 1 - .1 * smooth(.47, .53, q) : 1); return [r[0] * s * H, r[1] * s * H, r[2] * H]; };
  const legx = y => tab(legT, .03, .47, Li(y))[3] * lxk(y / H) * H;
  const dxA = J.shoulder[0] * (rS - 1), arm = y => { const r = tab(armT, .478, .80, Li(y)); return [r[0] * rA * H, r[1] * rA * H, r[2] * H, (r[3] + dxA) * H]; };
  /* mesh */
  const P = new Float32Array(NV * 3), A0 = HB[k], M = S.map(([n, t]) => [HB[n], t]), q = 1 / HUMAN.Q;
  for (let i = 0; i < NV * 3; i++) { let v = A0[i]; for (const [d, t] of M) v += d[i] * t; P[i] = v * q; }
  const kk = k === 'k' ? 'w' : k, add = (n, t) => { if (!t || !HB[n]) return; const d = HB[n], s = t / HUMAN.DQ * (k === 'k' ? 1.12 : 1); for (let j = 0; j < HB.hv.length; j++) { const o = HB.hv[j] * 3; P[o] += d[j * 3] * s; P[o + 1] += d[j * 3 + 1] * s; P[o + 2] += d[j * 3 + 2] * s; } }, ud = (n, t) => add(n + (t > 0 ? '+' : '-'), Math.abs(t));
  if (f.base !== 'M') add(kk + f.base, .62); if (k !== 'k') add(kk + 'old', clamp(f.age) * .85);
  ud('wide', (f.wide - 1) / .14 * .5); const fw = k === 'w' ? 1 : 0; ud('jaw', (f.jaw - 1) / .2 * .6 - .42 * fw); ud('nose', (f.nose - 1) / .5 * .7 - .32 * fw - .05); ud('lips', (f.lips - 1) / .45 * .8 + .28 * fw); ud('eye', { almond: -.16, round: .34, slim: -.62 }[f.shape] + .06 * fw); add('smile+', k === 'k' ? .45 : .28);
  for (let i = 0; i < NV; i++) {
    const o = i * 3, x = P[o], y = P[o + 1], z = P[o + 2], w0 = PW[i * 4], w1 = PW[i * 4 + 1], w2 = PW[i * 4 + 2], w3 = PW[i * 4 + 3], g = x < 0 ? -1 : 1; let X = x * w1, Z = z * w1;
    if (w0) { const s = sT(y)[0], zc = tab(tor, .48, .90, Li(y * H))[2]; X += w0 * x * s; Z += w0 * (zc + (z - zc) * s); }
    if (w2) { const r = tab(armT, .478, .80, Li(y * H)), s = y < LM[3] + .02 ? 1 : rA; X += w2 * (g * (r[3] + dxA) + (x - g * r[3]) * s); Z += w2 * (r[2] + (z - r[2]) * s); }
    if (w3) { const r = tab(legT, .03, .47, Li(y * H)), s = sLg(y); X += w3 * (g * r[3] * lxk(y) + (x - g * r[3]) * s); Z += w3 * (r[2] + (z - r[2]) * s); }
    P[o] = X * H; P[o + 1] = y * H; P[o + 2] = Z * H;
  }
  const j = n => J[n].map(v => v * H), shx = J.shoulder[0] + dxA; J.shoulder[0] = shx; J.elbow[0] += dxA; J.hand[0] += dxA; J.knee[0] *= lxk(LM[2]); J['upper-leg'][0] *= lxk(LM[3]);
  const o = { ...b, H, c, L, sh: shx * H, torso, leg, legx, arm, P, j, er: er.map(v => v * H), m: k === 'm', w: k === 'w', f, rS };
  bodies.set(key, o); if (bodies.size > 24) bodies.delete(bodies.keys().next().value); return Object.assign(Object.create(o), b);
}
/* normals of a quad mesh with shared points */
function quadN(P, F, n) {
  const N = new Float32Array(n * 3);
  for (let i = 0; i < F.length; i += 4) { const a = F[i] * 3, b = F[i + 1] * 3, c = F[i + 2] * 3, d = F[i + 3] * 3, ux = P[c] - P[a], uy = P[c + 1] - P[a + 1], uz = P[c + 2] - P[a + 2], vx = P[d] - P[b], vy = P[d + 1] - P[b + 1], vz = P[d + 2] - P[b + 2], x = uy * vz - uz * vy, y = uz * vx - ux * vz, z = ux * vy - uy * vx; for (const q of [a, b, c, d]) { N[q] += x; N[q + 1] += y; N[q + 2] += z; } }
  for (let i = 0; i < n * 3; i += 3) { const l = Math.hypot(N[i], N[i + 1], N[i + 2]) || 1; N[i] /= l; N[i + 1] /= l; N[i + 2] /= l; } return N;
}
/* one round of Catmull-Clark on the smooth under-layer: topology once, points per body */
function subdivide(F, n) {
  const E = new Map(), nf = F.length / 4, out = [], id = (a, b) => { const k = a < b ? a * 65536 + b : b * 65536 + a; let e = E.get(k); if (!e) { e = { i: E.size, a, b, f: [] }; E.set(k, e); } return e; };
  for (let i = 0; i < nf; i++) for (let k = 0; k < 4; k++) id(F[i * 4 + k], F[i * 4 + (k + 1) % 4]).f.push(i);
  const e0 = n, f0 = n + E.size; for (let i = 0; i < nf; i++) for (let k = 0; k < 4; k++) out.push(F[i * 4 + k], e0 + id(F[i * 4 + k], F[i * 4 + (k + 1) % 4]).i, f0 + i, e0 + id(F[i * 4 + (k + 3) % 4], F[i * 4 + k]).i);
  const es = [...E.values()], val = new Uint8Array(n), bd = new Uint8Array(n), fc = new Uint8Array(n); es.forEach(e => { val[e.a]++; val[e.b]++; if (e.f.length < 2) bd[e.a] = bd[e.b] = 1; }); for (const v of F) fc[v]++;
  return { F: Uint16Array.from(out), n: f0 + nf, run(P, d, lin) {
    const O = new Float32Array((f0 + nf) * d); for (let i = 0; i < nf; i++) for (let k = 0; k < 4; k++) for (let c = 0; c < d; c++) O[(f0 + i) * d + c] += P[F[i * 4 + k] * d + c] / 4;
    es.forEach(e => { for (let c = 0; c < d; c++) { const m = (P[e.a * d + c] + P[e.b * d + c]) / 2; O[(e0 + e.i) * d + c] = lin || e.f.length < 2 ? m : m / 2 + (O[(f0 + e.f[0]) * d + c] + O[(f0 + e.f[1]) * d + c]) / 4; } });
    if (lin) { O.set(P.subarray(0, n * d)); return O; }
    const Q = new Float32Array(n * d), R = new Float32Array(n * d), Bd = new Float32Array(n * d); for (let i = 0; i < nf; i++) for (let k = 0; k < 4; k++) for (let c = 0; c < d; c++) Q[F[i * 4 + k] * d + c] += O[(f0 + i) * d + c]; es.forEach(e => { for (let c = 0; c < d; c++) { const m = (P[e.a * d + c] + P[e.b * d + c]) / 2; R[e.a * d + c] += m; R[e.b * d + c] += m; if (e.f.length < 2) { Bd[e.a * d + c] += m; Bd[e.b * d + c] += m; } } });
    for (let v = 0; v < n; v++) for (let c = 0; c < d; c++) { const i = v * d + c; O[i] = !val[v] ? P[i] : bd[v] ? P[i] / 2 + Bd[i] / 4 : (Q[i] / fc[v] + 2 * R[i] / val[v] + (val[v] - 3) * P[i]) / val[v]; } return O; } };
}
const SUB = subdivide(HB.ft, NT), SW = (() => { const w = new Float32Array(NT * 16); for (let i = 0; i < NT; i++) for (let k = 0; k < 4; k++) w[i * 16 + HB.si[(NS + i) * 4 + k]] += HB.sw[(NS + i) * 4 + k] / 255; return SUB.run(w, 16, true); })();
const SN = (() => { const s = Array.from({ length: SUB.n }, () => new Set()); for (let i = 0; i < SUB.F.length; i += 4) for (let k = 0; k < 4; k++) { const a = SUB.F[i + k], b = SUB.F[i + (k + 1) % 4]; s[a].add(b); s[b].add(a); } return s.map(x => [...x]); })();
const under = b => { const p = Object.getPrototypeOf(b); if (!p.T) { p.T = SUB.run(p.P.subarray(NS * 3), 3); p.TN = quadN(p.T, SUB.F, SUB.n); } return p; };
/* smooth 3D noise for folds */
const hash = (x, y, z) => { let h = (x * 374761393 + y * 668265263 + z * 2147483647) | 0; h = Math.imul(h ^ (h >>> 13), 1274126177); return ((h ^ (h >>> 16)) >>> 0) / 4294967295; };
const noise = (x, y, z = 0) => { const i = Math.floor(x), j = Math.floor(y), k = Math.floor(z), f = t => t * t * (3 - 2 * t), u = f(x - i), v = f(y - j), w = f(z - k), g = (a, b, c) => hash(i + a, j + b, k + c); return lerp(lerp(lerp(g(0, 0, 0), g(1, 0, 0), u), lerp(g(0, 1, 0), g(1, 1, 0), u), v), lerp(lerp(g(0, 0, 1), g(1, 0, 1), u), lerp(g(0, 1, 1), g(1, 1, 1), u), v), w) * 2 - 1; };
const fold = (x, y, z) => { const n = 1 - Math.abs(noise(x, y, z)); return n * n * n - .32; };

/* ---------- the upper part of a garment: one cloth over chest, shoulders and sleeves ---------- */
/* fn(i,p,n) gives values that must stay above zero; cuts are exact, edges get a turned hem */
function cutMesh(S, N, vals, uv, thick, only) {
  const P = [], NN = [], U = [], SI = [], SKW = [], F = SUB.F, nc = vals.length, sk = i => { const w = []; for (let k = 0; k < 16; k++) if (SW[i * 16 + k] > .004) w.push([k, SW[i * 16 + k]]); return w; };
  const mk = i => ({ p: [S[i * 3], S[i * 3 + 1], S[i * 3 + 2]], n: [N[i * 3], N[i * 3 + 1], N[i * 3 + 2]], v: vals.map(f => f[i]), w: SW.subarray(i * 16, i * 16 + 16), u: uv(i) });
  const mid = (a, b, t) => { const m = (x, y) => Array.from(x, (v, i) => lerp(v, y[i], t)); return { p: m(a.p, b.p), n: m(a.n, b.n), v: m(a.v, b.v), w: m(a.w, b.w), u: m(a.u, b.u) }; };
  const put = v => { P.push(...v.p); const l = Math.hypot(...v.n) || 1; NN.push(v.n[0] / l, v.n[1] / l, v.n[2] / l); U.push(...v.u); const w = []; for (let k = 0; k < 16; k++) if (v.w[k] > .004) w.push([k, v.w[k]]); w.sort((a, b) => b[1] - a[1]); const t = w.slice(0, 4).reduce((n, q) => n + q[1], 0) || 1; for (let k = 0; k < 4; k++) { SI.push(w[k] ? w[k][0] : 0); SKW.push(w[k] ? w[k][1] / t : 0); } };
  const V = new Map(), get = i => { let v = V.get(i); if (!v) V.set(i, v = mk(i)); return v; };
  for (let f = 0; f < F.length; f += 4) {
    if (only && !only(F[f])) continue; let dead = false; for (let c = 0; c < nc && !dead; c++) dead = vals[c][F[f]] <= 0 && vals[c][F[f + 1]] <= 0 && vals[c][F[f + 2]] <= 0 && vals[c][F[f + 3]] <= 0; if (dead) continue;
    let poly = [get(F[f]), get(F[f + 1]), get(F[f + 2]), get(F[f + 3])], us = poly.map(v => v.u[0]); if (Math.max(...us) - Math.min(...us) > .5) poly = poly.map(v => v.u[0] < .5 ? { ...v, u: [v.u[0] + 1, v.u[1]] } : v);
    for (let c = 0; c < nc && poly.length; c++) { const o = []; for (let i = 0; i < poly.length; i++) { const a = poly[i], b = poly[(i + 1) % poly.length]; if (a.v[c] > 0) o.push(a); if (a.v[c] > 0 !== b.v[c] > 0) { const m = mid(a, b, a.v[c] / (a.v[c] - b.v[c])); m.v[c] = 1e-9; m.cut = [...(m.cut || []), c]; o.push(m); } } poly = o; }
    for (let i = 1; i < poly.length - 1; i++) { put(poly[0]); put(poly[i]); put(poly[i + 1]); }
    if (thick) for (let i = 0; i < poly.length; i++) { const a = poly[i], b = poly[(i + 1) % poly.length]; if (a.cut && b.cut && a.cut.some(c => vals[c].hem && b.cut.includes(c))) { const dn = v => ({ ...v, p: v.p.map((x, k) => x - v.n[k] * thick), n: v.n }), A = dn(a), Bb = dn(b); [b, a, A, b, A, Bb].forEach(put); } }
  }
  const g = new T.BufferGeometry(); g.setAttribute('position', new T.Float32BufferAttribute(P, 3)); g.setAttribute('normal', new T.Float32BufferAttribute(NN, 3)); g.setAttribute('uv', new T.Float32BufferAttribute(U, 2)); g.setAttribute('skinIndex', new T.Uint16BufferAttribute(SI, 4)); g.setAttribute('skinWeight', new T.Float32BufferAttribute(SKW, 4)); return g;
}

/* ---------- one generator for every surface ---------- */
function loft({ rows = 40, cols = 48, y0, y1, top, bot, ring, gap, disp, bones, start = PI, thick = 0, open1 = true, color, pt }) {
  const P = [], U = [], SI = [], SW = [], C = color ? [] : null, idx = [], ext = thick ? 2 : 0, R = rows + 1 + ext * 2, cols1 = cols + 1;
  for (let r = 0; r < R; r++) {
    const q = clamp(r - ext, 0, rows), v = q / rows, inward = ext && (r < ext ? (ext - r) : r > rows + ext && open1 ? r - rows - ext : 0);
    for (let j = 0; j <= cols; j++) {
      const s = j / cols; let ph = start + s * TAU;
      const yt = ph0 => (top ? top(wrap(ph0)) : y1), yb = ph0 => (bot ? bot(wrap(ph0)) : y0);
      let y = lerp(yb(ph), yt(ph), v);
      if (gap) { const g = gap(y); ph = g + s * (TAU - 2 * g); y = lerp(yb(ph), yt(ph), v); }
      const [a, b, z, x = 0] = ring(y), p = wrap(ph), d = disp ? disp(p, y, v) : 0;
      let ea = a + d, eb = b + d, yy = y;
      if (inward) { ea -= thick * inward * .9; eb -= thick * inward * .9; yy += (r < ext ? 1 : -1) * thick * (inward - 1) * 2.2; }
      const [X, Z] = pt ? pt(p, yy, ea - a) : [x + Math.sin(ph) * ea, z + Math.cos(ph) * eb];
      P.push(X, yy, Z); U.push(s, y);
      const bw = bones(X, y, Z), t = bw.reduce((n, q) => n + q[1], 0);
      for (let k = 0; k < 4; k++) { SI.push(bw[k] ? bw[k][0] : 0); SW.push(bw[k] ? bw[k][1] / t : 0); }
      if (C) C.push(...color(y));
    }
  }
  for (let r = 0; r < R - 1; r++) for (let j = 0; j < cols; j++) { const a = r * cols1 + j, b = a + 1, c = a + cols1, d = c + 1; idx.push(a, b, d, a, d, c); }
  const g = new T.BufferGeometry();
  g.setAttribute('position', new T.Float32BufferAttribute(P, 3)); g.setAttribute('uv', new T.Float32BufferAttribute(U, 2));
  g.setAttribute('skinIndex', new T.Uint16BufferAttribute(SI, 4)); g.setAttribute('skinWeight', new T.Float32BufferAttribute(SW, 4));
  if (C) g.setAttribute('color', new T.Float32BufferAttribute(C, 3));
  g.setIndex(idx); g.computeVertexNormals();
  if (!gap) { const n = g.attributes.normal; for (let r = 0; r < R; r++) { const a = r * cols1, b = a + cols, v = new T.Vector3(n.getX(a) + n.getX(b), n.getY(a) + n.getY(b), n.getZ(a) + n.getZ(b)).normalize(); n.setXYZ(a, v.x, v.y, v.z); n.setXYZ(b, v.x, v.y, v.z); } }
  return g;
}

/* ---------- cloth textures, one real 10 cm repeat ---------- */
const texCache = {};
function rng(s) { return () => (s = (s * 16807) % 2147483647) / 2147483647; }
function clothMaps(kind, hex, hex2) {
  const key = kind + hex + hex2; if (texCache[key]) return texCache[key];
  const N = 256, mk = () => { const c = document.createElement('canvas'); c.width = c.height = N; return [c, c.getContext('2d')]; };
  const [bc, bx] = mk(), [mc, mx] = mk(), R = rng(97 + kind.length * 31);
  const im = bx.createImageData(N, N);
  for (let y = 0; y < N; y++) for (let x = 0; x < N; x++) {
    let v = 128;
    if (kind === 'denim') v = 120 + 70 * (((x + y * 2) % 8) < 4 ? 1 : 0) + R() * 40;
    else if (kind === 'knit') v = 120 + 60 * Math.sin(x / N * TAU * 32) + 30 * Math.sin(y / N * TAU * 32 + (x % 8 < 4 ? 0 : PI)) + R() * 14;
    else if (kind === 'linen' || kind === 'check') v = 110 + 45 * ((x >> 1) + (y >> 1) & 1) + R() * 70 + 26 * Math.sin(y * 1.7) * R();
    else if (kind === 'satin') v = 128 + R() * 8;
    else v = 118 + 30 * ((x + y) & 2 ? 1 : 0) + R() * 26;
    const i = (y * N + x) * 4; im.data[i] = im.data[i + 1] = im.data[i + 2] = v; im.data[i + 3] = 255;
  }
  bx.putImageData(im, 0, 0);
  mx.fillStyle = hex; mx.fillRect(0, 0, N, N);
  if (kind === 'stripe') { mx.fillStyle = hex2; for (let i = 0; i < 4; i++) mx.fillRect(0, i * 64, N, 26); }
  if (kind === 'check') { mx.globalAlpha = .5; mx.fillStyle = hex2; for (let i = 0; i < 2; i++) { mx.fillRect(i * 128, 0, 34, N); mx.fillRect(0, i * 128, N, 34); } mx.globalAlpha = 1; }
  if (kind === 'petal') { mx.fillStyle = hex2; [[64, 64, 1], [192, 192, 1], [196, 58, .5], [60, 190, .5]].forEach(([x, y, k]) => { for (let i = 0; i < 9; i++) { mx.save(); mx.translate(x, y); mx.rotate(i / 9 * TAU + k); mx.beginPath(); mx.ellipse(0, -26 * k, 7 * k, 20 * k, 0, 0, TAU); mx.fill(); mx.restore(); } }); }
  if (kind === 'denim' || kind === 'linen') { mx.globalAlpha = kind === 'denim' ? .10 : .035; for (let i = 0; i < 2600; i++) { mx.fillStyle = R() > .5 ? '#fff' : '#000'; kind === 'denim' ? mx.fillRect(R() * N, R() * N, 1, 5 + R() * 9) : (R() > .5 ? mx.fillRect(R() * N, R() * N, 22, 1) : mx.fillRect(R() * N, R() * N, 1, 22)); } mx.globalAlpha = 1; }
  const tex = (c, srgb) => { const t = new T.CanvasTexture(c); t.wrapS = t.wrapT = T.RepeatWrapping; t.anisotropy = 8; if (srgb) t.colorSpace = T.SRGBColorSpace; return t; };
  return texCache[key] = { map: tex(mc, true), bump: tex(bc) };
}
const FAB = {
  cotton: { r: .86, sheen: .25, b: .2 }, knit: { r: .92, sheen: .5, b: .35 }, linen: { r: .9, sheen: .15, b: .015 }, satin: { r: .34, sheen: .7, b: .05 }, denim: { r: .82, sheen: .1, b: .4 },
  crepe: { r: .74, sheen: .35, b: .12 }, twill: { r: .8, sheen: .2, b: .25 }, fleece: { r: .97, sheen: .8, b: .5 }
};
function clothMat(p, col, rep, heat) {
  if (heat) return new T.MeshStandardMaterial({ vertexColors: true, roughness: .75, side: T.DoubleSide });
  const f = FAB[p.fabric], maps = clothMaps(p.print || p.fabric, col.x, col.y || '#ffffff');
  const map = maps.map.clone(), bump = maps.bump.clone(), tile = p.print === 'petal' ? .16 : .1;
  [map, bump].forEach(t => { t.repeat.set(Math.max(1, Math.round(rep / tile)), 1 / tile); t.needsUpdate = true; });
  if (!p.print) bump.repeat.multiplyScalar(2);
  return new T.MeshPhysicalMaterial({ map, bumpMap: bump, bumpScale: f.b, roughness: f.r, sheen: f.sheen, sheenRoughness: .5, sheenColor: new T.Color(col.x).lerp(new T.Color('#fff'), .45), clearcoat: p.fabric === 'satin' ? .25 : 0, clearcoatRoughness: .5, side: T.DoubleSide });
}

/* ---------- fit: garment size against body ---------- */
const SIZES = {
  w: { n: ['XS', 'S', 'M', 'L', 'XL', '2XL'], bust: [80, 84, 90, 96, 104, 112], waist: [62, 66, 72, 78, 86, 95], hip: [88, 92, 98, 104, 111, 119], h: [168, 168, 168, 168, 168, 168] },
  m: { n: ['S', 'M', 'L', 'XL', '2XL'], bust: [91, 98, 106, 114, 122], waist: [77, 84, 92, 101, 110], hip: [93, 99, 105, 112, 119], h: [178, 178, 178, 178, 178] },
  k: { n: ['3Y', '4Y', '5Y', '6Y', '7Y', '8Y', '9Y', '10Y'], bust: [54, 56, 58, 60, 63, 66, 69, 72], waist: [52, 53, 54, 56, 58, 60, 62, 64], hip: [56, 58, 61, 64, 67, 70, 73, 76], h: [98, 104, 110, 116, 122, 128, 134, 140] }
};
const ZN = { bust: 0, waist: 1, hip: 2 };
const zonesOf = p => p.type === 'bottom' ? ['waist', 'hip'] : p.shape.hem && p.type === 'dress' && p.shape.hem > (p.dept === 'k' ? 110 : 150) ? ['bust', 'waist'] : p.type === 'dress' ? ['bust', 'waist', 'hip'] : ['bust', 'waist'];
function fitOf(p, i, b, bias = 0) {
  const S = SIZES[p.dept], tol = b.kind === 'k' ? .7 : 1;
  const zones = zonesOf(p).map(z => {
    const want = p.ease[ZN[z]], garment = S[z][i] + want, ease = garment - b[z], off = ease - want - bias, give = garment * p.stretch / 100 * .5;
    const state = ease < -give ? 'Too tight' : off < -5 * tol ? 'Close' : off <= 5 * tol ? 'As designed' : off <= 11 * tol ? 'Relaxed' : 'Too loose';
    return { z, garment, body: b[z], ease, off, state };
  });
  let cost = zones.reduce((n, q) => n + (q.off < 0 ? 1.5 : 1) * Math.abs(q.off) * (q.state === 'Too tight' ? 2 : 1), 0) / zones.length;
  if (p.dept === 'k') cost += Math.max(0, b.h - S.h[i]) * .9 + Math.max(0, S.h[i] - b.h - 5) * .35;
  return { size: S.n[i], i, zones, cost, match: Math.round(100 * Math.exp(-cost / 22)) };
}
function bestFit(p, b, bias = 0) { return SIZES[p.dept].n.map((_, i) => fitOf(p, i, b, bias)).sort((a, c) => a.cost - c.cost)[0]; }
const HEAT = { 'Too tight': [.80, .02, .10], Close: [.96, .46, .16], 'As designed': [.10, .62, .47], Relaxed: [.34, .62, .86], 'Too loose': [.28, .30, .78] };

const WA = (() => { const w = new Float32Array(SUB.n); for (let i = 0; i < SUB.n; i++) for (let k = 4; k < 10; k++) w[i] += SW[i * 16 + k]; return w; })();
const NECK = { crew: [.0445, .033, .010, 0], scoop: [.060, .080, .018, 0], v: [.052, .118, .010, 1], deep: [.054, .145, .012, 1], boat: [.084, .036, .016, 2], collar: [.0435, .032, .008, 0] };
/* neckline as a height for every point across the shoulders */
function neckOf(body, kind) {
  const { T: P } = under(body), { H, L } = body, [hw0, fd, bd, sh] = NECK[kind], hw = hw0 * H; let yt = 0, zr = 0;
  for (let i = 0; i < SUB.n; i++) if (Math.abs(P[i * 3] - hw) < H * .012 && P[i * 3 + 1] > yt && P[i * 3 + 1] < L(.90)) { yt = P[i * 3 + 1]; zr = P[i * 3 + 2]; }
  yt = Math.min(yt, L(.857)) - H * .001; const yc = (x, front) => { const t = Math.abs(x) / hw, d = lerp(bd, fd, front) * H; return t >= 1 ? yt + (Math.abs(x) - hw) * 3 : yt - d * (sh === 1 && front > .5 ? 1 - t : sh === 2 ? 1 - t * t : Math.sqrt(1 - t * t)); };
  const val = (x, y, z) => { const d = lerp(bd, fd, smooth(zr - H * .03, zr + H * .03, z)) * H, t = Math.max(0, yt - y) / d, u = Math.abs(x) / hw; if (sh === 1 && z > zr) return (u + t - 1) / Math.hypot(1 / hw, 1 / d); if (sh === 2) return (u * u + t - 1) / Math.hypot(2 * u / hw, 1 / d); const r = Math.hypot(u, t); return r < .02 ? -hw : (r - 1) * r / Math.hypot(u / hw, t / d); }; return { hw, yt, zr, yc, val };
}
const wsOf = i => { const w = []; for (let k = 0; k < 16; k++) if (SW[i * 16 + k] > .02) w.push([k, SW[i * 16 + k]]); return w; };
/* grid of points to a skinned surface */
function gridGeo(rows, bones, thick) {
  const R = rows.length, C = rows[0].length, P = [], U = [], SI = [], SKW = [], I = []; rows.forEach((r, a) => r.forEach((p, b) => { P.push(...p); U.push(b / (C - 1), a / (R - 1) * .1); const w = bones(p); const t = w.reduce((n, q) => n + q[1], 0); for (let k = 0; k < 4; k++) { SI.push(w[k] ? w[k][0] : 0); SKW.push(w[k] ? w[k][1] / t : 0); } }));
  for (let a = 0; a < R - 1; a++) for (let b = 0; b < C - 1; b++) { const q = a * C + b; I.push(q, q + 1, q + C + 1, q, q + C + 1, q + C); }
  const g = new T.BufferGeometry(); g.setAttribute('position', new T.Float32BufferAttribute(P, 3)); g.setAttribute('uv', new T.Float32BufferAttribute(U, 2)); g.setAttribute('skinIndex', new T.Uint16BufferAttribute(SI, 4)); g.setAttribute('skinWeight', new T.Float32BufferAttribute(SKW, 4)); g.setIndex(I); g.computeVertexNormals(); const nn = g.attributes.normal; let sg = 0; for (let i = 0; i < nn.count; i++) sg += nn.getX(i) * P[i * 3] + nn.getZ(i) * (P[i * 3 + 2] - .01); if (sg < 0) { for (let i = 0; i < I.length; i += 3) { const t = I[i + 1]; I[i + 1] = I[i + 2]; I[i + 2] = t; } g.setIndex(I); g.computeVertexNormals(); } return g;
}
function upperShell({ p, sp, body, inner, ring, gapM, seed, e1, open, gap, fall, add, col, ink, heat, armHeat, o, W }) {
  const { H, L } = body, { T: P, TN: N } = under(body), n = SUB.n, S = new Float32Array(n * 3), lay = inner.lay || new Float32Array(n), F = SUB.F, k = H / 1.7;
  const stiff = { satin: .8, crepe: .9, knit: .7, fleece: .55, linen: 1.25, denim: .8 }[p.fabric] || 1, [ta, tb] = sp.sw || [.010, .010], out = p.type === 'outer';
  const ease = y => { const r = ring(y), i = inner.torso(y); return clamp(((r[0] - i[0]) + (r[1] - i[1])) / 2, gapM, .05); }, slE = y => Math.max(gapM, lerp(ta, tb, smooth(L(.80), e1 ?? L(.5), y)) * k * (out && (sp.sw || [0])[1] < .03 ? .55 : 1));
  const Phi = new Float32Array(n), a0 = body.j('shoulder');
  for (let i = 0; i < n; i++) {
    const x = P[i * 3], y = P[i * 3 + 1], z = P[i * 3 + 2], nx = N[i * 3], ny = N[i * 3 + 1], nz = N[i * 3 + 2], w = WA[i], s = x < 0 ? -1 : 1; if (y < L(.655) && w < .3) { S[i * 3] = x; S[i * 3 + 1] = y; S[i * 3 + 2] = z; continue; }
    const yq = Math.min(y, L(.80)), [ea, eb, ez] = ring(yq), ph = Math.atan2(x / ea, (z - ez) / eb); Phi[i] = ph; const l = lay[i] * (y > L(.70) ? 1 : 0), off = l + lerp(gapM + .002 * k, ease(yq) * .6, smooth(L(.815), L(.75), y)), t = smooth(L(.703), L(.768), y);
    const tx = lerp(Math.sin(ph) * ea, x + nx * off, t), ty = y + ny * off * t, tz = lerp(ez + Math.cos(ph) * eb, z + nz * off, t);
    const A = body.arm(Math.min(y, L(.79))), cx = s * A[3], rx = x - cx, rz = z - A[2], rl = Math.hypot(rx, rz) || 1, r = smooth(L(.80), L(.745), y), e = lay[i] + lerp(gapM + .002 * k, slE(y), smooth(L(.80), L(.725), y));
    const ax = x + lerp(nx, rx / rl, r) * e, ay = y + ny * e * (1 - r), az = z + lerp(nz, rz / rl, r) * e, q = smooth(.12, .82, w);
    S[i * 3] = lerp(tx, ax, q); S[i * 3 + 1] = lerp(ty, ay, q); S[i * 3 + 2] = lerp(tz, az, q);
  }
  for (let it = 0; it < 7; it++) { const Q = S.slice(); for (let i = 0; i < n; i++) { const y = P[i * 3 + 1]; if (y < L(.712) && WA[i] < .5) continue; const m = .62 * bell(WA[i], .5, .42) + .16; let a = 0, b = 0, c = 0; const nb = SN[i]; for (const j of nb) { a += Q[j * 3]; b += Q[j * 3 + 1]; c += Q[j * 3 + 2]; } const d = nb.length; S[i * 3] = lerp(Q[i * 3], a / d, m); S[i * 3 + 1] = lerp(Q[i * 3 + 1], b / d, m); S[i * 3 + 2] = lerp(Q[i * 3 + 2], c / d, m); } }
  const N1 = quadN(S, F, n), armpit = [a0[0] - H * .022, L(.757)];
  for (let i = 0; i < n; i++) {
    const x = P[i * 3], y = P[i * 3 + 1], z = P[i * 3 + 2], w = WA[i], s = x < 0 ? -1 : 1; if (y < L(.66) && w < .3) continue; let d = 0;
    if (w < .97) { const dx = Math.abs(x) - armpit[0], dy = y - armpit[1], r = Math.hypot(dx, dy) / H, th = Math.atan2(dy, dx), E = ease(Math.min(y, L(.80))); d += (1 - w) * smooth(L(.703), L(.73), y) * (out ? .7 : 1) * ((.0045 + E * .22) * fold(th * 2.3, r * 7, seed + s + (z > 0 ? 0 : 9)) * smooth(.012, .05, r) * smooth(.17, .05, r) + .0022 * fold(x / H * 11, y / H * 13, seed + z * 3) * smooth(L(.825), L(.79), y)); }
    if (w > .03) { const A = body.arm(Math.min(y, L(.79))), an = Math.atan2(x - s * A[3], z - A[2]), E = slE(y), el = bell(y, L(.645), H * .05) * 1.3 + (e1 < L(.55) ? bell(y, e1 + H * .02, H * .05) : 0) + .35; d += w * (.0028 + E * .20) * el * fold(Math.sin(an) * 1.1 + y / H * 7 * s, y / H * 24, Math.cos(an) * 1.1 + seed + s) * smooth(L(.81), L(.77), y); }
    d *= stiff; for (let c = 0; c < 3; c++) S[i * 3 + c] += N1[i * 3 + c] * d;
    const cl = (S[i * 3] - x) * N[i * 3] + (S[i * 3 + 1] - y) * N[i * 3 + 1] + (S[i * 3 + 2] - z) * N[i * 3 + 2], mn = lay[i] + gapM * .8; if (cl < mn && y > L(.70)) for (let c = 0; c < 3; c++) S[i * 3 + c] += N[i * 3 + c] * (mn - cl);
  }
  const SNn = quadN(S, F, n), L2 = new Float32Array(n); for (let i = 0; i < n; i++) L2[i] = Math.max(lay[i], (S[i * 3] - P[i * 3]) * N[i * 3] + (S[i * 3 + 1] - P[i * 3 + 1]) * N[i * 3 + 1] + (S[i * 3 + 2] - P[i * 3 + 2]) * N[i * 3 + 2]);
  const V = f => { const a = new Float32Array(n); for (let i = 0; i < n; i++) a[i] = f(P[i * 3], P[i * 3 + 1], P[i * 3 + 2], i); return a; }, hem = (a, h = true) => { a.hem = h; return a; };
  const cami = sp.neck === 'cami', nk = cami ? null : neckOf(body, sp.neck || 'crew'), camiTop = ph => L(.757) + H * .012 * bell(Math.abs(ph), .55, .3) - H * .022 * bell(Math.abs(ph), PI, 1);
  const vN = hem(cami ? V((x, y, z, i) => camiTop(Phi[i]) - y) : V(nk.val)), vB = V((x, y, z, i) => WA[i] > .6 ? -1 : S[i * 3 + 1] - L(.7015)), vS = cami ? hem(V((x, y, z, i) => .42 - WA[i])) : V((x, y, z, i) => .5 - WA[i]);
  const vO = open ? hem(V((x, y, z, i) => z < ring(Math.min(y, L(.80)))[2] ? 1 : (Math.abs(Phi[i]) - gap(y)))) : null, uvT = i => [((Phi[i] - PI) / TAU + 2) % 1, S[i * 3 + 1]], uvA = i => { const s = P[i * 3] < 0 ? -1 : 1, A = body.arm(Math.min(P[i * 3 + 1], L(.79))); return [(Math.atan2((P[i * 3] - s * A[3]) * s, P[i * 3 + 2] - A[2]) / TAU + 1.25) % 1, S[i * 3 + 1]]; };
  const band = !cami && !open && ['crew', 'scoop', 'boat'].includes(sp.neck || 'crew') && !sp.placket ? H * .0125 : 0, sh = (a, d) => hem(a.map(v => v - d)), rep = 1.05 * H / 1.68, only = i => P[i * 3 + 1] > L(.67);
  const tor = [band ? sh(vN, band) : vN, vB, vS]; if (vO) tor.push(vO);
  add(cutMesh(S, SNn, tor, uvT, .0035, only), rep);
  if (band) { const S3 = S.map((v, i) => v + SNn[i] * .0011), up2 = hem(vN.map(v => band * 1.12 - v), false); add(cutMesh(S3, SNn, [vN, up2, vS], uvT, .004, only), rep, p.print ? ink(col) : col, { ...p, print: null, fabric: 'knit' }); }
  if (e1 != null && !cami) add(cutMesh(S, SNn, [V((x, y, z, i) => WA[i] - .5), hem(V((x, y) => y - e1)), vN], uvA, .0035, i => WA[i] > .05), .42, col, p, armHeat);
  /* surface lookups for collars, buttons and lapels */
  const tris = []; for (let f = 0; f < F.length; f += 4) { const q = [F[f], F[f + 1], F[f + 2], F[f + 3]]; if (Math.max(...q.map(i => P[i * 3 + 1])) < L(.69) || Math.min(...q.map(i => WA[i])) > .9) continue; tris.push([q[0], q[1], q[2]], [q[0], q[2], q[3]]); }
  const surf = (ph, y) => { const [ea, eb, ez] = ring(Math.min(y, L(.80))), dx = Math.sin(ph) * ea, dz = Math.cos(ph) * eb; if (y <= L(.703)) return null; let best = 0, bn = null; for (const [a, b, c] of tris) { const y0 = S[a * 3 + 1], y1 = S[b * 3 + 1], y2 = S[c * 3 + 1]; if (y < Math.min(y0, y1, y2) || y > Math.max(y0, y1, y2)) continue; const pt = []; for (const [i, j, m, q] of [[a, b, y0, y1], [b, c, y1, y2], [c, a, y2, y0]]) if ((m - y) * (q - y) <= 0 && m !== q) { const t = (y - m) / (q - m); pt.push([lerp(S[i * 3], S[j * 3], t), lerp(S[i * 3 + 2], S[j * 3 + 2], t) - ez]); } if (pt.length < 2) continue; const [u, v] = pt, ex = v[0] - u[0], ey = v[1] - u[1], det = dx * -ey + ex * dz; if (Math.abs(det) < 1e-12) continue; const r = (u[0] * -ey + ex * u[1]) / det, m = (dx * u[1] - dz * u[0]) / det; if (r > best && m > -.02 && m < 1.02) best = r; } return best ? [dx * best, y, ez + dz * best, ez] : null; };
  const zAt = (x, y, front) => { let z = front ? -9 : 9; for (const [a, b, c] of tris) { const X = [a, b, c].map(i => S[i * 3]), Y = [a, b, c].map(i => S[i * 3 + 1]), d = (Y[1] - Y[2]) * (X[0] - X[2]) + (X[2] - X[1]) * (Y[0] - Y[2]); if (Math.abs(d) < 1e-14) continue; const l1 = ((Y[1] - Y[2]) * (x - X[2]) + (X[2] - X[1]) * (y - Y[2])) / d, l2 = ((Y[2] - Y[0]) * (x - X[2]) + (X[0] - X[2]) * (y - Y[2])) / d, l3 = 1 - l1 - l2; if (l1 < -.02 || l2 < -.02 || l3 < -.02) continue; const v = l1 * S[a * 3 + 2] + l2 * S[b * 3 + 2] + l3 * S[c * 3 + 2]; z = front ? Math.max(z, v) : Math.min(z, v); } return Math.abs(z) > 8 ? nk.zr : z; };
  if (sp.neck === 'collar' || sp.lapel) {
    const C = 64, ce = [], f0 = sp.lapel ? .30 : .045, chest = () => [[B.chest, .8], [B.head, .2]];
    for (let j = 0; j <= C; j++) { const a = lerp(f0, 2 - f0, j / C) * PI, x = Math.sin(a) * nk.hw * .995, front = Math.cos(a) > 0, y = nk.yc(x, front ? 1 : 0), side = 1 - smooth(.0, .35, Math.abs(Math.cos(a))), z = lerp(zAt(x, y - H * .002, front), nk.zr, side); ce.push([a, x, y, z]); }
    for (let q = 0; q < 5; q++) { const o0 = ce.map(v => v.slice()); for (let j = 1; j < C; j++) for (const c of [2, 3]) ce[j][c] = (o0[j - 1][c] + o0[j][c] * 2 + o0[j + 1][c]) / 4; }
    const zm = nk.zr + H * .004, st = H * (sp.lapel ? .012 : .017), r0 = [], r1 = [], r2 = [], r3 = [], r4 = []; ce.forEach(([a, x, y, z], j) => { const fr = Math.max(0, Math.cos(a)), en = Math.min(j, C - j) / C, dx = x, dz = z - zm, l = Math.hypot(dx, dz) || 1, ox = dx / l, oz = dz / l, ed0 = sp.lapel ? smooth(-.01, .10, en) : 1, tip = sp.lapel ? 0 : bell(en, 0, .10), dn = (lerp(H * .010, H * .022, smooth(-.2, .8, Math.cos(a))) + tip * H * .010) * ed0, ou = lerp(.010, .015, fr) * H * ed0;
      r0.push([x, y - H * .002, z]); r1.push([x - ox * H * .002, y + st * .6 * ed0, z - oz * H * .002]); r2.push([x + ox * H * .002, y + st * ed0, z + oz * H * .002]); r3.push([x + ox * H * .009, y + st * .7 * ed0, z + oz * H * .009]); r4.push([x + ox * ou + Math.sin(a) * tip * H * .004, y - dn + st * .25 * ed0, z + oz * ou]); });
    /* lay the collar edge on the cloth */
    r4.forEach(q => { const fz = zAt(q[0], q[1], q[2] > zm); const cw = smooth(.012, .032, Math.abs(q[2] - zm) / H); if (Math.abs(fz - nk.zr) > 1e-9) q[2] = lerp(q[2], q[2] > zm ? Math.max(q[2] * .3 + (fz + H * .004) * .7, fz + H * .0035) : Math.min(q[2], fz - H * .0035), cw); });
    const r35 = r3.map((q, j) => q.map((v, c) => (v + r4[j][c]) / 2 + (c === 1 ? H * .002 : 0)));
    add(gridGeo(sp.lapel ? [r1, r2, r3, r35, r4] : [r0, r1, r2, r3, r35, r4], chest), .4, col, { ...p, print: p.print === 'petal' ? p.print : p.print });
  }
  if (cami) [-1, 1].forEach(s => { const xs = s * H * .047, pts = []; for (let f = 0; f < F.length; f += 4) for (let m = 0; m < 4; m++) { const a = F[f + m], b = F[f + (m + 1) % 4], xa = P[a * 3], xb = P[b * 3]; if (a > b || (xa - xs) * (xb - xs) >= 0) continue; const t = (xs - xa) / (xb - xa), y = lerp(P[a * 3 + 1], P[b * 3 + 1], t); if (y < L(.735)) continue; pts.push([xs + lerp(N[a * 3], N[b * 3], t) * .002, y + lerp(N[a * 3 + 1], N[b * 3 + 1], t) * .0025, lerp(P[a * 3 + 2], P[b * 3 + 2], t) + lerp(N[a * 3 + 2], N[b * 3 + 2], t) * .0025]); }
    const zc = body.torso(L(.75))[2]; pts.sort((u, v) => Math.atan2(v[2] - zc, v[1] - L(.735)) - Math.atan2(u[2] - zc, u[1] - L(.735))); if (pts.length > 4) add(gridGeo([pts.map(q => [q[0] - .0035, q[1], q[2]]), pts.map(q => [q[0], q[1] + .0008, q[2] + Math.sign(q[2] - zc) * .0008]), pts.map(q => [q[0] + .0035, q[1], q[2]])], () => [[B.chest, 1]]), .1); });
  return { lay: L2, surf, nk, camiTop };
}

/* ---------- garments ---------- */
function garment(p, col, i, body, inner, o) {
  const hide = [...(inner.hide || [])], S = SIZES[p.dept], sp = p.shape, { L, H } = body, out = [], pick = z => (S[z][i] + p.ease[ZN[z]]) * .01;
  const ref = makeBody({ kind: p.dept, h: S.h[i], bust: S.bust[i], waist: S.waist[i], hip: S.hip[i] });
  const fall = (f, from) => Math.max(.022, L(from) - (ref.L(from) - ref.L(f)));
  const fit = fitOf(p, i, body, o.bias), heatOf = z => { const q = fit.zones.find(k => k.z === z); return q ? HEAT[q.state] : null; };
  const hb = heatOf('bust') || heatOf('waist'), hw = heatOf('waist'), hh = heatOf('hip') || hw;
  const heat = o.heat ? y => { const t = smooth(L(.66), L(.72), y), u = smooth(L(.555), L(.60), y); return [0, 1, 2].map(k => lerp(lerp(hh[k], hw[k], u), hb[k], t)); } : null;
  const armHeat = o.heat ? () => hb : null;
  const add = (g, rep, c = col, pp = p, hf = heat) => { if (heat && !g.attributes.color) { const P = g.attributes.position, A = []; for (let k = 0; k < P.count; k++) A.push(...hf(P.getY(k))); g.setAttribute('color', new T.Float32BufferAttribute(A, 3)); } out.push({ g, m: clothMat(pp, c, rep, !!heat), garment: p.id }); };
  const hipB = B.hips, seed = p.id.length * 1.7 + i;
  const torsoW = (x, y) => { const s1 = smooth(L(.57), L(.67), y), s2 = smooth(L(.67), L(.77), y); return [[B.hips, 1 - s1], [B.spine, s1 * (1 - s2)], [B.chest, s2]]; };
  const skirtW = (x, y) => { if (y > L(.53)) return torsoW(x, y); const lp = !!inner.legPt, t = lp ? smooth(L(.55), L(.45), y) * .95 : smooth(L(.52), L(.27), y) * .8, s = clamp(.5 + x / (H * (lp ? .08 : .13))); return [[hipB, 1 - t + .001], [B.thL, t * s], [B.thR, t * (1 - s)]]; };
  const isLegs = p.type === 'bottom' && !sp.skirt, gapM = p.type === 'outer' ? .012 : .0045, ink = c => ({ ...c, y: c.y, x: '#' + new T.Color(p.print && p.print !== 'check' ? c.y : c.x).multiplyScalar(.72).getHexString() });

  if (!isLegs) {
    const tk = o.tuck && p.type === 'top';
    const upper = p.type !== 'bottom', y1n = upper ? L(.848) : fall(sp.rise || .636, .636);
    const hem = Math.max(fall(sp.end, upper ? .815 : .636), o.tuck && p.type === 'top' ? L(.585) : 0), hemC = (sp.hem ? sp.hem * (S.hip[i] / S.hip[p.dept === 'k' ? 2 : 2]) : (S.hip[i] + p.ease[2])) * .01;
    const cb = pick('bust'), cw = pick('waist'), ch = pick('hip'), yh = L(.52);
    const rows = [[Math.min(hem, yh - .02) - .001, hem < yh - .02 ? (sp.hem ? lerp(ch, hemC, .50) : hemC) : ch], [yh, Math.max(ch, 0)], [L(.63), cw], [L(.735), cb], [L(.775), cb * .99], [L(.805), cb * .9]];
    const Cg = curve(rows), hipR = inner.torso(yh);
    const ring = y => {
      if (y >= yh) {
        const [a, b, z] = inner.torso(y), k = b / a, C = circ(a, b), fade = (1 - smooth(L(.785), L(.832), y)) * (tk ? smooth(L(.618), L(.672), y) : 1), want = lerp(C, Math.max(C, Cg(y)[0]), fade);
        const A = Math.max(want / kf(k), a + gapM), e = A - a, bb = Math.max(A * k, b + gapM);
        return [a + e * lerp(.92, .74, smooth(L(.66), L(.77), y)), bb, z + (bb - b) * lerp(-.02, .18, smooth(L(.60), L(.75), y))];
      }
      const t = (yh - y) / Math.max(.05, yh - Math.min(hem, yh - .02)), k0 = hipR[1] / hipR[0], k = lerp(k0, .88, smooth(0, 1, t)), C = Math.max(Cg(y)[0], circ(hipR[0], hipR[1]) * (y > L(.45) ? 1.01 : 0));
      const lx = body.legx(y), lr = body.leg(y), mn = lx + lr[0] + gapM + .006, legIn = inner.leg ? inner.leg(y) : null;
      const w = smooth(yh, yh - H * .055, y), A0 = C / kf(k) + (p.type === 'outer' ? .010 * smooth(yh, yh - H * .015, y) : 0), cr = 1, A = lerp(A0, Math.max(A0, mn, legIn ? legIn[3] + legIn[0] + gapM + (p.type === 'outer' ? .020 : .006) : 0), w), B0 = A * k, bb = lerp(B0, Math.max(B0, lr[1] + .012, legIn ? legIn[1] * (legIn[3] ? cr : 1) + Math.abs(legIn[2]) + (p.type === 'outer' ? .026 : .008) : 0), w);
      return [A, bb, lerp(hipR[2], 0, t)];
    };
    const n = sp.pleat || (p.dept === 'k' ? 11 : 13), anchor = upper ? L(.71) : y1n, soft = p.fabric === 'satin' || p.fabric === 'crepe' ? 1.25 : 1;
    const disp = (ph, y) => {
      const [a, b] = ring(y), body0 = y > yh ? inner.torso(y) : hipR, ease = clamp((circ(a, b) - circ(body0[0], body0[1])) / TAU, 0, .2), d = clamp((anchor - y) / Math.max(.1, anchor - hem));
      if (sp.pleat) { const s = (ph / TAU * n % 1 + 1) % 1; return (Math.abs(s - .62) / .62) * lerp(.002, .030, d); }
      const wv = Math.sin(ph * n + seed + Math.sin(y * 5) * .5) * .55 + Math.sin(ph * (n * 1.62 | 0) + seed * 2 + y * 3) * .3 + Math.sin(ph * 5 + seed) * .3;
      const full = sp.hem ? clamp((hemC - ch) * .03, 0, .034) * smooth(yh, hem, y) ** .8 : 0, drape = (Math.min(.026, ease * .30 * soft) * d ** 1.3 + full) * wv;
      const crease = upper ? .0075 * fold(Math.sin(ph) * 1.5 + y / H * 5 * Math.sin(ph), y / H * 19, Math.cos(ph) * 1.5 + seed) * bell(y, L(.645), H * .07) * (p.fabric === 'fleece' ? .6 : 1) : 0;
      const li = y < yh && inner.leg ? inner.leg(y) : null, lo = li && p.type === 'outer' ? 0 : li ? Math.min(0, .005 - Math.min(a - li[3] - li[0], b - li[1] * (li[3] ? 1.2 : 1) - Math.abs(li[2]))) : -.004 - ease * .55; const push = y < yh && inner.legPt ? need(ph, y) * smooth(yh, yh - H * .03, y) : 0;
      if (push > 0 && drape < push) return push + Math.max(0, drape) * .3; return (tk ? smooth(L(.63), L(.67), y) : 1) * Math.max(lo, -.004 - ease * .55, drape) + crease * (p.type === 'outer' ? .8 : 1.3);
    };
    /* cloth is pushed clear of the actual trouser surface beneath it, direction by direction */
    const needs = new Map(), need = (ph, y) => {
      const key = Math.round(y * 500); let t = needs.get(key);
      if (!t) { t = new Float32Array(33); const [a, b, z] = ring(y); for (let q = 0; q < 72; q++) { const [px, pz] = inner.legPt(q / 72 * TAU, y); if (px < 0) continue; const u = px / a, v = (pz - z) / b, r = Math.hypot(u, v), bin = Math.min(31, Math.floor(Math.atan2(u, v) / PI * 32)), d = (r - 1) * Math.min(a, b) + .013; for (let n = -1; n < 3; n++) if (bin + n >= 0 && bin + n < 33) t[bin + n] = Math.max(t[bin + n], d); } needs.set(key, t); }
      const s = Math.abs(ph) / PI * 32, i = Math.min(31, Math.floor(s)); return lerp(t[i], t[i + 1], s - i);
    };
    const F = L(.848), neck = { crew: [.012, .5], scoop: [.055, .62], v: [.088, .46], deep: [.112, .5], boat: [.012, 1.0], collar: [.02, .42], cami: null }[sp.neck || 'crew'];
    let top = null, shell = null;
    const open = p.type === 'outer', gap = open ? y => lerp(sp.open || .34, .20, smooth(L(.52), L(.66), y)) + .22 * smooth(L(.76), L(.84), y) + .1 * smooth(L(.5), L(.1), y) : null;
    const yJ = L(.7035); add(loft({ rows: hem < L(.4) ? 74 : 40, cols: sp.pleat ? n * 6 : 116, y0: hem, y1: upper ? yJ : y1n, ring, disp, gap, bones: hem < L(.47) ? skirtW : torsoW, thick: .0032, open1: !upper, color: heat }), 1.05 * H / 1.68);
    const e1 = sp.sleeve ? fall(sp.sleeve, .815) : null;
    if (upper) shell = upperShell({ p, sp, body, inner, ring, gapM, seed, e1, open, gap, add, col, ink, heat, armHeat, o });
    const at = (ph, y) => { const q = shell && shell.surf(ph, y); if (q) return q; const r = ring(y), d = disp(ph, y); return [Math.sin(ph) * (r[0] + d), y, r[2] + Math.cos(ph) * (r[1] + d), r[2]]; };
    const pad = y => sp.pleat ? lerp(.002, .030, clamp((anchor - y) / Math.max(.1, anchor - hem))) : sp.hem ? clamp((hemC - ch) * .03, 0, .034) * smooth(yh, hem, y) ** .8 * 1.2 : (() => { const q = ring(y), t = inner.torso(y); return tk ? 0 : clamp((circ(q[0], q[1]) - circ(t[0], t[1])) / TAU * .44, 0, .028) * clamp((anchor - y) / Math.max(.1, anchor - hem)) ** 1.2; })();
    const inR = { torso: y => { const r = ring(Math.max(y, hem)); if (y >= hem) return [r[0] + .002 + pad(y), r[1] + .002 + pad(y), r[2]]; const a = inner.torso(y), h0 = inner.torso(hem), k = 1 - smooth(hem, hem - H * .10, y); return [a[0] + (r[0] - h0[0]) * k, a[1] + (r[1] - h0[1]) * k, a[2]]; }, leg: hem < L(.47) ? y => { if (y < hem) { const q = inner.leg ? inner.leg(y) : [...body.leg(y), body.legx(y)], h0 = ring(hem), e0 = pad(hem), k = 1 - smooth(hem, hem - H * .22, y); return k > 0 ? [lerp(q[0] + q[3], h0[0] + e0, k), lerp(q[1], h0[1] + e0, k), lerp(q[2], h0[2], k), 0] : q; } const r = ring(y), e = pad(y); return [r[0] + e, r[1] + e, r[2], 0]; } : inner.leg, arm: inner.arm };
    if (shell && sp.neck === 'collar' && !open || sp.placket) { const yt = shell.nk.yc(0, 1) - H * .014; for (let k = 0; k < 7; k++) { const y = lerp(Math.max(hem + H * .045, L(.50)), yt, k / 6), q = at(0, y); out.push({ dot: [0, y, q[2] + .0035, H * .0031], g: null, w: torsoW(0, y), garment: p.id }); } }
    if (open && sp.lapel) [1, -1].forEach(s => { const lo = L(p.fabric === 'denim' ? .72 : .635), hi = L(.829), rows = []; for (let r = 0; r <= 22; r++) { const v = r / 22, y = lerp(lo, hi, v), g0 = gap(y), wd = .62 * Math.sin(Math.min(1, v * 1.12) * PI * .56) * (v > .80 ? 1 - (v - .8) * 1.4 : 1), row = []; for (let j = 0; j <= 8; j++) { const ph = s * (g0 + wd * j / 8), q = at(ph, y), e = .0045 + .006 * Math.sin(j / 8 * PI), l = Math.hypot(q[0], q[2] - q[3]) || 1; row.push([q[0] + q[0] / l * e, y, q[2] + (q[2] - q[3]) / l * e]); } rows.push(row); } add(gridGeo(rows, q => torsoW(q[0], q[1])), .3, { ...col, x: '#' + new T.Color(col.x).multiplyScalar(.86).getHexString() }); });
    if (sp.belt) add(loft({ rows: 5, cols: 90, y0: L(.618), y1: L(.645), ring: y => { const r = ring(y); return [r[0] + .005, r[1] + .005, r[2]]; }, disp: (ph, y) => Math.max(0, disp(ph, y)), bones: torsoW, thick: .0025 }), .9, o.heat ? col : ink(col), { ...p, print: null });
    if (sp.placket) { const y0 = Math.max(hem + .004, hem), y1 = shell.nk.yc(0, 1) - .001, rows = []; for (let r = 0; r <= 46; r++) { const y = lerp(y0, y1, r / 46), q = at(0, y), w = .0145 * H / 1.7; rows.push([[-w, y, q[2] - .0015], [-w, y, q[2] + .0014], [0, y, q[2] + .0022], [w, y, q[2] + .0014], [w, y, q[2] - .0015]]); } add(gridGeo(rows, q => hem < L(.47) ? skirtW(q[0], q[1]) : torsoW(q[0], q[1])), .1); }
    if (shell) { inR.lay = shell.lay; if (sp.sleeve) hide.push([2, e1 + H * .02]); if (shell.nk) hide.push([0, shell.nk]); hide.push([4, L(.745)]); }
    if (hem < L(.47)) hide.push([3, hem + H * .07]); inR.hide = hide;
    return { parts: out, inner: inR, fit, wide: hem < L(.47) ? ring(L(.45))[0] + (sp.hem ? .03 : .012) : 0 };
  }

  /* trousers and shorts */
  const rise = fall(sp.rise || .632, .632), end = fall(sp.end, .632), cw = pick('waist'), ch = pick('hip'), Cg = curve([[L(.47), ch * .98], [L(.52), ch], [L(.60), lerp(cw, ch, .4)], [L(.645), cw]]);
  const ring = y => { const [a, b, z] = inner.torso(y), k = b / a, C = circ(a, b), A = Math.max(Math.max(C, Cg(y)[0]) / kf(k), a + gapM); return [A, Math.max(A * k, b + gapM), z]; };
  const crotch = L(.474), hipE = (ring(L(.52))[0] - inner.torso(L(.52))[0]);
  const legR0 = y => { const r = body.leg(y), t = smooth(L(.49), L(.28), y), u = smooth(L(.28), end, y), e = lerp(Math.max(.008, hipE * .9), sp.leg[0], t), E = lerp(e, sp.leg[1], u); const base = lerp(r[0], Math.max(r[0], H * .026), u); return [base + E, Math.max(r[1], base) + E * 1.04, r[2] * (1 - u * .7)]; };
  const kk = y => smooth(L(.41), L(.482), y), legC = y => { const r = legR0(y); return [...r, body.legx(y) + (r[0] - body.leg(y)[0]) * .32 * smooth(L(.47), L(.3), y)]; };
  const legR = y => { const r = legC(y), k = kk(y); if (!k) return r; const q = ring(y); return [lerp(r[0], q[0] / 2, k), lerp(r[1], q[1], k), lerp(r[2], q[2], k), lerp(r[3], q[0] / 2, k)]; };
  const legPt = s => (ph, y, d) => { const r = legC(y), k = kk(y), sn = Math.sin(ph), cs = Math.cos(ph), X = s * r[3] + sn * (r[0] + d), Z = r[2] + cs * (r[1] + d); if (!k) return [X, Z]; const q = ring(y), out = sn * s > 0; return [lerp(X, out ? sn * (q[0] + d) : s * .0006, k), lerp(Z, q[2] + cs * (q[1] + d), k)]; };
  const legW = s => (x, y) => { const t = smooth(L(.55), L(.45), y), k = smooth(L(.31), L(.25), y), [a, b, a2] = s > 0 ? [B.thL, B.shL, B.thR] : [B.thR, B.shR, B.thL]; if (y > L(.56)) return torsoW(x, y); const own = lerp(1, clamp(.5 + s * x / (H * .07)), smooth(L(.425), L(.475), y)); return k ? [[a, 1 - k], [b, k]] : [[B.hips, 1 - t + .0001], [a, t * own], [a2, t * (1 - own)]]; };
  add(loft({ rows: 5, cols: 84, y0: rise - H * .021, y1: rise + .002, ring: y => { const r = ring(y); return [r[0] + .0028, r[1] + .0028, r[2]]; }, bones: torsoW, thick: .002 }), 1, o.heat ? col : ink(col));
  [1, -1].forEach(s => add(loft({ rows: 92, cols: 64, y0: end, y1: rise, pt: legPt(s), ring: legC, bones: legW(s), thick: .003, color: heat,
    disp: (ph, y) => { const t = smooth(L(.45), end, y), c1 = sp.crease ? .006 * (bell(ph, 0, .16) + bell(Math.abs(ph), PI, .16)) * smooth(L(.52), L(.42), y) : 0; return c1 + sp.leg[1] * .13 * t * Math.sin(ph * 4 + seed + y * 2) + .0085 * fold(Math.sin(ph) * 1.2 + y / H * 6, y / H * 22, Math.cos(ph) * 1.2 + seed + s) * (bell(y, L(.29), H * .055) + (end < L(.2) ? 1.2 : .3) * bell(y, end + H * .03, H * .05) + .8 * bell(y, L(.455), H * .045) + .25); } }), .6));
  if (sp.cuff) [1, -1].forEach(s => add(loft({ rows: 6, cols: 40, y0: end - H * .003, y1: end + H * .022, ring: y => { const r = legR(end); return [r[0] + .003, r[1] + .003, r[2], s * r[3]]; }, bones: legW(s), thick: .003 }), .5, o.heat ? col : ink(col)));
  return { parts: out, fit, inner: { lay: inner.lay, hide: [...hide, [3, end + H * .02]], legPt: (ph, y) => y < end ? [0, 0] : legPt(1)(ph, y, 0), torso: y => y < rise ? (r => [r[0] + .003, r[1] + .003, r[2]])(ring(y)) : inner.torso(y), leg: legR, arm: inner.arm } };
}

/* ---------- skin, eyes, hair, shoes ---------- */
let pore; function pores() {
  if (pore) return pore; const Nn = 512, c = document.createElement('canvas'), d = document.createElement('canvas'); c.width = c.height = d.width = d.height = Nn; const x = c.getContext('2d'), z = d.getContext('2d'), a = x.createImageData(Nn, Nn), b = z.createImageData(Nn, Nn), R = rng(41), per = (u, v, f, s) => { const w = (p, q) => hash(((p % f) + f) % f, ((q % f) + f) % f, s), i = Math.floor(u * f), j = Math.floor(v * f), t = u * f - i, r = v * f - j, e = t * t * (3 - 2 * t), g = r * r * (3 - 2 * r); return lerp(lerp(w(i, j), w(i + 1, j), e), lerp(w(i, j + 1), w(i + 1, j + 1), e), g) - .5; };
  for (let j = 0; j < Nn; j++) for (let i = 0; i < Nn; i++) { const u = i / Nn, v = j / Nn, m = per(u, v, 6, 1) * .10 + per(u, v, 17, 2) * .07 + per(u, v, 60, 3) * .05, p = per(u, v, 120, 5) + per(u, v, 200, 6) * .8, k = (j * Nn + i) * 4; a.data[k] = 243 + m * 90; a.data[k + 1] = 240 + m * 140; a.data[k + 2] = 238 + m * 150; a.data[k + 3] = 255; b.data[k] = b.data[k + 1] = b.data[k + 2] = 128 + p * 95; b.data[k + 3] = 255; }
  x.putImageData(a, 0, 0); z.putImageData(b, 0, 0); for (let i = 0; i < 70; i++) { x.globalAlpha = .10 + R() * .16; x.fillStyle = '#7a4630'; x.beginPath(); x.arc(R() * Nn, R() * Nn, .8 + R() * 1.6, 0, TAU); x.fill(); }
  const t = (q, s) => { const m = new T.CanvasTexture(q); m.wrapS = m.wrapT = T.RepeatWrapping; m.anisotropy = 8; if (s) m.colorSpace = T.SRGBColorSpace; return m; }; return pore = { map: t(c, 1), bump: t(d) };
}
/* light that travels under the skin: the shadow edge turns warm instead of grey */
const soften = m => { m.onBeforeCompile = s => { s.fragmentShader = s.fragmentShader.replace('#include <lights_physical_pars_fragment>', T.ShaderChunk.lights_physical_pars_fragment.replace('vec3 irradiance = dotNL * directLight.color;', 'float rawNL = dot( geometryNormal, directLight.direction ); vec3 wr = vec3( .22, .10, .07 ); vec3 irradiance = clamp( ( rawNL + wr ) / ( 1. + wr ), 0., 1. ) * directLight.color;')); }; return m; };
const irisTex = new Map();
function iris(hex) {
  if (irisTex.has(hex)) return irisTex.get(hex); const N = 512, c = document.createElement('canvas'); c.width = c.height = N; const x = c.getContext('2d'), R = rng(23), C = new T.Color(hex), sh = (k, o) => '#' + (o ? C.clone().lerp(new T.Color(o), k) : C.clone().multiplyScalar(1.5 + 3.5 * k)).getHexString();
  x.fillStyle = '#e4dcd7'; x.fillRect(0, 0, N, N); const g = x.createRadialGradient(N / 2, N / 2, N * .16, N / 2, N / 2, N * .5); g.addColorStop(0, 'rgba(240,234,230,0)'); g.addColorStop(1, 'rgba(178,120,108,.75)'); x.fillStyle = g; x.fillRect(0, 0, N, N);
  x.strokeStyle = 'rgba(170,60,50,.16)'; for (let i = 0; i < 46; i++) { let a = R() * TAU, r = N * (.44 - R() * .05); x.beginPath(); x.moveTo(N / 2 + Math.cos(a) * r, N / 2 + Math.sin(a) * r); for (let k = 0; k < 5; k++) { a += (R() - .5) * .12; r -= N * .03; x.lineTo(N / 2 + Math.cos(a) * r, N / 2 + Math.sin(a) * r); } x.lineWidth = 1; x.stroke(); }
  const r = N * .163, q = x.createRadialGradient(N / 2, N / 2, r * .3, N / 2, N / 2, r); q.addColorStop(0, sh(.12)); q.addColorStop(.62, sh(.06)); q.addColorStop(.86, sh(.45, '#000')); q.addColorStop(1, '#17100f'); x.fillStyle = q; x.beginPath(); x.arc(N / 2, N / 2, r, 0, TAU); x.fill();
  for (let i = 0; i < 260; i++) { const a = R() * TAU, r0 = r * (.38 + R() * .1), r1 = r * (.62 + R() * .3); x.strokeStyle = R() > .5 ? sh(.35 * R()) : sh(.5 * R(), '#000'); x.globalAlpha = .35; x.lineWidth = 1 + R(); x.beginPath(); x.moveTo(N / 2 + Math.cos(a) * r0, N / 2 + Math.sin(a) * r0); x.lineTo(N / 2 + Math.cos(a + .03) * r1, N / 2 + Math.sin(a + .03) * r1); x.stroke(); }
  x.globalAlpha = 1; x.fillStyle = '#060404'; x.beginPath(); x.arc(N / 2, N / 2, r * .42, 0, TAU); x.fill(); x.globalAlpha = .22; x.lineWidth = 7; x.strokeStyle = '#3a2b28'; x.beginPath(); x.arc(N / 2, N / 2, r, 0, TAU); x.stroke(); x.globalAlpha = 1;
  x.fillStyle = '#fff'; x.globalAlpha = .9; x.beginPath(); x.arc(N / 2 - r * .34, N / 2 - r * .36, r * .13, 0, TAU); x.fill(); x.globalAlpha = .35; x.beginPath(); x.arc(N / 2 + r * .36, N / 2 + r * .30, r * .09, 0, TAU); x.fill(); x.globalAlpha = 1;
  const t = new T.CanvasTexture(c); t.colorSpace = T.SRGBColorSpace; t.anisotropy = 8; irisTex.set(hex, t); return t;
}
function eyeGeo(r) { const P = [], U = [], I = [], a = 26, s = 40; for (let i = 0; i <= a; i++) for (let j = 0; j <= s; j++) { const t = i / a * PI * .62, q = j / s * TAU, b = 1 + .055 * smooth(.62, .25, t); P.push(Math.sin(t) * Math.cos(q) * r * b, Math.sin(t) * Math.sin(q) * r * b, Math.cos(t) * r * b); U.push(.5 + Math.cos(q) * t / PI * .96, .5 + Math.sin(q) * t / PI * .96); if (i < a && j < s) { const k = i * (s + 1) + j; I.push(k, k + s + 1, k + 1, k + 1, k + s + 1, k + s + 2); } } const g = new T.BufferGeometry(); g.setAttribute('position', new T.Float32BufferAttribute(P, 3)); g.setAttribute('uv', new T.Float32BufferAttribute(U, 2)); g.setIndex(I); g.computeVertexNormals(); return g; }
/* strands: many thin ribbons, shaded by the volume they sit in */
function strands(list, col, width, vary = .35) {
  const P = [], N = [], C = [], I = [], SI = [], SKW = [], base = new T.Color(col), c = new T.Color(), a = new T.Vector3(), t = new T.Vector3(), sd = new T.Vector3(); let v = 0; const hsl = {}; base.getHSL(hsl);
  list.forEach((s, q) => { const pts = s.p, m = pts.length, k = hash(q, 3, 1); c.setHSL(hsl.h + (k - .5) * .015, clamp(hsl.s * (.85 + .3 * hash(q, 5, 2))), clamp(hsl.l * (1 - vary * .5 + vary * k) + (k > .93 ? .03 : 0) + .012));
    for (let i = 0; i < m; i++) { const p = pts[i], A = pts[Math.max(0, i - 1)], Z = pts[Math.min(m - 1, i + 1)], u = i / (m - 1); t.set(Z[0] - A[0], Z[1] - A[1], Z[2] - A[2]).normalize(); const n = s.n ? s.n[i] : p[3]; a.set(n[0], n[1], n[2]); sd.crossVectors(a, t).normalize(); a.addScaledVector(t, -a.dot(t) * .85).normalize(); const w = width * (s.w || 1) * (1 - u ** 3 * .82) * .5, dk = lerp(s.root ?? .55, 1.05, Math.min(1, u * 1.8)); a.addScaledVector(sd, (k - .5) * .7).normalize();
      P.push(p[0] - sd.x * w, p[1] - sd.y * w, p[2] - sd.z * w, p[0] + sd.x * w, p[1] + sd.y * w, p[2] + sd.z * w); N.push(a.x, a.y, a.z, a.x, a.y, a.z); C.push(c.r * dk, c.g * dk, c.b * dk, c.r * dk, c.g * dk, c.b * dk); const cw = s.c ? s.c(p) : 0; for (let e = 0; e < 2; e++) { SI.push(B.head, B.chest, 0, 0); SKW.push(1 - cw, cw, 0, 0); }
      if (i < m - 1) { I.push(v, v + 1, v + 3, v, v + 3, v + 2); } v += 2; } });
  const g = new T.BufferGeometry(); g.setAttribute('position', new T.Float32BufferAttribute(P, 3)); g.setAttribute('normal', new T.Float32BufferAttribute(N, 3)); g.setAttribute('color', new T.Float32BufferAttribute(C, 3)); g.setAttribute('skinIndex', new T.Uint16BufferAttribute(SI, 4)); g.setAttribute('skinWeight', new T.Float32BufferAttribute(SKW, 4)); g.setIndex(I); return g;
}
const hairCache = new Map();
function skinData(body) { const b = Object.getPrototypeOf(body); if (!b.SN) { b.SP = b.P.subarray(0, NS * 3); b.SN = quadN(b.SP, HB.fs, NS); } return b; }
function rootsOf(body, k, n) { const { SP, SN: N } = skinData(body), r = HB[k], w = HB[k + 'w'], o = []; for (let i = 0; i < Math.min(n, r.length / 3); i++) { const a = r[i * 3] * 3, b = r[i * 3 + 1] * 3, c = r[i * 3 + 2] * 3, u = w[i * 2] / 255, v = w[i * 2 + 1] / 255, q = 1 - u - v, g = (A, j) => A[a + j] * q + A[b + j] * u + A[c + j] * v; o.push({ p: [g(SP, 0), g(SP, 1), g(SP, 2)], n: [g(N, 0), g(N, 1), g(N, 2)] }); } return o; }
function headBox(body) { const { SP } = skinData(body), { H } = body, e = body.j('eye'); let zmin = 9, zmax = -9, xm = 0; for (let i = 0; i < NS; i++) { const y = SP[i * 3 + 1]; if (y > e[1] + H * .034) { zmin = Math.min(zmin, SP[i * 3 + 2]); zmax = Math.max(zmax, SP[i * 3 + 2]); xm = Math.max(xm, Math.abs(SP[i * 3])); } } return { x: xm, z: (zmin + zmax) / 2, d: (zmax - zmin) / 2, y: e[1] + H * .006, top: H, ey: e[1], ez: e[2], ex: e[0], zmin, zmax }; }
function hairList(body, style, lite) {
  const { H, L } = body, hb = headBox(body), S = body.kind === 'k' ? 1.12 : 1, h = H * S, out = [], n = { crop: 9000, afro: 9000, curls: 7000 }[style] || 7000, R = rng(77), norm = v => { const l = Math.hypot(...v) || 1; return [v[0] / l, v[1] / l, v[2] / l]; }, C = [0, hb.y, hb.z], ax = hb.x, ay = hb.top - hb.y, az = hb.d;
  const surf = (p, off) => { const d = [p[0] / (ax + off), (p[1] - C[1]) / (ay + off), (p[2] - C[2]) / (az + off)]; if (d[1] < 0) d[1] = 0; const l = Math.hypot(...d); return [l, d]; }, push = (p, off) => { if (p[1] < C[1]) return; const [l, d] = surf(p, off); if (l < 1 && l > 1e-4) { p[0] = d[0] / l * (ax + off); if (d[1] > 0) p[1] = C[1] + d[1] / l * (ay + off); p[2] = C[2] + d[2] / l * (az + off); } }, vol = p => norm([p[0] / ax, Math.max(-.1, (p[1] - C[1]) / ay), (p[2] - C[2]) / az]);
  const knot = style === 'bun' ? [0, hb.y + ay * .55, hb.zmin - h * .010] : [0, hb.y + ay * .42, hb.zmin - h * .008];
  rootsOf(body, 'rs', lite ? n * .5 | 0 : n).forEach((r, q) => {
    const k = R(), m = R(), g = R(), p = r.p.slice(), nn = norm(r.n), up = (p[1] - hb.y) / ay, a = Math.atan2(p[0], p[2] - C[2]), sg = p[0] < 0 ? -1 : 1, pts = [], N = [];
    if (style === 'crop') {
      const len = h * lerp(.0060, .017, smooth(.15, .85, up)) * (.7 + .5 * k), cm = up > .3 ? norm([.45 + (m - .5) * .5, -.05, .8 - Math.abs(a) * .45]) : norm([0, -1, -.25]); let d = norm(nn.map((v, i) => v * (.55 + .2 * smooth(.4, .9, up)) + cm[i] * .9)); const cl = noise(p[0] / h * 90, p[1] / h * 90, p[2] / h * 90) * .5; for (let i = 0; i <= 4; i++) { pts.push(p.slice()); N.push(norm(nn.map((v, j) => v + d[j] * .2))); const e = len / 4; for (let j = 0; j < 3; j++) p[j] += d[j] * e; d = norm(d.map((v, j) => v * .86 + cm[j] * .30 - nn[j] * .10 + (j === 0 ? cl * .3 : 0))); push(p, h * .0012); }
    } else if (style === 'afro' || style === 'curls') {
      const af = style === 'afro', len = h * (af ? .046 : lerp(.046, .074, smooth(.9, .1, up))) * (.72 + .36 * k) * lerp(.42, 1, smooth(-.75, .15, up)), rr = h * (af ? .0026 : .0050) * (.7 + .6 * m), st = lite ? 9 : af ? 13 : 18, tw = af ? 5 : 4.2, d = norm([nn[0], nn[1] * (af ? 1 : .8) + .12, nn[2]]), s1 = norm([d[1], -d[0], .01]), s2 = [d[1] * s1[2] - d[2] * s1[1], d[2] * s1[0] - d[0] * s1[2], d[0] * s1[1] - d[1] * s1[0]], cn = noise(p[0] / h * 60, p[1] / h * 60, p[2] / h * 60) * 3; const c = p.slice(); if (!af && up > .45 && Math.abs(a) < 1) { d[1] += .7; d[2] -= .35; }
      for (let i = 0; i <= st; i++) { const t = i / st, f = t * tw * TAU + cn + g * 1.2, w = rr * Math.min(1, t * 4); pts.push([0, 1, 2].map(j => c[j] + (s1[j] * Math.cos(f) + s2[j] * Math.sin(f)) * w)); N.push(norm(d.map((v, j) => v + (s1[j] * Math.cos(f) + s2[j] * Math.sin(f)) * .8))); const dr = af ? 0 : Math.min(1, t * 1.7); for (let j = 0; j < 3; j++) c[j] += (d[j] * (af ? 1 : Math.max(.08, 1 - 1.5 * t)) - (j === 1 ? dr : 0)) * len / st; if (!af) push(c, h * .006); }
    } else if (style === 'bun' || style === 'pony') {
      const of = h * (.0012 + .0045 * k), st = 9, a0 = p.slice(); for (let i = 0; i <= st; i++) { const t = i / st, e = t * t * (3 - 2 * t); const w = [lerp(a0[0], knot[0] + (g - .5) * h * .012, e), lerp(a0[1], knot[1] + (m - .5) * h * .012, e) + Math.sin(t * PI) * h * .006 * (up > .5 ? 1 : 0), lerp(a0[2], knot[2], e)]; push(w, i ? of : 0); pts.push(w); N.push(vol(w)); }
      if (style === 'pony' && q % 2 === 0) { const T0 = [], TN = [], th = g * TAU, w0 = Math.sqrt(m), ln = H * lerp(.13, .17, k); for (let i = 0; i <= 14; i++) { const t = i / 14, rr = h * .017 * w0 * Math.sin(Math.min(1, t * 1.25 + .16) * PI * .58) * (1 - t * t * .35), y = knot[1] + h * .012 * Math.sin(t * 3) - t * ln, z = knot[2] - h * (.006 + .034 * Math.sin(Math.min(1, t * 1.5) * PI * .5) - .016 * t); T0.push([knot[0] + Math.cos(th) * rr * 1.15 + Math.sin(t * 9 + th * .3) * h * .0012, y, z + Math.sin(th) * rr]); TN.push(norm([Math.cos(th) * w0, .15, Math.sin(th) * w0 - .5 * (1 - w0)])); } out.push({ p: T0, n: TN, w: 1.2, root: .7 }); }
      if (style === 'bun' && q % 3 === 0) { const T0 = [], TN = [], r0 = h * .024, f0 = g * TAU, ti = m * 1.2 - .6; for (let i = 0; i <= 12; i++) { const f = f0 + i / 12 * 2.6, tub = h * .0095 * Math.sqrt(k), v = i / 12 * 5 + m * TAU, rad = r0 * .55 + Math.cos(v) * tub, pz = Math.sin(v) * tub + h * .003 * ti; T0.push([knot[0] + Math.cos(f) * rad, knot[1] + Math.sin(f) * rad, knot[2] - h * .010 - pz - h * .004]); TN.push(norm([Math.cos(f) * Math.cos(v), Math.sin(f) * Math.cos(v), -.35 - Math.abs(Math.sin(v))])); } out.push({ p: T0, n: TN, root: .8 }); }
    } else { /* bob, long, wavy: parted, falling under their own weight */
      const bob = style === 'bob', part = h * .010, side = p[0] > part ? 1 : -1, endY = bob ? L(.868) + h * (.014 * k) : lerp(L(.755), L(.70), k) , st = lite ? 14 : 22, of0 = h * lerp(.0018, .0115, k ** 1.2), wv = style === 'wavy', fr = norm([side * (.9 - .3 * smooth(0, 1.2, Math.abs(a))), .12, -.42 - .5 * smooth(.4, 1.4, Math.abs(a))]); let d = norm(fr.map((v, j) => v - nn[j] * (fr[0] * nn[0] + fr[1] * nn[1] + fr[2] * nn[2]) + nn[j] * .06)); const len = Math.max(h * .05, p[1] - endY + h * .055 * smooth(.3, 1, up)), e = len / st, ph = noise(p[0] / h * 22 + side * 9, p[1] / h * 14, p[2] / h * 22) * 5;
      for (let i = 0; i <= st; i++) { const t = i / st; const w = p.slice(); if (wv) { const am = h * .0055 * smooth(.2, .6, t); w[0] += Math.sin(t * 15 + ph) * am; w[2] += Math.cos(t * 15 + ph) * am * .8; } else w[0] += Math.sin(t * 5 + ph) * h * .0012 * t; if (w[1] < endY - h * .004 && i > 3) break; pts.push(w); const f = smooth(L(.90), L(.86), w[1]); N.push(norm([w[0] / (ax * 1.2), .12, (w[2] - C[2]) / az * (1 - f) - f * .8 + (1 - f) * .02])); for (let j = 0; j < 3; j++) p[j] += d[j] * e;
        const below = p[1] < hb.y, of = of0 + (bob ? h * .003 : 0); if (!below) { push(p, of); const [l2, d2] = surf(p, of); if (l2 > 1.045) { p[0] = d2[0] / l2 * 1.045 * (ax + of); if (d2[1] > 0) p[1] = C[1] + d2[1] / l2 * 1.045 * (ay + of); p[2] = C[2] + d2[2] / l2 * 1.045 * (az + of); } } else { const q2 = Math.hypot(p[0] / (ax + of), (p[2] - C[2]) / (az + of)), nk = smooth(hb.y, L(.862), p[1]); if (q2 < 1 && nk < .6) { const s0 = lerp(1, q2, nk); p[0] *= s0 / q2; p[2] = C[2] + (p[2] - C[2]) * s0 / q2; }
          { const mx = ax * lerp(1.03, .80, smooth(hb.y, L(.85), p[1])) + of; if (!bob && Math.abs(p[0]) > mx) p[0] = lerp(p[0], Math.sign(p[0]) * mx, .22); }
          /* hair in front goes behind the ear and shoulder */ if (!bob) { const bz = body.torso(Math.min(L(.84), Math.max(p[1], L(.74)))), back = bz[2] - bz[1] - h * (.008 + .016 * m), zt = p[1] < L(.86) ? back : lerp(C[2] - az * .55, C[2] - az * .9, k); p[2] = lerp(p[2], Math.min(p[2], zt), .10 + .5 * nk); const lim = h * lerp(.050, .062, g); if (Math.abs(p[0]) > lim) p[0] = lerp(p[0], Math.sign(p[0]) * lim, .35 * nk); } else { p[0] = lerp(p[0], Math.sign(p[0]) * Math.max(Math.abs(p[0]), h * .040 * Math.abs(Math.sin(a))), .3); if (Math.abs(a) < 1.25) p[2] = Math.min(p[2], C[2] + az * .30); } }
        const dn = below ? .55 : .16 + .45 * smooth(.4, 1.5, Math.abs(p[0]) / ax + (C[2] - p[2]) / az); d = norm([d[0] * (1 - dn), d[1] * (1 - dn) - dn, d[2] * (1 - dn)]); }
    }
    if ((style === 'bob' || style === 'long' || style === 'wavy') && pts.some((w, i) => i > 3 && w[1] < hb.ey + h * .024 && w[2] > C[2] + az * .42 && Math.abs(w[0]) < ax * .97)) return;
    if (pts.length > 2) out.push({ p: pts, n: N, c: style === 'long' || style === 'wavy' || style === 'pony' ? pt => smooth(L(.86), L(.79), pt[1]) * .75 : null });
  }); return out;
}
function shoe(body, s, up, so, lace) {
  const { H, c } = body, an = body.j('ankle'), k = H * lerp(1, 1.06, c), th = s * .16, dx = Math.sin(th), dz = Math.cos(th), ox = s * an[0] - dx * k * .036, oz = an[2] - dz * k * .036, len = k * .158;
  const W0 = curve([[0, .0215], [.12, .0228], [.32, .0215], [.50, .0245], [.68, .0282], [.82, .0275], [1, .0250]]), rd = q => Math.sqrt(Math.max(0, 1 - clamp((.13 - q) / .13) ** 2)) * Math.sqrt(Math.max(0, 1 - clamp((q - .80) / .20) ** 2)), W = q => [W0(q)[0] * rd(q)], Hh = curve([[0, .040], [.05, .050], [.22, .049], [.36, .051], [.46, .043], [.62, .031], [.80, .0245], [.92, .0190], [1, .0130]]), cx = curve([[0, 0], [.4, 0], [.75, .0030], [1, .0052]]);
  const place = (t, x, y) => { const f = t * len, lx = (x * k - cx(t)[0] * k * 1) * 1; return [ox + dx * f + s * lx * dz, y * k, oz + dz * f - s * lx * dx]; }, G = (rows, cols, fn) => { const P = [], I = [], U = []; for (let i = 0; i <= rows; i++) for (let j = 0; j <= cols; j++) { const q = fn(i / rows, j / cols); P.push(...q); U.push(j / cols * 2, i / rows * 3); if (i < rows && j < cols) { const a = i * (cols + 1) + j; s > 0 ? I.push(a, a + 1, a + cols + 2, a, a + cols + 2, a + cols + 1) : I.push(a, a + cols + 2, a + 1, a, a + cols + 1, a + cols + 2); } } const g = new T.BufferGeometry(); g.setAttribute('position', new T.Float32BufferAttribute(P, 3)); g.setAttribute('uv', new T.Float32BufferAttribute(U, 2)); g.setIndex(I); g.computeVertexNormals(); return g; };
  const e = t => .5 - .5 * Math.cos(t * PI), pr = (t, v, gr = 0) => { const a = v * PI, w = W(t)[0] + gr, h = Hh(t)[0] - .010 + gr, cs = Math.cos(a), sn = Math.sin(a), sq = .74; return place(t, Math.sign(cs) * Math.abs(cs) ** sq * w * (1 - .20 * sn * sn), .010 + sn ** (t < .4 ? .62 : .8) * h); };
  const upper = G(44, 26, (t, v) => pr(e(t), v)), toe = G(12, 26, (t, v) => pr(lerp(.80, 1, e(t * .999)), v, .0007)), tongue = G(16, 10, (t, v) => pr(lerp(.33, .60, t), lerp(.36, .64, v), .0012)), heel = G(10, 12, (t, v) => pr(lerp(0, .13, t), v, .0008));
  const sole = G(40, 14, (t, v) => { const q = e(t), w = W(q)[0] * 1.09, a = v * PI, y = [.0125, .0125, .0110, .006, .001, 0, 0, 0, 0, 0, .001, .006, .0110, .0125, .0125][Math.round(v * 14)], xx = [.90, 1, 1.02, 1.03, 1, .9, .5, 0, -.5, -.9, -1, -1.03, -1.02, -1, -.90][Math.round(v * 14)]; return place(lerp(-.018, 1.022, q), xx * w, y); });
  const laces = []; for (let i = 0; i < 6; i++) laces.push(G(3, 12, (t, v) => { const c0 = pr(.40 + i * .034 + (t - .5) * .013, lerp(.33, .67, v), .0022 + .0012 * Math.sin(t * PI)); return c0; }));
  const col = G(6, 40, (t, v) => { const a = v * TAU, q = t * TAU * .5; const r = .0040; const tt = .205 + Math.sin(a) * .185; return place(tt, Math.cos(a) * (.0185 + Math.cos(q) * r), Hh(tt)[0] - .003 + Math.sin(q) * r * 1.2); });
  return [[upper, up], [toe, lace], [heel, lace], [tongue, up], [sole, so], [col, up], ...laces.map(g => [g, so])];
}

/* ---------- assemble a dressed figure ---------- */
function build(b, outfit = {}, o = {}) {
  if (o.solo) o = { ...o, ghost: true };
  const body = makeBody(b), { H, L, c } = body, root = new T.Group(), skinned = [], fc = { ...FACE0, ...b.face }, kid = b.kind === 'k', J = body.j;
  const bones = []; const bone = (k, x, y, z, par) => { const n = new T.Bone(); n.name = k; bones[B[k]] = n; n.userData.w = [x, y, z]; if (par) { const w = bones[B[par]].userData.w; n.position.set(x - w[0], y - w[1], z - w[2]); bones[B[par]].add(n); } else n.position.set(x, y, z); return n; };
  bone('hips', 0, L(.53), 0); bone('spine', 0, L(.63), 0, 'hips'); bone('chest', 0, L(.72), 0, 'spine'); bone('head', 0, J('neck')[1] + H * .012, J('neck')[2], 'chest');
  [1, -1].forEach(s => { const q = s > 0 ? 'L' : 'R', p = (k, n, par) => { const v = J(n); bone(k + q, s * v[0], v[1], v[2], par); }; p('ua', 'shoulder', 'chest'); p('fa', 'elbow', 'ua' + q); p('ha', 'hand', 'fa' + q); p('th', 'upper-leg', 'hips'); p('sh', 'knee', 'th' + q); p('ft', 'ankle', 'sh' + q); });
  root.add(bones[0]); root.updateMatrixWorld(true); const skel = new T.Skeleton(bones);
  const mesh = (g, m, tag) => { const s = new T.SkinnedMesh(g, m); s.frustumCulled = false; s.castShadow = s.receiveShadow = true; s.userData.tag = tag; root.add(s); s.bind(skel, new T.Matrix4()); skinned.push(s); return s; };
  const rigid = (g, k) => { const n = g.attributes.position.count, a = new Uint16Array(n * 4), w = new Float32Array(n * 4); for (let i = 0; i < n; i++) { a[i * 4] = B[k]; w[i * 4] = 1; } g.setAttribute('skinIndex', new T.BufferAttribute(a, 4)); g.setAttribute('skinWeight', new T.BufferAttribute(w, 4)); return g; };

  /* clothes, inside out; an empty slot always keeps the base layer */
  let inner = { torso: body.torso, leg: null, arm: body.arm, lay: null, hide: [] };
  const baseCol = { x: '#cbc6c8' }, base = [];
  if (!outfit.dress && !outfit.bottom) base.push({ id: 'b1', dept: b.kind, type: 'bottom', fabric: 'cotton', ease: [0, -2, -2], stretch: 40, shape: { end: .41, leg: [.003, .003] } });
  if (!outfit.dress && !outfit.top) base.push({ id: 'b2', dept: b.kind, type: 'top', fabric: 'cotton', ease: [-2, -2, -2], stretch: 40, shape: { end: .56, neck: 'crew', sleeve: .745, sw: [.004, .005] } });
  let wide = 0; const fits = {}, slots = o.tuck ? ['top', 'bottom', 'dress', 'outer'] : ['bottom', 'top', 'dress', 'outer'];
  const put = (p, col, i, bs) => { const r = garment(p, col, i, body, inner, { heat: bs ? 0 : o.heat, tuck: o.tuck && !!(outfit.bottom), bias: o.bias || 0 }); r.parts.forEach(q => { if (bs && o.ghost) return; if (q.dot) { const m = new T.Mesh(new T.SphereGeometry(q.dot[3], 14, 8), new T.MeshStandardMaterial({ color: o.heat ? '#777' : '#f4efe9', roughness: .3 })); m.scale.z = .4; const bn = q.w.reduce((a, c) => c[1] > a[1] ? c : a)[0], w = bones[bn].userData.w; m.position.set(q.dot[0] - w[0], q.dot[1] - w[1], q.dot[2] - w[2]); m.userData.tag = 'cloth'; bones[bn].add(m); skinned.push(m); } else { const m = mesh(q.g, q.m, 'cloth'); m.userData.id = p.id; } }); inner = r.inner; wide = Math.max(wide, r.wide || 0); if (!bs) fits[p.id] = r.fit; };
  base.forEach(p => put(p, baseCol, bestFit(p, b).i, true));
  slots.forEach(s => { const it = outfit[s]; if (it) put(it.p, it.p.cols[it.c || 0], it.i ?? bestFit(it.p, b, o.bias).i); });

  /* skin: only what the clothes leave open is drawn */
  if (!o.solo) {
    const { SP, SN: SNm } = skinData(body), at = HB.att, skin = (() => { const c = new T.Color(b.skin), h = {}; c.getHSL(h); return c.setHSL(h.h + .004, h.s * lerp(.80, .95, clamp(h.l * 2)), h.l + .035 * smooth(.16, .02, h.l)); })(), hc = new T.Color(b.hairColor || '#1d1412'), lipC = fc.lip ? new T.Color(fc.lip) : null, C = new Float32Array(NS * 3), q = new T.Color(), lum = skin.r * .3 + skin.g * .6 + skin.b * .1, red = skin.clone().multiply(new T.Color(1.0, .70, .64)), deep = skin.clone().multiply(new T.Color(.50, .30, .24)), lipn = skin.clone().lerp(new T.Color('#8e3f3d'), clamp(.30 + lum * .5, .3, .52));
    const bare = b.hair !== 'none' && b.hair !== 'hijab', bd = { none: 0, stubble: .30, short: .55, full: .72 }[kid ? 'none' : fc.beard] || 0;
    for (let i = 0; i < NS; i++) { const a = at[i * 6] / 255, r = at[i * 6 + 1] / 255, l = at[i * 6 + 2] / 255, d = at[i * 6 + 3] / 255; q.copy(skin).lerp(red, clamp(r * (kid ? .62 : .46))).lerp(deep, d * (kid ? .10 : .20)); if (l) q.lerp(lipC || lipn, l * (lipC ? .85 : b.kind === 'm' ? .55 : .8)); q.lerp(deep, clamp((1 - a) * 1.05) * .92); const s = (at[i * 6 + 4] / 255) ** 1.6 * (bare ? 1 : 0), e = at[i * 6 + 5] / 255 * bd; if (s || e) q.lerp(hc, Math.max(s * .97, e)).multiplyScalar(1 - .25 * s); C[i * 3] = q.r; C[i * 3 + 1] = q.g; C[i * 3 + 2] = q.b; }
    const hd = [...inner.hide, [5, L(.072)], ...(b.hair === 'hijab' ? [[6, J('eye')[1] + H * .036]] : [])], SQ = SP.slice(), F = HB.fs, I = [], hidden = (t, x, y, z) => hd.some(([k, v]) => k === 2 ? t === 2 && y > v : k === 3 ? t === 3 && y > v : k === 5 ? t === 3 && y < v : k === 6 ? t === 1 && y > v : k === 0 ? t < 2 && y < L(.88) && v.val(x, y, z) > H * .012 : k === 4 && t === 0 && y < v);
    for (let i = 0; i < F.length; i += 4) { const t = HB.fh[i / 4]; let all = true; const hv = [0, 1, 2, 3].map(k => { const v = F[i + k] * 3; return hidden(t, SP[v], SP[v + 1], SP[v + 2]); }); all = hv.every(Boolean); hv.forEach((h, k) => { if (!h || all || t === 3) return; const v = F[i + k] * 3; for (let c = 0; c < 3; c++) SQ[v + c] = SP[v + c] - SNm[v + c] * H * .007; }); if (!all) I.push(F[i], F[i + 1], F[i + 2], F[i], F[i + 2], F[i + 3]); }
    const g = new T.BufferGeometry(), U = new Float32Array(NS * 2), hx = headBox(body); for (let i = 0; i < NS; i++) { U[i * 2] = (Math.atan2(SP[i * 3], SP[i * 3 + 2] - hx.z) * hx.d) / .07; U[i * 2 + 1] = SP[i * 3 + 1] / .07; }
    g.setAttribute('position', new T.BufferAttribute(SQ, 3)); g.setAttribute('normal', new T.BufferAttribute(SNm, 3)); g.setAttribute('uv', new T.BufferAttribute(U, 2)); g.setAttribute('color', new T.BufferAttribute(C, 3)); g.setAttribute('skinIndex', new T.BufferAttribute(HB.si.slice(0, NS * 4), 4)); g.setAttribute('skinWeight', new T.BufferAttribute(HB.sw.slice(0, NS * 4), 4, true)); g.setIndex(I);
    const pt = pores(), sm = soften(new T.MeshPhysicalMaterial({ vertexColors: true, map: pt.map, bumpMap: pt.bump, bumpScale: kid ? .12 : .3, roughness: .56, sheen: .15, sheenRoughness: .5, sheenColor: new T.Color('#ffd9c8'), specularIntensity: .75 })); sm.userData.keep = true; if (o.ghost) sm.colorWrite = false; mesh(g, sm, 'skin');
    if (!o.ghost) {
      /* eyes */
      const e = J('eye'), er = (body.er[0] + body.er[1] + body.er[2]) / 3 * 1.0; [1, -1].forEach(s => { const eg = eyeGeo(er); eg.rotateY(s * -.03); eg.rotateX(.03); eg.translate(s * e[0], e[1], e[2]); const P = eg.attributes.position, cc = []; for (let i = 0; i < P.count; i++) { const v = .86 * lerp(1, .42, smooth(e[1] + er * .12, e[1] + er * .62, P.getY(i))) * lerp(1, .72, smooth(er * .45, er * .95, Math.abs(P.getX(i) - s * e[0]))); cc.push(v, v, v); } eg.setAttribute('color', new T.Float32BufferAttribute(cc, 3)); const em = new T.MeshPhysicalMaterial({ map: iris(fc.eye), vertexColors: true, roughness: .75, specularIntensity: .1, clearcoat: .04, clearcoatRoughness: .02 }); em.userData.keep = true; const m = mesh(rigid(eg, 'head'), em, 'skin'); m.castShadow = false; });
      /* lashes */
      const lp = HB.fl, lt = HB.lt, LS = [], Rn = rng(9), seen = new Set(); for (let i = 0; i < lp.length; i += 4) for (let k = 0; k < 4; k++) { const u = lp[i + k], v = lp[i + (k + 1) % 4]; if (lt[i + k] > 40 || lt[i + (k + 1) % 4] > 40) continue; const id = Math.min(u, v) + '_' + Math.max(u, v); if (seen.has(id)) continue; seen.add(id); const A = [0, 1, 2].map(c => SP[u * 3 + c]), Z = [0, 1, 2].map(c => SP[v * 3 + c]); if (Math.hypot(A[0] - Z[0], A[1] - Z[1], A[2] - Z[2]) < H * .0004) continue; const s = A[0] < 0 ? -1 : 1;
        for (let n = 0; n < 6; n++) { const t = (n + Rn()) / 6, p0 = A.map((x, c) => lerp(x, Z[c], t)), dx = (p0[0] - s * e[0]) / er, upr = p0[1] > e[1] - er * .12; if (!upr && n % 2) continue; const ln = H * (upr ? .0040 : .0015) * (.75 + .4 * Rn()) * (b.kind === 'w' ? 1 : .72) * (.75 + .4 * clamp(.5 + s * dx * .6)), d = [dx * .75 + (Rn() - .5) * .25, upr ? .15 : -.35, 1]; LS.push({ p: [0, .35, .7, 1].map(q => [p0[0] + d[0] * ln * q, p0[1] + d[1] * ln * q + (upr ? 1 : -.4) * ln * .75 * q * q, p0[2] + d[2] * ln * q * (1 - .25 * q)]), n: Array(4).fill([0, .3, 1]), root: 1 }); } }
      const hm = (c0, r = .5) => { const m = new T.MeshPhysicalMaterial({ vertexColors: true, color: '#fff', roughness: r, specularIntensity: .24, sheen: 0, side: T.DoubleSide }); return m; };
      if (LS.length) mesh(strands(LS, '#0d0808', H * (b.kind === 'w' ? .00017 : .00012), .1), hm('#0d0808', .8), 'hair').castShadow = false;
      /* brows and beard, hair by hair */
      const bc = hc.clone().lerp(skin, .16); { const h = {}; bc.getHSL(h); if (h.l > .4) bc.setHSL(h.h, h.s * .9, h.l * .6); } const R2 = rng(31), Br = rootsOf(body, 're', Math.round(1100 * clamp(fc.brow * .62 + (b.kind === 'm' ? .1 : 0), .2, 1))).map(r => { const s = r.p[0] < 0 ? -1 : 1, u = clamp((Math.abs(r.p[0]) / H - .006) / .025), ln = H * lerp(.0052, .0066, R2()) * (kid ? .8 : 1), d = [s * lerp(.35, .95, u), lerp(.9, -.05, u), .10]; return { p: [0, .5, 1].map(t => [r.p[0] + r.n[0] * H * .0004 + d[0] * ln * t, r.p[1] + d[1] * ln * t - t * t * u * ln * .3, r.p[2] + r.n[2] * H * .0005 + (d[2] - Math.abs(d[0]) * lerp(.05, .75, u)) * ln * t]), n: [r.n, r.n, r.n], root: .9 }; });
      mesh(strands(Br, '#' + bc.getHexString(), H * .00016 * (.7 + .3 * fc.brow), .3), hm(bc, .7), 'hair').castShadow = false;
      if (bd) { const [n, ln, w] = { stubble: [9000, .0011, .00020], short: [9000, .0042, .00024], full: [9000, .0125, .00030] }[fc.beard], Bs = rootsOf(body, 'rb', n).map((r, i) => { const k = .7 + .6 * R2(), l = ln * H * k, d = [r.n[0] * .55 + (R2() - .5) * .5, r.n[1] * .4 - .62, r.n[2] * .55 + (R2() - .5) * .2]; const st = fc.beard === 'stubble' ? 2 : 4; return { p: Array.from({ length: st + 1 }, (_, i) => { const t = i / st; return [r.p[0] + d[0] * l * t + r.n[0] * l * .25 * Math.sin(t * PI), r.p[1] + d[1] * l * t, r.p[2] + d[2] * l * t + r.n[2] * l * .25 * Math.sin(t * PI)]; }), n: Array(st + 1).fill(r.n), root: .8 }; }); mesh(strands(Bs, b.hairColor || '#1d1412', H * w, .45), hm(hc, .6), 'hair').castShadow = false; }
      /* hair */
      if (bare) { const key = [b.kind, b.h, b.bust, b.waist, b.hip, b.hair, b.hairColor, fc.base, fc.wide, fc.age, o.lite].join(); let hg = hairCache.get(key); if (!hg) { hg = strands(hairList(body, b.hair, o.lite), b.hairColor || '#1d1412', H * ({ crop: .00050, afro: .00062, curls: .00085 }[b.hair] || .00056) * (o.lite ? 1.6 : 1.1)); hairCache.set(key, hg); if (hairCache.size > 14) { const k0 = hairCache.keys().next().value; hairCache.get(k0).dispose(); hairCache.delete(k0); } } hg.userData.keep = true; mesh(hg, hm(hc, .42), 'hair').castShadow = false; }
      if (b.hair === 'hijab') {
        const x = headBox(body), hmat = clothMat({ fabric: 'crepe' }, { x: b.scarf || '#e6ded6' }, .8), fo = H * (kid ? 1.12 : 1), ch = x.ey - fo * .066, tp = H + fo * .005, Rh = curve([[L(.775), body.torso(L(.775))[0] + .030, body.torso(L(.775))[1] + .044, body.torso(L(.775))[2]], [L(.812), body.sh * 1.02, body.torso(L(.79))[1] + .040, body.torso(L(.79))[2]], [L(.840), fo * .072, fo * .070, lerp(body.torso(L(.84))[2], x.z, .4)], [ch - fo * .004, x.x + fo * .006, x.d * .97 + fo * .004, x.z - fo * .001], [x.ey, x.x + fo * .0085, x.d + fo * .0085, x.z], ...[0, .2, .4, .6, .75, .87, .95, .99, 1].map(t => [lerp(x.ey + fo * .020, tp, t), (x.x + fo * .0075) * Math.max(.02, (1 - t ** 2.3) ** .5), (x.d + fo * .008) * Math.max(.02, (1 - t ** 2.3) ** .5), x.z])].sort((a, b) => a[0] - b[0]));
        const y0 = ch + fo * .001, y1 = x.ey + fo * .034, gp = y => { const u = (y - y0) / (y1 - y0); return u > 0 && u < 1 ? .84 * Math.sin(u * PI) ** .42 * lerp(.90, 1, u) : .0001; }, dr = (ph, y) => { const d = smooth(x.ey, L(.80), y), e = Math.abs(ph) < 1.3 ? 1 : .6; return d * (.0095 * fold(Math.sin(ph) * 1.6 + y / H * 9, y / H * 26 + ph * .7, Math.cos(ph) * 1.6 + 3) + .004 * Math.sin(ph * 4 + y * 70)) * e + (1 - d) * .0014 * fold(ph * 2.2, y / H * 30, 8); };
        mesh(loft({ rows: 120, cols: 120, y0: L(.765), y1: tp, bot: ph => L(.785) - H * .040 * bell(ph, .25, .8) - H * .012 * bell(Math.abs(ph), PI, 1), gap: gp, ring: Rh, thick: .002, disp: dr, bones: (X, y) => { const n = smooth(L(.82), ch, y); return [[B.chest, 1 - n], [B.head, n]]; } }), hmat, 'hair');
        mesh(loft({ rows: 26, cols: 60, y0: y1 - fo * .022, y1: y1 + fo * .008, ring: y => { const r = Rh(y); return [r[0] - .0022, r[1] - .0028, r[2]]; }, bones: () => [[B.head, 1]] }), clothMat({ fabric: 'crepe' }, { x: '#' + new T.Color(b.scarf || '#e6ded6').multiplyScalar(.8).getHexString() }, .8), 'hair');
      }
      if (fc.glasses !== 'none') {
        const gm = new T.MeshStandardMaterial({ color: '#1b1416', roughness: .35, metalness: .2 }), lens = new T.MeshPhysicalMaterial({ color: '#dfe8ee', transparent: true, opacity: .16, roughness: .05 }), hb0 = bones[B.head], w0 = hb0.userData.w, ye = e[1] - H * .001, rr = H * .0142, sq = fc.glasses === 'square', ex = e[0] + H * .001, ez = e[2] + er + H * .0075, hbx = headBox(body);
        const put = (g, m, x, y, z, ry = 0) => { const q = new T.Mesh(g, m); q.position.set(x - w0[0], y - w0[1], z - w0[2]); q.rotation.y = ry; q.userData.tag = 'glasses'; hb0.add(q); skinned.push(q); return q; };
        [1, -1].forEach(s => { const g = new T.TorusGeometry(rr, H * .0012, 10, sq ? 4 : 40); if (sq) { g.rotateZ(PI / 4); g.scale(1.2, .95, 1); } put(g, gm, s * ex, ye, ez, s * .16); put(sq ? new T.PlaneGeometry(rr * 1.7, rr * 1.35) : new T.CircleGeometry(rr, 28), lens, s * ex, ye, ez, s * .16); const x0 = s * (ex + rr * 1.0), z0 = ez - H * .003, x1 = s * (hbx.x + H * .0035), z1 = hbx.z + H * .004, d = Math.hypot(x1 - x0, z1 - z0); const t = put(new T.BoxGeometry(H * .0016, H * .0024, d), gm, (x0 + x1) / 2, ye + H * .003, (z0 + z1) / 2); t.rotation.y = Math.atan2(x0 - x1, z0 - z1); });
        put(new T.BoxGeometry((ex - rr) * 2 + H * .003, H * .0016, H * .0016), gm, 0, ye + H * .003, ez + H * .0006);
      }
      const up = new T.MeshPhysicalMaterial({ color: o.shoe || '#f4f1ee', roughness: .55, clearcoat: .12, clearcoatRoughness: .6, side: T.DoubleSide }), so = new T.MeshStandardMaterial({ color: o.sole || '#fbfaf8', roughness: .8, side: T.DoubleSide }), tc = new T.MeshPhysicalMaterial({ color: new T.Color(o.shoe || '#f4f1ee').multiplyScalar(.93), roughness: .5, clearcoat: .15, side: T.DoubleSide });
      [1, -1].forEach(s => { const sk = new T.MeshStandardMaterial({ color: '#f2efec', roughness: .95 }); mesh(loft({ rows: 14, cols: 28, y0: L(.036), y1: L(.078), ring: y => { const r = body.leg(y); return [r[0] + H * .0012, r[1] + H * .0012, r[2], s * body.legx(y)]; }, bones: (x, y) => { const f = smooth(L(.065), L(.04), y); return [[B[s > 0 ? 'shL' : 'shR'], 1 - f], [B[s > 0 ? 'ftL' : 'ftR'], f]]; } }), sk, 'shoe'); });
      [1, -1].forEach(s => shoe(body, s, up, so, tc).forEach(([g, m]) => mesh(rigid(g, s > 0 ? 'ftL' : 'ftR'), m, 'shoe')));
    }
  }
  const long = ['dress', 'bottom'].some(s => outfit[s] && (outfit[s].p.shape.skirt || s === 'dress')) || outfit.outer?.p.shape.end < .3;
  const hx = body.arm(L(.50))[3], arms = clamp(Math.atan2(wide + H * .012 - hx, L(.80) - L(.45)), -.035, .42);
  root.userData = { bones, body, fits, long, arms, dispose() { skel.dispose(); skinned.forEach(m => { if (!m.geometry.userData.keep) m.geometry.dispose(); if (!m.material.userData.keep) { if (m.material.map) m.material.map.dispose(); if (m.material.bumpMap) m.material.bumpMap.dispose(); } m.material.dispose(); }); } };
  pose(root, 'stand', 0); return root;
}


function pose(root, mode, t) {
  const b = root.userData.bones, k = root.userData.long ? .62 : 1, ab = root.userData.arms || 0, R = (n, x = 0, y = 0, z = 0) => b[B[n]].rotation.set(x, y, z), base = b[0].userData.w[1];
  if (mode === 'walk') {
    const p = t * 5.2, s = Math.sin(p), c = Math.cos(p), A = .42 * k;
    R('hips', 0, s * .09, c * .035); R('spine', .02, -s * .08, -c * .03); R('chest', 0, -s * .10, 0); R('head', 0, s * .07, 0);
    R('thL', -A * s - .04); R('thR', A * s - .04); R('shL', .10 + .62 * k * Math.max(0, c) ** 1.4 * (s < 0 ? 1 : .8)); R('shR', .10 + .62 * k * Math.max(0, -c) ** 1.4 * (s > 0 ? 1 : .8)); R('ftL', .16 * s); R('ftR', -.16 * s);
    R('uaL', .40 * s, 0, .03 + ab); R('uaR', -.40 * s, 0, -.03 - ab); R('faL', -.28 - .16 * Math.max(0, -s)); R('faR', -.28 - .16 * Math.max(0, s)); R('haL'); R('haR');
    b[0].position.y = base - .016 * k + Math.abs(c) * .014 * k;
  } else {
    const br = Math.sin(t * 1.3) * .008, sw = Math.sin(t * .55) * .012;
    R('hips', 0, .05, .030 + sw * .4); R('spine', -.01 + br, -.03, -.040 - sw * .5); R('chest', br, -.02, -.012); R('head', .02 - br, .06 + sw, .028);
    R('thL', .0, 0, -.026); R('thR', -.10, .05, -.055); R('shL', .0); R('shR', .17); R('ftL', 0, .10, 0); R('ftR', -.07, -.22, .02);
    R('uaL', .03 + br, 0, .035 + br + ab); R('uaR', -.04 - br, 0, -.055 - br - ab); R('faL', -.16); R('faR', -.24); R('haL', 0, .1, 0); R('haR', 0, -.1, 0); b[0].position.y = base - .003;
  }
}

/* ---------- light, stage, viewer ---------- */
function envFor(ren) {
  const s = new T.Scene(), box = (x, y, z, w, h, d, c, i) => { const m = new T.Mesh(new T.BoxGeometry(w, h, d), new T.MeshBasicMaterial({ color: new T.Color(c).multiplyScalar(i) })); m.position.set(x, y, z); s.add(m); };
  s.add(new T.Mesh(new T.SphereGeometry(20, 24, 16), new T.MeshBasicMaterial({ color: '#8a888a', side: T.BackSide })));
  box(-7, 4, 5, 1, 8, 5, '#fff4ec', 7); box(8, 3, 2, 1, 8, 4, '#eef2ff', 4); box(0, 10, 0, 8, .5, 8, '#ffffff', 4); box(0, 4, -9, 7, 6, .5, '#eef3fa', 2.4); box(0, -6, 0, 20, .5, 20, '#78747a', .8);
  const g = new T.PMREMGenerator(ren), t = g.fromScene(s, .04).texture; g.dispose(); return t;
}
const LIGHT = { studio: ['#fff6f0', 1.7, [-2.2, 4.2, 3.6], .62, '#e3edf8', 1.1], noon: ['#fff3d2', 2.7, [-1.2, 5.4, 2.2], .62, '#cfe3ff', .8], office: ['#eef4ff', 1.3, [.4, 5, 2.6], .72, '#ffffff', .5], evening: ['#ffb27a', 1.5, [-3.6, 1.9, 2.6], .24, '#b06cff', 2.0] };
function stage(canvas, still) {
  const ren = new T.WebGLRenderer({ canvas, antialias: true, alpha: true, preserveDrawingBuffer: !!still, powerPreference: 'high-performance' });
  ren.shadowMap.enabled = true; ren.shadowMap.type = T.PCFSoftShadowMap; ren.toneMapping = T.LinearToneMapping; ren.toneMappingExposure = .88;
  const scene = new T.Scene(), cam = new T.PerspectiveCamera(24, 1, .1, 40), env = envFor(ren); scene.environment = env;
  const key = new T.DirectionalLight('#fff', 1.7); key.castShadow = true; key.shadow.mapSize.set(1024, 1024); Object.assign(key.shadow.camera, { left: -1.2, right: 1.2, top: 2.1, bottom: -.4, near: .5, far: 12 }); key.shadow.bias = -.0006; key.shadow.normalBias = .012; key.shadow.radius = 5;
  const rim = new T.DirectionalLight('#e3edf8', 1.1); rim.position.set(2.4, 2.6, -3); scene.add(key, key.target, rim);
  const floor = new T.Mesh(new T.PlaneGeometry(9, 9), new T.ShadowMaterial({ opacity: .2 })); floor.rotation.x = -PI / 2; floor.receiveShadow = true; scene.add(floor);
  const setLight = n => { const [c, i, p, e, rc, ri] = LIGHT[n]; key.color.set(c); key.intensity = i; key.position.set(...p); rim.color.set(rc); rim.intensity = ri; scene.traverse(o => { if (o.material && 'envMapIntensity' in o.material) o.material.envMapIntensity = e; }); scene.userData.e = e; };
  const lit = root => root.traverse(o => { if (o.material && 'envMapIntensity' in o.material) o.material.envMapIntensity = scene.userData.e; });
  setLight('studio');
  const frame = (H, view, asp, zoom = 1) => { const f = { still: [.5, 1.10], full: [.455, 1.25], upper: [.76, .56], lower: [.27, .60], fabric: [.69, .20], face: [.905, .27], hero: [.52, 1.13] }[view] || view, hh = H * f[1] / zoom, d = Math.max(hh / 2 / Math.tan(cam.fov * PI / 360), H * (f[2] ? f[2] : view === 'fabric' || view === 'face' ? .2 : view === 'full' || view === 'still' || view === 'hero' ? .50 : .46) / zoom / 2 / Math.tan(cam.fov * PI / 360) / asp * 1.02); return { y: H * f[0], d: d + .25 }; };
  return { ren, scene, cam, floor, key, setLight, lit, frame };
}

/* stills: every picture in the shop is drawn on the shopper's own twin */
let st; const cache = new Map(), queue = []; let busy = false;
function still(key, make) { return cache.has(key) ? Promise.resolve(cache.get(key)) : new Promise(res => { queue.push([key, make, res]); if (!busy) { busy = true; setTimeout(run, 0); } }); }
function drawStill({ body, outfit, opts = {}, w = 420, h = 560, view = 'still', yaw = .32 }) {
  if (!st) { st = stage(document.createElement('canvas'), true); st.ren.setPixelRatio(1); }
  st.ren.setSize(w, h, false); st.cam.aspect = w / h; const g = build(body, outfit, opts), H = body.h / 100; st.lit(g); g.rotation.y = yaw; st.scene.add(g); st.floor.visible = !opts.ghost && !opts.solo;
  const f = st.frame(H, view, w / h); st.cam.position.set(0, f.y + .1 * (opts.ghost || opts.solo ? 0 : 1), f.d); st.cam.lookAt(0, f.y, 0); st.cam.updateProjectionMatrix(); g.updateMatrixWorld(true); st.ren.render(st.scene, st.cam);
  let anchors; if (opts.ghost) anchors = ['uaL', 'uaR', 'thL', 'thR'].map(k => { const v = new T.Vector3(); g.userData.bones[B[k]].getWorldPosition(v); v.project(st.cam); return [(v.x + 1) / 2 * w, (1 - v.y) / 2 * h]; });
  st.scene.remove(g); g.userData.dispose(); return { canvas: st.ren.domElement, anchors, fits: g.userData.fits };
}
function run() {
  const j = queue.shift(); if (!j) { busy = false; return; }
  const [key, make, res] = j;
  if (cache.has(key)) { res(cache.get(key)); return setTimeout(run, 0); }
  const spec = make(); if (!spec) { res(null); return setTimeout(run, 0); }
  let r; try { r = drawStill(spec); } catch (e) { console.error(e); res(null); return setTimeout(run, 0); }
  r.canvas.toBlob(bl => { const url = bl ? URL.createObjectURL(bl) : null; if (url) { cache.set(key, url); if (cache.size > 260) { const k = cache.keys().next().value; URL.revokeObjectURL(cache.get(k)); cache.delete(k); } } res(url); setTimeout(run, 4); }, 'image/webp', .9);
}

/* the one live viewer, moved from page to page */
function viewer() {
  const cv = document.createElement('canvas'), S = stage(cv), calm = matchMedia('(prefers-reduced-motion:reduce)');
  cv.tabIndex = 0; cv.setAttribute('role', 'img'); cv.className = 'live';
  let fig, host, yaw = .35, vy = 0, pitch = .05, moved = 0, pinch = 0, drag, prev, mode = 'stand', view = 'full', zoom = 1, spin = false, free = false, cur = { y: .85, d: 5 }, H = 1.68, shift = 0, last = 0, on = true, dirty = true, tm = 0;
  const size = () => { if (!host) return; const w = host.clientWidth, h = host.clientHeight; if (!w || !h) return; S.ren.setPixelRatio(Math.min(devicePixelRatio || 1, 2)); S.ren.setSize(w, h, false); S.cam.aspect = w / h; dirty = true; };
  const ro = new ResizeObserver(size), io = new IntersectionObserver(e => { on = e.at(-1).isIntersecting; dirty = true; });
  const pts = new Map(), PMIN = -.10, PMAX = 1.25, spread = () => { const [a, b] = [...pts.values()]; return Math.hypot(a[0] - b[0], a[1] - b[1]); };
  cv.addEventListener('pointerdown', e => { pts.set(e.pointerId, [e.clientX, e.clientY]); try { cv.setPointerCapture(e.pointerId); } catch { } drag = true; vy = 0; spin = false; moved = 0; if (pts.size === 2) pinch = spread(); api.onturn?.(); });
  cv.addEventListener('pointermove', e => {
    const p = pts.get(e.pointerId); if (!p) return; const dx = e.clientX - p[0], dy = e.clientY - p[1]; pts.set(e.pointerId, [e.clientX, e.clientY]); moved += Math.abs(dx) + Math.abs(dy); dirty = true;
    if (pts.size === 2) { const n = spread(); if (pinch) zoom = clamp(zoom * n / pinch, .8, 3.5); pinch = n; return; }
    yaw += dx * .011; vy = dx * .011; if (free || e.pointerType === 'mouse') pitch = clamp(pitch + dy * .007, PMIN, PMAX);
  });
  ['pointerup', 'pointercancel', 'lostpointercapture'].forEach(n => cv.addEventListener(n, e => { pts.delete(e.pointerId); pinch = 0; if (!pts.size) drag = null; }));
  cv.addEventListener('wheel', e => { if (!e.ctrlKey) return; e.preventDefault(); zoom = clamp(zoom * Math.exp(-e.deltaY * .01), .8, 3.5); dirty = true; }, { passive: false });
  cv.addEventListener('dblclick', () => { zoom = 1; pitch = .05; yaw = .35; vy = 0; dirty = true; });
  cv.addEventListener('keydown', e => { const k = { ArrowLeft: [-.2, 0], ArrowRight: [.2, 0], ArrowUp: [0, .1], ArrowDown: [0, -.1] }[e.key]; if (k) { yaw += k[0]; pitch = clamp(pitch + k[1], PMIN, PMAX); spin = false; dirty = true; e.preventDefault(); api.onturn?.(); } else if (e.key === '+' || e.key === '=') api.zoom(1.2); else if (e.key === '-') api.zoom(1 / 1.2); });
  const tick = now => {
    requestAnimationFrame(tick); const dt = Math.min(.05, (now - last) / 1000 || 0); last = now; if (!host || !on || document.hidden || !fig || api.stop) return;
    if (calm.matches && !dirty && mode !== 'walk') return; draw(dt);
  };
  function draw(dt) {
    tm += calm.matches ? 0 : dt; if (drag == null) { yaw += vy; vy *= .93; if (spin && !calm.matches) yaw += dt * .55; }
    pose(fig, mode, tm); fig.rotation.y = yaw;
    const f = S.frame(H, view, S.cam.aspect, zoom), k = calm.matches || dt === 0 ? 1 : 1 - Math.exp(-dt * 6); cur.y = lerp(cur.y, f.y, k); cur.d = lerp(cur.d, f.d, k);
    const off = shift * cur.d * Math.tan(S.cam.fov * PI / 360) * S.cam.aspect; const cp = Math.cos(pitch), up = Math.max(.06, cur.y + Math.sin(pitch) * cur.d); S.cam.position.set(-off, up, cp * cur.d); S.cam.lookAt(-off, cur.y, 0); S.cam.updateProjectionMatrix();
    S.ren.render(S.scene, S.cam); dirty = false;
  }
  const api = {
    canvas: cv, get yaw() { return yaw; }, set yaw(v) { yaw = v; dirty = true; }, get fits() { return fig?.userData.fits; }, get mode() { return mode; }, get spinning() { return spin; }, get moved() { return moved; }, get pitch() { return pitch; }, get zoomed() { return zoom; }, turn(a) { const t = Math.round((yaw + a) / a) * a; yaw = t; vy = 0; dirty = true; }, unmount() { if (host) ro.unobserve(host); io.disconnect(); host = null; cv.remove(); },
    mount(el, o = {}) { if (host) ro.unobserve(host); host = el; el.prepend(cv); ro.observe(el); io.disconnect(); io.observe(el); view = o.view || 'full'; zoom = 1; pitch = o.pitch ?? .05; free = !!o.free; vy = 0; pts.clear(); drag = null; cv.style.touchAction = free ? 'none' : 'pan-y'; spin = !!o.spin; shift = o.shift || 0; mode = 'stand'; if (o.yaw != null) yaw = o.yaw; S.floor.visible = true; cv.setAttribute('aria-label', o.label || '3D figure. Drag, or use the left and right arrow keys, to turn.'); size(); },
    dress(body, outfit, opts) { const n = build(body, outfit, opts); if (fig) { S.scene.remove(fig); fig.userData.dispose(); } fig = n; H = body.h / 100; S.lit(n); S.scene.add(n); S.floor.visible = !opts?.solo; cur.y ??= 0; dirty = true; return n.userData.fits; },
    light(n) { S.setLight(n); dirty = true; }, view(v) { view = v; dirty = true; }, zoom(z) { zoom = clamp(zoom * z, .8, 3.5); dirty = true; }, walk(v) { mode = v ? 'walk' : 'stand'; dirty = true; }, spin(v) { spin = v; dirty = true; }, shift(v) { shift = v; dirty = true; }, draw, stop: false
  };
  requestAnimationFrame(tick); return api;
}
return { FACE0, viewer, still, drawStill, fitOf, bestFit, SIZES, HEAT, makeBody, clear: () => { cache.forEach(u => URL.revokeObjectURL(u)); cache.clear(); }, drop: f => { for (let i = queue.length; i--;) if (f(queue[i][0])) queue.splice(i, 1)[0][2](null); } };
})();
