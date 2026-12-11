// Figures for the Yukti site. Each draws an SVG at the box's real pixel size and redraws on
// resize. Colours come from the CSS custom properties, so light and dark both work.
export const $ = (id) => document.getElementById(id);
export const css = (v) => getComputedStyle(document.documentElement).getPropertyValue(v).trim();

export function mount(id, draw) {
  const box = $(id);
  if (!box) return () => {};
  const run = () => draw(box, box.clientWidth, box.clientHeight);
  new ResizeObserver(run).observe(box);
  run();
  return run;
}

const sup = (e) => String(e).split("").map((d) => (d === "-" ? "⁻" : "⁰¹²³⁴⁵⁶⁷⁸⁹"[d])).join("");

/** The eighth of a circle, the tangent side cut into n parts, the hypotenuses (karṇa). */
export function octant(box, Wd, H, n) {
  const pad = 28, S = Math.min(Wd - 2 * pad - 70, H - 2 * pad);
  const ox = pad + 10, oy = H - pad, X = (x) => ox + x * S, Y = (y) => oy - y * S;
  const leaf = css("--leaf2"), ink = css("--ink"), red = css("--red"), mute = css("--mute");
  let g = `<path d="M${X(0)} ${Y(0)} L${X(1)} ${Y(0)} A${S} ${S} 0 0 0 ${X(Math.SQRT1_2)} ${Y(Math.SQRT1_2)} Z" fill="${leaf}" fill-opacity=".18"/>`;
  g += `<line x1="${X(1)}" y1="${Y(0)}" x2="${X(1)}" y2="${Y(1)}" stroke="${ink}" stroke-width="2"/><line x1="${X(0)}" y1="${Y(0)}" x2="${X(1)}" y2="${Y(0)}" stroke="${mute}"/>`;
  for (let i = 0; i <= n; i++) {
    const y = i / n;
    g += `<line x1="${X(0)}" y1="${Y(0)}" x2="${X(1)}" y2="${Y(y)}" stroke="${ink}" stroke-opacity="${i === n ? 0.9 : 0.35}"/>`;
    g += `<circle cx="${X(1)}" cy="${Y(y)}" r="${n > 20 ? 2 : 3}" fill="${ink}"/>`;
    if (i < n) {
      const a0 = Math.atan(i / n), a1 = Math.atan((i + 1) / n);
      g += `<path d="M${X(Math.cos(a0))} ${Y(Math.sin(a0))} A${S} ${S} 0 0 0 ${X(Math.cos(a1))} ${Y(Math.sin(a1))}" fill="none" stroke="${i % 2 ? leaf : red}" stroke-width="5"/>`;
    }
  }
  g += `<text x="${X(1) + 8}" y="${Y(1) + 4}">corner, 45°</text><text x="${X(1) + 8}" y="${Y(0) + 4}">east point</text><text x="${X(0)}" y="${Y(0) + 20}">centre</text><text x="${X(0.32)}" y="${Y(0.42)}" fill="${mute}">karṇa</text>`;
  box.innerHTML = `<svg viewBox="0 0 ${Wd} ${H}">${g}</svg>`;
  let L = 0, U = 0;
  for (let i = 0; i < n; i++) { L += 1 / n / (1 + ((i + 1) / n) ** 2); U += 1 / n / (1 + (i / n) ** 2); }
  return { L, U };
}

/** The k-th convergent of 1/(x + 2²/(x + 4²/(x + ⋯))); F_k(n) = K(k, 4n). */
export const K = (k, x) => { let r = x; for (let j = k - 1; j >= 1; j--) r = x + (2 * j) ** 2 / r; return 1 / r; };

/** Error of the π/4 series against n, with no correction and with corrections 1–5. */
export function corrections(box, Wd, H) {
  const m = { l: 52, r: Wd < 520 ? 52 : 150, t: 14, b: 40 }, N = 60, lo = -16, hi = 0;
  const X = (n) => m.l + (n - 1) / (N - 1) * (Wd - m.l - m.r), Y = (e) => m.t + (hi - Math.log10(e)) / (hi - lo) * (H - m.t - m.b);
  const F = [["no correction", () => 0], ["1/(4n)", (n) => K(1, 4 * n)], ["n/(4n²+1)", (n) => K(2, 4 * n)], ["(n²+1)/(4n³+5n)", (n) => K(3, 4 * n)], ["4th (Krishnachandran)", (n) => K(4, 4 * n)], ["5th (Krishnachandran)", (n) => K(5, 4 * n)]];
  const cols = [css("--mute"), css("--leaf2"), css("--ink"), css("--red"), css("--red"), css("--red")];
  const sums = [];
  let S = 0;
  for (let n = 1; n <= N; n++) { S += (-1) ** (n - 1) / (2 * n - 1); sums[n] = S; }
  let g = "";
  for (let e = lo; e <= hi; e += 4) g += `<line x1="${m.l}" x2="${Wd - m.r}" y1="${Y(10 ** e)}" y2="${Y(10 ** e)}" stroke="${css("--rule")}"/><text x="${m.l - 8}" y="${Y(10 ** e) + 4}" text-anchor="end">10${sup(e)}</text>`;
  for (const n of [1, 20, 40, 60]) g += `<text x="${X(n)}" y="${H - m.b + 18}" text-anchor="middle">${n}</text>`;
  g += `<text x="${(m.l + Wd - m.r) / 2}" y="${H - 6}" text-anchor="middle">terms n</text>`;
  F.forEach(([name, f], j) => {
    let d = "", last;
    for (let n = 1; n <= N; n++) {
      const err = Math.abs(Math.PI / 4 - (sums[n] + (-1) ** n * f(n)));
      if (err < 4e-16) break;
      d += (d ? "L" : "M") + X(n).toFixed(1) + " " + Y(err).toFixed(1);
      last = [X(n), Y(err)];
    }
    g += `<path d="${d}" fill="none" stroke="${cols[j]}" stroke-width="${j === 3 ? 3 : 2}"${j > 3 ? ' stroke-dasharray="6 4"' : ""}/>`;
    if (last) g += `<text x="${last[0] + 6}" y="${last[1] + (j === 5 ? 12 : 4)}" fill="${cols[j]}">${Wd < 520 ? ["none", "1st", "2nd", "3rd", "4th", "5th"][j] : name}</text>`;
  });
  box.innerHTML = `<svg viewBox="0 0 ${Wd} ${H}">${g}</svg>`;
}

/** Each sine-table entry minus the true value, in thirds of arc. */
export function sineDots(box, Wd, H, table) {
  const m = { l: 64, r: 22, t: 30, b: 36 }, rows = table.length;
  const X = (d) => m.l + (d + 1) / 2 * (Wd - m.l - m.r), rowH = (H - m.t - m.b) / rows, R = 3600 * 10800 / Math.PI;
  let g = `<rect x="${X(-0.5)}" y="${m.t}" width="${X(0.5) - X(-0.5)}" height="${H - m.t - m.b}" fill="${css("--leaf")}" fill-opacity=".22"/><line x1="${X(0)}" x2="${X(0)}" y1="${m.t}" y2="${H - m.b}" stroke="${css("--leaf2")}"/>`;
  for (const d of [-1, -0.5, 0, 0.5, 1]) g += `<text x="${X(d)}" y="${H - m.b + 18}" text-anchor="middle">${d > 0 ? "+" : d < 0 ? "−" : ""}${Math.abs(d)}</text>`;
  g += `<text x="${X(0)}" y="${m.t - 12}" text-anchor="middle">entry − true value, in thirds of arc</text>`;
  table.forEach((v, k) => {
    const d = v - R * Math.sin((k + 1) * Math.PI / 48), y = m.t + rowH * (k + 0.5), off = Math.abs(d) >= 0.5;
    g += `<line x1="${m.l}" x2="${Wd - m.r}" y1="${y}" y2="${y}" stroke="${css("--rule")}" stroke-opacity=".6"/><text x="${m.l - 8}" y="${y + 4}" text-anchor="end">${((k + 1) * 3.75).toFixed(2).replace(/\.?0+$/, "")}°</text>`;
    g += `<circle cx="${X(Math.max(-1, Math.min(1, d)))}" cy="${y}" r="${off ? 6 : 4.5}" fill="${off ? css("--red") : css("--ink")}"/>`;
    if (off) g += `<text x="${X(d) + 10}" y="${y + 4}" fill="${css("--red")}">${d.toFixed(2).replace("-", "−")}: 15‴, truth 15.61‴</text>`;
  });
  box.innerHTML = `<svg viewBox="0 0 ${Wd} ${H}">${g}</svg>`;
}

/** sin u and Mādhava's partial sums, which alternate above and below it. */
export function sineBracket(box, Wd, H, maxTerms) {
  const m = { l: 40, r: Wd < 520 ? 40 : 96, t: 16, b: 34 }, U = 2 * Math.PI, lo = -1.6, hi = 1.6;
  const X = (u) => m.l + u / U * (Wd - m.l - m.r), Y = (y) => m.t + (hi - y) / (hi - lo) * (H - m.t - m.b);
  const T = (k, u) => { let s = 0, t = u; for (let j = 0; j < k; j++) { s += t; t *= -u * u / ((2 * j + 2) * (2 * j + 3)); } return s; };
  let g = `<line x1="${m.l}" x2="${Wd - m.r}" y1="${Y(0)}" y2="${Y(0)}" stroke="${css("--rule")}"/>`;
  [[Math.PI / 2, "π/2"], [Math.PI, "π"], [3 * Math.PI / 2, "3π/2"], [2 * Math.PI, "2π"]].forEach(([u, l]) => { g += `<text x="${X(u)}" y="${H - m.b + 18}" text-anchor="middle">${l}</text>`; });
  for (let k = 1; k <= maxTerms; k++) {
    let d = "", lastIn = null;
    for (let i = 0; i <= 240; i++) {
      const u = U * i / 240, y = T(k, u);
      if (y > hi || y < lo) { if (d && !d.endsWith("Z")) d += ""; continue; }
      d += (d && lastIn === i - 1 ? "L" : "M") + X(u).toFixed(1) + " " + Y(y).toFixed(1);
      lastIn = i;
    }
    const col = k % 2 ? css("--red") : css("--leaf2");
    g += `<path d="${d}" fill="none" stroke="${col}" stroke-width="1.6" stroke-opacity=".9"/>`;
  }
  let d = "";
  for (let i = 0; i <= 240; i++) { const u = U * i / 240; d += (i ? "L" : "M") + X(u).toFixed(1) + " " + Y(Math.sin(u)).toFixed(1); }
  g += `<path d="${d}" fill="none" stroke="${css("--ink")}" stroke-width="3"/>`;
  g += `<text x="${X(Math.PI / 2)}" y="${Y(1) - 10}" text-anchor="middle">sin u</text>`;
  if (Wd >= 520) g += `<text x="${Wd - m.r + 8}" y="${Y(0.6)}" fill="${css("--red")}">odd terms:</text><text x="${Wd - m.r + 8}" y="${Y(0.6) + 16}" fill="${css("--red")}">above</text><text x="${Wd - m.r + 8}" y="${Y(-0.6)}" fill="${css("--leaf2")}">even terms:</text><text x="${Wd - m.r + 8}" y="${Y(-0.6) + 16}" fill="${css("--leaf2")}">below</text>`;
  box.innerHTML = `<svg viewBox="0 0 ${Wd} ${H}">${g}</svg>`;
}

/** A quadrilateral inscribed in a circle; corners at angles th (radians), draggable. */
export function cyclicQuad(box, Wd, H, th) {
  const r = Math.min(Wd, H) / 2 - 34, cx = Wd / 2, cy = H / 2;
  const P = th.map((t) => [cx + r * Math.cos(t), cy - r * Math.sin(t)]);
  const ink = css("--ink"), leaf2 = css("--leaf2"), red = css("--red");
  let g = `<circle cx="${cx}" cy="${cy}" r="${r}" fill="none" stroke="${css("--rule")}" stroke-width="2"/>`;
  g += `<polygon points="${P.map((q) => q.join(",")).join(" ")}" fill="${css("--leaf")}" fill-opacity=".35" stroke="${ink}" stroke-width="2"/>`;
  g += `<line x1="${P[0][0]}" y1="${P[0][1]}" x2="${P[2][0]}" y2="${P[2][1]}" stroke="${leaf2}" stroke-dasharray="5 5"/><line x1="${P[1][0]}" y1="${P[1][1]}" x2="${P[3][0]}" y2="${P[3][1]}" stroke="${leaf2}" stroke-dasharray="5 5"/>`;
  // Name the diagonals p (P0–P2) and q (P1–P3) a third of the way along from P0 and from P3, beside
  // the line on the side away from the centre, so the two names stay apart and clear of R.
  const diag = (i, j, name) => {
    const [x1, y1] = P[i], [x2, y2] = P[j], x = x1 + (x2 - x1) / 3, y = y1 + (y2 - y1) / 3, l = Math.hypot(x2 - x1, y2 - y1) || 1;
    let nx = (y1 - y2) / l, ny = (x2 - x1) / l;
    if (nx * (x - cx) + ny * (y - cy) < 0) { nx = -nx; ny = -ny; }
    return `<text x="${x + nx * 13}" y="${y + ny * 13 + 4}" text-anchor="middle" fill="${leaf2}">${name}</text>`;
  };
  g += diag(0, 2, "p") + diag(3, 1, "q");
  g += `<line x1="${cx}" y1="${cy}" x2="${cx + r}" y2="${cy}" stroke="${red}"/><text x="${cx + r / 2}" y="${cy - 8}" text-anchor="middle" fill="${red}">R</text>`;
  ["a", "b", "c", "d"].forEach((n, i) => { const A = P[i], B = P[(i + 1) % 4], mx = (A[0] + B[0]) / 2, my = (A[1] + B[1]) / 2, ox = mx - cx, oy = my - cy, l = Math.hypot(ox, oy) || 1; g += `<text x="${mx + ox / l * 16}" y="${my + oy / l * 16 + 4}" text-anchor="middle">${n}</text>`; });
  P.forEach((q, i) => { g += `<circle cx="${q[0]}" cy="${q[1]}" r="12" fill="${ink}" data-q="${i}" style="cursor:grab"/>`; });
  box.innerHTML = `<svg viewBox="0 0 ${Wd} ${H}">${g}</svg>`;
  const pts = th.map((t) => [Math.cos(t), Math.sin(t)]), D = (i, j) => Math.hypot(pts[i][0] - pts[j][0], pts[i][1] - pts[j][1]);
  const a = D(0, 1), b = D(1, 2), c = D(2, 3), d = D(3, 0), s = (a + b + c + d) / 2, Yv = (s - a) * (s - b) * (s - c) * (s - d);
  let Ka = 0;
  for (let i = 0; i < 4; i++) { const [x1, y1] = pts[i], [x2, y2] = pts[(i + 1) % 4]; Ka += (x1 * y2 - x2 * y1) / 2; }
  return { a, b, c, d, R: Math.sqrt((a * b + c * d) * (a * c + b * d) * (a * d + b * c) / Yv) / 4, brahma: Math.sqrt(Yv), shoelace: Ka, p: D(0, 2), q: D(1, 3) };
}
