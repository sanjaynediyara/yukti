// Yukti: the kaṭapayādi and bhūtasaṅkhyā readers, in JavaScript.
// This is a second implementation of Yukti/Script/*.lean and Yukti/Numerals/*.lean, used by the
// website. tools/agree.mjs checks that it gives Lean's answer on every test string.
// An ES module: imported by the website's pages and by tools/agree.mjs.
// Like the Lean reader, it reads the text exactly as given and expects Unicode NFC; the decoder
// page normalises what is typed (NFC, small letters, plain spaces) before reading it.
// Consonants in alphabet order, with their IAST spelling and kaṭapayādi digit.
const C = {
  k: ["k", 1], kh: ["kh", 2], g: ["g", 3], gh: ["gh", 4], nga: ["ṅ", 5],
  c: ["c", 6], ch: ["ch", 7], j: ["j", 8], jh: ["jh", 9], nya: ["ñ", 0],
  tta: ["ṭ", 1], ttha: ["ṭh", 2], dda: ["ḍ", 3], ddha: ["ḍh", 4], nna: ["ṇ", 5],
  t: ["t", 6], th: ["th", 7], d: ["d", 8], dh: ["dh", 9], n: ["n", 0],
  p: ["p", 1], ph: ["ph", 2], b: ["b", 3], bh: ["bh", 4], m: ["m", 5],
  y: ["y", 1], r: ["r", 2], l: ["l", 3], v: ["v", 4], sha: ["ś", 5], ssa: ["ṣ", 6], s: ["s", 7], h: ["h", 8],
  lla: ["ḷ", 9], zha: ["ḻ", null], rra: ["ṟ", 2],
};
const IAST1 = {
  k: "k", g: "g", "ṅ": "nga", c: "c", j: "j", "ñ": "nya", "ṭ": "tta", "ḍ": "dda", "ṇ": "nna",
  t: "t", d: "d", n: "n", p: "p", b: "b", m: "m", y: "y", r: "r", l: "l", v: "v",
  "ś": "sha", "ṣ": "ssa", s: "s", h: "h", "ḷ": "lla", "ḻ": "zha", "ṟ": "rra",
};
const ASP = { k: "kh", g: "gh", c: "ch", j: "jh", "ṭ": "ttha", "ḍ": "ddha", t: "th", d: "dh", p: "ph", b: "bh" };
const VOW = new Set(["a", "ā", "i", "ī", "u", "ū", "e", "ē", "o", "ō", "ṛ", "ṝ"]);
// No sound. The one combining mark is the macron (U+0304), which only lengthens a vowel; any other
// decomposed diacritic (ś written as s + U+0301, say) is refused, as in Lean.
const SILENT = new Set(["ṃ", "ṁ", "ḥ", " ", "-", "|", ".", ",", "\n", "'", "’", "।", "॥", "\u0304"]);

// Tokens carry the source text they came from, for display: {t:'c', c:'k', s:'k'} or {t:'v', s:'a'}.
// The scan gives {toks} or, at the first character it does not know, {bad, at}.
function iastScan(str) {
  const x = [...str];
  const out = [];
  for (let i = 0; i < x.length; ) {
    const a = x[i], b = x[i + 1], c = x[i + 2];
    if (a === "a" && (b === "i" || b === "u")) { out.push({ t: "v", s: a + b }); i += 2; continue; }
    if (a === "r" && b === "̥") {
      if (c === "̄") { out.push({ t: "v", s: a + b + c }); i += 3; } else { out.push({ t: "v", s: a + b }); i += 2; }
      continue;
    }
    if (ASP[a] && b === "h") { out.push({ t: "c", c: ASP[a], s: a + b }); i += 2; continue; }
    if (VOW.has(a)) { out.push({ t: "v", s: a }); i++; continue; }
    if (IAST1[a]) { out.push({ t: "c", c: IAST1[a], s: a }); i++; continue; }
    if (SILENT.has(a)) { out.push({ t: "x", s: a }); i++; continue; }
    return { bad: a, at: i };
  }
  return { toks: out };
}
function iast(str) { return iastScan(str).toks || null; }

const ROW = ["k", "kh", "g", "gh", "nga", "c", "ch", "j", "jh", "nya", "tta", "ttha", "dda", "ddha", "nna",
  "t", "th", "d", "dh", "n", "n", "p", "ph", "b", "bh", "m", "y", "r", "rra", "l", "lla", "zha", "v", "sha", "ssa", "s", "h"];
const CHILLU = { 0x54: "m", 0x55: "y", 0x56: "zha", 0x7a: "nna", 0x7b: "n", 0x7c: "r", 0x7d: "l", 0x7e: "lla", 0x7f: "k" };
const BASE = { devanagari: 0x0900, telugu: 0x0c00, kannada: 0x0c80, malayalam: 0x0d00 };

function classify(sc, ch) {
  const u = ch.codePointAt(0);
  if ([0x20, 0x0a, 0x2d, 0x7c, 0x2e, 0x2c, 0x0964, 0x0965, 0x200c, 0x200d].includes(u)) return { a: "skip" };
  const base = BASE[sc];
  if (u < base || u >= base + 0x80) return null;
  const o = u - base;
  if (o >= 0x15 && o <= 0x39) return { a: "cons", c: ROW[o - 0x15] };
  if ((o >= 0x05 && o <= 0x14) || o === 0x60 || o === 0x61) return { a: "vl" };
  // the virāma; in Malayalam also the older vertical-bar and circular viramas (U+0D3B, U+0D3C)
  if (o === 0x4d || (sc === "malayalam" && (o === 0x3b || o === 0x3c))) return { a: "virama" };
  if (sc === "malayalam" && o === 0x4e) return { a: "bare", c: "r" };
  if (sc === "malayalam" && CHILLU[o]) return { a: "bare", c: CHILLU[o] };
  if ((o >= 0x3e && o <= 0x4c) || (o >= 0x55 && o <= 0x57) || o === 0x62 || o === 0x63) return { a: "sign" };
  // candrabindu, anusvāra, visarga, nukta (0x3c outside Malayalam), avagraha, native digits
  if (o <= 0x03 || o === 0x3c || o === 0x3d || (o >= 0x66 && o <= 0x6f)) return { a: "skip" };
  return null;
}

function brahmicScan(sc, str) {
  const atoms = [];
  let at = 0;
  for (const ch of str) {
    const a = classify(sc, ch);
    if (!a) return { bad: ch, at };
    a.s = ch;
    if (a.a !== "skip") atoms.push(a);
    at++;
  }
  const out = [];
  for (let i = 0; i < atoms.length; i++) {
    const a = atoms[i], nx = atoms[i + 1];
    if (a.a === "cons") {
      if (nx && nx.a === "virama") { out.push({ t: "c", c: a.c, s: a.s + nx.s }); i++; }
      else if (nx && nx.a === "sign") { out.push({ t: "c", c: a.c, s: a.s }); out.push({ t: "v", s: nx.s }); i++; }
      else { out.push({ t: "c", c: a.c, s: a.s }); out.push({ t: "v", s: "" }); }
    } else if (a.a === "bare") out.push({ t: "c", c: a.c, s: a.s });
    else if (a.a === "vl") out.push({ t: "v", s: a.s });
  }
  return { toks: out };
}
function brahmic(sc, str) { return brahmicScan(sc, str).toks || null; }

// Syllables: the consonant cluster before each vowel. Trailing consonants are dropped.
function syllables(toks) {
  const syl = [];
  let cl = [], text = "";
  for (const t of toks) {
    if (t.t === "x") { continue; }
    text += t.s;
    if (t.t === "c") cl.push(t.c);
    else { syl.push({ cons: cl, text }); cl = []; text = ""; }
  }
  return syl;
}

function digitOf(cons, rule) {
  if (cons.length === 0) return 0;
  const c = rule === "first" ? cons[0] : cons[cons.length - 1];
  return C[c][1];
}

// Read a text. script: 'iast' | 'malayalam' | 'devanagari' | 'kannada' | 'telugu' | 'auto'.
// The script is the one most of the text's letters belong to. Punctuation does not vote: the
// daṇḍa (।, ॥) is encoded in the Devanagari block but is used with every script, romanised
// text included, so a verse pasted with its daṇḍa must not be taken for Devanagari.
function detect(str) {
  const votes = {};
  for (const ch of str) {
    const u = ch.codePointAt(0);
    if (u === 0x0964 || u === 0x0965) continue;
    let k = null;
    for (const [name, b] of Object.entries(BASE)) if (u >= b && u < b + 0x80) k = name;
    if (!k && ((u >= 0x41 && u <= 0x5a) || (u >= 0x61 && u <= 0x7a) || (u >= 0xc0 && u <= 0x24f) || (u >= 0x1e00 && u <= 0x1eff))) k = "iast";
    if (k) votes[k] = (votes[k] || 0) + 1;
  }
  let best = "iast", n = 0;
  for (const [k, v] of Object.entries(votes)) if (v > n) { best = k; n = v; }
  return best;
}

function read(str, script = "auto", rule = "last") {
  const sc = script === "auto" ? detect(str) : script;
  const scan = sc === "iast" ? iastScan(str) : brahmicScan(sc, str);
  if (!scan.toks) {
    const u = scan.bad.codePointAt(0).toString(16).toUpperCase().padStart(4, "0");
    return { ok: false, script: sc, error: `unknown character “${scan.bad}” (U+${u}) at position ${scan.at + 1}` };
  }
  const toks = scan.toks;
  const syl = syllables(toks).map((s) => ({ ...s, key: s.cons.length ? C[rule === "first" ? s.cons[0] : s.cons[s.cons.length - 1]][0] : "", digit: digitOf(s.cons, rule) }));
  if (syl.some((s) => s.digit === null)) return { ok: false, script: sc, syllables: syl, error: "letter with no value (ḻa)" };
  // aṅkānāṃ vāmato gatiḥ: first syllable is the units digit.
  let v = 0n;
  for (let i = syl.length - 1; i >= 0; i--) v = v * 10n + BigInt(syl[i].digit);
  return { ok: true, script: sc, syllables: syl, value: v, digits: syl.map((s) => s.digit) };
}

const BHUTA = {
  "śūnya": 0, kha: 0, "ākāśa": 0, ambara: 0, gagana: 0,
  "rūpa": 1, indu: 1, candra: 1, "śaśin": 1, "bhū": 1, eka: 1,
  netra: 2, nayana: 2, "akṣi": 2, "bāhu": 2, kara: 2, yama: 2, dvi: 2,
  agni: 3, "hutāśana": 3, vahni: 3, "guṇa": 3, "rāma": 3, tri: 3,
  veda: 4, yuga: 4, abdhi: 4, ambudhi: 4, samudra: 4, "sāgara": 4, catur: 4,
  "bāṇa": 5, "iṣu": 5, "śara": 5, "bhūta": 5, "pañca": 5,
  rasa: 6, "ṛtu": 6, "aṅga": 6, "ṣaṭ": 6,
  "aśva": 7, muni: 7, "ṛṣi": 7, svara: 7, sapta: 7,
  gaja: 8, "vāraṇa": 8, dantin: 8, ahi: 8, vasu: 8, "aṣṭa": 8,
  graha: 9, nanda: 9, "aṅka": 9, nava: 9,
  rudra: 11, "āditya": 12, arka: 12, "sūrya": 12, ravi: 12, manu: 14, tithi: 15,
  bha: 27, "nakṣatra": 27, danta: 32, vibudha: 33, sura: 33, deva: 33,
};
function bhuta(words) {
  const vals = words.map((w) => BHUTA[w.normalize("NFC")]);
  if (vals.some((x) => x === undefined)) return null;
  let s = "";
  for (let i = vals.length - 1; i >= 0; i--) s += String(vals[i]);
  return { values: vals, value: BigInt(s) };
}

function toMalayalam(dev) {
  return [...dev].map((ch) => { const u = ch.codePointAt(0); return u >= 0x0900 && u <= 0x097f && u !== 0x0964 && u !== 0x0965 ? String.fromCodePoint(u + 0x400) : ch; }).join("");
}
export { read, detect, iast, brahmic, syllables, bhuta, BHUTA, C, toMalayalam };
