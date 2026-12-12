// Check that the website's JavaScript decoder (website/src/lib/decoder.js) gives exactly the answers of the
// Lean decoder (Yukti.Numerals.Katapayadi) on every test string: the real verses in every script,
// both conjunct rules, and systematically spoiled copies of each (a letter dropped, doubled or
// swapped for a neighbour), which must agree too, including on failure. Then the path a visitor
// actually takes: the same strings pasted with ordinary verse punctuation and the script left
// to be detected, which must give the same answer as naming the script.
// Run from the repository root:  node tools/agree.mjs
import { execFileSync } from "node:child_process";
import { writeFileSync, readFileSync, mkdtempSync } from "node:fs";
import { tmpdir } from "node:os";
import { join } from "node:path";

import * as D from "../website/src/lib/decoder.js";

// The verse strings, taken from the generated Lean source so both engines read the same bytes.
const text = readFileSync("Yukti/Verses/Text.lean", "utf8");
const strings = [...text.matchAll(/"((?:[^"\\]|\\.)*)"/g)].map((m) => m[1]);
const extra = ["ഹിമാദ്രിര്‍വേദഭാവനഃ", "ഹിമാദ്രിർവേദഭാവനഃ", "മധ്യമം വിദ്ധി ദോഹനം", "cakravākam", "divyamaṇi",
  "viśvambharī", "citrāmbarī", "sūryakāntam", "siṃhendramadhyamam", "kanakāṅgī", "ratnāṅgī", "vidvān",
  "ಶ್ರೇಷ್ಠಂ ನಾಮ ವರಿಷ್ಠಾನಾಂ", "శ్రేష్ఠం నామ వరిష్ఠానాం", "māyāmāḻavagauḷa", "x", "", "kṣa", "jña",
  // the other melakarta names read in Yukti/Verses/Chronograms.lean
  "jhaṅkāradhvani", "gāṅgeyabhūṣaṇī", "ṣaḍvidhamārgiṇī", "dharmavatī", "kāntāmaṇi", "śyāmalāṅgī",
  "jyotisvarūpiṇī", "māyāmāḷavagauḷa", "kharaharapriyā", "harikāmbhojī", "dhīraśaṅkarābharaṇam",
  "mecakalyāṇī", "rasikapriyā",
  // other strings read in Lean theorems: the dot reph, the letter-for-letter nasals, the unsplit
  // Nārāyaṇīyam words, two variant sine lines and the proposed arcsine half-line
  "ഹിമാദ്രിൎവേദഭാവനഃ", "ഛന്നഭോഗാശയാമ്ബികാ", "രാത്രൌ ദര്പണമഭ്രാങ്ഗം", "നാഗസ്തുങ്ഗനഖോ ബലീ",
  "മായുരാരോഗ്യസൌഖ്യം", "śaśī rātrau himāhārō", "chāyālayō gajō nīlō",
  "śreṣṭhakaḷatramamāśādhātrī dhūpo'gnināmbutilavanagaḥ",
  // decomposed (NFD) text, which both readers take as given: a combining macron is accepted, any
  // other combining mark refused (the page normalises to NFC first); Malayalam's older vertical-bar
  // and circular viramas; a Devanagari nukta; capitals, which both refuse (the page lower-cases)
  "e\u0304ka", "s\u0301rī", "s\u0301re\u0304s\u0323t\u0323ham\u0307 na\u0304ma",
  "ശ\u0D3Cരേഷ\u0D3Bഠം നാമ വരിഷ്ഠാനാം", "ക\u0D3Cക", "क\u093Cलम", "Cakravākam", "Śrī"];
const base = [...new Set([...strings, ...extra])];

// Spoil each string three ways, deterministically.
let seed = 12345;
const rnd = (n) => ((seed = (seed * 16807) % 2147483647) % n);
const cases = [];
for (const s of base) {
  cases.push(s);
  if (s.trim()) { cases.push(s + " ।"); cases.push(s + "॥"); }
  const cs = [...s];
  if (cs.length > 2) {
    const i = rnd(cs.length);
    cases.push(cs.filter((_, j) => j !== i).join(""));
    cases.push([...cs.slice(0, i), cs[i], ...cs.slice(i)].join(""));
    const j = rnd(cs.length - 1);
    const sw = [...cs]; [sw[j], sw[j + 1]] = [sw[j + 1], sw[j]];
    cases.push(sw.join(""));
  }
}
const scripts = ["iast", "malayalam", "devanagari", "kannada", "telugu"];
const leanScript = { malayalam: ".malayalam", devanagari: ".devanagari", kannada: ".kannada", telugu: ".telugu" };
const esc = (s) => s.replace(/\\/g, "\\\\").replace(/"/g, '\\"');

// One Lean file that prints one line per (case, script, rule).
let lean = "import Yukti.Numerals.Katapayadi\nopen Yukti Yukti.Katapayadi\n";
lean += "def readWith (sc : Option Script.Script) (r : Rule) (s : String) : Option Nat :=\n";
lean += "  (match sc with | none => Script.iast s | some sc => Script.brahmic sc s).bind (value r)\n";
lean += "def cases : List String := [\n" + cases.map((c) => `  "${esc(c)}"`).join(",\n") + "]\n";
lean += "#eval do\n  for s in cases do\n";
for (const sc of scripts) for (const r of ["last", "first"]) {
  const scl = sc === "iast" ? "none" : `(some ${leanScript[sc]})`;
  lean += `    IO.println s!"${sc} ${r} {(readWith ${scl} .${r} s).map toString |>.getD "none"}"\n`;
}
const dir = mkdtempSync(join(tmpdir(), "yukti-agree-"));
const file = join(dir, "Agree.lean");
writeFileSync(file, lean);
const out = execFileSync("lake", ["env", "lean", file], { encoding: "utf8", maxBuffer: 1 << 26 })
  .split("\n").filter((l) => l.trim());

let i = 0, bad = 0, ok = 0, failsBoth = 0;
for (const s of cases) for (const sc of scripts) for (const r of ["last", "first"]) {
  const js = D.read(s, sc, r);
  const jsv = js.ok ? js.value.toString() : "none";
  const [lsc, lr, lv] = out[i++].split(" ");
  if (lsc !== sc || lr !== r) throw new Error(`misaligned output at ${i}`);
  if (lv === jsv) { ok++; if (lv === "none") failsBoth++; }
  else { bad++; if (bad <= 20) console.log(`DISAGREE ${sc} ${r} ${JSON.stringify(s)}: Lean ${lv}, JS ${jsv}`); }
}
// The visitor's path: script detected from the pasted text, punctuation and all.
const BLOCK = { devanagari: 0x0900, telugu: 0x0c00, kannada: 0x0c80, malayalam: 0x0d00 };
const scriptOf = (s) => {   // an independent statement of what the script is: that of the first letter
  for (const ch of s) {
    const u = ch.codePointAt(0);
    if (u === 0x0964 || u === 0x0965) continue;
    for (const [k, b] of Object.entries(BLOCK)) if (u >= b && u < b + 0x80) return k;
    if (/\p{L}/u.test(ch)) return "iast";
  }
  return "iast";
};
const same = (a, b) => a.ok === b.ok && (!a.ok || a.value === b.value);
let pastes = 0, pasteBad = 0;
for (const s of base) {
  if (!s.trim()) continue;
  const sc = scriptOf(s), want = D.read(s, sc, "last");
  for (const p of ["", " ।", "।", " ॥", "॥", " । ", "\n", " |", ".", " ॥ "]) {
    pastes++;
    const got = D.read(s + p, "auto", "last");
    if (D.detect(s + p) !== sc || !same(got, want)) {
      pasteBad++;
      if (pasteBad <= 20) console.log(`PASTE ${JSON.stringify(s + p)}: detected ${D.detect(s + p)}, expected ${sc}; ${got.ok ? got.value : "refused"} vs ${want.ok ? want.value : "refused"}`);
    }
  }
}
bad += pasteBad;
console.log(`${cases.length} strings x ${scripts.length} scripts x 2 rules = ${ok + bad - pasteBad} readings`);
console.log(`agree: ${ok} (of which both refuse: ${failsBoth}; give a number: ${ok - failsBoth}); disagree: ${bad - pasteBad}`);
console.log(`pasted with punctuation, script detected: ${pastes} checks, ${pasteBad} wrong`);
if (!bad) writeFileSync("website/src/data/agree.json", JSON.stringify({ readings: ok, refused: failsBoth, numbers: ok - failsBoth, strings: cases.length, pastes }, null, 1) + "\n");
if (bad) process.exit(1);
process.exit(bad ? 1 : 0);
