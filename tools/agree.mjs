// Check that the website's JavaScript decoder (website/src/lib/decoder.js) gives exactly the answers of the
// Lean decoder (Yukti.Numerals.Katapayadi) on every test string: the real verses in every script,
// both conjunct rules, and systematically spoiled copies of each (a letter dropped, doubled or
// swapped for a neighbour), which must agree too, including on failure.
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
  "ಶ್ರೇಷ್ಠಂ ನಾಮ ವರಿಷ್ಠಾನಾಂ", "శ్రేష్ఠం నామ వరిష్ఠానాం", "māyāmāḻavagauḷa", "x", "", "kṣa", "jña"];
const base = [...new Set([...strings, ...extra])];

// Spoil each string three ways, deterministically.
let seed = 12345;
const rnd = (n) => ((seed = (seed * 16807) % 2147483647) % n);
const cases = [];
for (const s of base) {
  cases.push(s);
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
console.log(`${cases.length} strings x ${scripts.length} scripts x 2 rules = ${ok + bad} readings`);
console.log(`agree: ${ok} (of which both refuse: ${failsBoth}); disagree: ${bad}`);
if (!bad) writeFileSync("website/src/data/agree.json", JSON.stringify({ readings: ok, refused: failsBoth, strings: cases.length }, null, 1) + "\n");
process.exit(bad ? 1 : 0);
