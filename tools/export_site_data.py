"""Export the data the website shows, straight from the Lean sources, so the site can never
say something the proofs do not:

  website/src/data/verses.json   verse texts (3 scripts), printed values, table, coefficients
  website/src/data/library.json  every documented theorem: name, module, line, docstring,
                                 statement as Lean prints it (via tools/ExportLibrary.lean)
  website/src/data/stats.json    counts for the front page

Run from the repository root after `lake build`:  python3 tools/export_site_data.py
"""
import json, os, pathlib, re, subprocess

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "website/src/data"
OUT.mkdir(parents=True, exist_ok=True)
text = (ROOT / "Yukti/Verses/Text.lean").read_text()
data_lean = (ROOT / "Yukti/Madhava/Data.lean").read_text()

def str_list(name):
    body = re.search(r"def %s : List String :=\s*\[(.*?)\]" % name, text, re.S).group(1)
    return [json.loads('"' + m + '"') for m in re.findall(r'"((?:[^"\\]|\\.)*)"', body)]

def nat_list(src, name):
    body = re.search(r"def %s : List Nat :=\s*\[(.*?)\]" % name, src, re.S).group(1)
    return [int(x) for x in re.findall(r"\d+", body)]

def one_str(name):
    return json.loads('"' + re.search(r'def %s : String := "((?:[^"\\]|\\.)*)"' % name, text).group(1) + '"')

verses = {
    "iast": str_list("sineRowsIAST"), "dev": str_list("sineRowsDevanagari"), "mal": str_list("sineRowsMalayalam"),
    "printed": nat_list(text, "sineRowsPrinted"), "table": nat_list(data_lean, "sineTable"),
    "sineCoeffs": nat_list(data_lean, "sineCoeffs"), "cosineCoeffs": nat_list(data_lean, "cosineCoeffs"),
    "sineCoeffWords": str_list("sineCoeffWords"), "cosineCoeffWords": str_list("cosineCoeffWords"),
    "madhavaPiVerse": str_list("madhavaPiVerse"), "madhavaPiWords": str_list("madhavaPiWords"),
    "sadratna": {"iast": one_str("sadratnaIAST"), "dev": one_str("sadratnaDevanagari"), "mal": one_str("sadratnaMalayalam")},
    "narayaniyam": {"iast": one_str("narayaniyamIAST"), "dev": one_str("narayaniyamDevanagari"), "mal": one_str("narayaniyamMalayalam")},
    "karana": {"diameter": one_str("karanaDiameter"), "circumference": one_str("karanaCircumference")},
    "arcsin": {"verse": str_list("arcsinVerse"), "rows": str_list("arcsinRows"),
               "mal": str_list("arcsinRowsMalayalam"), "printed": nat_list(text, "arcsinPrinted")},
}
assert len(verses["table"]) == 24 and len(verses["mal"]) == 24
(OUT / "verses.json").write_text(json.dumps(verses, ensure_ascii=False, indent=1))

env = dict(os.environ, PATH=str(pathlib.Path.home() / ".elan/bin") + os.pathsep + os.environ["PATH"])
out = subprocess.run(["lake", "env", "lean", "tools/ExportLibrary.lean"], cwd=ROOT, env=env,
                     capture_output=True, text=True, check=True).stdout
library = json.loads(out)
scansion = subprocess.run(["lake", "env", "lean", "tools/ExportScansion.lean"], cwd=ROOT, env=env,
                          capture_output=True, text=True, check=True).stdout
(OUT / "scansion.json").write_text(json.dumps(json.loads(scansion), ensure_ascii=False, indent=1))
(OUT / "library.json").write_text(json.dumps(library, ensure_ascii=False, indent=1))

lean_files = sorted((ROOT / "Yukti").rglob("*.lean"))
src = "".join(f.read_text() for f in lean_files)
stats = {
    "lines": sum(1 for _ in src.splitlines()),
    "theorems": len(re.findall(r"^(?:theorem|lemma) ", src, re.M)),
    "documented": len(library),
    "modules": len(lean_files),
}
(OUT / "stats.json").write_text(json.dumps(stats, indent=1))

# The commit the Lean files come from, so each theorem can link to the exact lines it was built
# from. If the Lean sources have uncommitted changes the line numbers may not match any commit,
# so the link falls back to the main branch.
git = lambda *a: subprocess.run(["git", *a], cwd=ROOT, capture_output=True, text=True).stdout.strip()
commit = git("rev-parse", "HEAD")
dirty = bool(git("status", "--porcelain", "--untracked-files=no", "--", "Yukti", "Yukti.lean"))
(OUT / "meta.json").write_text(json.dumps({"commit": commit, "leanDirty": dirty}, indent=1))

# The README quotes some of these numbers. They are written between markers,
#   <!--n:KEY-->1,234<!--/n-->
# and refreshed here, so the README cannot drift from the site (CI fails if it would change).
def load(name):
    f = OUT / name
    return json.loads(f.read_text()) if f.exists() else {}
agree, audit, depends = load("agree.json"), load("audit.json"), load("depends.json")
numbers = {
    "lines": stats["lines"], "files": stats["modules"], "theorems": stats["theorems"],
    "audited": audit.get("theoremsChecked"),
    "readings": agree.get("readings"), "refused": agree.get("refused"), "numbers": agree.get("numbers"),
    "pastes": agree.get("pastes"),
    "deps_pi": depends.get("pi", {}).get("dependencies"), "deps_sine": depends.get("sine", {}).get("dependencies"),
}
readme = ROOT / "README.md"
rt = readme.read_text()
def fill(m):
    v = numbers.get(m.group(1))
    if v is None:
        raise SystemExit(f"README marker n:{m.group(1)} has no value: run tools/audit.sh and tools/agree.mjs first")
    return f"<!--n:{m.group(1)}-->{v:,}<!--/n-->"
new = re.sub(r"<!--n:(\w+)-->.*?<!--/n-->", fill, rt)
if new != rt:
    readme.write_text(new)
    print("README.md numbers refreshed")
print("exported:", stats)
