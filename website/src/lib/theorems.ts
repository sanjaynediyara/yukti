import library from "../data/library.json";

export type Thm = { name: string; module: string; line: number; doc: string; type: string };
const all = library as Thm[];

/** Find a theorem by its short name; Findings.lean restatements are used only as a fallback. */
export function thm(short: string): Thm {
  const hits = all.filter((t) => t.name === short || t.name.endsWith("." + short));
  const best = hits.find((t) => t.module !== "Yukti.Findings") ?? hits[0];
  if (!best) throw new Error(`theorem not found in library.json: ${short}`);
  return best;
}

export function allTheorems(): Thm[] {
  return all;
}

const esc = (s: string) => s.replace(/[&<>"']/g, (c) => ({ "&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;" })[c]!);

/** Docstrings are Markdown-lite: `code`, **bold**, *italic*. Bold may contain italics, and italics
 * may run over a line break (not a blank line). A blank line starts a new paragraph; every
 * paragraph, the first and last included, comes out as a whole <p>…</p>. */
export function renderDoc(md: string): string {
  const html = esc(md.trim())
    .replace(/`([^`]+)`/g, "<code>$1</code>")
    .replace(/\*\*((?:[^*]|\*[^*\n]+\*)+)\*\*/g, "<b>$1</b>")
    .replace(/\*([^*\n]+(?:\n(?![ \t]*\n)[^*\n]+)*)\*/g, "<i>$1</i>")
    .replace(/\n\s*\n/g, "</p><p>")
    .replace(/\n/g, " ");
  return `<p>${html}</p>`;
}

export const shortName = (n: string) => n.replace(/^Yukti\./, "");
export const filePath = (m: string) => m.replace(/\./g, "/") + ".lean";

import meta from "../data/meta.json";
import cfg from "../../site.config.json";

/** A link to the theorem's lines on GitHub at the commit the site was built from, or null while
 * the repository is private (`repoPublic` in site.config.json). */
export function sourceUrl(t: Thm): string | null {
  if (!cfg.repoPublic) return null;
  const ref = meta.leanDirty ? "main" : meta.commit;
  return `${cfg.repo}/blob/${ref}/${filePath(t.module)}#L${t.line}`;
}
