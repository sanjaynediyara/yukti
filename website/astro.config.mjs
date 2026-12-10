import { defineConfig } from "astro/config";

// A static site: every page is pre-rendered from the data exported by tools/export_site_data.py.
export default defineConfig({
  output: "static",
  build: { format: "directory" },
});
