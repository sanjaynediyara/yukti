import { defineConfig } from "cf/config";

// The Yukti website: a static Astro build, served as an assets-only Worker.
// Deploy from this folder with:  npx astro build && npx cf deploy ./dist
export default defineConfig({
  accountId: "ea0968478e8ce31a686b74fdfaf06f00", // StartGlobal AI Projects
  worker: {
    name: "yukti",
    compatibilityDate: "2026-12-11",
    assets: { notFoundHandling: "404-page" },
  },
});
