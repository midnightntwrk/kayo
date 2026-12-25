import { readFileSync } from "node:fs";
import cloudflare from "@astrojs/cloudflare";
import { defineConfig } from "astro/config";
import tailwindcss from "@tailwindcss/vite";
import nimbus, {
  defineConfig as defineNimbusConfig,
} from "@cloudflare/nimbus-docs";
import { tableScroll } from "@cloudflare/nimbus-docs/markdown";

const rawKayoGrammar = JSON.parse(
  readFileSync(new URL("./src/grammars/kayo.tmLanguage.json", import.meta.url), "utf8"),
);
const kayoLanguage = {
  ...rawKayoGrammar,
  name: "kayo",
  aliases: ["kayo-lang", "Kayo"],
};

const rawKoreGrammar = JSON.parse(
  readFileSync(new URL("./src/grammars/kore.tmLanguage.json", import.meta.url), "utf8"),
);
const koreLanguage = {
  ...rawKoreGrammar,
  name: "kore",
  aliases: ["KORE"],
};

const nimbusConfig = defineNimbusConfig({
  // Update `site` once the production domain is finalized.
  site: "https://kayo.midnight.network",
  title: "Kayo",
  description:
    "Executable semantics, differential verification, SMT proving, and Lean 4 extraction from a single .kayo specification.",
  locale: "en",
  homeLabel: "Docs",
  github: "https://github.com/midnightntwrk/kayo",
  editPattern: "https://github.com/midnightntwrk/kayo/edit/main/site/{path}",
  socialImageAlt: "Kayo — Executable Semantics & Verification Engine",
  rendering: {
    default: "request",
  },
  agents: {
    mcp: true,
  },
  head: [
    { tag: "meta", attrs: { name: "theme-color", content: "#070812" } },
  ],
  sidebar: {
    items: [
      {
        label: "Get Started",
        items: [
          "getting-started/installation",
          "getting-started/quickstart",
          "getting-started/editor-setup",
        ],
      },
      {
        label: "kayo-lang",
        items: [
          "language/overview",
          "language/types-and-functions",
          "language/machines-and-effects",
          "language/codecs-and-grammars",
          "language/laws-queries-tests",
        ],
      },
      {
        label: "Verification & Tooling",
        items: [
          "verification/backends",
          "verification/smt-proving",
          "verification/hillclimb",
          "verification/tooling",
        ],
      },
      {
        label: "KORE & Lean",
        items: [
          "kore/specification",
          "kore/kore-in-lean",
          "kore/float-and-corpus",
        ],
      },
      {
        label: "Reference",
        items: [
          "reference/cli",
          "reference/architecture",
        ],
      },
    ],
  },
});

export default defineConfig({
  output: "server",
  adapter: cloudflare({
    prerenderEnvironment: "node",
    imageService: "compile",
  }),
  session: false,
  markdown: {
    shikiConfig: {
      langs: [kayoLanguage, koreLanguage],
    },
  },
  vite: {
    plugins: [tailwindcss()],
  },
  prefetch: {
    prefetchAll: true,
    defaultStrategy: "hover",
  },
  integrations: [
    nimbus(nimbusConfig, {
      rules: {
        "nimbus/frontmatter-shape": "error",
        "nimbus/internal-link": "error",
      },
      markdown: {
        hastPlugins: [tableScroll()],
        features: { headingAttributes: true },
      },
    }),
  ],
});
