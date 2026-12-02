# Proof Notes on the Generalized Riemann Hypothesis

[简体中文](README.zh-CN.md)

This project presents English and Chinese natural-language proof notes for `New.grh` and its corollaries on Dirichlet L-functions and the Riemann zeta function. The notes follow the mathematical argument in `grh-compact`, Claude’s compact rewrite of Levent Alpöge’s Lean 4 proof. References lead to supporting lemmas and definitions, with separate links to the relevant Lean source lines.

Bin.Wang compiled the notes. The natural-language proofs have yet to undergo human review and are provided for reference.

## Read online

English is the default for first-time visitors. Use the language selector in the upper-right corner to switch to Chinese. The site remembers your choice in the same browser and keeps your place in the proof when you switch.

- Follow the argument in mathematical order. [Full proof](https://honghu91.github.io/rh-lean-people-read/)
- Open the Chinese edition directly. [中文证明](https://honghu91.github.io/rh-lean-people-read/?lang=zh)
- Find a declaration by name or file and see the coverage of the notes. [Proof catalog](https://honghu91.github.io/rh-lean-people-read/proof/index/?lang=en)
- Explore dependencies and check the formal source. [Lean reference browser](https://honghu91.github.io/rh-lean-people-read/lean/?lang=en)

## Preview locally

This repository contains the static files published to GitHub Pages. The browser fetches the Markdown and JSON files as you read, search, and follow references. To preview the site with Python 3, run this command from the repository root.

```sh
python3 -m http.server 8000 --bind 127.0.0.1
```

Open the local preview in your browser. [http://127.0.0.1:8000/](http://127.0.0.1:8000/)

## Repository layout

| Path | Contents |
| --- | --- |
| `proof/` | Chinese full proof and module notes, plus the proof reader and catalog pages |
| `locales/en/` | English proof notes, declaration notes, and reading guides |
| `lean/` | Lean reference browser |
| `data/` | Source and declaration data, search index, references, and progress |

## Sources and attribution

The notes refer to `grh-compact` at revision `72fead102f663d5c7a407964a13dc0cf9d977207`. The original proof is due to Levent Alpöge, with Claude. [Levent Alpöge’s remarks on the proof](https://alpo.ge/remark.pdf)

See the licensing and attribution files for details. [License](LICENSE) · [Notice](NOTICE) · [Mathlib attribution](ATTRIBUTION.md)
