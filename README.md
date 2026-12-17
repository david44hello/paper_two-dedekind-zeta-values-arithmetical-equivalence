# Two Dedekind Zeta Values Recognize Arithmetical Equivalence of Number Fields

**Author:** Dave Goel  
**Version:** `v2` (First version: December 12, 2026; This version: December 17, 2026)  
**Zenodo (latest version):** https://doi.org/10.5281/zenodo.25147535  
**Hexagon:** https://hexagonmath.org/2612.01627  
**Lean 4 formalization (`v2`):** https://github.com/david44hello/paper_two-dedekind-zeta-values-arithmetical-equivalence/tree/v2/lean

## Abstract

Two number fields are arithmetically equivalent if their Dedekind zeta functions coincide identically. Building on Grothendieck's period conjecture for rational mixed Tate motives over number fields—established in our companion preprint using recent motivic universality, period orbit bound, and étale realization preprints—we prove that just two opposite-parity integer values recognize arithmetical equivalence completely. For opposite-parity integers $p, q \ge 2$, set $Z_{p,q}(F) := \zeta_F(p)\zeta_F(q)$ (e.g. $Z(F) := Z_{2,3}(F)$); then the polynomial relation ideal over $\overline{\mathbb{Q}}(\pi)$ among $(Z_{p,q}(F_1), \dots, Z_{p,q}(F_r))$ equals identically the binomial relation ideal of $(\zeta_{F_1}(s), \dots, \zeta_{F_r}(s))$. Thus two fields are arithmetically equivalent iff $Z_{p,q}(F)$ and $Z_{p,q}(K)$ are algebraically dependent over $\overline{\mathbb{Q}}(\pi)$, whereas no single parity suffices. Wedderburn splitting of Borel and Dirichlet regulators further yields multi-weight transcendence degrees, all-weight independence, linear independence of $\{1, Z_{p,q}(F_j)\}$ for pairwise non-arithmetically-equivalent fields, and tower independence under normal-closure separation. The deduction of the main results from the stated Artin–Borel factorization inputs is verified in Lean.

## Contents (`v2`)

- `two_dedekind_zeta_values_arithmetical_equivalence_v2.pdf` — Complete manuscript (`v2`, 21 pages, 3 figures).
- `two_dedekind_zeta_values_arithmetical_equivalence_v2.tex` — Standalone public LaTeX source (compiles cleanly with standard `pdflatex`).
- `figures/` — High-resolution (300 DPI) color and grayscale renders of Figures 1–3.
- `lean/` — Verified Lean 4 formalization companion (`TwoZeta`), claim map (`CLAIM_MAP.tsv`), proof-step map (`PROOF_STEPS.tsv`), and verification notes (`WHAT_TO_READ.md`).
- `comparator/` — Independent `lake comparator` challenge harness verifying the frozen statement signatures against the proof export.
- `SHA256SUMS` — SHA-256 manifest of all repository files.

The initial `v1.07` release remains preserved at tag [`v1.07`](https://github.com/david44hello/paper_two-dedekind-zeta-values-arithmetical-equivalence/tree/v1.07).

## Companion Preprint

- Dave Goel, *Grothendieck's (1966) Period Conjecture Holds for Mixed Tate Motives over Every Number Field*, December 2026:
  - Zenodo DOI: https://doi.org/10.5281/zenodo.25141986
  - Hexagon: https://hexagonmath.org/2612.01575

## License

- **Manuscript, LaTeX source, and figures** (`two_dedekind_zeta_values_arithmetical_equivalence_v2.pdf`, `two_dedekind_zeta_values_arithmetical_equivalence_v2.tex`, `figures/`): All rights reserved. © 2026 Dave Goel.
- **Lean 4 formalization and comparator harness** (`lean/`, `comparator/`): Licensed under the Apache License, Version 2.0 (see `LICENSE` and `LICENSE-APACHE`).
