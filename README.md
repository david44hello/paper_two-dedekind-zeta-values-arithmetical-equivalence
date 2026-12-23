# Two Dedekind Zeta Values Recognize Arithmetical Equivalence of Number Fields

**Author:** Dave Goel  
**Version:** v3  
**Permanent record:** https://mathpreprints.org/GRQGA.KOKFN  
**Preprint (Zenodo, v3):** https://doi.org/10.5281/zenodo.25454582  
**Zenodo (all versions):** https://doi.org/10.5281/zenodo.25147535  
**Hexagon:** https://hexagonmath.org/2612.01627  

## Abstract

Two number fields are arithmetically equivalent if their Dedekind zeta functions coincide identically. Building on Grothendieck's period conjecture for rational mixed Tate motives over number fields—established in our companion preprint using recent motivic universality, period orbit bound, and étale realization preprints—we prove that just two opposite-parity integer values recognize arithmetical equivalence completely. For opposite-parity integers $p, q \ge 2$, set $Z_{p,q}(F) := \zeta_F(p)\zeta_F(q)$ (e.g. $Z(F) := Z_{2,3}(F)$); then the polynomial relation ideal over $\overline{\mathbb{Q}}(\pi)$ among $(Z_{p,q}(F_1), \dots, Z_{p,q}(F_r))$ equals identically the binomial relation ideal of $(\zeta_{F_1}(s), \dots, \zeta_{F_r}(s))$. Thus two fields are arithmetically equivalent iff $Z_{p,q}(F)$ and $Z_{p,q}(K)$ are algebraically dependent over $\overline{\mathbb{Q}}(\pi)$, whereas no single parity suffices. Wedderburn splitting of Borel and Dirichlet regulators further yields multi-weight transcendence degrees, all-weight independence, linear independence of $\{1, Z_{p,q}(F_j)\}$ for pairwise non-arithmetically-equivalent fields, and tower independence under normal-closure separation.

## Lean 4 Verification

Lean 4 source: https://github.com/david44hello/paper_two-dedekind-zeta-values-arithmetical-equivalence/tree/v2/lean (checked with `lake comparator` using `nanoda` 0.4.32). 17 of 29 checked statements are proved unconditionally (the abstract Frobenius-reciprocity and basis-change steps of Lemma 3.1, the multiplicity formula of Section 3.2, the generic block-determinant step of part 1 of Theorem 1.2 and equation 3.3, character separation and the monomial binomial-ideal identity behind Lemma 4.1, the parity covering in equation 4.3, the algebraic step of part 2c of Theorem 1.1, the group-theoretic cores of part 4 of Theorem 1.1, part 2 of Corollary 1.3, and Proposition 1.4, and the group- and representation-theoretic content of Examples 5.1–5.4 including Perlis's pair in GL_3 over F_2), and 12 (the projection statements of Lemma 2.1, Proposition 2.3, the binomial-ideal conclusion of Lemma 4.1 in equation 4.1, the remaining parts of Theorem 1.1, Corollary 1.3, and equation 1.7) are proved from the conjugation identity in equation 2.3, the affine comparison for Proposition 2.3, Corollary 1.3 of our companion preprint (Goel, 2026), the conclusions of Theorem 1.2, Artin factorization together with algebraic independence of irreducible Artin L-functions, and the character-average, orbit-constancy, cyclotomic-invariance, and orbit-sum independence hypotheses for part 4 of Theorem 1.1, passed as theorem inputs (not formalized in Lean, and not custom Lean axioms). The motivic Betti–de Rham comparison, the Borel–Beilinson–Zagier regulator comparison, the arithmetic identifications in equations 1.5 and 1.6 of part 2 of Theorem 1.2, and the Chebotarev step of Lemma 4.1 are not formalized as stated.

## Contents (`v3`)

- `two_dedekind_zeta_values_arithmetical_equivalence_v3.pdf` — Complete manuscript (`v3`, 21 pages, 3 figures).
- `two_dedekind_zeta_values_arithmetical_equivalence_v3.tex` — Standalone public LaTeX source (compiles cleanly with standard `pdflatex`).
- `figures/` — High-resolution (300 DPI) color and grayscale renders of Figures 1–3.
- `lean/` — Verified Lean 4 formalization companion (`TwoZeta`, pinned at tag [`v2`](https://github.com/david44hello/paper_two-dedekind-zeta-values-arithmetical-equivalence/tree/v2/lean)).
- `comparator/` — Independent `lake comparator` challenge harness.

## Companion Preprint

- Dave Goel, *Grothendieck's (1966) Period Conjecture Holds for Mixed Tate Motives over Every Number Field*, December 2026:
  - Zenodo DOI: https://doi.org/10.5281/zenodo.25141986
  - Hexagon: https://hexagonmath.org/2612.01575

## License

- **Manuscript, LaTeX source, and figures** (`two_dedekind_zeta_values_arithmetical_equivalence_v3.pdf`, `two_dedekind_zeta_values_arithmetical_equivalence_v3.tex`, `figures/`): All rights reserved. © 2026 Dave Goel.
- **Lean 4 formalization and comparator harness** (`lean/`, `comparator/`): Licensed under the Apache License, Version 2.0 (see `LICENSE` and `LICENSE-APACHE`).

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v3`** — [`timestamps/v3/TIMESTAMP_PROOF.md`](timestamps/v3/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v3/SHA256SUMS.txt`](timestamps/v3/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-23 05:26:33 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981282** (`2026-12-23 07:00:14 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
