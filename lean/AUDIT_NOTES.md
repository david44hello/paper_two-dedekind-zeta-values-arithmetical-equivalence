# Audit notes

## Line-number convention
All TeX line numbers in `CLAIM_MAP.tsv`, `PROOF_STEPS.tsv`, and Lean docstrings refer to the frozen v1.07 TeX source `paperB_106_v1.07_773d72c3.tex` (`1,322` lines, MD5 `773d72c3cf54013a4591d429db03438d`). The repository's `paperB_106_v1.07.tex` (`1,280` lines) differs only in comments and compiles to the identical PDF (MD5 `46a1cecfa44a1ec0319340b22771be86`).

## External & upstream provenance
- **Companion preprint:** `[Goe26a]` (*Grothendieck's (1966) Period Conjecture Holds for Mixed Tate Motives over Every Number Field*, Zenodo `25141986`, `hexagon:2612.01575`, Theorem 1.1 & Corollary 1.3; inheriting `M1, P1, R1` in Table 2). Enters explicitly as hypothesis `h_indep` in `prop_2_3_joint_eigenspace_indep` and upstream of supplied `ZetaFactorizationSystem.hD_indep`.
- **Refereed external inputs:**
  - Carlson `[Car80]` & Deligne–Goncharov `[DG05, journal p. 9 (1.6.11), Prop. 2.10]` (Carlson Betti–de Rham comparison in `CarlsonData`). Note: printed TeX L513 cites `[DG05, (1.6.11)]`, which uses the journal numbering on p. 9 rather than arXiv v2; no mathematical impact.
  - Borel `[Bor74, Bor77, Bor80]`, Burgos Gil `[BG02, Thms. 9.12, 10.9]`, Zagier `[Zag91]` (Borel–Beilinson–Zagier regulator normalization, upstream of supplied `hzetaVal_eq` / `hregVal_eq`).
  - Cimpoeaş–Nicolae `[CN19, Cor. 9]` (`arXiv:1805.07990v2`) for algebraic independence of irreducible Artin `L`-functions (`hartinL_indep`), and Dokchitser–Dokchitser (`arXiv:0709.2852`, Example 2.6) with Artin additivity for exact Artin factorization including ramified Euler factors (`hzetaFn_eq`).
  - Siegel–Klingen `[Sie37, Kli62, Sie69]` and critical Dirichlet `L`-values (upstream of the ratio premise in `thm_1_1_2c_single_parity_blind_spots`).
- **Supplied Theorem 1.2 data (`ZetaFactorizationSystem`):** `hD_indep`, `hzetaVal_eq`, and `hregVal_eq` are outputs of Theorem 1.2 supplied as explicit inputs for conditional transfer of Theorem 1.1, Corollary 1.3, and the two-value consequence of Proposition 1.4 (`P14_val`). They are never used to prove Theorem 1.2 itself; the algebraic cores of Theorem 1.2 (`T12_1`, `T12_2_det`) are proved unconditionally without `ZetaFactorizationSystem`, while the arithmetic-Borel bridge (`T12_2_arith`) is explicitly recorded as not formalized.

## Route differences
1. **`thm_1_1_2b_two_field_recognition` (`(iv) → (i)`):** Uses the nonzero relation ideal (`relIdeal ≠ ⊥`) from `thm_1_1_2a` + `lem_4_1_artin_binomial_ideal` to produce a colliding exponent pair `α ≠ β` and extracts `dim ρ^{H_F} = dim ρ^{H_K}` via `dim 1^H = 1`, rather than going through the printed `trdeg`-to-proportionality step at TeX L986.
2. **`ex_5_3_perlis_gl3_f2`:** Proves Gassmann equivalence via finite Fourier double-sum orthogonality on `(ZMod 2)^3` and non-conjugacy via three elementary transvections.
3. **`thm_1_1_4_zeta_galois_orbits` & `thm_1_1_4_permChar_cyclic_rank`:** Uses finite-dimensional duality + strong induction on `orderOf g` (`1.1(4a)`) and quotient factorization + max-cardinality support contradiction (`1.1(4b)`).

## Kernel foundation summary
All 29 mapped declarations depend solely on Lean's three standard foundations (`propext`, `Classical.choice`, `Quot.sound`); zero custom kernel declarations and zero `sorry`s appear anywhere in `lean/`.

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
