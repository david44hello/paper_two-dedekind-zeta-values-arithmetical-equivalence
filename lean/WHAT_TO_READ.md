# What to read

## Scope of formalization

This Lean 4 library formalizes the algebraic, representation-theoretic, polynomial-ideal, transcendence-degree, linear-disjointness, finite-group-character, cyclic-subgroup-rank, normal-closure-tower, and worked-example core of *Two Dedekind Zeta Values Recognize Arithmetical Equivalence of Number Fields* (`v1.07`, Zenodo `25147536`, Hexagon `2612.01627`, PDF MD5 `46a1cecfa44a1ec0319340b22771be86`, frozen TeX `paperB_106_v1.07_773d72c3.tex` MD5 `773d72c3cf54013a4591d429db03438d`).

Every mapped theorem in `TwoZeta/Paper/Statements.lean` (**29 distinct declarations across 29 mapped rows** of `CLAIM_MAP.tsv`: **17 `PROVED`**, **12 `PROVED GIVEN`**, plus **4 unmapped** `not formalized` rows, total **33** rows) is proved without `sorry` and without custom kernel declarations, depending solely on Lean's three standard foundations (`propext`, `Classical.choice`, `Quot.sound`).

### Unconditionally proved theorems (17 `PROVED` rows, pure Mathlib)
- **Section 3 (Frobenius reciprocity, genericity, multiplicities, generic block determinants):**
  - `lem_3_1_frob_reciprocity_ge_two` (`L31_a`), `lem_3_1_frob_reciprocity_weight_one` (`L31_b`): `ev_1 : Hom_{K[G]}(E, W_n) ≃ₗ[K] (E^{(c = s_n)})*` for `n ≥ 2` and `W_1` when `E^G = 0`.
  - `lem_3_1_joint_genericity` (`L31_gen`): invertible `GL_ι(A)` linear change of variables preserves algebraic independence over `A`.
  - `wedderburn_mult_eq_eigenspace_dim` (`S32_mult`): `finrank Hom_{K[G]}(ρ, W_n) = dim ρ^{(c = s_n)}` (and `W_1` when `ρ^G = 0`).
  - `thm_1_2_1_generic_block_det_indep` (`T12_1`): assuming jointly algebraically independent matrix entries (`hX`), the block determinants `det(X_k)` are algebraically independent and nonzero (via diagonal specialization `diag(t_k, 1, ..., 1)`).
  - `thm_1_2_2_block_det_invariants` (`T12_2_det`, eq. (3.3)): exact block-diagonal determinant `LinearMap.det (blockDiagEnd d m X) = ∏ ρ, (X ρ).det ^ (d ρ)`.
- **Section 4 (character separation, monomial binomial ideals, parity covering, single-parity blind spots, cyclic Artin rank, normal-closure towers):**
  - `lem_4_1_character_lagrange_indep` (`L41_lag`): separation of pairwise distinct functions `χ : Fin m → G → K` via multivariate Lagrange interpolation.
  - `lem_4_1_monomial_binomial_ideal_and_trdeg` (`L41_bin`): for any algebraically independent `D : E → B` and exponents `u : ι → E → ℕ`, `relIdeal A (monProd D ∘ u) = binomialIdeal A u` and `Algebra.trdeg A (adjoin A (range M)) = expRank u`.
  - `parity_covering` (`T11_cov`, eq. (4.3)): for opposite-parity `p, q ≥ 2`, `dim ρ^{(c = s_p)} + dim ρ^{(c = s_q)} = dim ρ > 0`, so `I_p ∪ I_q = G-hat`.
  - `thm_1_1_2c_single_parity_blind_spots` (`T11_2c`): algebraic deduction that a ratio `x / y ∈ Aˣ` forces `IsAlgebraic A (x / y)` and `¬ AlgebraicIndependent A ![x, y]` (the analytic critical-value memberships `[Sie37, Kli62, Sie69]` remain outside Lean).
  - `thm_1_1_4_permChar_cyclic_rank` (`T11_4b_grp`): for any finite group `G`, `rank_ℚ {permChar H : H ≤ G} = numCyclicConjClasses G`, attained already by cyclic subgroups.
  - `cor_1_3_2_group_core` (`C13_2_grp`): normal subgroup kernel uniqueness (`GassmannEquiv H₁ H₂ ↔ H₁ = H₂` for `H₁, H₂ ◁ G`) and normal-closure-separated upper-triangular witness matrix proving `ℚ`-linear independence of `permChar ⊤, permChar (H 0), ..., permChar (H (r-1))`.
- **Section 5 (Proposition 1.4 & Worked Examples 5.1–5.4):**
  - `prop_1_4_a4_group_and_cubic_core` (`P14_grp`): concrete step-by-step normal tower `A_4 > V_4 > C_2 > ⊥` with `C_2.normalCore = ⊥`, exact Brauer–Kuroda relation `3 • permChar C_2 = 2 • permChar V_4 + permChar ⊥`, real roots `u₃ < u₂ < 0 < u₁` of `x^3 + x^2 - 2x - 1 = 0` with `u₁ u₂ u₃ = 1`, and `ZMod 2`-rank `2` of the cyclic sign vectors. (The explicit number-field realization `F_1 = ℚ(ζ_7 + ζ_7⁻¹)`, `L = F_1(√u_1, √u_2, √u_3)` and Kummer theory step remain outside Lean.)
  - `ex_5_1_totally_real` (`E51`): `WSpace ℚ G 1 p = ⊥` (even `p ≥ 2`) and `WSpace ℚ G 1 q = ⊤` (odd `q ≥ 3`).
  - `ex_5_2_s3_cubic` (`E52`): pinned concrete `S_3` representations `s3TrivRep`, `s3SgnRep`, `s3StdRep` matching `m_2 = (0,1,1)`, `m_3 = (1,0,1)`, `dim^H = (1,0,1)`.
  - `ex_5_3_perlis_gl3_f2` (`E53`): unconditional proof of Perlis's degree-7 non-conjugate Gassmann group example in `GL_3(F_2)` (`|G| = 168`, `index = 7`, `¬ SubgroupConj perlisH1 perlisH2`, `GassmannEquiv perlisH1 perlisH2`; minimality of degree `7` is not proved in Lean).
  - `ex_5_4_trivial_rep_in_Iq` (`E54`): trivial constituent coordinate `1` upgrades linear dependence to equality `λ = μ ≠ 0` and `w_F = w_K`.

### Conditional transfer theorems (12 `PROVED GIVEN` rows, explicit named hypotheses)
Every external or upstream input enters transparently as a named hypothesis; the two witnesses in `TwoZeta/Defs/Core.lean` (`ZetaFactorizationSystem.nonempty_trivial_witness`, `CarlsonData.nonempty_witness`) establish non-vacuity by inhabiting the structures only:
- `lem_2_1_conj_equiv_and_proj` (`L21_proj`): projection deductions (1)–(3) of Lemma 2.1 given `CarlsonData` (whose `h_conj` carries eq. (2.3), the first conclusion of Lemma 2.1 from motivic Betti–de Rham comparison `[Car80, DG05]`, refereed).
- `prop_2_3_joint_eigenspace_indep` (`P23`): assuming the invertible affine relation (`h_affine`) over `A = Qbar(π)`, transfers algebraic independence from `[Goe26a, Cor. 1.3]` (companion preprint, Zenodo `25141986` / `hexagon:2612.01575`, inheriting `M1, P1, R1` in Table 2).
- `lem_4_1_artin_binomial_ideal` (`L41_ideal`): Dedekind zeta function binomial ideal given Artin factorization (`Dokchitser–Dokchitser, arXiv:0709.2852 Ex. 2.6` + Artin additivity, refereed) and algebraic independence of irreducible Artin `L`-functions (`[CN19, Cor. 9]`, `arXiv:1805.07990v2`, refereed).
- `thm_1_1_1_multi_weight_ideal_trdeg_disjoint` (`T11_1`), `thm_1_1_2a_exact_ideal_and_trdeg` (`T11_2a`), `thm_1_1_2b_two_field_recognition` (`T11_2b`), `thm_1_1_3_all_weight_indep` (`T11_3`), `thm_1_1_4_zeta_galois_orbits` (`T11_4a`, taking explicit Galois-orbit character hypotheses `orb`, `hdim_avg`, `hdim_const`, `hcyc_inv`, `horthog`), `thm_1_1_4_two_val_cyclic_classes` (`T11_4b`), `cor_1_3_1_linear_indep` (`C13_1`), `cor_1_3_2_galois_and_normal_closure_towers` (`C13_2`), `prop_1_4_a4_two_val_relation` (`P14_val`): conditional transfers from supplied Theorem 1.2 + Artin data `ZetaFactorizationSystem` (scalar cancellation eq. (4.6) is **proved** from `hzetaFn_eq` and `evalAt`, never assumed).

## What is NOT formalized (4 explicit unmapped rows in `CLAIM_MAP.tsv`)
- `L21_conj`: motivic Betti–de Rham comparison proof of `z(cx) ≡ conj(z(x)) (mod (2πi)^n ℚ)` (no motivic cohomology in Mathlib).
- `S22_borel`: Beilinson–Borel–Zagier regulator comparison and functional equation (`[Bor77, BG02, Zag91]`).
- `T12_2_arith`: arithmetic-Borel identification of `det(T_n|_{W_n^H})` with `ζ_F(n)` and `Reg(F)` in eqs. (1.5)–(1.6).
- `L41_cheb`: analytic Chebotarev density and Dirichlet-series uniqueness for irreducible Artin `L`-functions on `Re(s) > 1` (covered as external prior result by refereed `[CN19, Cor. 9]`).

## Route differences from the printed proof
- **Theorem 1.1(2b) (`(iv) → (i)`):** Rather than routing through the printed transcendence-degree-to-proportionality step (TeX L986), `MainTwoValue.lean` derives a nontrivial colliding monomial pair `α ≠ β` directly from the nonzero relation ideal (`relIdeal ≠ ⊥` via `thm_1_1_2a` and `lem_4_1_artin_binomial_ideal`) and applies the trivial representation coordinate `dim 1^H = 1` to force `dim ρ^{H_F} = dim ρ^{H_K}` for all `ρ`.
- **Example 5.3 (`GL_3(F_2)` Gassmann equivalence):** Proved conceptually without brute-force enumeration using finite Fourier double-sum orthogonality on `(ZMod 2)^3` (relating fixed vectors of `g` to fixed hyperplanes of `gᵀ`) and non-conjugacy via three elementary transvections.
- **Theorem 1.1(4) (`thm_1_1_4_zeta_galois_orbits` & `thm_1_1_4_permChar_cyclic_rank`):** Uses finite-dimensional duality + strong induction on `orderOf g` (`1.1(4a)`) and quotient factorization + max-cardinality support contradiction (`1.1(4b)`).

## File map
- `TwoZeta/Defs/Core.lean` — core definitions, concrete `S_3`/`GL_3(F_2)` objects, `ZetaFactorizationSystem`, `CarlsonData`, non-vacuity witnesses
- `TwoZeta/Proofs/CarlsonAndFrobenius.lean` — `L21_proj`, `P23`, `L31_a`, `L31_b`, `L31_gen`, `S32_mult`, `T11_cov`
- `TwoZeta/Proofs/BlockDetAndIdeals.lean` — `T12_1`, `T12_2_det`, `L41_lag`, `L41_bin`, `L41_ideal`
- `TwoZeta/Proofs/MainTwoValue.lean` — `T11_1`, `T11_2a`, `T11_2b`, `T11_2c`, `T11_3`
- `TwoZeta/Proofs/SubfieldRankAndTowers.lean` — `T11_4a`, `T11_4b_grp`, `T11_4b`, `C13_1`, `C13_2_grp`, `C13_2`
- `TwoZeta/Proofs/ExamplesAndA4.lean` — `P14_grp`, `P14_val`, `E51`, `E52`, `E53`, `E54`
- `TwoZeta/Paper/Statements.lean` — all 29 mapped paper statements
- `TwoZeta.lean` — empty root aggregator module

## Verification record

Whole-tree independent verification ran on commit `9589d383d1e60cfdbc36c3c242f0b1a4d1061c14` (Lean `v4.35.0` commit `eb6cafb7290e8bd5f2937522d8d804f58f02bafc`, Mathlib `v4.35.0`, root tree `c4782ef1a351d59ba6eda7e678f3718aa9691364`, `lean/` tree `65549e4af75336f13e71091b78e94d58a489ec2c`, `comparator/` tree `ac4f731b827af84eca4c71428571d7da31d80279`); subsequent commits touch only documentation, `PROOF_STEPS.tsv`, and `.gitignore` with zero changes to any `.lean`, `.json`, `.toml`, `CLAIM_MAP.tsv`, `AUDIT.md`, or `FROZEN_STATEMENTS_SHA256SUMS` file:

- **Clean build & foundation audit (`./scripts/check.sh`):** PASS from fresh build (`2,551` jobs in build, `2,550` in audit, `53.53 s`, peak RSS `3,304,880 KiB`). All 29 mapped declarations depend solely on Lean's three standard foundations (`propext`, `Classical.choice`, `Quot.sound`); the five helper lemmas in `TwoZeta/Defs/Core.lean` use a subset of those three foundations.
- **Module kernel replay:** All 7 declaration-bearing modules replayed cleanly with `leanchecker`; root `TwoZeta` confirmed empty.
- **Six independent full-library export checker runs (`568` requested constants + dependencies = `33,100` export records, export SHA-256 `ea455816e178601d95b34d200b39152144230746779411e5f45e83c76ffaa295`):**
  - `leanchecker --from-export`: accepted (no count printed).
  - `leanchecker-paranoid --from-export`: accepted (no count printed).
  - `lean4lean --import`: accepted (`33,097` declarations).
  - bundled `nanoda`: accepted (`34,675` declarations, zero typechecking errors, one pretty-printer message `"Unable to print axioms"`).
  - `con-leche --verified`: accepted (`33,100` declarations).
  - `con-ron --verified`: accepted (`33,100` declarations).
- **Three `lake comparator` runs against `comparator/Challenge.lean` (`29` declarations, `3` permitted standard foundations; comparison dependency closure `32,805` `con-leche`/`con-ron` records, `32,802` `lean4lean` records; Challenge export SHA-256 `c98ea578a6aae6bab77669ba2a4c7a4009ce14f5536473b22330bd480d34e75b`, solution export SHA-256 `c5ae9026e219243625a551521c8659c9181eadc074df7ac93f75a9da8acfed52`):**
  1. `lake --no-cache comparator --config=comparator.json` — PASS (`Your solution is okay!`).
  2. `lake --no-cache comparator --config=comparator.json --paranoid` — PASS (`Your solution is okay!`).
  3. `lake --no-cache comparator` with standalone external `nanoda 0.4.32` — PASS (`Your solution is okay!`).

Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
