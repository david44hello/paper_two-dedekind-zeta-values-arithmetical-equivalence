/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

Exact numbered paper statements for:
  "Two Dedekind Zeta Values Recognize Arithmetical Equivalence of Number Fields" (v1.07).

Line references below cite the frozen v1.07 TeX (`paperB_106_v1.07_773d72c3.tex`, 1322 lines;
GitHub tag v1.07 `paperB_106_v1.07.tex` has 1280 lines with comment-only differences and the same
compiled PDF).

Proof bodies live under `TwoZeta/Proofs/` and are linked here.
-/

import TwoZeta.Defs.Core
import TwoZeta.Proofs.CarlsonAndFrobenius
import TwoZeta.Proofs.BlockDetAndIdeals
import TwoZeta.Proofs.MainTwoValue
import TwoZeta.Proofs.SubfieldRankAndTowers
import TwoZeta.Proofs.ExamplesAndA4

noncomputable section

namespace TwoZeta.Statements

open scoped BigOperators
open TwoZeta

/-! ### Section 2: Complex-conjugation projection and joint eigenspace independence -/

/-- **Lemma 2.1 (Projection Deductions from Conjugation Equivariance)**
(`paperB_106_v1.07_773d72c3.tex` L540–565).
Given `D : CarlsonData n E` (carrying the first conclusion `z(cx) ≡ conj(z(x)) (mod (2πi)^n ℚ)`
from motivic Betti–de Rham comparison `[Car80, DG05]`, not formalized here):
(1) `conjProj n` vanishes identically on `(2πi)^n ℚ`, and `η_n(x) := etaCoord n (z x)` defines a
    well-defined `ℚ`-linear functional `E →ₗ[ℚ] ℝ` satisfying `η_n(cx) = s_n * η_n(x)`;
(2) `η_n` vanishes identically on the opposite eigenspace `E^{(c = -s_n)}`;
(3) on the retained eigenspace `E^{(c = s_n)}`, every `x` satisfies `z(x) - conjProj n (z(x)) ∈ (2πi)^n ℚ`. -/
theorem lem_2_1_conj_equiv_and_proj
    {n : ℕ} (hn : 1 ≤ n) {E : Type*} [AddCommGroup E] [Module ℚ E]
    (D : CarlsonData n E) :
    (∀ w ∈ periodLattice n, conjProj n w = 0) ∧
    (∃ η : E →ₗ[ℚ] ℝ,
      (∀ x : E, η x = etaCoord n (D.z x)) ∧
      (∀ x : E, η (D.cAct x) = (paritySign n : ℝ) * η x) ∧
      (∀ x ∈ opEigenspace D.cAct (-(paritySign n : ℚ)), η x = 0) ∧
      (∀ x ∈ opEigenspace D.cAct (paritySign n : ℚ),
        D.z x - conjProj n (D.z x) ∈ periodLattice n)) :=
  TwoZeta.Proofs.lem_2_1_conj_equiv_and_proj_proved hn D

/-- **Proposition 2.3 (Joint Independence of Eigenspace Periods over `Qbar(π)`)**
(`paperB_106_v1.07_773d72c3.tex` L642–661).
Given `[Goe26a, Cor. 1.3]` (UNREFEREED, inheriting `M1, P1, R1` in Table 2): if the companion
Carlson periods `{z_A(i) : i ∈ ι}` are algebraically independent over `A` (`Qbar(π)`), and each
`η(i)` differs from `z_A(i)` by an invertible affine transformation over `A`
(`z_A(i) = u(i) * η(i) + v(i)` with `u(i) ∈ Aˣ`, `v(i) ∈ A`), then `{η(i) : i ∈ ι}` is
algebraically independent over `A`. -/
theorem prop_2_3_joint_eigenspace_indep
    {A B ι : Type*} [Field A] [CommRing B] [IsDomain B] [Algebra A B]
    (zA η : ι → B) (u : ι → Aˣ) (v : ι → A)
    (h_indep : AlgebraicIndependent A zA)
    (h_affine : ∀ i : ι, zA i = algebraMap A B (u i : A) * η i + algebraMap A B (v i)) :
    AlgebraicIndependent A η :=
  TwoZeta.Proofs.prop_2_3_joint_eigenspace_indep_proved zA η u v h_indep h_affine

/-! ### Section 3: Frobenius reciprocity, joint genericity, and Wedderburn block determinants -/

/-- **Lemma 3.1(1a) (Frobenius Reciprocity for `n ≥ 2`)** (`paperB_106_v1.07_773d72c3.tex` L693–713).
For any group `G`, involution `c ∈ G` (`c * c = 1`), integer `n ≥ 1`, and `K`-representation `ρ`
(char `K = 0`), evaluation at `1 ∈ G` defines a `K`-linear isomorphism
`ev_1 : Hom_{K[G]}(E, W_n) ≃ₗ[K] (E^{(c = s_n)})*`. UNCONDITIONAL. -/
theorem lem_3_1_frob_reciprocity_ge_two
    {K G E : Type*} [Field K] [CharZero K] [Group G]
    [AddCommGroup E] [Module K E]
    (c : G) (hc : c * c = 1) (n : ℕ) (ρ : Representation K G E) :
    ∃ e : EquivMap ρ (WRep K G c n) ≃ₗ[K]
        Module.Dual K (repEigenspace ρ c (paritySign n : K)),
      ∀ (Φ : EquivMap ρ (WRep K G c n)) (x : repEigenspace ρ c (paritySign n : K)),
        e Φ x = (Φ.1 x.1).1 1 :=
  TwoZeta.Proofs.lem_3_1_frob_reciprocity_ge_two_proved c hc n ρ

/-- **Lemma 3.1(1b) (Frobenius Reciprocity for weight `n = 1`)**
(`paperB_106_v1.07_773d72c3.tex` L693–713).
For any finite group `G`, involution `c ∈ G` (`c * c = 1`), and `K`-representation `ρ` with no
nonzero `G`-invariants (`fixedSubmodule ρ ⊤ = ⊥`, as holds for `E_1 = O_Lˣ ⊗ ℚ`), evaluation at
`1 ∈ G` defines a `K`-linear isomorphism `Hom_{K[G]}(E, W_1) ≃ₗ[K] (E^{(c = +1)})*`. UNCONDITIONAL. -/
theorem lem_3_1_frob_reciprocity_weight_one
    {K G E : Type*} [Field K] [CharZero K] [Group G] [Fintype G]
    [AddCommGroup E] [Module K E]
    (c : G) (hc : c * c = 1) (ρ : Representation K G E)
    (h_no_triv : fixedSubmodule ρ ⊤ = ⊥) :
    ∃ e : EquivMap ρ (W1Rep K G c) ≃ₗ[K] Module.Dual K (repEigenspace ρ c (1 : K)),
      ∀ (Φ : EquivMap ρ (W1Rep K G c)) (x : repEigenspace ρ c (1 : K)),
        e Φ x = (Φ.1 x.1).1 1 :=
  TwoZeta.Proofs.lem_3_1_frob_reciprocity_weight_one_proved c hc ρ h_no_triv

/-- **Lemma 3.1(2) (Joint Genericity under Basis Change)**
(`paperB_106_v1.07_773d72c3.tex` L701–716).
If `x : ι → B` is algebraically independent over a field `A`, and `y : ι → B` is obtained from
`x` by an invertible `A`-linear transformation `M ∈ GL_ι(A)`, then `y` is algebraically
independent over `A`. UNCONDITIONAL. -/
theorem lem_3_1_joint_genericity
    {A B ι : Type*} [Field A] [CommRing B] [IsDomain B] [Algebra A B] [Fintype ι] [DecidableEq ι]
    (x y : ι → B) (M : Matrix.GeneralLinearGroup ι A)
    (hx : AlgebraicIndependent A x)
    (hy : ∀ i : ι, y i = ∑ j : ι, algebraMap A B (M.1 i j) * x j) :
    AlgebraicIndependent A y :=
  TwoZeta.Proofs.lem_3_1_joint_genericity_proved x y M hx hy

/-- **Section 3.2 Multiplicity Formula (`dim Hom_{K[G]}(ρ, W_n ⊗ K) = m_{n,ρ}`)**
(`paperB_106_v1.07_773d72c3.tex` L725).
For any finite-dimensional `K`-representation `ρ` (char `K = 0`), `dim Hom_{K[G]}(ρ, W_n) =
dim ρ^{(c = s_n)}` (and similarly for `W_1` when `ρ^G = ⊥`). UNCONDITIONAL. -/
theorem wedderburn_mult_eq_eigenspace_dim
    {K G V : Type*} [Field K] [CharZero K] [Group G] [Fintype G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (c : G) (hc : c * c = 1) (n : ℕ) (ρ : Representation K G V) :
    Module.finrank K (EquivMap ρ (WRep K G c n)) =
      Module.finrank K (repEigenspace ρ c (paritySign n : K)) ∧
    (fixedSubmodule ρ ⊤ = ⊥ →
      Module.finrank K (EquivMap ρ (W1Rep K G c)) =
        Module.finrank K (repEigenspace ρ c (1 : K))) :=
  TwoZeta.Proofs.wedderburn_mult_eq_eigenspace_dim_proved c hc n ρ

/-- **Theorem 1.2(1) (Joint Algebraic Independence of Generic Block Determinants)**
(`paperB_106_v1.07_773d72c3.tex` L420–424, L880–881).
For any family of square matrices `X k ∈ Mat_{m k}(B)` with `m k ≥ 1` whose entries across all
blocks are jointly algebraically independent over a field `A`, the determinants `det (X k)` are
algebraically independent over `A`, and in particular every `det (X k) ≠ 0`.
Proved by diagonal specialization `X k ↦ diag(t_k, 1, ..., 1)`. UNCONDITIONAL. -/
theorem thm_1_2_1_generic_block_det_indep
    {A B κ : Type*} [Field A] [CommRing B] [IsDomain B] [Algebra A B]
    (m : κ → ℕ) (hm : ∀ k : κ, 0 < m k)
    (X : (k : κ) → Matrix (Fin (m k)) (Fin (m k)) B)
    (hX : AlgebraicIndependent A
      (fun p : (k : κ) × Fin (m k) × Fin (m k) => X p.1 p.2.1 p.2.2)) :
    AlgebraicIndependent A (fun k : κ => (X k).det) ∧ (∀ k : κ, (X k).det ≠ 0) :=
  TwoZeta.Proofs.thm_1_2_1_generic_block_det_indep_proved m hm X hX

/-- **Theorem 1.2(2) — Core Wedderburn Block-Determinant Formula** (`eq:det-invariants`,
`paperB_106_v1.07_773d72c3.tex` L884–895).
On the finite direct sum `⨁_{ρ ∈ I} (Fin (d ρ) × Fin (m ρ) → B)` (modeling
`⨁_{ρ ∈ I_n} ρ^H ⊗ M_{n,ρ}`), the block-diagonal linear endomorphism `blockDiagEnd d m X`
acting as `id_{ρ^H} ⊗ X_ρ` has determinant `∏ ρ : I, (X ρ).det ^ (d ρ)`. UNCONDITIONAL. -/
theorem thm_1_2_2_block_det_invariants
    {B I : Type*} [CommRing B] [Fintype I] [DecidableEq I]
    (d m : I → ℕ) (X : (ρ : I) → Matrix (Fin (m ρ)) (Fin (m ρ)) B) :
    LinearMap.det (blockDiagEnd d m X) = ∏ ρ : I, (X ρ).det ^ (d ρ) :=
  TwoZeta.Proofs.thm_1_2_2_block_det_invariants_proved d m X

/-! ### Section 4: Lemma 4.1 (Artin L-function binomial ideal) and Theorem 1.1 -/

/-- **Lemma 4.1 — Algebraic Core A (Character Separation via Lagrange Interpolation)**
(`paperB_106_v1.07_773d72c3.tex` L923).
If `χ : Fin m → G → K` are pairwise distinct functions on a finite set `G` into a field `K` and
`∑ i, κ i * ∏ k : Fin a, χ i (g k) = 0` for all `a : ℕ` and all tuples `g : Fin a → G`, then
`∀ i, κ i = 0`. UNCONDITIONAL. -/
theorem lem_4_1_character_lagrange_indep
    {K G : Type*} [Field K] [Fintype G] [DecidableEq G]
    {m : ℕ} (χ : Fin m → G → K) (hχ : Function.Injective χ)
    (κ : Fin m → K)
    (h_vanish : ∀ (a : ℕ) (g : Fin a → G), ∑ i : Fin m, κ i * ∏ k : Fin a, χ i (g k) = 0) :
    ∀ i : Fin m, κ i = 0 :=
  TwoZeta.Proofs.lem_4_1_character_lagrange_indep_proved χ hχ κ h_vanish

/-- **Lemma 4.1 & Theorem 1.1(1) — Algebraic Core B (Binomial Relation Ideal and
Transcendence Degree of Monomials)** (`paperB_106_v1.07_773d72c3.tex` L930, L936).
For any field extension `A → B`, any algebraically independent family `D : E → B` over `A`
(`[Fintype E]`), and any finite family of monomials `M j = ∏ e, D e ^ (u j e)` (`[Fintype ι]`):
(1) the polynomial relation ideal `relIdeal A M` equals `binomialIdeal A u`;
(2) `Algebra.trdeg A (IntermediateField.adjoin A (Set.range M)) = (expRank u : Cardinal)`.
UNCONDITIONAL. -/
theorem lem_4_1_monomial_binomial_ideal_and_trdeg
    {A B ι E : Type*} [Field A] [Field B] [Algebra A B]
    [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
    (D : E → B) (hD : AlgebraicIndependent A D) (u : ι → E → ℕ) :
    relIdeal A (fun j : ι => monProd D (u j)) = binomialIdeal A u ∧
    Algebra.trdeg A (IntermediateField.adjoin A (Set.range (fun j : ι => monProd D (u j)))) =
      (expRank u : Cardinal) :=
  TwoZeta.Proofs.lem_4_1_monomial_binomial_ideal_and_trdeg_proved D hD u

/-- **Lemma 4.1 (Binomial Relation Ideal of Dedekind Zeta Functions)**
(`paperB_106_v1.07_773d72c3.tex` L911–931).
Given Artin factorization `ζ_{F_j}(s) = ∏_{ρ ∈ G-hat} L(ρ, s)^{dim ρ^{H_j}}` and algebraic
independence of `{L(ρ, s)}` (refereed `[CN19, Cor. 9]`), the polynomial relation ideal
`I_A(ζ_{F_1}(s), ..., ζ_{F_r}(s))` is generated by the binomials `Y^α - Y^β` with
`∏ ζ_{F_j}(s)^{α_j} = ∏ ζ_{F_j}(s)^{β_j}`. -/
theorem lem_4_1_artin_binomial_ideal
    {A B G ι : Type*} [Field A] [Field B] [Algebra A B] [Group G] [Fintype G]
    [Fintype ι] [DecidableEq ι]
    (S : ZetaFactorizationSystem A B G) (H : ι → Subgroup G) :
    relIdeal A (fun j : ι => S.zetaFn (H j)) =
      Ideal.span
        { p : MvPolynomial ι A |
          ∃ α β : ι →₀ ℕ,
            (∏ j : ι, S.zetaFn (H j) ^ α j = ∏ j : ι, S.zetaFn (H j) ^ β j) ∧
            p = MvPolynomial.monomial α (1 : A) - MvPolynomial.monomial β (1 : A) } :=
  TwoZeta.Proofs.lem_4_1_artin_binomial_ideal_proved S H

/-- **Theorem 1.1(2) — Parity Covering Property (`I_p ∪ I_q = G-hat`)** (`eq:covering`,
`paperB_106_v1.07_773d72c3.tex` L949–957).
For any nonzero finite-dimensional `K`-representation `ρ` (char `K = 0`) with involution `c`
(`c * c = 1`) and any opposite-parity integers `p, q ≥ 2`,
`dim ρ^{(c = s_p)} + dim ρ^{(c = s_q)} = dim ρ > 0`, so at least one of `m_{p,ρ}, m_{q,ρ}` is
strictly positive. UNCONDITIONAL. -/
theorem parity_covering
    {K G V : Type*} [Field K] [CharZero K] [Group G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    (ρ : Representation K G V) (c : G) (hc : c * c = 1)
    {p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hp : Even p) (hq : Odd q) :
    Module.finrank K (repEigenspace ρ c (paritySign p : K)) +
      Module.finrank K (repEigenspace ρ c (paritySign q : K)) = Module.finrank K V ∧
    (0 < Module.finrank K (repEigenspace ρ c (paritySign p : K)) ∨
      0 < Module.finrank K (repEigenspace ρ c (paritySign q : K))) :=
  TwoZeta.Proofs.parity_covering_proved ρ c hc hp2 hq2 hp hq

/-- **Theorem 1.1(1) (Multi-Weight Transcendence Degree, Scaled Binomial Ideal, and Linear
Disjointness of Weight-1 Regulators)** (`paperB_106_v1.07_773d72c3.tex` L346–359, L934–939).
Conditional on supplied Theorem 1.2 factorization data `S : ZetaFactorizationSystem A B G`:
for any finite set of pairs `P : Finset (Fin r × ℕ)` with weights `≥ 2` and weight support
`S_wt = P.image Prod.snd`:
(a) `trdeg_A A({ζ_{F_j}(n) : (j,n) ∈ P}) = ∑_{n ∈ S_wt} rank_ℚ {(dim ρ^{H_j})_{ρ ∈ I_n} : (j,n) ∈ P}`;
(b) `relIdeal A (fun x : P => ζ_{F_{x.1}}(x.2))` equals the scaled binomial ideal generated by
    `∏ (a_{F_j,n}^{-1} Y_{j,n})^{α_{j,n}} - ∏ (a_{F_j,n}^{-1} Y_{j,n})^{β_{j,n}}` over collisions;
(c) the field `IntermediateField.adjoin A (Set.range (fun j => Reg(F_j)))` is
    `IntermediateField.LinearDisjoint` over `A` from
    `IntermediateField.adjoin A {ζ_{F_j}(n) | j : Fin r, n ≥ 2}`, with weight-1 transcendence
    degree equal to `rank_ℚ {(dim ρ^{H_j})_{ρ ∈ I_1} : j : Fin r}`. -/
theorem thm_1_1_1_multi_weight_ideal_trdeg_disjoint
    {A B G : Type*} [Field A] [Field B] [Algebra A B] [Group G] [Fintype G]
    (S : ZetaFactorizationSystem A B G)
    {r : ℕ} (H : Fin r → Subgroup G)
    (P : Finset (Fin r × ℕ)) (hP : ∀ x ∈ P, 2 ≤ x.2) :
    let S_wt : Finset ℕ := P.image Prod.snd
    (Algebra.trdeg A (IntermediateField.adjoin A
        (Set.range (fun x : P => S.zetaVal (H x.1.1) x.1.2))) =
      ((∑ n ∈ S_wt,
        Module.finrank ℚ (Submodule.span ℚ
          (Set.range (fun x : { x : P // x.1.2 = n } =>
            fun ρ : { ρ : S.Irrep // 0 < S.mult n ρ } =>
              (S.dimFixed (H x.1.1.1) ρ.1 : ℚ))))) : Cardinal)) ∧
    (relIdeal A (fun x : P => S.zetaVal (H x.1.1) x.1.2) =
      scaledBinomialIdeal A
        (fun x : P => S.aVal (H x.1.1) x.1.2)
        (fun x : P => fun e : (n : S_wt) × { ρ : S.Irrep // 0 < S.mult n.1 ρ } =>
          if x.1.2 = e.1.1 then S.dimFixed (H x.1.1) e.2.1 else 0)) ∧
    ((IntermediateField.adjoin A (Set.range (fun j : Fin r => S.regVal (H j)))).LinearDisjoint
      (IntermediateField.adjoin A
        { z : B | ∃ (j : Fin r) (n : ℕ), 2 ≤ n ∧ z = S.zetaVal (H j) n })) ∧
    (Algebra.trdeg A (IntermediateField.adjoin A (Set.range (fun j : Fin r => S.regVal (H j)))) =
      (expRank (fun j : Fin r => fun ρ : { ρ : S.Irrep // 0 < S.mult 1 ρ } =>
        S.dimFixed (H j) ρ.1) : Cardinal)) :=
  TwoZeta.Proofs.thm_1_1_1_multi_weight_ideal_trdeg_disjoint_proved S H P hP

/-- **Theorem 1.1(2a) (Exact Two-Value Relation Ideal, Scalar Cancellation, and Transcendence
Degree)** (`eq:ideal-equality`, `eq:two-val-trdeg`, `eq:scalar-cancel`;
`paperB_106_v1.07_773d72c3.tex` L369–384, L940–984).
Conditional on supplied Theorem 1.2 + Artin data `S : ZetaFactorizationSystem A B G`:
for opposite-parity `p, q ≥ 2` (`p` even, `q` odd) and any finite family `H : Fin r → Subgroup G`:
(a) exact scalar cancellation on every collision class (PROVED from `S.hzetaFn_eq` + `S.hevalAt`);
(b) exact equality of polynomial relation ideals
    `relIdeal A (fun j => Z_{p,q}(F_j)) = relIdeal A (fun j => ζ_{F_j}(s))`;
(c) `trdeg_A A(Z_{p,q}(F_1), ..., Z_{p,q}(F_r)) = rank_ℚ {permChar (H j) : j : Fin r}`. -/
theorem thm_1_1_2a_exact_ideal_and_trdeg
    {A B G : Type*} [Field A] [Field B] [Algebra A B] [Group G] [Fintype G]
    (S : ZetaFactorizationSystem A B G)
    {p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hp : Even p) (hq : Odd q)
    {r : ℕ} (H : Fin r → Subgroup G) :
    (∀ α β : Fin r → ℕ,
      (∀ e, ∑ j : Fin r, α j * S.twoValExp p q (H j) e =
            ∑ j : Fin r, β j * S.twoValExp p q (H j) e) →
      ∏ j : Fin r, ((S.aVal (H j) p * S.aVal (H j) q : Aˣ) : A) ^ α j =
      ∏ j : Fin r, ((S.aVal (H j) p * S.aVal (H j) q : Aˣ) : A) ^ β j) ∧
    (relIdeal A (fun j : Fin r => S.twoVal p q (H j)) =
      relIdeal A (fun j : Fin r => S.zetaFn (H j))) ∧
    (Algebra.trdeg A (IntermediateField.adjoin A (Set.range (fun j : Fin r => S.twoVal p q (H j)))) =
      (Module.finrank ℚ (Submodule.span ℚ (Set.range (fun j : Fin r => permChar (H j)))) : Cardinal)) :=
  TwoZeta.Proofs.thm_1_1_2a_exact_ideal_and_trdeg_proved S hp2 hq2 hp hq H

/-- **Theorem 1.1(2b) (Sharp Two-Field Recognition Criterion)**
(`paperB_106_v1.07_773d72c3.tex` L385–391, L986).
For opposite-parity `p, q ≥ 2` and any two subgroups `H_F, H_K ≤ G`, the four conditions are
equivalent:
(i) `GassmannEquiv H_F H_K` (arithmetical equivalence);
(ii) `Z_{p,q}(F) = Z_{p,q}(K)`;
(iii) `IsAlgebraic A (Z_{p,q}(F) / Z_{p,q}(K))`;
(iv) `¬ AlgebraicIndependent A ![Z_{p,q}(F), Z_{p,q}(K)]`. -/
theorem thm_1_1_2b_two_field_recognition
    {A B G : Type*} [Field A] [Field B] [Algebra A B] [Group G] [Fintype G]
    (S : ZetaFactorizationSystem A B G)
    {p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hp : Even p) (hq : Odd q)
    (HF HK : Subgroup G) :
    (GassmannEquiv HF HK ↔ S.twoVal p q HF = S.twoVal p q HK) ∧
    (S.twoVal p q HF = S.twoVal p q HK ↔
      IsAlgebraic A (S.twoVal p q HF / S.twoVal p q HK)) ∧
    (IsAlgebraic A (S.twoVal p q HF / S.twoVal p q HK) ↔
      ¬ AlgebraicIndependent A ![S.twoVal p q HF, S.twoVal p q HK]) :=
  TwoZeta.Proofs.thm_1_1_2b_two_field_recognition_proved S hp2 hq2 hp hq HF HK

/-- **Theorem 1.1(2c) (Necessity of Both Parities / Single-Parity Blind Spots)**
(`paperB_106_v1.07_773d72c3.tex` L392, L988).
Whenever two nonzero values `x, y ∈ B` have ratio `x / y ∈ Aˣ` (as holds for totally real `F ≠ ℚ`
at even `2k` by Siegel–Klingen `[Sie37, Kli62, Sie69]` and for imaginary quadratic `F` at odd
`2k+1` by critical `L`-values), `x / y` is algebraic over `A` and `![x, y]` is algebraically
dependent over `A`. UNCONDITIONAL algebraic deduction from the critical-value ratio membership. -/
theorem thm_1_1_2c_single_parity_blind_spots
    {A B : Type*} [Field A] [Field B] [Algebra A B]
    {x y : B} (hy : y ≠ 0) (c : Aˣ)
    (hratio : x / y = algebraMap A B (c : A)) :
    IsAlgebraic A (x / y) ∧ ¬ AlgebraicIndependent A ![x, y] :=
  TwoZeta.Proofs.thm_1_1_2c_single_parity_blind_spots_proved hy c hratio

/-- **Theorem 1.1(3) (All-Weight Algebraic Independence per Number Field)**
(`paperB_106_v1.07_773d72c3.tex` L395–404, L991).
Given `K₀ ⊂ A ⊂ B` where `A = K₀(π)` with `π` transcendental over `K₀` (modeling `K₀ = Qbar`,
`A = Qbar(π)`, `B = ℂ`), for any subgroup `H ≤ G` and any finite `S_wt ⊆ {n ≥ 2 | d_n(F) > 0}`,
`{π} ∪ {ζ_F(n) : n ∈ S_wt}` is algebraically independent over `K₀`; and if `r_1 + r_2 > 1`
(i.e. `∃ ρ ∈ I_1, dim ρ^H > 0`), then `{π, Reg(F)} ∪ {ζ_F(n) : n ∈ S_wt}` is algebraically
independent over `K₀`. -/
theorem thm_1_1_3_all_weight_indep
    {K₀ B G : Type*} [Field K₀] [Field B] [Algebra K₀ B] [Group G] [Fintype G]
    (piVal : B) (hpi : Transcendental K₀ piVal)
    (S : ZetaFactorizationSystem (IntermediateField.adjoin K₀ ({piVal} : Set B)) B G)
    (H : Subgroup G) (S_wt : Finset ℕ)
    (hS_ge2 : ∀ n ∈ S_wt, 2 ≤ n)
    (hS_pos : ∀ n ∈ S_wt, ∃ ρ : { ρ : S.Irrep // 0 < S.mult n ρ }, 0 < S.dimFixed H ρ.1) :
    AlgebraicIndependent K₀
      (Sum.elim (fun _ : Unit => piVal) (fun n : S_wt => S.zetaVal H n.1)) ∧
    ((∃ ρ : { ρ : S.Irrep // 0 < S.mult 1 ρ }, 0 < S.dimFixed H ρ.1) →
      AlgebraicIndependent K₀
        (Sum.elim (fun b : Bool => if b then piVal else S.regVal H)
          (fun n : S_wt => S.zetaVal H n.1))) :=
  TwoZeta.Proofs.thm_1_1_3_all_weight_indep_proved piVal hpi S H S_wt hS_ge2 hS_pos

/-- **Theorem 1.1(4), Bullet 1 (All-Subfields Rank Formula for `ζ_{L^H}(n)` via Galois Orbits)**
(`paperB_106_v1.07_773d72c3.tex` L406–408, L994).
For a fixed weight `n ≥ 2` and partition of `I_n` into `Gal(Qbar/ℚ)`-orbits `Orb`, given:
- rational-character average formula `dim ρ^H = |H|⁻¹ ∑_{h ∈ H} χ_ρ(h)`,
- constancy of `dim ρ^H` on each orbit `o ∈ Orb`,
- cyclotomic invariance of each orbit-sum character `ψ_o(g^k) = ψ_o(g)` for `gcd(k, ord(g)) = 1`,
- `ℚ`-linear independence of the distinct orbit-sum characters `ψ_o` (orthogonality),
we prove that the `ℚ`-rank of `{(dim ρ^H)_{ρ ∈ I_n} : H ≤ G}` equals `|Orb|`, is attained already
by cyclic subgroups `H ≤ G`, and hence `trdeg_A A({ζ_{L^H}(n) : H ≤ G}) = |Orb|` (and equals the
cyclic-subgroup transcendence degree). -/
theorem thm_1_1_4_zeta_galois_orbits
    {A B G Orb : Type*} [Field A] [Field B] [Algebra A B]
    [Group G] [Fintype G] [DecidableEq G] [Fintype Orb] [DecidableEq Orb]
    (S : ZetaFactorizationSystem A B G)
    (n : ℕ) (hn : 2 ≤ n)
    (orb : { ρ : S.Irrep // 0 < S.mult n ρ } → Orb)
    (horb_surj : Function.Surjective orb)
    (χ : S.Irrep → G → ℂ)
    (hdim_avg : ∀ (H : Subgroup G) [Fintype H] (ρ : S.Irrep),
      (S.dimFixed H ρ : ℂ) = ((Fintype.card H : ℂ)⁻¹) * ∑ h : H, χ ρ h.1)
    (hdim_const : ∀ (H : Subgroup G) (ρ₁ ρ₂ : { ρ : S.Irrep // 0 < S.mult n ρ }),
      orb ρ₁ = orb ρ₂ → S.dimFixed H ρ₁.1 = S.dimFixed H ρ₂.1)
    (hcyc_inv : ∀ (o : Orb) (g : G) (k : ℕ), Nat.Coprime k (orderOf g) →
      (∑ ρ ∈ Finset.univ.filter (fun ρ : { ρ : S.Irrep // 0 < S.mult n ρ } => orb ρ = o),
        χ ρ.1 (g ^ k)) =
      (∑ ρ ∈ Finset.univ.filter (fun ρ : { ρ : S.Irrep // 0 < S.mult n ρ } => orb ρ = o),
        χ ρ.1 g))
    (horthog : ∀ (lam : Orb → ℚ),
      (∀ g : G,
        ∑ o : Orb, (lam o : ℂ) *
          (∑ ρ ∈ Finset.univ.filter (fun ρ : { ρ : S.Irrep // 0 < S.mult n ρ } => orb ρ = o),
            χ ρ.1 g) = 0) →
      ∀ o : Orb, lam o = 0) :
    expRank (fun H : Subgroup G =>
        fun ρ : { ρ : S.Irrep // 0 < S.mult n ρ } => S.dimFixed H ρ.1) = Fintype.card Orb ∧
    expRank (fun H : { H : Subgroup G // IsCyclic H } =>
        fun ρ : { ρ : S.Irrep // 0 < S.mult n ρ } => S.dimFixed H.1 ρ.1) = Fintype.card Orb ∧
    Algebra.trdeg A (IntermediateField.adjoin A
        (Set.range (fun H : Subgroup G => S.zetaVal H n))) = (Fintype.card Orb : Cardinal) ∧
    Algebra.trdeg A (IntermediateField.adjoin A
        (Set.range (fun H : { H : Subgroup G // IsCyclic H } => S.zetaVal H.1 n))) =
      (Fintype.card Orb : Cardinal) :=
  TwoZeta.Proofs.SubfieldRankAndTowers.thm_1_1_4_zeta_galois_orbits
    S n hn orb horb_surj χ hdim_avg hdim_const hcyc_inv horthog

/-- **Theorem 1.1(4), Bullet 2 — Pure Finite-Group Artin Rank Theorem**
(`paperB_106_v1.07_773d72c3.tex` L409, L996).
For ANY finite group `G`, the `ℚ`-rank of `{permChar H : H ≤ G}` equals the number of conjugacy
classes of cyclic subgroups of `G`, and is attained already by cyclic subgroups `H ≤ G`.
UNCONDITIONAL. -/
theorem thm_1_1_4_permChar_cyclic_rank
    (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Module.finrank ℚ (Submodule.span ℚ (Set.range (fun H : Subgroup G => permChar H))) =
      numCyclicConjClasses G ∧
    Module.finrank ℚ
        (Submodule.span ℚ (Set.range (fun H : { H : Subgroup G // IsCyclic H } => permChar H.1))) =
      numCyclicConjClasses G :=
  TwoZeta.Proofs.SubfieldRankAndTowers.thm_1_1_4_permChar_cyclic_rank G

/-- **Theorem 1.1(4), Bullet 2 (All-Subfields Rank Formula for `Z_{p,q}(L^H)`)**
(`paperB_106_v1.07_773d72c3.tex` L409, L996).
For opposite-parity `p, q ≥ 2`, `trdeg_A A({Z_{p,q}(L^H) : H ≤ G}) = numCyclicConjClasses G`,
attained already by cyclic subgroups `H ≤ G`. -/
theorem thm_1_1_4_two_val_cyclic_classes
    {A B G : Type*} [Field A] [Field B] [Algebra A B] [Group G] [Fintype G] [DecidableEq G]
    (S : ZetaFactorizationSystem A B G)
    {p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hp : Even p) (hq : Odd q) :
    Algebra.trdeg A (IntermediateField.adjoin A
        (Set.range (fun H : Subgroup G => S.twoVal p q H))) =
      (numCyclicConjClasses G : Cardinal) ∧
    Algebra.trdeg A (IntermediateField.adjoin A
        (Set.range (fun H : { H : Subgroup G // IsCyclic H } => S.twoVal p q H.1))) =
      (numCyclicConjClasses G : Cardinal) :=
  TwoZeta.Proofs.SubfieldRankAndTowers.thm_1_1_4_two_val_cyclic_classes S hp2 hq2 hp hq

/-! ### Section 4 / Introduction: Corollary 1.3 (Linear Independence & Normal-Closure Towers) -/

/-- **Corollary 1.3(1) (Linear Independence over `Qbar(π)`)**
(`paperB_106_v1.07_773d72c3.tex` L449–453, L1000).
For opposite-parity `p, q ≥ 2` and pairwise non-arithmetically-equivalent `H_1, ..., H_r ≤ G`,
`{1, Z_{p,q}(F_1), ..., Z_{p,q}(F_r)}` is `A`-linearly independent. Moreover, in the totally real
case where `S.mult 2 ρ = 0` for all `ρ` (so `ζ_{F_j}(2) ∈ Aˣ`), `{1, ζ_{F_1}(q), ..., ζ_{F_r}(q)}`
is `A`-linearly independent for every odd `q ≥ 3`. -/
theorem cor_1_3_1_linear_indep
    {A B G : Type*} [Field A] [Field B] [Algebra A B] [Group G] [Fintype G]
    (S : ZetaFactorizationSystem A B G)
    {p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hp : Even p) (hq : Odd q)
    {r : ℕ} (H : Fin r → Subgroup G)
    (h_distinct : ∀ i j : Fin r, i ≠ j → ¬ GassmannEquiv (H i) (H j)) :
    LinearIndependent A
      (Option.elim' (1 : B) (fun j : Fin r => S.twoVal p q (H j))) ∧
    ((∀ ρ : S.Irrep, S.mult 2 ρ = 0) →
      LinearIndependent A
        (Option.elim' (1 : B) (fun j : Fin r => S.zetaVal (H j) q))) :=
  TwoZeta.Proofs.SubfieldRankAndTowers.cor_1_3_1_linear_indep S hp2 hq2 hp hq H h_distinct

/-- **Corollary 1.3(2) — Pure Finite-Group Core (Galois Kernel Uniqueness & Normal-Closure-Separated
Upper-Triangular Witness Matrix)** (`paperB_106_v1.07_773d72c3.tex` L454–458, L1003–1005).
(a) For normal subgroups `H₁, H₂ ◁ G`, `GassmannEquiv H₁ H₂ ↔ H₁ = H₂`.
(b) For any `H : Fin r → Subgroup G` with `H₀ := ⊤` (`ℚ`) such that for every `j : Fin r`,
    `(⨅ i : Fin j.1, (H ⟨i.1, lt_trans i.2 j.2⟩).normalCore) ≰ H j` (at `j = 0`, `⊤ ≰ H 0`, i.e.
    `H 0 ≠ ⊤`), the `r + 1` permutation characters `permChar ⊤, permChar (H 0), ..., permChar (H (r-1))`
    are `ℚ`-linearly independent. UNCONDITIONAL. -/
theorem cor_1_3_2_group_core
    {G : Type*} [Group G] [Fintype G] :
    (∀ (H₁ H₂ : Subgroup G) [H₁.Normal] [H₂.Normal], GassmannEquiv H₁ H₂ ↔ H₁ = H₂) ∧
    (∀ {r : ℕ} (H : Fin r → Subgroup G),
      (∀ j : Fin r, ¬ ((⨅ (i : Fin j.1), (H ⟨i.1, lt_trans i.2 j.2⟩).normalCore) ≤ H j)) →
      LinearIndependent ℚ (Option.elim' (permChar (⊤ : Subgroup G)) (fun j : Fin r => permChar (H j)))) :=
  TwoZeta.Proofs.SubfieldRankAndTowers.cor_1_3_2_group_core

/-- **Corollary 1.3(2) (Galois Fields and Normal-Closure-Separated Families)**
(`paperB_106_v1.07_773d72c3.tex` L454–458, L1003–1005).
(a) For normal subgroups `HF, HK ◁ G` (Galois fields `F, K / ℚ`), `Z_{p,q}(F)` and `Z_{p,q}(K)`
    are algebraically independent over `A` iff `HF ≠ HK`.
(b) For any normal-closure-separated family `H : Fin r → Subgroup G`, the `r + 1` values
    `Z_{p,q}(ℚ), Z_{p,q}(F_1), ..., Z_{p,q}(F_r)` are algebraically independent over `A`. -/
theorem cor_1_3_2_galois_and_normal_closure_towers
    {A B G : Type*} [Field A] [Field B] [Algebra A B] [Group G] [Fintype G]
    (S : ZetaFactorizationSystem A B G)
    {p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hp : Even p) (hq : Odd q) :
    (∀ (HF HK : Subgroup G) [HF.Normal] [HK.Normal],
      AlgebraicIndependent A ![S.twoVal p q HF, S.twoVal p q HK] ↔ HF ≠ HK) ∧
    (∀ {r : ℕ} (H : Fin r → Subgroup G),
      (∀ j : Fin r, ¬ ((⨅ (i : Fin j.1), (H ⟨i.1, lt_trans i.2 j.2⟩).normalCore) ≤ H j)) →
      AlgebraicIndependent A
        (Option.elim' (S.twoVal p q ⊤) (fun j : Fin r => S.twoVal p q (H j)))) :=
  TwoZeta.Proofs.SubfieldRankAndTowers.cor_1_3_2_galois_and_normal_closure_towers S hp2 hq2 hp hq

/-! ### Section 5: Proposition 1.4 (A_4 Counterexample) and Worked Examples 5.1–5.4 -/

/-- **Proposition 1.4 — Group-Theoretic & Sign-Rank Core (`A_4` Step-by-Step Normal Tower)**
(`paperB_106_v1.07_773d72c3.tex` L464–472, L1116–1130).
In `G = A_4 = alternatingGroup (Fin 4)`:
(a) There exist subgroups `V4, C2 : Subgroup G` forming a strictly descending step-by-step normal
    chain `⊤ > V4 > C2 > ⊥` (`|V4| = 4`, `|C2| = 2`, `V4.Normal`, `C2` normal in `V4`,
    `C2.normalCore = ⊥` so `C2` is NOT normal in `A_4`) satisfying the exact Brauer–Kuroda relation
    `3 • permChar C2 = 2 • permChar V4 + permChar ⊥` (with values `3, 6, 12` at `1`, values
    `3, 2, 0` on the `3` involutions of `V4 \ {1}`, and `0, 0, 0` on all `3`-cycles).
(b) The cubic polynomial `X^3 + X^2 - 2X - 1 ∈ ℝ[X]` has three distinct real roots
    `u₁ > 0 > u₂ > u₃` with `u₁ * u₂ * u₃ = 1`, and the cyclic sign vectors
    `(0,1,1), (1,0,1), (1,1,0) ∈ (ZMod 2)^3` span a `2`-dimensional `ZMod 2`-subspace.
UNCONDITIONAL. -/
theorem prop_1_4_a4_group_and_cubic_core :
    (∃ (V4 C2 : Subgroup (alternatingGroup (Fin 4))),
      C2 < V4 ∧ V4 < ⊤ ∧ ⊥ < C2 ∧
      Nat.card V4 = 4 ∧ Nat.card C2 = 2 ∧
      V4.Normal ∧
      (∀ v ∈ V4, ∀ x ∈ C2, v * x * v⁻¹ ∈ C2) ∧
      C2.normalCore = ⊥ ∧
      (3 : ℚ) • permChar C2 = (2 : ℚ) • permChar V4 + permChar (⊥ : Subgroup (alternatingGroup (Fin 4))) ∧
      (permChar V4 1 = 3 ∧ permChar C2 1 = 6 ∧
        permChar (⊥ : Subgroup (alternatingGroup (Fin 4))) 1 = 12) ∧
      (∀ g ∈ V4, g ≠ 1 →
        permChar V4 g = 3 ∧ permChar C2 g = 2 ∧
          permChar (⊥ : Subgroup (alternatingGroup (Fin 4))) g = 0) ∧
      (∀ g : alternatingGroup (Fin 4), g ∉ V4 →
        permChar V4 g = 0 ∧ permChar C2 g = 0 ∧
          permChar (⊥ : Subgroup (alternatingGroup (Fin 4))) g = 0)) ∧
    (∃ u₁ u₂ u₃ : ℝ,
      u₃ < u₂ ∧ u₂ < 0 ∧ 0 < u₁ ∧
      (∀ u ∈ ({u₁, u₂, u₃} : Set ℝ), u ^ 3 + u ^ 2 - 2 * u - 1 = 0) ∧
      u₁ * u₂ * u₃ = 1) ∧
    (Module.finrank (ZMod 2)
      (Submodule.span (ZMod 2)
        ({![(0 : ZMod 2), 1, 1], ![1, 0, 1], ![1, 1, 0]} : Set (Fin 3 → ZMod 2))) = 2) :=
  TwoZeta.Proofs.ExamplesAndA4.prop_1_4_a4_group_and_cubic_core

/-- **Proposition 1.4 — Exact Two-Value Relation Along the `A_4` Tower** (`eq:a4-relation`,
`paperB_106_v1.07_773d72c3.tex` L469, L1129).
In any `ZetaFactorizationSystem` over `G = A_4`, the subgroups `V4, C2, ⊥` satisfy
`Z_{p,q}(L^{C2})^3 = Z_{p,q}(L^{V4})^2 * Z_{p,q}(L)` for EVERY pair of integers `p, q ≥ 2`
(including same-parity pairs). -/
theorem prop_1_4_a4_two_val_relation
    {A B : Type*} [Field A] [Field B] [Algebra A B]
    (S : ZetaFactorizationSystem A B (alternatingGroup (Fin 4)))
    (V4 C2 : Subgroup (alternatingGroup (Fin 4)))
    (hrel : (3 : ℚ) • permChar C2 =
      (2 : ℚ) • permChar V4 + permChar (⊥ : Subgroup (alternatingGroup (Fin 4))))
    {p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) :
    S.twoVal p q C2 ^ 3 = S.twoVal p q V4 ^ 2 * S.twoVal p q ⊥ :=
  TwoZeta.Proofs.ExamplesAndA4.prop_1_4_a4_two_val_relation S V4 C2 hrel hp2 hq2

/-- **Example 5.1 (Totally Real Fields, `c = 1`)** (`paperB_106_v1.07_773d72c3.tex` L1132–1134).
When `c = 1`, for every even `p ≥ 2` we have `WSpace ℚ G 1 p = ⊥`, and for every odd `q ≥ 3`
we have `WSpace ℚ G 1 q = ⊤`. UNCONDITIONAL. -/
theorem ex_5_1_totally_real
    {G : Type*} [Group G] {p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hp : Even p) (hq : Odd q) :
    WSpace ℚ G 1 p = ⊥ ∧ WSpace ℚ G 1 q = ⊤ :=
  TwoZeta.Proofs.ExamplesAndA4.ex_5_1_totally_real hp2 hq2 hp hq

/-- **Example 5.2 (Mixed-Signature Non-Galois Cubic `S_3`, `H = ⟨(1 2)⟩`)**
(`paperB_106_v1.07_773d72c3.tex` L1136–1144).
For `G = Equiv.Perm (Fin 3)` with `c = Equiv.swap 1 2` and `H = Subgroup.zpowers c`, the concrete
irreducible representations `s3TrivRep`, `s3SgnRep`, `s3StdRep` have:
- even-weight multiplicities `m_2 = (0, 1, 1)`
- odd-weight multiplicities `m_3 = (1, 0, 1)`
- `H`-invariant dimensions `(1, 0, 1)`
- matching `d_2 = ∑ m_2 * dim^H = 1` and `d_3 = ∑ m_3 * dim^H = 2`. UNCONDITIONAL. -/
theorem ex_5_2_s3_cubic :
    let c : Equiv.Perm (Fin 3) := Equiv.swap 1 2
    let H : Subgroup (Equiv.Perm (Fin 3)) := Subgroup.zpowers c
    repMult s3TrivRep c 2 = 0 ∧ repMult s3SgnRep c 2 = 1 ∧ repMult s3StdRep c 2 = 1 ∧
    repMult s3TrivRep c 3 = 1 ∧ repMult s3SgnRep c 3 = 0 ∧ repMult s3StdRep c 3 = 1 ∧
    Module.finrank ℚ (fixedSubmodule s3TrivRep H) = 1 ∧
    Module.finrank ℚ (fixedSubmodule s3SgnRep H) = 0 ∧
    Module.finrank ℚ (fixedSubmodule s3StdRep H) = 1 :=
  TwoZeta.Proofs.ExamplesAndA4.ex_5_2_s3_cubic

/-- **Example 5.3 (Perlis's Minimal Arithmetically Equivalent Non-Isomorphic Degree-7 Pair in
`GL_3(F_2)`)** (`paperB_106_v1.07_773d72c3.tex` L1146–1148; Perlis `[Per77]`).
In `G = GL_3(ZMod 2)`: `|G| = 168`, `perlisH1` (stabilizer of `e₀`) and `perlisH2` (stabilizer
of `{v | v 2 = 0}`) both have index `7`, are NOT conjugate (`¬ SubgroupConj perlisH1 perlisH2`),
and are Gassmann equivalent (`GassmannEquiv perlisH1 perlisH2`). UNCONDITIONAL. -/
theorem ex_5_3_perlis_gl3_f2 :
    Fintype.card (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) = 168 ∧
    perlisH1.index = 7 ∧ perlisH2.index = 7 ∧
    ¬ SubgroupConj perlisH1 perlisH2 ∧ GassmannEquiv perlisH1 perlisH2 :=
  TwoZeta.Proofs.ExamplesAndA4.ex_5_3_perlis_gl3_f2

/-- **Example 5.4 (Structural Role of Trivial Constituent `1 ∈ I_q`)**
(`paperB_106_v1.07_773d72c3.tex` L1150–1152).
If two exponent vectors `wF, wK : E → ℚ` agree and equal `1` at a distinguished coordinate `e₀`
(corresponding to `(q, 1)` for odd `q ≥ 3`, where `dim 1^H = 1`), then any nontrivial linear
dependence `λ • wF = μ • wK` (`(λ, μ) ≠ (0, 0)`) forces `λ = μ ≠ 0` and `wF = wK`. UNCONDITIONAL. -/
theorem ex_5_4_trivial_rep_in_Iq
    {E : Type*} (e₀ : E) (wF wK : E → ℚ)
    (hF : wF e₀ = 1) (hK : wK e₀ = 1)
    {lam mu : ℚ} (hne : lam ≠ 0 ∨ mu ≠ 0)
    (hdep : ∀ e : E, lam * wF e = mu * wK e) :
    lam = mu ∧ lam ≠ 0 ∧ wF = wK :=
  TwoZeta.Proofs.ExamplesAndA4.ex_5_4_trivial_rep_in_Iq e₀ wF wK hF hK hne hdep

end TwoZeta.Statements
