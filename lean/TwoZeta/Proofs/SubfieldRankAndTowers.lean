/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

Proofs of the subfield rank formulas, linear independence, and normal-closure-separated
tower independence for:
  "Two Dedekind Zeta Values Recognize Arithmetical Equivalence of Number Fields"
  (Theorem 1.1(4) and Corollary 1.3(1)--(2)).
-/

import TwoZeta.Defs.Core
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.GroupTheory.GroupAction.Quotient
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section

namespace TwoZeta.Proofs.SubfieldRankAndTowers

open scoped BigOperators Cardinal
open TwoZeta

/-! ### 1. Monomial Independence, Transcendence Degree, and Linear-Relation Transfer -/

/-- Rescaling each element of a linearly independent family over a field `A` by a unit of `A`
preserves `A`-linear independence. -/
private lemma linearIndependent_units_smul
    {A B ι : Type*} [Field A] [CommRing B] [Algebra A B]
    (u : ι → Aˣ) (f : ι → B) (hf : LinearIndependent A f) :
    LinearIndependent A (fun i : ι => algebraMap A B (u i : A) * f i) := by
  rw [linearIndependent_iff'] at hf ⊢
  intro s g hg i hi
  have hsum : ∑ j ∈ s, (g j * (u j : A)) • f j = 0 := by
    convert hg using 1
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, mul_assoc]
  have h0 : g i * (u i : A) = 0 := hf s (fun j => g j * (u j : A)) hsum i hi
  exact (mul_eq_zero.mp h0).resolve_right (u i).ne_zero

/-- Distinct monomials `monProd D (u i)` in an algebraically independent family `D` are
`A`-linearly independent. -/
private lemma linearIndependent_monProd_of_injective
    {A B ι E : Type*} [Field A] [CommRing B] [Algebra A B]
    [Fintype E] [DecidableEq E]
    (D : E → B) (hD : AlgebraicIndependent A D)
    (u : ι → E → ℕ) (hu : Function.Injective u) :
    LinearIndependent A (fun i : ι => monProd D (u i)) := by
  classical
  rw [linearIndependent_iff']
  intro s g hg i₀ hi₀
  let φ : ι → (E →₀ ℕ) := fun i => Finsupp.equivFunOnFinite.symm (u i)
  have hφ : Function.Injective φ := fun i₁ i₂ h => hu (Finsupp.equivFunOnFinite.symm.injective h)
  let P : MvPolynomial E A := ∑ i ∈ s, MvPolynomial.monomial (φ i) (g i)
  have hP_eval : MvPolynomial.aeval D P = 0 := by
    rw [map_sum]
    convert hg using 1
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [MvPolynomial.aeval_monomial, Algebra.smul_def]
    congr 1
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    rfl
  have hP_zero : P = 0 := by
    have hinj := algebraicIndependent_iff_injective_aeval.mp hD
    exact hinj (by simpa [map_zero] using hP_eval)
  have hcoeff : P.coeff (φ i₀) = 0 := by simp [hP_zero]
  rw [MvPolynomial.coeff_sum] at hcoeff
  have hsum_single :
      ∑ i ∈ s, (MvPolynomial.monomial (φ i) (g i)).coeff (φ i₀) = g i₀ := by
    rw [Finset.sum_eq_single i₀]
    · simp [MvPolynomial.coeff_monomial]
    · intro i _ hne
      rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd (hφ h) hne)]
    · intro h
      exact absurd hi₀ h
  rw [hsum_single] at hcoeff
  exact hcoeff

/-- If `u : ι → E → ℕ` has `ℚ`-linearly independent exponent vectors, then the scaled monomials
`a_j * monProd D (u j)` (`a_j ∈ Aˣ`) are algebraically independent over `A`. -/
private lemma algebraicIndependent_scaled_monProd_of_linearIndependent
    {A B ι E : Type*} [Field A] [CommRing B] [Algebra A B]
    [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
    (D : E → B) (hD : AlgebraicIndependent A D)
    (a : ι → Aˣ) (u : ι → E → ℕ)
    (hu : LinearIndependent ℚ (fun j : ι => fun e : E => (u j e : ℚ))) :
    AlgebraicIndependent A (fun j : ι => algebraMap A B (a j : A) * monProd D (u j)) := by
  classical
  let f : ι → B := fun j => algebraMap A B (a j : A) * monProd D (u j)
  let φ : (ι →₀ ℕ) → (E →₀ ℕ) := fun α =>
    Finsupp.equivFunOnFinite.symm (fun e : E => ∑ j : ι, α j * u j e)
  have hφ : Function.Injective φ := by
    intro α β hαβ
    have hfun : (fun e : E => ∑ j : ι, α j * u j e) = (fun e : E => ∑ j : ι, β j * u j e) :=
      Finsupp.equivFunOnFinite.symm.injective hαβ
    have hlin : ∑ j : ι, ((α j : ℚ) - (β j : ℚ)) • (fun e : E => (u j e : ℚ)) = 0 := by
      ext e
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
      have he := congrFun hfun e
      have heQ : (∑ j : ι, (α j : ℚ) * (u j e : ℚ)) = ∑ j : ι, (β j : ℚ) * (u j e : ℚ) := by
        exact_mod_cast he
      calc
        ∑ j : ι, ((α j : ℚ) - (β j : ℚ)) * (u j e : ℚ)
            = (∑ j : ι, (α j : ℚ) * (u j e : ℚ)) - (∑ j : ι, (β j : ℚ) * (u j e : ℚ)) := by
              rw [← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              ring
        _ = 0 := sub_eq_zero.mpr heQ
    have hzero := Fintype.linearIndependent_iff.mp hu _ hlin
    ext j
    have hj : (α j : ℚ) = (β j : ℚ) := sub_eq_zero.mp (hzero j)
    exact_mod_cast hj
  rw [algebraicIndependent_iff]
  intro p hp
  let P : MvPolynomial E A :=
    ∑ α ∈ p.support, MvPolynomial.monomial (φ α) (p.coeff α * ∏ j : ι, (a j : A) ^ (α j))
  have hP_eval : MvPolynomial.aeval D P = MvPolynomial.aeval f p := by
    rw [map_sum, MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    refine Finset.sum_congr rfl fun α _ => ?_
    rw [MvPolynomial.aeval_monomial, map_mul, map_prod]
    have hprod_f :
        (∏ j : ι, f j ^ α j) =
          (∏ j : ι, algebraMap A B ((a j : A) ^ (α j))) *
            (∏ e : E, D e ^ (∑ j : ι, α j * u j e)) := by
      simp only [f, mul_pow, Finset.prod_mul_distrib, map_pow]
      congr 1
      calc
        ∏ x : ι, (monProd D (u x)) ^ α x
            = ∏ x : ι, ∏ e : E, D e ^ (u x e * α x) := by
              refine Finset.prod_congr rfl fun x _ => ?_
              unfold monProd
              rw [← Finset.prod_pow]
              refine Finset.prod_congr rfl fun e _ => (pow_mul ..).symm
        _ = ∏ e : E, ∏ x : ι, D e ^ (u x e * α x) := Finset.prod_comm
        _ = ∏ e : E, D e ^ (∑ j : ι, α j * u j e) := by
              refine Finset.prod_congr rfl fun e _ => ?_
              rw [Finset.prod_pow_eq_pow_sum]
              congr 1
              refine Finset.sum_congr rfl fun j _ => mul_comm _ _
    rw [hprod_f, ← mul_assoc]
    congr 1
    rw [Finsupp.prod_of_support_subset (φ α) (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    rfl
  have hP_zero : P = 0 := by
    have hinj := algebraicIndependent_iff_injective_aeval.mp hD
    exact hinj (by rw [hP_eval, hp, map_zero])
  ext α₀
  rw [AddMonoidAlgebra.coeff_zero]
  by_cases hα₀ : α₀ ∈ p.support
  · have hcoeff : P.coeff (φ α₀) = 0 := by simp [hP_zero]
    rw [MvPolynomial.coeff_sum] at hcoeff
    have hsingle :
        ∑ α ∈ p.support,
            (MvPolynomial.monomial (φ α) (p.coeff α * ∏ j : ι, (a j : A) ^ (α j))).coeff (φ α₀) =
          p.coeff α₀ * ∏ j : ι, (a j : A) ^ (α₀ j) := by
      rw [Finset.sum_eq_single α₀]
      · simp [MvPolynomial.coeff_monomial]
      · intro α _ hne
        rw [MvPolynomial.coeff_monomial, ite_eq_right_iff.mpr (fun h => absurd (hφ h) hne)]
      · intro h
        exact absurd hα₀ h
    rw [hsingle] at hcoeff
    have hprod_ne : (∏ j : ι, (a j : A) ^ (α₀ j)) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (a j).ne_zero
    exact (mul_eq_zero.mp hcoeff).resolve_right hprod_ne
  · exact MvPolynomial.notMem_support_iff.mp hα₀

/-- Two finite families of vectors with identical `ℚ`-linear relations have the same `ℚ`-span
dimension. -/
private lemma finrank_span_eq_of_linRel_iff
    {ι V W : Type*} [Fintype ι]
    [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (v : ι → V) (w : ι → W)
    (hrel : ∀ c : ι → ℚ, (∑ i : ι, c i • v i = 0) ↔ (∑ i : ι, c i • w i = 0)) :
    Module.finrank ℚ (Submodule.span ℚ (Set.range v)) =
      Module.finrank ℚ (Submodule.span ℚ (Set.range w)) := by
  let fv : (ι → ℚ) →ₗ[ℚ] V :=
    { toFun := fun c => ∑ i : ι, c i • v i
      map_add' := fun c₁ c₂ => by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp [Finset.smul_sum, mul_smul] }
  let fw : (ι → ℚ) →ₗ[ℚ] W :=
    { toFun := fun c => ∑ i : ι, c i • w i
      map_add' := fun c₁ c₂ => by
        simp [add_smul, Finset.sum_add_distrib]
      map_smul' := fun r c => by
        simp [Finset.smul_sum, mul_smul] }
  have hker : LinearMap.ker fv = LinearMap.ker fw := by
    ext c
    exact hrel c
  have hrv : LinearMap.range fv = Submodule.span ℚ (Set.range v) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      classical
      refine ⟨Pi.single (M := fun _ => ℚ) i (1 : ℚ), ?_⟩
      change ∑ j : ι, Pi.single (M := fun _ => ℚ) i (1 : ℚ) j • v j = v i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro h
        exact absurd (Finset.mem_univ i) h
  have hrw : LinearMap.range fw = Submodule.span ℚ (Set.range w) := by
    apply le_antisymm
    · rintro _ ⟨c, rfl⟩
      exact Submodule.sum_mem _ fun i _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
    · rw [Submodule.span_le]
      rintro _ ⟨i, rfl⟩
      classical
      refine ⟨Pi.single (M := fun _ => ℚ) i (1 : ℚ), ?_⟩
      change ∑ j : ι, Pi.single (M := fun _ => ℚ) i (1 : ℚ) j • w j = w i
      rw [Finset.sum_eq_single i]
      · simp
      · intro j _ hji
        simp [Pi.single_eq_of_ne hji]
      · intro h
        exact absurd (Finset.mem_univ i) h
  have h1 := LinearMap.finrank_range_add_finrank_ker fv
  have h2 := LinearMap.finrank_range_add_finrank_ker fw
  rw [hrv] at h1
  rw [hrw, ← hker] at h2
  omega

/-- Transcendence degree of the field generated by scaled monomials `a_j * monProd D (u j)` over
a base field `A` equals `expRank u`. -/
private lemma trdeg_adjoin_scaled_monProd_eq_expRank.{u₁, u₂, u₃, u₄}
    {A : Type u₁} {B : Type u₂} {ι : Type u₃} {E : Type u₄} [Field A] [Field B] [Algebra A B]
    [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
    (D : E → B) (hD : AlgebraicIndependent A D)
    (a : ι → Aˣ) (u : ι → E → ℕ) :
    Algebra.trdeg A (IntermediateField.adjoin A
      (Set.range (fun j : ι => algebraMap A B (a j : A) * monProd D (u j)))) =
      (expRank u : Cardinal) := by
  classical
  let M : ι → B := fun j => monProd D (u j)
  let f : ι → B := fun j => algebraMap A B (a j : A) * M j
  have hadj_eq : IntermediateField.adjoin A (Set.range f) = IntermediateField.adjoin A (Set.range M) := by
    apply le_antisymm
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.subset_adjoin A _ ⟨j, rfl⟩)
    · rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      have hMj : M j = algebraMap A B ((a j)⁻¹ : A) * f j := by
        simp only [f, ← mul_assoc, ← map_mul]
        simp
      rw [hMj]
      exact mul_mem (IntermediateField.algebraMap_mem _ _)
        (IntermediateField.subset_adjoin A _ ⟨j, rfl⟩)
  rw [hadj_eq]
  let L : IntermediateField A B := IntermediateField.adjoin A (Set.range M)
  let v : ι → (E → ℚ) := fun j e => (u j e : ℚ)
  let W : Submodule ℚ (E → ℚ) := Submodule.span ℚ (Set.range v)
  obtain ⟨s, hs_sub, hs_span, hs_li⟩ := exists_linearIndependent ℚ (Set.range v)
  have hs_fin : s.Finite := (Set.finite_range v).subset hs_sub
  let _ : Fintype s := hs_fin.fintype
  have hchoose : ∀ x : s, ∃ j : ι, v j = x.1 := fun x => hs_sub x.2
  let pick : s → ι := fun x => (hchoose x).choose
  have hpick_val : ∀ x : s, v (pick x) = x.1 := fun x => (hchoose x).choose_spec
  have hpick_inj : Function.Injective pick := by
    intro x y hxy
    apply Subtype.ext
    rw [← hpick_val x, ← hpick_val y, hxy]
  let J : Finset ι := Finset.univ.image pick
  have hJ_li : LinearIndependent ℚ (fun j : J => v j.1) := by
    have hs_li' : LinearIndependent ℚ (fun x : s => v (pick x)) := by
      convert hs_li using 1
      ext x e
      exact congrFun (hpick_val x) e
    let e : s ≃ J :=
      { toFun := fun x => ⟨pick x, Finset.mem_image_of_mem pick (Finset.mem_univ x)⟩
        invFun := fun j => (Finset.mem_image.mp j.2).choose
        left_inv := fun x => hpick_inj (Finset.mem_image.mp
          (Finset.mem_image_of_mem pick (Finset.mem_univ x))).choose_spec.2
        right_inv := fun j => Subtype.ext (Finset.mem_image.mp j.2).choose_spec.2 }
    convert hs_li'.comp e.symm e.symm.injective using 1
    ext j
    dsimp [e]
    rw [(Finset.mem_image.mp j.2).choose_spec.2]
  have hJ_span : Submodule.span ℚ (Set.range (fun j : J => v j.1)) = W := by
    have hrange : Set.range (fun j : J => v j.1) = s := by
      ext y
      constructor
      · rintro ⟨⟨j, hj⟩, rfl⟩
        rcases Finset.mem_image.mp hj with ⟨x, _, rfl⟩
        dsimp only
        rw [hpick_val x]
        exact x.2
      · intro hy
        exact ⟨⟨pick ⟨y, hy⟩, Finset.mem_image_of_mem pick (Finset.mem_univ _)⟩, hpick_val ⟨y, hy⟩⟩
    rw [hrange, hs_span]
  have hJ_card : Fintype.card J = expRank u := by
    have hbasis : Module.Basis J ℚ W :=
      Module.Basis.mk
        (v := fun j : J => ⟨v j.1, Submodule.subset_span ⟨j.1, rfl⟩⟩)
        (by
          rw [linearIndependent_iff'] at hJ_li ⊢
          intro t g hg i hi
          apply hJ_li t g _ i hi
          have := congrArg Subtype.val hg
          simpa using this)
        (by
          intro ⟨y, hy⟩ _
          rw [← hJ_span, Submodule.mem_span_range_iff_exists_fun] at hy
          rcases hy with ⟨c, hc⟩
          rw [Submodule.mem_span_range_iff_exists_fun]
          refine ⟨c, Subtype.ext ?_⟩
          simpa using hc)
    rw [expRank]
    exact (Module.finrank_eq_card_basis hbasis).symm
  -- Lift the basis monomials to `L`
  let xL : J → L := fun j => ⟨M j.1, IntermediateField.subset_adjoin A _ ⟨j.1, rfl⟩⟩
  have hxL_indep : AlgebraicIndependent A xL := by
    have hMJ_indep : AlgebraicIndependent A (fun j : J => M j.1) := by
      have h := algebraicIndependent_scaled_monProd_of_linearIndependent D hD
        (fun _ : J => (1 : Aˣ)) (fun j : J => u j.1) hJ_li
      simpa [M] using h
    have hcomp : (L.val ∘ xL) = (fun j : J => M j.1) := rfl
    rw [← hcomp] at hMJ_indep
    exact AlgebraicIndependent.of_comp L.val hMJ_indep
  -- Show `L` is algebraic over `R₀ := Algebra.adjoin A (Set.range xL)`
  have hM_ne_zero : ∀ i : ι, M i ≠ 0 := fun i =>
    Finset.prod_ne_zero_iff.mpr fun e _ => pow_ne_zero _ (hD.ne_zero e)
  have hL_alg : Algebra.IsAlgebraic (Algebra.adjoin A (Set.range xL)) L := by
    let K_sub : IntermediateField A L := IntermediateField.adjoin A (Set.range xL)
    let R₀ : Subalgebra A L := Algebra.adjoin A (Set.range xL)
    have h_alg_K : Algebra.IsAlgebraic K_sub L := by
      let genSet : Set L := Set.range (fun i : ι => (⟨M i, IntermediateField.subset_adjoin A _ ⟨i, rfl⟩⟩ : L))
      have hL_eq_top : IntermediateField.adjoin K_sub genSet = ⊤ := by
        rw [eq_top_iff]
        intro y _
        let T_sub : IntermediateField A L := (IntermediateField.adjoin K_sub genSet).restrictScalars A
        let S_sub : IntermediateField A B := T_sub.map (IsScalarTower.toAlgHom A L B)
        have hS_ge : L ≤ S_sub := by
          rw [IntermediateField.adjoin_le_iff]
          rintro _ ⟨i, rfl⟩
          refine ⟨⟨M i, IntermediateField.subset_adjoin A _ ⟨i, rfl⟩⟩, ?_, rfl⟩
          exact IntermediateField.subset_adjoin K_sub genSet ⟨i, rfl⟩
        rcases hS_ge y.2 with ⟨z, hz, hzy⟩
        have hzy' : z = y := Subtype.ext hzy
        rw [← hzy']
        exact hz
      have hgen_int : ∀ z ∈ genSet, IsIntegral K_sub z := by
        rintro _ ⟨i, rfl⟩
        have hvi : v i ∈ Submodule.span ℚ (Set.range (fun j : J => v j.1)) := by
          rw [hJ_span]
          exact Submodule.subset_span ⟨i, rfl⟩
        rw [Submodule.mem_span_range_iff_exists_fun] at hvi
        rcases hvi with ⟨q, hq⟩
        let N : ℕ := ∏ j : J, (q j).den
        have hN_pos : 0 < N := Finset.prod_pos fun j _ => (q j).pos
        let c : J → ℤ := fun j => (q j).num * ((N / (q j).den : ℕ) : ℤ)
        have hc_eq : ∀ j : J, (c j : ℚ) = (N : ℚ) * q j := by
          intro j
          have hdvd : (q j).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
          have hden_ne : ((q j).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (q j).den_nz
          simp only [c, Int.cast_mul, Int.cast_natCast]
          rw [Nat.cast_div hdvd hden_ne]
          calc
            ((q j).num : ℚ) * ((N : ℚ) / ((q j).den : ℚ))
                = (N : ℚ) * (((q j).num : ℚ) / ((q j).den : ℚ)) := by ring
            _ = (N : ℚ) * q j := by rw [Rat.num_div_den]
        let pos : J → ℕ := fun j => (c j).toNat
        let neg : J → ℕ := fun j => (-c j).toNat
        have hpos_neg : ∀ j : J, (pos j : ℤ) - (neg j : ℤ) = c j := by
          intro j
          dsimp [pos, neg]
          omega
        have hexp : ∀ e : E, N * u i e + ∑ j : J, neg j * u j.1 e = ∑ j : J, pos j * u j.1 e := by
          intro e
          have hqe : (u i e : ℚ) = ∑ j : J, q j * (u j.1 e : ℚ) := by
            have := congrFun hq e
            simpa [v, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] using this.symm
          have hqeN : (N : ℚ) * (u i e : ℚ) = ∑ j : J, (c j : ℚ) * (u j.1 e : ℚ) := by
            calc
              (N : ℚ) * (u i e : ℚ) = (N : ℚ) * ∑ j : J, q j * (u j.1 e : ℚ) := by rw [hqe]
              _ = ∑ j : J, ((N : ℚ) * q j) * (u j.1 e : ℚ) := by
                    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
              _ = ∑ j : J, (c j : ℚ) * (u j.1 e : ℚ) := by
                    refine Finset.sum_congr rfl fun j _ => by rw [hc_eq]
          have hZ : (N : ℤ) * (u i e : ℤ) + ∑ j : J, (neg j : ℤ) * (u j.1 e : ℤ) =
              ∑ j : J, (pos j : ℤ) * (u j.1 e : ℤ) := by
            have hQ : ((N : ℤ) * (u i e : ℤ) + ∑ j : J, (neg j : ℤ) * (u j.1 e : ℤ) : ℚ) =
                (∑ j : J, (pos j : ℤ) * (u j.1 e : ℤ) : ℚ) := by
              push_cast
              rw [hqeN, ← Finset.sum_add_distrib]
              refine Finset.sum_congr rfl fun j _ => ?_
              have hpn : (pos j : ℚ) - (neg j : ℚ) = (c j : ℚ) := by exact_mod_cast hpos_neg j
              have hpn' : (c j : ℚ) + (neg j : ℚ) = (pos j : ℚ) := by linarith
              calc
                (c j : ℚ) * (u j.1 e : ℚ) + (neg j : ℚ) * (u j.1 e : ℚ)
                    = ((c j : ℚ) + (neg j : ℚ)) * (u j.1 e : ℚ) := by ring
                _ = (pos j : ℚ) * (u j.1 e : ℚ) := by rw [hpn']
            exact_mod_cast hQ
          exact_mod_cast hZ
        have hmon_B : M i ^ N * ∏ j : J, M j.1 ^ neg j = ∏ j : J, M j.1 ^ pos j := by
          have h1 : M i ^ N = ∏ e : E, D e ^ (u i e * N) := by
            unfold M monProd
            rw [← Finset.prod_pow]
            refine Finset.prod_congr rfl fun e _ => (pow_mul ..).symm
          have h2 : ∏ j : J, M j.1 ^ neg j = ∏ e : E, D e ^ (∑ j : J, u j.1 e * neg j) := by
            calc
              ∏ j : J, M j.1 ^ neg j = ∏ j : J, ∏ e : E, D e ^ (u j.1 e * neg j) := by
                refine Finset.prod_congr rfl fun j _ => ?_
                unfold M monProd
                rw [← Finset.prod_pow]
                refine Finset.prod_congr rfl fun e _ => (pow_mul ..).symm
              _ = ∏ e : E, ∏ j : J, D e ^ (u j.1 e * neg j) := Finset.prod_comm
              _ = ∏ e : E, D e ^ (∑ j : J, u j.1 e * neg j) :=
                Finset.prod_congr rfl fun e _ => Finset.prod_pow_eq_pow_sum ..
          have h3 : ∏ j : J, M j.1 ^ pos j = ∏ e : E, D e ^ (∑ j : J, u j.1 e * pos j) := by
            calc
              ∏ j : J, M j.1 ^ pos j = ∏ j : J, ∏ e : E, D e ^ (u j.1 e * pos j) := by
                refine Finset.prod_congr rfl fun j _ => ?_
                unfold M monProd
                rw [← Finset.prod_pow]
                refine Finset.prod_congr rfl fun e _ => (pow_mul ..).symm
              _ = ∏ e : E, ∏ j : J, D e ^ (u j.1 e * pos j) := Finset.prod_comm
              _ = ∏ e : E, D e ^ (∑ j : J, u j.1 e * pos j) :=
                Finset.prod_congr rfl fun e _ => Finset.prod_pow_eq_pow_sum ..
          rw [h1, h2, h3, ← Finset.prod_mul_distrib]
          refine Finset.prod_congr rfl fun e _ => ?_
          rw [← pow_add]
          congr 1
          have he := hexp e
          simpa only [mul_comm] using he
        let yL : L := ⟨M i, IntermediateField.subset_adjoin A _ ⟨i, rfl⟩⟩
        let numK : K_sub := ∏ j : J, ⟨xL j, IntermediateField.subset_adjoin A _ ⟨j, rfl⟩⟩ ^ pos j
        let denK : K_sub := ∏ j : J, ⟨xL j, IntermediateField.subset_adjoin A _ ⟨j, rfl⟩⟩ ^ neg j
        have hdenK_ne : denK ≠ 0 := by
          intro h0
          have hval : (denK : L).1 = 0 := by rw [h0]; rfl
          have hprod_val : (denK : L).1 = ∏ j : J, M j.1 ^ neg j := by
            simp [denK, xL]
          rw [hprod_val] at hval
          exact (Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (hM_ne_zero j.1)) hval
        let rK : K_sub := numK / denK
        have hyL_pow : yL ^ N = (rK : L) := by
          have hmon_L : yL ^ N * (denK : L) = (numK : L) := by
            apply Subtype.ext
            simpa [yL, numK, denK, xL] using hmon_B
          have hdenL_ne : (denK : L) ≠ 0 := fun h => hdenK_ne (Subtype.ext h)
          have hrK_val : (rK : L) = (numK : L) / (denK : L) := rfl
          rw [hrK_val, eq_div_iff hdenL_ne]
          exact hmon_L
        refine ⟨Polynomial.X ^ N - Polynomial.C rK, ?_, ?_⟩
        · exact Polynomial.monic_X_pow_sub_C rK (Nat.ne_of_gt hN_pos)
        · simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C]
          change yL ^ N - (rK : L) = 0
          rw [hyL_pow, sub_self]
      have halg_top := IntermediateField.isAlgebraic_adjoin hgen_int
      rw [hL_eq_top] at halg_top
      exact ⟨fun y => by
        have h := halg_top.isAlgebraic ⟨y, trivial⟩
        rcases h with ⟨p, hp_ne, hp_eval⟩
        refine ⟨p, hp_ne, ?_⟩
        have hval := congrArg Subtype.val hp_eval
        simpa [Polynomial.aeval_def, Polynomial.eval₂_eq_sum_range] using hval⟩
    let _ : Algebra R₀ K_sub :=
      (Subalgebra.inclusion (IntermediateField.algebra_adjoin_le_adjoin A (Set.range xL))).toRingHom.toAlgebra
    have _ : IsScalarTower R₀ K_sub L := IsScalarTower.of_algebraMap_eq (congrFun rfl)
    have hR₀_alg_K : Algebra.IsAlgebraic R₀ K_sub := by
      let FracSub : IntermediateField A L :=
        { toSubalgebra :=
            { carrier := { z : L | ∃ d : R₀, (d : L) ≠ 0 ∧ (d : L) * z ∈ R₀ }
              mul_mem' := fun {z₁ z₂} ⟨d₁, hd₁, h₁⟩ ⟨d₂, hd₂, h₂⟩ =>
                ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, by
                  have hmul : ((d₁ * d₂ : R₀) : L) * (z₁ * z₂) = ((d₁ : L) * z₁) * ((d₂ : L) * z₂) := by
                    simp [Subalgebra.coe_mul]; ring
                  rw [hmul]
                  exact mul_mem h₁ h₂⟩
              one_mem' := ⟨1, one_ne_zero, by simp⟩
              add_mem' := fun {z₁ z₂} ⟨d₁, hd₁, h₁⟩ ⟨d₂, hd₂, h₂⟩ =>
                ⟨d₁ * d₂, mul_ne_zero hd₁ hd₂, by
                  have hadd : ((d₁ * d₂ : R₀) : L) * (z₁ + z₂) =
                      (d₂ : L) * ((d₁ : L) * z₁) + (d₁ : L) * ((d₂ : L) * z₂) := by
                    simp [Subalgebra.coe_mul]; ring
                  rw [hadd]
                  exact add_mem (mul_mem d₂.2 h₁) (mul_mem d₁.2 h₂)⟩
              zero_mem' := ⟨1, one_ne_zero, by simp⟩
              algebraMap_mem' := fun r => ⟨1, one_ne_zero, by simp⟩ }
          inv_mem' := fun {z} ⟨d, hd, hz⟩ => by
            by_cases hz0 : z = 0
            · subst hz0; exact ⟨1, one_ne_zero, by simp⟩
            · refine ⟨⟨(d : L) * z, hz⟩, mul_ne_zero hd hz0, ?_⟩
              have hinv : ((d : L) * z) * z⁻¹ = (d : L) := by
                rw [mul_assoc, mul_inv_cancel₀ hz0, mul_one]
              rw [hinv]
              exact d.2 }
      have hK_le : K_sub ≤ FracSub := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨j, rfl⟩
        exact ⟨1, one_ne_zero, by simpa using Algebra.subset_adjoin (R := A) (s := Set.range xL) ⟨j, rfl⟩⟩
      refine ⟨fun z => ?_⟩
      obtain ⟨d, hd, hdz⟩ := hK_le z.2
      let n : R₀ := ⟨(d : L) * z.1, hdz⟩
      refine ⟨Polynomial.C d * Polynomial.X - Polynomial.C n, ?_, ?_⟩
      · intro h0
        have h1 := congrArg (fun p : Polynomial R₀ => p.coeff 1) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C,
          show (1 : ℕ) ≠ 0 by decide, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at h1
        exact hd (congrArg Subtype.val h1)
      · apply Subtype.ext
        simp only [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_X]
        change (d : L) * z.1 - ((d : L) * z.1) = 0
        exact sub_self _
    exact Algebra.IsAlgebraic.trans (R := R₀) (S := K_sub) (A := L)
  have hTB : IsTranscendenceBasis A xL :=
    hxL_indep.isTranscendenceBasis_iff_isAlgebraic.mpr hL_alg
  have htrdeg : Cardinal.lift.{u₂, u₃} #J = Cardinal.lift.{u₃, u₂} (Algebra.trdeg A L) :=
    hTB.lift_cardinalMk_eq_trdeg
  rw [Cardinal.mk_fintype, hJ_card, Cardinal.lift_natCast] at htrdeg
  have htrdeg' : Cardinal.lift.{u₃, u₂} (Algebra.trdeg A L) =
      Cardinal.lift.{u₃, u₂} (expRank u : Cardinal.{u₂}) := by
    rw [← htrdeg, Cardinal.lift_natCast]
  exact Cardinal.lift_injective htrdeg'

/-! ### 2. Permutation Character Identities and Pure Group-Theoretic Cores -/

/-- The permutation character `permChar H g` equals `|{x : G | x⁻¹ * g * x ∈ H}| / |H|`. -/
private lemma permChar_eq_card_div
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) [DecidablePred (· ∈ H)] (g : G) :
    permChar H g =
      (Fintype.card { x : G // x⁻¹ * g * x ∈ H } : ℚ) / (Fintype.card H : ℚ) := by
  classical
  let e : { x : G // x⁻¹ * g * x ∈ H } ≃ { q : G ⧸ H // g • q = q } × H :=
    { toFun := fun ⟨x, hx⟩ =>
        let q : G ⧸ H := QuotientGroup.mk x
        have hq : g • q = q := by
          change QuotientGroup.mk (g * x) = QuotientGroup.mk x
          rw [QuotientGroup.eq]
          have : (g * x)⁻¹ * x = (x⁻¹ * g * x)⁻¹ := by group
          rw [this]
          exact H.inv_mem hx
        let rep : G := Quotient.out q
        have hrep : QuotientGroup.mk rep = q := Quotient.out_eq q
        have hmem : rep⁻¹ * x ∈ H := QuotientGroup.eq.mp hrep
        (⟨q, hq⟩, ⟨rep⁻¹ * x, hmem⟩)
      invFun := fun ⟨⟨q, hq⟩, ⟨h, hh⟩⟩ =>
        let rep : G := Quotient.out q
        have hrep : QuotientGroup.mk (s := H) rep = q := Quotient.out_eq q
        ⟨rep * h, by
          have hq' : QuotientGroup.mk (s := H) (g * rep) = QuotientGroup.mk (s := H) rep := by
            rw [hrep]
            change g • QuotientGroup.mk (s := H) rep = q
            rw [hrep]
            exact hq
          have hconj : rep⁻¹ * g * rep ∈ H := by
            have := QuotientGroup.eq.mp hq'
            have h1 : rep⁻¹ * g * rep = ((g * rep)⁻¹ * rep)⁻¹ := by group
            rw [h1]
            exact H.inv_mem this
          have h2 : (rep * h)⁻¹ * g * (rep * h) = h⁻¹ * (rep⁻¹ * g * rep) * h := by group
          rw [h2]
          exact H.mul_mem (H.mul_mem (H.inv_mem hh) hconj) hh⟩
      left_inv := fun ⟨x, _⟩ => by
        apply Subtype.ext
        simp
      right_inv := fun ⟨⟨q, hq⟩, ⟨h, hh⟩⟩ => by
        have hmk : QuotientGroup.mk (s := H) (Quotient.out q * h) = q := by
          have h1 : QuotientGroup.mk (s := H) (Quotient.out q * h) =
              QuotientGroup.mk (s := H) (Quotient.out q) :=
            QuotientGroup.eq.mpr (by simpa [mul_assoc] using H.inv_mem hh)
          exact h1.trans (Quotient.out_eq q)
        apply Prod.ext
        · exact Subtype.ext hmk
        · apply Subtype.ext
          simp [hmk] }
  have hcard : Fintype.card { x : G // x⁻¹ * g * x ∈ H } =
      Nat.card { q : G ⧸ H // g • q = q } * Fintype.card H := by
    rw [Fintype.card_congr e, Fintype.card_prod, Nat.card_eq_fintype_card]
  have hHpos : (Fintype.card H : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [permChar, eq_div_iff hHpos]
  exact_mod_cast hcard.symm

/-- `permChar H 1 = H.index` (every coset is fixed by `1`). -/
private lemma permChar_one {G : Type*} [Group G] [Fintype G] (H : Subgroup G) :
    permChar H 1 = (H.index : ℚ) := by
  unfold permChar
  congr 1
  have e : { q : G ⧸ H // (1 : G) • q = q } ≃ G ⧸ H :=
    { toFun := Subtype.val
      invFun := fun q => ⟨q, one_smul G q⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_congr e, Subgroup.index_eq_card]

/-- `permChar H g = permChar H 1` whenever `g ∈ H.normalCore`. -/
private lemma permChar_eq_one_of_mem_normalCore
    {G : Type*} [Group G] [Fintype G] (H : Subgroup G) {g : G} (hg : g ∈ H.normalCore) :
    permChar H g = permChar H 1 := by
  rw [Subgroup.normalCore_eq_ker] at hg
  have hfix : ∀ q : G ⧸ H, g • q = q := by
    intro q
    have hperm : MulAction.toPermHom G (G ⧸ H) g = 1 := hg
    simpa [MulAction.toPermHom_apply] using Equiv.Perm.ext_iff.mp hperm q
  unfold permChar
  congr 1
  have e : { q : G ⧸ H // g • q = q } ≃ { q : G ⧸ H // (1 : G) • q = q } :=
    { toFun := fun ⟨q, _⟩ => ⟨q, one_smul G q⟩
      invFun := fun ⟨q, _⟩ => ⟨q, hfix q⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  exact Nat.card_congr e

/-- If `g ∉ H`, then `permChar H g < permChar H 1` (since `g` moves the identity coset `1 • H`). -/
private lemma permChar_lt_one_of_not_mem
    {G : Type*} [Group G] [Fintype G] (H : Subgroup G) {g : G} (hg : g ∉ H) :
    permChar H g < permChar H 1 := by
  classical
  rw [permChar, permChar_one, Subgroup.index_eq_card]
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  norm_cast
  let S : Finset (G ⧸ H) := Finset.univ.filter (fun q => g • q = q)
  have hcard : Fintype.card { q : G ⧸ H // g • q = q } = S.card := by
    rw [Fintype.card_subtype]
  rw [hcard]
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨Finset.filter_subset _ _, ?_⟩)
  intro hEq
  have h1 : (QuotientGroup.mk (1 : G) : G ⧸ H) ∈ S := by
    rw [hEq]
    exact Finset.mem_univ _
  simp only [S, Finset.mem_filter, Finset.mem_univ, true_and] at h1
  change QuotientGroup.mk (g * 1) = QuotientGroup.mk (1 : G) at h1
  rw [mul_one, QuotientGroup.eq] at h1
  have : g ∈ H := by simpa using H.inv_mem h1
  exact hg this

/-- For any normal subgroup `H ◁ G`, `permChar H g ≠ 0 ↔ g ∈ H`. -/
private lemma permChar_ne_zero_iff_mem_of_normal
    {G : Type*} [Group G] [Fintype G] (H : Subgroup G) [H.Normal] (g : G) :
    permChar H g ≠ 0 ↔ g ∈ H := by
  classical
  rw [permChar_eq_card_div]
  have hHpos : (Fintype.card H : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [div_ne_zero_iff]
  constructor
  · rintro ⟨hcard, _⟩
    have hpos : 0 < Fintype.card { x : G // x⁻¹ * g * x ∈ H } :=
      Nat.pos_of_ne_zero (Nat.cast_ne_zero.mp hcard)
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp hpos
    have hconj := Subgroup.Normal.conj_mem' ‹H.Normal› (x⁻¹ * g * x) hx x⁻¹
    simpa [mul_assoc] using hconj
  · intro hg
    refine ⟨?_, hHpos⟩
    exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨⟨1, by simp [hg]⟩⟩))

/-- `permChar H` is constant on elements generating conjugate cyclic subgroups. -/
private lemma permChar_eq_of_subgroupConj_zpowers
    {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    (H : Subgroup G) {g₁ g₂ : G}
    (hconj : SubgroupConj (Subgroup.zpowers g₁) (Subgroup.zpowers g₂)) :
    permChar H g₁ = permChar H g₂ := by
  classical
  rcases hconj with ⟨y, hy⟩
  rw [permChar_eq_card_div, permChar_eq_card_div]
  congr 1
  norm_cast
  have hiff : ∀ x : G, x⁻¹ * g₁ * x ∈ H ↔ (y * x)⁻¹ * g₂ * (y * x) ∈ H := by
    intro x
    have h1 : x⁻¹ * g₁ * x ∈ H ↔ Subgroup.map (MulAut.conj x⁻¹).toMonoidHom (Subgroup.zpowers g₁) ≤ H := by
      constructor
      · intro hx
        rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le]
        simpa [MulAut.conj_apply] using hx
      · intro hle
        have hmem : g₁ ∈ Subgroup.zpowers g₁ := Subgroup.mem_zpowers g₁
        have := hle ⟨g₁, hmem, rfl⟩
        simpa [MulAut.conj_apply] using this
    have h2 : (y * x)⁻¹ * g₂ * (y * x) ∈ H ↔
        Subgroup.map (MulAut.conj (y * x)⁻¹).toMonoidHom (Subgroup.zpowers g₂) ≤ H := by
      constructor
      · intro hx
        rw [Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le]
        change (y * x)⁻¹ * g₂ * ((y * x)⁻¹)⁻¹ ∈ H
        simpa using hx
      · intro hle
        have hmem : g₂ ∈ Subgroup.zpowers g₂ := Subgroup.mem_zpowers g₂
        have h := hle ⟨g₂, hmem, rfl⟩
        change (y * x)⁻¹ * g₂ * ((y * x)⁻¹)⁻¹ ∈ H at h
        simpa using h
    rw [h1, h2, ← hy, Subgroup.map_map]
    have hcomp : (MulAut.conj (y * x)⁻¹).toMonoidHom.comp (MulAut.conj y).toMonoidHom =
        (MulAut.conj x⁻¹).toMonoidHom := by
      ext z
      simp [MulAut.conj_apply, mul_assoc]
    rw [hcomp]
  let e : { x : G // x⁻¹ * g₁ * x ∈ H } ≃ { x : G // x⁻¹ * g₂ * x ∈ H } :=
    { toFun := fun ⟨x, hx⟩ => ⟨y * x, (hiff x).mp hx⟩
      invFun := fun ⟨z, hz⟩ => ⟨y⁻¹ * z, (hiff (y⁻¹ * z)).mpr (by simpa [mul_assoc] using hz)⟩
      left_inv := fun ⟨x, _⟩ => Subtype.ext (by simp)
      right_inv := fun ⟨z, _⟩ => Subtype.ext (by simp) }
  exact Fintype.card_congr e

/-! ### 3. Subfield Rank Formulas, Linear Independence, and Normal-Closure Towers -/

/-- **Theorem 1.1(4), Bullet 2 — Pure Finite-Group Artin Rank Theorem**. -/
theorem thm_1_1_4_permChar_cyclic_rank
    (G : Type*) [Group G] [Fintype G] [DecidableEq G] :
    Module.finrank ℚ (Submodule.span ℚ (Set.range (fun H : Subgroup G => permChar H))) =
      numCyclicConjClasses G ∧
    Module.finrank ℚ
        (Submodule.span ℚ (Set.range (fun H : { H : Subgroup G // IsCyclic H } => permChar H.1))) =
      numCyclicConjClasses G := by
  classical
  let C := Quotient (cyclicSubgroupConjSetoid G)
  have : Finite (Subgroup G) := inferInstance
  have : Finite { H : Subgroup G // IsCyclic H } := inferInstance
  have : Finite C := Quotient.finite _
  let _ : Fintype C := Fintype.ofFinite C
  let S_all : Submodule ℚ (G → ℚ) := Submodule.span ℚ (Set.range (fun H : Subgroup G => permChar H))
  let S_cyc : Submodule ℚ (G → ℚ) :=
    Submodule.span ℚ (Set.range (fun H : { H : Subgroup G // IsCyclic H } => permChar H.1))
  have hle_sub : S_cyc ≤ S_all := by
    apply Submodule.span_mono
    rintro _ ⟨H, rfl⟩
    exact ⟨H.1, rfl⟩
  have hfin_le : Module.finrank ℚ S_cyc ≤ Module.finrank ℚ S_all :=
    Submodule.finrank_mono hle_sub
  -- Upper bound: every `permChar H` factors through `q : G → C`
  have hzpow_cyc : ∀ g : G, IsCyclic (Subgroup.zpowers g) := fun g =>
    ⟨⟨⟨g, Subgroup.mem_zpowers g⟩, fun ⟨x, hx⟩ => by
      rcases hx with ⟨k, rfl⟩
      exact ⟨k, Subtype.ext rfl⟩⟩⟩
  let q : G → C := fun g => Quotient.mk (cyclicSubgroupConjSetoid G) ⟨Subgroup.zpowers g, hzpow_cyc g⟩
  let pull : (C → ℚ) →ₗ[ℚ] (G → ℚ) :=
    { toFun := fun f g => f (q g)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hS_all_le : S_all ≤ LinearMap.range pull := by
    rw [Submodule.span_le]
    rintro _ ⟨H, rfl⟩
    have hconst : ∀ g₁ g₂ : G, q g₁ = q g₂ → permChar H g₁ = permChar H g₂ := by
      intro g₁ g₂ hq
      exact permChar_eq_of_subgroupConj_zpowers H (Quotient.exact hq)
    let fC : C → ℚ := fun c =>
      if h : ∃ g : G, q g = c then permChar H h.choose else 0
    refine ⟨fC, ?_⟩
    ext g
    have hex : ∃ g' : G, q g' = q g := ⟨g, rfl⟩
    change (if h : ∃ g' : G, q g' = q g then permChar H h.choose else 0) = permChar H g
    simp only [hex, ↓reduceDIte]
    exact hconst hex.choose g hex.choose_spec
  have hfin_upper : Module.finrank ℚ S_all ≤ numCyclicConjClasses G := by
    calc
      Module.finrank ℚ S_all ≤ Module.finrank ℚ (LinearMap.range pull) :=
        Submodule.finrank_mono hS_all_le
      _ ≤ Module.finrank ℚ (C → ℚ) := LinearMap.finrank_range_le pull
      _ = Fintype.card C := Module.finrank_pi ℚ
      _ = numCyclicConjClasses G := (Nat.card_eq_fintype_card (α := C)).symm
  -- Lower bound: representatives `rep : C → {H // IsCyclic H}` give linearly independent `permChar`s
  let rep : C → { H : Subgroup G // IsCyclic H } := Quotient.out
  have hrep_mk : ∀ c : C, Quotient.mk (cyclicSubgroupConjSetoid G) (rep c) = c := Quotient.out_eq
  have hli : LinearIndependent ℚ (fun c : C => permChar (rep c).1) := by
    rw [Fintype.linearIndependent_iff]
    intro a ha
    by_contra hne
    push Not at hne
    let supp : Finset C := Finset.univ.filter (fun c => a c ≠ 0)
    have hsupp_ne : supp.Nonempty := by
      rcases hne with ⟨c, hc⟩
      exact ⟨c, Finset.mem_filter.mpr ⟨Finset.mem_univ c, hc⟩⟩
    obtain ⟨c₀, hc₀_mem, hc₀_max⟩ :=
      Finset.exists_max_image supp (fun c => Nat.card (rep c).1) hsupp_ne
    have ha₀ : a c₀ ≠ 0 := (Finset.mem_filter.mp hc₀_mem).2
    obtain ⟨g₀, hg₀⟩ := (rep c₀).2
    have hzpow₀ : Subgroup.zpowers (g₀ : G) = (rep c₀).1 := by
      ext x
      constructor
      · rintro ⟨k, rfl⟩
        exact Subgroup.zpow_mem (rep c₀).1 g₀.2 k
      · intro hx
        obtain ⟨k, hk⟩ := hg₀ ⟨x, hx⟩
        refine ⟨k, ?_⟩
        have := congrArg Subtype.val hk
        simpa using this
    have heval := congrFun ha (g₀ : G)
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at heval
    have hterm_zero : ∀ c : C, c ≠ c₀ → a c * permChar (rep c).1 (g₀ : G) = 0 := by
      intro c hcc₀
      by_cases hac : a c = 0
      · simp [hac]
      · have hc_supp : c ∈ supp := Finset.mem_filter.mpr ⟨Finset.mem_univ c, hac⟩
        have hpc_zero : permChar (rep c).1 (g₀ : G) = 0 := by
          by_contra hpc_ne
          rw [permChar_eq_card_div] at hpc_ne
          have hHpos : (Fintype.card (rep c).1 : ℚ) ≠ 0 :=
            Nat.cast_ne_zero.mpr Fintype.card_ne_zero
          have hcard_ne : Fintype.card { x : G // x⁻¹ * (g₀ : G) * x ∈ (rep c).1 } ≠ 0 := by
            intro h0
            apply hpc_ne
            simp [h0]
          obtain ⟨x, hx⟩ := Fintype.card_pos_iff.mp (Nat.pos_of_ne_zero hcard_ne)
          let K : Subgroup G := Subgroup.map (MulAut.conj x⁻¹).toMonoidHom (rep c₀).1
          have hK_le : K ≤ (rep c).1 := by
            change Subgroup.map (MulAut.conj x⁻¹).toMonoidHom (rep c₀).1 ≤ (rep c).1
            rw [← hzpow₀, Subgroup.map_le_iff_le_comap, Subgroup.zpowers_le]
            simpa [MulAut.conj_apply] using hx
          have hK_card : Nat.card K = Nat.card (rep c₀).1 := by
            let eK : (rep c₀).1 ≃ K :=
              { toFun := fun ⟨z, hz⟩ => ⟨x⁻¹ * z * x, ⟨z, hz, by simp⟩⟩
                invFun := fun ⟨w, hw⟩ =>
                  ⟨x * w * x⁻¹, by
                    rcases hw with ⟨z, hz, rfl⟩
                    simpa [MulAut.conj_apply, mul_assoc] using hz⟩
                left_inv := fun ⟨z, _⟩ => Subtype.ext (by group)
                right_inv := fun ⟨w, _⟩ => Subtype.ext (by group) }
            exact (Nat.card_congr eK).symm
          have hcard_le : Nat.card (rep c₀).1 ≤ Nat.card (rep c).1 := by
            rw [← hK_card]
            exact Nat.card_mono (Set.toFinite _) hK_le
          have hcard_eq : Nat.card K = Nat.card (rep c).1 := by
            have := hc₀_max c hc_supp
            omega
          have hK_eq : K = (rep c).1 := by
            apply SetLike.coe_injective
            exact Set.eq_of_subset_of_ncard_le hK_le (by
              simpa [Set.ncard_eq_toFinset_card', Nat.card_eq_fintype_card] using hcard_eq.ge)
              (Set.toFinite _)
          have hconj : SubgroupConj (rep c₀).1 (rep c).1 := ⟨x⁻¹, hK_eq⟩
          have hqeq : c₀ = c := by
            rw [← hrep_mk c₀, ← hrep_mk c]
            exact Quotient.sound hconj
          exact hcc₀ hqeq.symm
        simp [hpc_zero]
    rw [Finset.sum_eq_single c₀ (fun c _ hne => hterm_zero c hne)
      (fun h => absurd (Finset.mem_univ c₀) h)] at heval
    have hdiag_pos : permChar (rep c₀).1 (g₀ : G) ≠ 0 := by
      rw [permChar_eq_card_div]
      apply div_ne_zero
      · norm_cast
        have hmem : (1 : G)⁻¹ * (g₀ : G) * 1 ∈ (rep c₀).1 := by simp
        exact Nat.pos_iff_ne_zero.mp (Fintype.card_pos_iff.mpr ⟨⟨1, hmem⟩⟩)
      · exact Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    exact ha₀ ((mul_eq_zero.mp heval).resolve_right hdiag_pos)
  have hfin_lower : numCyclicConjClasses G ≤ Module.finrank ℚ S_cyc := by
    have hsub_le : Submodule.span ℚ (Set.range (fun c : C => permChar (rep c).1)) ≤ S_cyc := by
      apply Submodule.span_mono
      rintro _ ⟨c, rfl⟩
      exact ⟨rep c, rfl⟩
    calc
      numCyclicConjClasses G = Fintype.card C := Nat.card_eq_fintype_card
      _ = Module.finrank ℚ (Submodule.span ℚ (Set.range (fun c : C => permChar (rep c).1))) :=
        (finrank_span_eq_card hli).symm
      _ ≤ Module.finrank ℚ S_cyc := Submodule.finrank_mono hsub_le
  exact ⟨le_antisymm hfin_upper (hfin_lower.trans hfin_le),
         le_antisymm (hfin_le.trans hfin_upper) hfin_lower⟩

/-- **Theorem 1.1(4), Bullet 1 (All-Subfields Rank Formula for `ζ_{L^H}(n)` via Galois Orbits)**. -/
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
      (Fintype.card Orb : Cardinal) := by
  classical
  let I_n := { ρ : S.Irrep // 0 < S.mult n ρ }
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let _ : Fintype { H : Subgroup G // IsCyclic H } := Fintype.ofFinite _
  -- Orbit-reduced vectors `w H : Orb → ℚ`
  let w : Subgroup G → (Orb → ℚ) := fun H o => (S.dimFixed H (horb_surj o).choose.1 : ℚ)
  have hw_comp : ∀ (H : Subgroup G) (ρ : I_n), w H (orb ρ) = (S.dimFixed H ρ.1 : ℚ) := by
    intro H ρ
    dsimp [w]
    exact_mod_cast hdim_const H (horb_surj (orb ρ)).choose ρ (horb_surj (orb ρ)).choose_spec
  let pull : (Orb → ℚ) →ₗ[ℚ] (I_n → ℚ) :=
    { toFun := fun f ρ => f (orb ρ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hpull_inj : Function.Injective pull := by
    intro f₁ f₂ h
    ext o
    obtain ⟨ρ, rfl⟩ := horb_surj o
    exact congrFun h ρ
  let U_all : Submodule ℚ (I_n → ℚ) :=
    Submodule.span ℚ (Set.range (fun H : Subgroup G => fun ρ : I_n => (S.dimFixed H ρ.1 : ℚ)))
  let U_cyc : Submodule ℚ (I_n → ℚ) :=
    Submodule.span ℚ (Set.range (fun H : { H : Subgroup G // IsCyclic H } =>
      fun ρ : I_n => (S.dimFixed H.1 ρ.1 : ℚ)))
  let W_cyc : Submodule ℚ (Orb → ℚ) :=
    Submodule.span ℚ (Set.range (fun H : { H : Subgroup G // IsCyclic H } => w H.1))
  have hU_le : U_cyc ≤ U_all := by
    apply Submodule.span_mono
    rintro _ ⟨H, rfl⟩
    exact ⟨H.1, rfl⟩
  have hU_all_le : U_all ≤ LinearMap.range pull := by
    rw [Submodule.span_le]
    rintro _ ⟨H, rfl⟩
    refine ⟨w H, ?_⟩
    ext ρ
    exact hw_comp H ρ
  have hU_cyc_eq : U_cyc = W_cyc.map pull := by
    dsimp only [U_cyc, W_cyc]
    rw [Submodule.map_span, ← Set.range_comp]
    congr 1
    ext v
    constructor
    · rintro ⟨H, rfl⟩
      refine ⟨H, ?_⟩
      ext ρ
      exact hw_comp H.1 ρ
    · rintro ⟨H, rfl⟩
      refine ⟨H, ?_⟩
      ext ρ
      exact (hw_comp H.1 ρ).symm
  -- Prove `W_cyc = ⊤` using duality + strong induction on `orderOf g` + `horthog`
  have hW_cyc_top : W_cyc = ⊤ := by
    by_contra hne_top
    obtain ⟨φ, hφ_ne, hφ_zero⟩ := W_cyc.exists_le_ker_of_lt_top (lt_top_iff_ne_top.mpr hne_top)
    let lam : Orb → ℚ := fun o => φ (Pi.single o 1)
    have hφ_apply : ∀ f : Orb → ℚ, φ f = ∑ o : Orb, lam o * f o := by
      intro f
      have hf : f = ∑ o : Orb, f o • Pi.single o (1 : ℚ) := by
        ext o
        simp [Finset.sum_apply, Pi.single_apply]
      conv_lhs => rw [hf]
      rw [map_sum]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    have hlam_ne : ∃ o : Orb, lam o ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hφ_ne
      ext f
      simp [hφ_apply, hall]
    let fiber : Orb → Finset I_n := fun o => Finset.univ.filter (fun ρ : I_n => orb ρ = o)
    have hfiber_pos : ∀ o : Orb, 0 < (fiber o).card := by
      intro o
      obtain ⟨ρ, hρ⟩ := horb_surj o
      exact Finset.card_pos.mpr ⟨ρ, Finset.mem_filter.mpr ⟨Finset.mem_univ ρ, hρ⟩⟩
    let μ : Orb → ℚ := fun o => lam o / ((fiber o).card : ℚ)
    let ψ : Orb → G → ℂ := fun o g => ∑ ρ ∈ fiber o, χ ρ.1 g
    let Φ : G → ℂ := fun g => ∑ o : Orb, (μ o : ℂ) * ψ o g
    have hΦ_sum : ∀ (H : Subgroup G), IsCyclic H → ∑ h : H, Φ h.1 = 0 := by
      intro H hH
      have hlam_H : ∑ o : Orb, lam o * w H o = 0 := by
        rw [← hφ_apply (w H)]
        exact hφ_zero (Submodule.subset_span ⟨⟨H, hH⟩, rfl⟩)
      have hH_sum : ∑ h : H, Φ h.1 =
          (Fintype.card H : ℂ) * ∑ o : Orb, (lam o : ℂ) * (w H o : ℂ) := by
        calc
          ∑ h : H, Φ h.1
              = ∑ o : Orb, (μ o : ℂ) * ∑ h : H, ψ o h.1 := by
                  simp only [Φ]
                  rw [Finset.sum_comm]
                  refine Finset.sum_congr rfl fun o _ => (Finset.mul_sum ..).symm
          _ = ∑ o : Orb, (μ o : ℂ) *
                ∑ ρ ∈ fiber o, ((Fintype.card H : ℂ) * (S.dimFixed H ρ.1 : ℂ)) := by
                refine Finset.sum_congr rfl fun o _ => ?_
                congr 1
                simp only [ψ]
                rw [Finset.sum_comm]
                refine Finset.sum_congr rfl fun ρ _ => ?_
                have havg := hdim_avg H ρ.1
                have hHne : (Fintype.card H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
                rw [havg, ← mul_assoc, mul_inv_cancel₀ hHne, one_mul]
          _ = (Fintype.card H : ℂ) *
                ∑ o : Orb, (μ o : ℂ) * ((fiber o).card : ℂ) * (w H o : ℂ) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun o _ => ?_
                have hconst_fib : ∀ ρ ∈ fiber o, (S.dimFixed H ρ.1 : ℂ) = (w H o : ℂ) := by
                  intro ρ hρ
                  have ho : orb ρ = o := (Finset.mem_filter.mp hρ).2
                  rw [← ho]
                  exact_mod_cast (hw_comp H ρ).symm
                rw [Finset.sum_congr rfl (fun ρ hρ => by rw [hconst_fib ρ hρ])]
                rw [Finset.sum_const, nsmul_eq_mul]
                ring
          _ = (Fintype.card H : ℂ) * ∑ o : Orb, (lam o : ℂ) * (w H o : ℂ) := by
                congr 1
                refine Finset.sum_congr rfl fun o _ => ?_
                have hcard_ne : ((fiber o).card : ℂ) ≠ 0 :=
                  Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hfiber_pos o))
                have hμ : (μ o : ℂ) * ((fiber o).card : ℂ) = (lam o : ℂ) := by
                  simp only [μ, Rat.cast_div, Rat.cast_natCast]
                  exact div_mul_cancel₀ _ hcard_ne
                rw [hμ]
      rw [hH_sum]
      have hlam_H_C : ∑ o : Orb, (lam o : ℂ) * (w H o : ℂ) = 0 := by
        exact_mod_cast hlam_H
      rw [hlam_H_C, mul_zero]
    have hΦ_cyc : ∀ (g : G) (k : ℕ), Nat.Coprime k (orderOf g) → Φ (g ^ k) = Φ g := by
      intro g k hk
      simp only [Φ, ψ, fiber]
      refine Finset.sum_congr rfl fun o _ => ?_
      rw [hcyc_inv o g k hk]
    have hΦ_zero : ∀ g : G, Φ g = 0 := by
      suffices hstrong : ∀ m : ℕ, ∀ g : G, orderOf g = m → Φ g = 0 from
        fun g => hstrong (orderOf g) g rfl
      intro m
      induction m using Nat.strong_induction_on with
      | h m ih =>
        intro g hg_ord
        have hfin : IsOfFinOrder g := isOfFinOrder_of_finite g
        have hm_pos : 0 < m := hg_ord ▸ hfin.orderOf_pos
        let H := Subgroup.zpowers g
        have hH_cyc : IsCyclic H :=
          ⟨⟨⟨g, Subgroup.mem_zpowers g⟩, fun ⟨x, hx⟩ => by
            rcases hx with ⟨k, rfl⟩
            exact ⟨k, Subtype.ext rfl⟩⟩⟩
        have hsum0 : ∑ h : H, Φ h.1 = 0 := hΦ_sum H hH_cyc
        let e : Fin (orderOf g) ≃ H := finEquivZPowers hfin
        have hsum_fin : ∑ k : Fin (orderOf g), Φ (g ^ (k : ℕ)) = 0 := by
          have h1 := Fintype.sum_equiv e (fun k => Φ (g ^ (k : ℕ))) (fun h => Φ h.1) (fun k => rfl)
          rw [h1, hsum0]
        let S_cop : Finset (Fin (orderOf g)) :=
          Finset.univ.filter (fun k : Fin (orderOf g) => Nat.Coprime (k : ℕ) (orderOf g))
        have hsum_split : ∑ k : Fin (orderOf g), Φ (g ^ (k : ℕ)) = (S_cop.card : ℂ) * Φ g := by
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
            (fun k : Fin (orderOf g) => Nat.Coprime (k : ℕ) (orderOf g))]
          have hnoncop :
              ∑ k ∈ Finset.univ.filter (fun k : Fin (orderOf g) => ¬ Nat.Coprime (k : ℕ) (orderOf g)),
                Φ (g ^ (k : ℕ)) = 0 := by
            refine Finset.sum_eq_zero fun k hk => ?_
            have hnc : ¬ Nat.Coprime (k : ℕ) (orderOf g) := (Finset.mem_filter.mp hk).2
            have hgcd_gt : 1 < Nat.gcd (orderOf g) (k : ℕ) := by
              rw [Nat.gcd_comm]
              have hne1 : Nat.gcd (k : ℕ) (orderOf g) ≠ 1 := hnc
              have hpos : 0 < Nat.gcd (k : ℕ) (orderOf g) :=
                Nat.gcd_pos_of_pos_right _ (hg_ord ▸ hm_pos)
              omega
            have hord_lt : orderOf (g ^ (k : ℕ)) < m :=
              calc
                orderOf (g ^ (k : ℕ)) = orderOf g / (orderOf g).gcd (k : ℕ) := orderOf_pow g
                _ < orderOf g := Nat.div_lt_self (hg_ord ▸ hm_pos) hgcd_gt
                _ = m := hg_ord
            exact ih (orderOf (g ^ (k : ℕ))) hord_lt (g ^ (k : ℕ)) rfl
          have hcop : ∑ k ∈ S_cop, Φ (g ^ (k : ℕ)) = (S_cop.card : ℂ) * Φ g := by
            calc
              ∑ k ∈ S_cop, Φ (g ^ (k : ℕ))
                  = ∑ _k ∈ S_cop, Φ g :=
                    Finset.sum_congr rfl fun k hk => hΦ_cyc g k (Finset.mem_filter.mp hk).2
              _ = (S_cop.card : ℂ) * Φ g := by rw [Finset.sum_const, nsmul_eq_mul]
          rw [hnoncop, add_zero]
          exact hcop
        rw [hsum_split] at hsum_fin
        have hScop_pos : 0 < S_cop.card := by
          refine Finset.card_pos.mpr ⟨⟨1 % orderOf g, Nat.mod_lt _ (hg_ord ▸ hm_pos)⟩, ?_⟩
          simp only [S_cop, Finset.mem_filter, Finset.mem_univ, true_and]
          by_cases h1 : orderOf g = 1
          · simp [h1]
          · have hlt : 1 < orderOf g := by omega
            rw [Nat.mod_eq_of_lt hlt]
            exact Nat.coprime_one_left _
        have hcard_ne : (S_cop.card : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hScop_pos)
        exact (mul_eq_zero.mp hsum_fin).resolve_left hcard_ne
    have hμ_zero : ∀ o : Orb, μ o = 0 := horthog μ hΦ_zero
    rcases hlam_ne with ⟨o, ho⟩
    have hμo := hμ_zero o
    have hcard_ne : ((fiber o).card : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (hfiber_pos o))
    exact ho ((div_eq_zero_iff.mp hμo).resolve_right hcard_ne)
  -- Conclude the two `expRank` equalities
  have hexp_cyc : expRank (fun H : { H : Subgroup G // IsCyclic H } =>
      fun ρ : I_n => S.dimFixed H.1 ρ.1) = Fintype.card Orb := by
    change Module.finrank ℚ U_cyc = Fintype.card Orb
    rw [hU_cyc_eq, hW_cyc_top, Submodule.map_top, LinearMap.finrank_range_of_inj hpull_inj,
      Module.finrank_pi]
  have hexp_all : expRank (fun H : Subgroup G =>
      fun ρ : I_n => S.dimFixed H ρ.1) = Fintype.card Orb := by
    change Module.finrank ℚ U_all = Fintype.card Orb
    apply le_antisymm
    · calc
        Module.finrank ℚ U_all ≤ Module.finrank ℚ (LinearMap.range pull) :=
          Submodule.finrank_mono hU_all_le
        _ ≤ Module.finrank ℚ (Orb → ℚ) := LinearMap.finrank_range_le pull
        _ = Fintype.card Orb := Module.finrank_pi ℚ
    · rw [← hexp_cyc]
      exact Submodule.finrank_mono hU_le
  -- Conclude the two `trdeg` equalities via `trdeg_adjoin_scaled_monProd_eq_expRank`
  have hDn_indep : AlgebraicIndependent A (fun ρ : I_n => S.D n ρ) := by
    let emb : I_n → (m : { m : ℕ // 1 ≤ m }) × { ρ : S.Irrep // 0 < S.mult m.1 ρ } :=
      fun ρ => ⟨⟨n, by omega⟩, ρ⟩
    have hemb : Function.Injective emb := by
      intro ρ₁ ρ₂ h
      exact eq_of_heq (Sigma.mk.inj_iff.mp h).2
    exact S.hD_indep.comp emb hemb
  have htrdeg_all : Algebra.trdeg A (IntermediateField.adjoin A
      (Set.range (fun H : Subgroup G => S.zetaVal H n))) = (Fintype.card Orb : Cardinal) := by
    have hfun : (fun H : Subgroup G => S.zetaVal H n) =
        (fun H : Subgroup G =>
          algebraMap A B (S.aVal H n : A) * monProd (fun ρ : I_n => S.D n ρ) (fun ρ : I_n => S.dimFixed H ρ.1)) := by
      ext H
      exact S.hzetaVal_eq H n hn
    rw [hfun, trdeg_adjoin_scaled_monProd_eq_expRank _ hDn_indep, hexp_all]
  have htrdeg_cyc : Algebra.trdeg A (IntermediateField.adjoin A
      (Set.range (fun H : { H : Subgroup G // IsCyclic H } => S.zetaVal H.1 n))) =
        (Fintype.card Orb : Cardinal) := by
    have hfun : (fun H : { H : Subgroup G // IsCyclic H } => S.zetaVal H.1 n) =
        (fun H : { H : Subgroup G // IsCyclic H } =>
          algebraMap A B (S.aVal H.1 n : A) *
            monProd (fun ρ : I_n => S.D n ρ) (fun ρ : I_n => S.dimFixed H.1 ρ.1)) := by
      ext H
      exact S.hzetaVal_eq H.1 n hn
    rw [hfun, trdeg_adjoin_scaled_monProd_eq_expRank _ hDn_indep, hexp_cyc]
  exact ⟨hexp_all, hexp_cyc, htrdeg_all, htrdeg_cyc⟩

/-- Helper: algebraic independence of `{D_{p,ρ}} ⊔ {D_{q,ρ}}` for opposite-parity `p, q ≥ 2`. -/
private lemma hD_pq_indep
    {A B G : Type*} [Field A] [Field B] [Algebra A B] [Group G] [Fintype G]
    (S : ZetaFactorizationSystem A B G)
    {p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hp : Even p) (hq : Odd q) :
    AlgebraicIndependent A
      (Sum.elim (fun ρ : { ρ : S.Irrep // 0 < S.mult p ρ } => S.D p ρ)
                (fun ρ : { ρ : S.Irrep // 0 < S.mult q ρ } => S.D q ρ)) := by
  have hpq : p ≠ q := by
    intro h
    rw [h] at hp
    exact (Nat.not_odd_iff_even.mpr hp) hq
  let emb : ({ ρ : S.Irrep // 0 < S.mult p ρ } ⊕ { ρ : S.Irrep // 0 < S.mult q ρ }) →
      (n : { n : ℕ // 1 ≤ n }) × { ρ : S.Irrep // 0 < S.mult n.1 ρ }
    | Sum.inl ρ => ⟨⟨p, by omega⟩, ρ⟩
    | Sum.inr ρ => ⟨⟨q, by omega⟩, ρ⟩
  have hemb : Function.Injective emb := by
    intro x y hxy
    cases x <;> cases y <;> simp only [emb, Sigma.mk.inj_iff, Subtype.mk.injEq] at hxy
    · exact congrArg Sum.inl (eq_of_heq hxy.2)
    · exact absurd hxy.1 hpq
    · exact absurd hxy.1.symm hpq
    · exact congrArg Sum.inr (eq_of_heq hxy.2)
  have hcomp := S.hD_indep.comp emb hemb
  convert hcomp using 1
  ext x
  cases x <;> rfl

/-- Helper: `S.twoVal p q H` written as a scaled monomial in `{D_{p,ρ}} ⊔ {D_{q,ρ}}`. -/
private lemma twoVal_eq_scaled_monProd
    {A B G : Type*} [Field A] [Field B] [Algebra A B] [Group G] [Fintype G]
    (S : ZetaFactorizationSystem A B G)
    {p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (H : Subgroup G) :
    S.twoVal p q H =
      algebraMap A B ((S.aVal H p * S.aVal H q : Aˣ) : A) *
        monProd
          (Sum.elim (fun ρ : { ρ : S.Irrep // 0 < S.mult p ρ } => S.D p ρ)
                    (fun ρ : { ρ : S.Irrep // 0 < S.mult q ρ } => S.D q ρ))
          (S.twoValExp p q H) := by
  unfold ZetaFactorizationSystem.twoVal monProd
  rw [S.hzetaVal_eq H p hp2, S.hzetaVal_eq H q hq2, Fintype.prod_sum_type]
  simp only [ZetaFactorizationSystem.twoValExp, Sum.elim_inl, Sum.elim_inr, Units.val_mul, map_mul]
  ring

/-- Helper: linear relations among `twoValExp p q (H j)` coincide with linear relations among
`permChar (H j)` for opposite-parity `p, q ≥ 2`. -/
private lemma twoValExp_linRel_iff_permChar
    {A B G ι : Type*} [Field A] [Field B] [Algebra A B] [Group G] [Fintype G] [Fintype ι]
    (S : ZetaFactorizationSystem A B G)
    {p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hp : Even p) (hq : Odd q)
    (H : ι → Subgroup G) (c : ι → ℚ) :
    (∑ j : ι, c j • (fun e => (S.twoValExp p q (H j) e : ℚ)) = 0) ↔
      (∑ j : ι, c j • permChar (H j) = 0) := by
  classical
  let eFin := Fintype.equivFin ι
  have h1 : (∑ j : ι, c j • permChar (H j)) =
      ∑ k : Fin (Fintype.card ι), c (eFin.symm k) • permChar (H (eFin.symm k)) :=
    (Fintype.sum_equiv eFin.symm (fun k => c (eFin.symm k) • permChar (H (eFin.symm k)))
      (fun j => c j • permChar (H j)) (fun _ => rfl)).symm
  have h2 := S.hdimFixed_linRel_iff_permChar (k := Fintype.card ι)
    (fun k => H (eFin.symm k)) (fun k => c (eFin.symm k))
  rw [h1, ← h2]
  constructor
  · intro h ρ
    have hcov : 0 < S.mult p ρ ∨ 0 < S.mult q ρ := by
      have hsum := S.hmult_parity hp2 hq2 hp hq ρ
      have hpos := S.hirrepDim_pos ρ
      omega
    have hρ : ∑ j : ι, c j * (S.dimFixed (H j) ρ : ℚ) = 0 := by
      rcases hcov with hmp | hmq
      · have he := congrFun h (Sum.inl ⟨ρ, hmp⟩)
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ZetaFactorizationSystem.twoValExp] using he
      · have he := congrFun h (Sum.inr ⟨ρ, hmq⟩)
        simpa [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, ZetaFactorizationSystem.twoValExp] using he
    rw [← Fintype.sum_equiv eFin.symm (fun k => c (eFin.symm k) * (S.dimFixed (H (eFin.symm k)) ρ : ℚ))
      (fun j => c j * (S.dimFixed (H j) ρ : ℚ)) (fun _ => rfl)] at hρ
    exact hρ
  · intro h
    ext e
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply]
    cases e with
    | inl ρ =>
      simp only [ZetaFactorizationSystem.twoValExp]
      rw [← Fintype.sum_equiv eFin.symm (fun k => c (eFin.symm k) * (S.dimFixed (H (eFin.symm k)) ρ.1 : ℚ))
        (fun j => c j * (S.dimFixed (H j) ρ.1 : ℚ)) (fun _ => rfl)]
      exact h ρ.1
    | inr ρ =>
      simp only [ZetaFactorizationSystem.twoValExp]
      rw [← Fintype.sum_equiv eFin.symm (fun k => c (eFin.symm k) * (S.dimFixed (H (eFin.symm k)) ρ.1 : ℚ))
        (fun j => c j * (S.dimFixed (H j) ρ.1 : ℚ)) (fun _ => rfl)]
      exact h ρ.1

/-- **Theorem 1.1(4), Bullet 2 (All-Subfields Rank Formula for `Z_{p,q}(L^H)`)**. -/
theorem thm_1_1_4_two_val_cyclic_classes
    {A B G : Type*} [Field A] [Field B] [Algebra A B] [Group G] [Fintype G] [DecidableEq G]
    (S : ZetaFactorizationSystem A B G)
    {p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hp : Even p) (hq : Odd q) :
    Algebra.trdeg A (IntermediateField.adjoin A
        (Set.range (fun H : Subgroup G => S.twoVal p q H))) =
      (numCyclicConjClasses G : Cardinal) ∧
    Algebra.trdeg A (IntermediateField.adjoin A
        (Set.range (fun H : { H : Subgroup G // IsCyclic H } => S.twoVal p q H.1))) =
      (numCyclicConjClasses G : Cardinal) := by
  classical
  let _ : Fintype (Subgroup G) := Fintype.ofFinite (Subgroup G)
  let _ : Fintype { H : Subgroup G // IsCyclic H } := Fintype.ofFinite _
  have hDpq := hD_pq_indep S hp2 hq2 hp hq
  have hrank := thm_1_1_4_permChar_cyclic_rank G
  constructor
  · have hfun : (fun H : Subgroup G => S.twoVal p q H) =
        (fun H : Subgroup G =>
          algebraMap A B ((S.aVal H p * S.aVal H q : Aˣ) : A) *
            monProd (Sum.elim (fun ρ => S.D p ρ) (fun ρ => S.D q ρ)) (S.twoValExp p q H)) := by
      ext H
      exact twoVal_eq_scaled_monProd S hp2 hq2 H
    rw [hfun, trdeg_adjoin_scaled_monProd_eq_expRank _ hDpq]
    congr 1
    rw [expRank]
    have hrel := twoValExp_linRel_iff_permChar S hp2 hq2 hp hq (fun H : Subgroup G => H)
    rw [finrank_span_eq_of_linRel_iff _ _ hrel]
    exact hrank.1
  · have hfun : (fun H : { H : Subgroup G // IsCyclic H } => S.twoVal p q H.1) =
        (fun H : { H : Subgroup G // IsCyclic H } =>
          algebraMap A B ((S.aVal H.1 p * S.aVal H.1 q : Aˣ) : A) *
            monProd (Sum.elim (fun ρ => S.D p ρ) (fun ρ => S.D q ρ)) (S.twoValExp p q H.1)) := by
      ext H
      exact twoVal_eq_scaled_monProd S hp2 hq2 H.1
    rw [hfun, trdeg_adjoin_scaled_monProd_eq_expRank _ hDpq]
    congr 1
    rw [expRank, finrank_span_eq_of_linRel_iff _ _
      (twoValExp_linRel_iff_permChar S hp2 hq2 hp hq Subtype.val)]
    exact hrank.2

/-- **Corollary 1.3(1) (Linear Independence over `Qbar(π)`)**. -/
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
        (Option.elim' (1 : B) (fun j : Fin r => S.zetaVal (H j) q))) := by
  classical
  have hpart1 : ∀ {p' : ℕ}, 2 ≤ p' → Even p' →
      LinearIndependent A (Option.elim' (1 : B) (fun j : Fin r => S.twoVal p' q (H j))) := by
    intro p' hp'2 hp'
    let Dpq := Sum.elim (fun ρ : { ρ : S.Irrep // 0 < S.mult p' ρ } => S.D p' ρ)
                        (fun ρ : { ρ : S.Irrep // 0 < S.mult q ρ } => S.D q ρ)
    have hDpq : AlgebraicIndependent A Dpq := hD_pq_indep S hp'2 hq2 hp' hq
    let u : Option (Fin r) →
        ({ ρ : S.Irrep // 0 < S.mult p' ρ } ⊕ { ρ : S.Irrep // 0 < S.mult q ρ }) → ℕ :=
      Option.elim' (fun _ => 0) (fun j => S.twoValExp p' q (H j))
    let c : Option (Fin r) → Aˣ :=
      Option.elim' (1 : Aˣ) (fun j => S.aVal (H j) p' * S.aVal (H j) q)
    have hu_inj : Function.Injective u := by
      intro x y hxy
      have htriv_pos : 0 < S.mult q S.triv := by
        rw [S.hmult_triv_odd hq2 hq]; norm_num
      cases x with
      | none =>
        cases y with
        | none => rfl
        | some j =>
          have h0 := congrFun hxy (Sum.inr ⟨S.triv, htriv_pos⟩)
          simp only [u, Option.elim'_none, Option.elim'_some, ZetaFactorizationSystem.twoValExp,
            S.hdimFixed_triv] at h0
          omega
      | some i =>
        cases y with
        | none =>
          have h0 := congrFun hxy (Sum.inr ⟨S.triv, htriv_pos⟩)
          simp only [u, Option.elim'_none, Option.elim'_some, ZetaFactorizationSystem.twoValExp,
            S.hdimFixed_triv] at h0
          omega
        | some j =>
          by_contra hij
          have hij' : i ≠ j := fun h => hij (congrArg some h)
          apply h_distinct i j hij'
          rw [← S.dimFixed_eq_iff_gassmann]
          intro ρ
          have hcov : 0 < S.mult p' ρ ∨ 0 < S.mult q ρ := by
            have hsum := S.hmult_parity hp'2 hq2 hp' hq ρ
            have hpos := S.hirrepDim_pos ρ
            omega
          rcases hcov with hmp | hmq
          · simpa [u, ZetaFactorizationSystem.twoValExp] using congrFun hxy (Sum.inl ⟨ρ, hmp⟩)
          · simpa [u, ZetaFactorizationSystem.twoValExp] using congrFun hxy (Sum.inr ⟨ρ, hmq⟩)
    have hli_mon := linearIndependent_monProd_of_injective Dpq hDpq u hu_inj
    have hli_sc := linearIndependent_units_smul c _ hli_mon
    convert hli_sc using 1
    ext x
    cases x with
    | none =>
      simp [c, u, monProd]
    | some j =>
      simpa [c, u, Dpq] using twoVal_eq_scaled_monProd S hp'2 hq2 (H j)
  refine ⟨hpart1 hp2 hp, fun hmult2 => ?_⟩
  have hli2 : LinearIndependent A (Option.elim' (1 : B) (fun j : Fin r => S.twoVal 2 q (H j))) :=
    hpart1 le_rfl (by decide)
  let invA : Option (Fin r) → Aˣ := Option.elim' (1 : Aˣ) (fun j => (S.aVal (H j) 2)⁻¹)
  have hli_rescaled := linearIndependent_units_smul invA _ hli2
  convert hli_rescaled using 1
  ext x
  cases x with
  | none =>
    simp [invA]
  | some j =>
    have hzeta2 : S.zetaVal (H j) 2 = algebraMap A B (S.aVal (H j) 2 : A) := by
      have h := S.hzetaVal_eq (H j) 2 le_rfl
      have hempty : IsEmpty { ρ : S.Irrep // 0 < S.mult 2 ρ } :=
        ⟨fun ⟨ρ, hρ⟩ => by rw [hmult2 ρ] at hρ; exact Nat.lt_irrefl 0 hρ⟩
      simpa [Finset.univ_eq_empty] using h
    simp only [Option.elim'_some, invA, ZetaFactorizationSystem.twoVal, hzeta2]
    rw [← mul_assoc, ← map_mul]
    simp

/-- **Corollary 1.3(2) — Pure Finite-Group Core**. -/
theorem cor_1_3_2_group_core
    {G : Type*} [Group G] [Fintype G] :
    (∀ (H₁ H₂ : Subgroup G) [H₁.Normal] [H₂.Normal], GassmannEquiv H₁ H₂ ↔ H₁ = H₂) ∧
    (∀ {r : ℕ} (H : Fin r → Subgroup G),
      (∀ j : Fin r, ¬ ((⨅ (i : Fin j.1), (H ⟨i.1, lt_trans i.2 j.2⟩).normalCore) ≤ H j)) →
      LinearIndependent ℚ (Option.elim' (permChar (⊤ : Subgroup G)) (fun j : Fin r => permChar (H j)))) := by
  constructor
  · intro H₁ H₂ _ _
    constructor
    · intro h
      ext g
      rw [← permChar_ne_zero_iff_mem_of_normal H₁, ← permChar_ne_zero_iff_mem_of_normal H₂, h]
    · rintro rfl
      rfl
  · intro r H hsep
    rw [Fintype.linearIndependent_iff]
    intro c hc
    have hcj : ∀ j : Fin r, c (some j) = 0 := by
      suffices hback : ∀ d : ℕ, ∀ j : Fin r, r - 1 - j.1 = d → c (some j) = 0 from
        fun j => hback (r - 1 - j.1) j rfl
      intro d
      induction d using Nat.strong_induction_on with
      | h d ih =>
        intro j hj_d
        have hgt : ∀ k : Fin r, j.1 < k.1 → c (some k) = 0 := by
          intro k hjk
          have hk_lt : r - 1 - k.1 < d := by omega
          exact ih (r - 1 - k.1) hk_lt k rfl
        have hnotle := hsep j
        rw [IsConcreteLE.not_le_iff_exists] at hnotle
        obtain ⟨g, hg_in, hg_not⟩ := hnotle
        have h1 := congrFun hc (1 : G)
        have hg := congrFun hc g
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
          Fintype.sum_option, Option.elim'_none, Option.elim'_some] at h1 hg
        have hdiff : c none * (permChar (⊤ : Subgroup G) 1 - permChar (⊤ : Subgroup G) g) +
            ∑ k : Fin r, c (some k) * (permChar (H k) 1 - permChar (H k) g) = 0 := by
          have hsub : (c none * permChar (⊤ : Subgroup G) 1 + ∑ k : Fin r, c (some k) * permChar (H k) 1) -
              (c none * permChar (⊤ : Subgroup G) g + ∑ k : Fin r, c (some k) * permChar (H k) g) = 0 := by
            rw [h1, hg, sub_self]
          linarith [show ∑ k : Fin r, c (some k) * (permChar (H k) 1 - permChar (H k) g) =
              (∑ k : Fin r, c (some k) * permChar (H k) 1) -
                (∑ k : Fin r, c (some k) * permChar (H k) g) by
            rw [← Finset.sum_sub_distrib]
            refine Finset.sum_congr rfl fun k _ => by ring]
        rw [permChar_top, permChar_top, sub_self, mul_zero, zero_add] at hdiff
        have hsingle :
            ∑ k : Fin r, c (some k) * (permChar (H k) 1 - permChar (H k) g) =
              c (some j) * (permChar (H j) 1 - permChar (H j) g) := by
          rw [Finset.sum_eq_single j]
          · intro k _ hkj
            rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hkj) with hlt | hgt'
            · have hg_core : g ∈ (H k).normalCore := by
                have hmem := Subgroup.mem_iInf.mp hg_in ⟨k.1, hlt⟩
                simpa using hmem
              rw [permChar_eq_one_of_mem_normalCore (H k) hg_core, sub_self, mul_zero]
            · rw [hgt k hgt', zero_mul]
          · intro h
            exact absurd (Finset.mem_univ j) h
        rw [hsingle] at hdiff
        have hpos : permChar (H j) 1 - permChar (H j) g ≠ 0 :=
          sub_ne_zero.mpr (ne_of_gt (permChar_lt_one_of_not_mem (H j) hg_not))
        exact (mul_eq_zero.mp hdiff).resolve_right hpos
    intro x
    cases x with
    | some j => exact hcj j
    | none =>
      have h1 := congrFun hc (1 : G)
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
        Fintype.sum_option, Option.elim'_none, Option.elim'_some, hcj, zero_mul,
        Finset.sum_const_zero, add_zero, permChar_top, mul_one] at h1
      exact h1

/-- **Corollary 1.3(2) (Galois Fields and Normal-Closure-Separated Families)**. -/
theorem cor_1_3_2_galois_and_normal_closure_towers
    {A B G : Type*} [Field A] [Field B] [Algebra A B] [Group G] [Fintype G]
    (S : ZetaFactorizationSystem A B G)
    {p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hp : Even p) (hq : Odd q) :
    (∀ (HF HK : Subgroup G) [HF.Normal] [HK.Normal],
      AlgebraicIndependent A ![S.twoVal p q HF, S.twoVal p q HK] ↔ HF ≠ HK) ∧
    (∀ {r : ℕ} (H : Fin r → Subgroup G),
      (∀ j : Fin r, ¬ ((⨅ (i : Fin j.1), (H ⟨i.1, lt_trans i.2 j.2⟩).normalCore) ≤ H j)) →
      AlgebraicIndependent A
        (Option.elim' (S.twoVal p q ⊤) (fun j : Fin r => S.twoVal p q (H j)))) := by
  classical
  have hDpq := hD_pq_indep S hp2 hq2 hp hq
  constructor
  · intro HF HK _ _
    constructor
    · intro hind hEq
      subst hEq
      have hinj := hind.injective
      have h01 : (0 : Fin 2) = 1 := hinj rfl
      exact absurd h01 (by decide)
    · intro hne
      have hnotG : ¬ GassmannEquiv HF HK := fun h => hne ((cor_1_3_2_group_core.1 HF HK).mp h)
      have htriv_pos : 0 < S.mult q S.triv := by rw [S.hmult_triv_odd hq2 hq]; norm_num
      have hne_exp : S.twoValExp p q HF ≠ S.twoValExp p q HK := by
        intro hEq
        apply hnotG
        rw [← S.dimFixed_eq_iff_gassmann]
        intro ρ
        have hcov : 0 < S.mult p ρ ∨ 0 < S.mult q ρ := by
          have hsum := S.hmult_parity hp2 hq2 hp hq ρ
          have hpos := S.hirrepDim_pos ρ
          omega
        rcases hcov with hmp | hmq
        · simpa [ZetaFactorizationSystem.twoValExp] using congrFun hEq (Sum.inl ⟨ρ, hmp⟩)
        · simpa [ZetaFactorizationSystem.twoValExp] using congrFun hEq (Sum.inr ⟨ρ, hmq⟩)
      have hli_exp : LinearIndependent ℚ
          (fun i : Fin 2 => fun e => (S.twoValExp p q (![HF, HK] i) e : ℚ)) := by
        rw [Fintype.linearIndependent_iff]
        intro c hc
        have h0 := congrFun hc (Sum.inr ⟨S.triv, htriv_pos⟩)
        simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
          ZetaFactorizationSystem.twoValExp, S.hdimFixed_triv, Nat.cast_one, mul_one, Pi.zero_apply] at h0
        have hc1 : c 1 = -c 0 := by linarith
        have hc0 : c 0 = 0 := by
          by_contra hc0_ne
          apply hne_exp
          ext e
          have he := congrFun hc e
          simp only [Fin.sum_univ_two, Pi.smul_apply, smul_eq_mul, Finset.sum_apply,
            Matrix.cons_val_zero, Matrix.cons_val_one, hc1, Pi.zero_apply] at he
          have he' : c 0 * ((S.twoValExp p q HF e : ℚ) - (S.twoValExp p q HK e : ℚ)) = 0 := by
            linarith
          have hsub : (S.twoValExp p q HF e : ℚ) = (S.twoValExp p q HK e : ℚ) :=
            sub_eq_zero.mp ((mul_eq_zero.mp he').resolve_left hc0_ne)
          exact_mod_cast hsub
        intro i
        fin_cases i
        · exact hc0
        · change c 1 = 0
          rw [hc1, hc0, neg_zero]
      have hind := algebraicIndependent_scaled_monProd_of_linearIndependent _ hDpq
        (fun i : Fin 2 => S.aVal (![HF, HK] i) p * S.aVal (![HF, HK] i) q)
        (fun i : Fin 2 => S.twoValExp p q (![HF, HK] i)) hli_exp
      convert hind using 1
      ext i
      fin_cases i
      · exact twoVal_eq_scaled_monProd S hp2 hq2 HF
      · exact twoVal_eq_scaled_monProd S hp2 hq2 HK
  · intro r H hsep
    let Hopt : Option (Fin r) → Subgroup G := Option.elim' ⊤ H
    have hli_pc : LinearIndependent ℚ (fun x : Option (Fin r) => permChar (Hopt x)) := by
      convert cor_1_3_2_group_core.2 H hsep using 1
      ext x
      cases x <;> rfl
    have hli_exp : LinearIndependent ℚ
        (fun x : Option (Fin r) => fun e => (S.twoValExp p q (Hopt x) e : ℚ)) := by
      rw [Fintype.linearIndependent_iff] at hli_pc ⊢
      intro c hc
      exact hli_pc c ((twoValExp_linRel_iff_permChar S hp2 hq2 hp hq Hopt c).mp hc)
    have hind := algebraicIndependent_scaled_monProd_of_linearIndependent _ hDpq
      (fun x : Option (Fin r) => S.aVal (Hopt x) p * S.aVal (Hopt x) q)
      (fun x : Option (Fin r) => S.twoValExp p q (Hopt x)) hli_exp
    convert hind using 1
    ext x
    cases x with
    | none => exact twoVal_eq_scaled_monProd S hp2 hq2 ⊤
    | some j => exact twoVal_eq_scaled_monProd S hp2 hq2 (H j)

end TwoZeta.Proofs.SubfieldRankAndTowers
