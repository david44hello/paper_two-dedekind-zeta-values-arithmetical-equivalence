/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

Multi-weight transcendence degree, linear disjointness, exact two-value relation ideal,
two-field recognition, single-parity blind spots, and all-weight independence proofs:
  - Theorem 1.1(1) (`thm_1_1_1_multi_weight_ideal_trdeg_disjoint_proved`)
  - Theorem 1.1(2a) (`thm_1_1_2a_exact_ideal_and_trdeg_proved`)
  - Theorem 1.1(2b) (`thm_1_1_2b_two_field_recognition_proved`)
  - Theorem 1.1(2c) (`thm_1_1_2c_single_parity_blind_spots_proved`)
  - Theorem 1.1(3) (`thm_1_1_3_all_weight_indep_proved`)
-/

import TwoZeta.Defs.Core
import TwoZeta.Proofs.CarlsonAndFrobenius
import TwoZeta.Proofs.BlockDetAndIdeals

noncomputable section

namespace TwoZeta.Proofs

open scoped BigOperators
open TwoZeta

/-! ### Helper lemmas for `Finsupp.mapDomain` on sum types -/

lemma mapDomain_inl_apply_inl {E₁ E₂ : Type*} (α : E₁ →₀ ℕ) (e₁ : E₁) :
    Finsupp.mapDomain Sum.inl α (Sum.inl e₁ : E₁ ⊕ E₂) = α e₁ := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  unfold Finsupp.sum
  by_cases h : e₁ ∈ α.support
  · rw [Finset.sum_eq_single e₁]
    · simp
    · intro a _ ha
      simp [ha]
    · intro hmem; exact absurd h hmem
  · rw [Finsupp.notMem_support_iff.mp h]
    apply Finset.sum_eq_zero
    intro a ha
    have hne : a ≠ e₁ := fun heq => h (heq ▸ ha)
    simp [hne]

lemma mapDomain_inr_apply_inr {E₁ E₂ : Type*} (β : E₂ →₀ ℕ) (e₂ : E₂) :
    Finsupp.mapDomain Sum.inr β (Sum.inr e₂ : E₁ ⊕ E₂) = β e₂ := by
  classical
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  unfold Finsupp.sum
  by_cases h : e₂ ∈ β.support
  · rw [Finset.sum_eq_single e₂]
    · simp
    · intro a _ ha
      simp [ha]
    · intro hmem; exact absurd h hmem
  · rw [Finsupp.notMem_support_iff.mp h]
    apply Finset.sum_eq_zero
    intro a ha
    have hne : a ≠ e₂ := fun heq => h (heq ▸ ha)
    simp [hne]

lemma mapDomain_inl_apply_inr {E₁ E₂ : Type*} (α : E₁ →₀ ℕ) (e₂ : E₂) :
    Finsupp.mapDomain Sum.inl α (Sum.inr e₂ : E₁ ⊕ E₂) = 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  simp

lemma mapDomain_inr_apply_inl {E₁ E₂ : Type*} (β : E₂ →₀ ℕ) (e₁ : E₁) :
    Finsupp.mapDomain Sum.inr β (Sum.inl e₁ : E₁ ⊕ E₂) = 0 := by
  rw [Finsupp.mapDomain, Finsupp.sum_apply]
  simp

/-! ### 1. Linear Disjointness from Disjoint Algebraically Independent Families -/

lemma linearDisjoint_adjoin_of_algebraicIndependent_sum
    {A B E₁ E₂ : Type*} [Field A] [Field B] [Algebra A B]
    (D₁ : E₁ → B) (D₂ : E₂ → B)
    (hD : AlgebraicIndependent A (Sum.elim D₁ D₂)) :
    (IntermediateField.adjoin A (Set.range D₁)).LinearDisjoint
      (IntermediateField.adjoin A (Set.range D₂)) := by
  classical
  let K₁ := IntermediateField.adjoin A (Set.range D₁)
  let K₂ := IntermediateField.adjoin A (Set.range D₂)
  let b := Module.Basis.ofVectorSpace A K₁
  refine IntermediateField.LinearDisjoint.of_basis_left b ?_
  have hb := b.linearIndependent
  rw [linearIndependent_iff'] at hb ⊢
  intro s c hsum i hi
  have hb_frac : ∀ j : Module.Basis.ofVectorSpaceIndex A K₁, ∃ (p q : MvPolynomial E₁ A),
      MvPolynomial.aeval (R := A) D₁ q ≠ 0 ∧
      (b j : B) = MvPolynomial.aeval (R := A) D₁ p / MvPolynomial.aeval (R := A) D₁ q := by
    intro j
    have hmem : (b j : B) ∈ K₁ := (b j).2
    rw [IntermediateField.mem_adjoin_iff_div] at hmem
    rcases hmem with ⟨x, hx, y, hy, hxy⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx hy
    rcases hx with ⟨p, rfl⟩
    rcases hy with ⟨q, rfl⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hxy
    by_cases hq0 : MvPolynomial.aeval (R := A) D₁ q = 0
    · rw [hq0, div_zero] at hxy
      exact ⟨0, 1, by simp, by simp [hxy]⟩
    · exact ⟨p, q, hq0, hxy⟩
  have hc_frac : ∀ j : Module.Basis.ofVectorSpaceIndex A K₁, ∃ (r t : MvPolynomial E₂ A),
      MvPolynomial.aeval (R := A) D₂ t ≠ 0 ∧
      (c j : B) = MvPolynomial.aeval (R := A) D₂ r / MvPolynomial.aeval (R := A) D₂ t := by
    intro j
    have hmem : (c j : B) ∈ K₂ := (c j).2
    rw [IntermediateField.mem_adjoin_iff_div] at hmem
    rcases hmem with ⟨x, hx, y, hy, hxy⟩
    rw [Algebra.adjoin_range_eq_range_aeval] at hx hy
    rcases hx with ⟨r, rfl⟩
    rcases hy with ⟨t, rfl⟩
    simp only [AlgHom.toRingHom_eq_coe, RingHom.coe_coe] at hxy
    by_cases ht0 : MvPolynomial.aeval (R := A) D₂ t = 0
    · rw [ht0, div_zero] at hxy
      exact ⟨0, 1, by simp, by simp [hxy]⟩
    · exact ⟨r, t, ht0, hxy⟩
  choose p q hq0 hbeq using hb_frac
  choose r t ht0 hceq using hc_frac
  let Q₁ : MvPolynomial E₁ A := ∏ j ∈ s, q j
  let T₂ : MvPolynomial E₂ A := ∏ j ∈ s, t j
  let P : Module.Basis.ofVectorSpaceIndex A K₁ → MvPolynomial E₁ A :=
    fun j => p j * ∏ k ∈ s.erase j, q k
  let R : Module.Basis.ofVectorSpaceIndex A K₁ → MvPolynomial E₂ A :=
    fun j => r j * ∏ k ∈ s.erase j, t k
  have hQ₁_ne : MvPolynomial.aeval (R := A) D₁ Q₁ ≠ 0 := by
    simp only [Q₁, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => hq0 j
  have hT₂_ne : MvPolynomial.aeval (R := A) D₂ T₂ ≠ 0 := by
    simp only [T₂, map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun j _ => ht0 j
  have hP_eq : ∀ j ∈ s,
      MvPolynomial.aeval (R := A) D₁ (P j) = MvPolynomial.aeval (R := A) D₁ Q₁ * (b j : B) := by
    intro j hj
    simp only [P, Q₁, map_mul, map_prod, hbeq j]
    rw [← Finset.mul_prod_erase s (fun k => MvPolynomial.aeval (R := A) D₁ (q k)) hj]
    field_simp [hq0 j]
  have hR_eq : ∀ j ∈ s,
      MvPolynomial.aeval (R := A) D₂ (R j) = MvPolynomial.aeval (R := A) D₂ T₂ * (c j : B) := by
    intro j hj
    simp only [R, T₂, map_mul, map_prod, hceq j]
    rw [← Finset.mul_prod_erase s (fun k => MvPolynomial.aeval (R := A) D₂ (t k)) hj]
    field_simp [ht0 j]
  let F : MvPolynomial (E₁ ⊕ E₂) A :=
    ∑ j ∈ s, MvPolynomial.rename Sum.inl (P j) * MvPolynomial.rename Sum.inr (R j)
  have hF_eval : MvPolynomial.aeval (R := A) (Sum.elim D₁ D₂) F = 0 := by
    simp only [F, map_sum, map_mul, MvPolynomial.aeval_rename]
    have hcomp1 : Sum.elim D₁ D₂ ∘ Sum.inl = D₁ := by ext x; rfl
    have hcomp2 : Sum.elim D₁ D₂ ∘ Sum.inr = D₂ := by ext x; rfl
    rw [hcomp1, hcomp2]
    calc
      ∑ j ∈ s, MvPolynomial.aeval (R := A) D₁ (P j) * MvPolynomial.aeval (R := A) D₂ (R j)
          = ∑ j ∈ s, (MvPolynomial.aeval (R := A) D₁ Q₁ * (b j : B)) *
              (MvPolynomial.aeval (R := A) D₂ T₂ * (c j : B)) := by
              refine Finset.sum_congr rfl fun j hj => by rw [hP_eq j hj, hR_eq j hj]
      _ = MvPolynomial.aeval (R := A) D₁ Q₁ * MvPolynomial.aeval (R := A) D₂ T₂ *
            ∑ j ∈ s, (c j : B) * (b j : B) := by
              rw [Finset.mul_sum]
              refine Finset.sum_congr rfl fun j _ => by ring
      _ = 0 := by
              have hsum' : ∑ j ∈ s, (c j : B) * (b j : B) = 0 := by
                simpa [Algebra.smul_def] using hsum
              rw [hsum', mul_zero]
  have hF0 : F = 0 := algebraicIndependent_iff_injective_aeval.mp hD (by simpa using hF_eval)
  have hR0 : ∀ j ∈ s, R j = 0 := by
    have hcoeff_zero : ∀ (β : E₂ →₀ ℕ) (j : Module.Basis.ofVectorSpaceIndex A K₁),
        j ∈ s → (R j).coeff β = 0 := by
      intro β
      have hP_sum : ∑ j ∈ s, (R j).coeff β • P j = 0 := by
        ext α
        rw [MvPolynomial.coeff_sum]
        have hzero_rhs : (0 : MvPolynomial E₁ A).coeff α = 0 := rfl
        rw [hzero_rhs]
        let αβ : E₁ ⊕ E₂ →₀ ℕ := Finsupp.mapDomain Sum.inl α + Finsupp.mapDomain Sum.inr β
        have hFαβ : F.coeff αβ = 0 := by rw [hF0]; rfl
        have hslice : F.coeff αβ =
            ∑ j ∈ s, (P j).coeff α * (R j).coeff β := by
          simp only [F, MvPolynomial.coeff_sum]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [MvPolynomial.coeff_mul]
          rw [Finset.sum_eq_single (Finsupp.mapDomain Sum.inl α, Finsupp.mapDomain Sum.inr β)]
          · simp only [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective,
              MvPolynomial.coeff_rename_mapDomain _ Sum.inr_injective]
          · rintro ⟨a, b'⟩ hab hne
            by_cases ha : ∀ e₂, a (Sum.inr e₂) = 0
            · by_cases hb' : ∀ e₁, b' (Sum.inl e₁) = 0
              · exfalso
                apply hne
                have hsum_ab := Finset.mem_antidiagonal.mp hab
                ext x
                · rcases x with e₁ | e₂
                  · have hx := congrFun (congrArg DFunLike.coe hsum_ab) (Sum.inl e₁)
                    simp only [αβ, Finsupp.coe_add, Pi.add_apply, hb' e₁, add_zero,
                      mapDomain_inr_apply_inl] at hx
                    exact hx
                  · rw [ha e₂, mapDomain_inl_apply_inr]
                · rcases x with e₁ | e₂
                  · rw [hb' e₁, mapDomain_inr_apply_inl]
                  · have hx := congrFun (congrArg DFunLike.coe hsum_ab) (Sum.inr e₂)
                    simp only [αβ, Finsupp.coe_add, Pi.add_apply, ha e₂, zero_add,
                      mapDomain_inl_apply_inr] at hx
                    exact hx
              · push Not at hb'
                rcases hb' with ⟨e₁, he₁⟩
                have h0 : (MvPolynomial.rename Sum.inr (R j)).coeff b' = 0 := by
                  rw [MvPolynomial.coeff_rename_eq_zero]
                  intro d hd
                  have := congrFun (congrArg DFunLike.coe hd) (Sum.inl e₁)
                  rw [mapDomain_inr_apply_inl] at this
                  exact absurd this.symm he₁
                rw [h0, mul_zero]
            · push Not at ha
              rcases ha with ⟨e₂, he₂⟩
              have h0 : (MvPolynomial.rename Sum.inl (P j)).coeff a = 0 := by
                rw [MvPolynomial.coeff_rename_eq_zero]
                intro d hd
                have := congrFun (congrArg DFunLike.coe hd) (Sum.inr e₂)
                rw [mapDomain_inl_apply_inr] at this
                exact absurd this.symm he₂
              rw [h0, zero_mul]
          · intro hmem
            exfalso
            apply hmem
            rw [Finset.mem_antidiagonal]
        rw [hslice] at hFαβ
        simpa [MvPolynomial.coeff_smul, smul_eq_mul, mul_comm] using hFαβ
      have hb_sum : ∑ j ∈ s, (R j).coeff β • b j = 0 := by
        apply Subtype.ext
        have h1 : MvPolynomial.aeval (R := A) D₁ (∑ j ∈ s, (R j).coeff β • P j) = 0 := by
          rw [hP_sum, map_zero]
        simp only [map_sum, Algebra.smul_def, map_mul, AlgHom.commutes] at h1
        have h2 : MvPolynomial.aeval (R := A) D₁ Q₁ *
            (∑ j ∈ s, algebraMap A B ((R j).coeff β) * (b j : B)) = 0 := by
          rw [Finset.mul_sum, ← h1]
          refine Finset.sum_congr rfl fun j hj => ?_
          rw [hP_eq j hj]
          ring
        have h3 := (mul_eq_zero.mp h2).resolve_left hQ₁_ne
        simpa [Submodule.coe_sum, Algebra.smul_def] using h3
      exact hb s (fun j => (R j).coeff β) hb_sum
    intro j hj
    ext β
    exact hcoeff_zero β j hj
  have hRi0 : MvPolynomial.aeval (R := A) D₂ (R i) = 0 := by
    rw [hR0 i hi, map_zero]
  rw [hR_eq i hi] at hRi0
  exact Subtype.ext ((mul_eq_zero.mp hRi0).resolve_left hT₂_ne)

/-! ### 2. Scaled Binomial Ideal & Adjoin Invariance under Nonzero Scalars -/

lemma adjoin_range_smul_units {A B ι : Type*} [Field A] [Field B] [Algebra A B]
    (a : ι → Aˣ) (M : ι → B) :
    IntermediateField.adjoin A (Set.range (fun j : ι => algebraMap A B (a j : A) * M j)) =
      IntermediateField.adjoin A (Set.range M) := by
  apply le_antisymm
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin A _ ⟨j, rfl⟩)
  · rw [IntermediateField.adjoin_le_iff]
    rintro _ ⟨j, rfl⟩
    have ha : (a j : A) ≠ 0 := Units.ne_zero (a j)
    have hmul : M j = algebraMap A B ((a j : A)⁻¹) * (algebraMap A B (a j : A) * M j) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ ha, map_one, one_mul]
    rw [hmul]
    exact mul_mem (IntermediateField.algebraMap_mem _ _)
      (IntermediateField.subset_adjoin A _ ⟨j, rfl⟩)

lemma relIdeal_smul_units {A B ι E : Type*} [Field A] [CommRing B] [Algebra A B]
    [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
    (D : E → B) (hD : AlgebraicIndependent A D) (a : ι → Aˣ) (u : ι → E → ℕ) :
    relIdeal A (fun j : ι => algebraMap A B (a j : A) * monProd D (u j)) =
      scaledBinomialIdeal A a u := by
  let scale : MvPolynomial ι A →ₐ[A] MvPolynomial ι A :=
    MvPolynomial.aeval (fun j : ι => MvPolynomial.C (a j : A) * MvPolynomial.X j)
  let unscale : MvPolynomial ι A →ₐ[A] MvPolynomial ι A :=
    MvPolynomial.aeval (fun j : ι => MvPolynomial.C ((a j : A)⁻¹) * MvPolynomial.X j)
  have hsu : scale.comp unscale = AlgHom.id A (MvPolynomial ι A) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, scale, unscale, MvPolynomial.aeval_X, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ (Units.ne_zero (a j)), map_one, one_mul]
  have hus : unscale.comp scale = AlgHom.id A (MvPolynomial ι A) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp only [AlgHom.comp_apply, AlgHom.id_apply, scale, unscale, MvPolynomial.aeval_X, map_mul,
      MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
    rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (Units.ne_zero (a j)), map_one, one_mul]
  have hcomp : (MvPolynomial.aeval (R := A) (fun j : ι => monProd D (u j))).comp scale =
      MvPolynomial.aeval (R := A) (fun j : ι => algebraMap A B (a j : A) * monProd D (u j)) := by
    apply MvPolynomial.algHom_ext
    intro j
    simp [scale]
  have hunscale_mon : ∀ (α : ι →₀ ℕ),
      unscale (MvPolynomial.monomial α (1 : A)) =
        MvPolynomial.monomial α (∏ j : ι, ((a j : A)⁻¹) ^ α j) := by
    intro α
    rw [MvPolynomial.aeval_monomial]
    simp only [map_one, one_mul, MvPolynomial.monomial_eq]
    rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
      Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    simp only [mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
  have hmem : ∀ P : MvPolynomial ι A,
      P ∈ relIdeal A (fun j : ι => algebraMap A B (a j : A) * monProd D (u j)) ↔
        scale P ∈ binomialIdeal A u := by
    intro P
    rw [← binomialIdeal_eq_relIdeal D hD u]
    change MvPolynomial.aeval (R := A) (fun j : ι => algebraMap A B (a j : A) * monProd D (u j)) P = 0 ↔
      MvPolynomial.aeval (R := A) (fun j : ι => monProd D (u j)) (scale P) = 0
    rw [← hcomp, AlgHom.comp_apply]
  apply le_antisymm
  · intro P hP
    have hsp : scale P ∈ binomialIdeal A u := (hmem P).mp hP
    have hPeq : P = unscale (scale P) := (AlgHom.congr_fun hus P).symm
    rw [hPeq]
    refine Submodule.span_induction (p := fun Q _ => unscale Q ∈ scaledBinomialIdeal A a u)
      ?_ ?_ ?_ ?_ hsp
    · rintro Q ⟨α, β, hαβ, rfl⟩
      rw [map_sub, hunscale_mon, hunscale_mon]
      exact Ideal.subset_span ⟨α, β, hαβ, rfl⟩
    · simp
    · intro Q₁ Q₂ _ _ h₁ h₂
      rw [map_add]
      exact Ideal.add_mem _ h₁ h₂
    · intro R Q _ hQ
      rw [smul_eq_mul, map_mul]
      exact Ideal.mul_mem_left _ _ hQ
  · rw [scaledBinomialIdeal, Ideal.span_le]
    rintro p ⟨α, β, hαβ, rfl⟩
    change _ ∈ relIdeal A (fun j : ι => algebraMap A B (a j : A) * monProd D (u j))
    rw [hmem]
    have h1 : scale (MvPolynomial.monomial α (∏ j : ι, ((a j : A)⁻¹) ^ α j) -
        MvPolynomial.monomial β (∏ j : ι, ((a j : A)⁻¹) ^ β j)) =
        MvPolynomial.monomial α (1 : A) - MvPolynomial.monomial β (1 : A) := by
      rw [← hunscale_mon α, ← hunscale_mon β, ← map_sub]
      exact AlgHom.congr_fun hsu _
    rw [h1]
    exact Ideal.subset_span ⟨α, β, hαβ, rfl⟩

/-! ### 3. Theorem 1.1(1): Multi-Weight Trdeg, Scaled Binomial Ideal, & Linear Disjointness -/

theorem thm_1_1_1_multi_weight_ideal_trdeg_disjoint_proved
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
        S.dimFixed (H j) ρ.1) : Cardinal)) := by
  classical
  intro S_wt
  let E_P := (n : S_wt) × { ρ : S.Irrep // 0 < S.mult n.1 ρ }
  let D_P : E_P → B := fun e => S.D e.1.1 e.2
  have hS_ge2 : ∀ n : S_wt, 2 ≤ n.1 := by
    intro ⟨n, hn⟩
    rcases Finset.mem_image.mp hn with ⟨x, hx, rfl⟩
    exact hP x hx
  have hD_P : AlgebraicIndependent A D_P := by
    let emb : E_P → (n : { n : ℕ // 1 ≤ n }) × { ρ : S.Irrep // 0 < S.mult n.1 ρ } :=
      fun e => ⟨⟨e.1.1, le_trans (by decide : 1 ≤ 2) (hS_ge2 e.1)⟩, e.2⟩
    have hemb : Function.Injective emb := by
      rintro ⟨⟨n₁, hn₁⟩, ρ₁⟩ ⟨⟨n₂, hn₂⟩, ρ₂⟩ h
      have hn : n₁ = n₂ := congrArg (fun p => p.1.1) h
      subst hn
      have hρ : ρ₁ = ρ₂ := by simpa [emb] using h
      subst hρ
      rfl
    exact S.hD_indep.comp emb hemb
  let u_P : P → E_P → ℕ := fun x e =>
    if x.1.2 = e.1.1 then S.dimFixed (H x.1.1) e.2.1 else 0
  have hzeta_eq : (fun x : P => S.zetaVal (H x.1.1) x.1.2) =
      (fun x : P => algebraMap A B (S.aVal (H x.1.1) x.1.2 : A) * monProd D_P (u_P x)) := by
    ext x
    rw [S.hzetaVal_eq (H x.1.1) x.1.2 (hP x.1 x.2)]
    congr 1
    unfold monProd
    rw [Fintype.prod_sigma]
    have hx_mem : x.1.2 ∈ S_wt := Finset.mem_image.mpr ⟨x.1, x.2, rfl⟩
    rw [Finset.prod_eq_single (⟨x.1.2, hx_mem⟩ : S_wt)]
    · refine Finset.prod_congr rfl fun ρ _ => by simp [D_P, u_P]
    · intro n _ hn
      have hne : x.1.2 ≠ n.1 := fun h => hn (Subtype.ext h.symm)
      simp [u_P, hne]
    · intro h
      exact absurd (Finset.mem_univ _) h
  -- Direct sum splitting of `expRank u_P` across weights `n ∈ S_wt` via `LinearEquiv` with Pi!
  have hexpRank_split : expRank u_P =
      ∑ n ∈ S_wt,
        Module.finrank ℚ (Submodule.span ℚ
          (Set.range (fun x : { x : P // x.1.2 = n } =>
            fun ρ : { ρ : S.Irrep // 0 < S.mult n ρ } => (S.dimFixed (H x.1.1.1) ρ.1 : ℚ)))) := by
    let V : S_wt → Type _ := fun n => { ρ : S.Irrep // 0 < S.mult n.1 ρ } → ℚ
    let Sn : (n : S_wt) → Submodule ℚ (V n) := fun n =>
      Submodule.span ℚ (Set.range (fun x : { x : P // x.1.2 = n.1 } =>
        fun ρ : { ρ : S.Irrep // 0 < S.mult n.1 ρ } => (S.dimFixed (H x.1.1.1) ρ.1 : ℚ)))
    let ePi : (E_P → ℚ) ≃ₗ[ℚ] ((n : S_wt) → V n) :=
      { toFun := fun f n ρ => f ⟨n, ρ⟩
        invFun := fun g e => g e.1 e.2
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hmap_eq : (Submodule.span ℚ (Set.range (fun x : P => fun e : E_P => (u_P x e : ℚ)))).map
        ePi.toLinearMap = Submodule.pi Set.univ (fun n : S_wt => Sn n) := by
      apply le_antisymm
      · rw [Submodule.map_le_iff_le_comap, Submodule.span_le]
        rintro _ ⟨x, rfl⟩
        intro n _
        by_cases hxn : x.1.2 = n.1
        · change (fun ρ => (u_P x ⟨n, ρ⟩ : ℚ)) ∈ Sn n
          have hrew : (fun ρ => (u_P x ⟨n, ρ⟩ : ℚ)) =
              (fun ρ => (S.dimFixed (H x.1.1) ρ.1 : ℚ)) := by
            ext ρ; simp [u_P, hxn]
          rw [hrew]
          exact Submodule.subset_span ⟨⟨x, hxn⟩, rfl⟩
        · change (fun ρ => (u_P x ⟨n, ρ⟩ : ℚ)) ∈ Sn n
          have hrew : (fun ρ => (u_P x ⟨n, ρ⟩ : ℚ)) = 0 := by
            ext ρ; simp [u_P, hxn]
          rw [hrew]
          exact Submodule.zero_mem _
      · intro g hg
        have hg_sum : g = ∑ n : S_wt, Pi.single n (g n) := by
          ext n ρ
          simp [Finset.sum_apply]
        rw [hg_sum]
        refine Submodule.sum_mem _ fun n _ => ?_
        have hgn : g n ∈ Sn n := hg n trivial
        refine Submodule.span_induction
          (p := fun w _ => Pi.single n w ∈ (Submodule.span ℚ
            (Set.range (fun x : P => fun e : E_P => (u_P x e : ℚ)))).map ePi.toLinearMap)
          ?_ ?_ ?_ ?_ hgn
        · rintro _ ⟨x, rfl⟩
          refine ⟨fun e : E_P => (u_P x.1 e : ℚ), Submodule.subset_span ⟨x.1, rfl⟩, ?_⟩
          ext m ρ
          by_cases hm : m = n
          · subst hm; simp [ePi, u_P, x.2]
          · have hne : x.1.1.2 ≠ m.1 := by rw [x.2]; exact fun h => hm (Subtype.ext h.symm)
            simp [ePi, u_P, hm, hne]
            rfl
        · rw [Pi.single_zero]; exact Submodule.zero_mem _
        · intro a b _ _ ha hb
          rw [Pi.single_add]; exact Submodule.add_mem _ ha hb
        · intro c a _ ha
          rw [Pi.single_smul]; exact Submodule.smul_mem _ _ ha
    unfold expRank
    rw [(ePi.submoduleMap
      (Submodule.span ℚ (Set.range (fun j : P => fun e : E_P => (u_P j e : ℚ))))).finrank_eq,
      hmap_eq]
    let eSub : (Submodule.pi Set.univ (fun n : S_wt => Sn n)) ≃ₗ[ℚ] ((n : S_wt) → Sn n) :=
      { toFun := fun g n => ⟨g.1 n, g.2 n trivial⟩
        invFun := fun h => ⟨fun n => (h n).1, fun n _ => (h n).2⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    rw [eSub.finrank_eq, Module.finrank_pi_fintype, ← Finset.sum_attach S_wt]
    rfl
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hzeta_eq, adjoin_range_smul_units]
    rw [(lem_4_1_monomial_binomial_ideal_and_trdeg_proved D_P hD_P u_P).2, hexpRank_split]
    push_cast
    rfl
  · rw [hzeta_eq]
    exact relIdeal_smul_units D_P hD_P (fun x : P => S.aVal (H x.1.1) x.1.2) u_P
  · -- Linear disjointness of weight-1 regulators from all weight-`≥ 2` zeta values
    let E₁ := { ρ : S.Irrep // 0 < S.mult 1 ρ }
    let E₂ := (n : { n : ℕ // 2 ≤ n }) × { ρ : S.Irrep // 0 < S.mult n.1 ρ }
    let D₁ : E₁ → B := fun ρ => S.D 1 ρ
    let D₂ : E₂ → B := fun p => S.D p.1.1 p.2
    have hD12 : AlgebraicIndependent A (Sum.elim D₁ D₂) := by
      let emb : E₁ ⊕ E₂ → (n : { n : ℕ // 1 ≤ n }) × { ρ : S.Irrep // 0 < S.mult n.1 ρ } :=
        Sum.elim (fun ρ => ⟨⟨1, le_rfl⟩, ρ⟩)
          (fun p => ⟨⟨p.1.1, le_trans (by decide : 1 ≤ 2) p.1.2⟩, p.2⟩)
      have hemb : Function.Injective emb := by
        rintro (ρ₁ | ⟨⟨n₁, hn₁⟩, ρ₁⟩) (ρ₂ | ⟨⟨n₂, hn₂⟩, ρ₂⟩) h
        · injection h with _ hρ'
          rw [hρ']
        · have h1 : (1 : ℕ) = n₂ := congrArg (fun p => p.1.1) h
          omega
        · have h1 : n₁ = 1 := congrArg (fun p => p.1.1) h
          omega
        · have hn : n₁ = n₂ := congrArg (fun p => p.1.1) h
          subst hn
          injection h with _ hρ'
          dsimp only at hρ'
          rw [hρ']
      have hfun : Sum.elim D₁ D₂ =
          (fun p : (n : { n : ℕ // 1 ≤ n }) × { ρ : S.Irrep // 0 < S.mult n.1 ρ } => S.D p.1.1 p.2) ∘ emb := by
        ext (ρ | p) <;> rfl
      rw [hfun]
      exact S.hD_indep.comp emb hemb
    have hdisj : (IntermediateField.adjoin A (Set.range D₁)).LinearDisjoint
        (IntermediateField.adjoin A (Set.range D₂)) :=
      linearDisjoint_adjoin_of_algebraicIndependent_sum D₁ D₂ hD12
    have hle1 : IntermediateField.adjoin A (Set.range (fun j : Fin r => S.regVal (H j))) ≤
        IntermediateField.adjoin A (Set.range D₁) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, rfl⟩
      dsimp only
      rw [S.hregVal_eq (H j)]
      refine mul_mem (IntermediateField.algebraMap_mem _ _) (prod_mem fun ρ _ => ?_)
      exact pow_mem (IntermediateField.subset_adjoin A _ (Set.mem_range_self ρ)) _
    have hle2 : IntermediateField.adjoin A
        { z : B | ∃ (j : Fin r) (n : ℕ), 2 ≤ n ∧ z = S.zetaVal (H j) n } ≤
        IntermediateField.adjoin A (Set.range D₂) := by
      rw [IntermediateField.adjoin_le_iff]
      rintro _ ⟨j, n, hn, rfl⟩
      rw [S.hzetaVal_eq (H j) n hn]
      refine mul_mem (IntermediateField.algebraMap_mem _ _) (prod_mem fun ρ _ => ?_)
      exact pow_mem (IntermediateField.subset_adjoin A _ (Set.mem_range_self (⟨⟨n, hn⟩, ρ⟩ : E₂))) _
    exact hdisj.of_le hle1 hle2
  · let D₁ : { ρ : S.Irrep // 0 < S.mult 1 ρ } → B := fun ρ => S.D 1 ρ
    have hD₁ : AlgebraicIndependent A D₁ := by
      let emb : { ρ : S.Irrep // 0 < S.mult 1 ρ } →
          (n : { n : ℕ // 1 ≤ n }) × { ρ : S.Irrep // 0 < S.mult n.1 ρ } :=
        fun ρ => ⟨⟨1, le_rfl⟩, ρ⟩
      have hemb : Function.Injective emb := by
        intro ρ₁ ρ₂ h
        injection h with _ hρ'
      exact S.hD_indep.comp emb hemb
    have hreg : (fun j : Fin r => S.regVal (H j)) =
        (fun j : Fin r => algebraMap A B (S.bVal (H j) : A) *
          monProd D₁ (fun ρ => S.dimFixed (H j) ρ.1)) := by
      ext j
      exact S.hregVal_eq (H j)
    rw [hreg, adjoin_range_smul_units]
    exact (lem_4_1_monomial_binomial_ideal_and_trdeg_proved D₁ hD₁
      (fun j ρ => S.dimFixed (H j) ρ.1)).2

/-! ### 4. Theorem 1.1(2a): Exact Scalar Cancellation, Ideal Equality, and Two-Value Trdeg -/

lemma twoVal_D_indep {A B G : Type*} [Field A] [Field B] [Algebra A B] [Group G] [Fintype G]
    (S : ZetaFactorizationSystem A B G)
    {p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hp : Even p) (hq : Odd q) :
    AlgebraicIndependent A
      (Sum.elim (S.D p) (S.D q) :
        { ρ : S.Irrep // 0 < S.mult p ρ } ⊕ { ρ : S.Irrep // 0 < S.mult q ρ } → B) := by
  have hpq : p ≠ q := by
    intro h
    subst h
    exact (Nat.not_odd_iff_even.mpr hp) hq
  let emb : { ρ : S.Irrep // 0 < S.mult p ρ } ⊕ { ρ : S.Irrep // 0 < S.mult q ρ } →
      (n : { n : ℕ // 1 ≤ n }) × { ρ : S.Irrep // 0 < S.mult n.1 ρ } :=
    Sum.elim (fun ρ => ⟨⟨p, by omega⟩, ρ⟩) (fun ρ => ⟨⟨q, by omega⟩, ρ⟩)
  have hemb : Function.Injective emb := by
    rintro (ρ₁ | ρ₁) (ρ₂ | ρ₂) h
    · injection h with _ hρ'
      rw [hρ']
    · exact absurd (congrArg (fun x => x.1.1) h) hpq
    · exact absurd (congrArg (fun x => x.1.1) h).symm hpq
    · injection h with _ hρ'
      rw [hρ']
  have hfun : Sum.elim (S.D p) (S.D q) =
      (fun x : (n : { n : ℕ // 1 ≤ n }) × { ρ : S.Irrep // 0 < S.mult n.1 ρ } => S.D x.1.1 x.2) ∘ emb := by
    ext (ρ | ρ) <;> rfl
  rw [hfun]
  exact S.hD_indep.comp emb hemb

lemma twoVal_eq_mul_monProd {A B G : Type*} [Field A] [Field B] [Algebra A B] [Group G] [Fintype G]
    (S : ZetaFactorizationSystem A B G)
    {p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (H : Subgroup G) :
    S.twoVal p q H =
      algebraMap A B ((S.aVal H p * S.aVal H q : Aˣ) : A) *
        monProd (Sum.elim (S.D p) (S.D q)) (S.twoValExp p q H) := by
  unfold ZetaFactorizationSystem.twoVal monProd
  rw [S.hzetaVal_eq H p hp2, S.hzetaVal_eq H q hq2, Fintype.prod_sum_type]
  simp only [Units.val_mul, map_mul, Sum.elim_inl, Sum.elim_inr, ZetaFactorizationSystem.twoValExp]
  ring

lemma twoValExp_collision_iff_all_irrep {A B G ι : Type*} [Field A] [Field B] [Algebra A B]
    [Group G] [Fintype G] [Fintype ι]
    (S : ZetaFactorizationSystem A B G)
    {p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hp : Even p) (hq : Odd q)
    (H : ι → Subgroup G) (α β : ι → ℕ) :
    (∀ e, ∑ j : ι, α j * S.twoValExp p q (H j) e = ∑ j : ι, β j * S.twoValExp p q (H j) e) ↔
      (∀ ρ : S.Irrep, ∑ j : ι, α j * S.dimFixed (H j) ρ = ∑ j : ι, β j * S.dimFixed (H j) ρ) := by
  constructor
  · intro h ρ
    have hsum : S.mult p ρ + S.mult q ρ = S.irrepDim ρ := S.hmult_parity hp2 hq2 hp hq ρ
    have hpos : 0 < S.irrepDim ρ := S.hirrepDim_pos ρ
    have hor : 0 < S.mult p ρ ∨ 0 < S.mult q ρ := by omega
    rcases hor with hpρ | hqρ
    · exact h (Sum.inl ⟨ρ, hpρ⟩)
    · exact h (Sum.inr ⟨ρ, hqρ⟩)
  · intro h e
    cases e with
    | inl ρ => exact h ρ.1
    | inr ρ => exact h ρ.1

theorem thm_1_1_2a_exact_ideal_and_trdeg_proved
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
      (Module.finrank ℚ (Submodule.span ℚ (Set.range (fun j : Fin r => permChar (H j)))) : Cardinal)) := by
  classical
  let D_pq := (Sum.elim (S.D p) (S.D q) :
    { ρ : S.Irrep // 0 < S.mult p ρ } ⊕ { ρ : S.Irrep // 0 < S.mult q ρ } → B)
  have hD_pq : AlgebraicIndependent A D_pq := twoVal_D_indep S hp2 hq2 hp hq
  let c : Fin r → Aˣ := fun j => S.aVal (H j) p * S.aVal (H j) q
  have hZ : (fun j : Fin r => S.twoVal p q (H j)) =
      (fun j : Fin r => algebraMap A B (c j : A) * monProd D_pq (S.twoValExp p q (H j))) := by
    ext j
    exact twoVal_eq_mul_monProd S hp2 hq2 (H j)
  have hcancel : ∀ α β : Fin r → ℕ,
      (∀ e, ∑ j : Fin r, α j * S.twoValExp p q (H j) e =
            ∑ j : Fin r, β j * S.twoValExp p q (H j) e) →
      ∏ j : Fin r, (c j : A) ^ α j = ∏ j : Fin r, (c j : A) ^ β j := by
    intro α β hcoll
    have hall : ∀ ρ : S.Irrep,
        ∑ j : Fin r, α j * S.dimFixed (H j) ρ = ∑ j : Fin r, β j * S.dimFixed (H j) ρ :=
      (twoValExp_collision_iff_all_irrep S hp2 hq2 hp hq H α β).mp hcoll
    have hfn_eq : ∏ j : Fin r, S.zetaFn (H j) ^ α j = ∏ j : Fin r, S.zetaFn (H j) ^ β j := by
      simp_rw [S.hzetaFn_eq, ← Finset.prod_pow]
      rw [Finset.prod_comm, Finset.prod_comm (f := fun j ρ => (S.artinL ρ ^ S.dimFixed (H j) ρ) ^ β j)]
      refine Finset.prod_congr rfl fun ρ _ => ?_
      have h1 : ∏ j : Fin r, (S.artinL ρ ^ S.dimFixed (H j) ρ) ^ α j =
          S.artinL ρ ^ ∑ j : Fin r, α j * S.dimFixed (H j) ρ := by
        calc
          ∏ j : Fin r, (S.artinL ρ ^ S.dimFixed (H j) ρ) ^ α j =
              ∏ j : Fin r, S.artinL ρ ^ (α j * S.dimFixed (H j) ρ) :=
            Finset.prod_congr rfl fun j _ => by rw [← pow_mul, mul_comm]
          _ = S.artinL ρ ^ ∑ j : Fin r, α j * S.dimFixed (H j) ρ := Finset.prod_pow_eq_pow_sum _ _ _
      have h2 : ∏ j : Fin r, (S.artinL ρ ^ S.dimFixed (H j) ρ) ^ β j =
          S.artinL ρ ^ ∑ j : Fin r, β j * S.dimFixed (H j) ρ := by
        calc
          ∏ j : Fin r, (S.artinL ρ ^ S.dimFixed (H j) ρ) ^ β j =
              ∏ j : Fin r, S.artinL ρ ^ (β j * S.dimFixed (H j) ρ) :=
            Finset.prod_congr rfl fun j _ => by rw [← pow_mul, mul_comm]
          _ = S.artinL ρ ^ ∑ j : Fin r, β j * S.dimFixed (H j) ρ := Finset.prod_pow_eq_pow_sum _ _ _
      rw [h1, h2, hall ρ]
    have hp_val : ∏ j : Fin r, S.zetaVal (H j) p ^ α j = ∏ j : Fin r, S.zetaVal (H j) p ^ β j := by
      have := congrArg (S.evalAt p) hfn_eq
      simpa only [map_prod, map_pow, S.hevalAt p hp2] using this
    have hq_val : ∏ j : Fin r, S.zetaVal (H j) q ^ α j = ∏ j : Fin r, S.zetaVal (H j) q ^ β j := by
      have := congrArg (S.evalAt q) hfn_eq
      simpa only [map_prod, map_pow, S.hevalAt q hq2] using this
    have hZ_eq : ∏ j : Fin r, S.twoVal p q (H j) ^ α j = ∏ j : Fin r, S.twoVal p q (H j) ^ β j := by
      simp only [ZetaFactorizationSystem.twoVal, mul_pow, Finset.prod_mul_distrib, hp_val, hq_val]
    have hmon_eq :
        ∏ j : Fin r, monProd D_pq (S.twoValExp p q (H j)) ^ α j =
        ∏ j : Fin r, monProd D_pq (S.twoValExp p q (H j)) ^ β j := by
      simp only [monProd]
      simp_rw [← Finset.prod_pow]
      rw [Finset.prod_comm, Finset.prod_comm (f := fun j e => (D_pq e ^ S.twoValExp p q (H j) e) ^ β j)]
      refine Finset.prod_congr rfl fun e _ => ?_
      have h1 : ∏ j : Fin r, (D_pq e ^ S.twoValExp p q (H j) e) ^ α j =
          D_pq e ^ ∑ j : Fin r, α j * S.twoValExp p q (H j) e := by
        calc
          ∏ j : Fin r, (D_pq e ^ S.twoValExp p q (H j) e) ^ α j =
              ∏ j : Fin r, D_pq e ^ (α j * S.twoValExp p q (H j) e) :=
            Finset.prod_congr rfl fun j _ => by rw [← pow_mul, mul_comm]
          _ = D_pq e ^ ∑ j : Fin r, α j * S.twoValExp p q (H j) e := Finset.prod_pow_eq_pow_sum _ _ _
      have h2 : ∏ j : Fin r, (D_pq e ^ S.twoValExp p q (H j) e) ^ β j =
          D_pq e ^ ∑ j : Fin r, β j * S.twoValExp p q (H j) e := by
        calc
          ∏ j : Fin r, (D_pq e ^ S.twoValExp p q (H j) e) ^ β j =
              ∏ j : Fin r, D_pq e ^ (β j * S.twoValExp p q (H j) e) :=
            Finset.prod_congr rfl fun j _ => by rw [← pow_mul, mul_comm]
          _ = D_pq e ^ ∑ j : Fin r, β j * S.twoValExp p q (H j) e := Finset.prod_pow_eq_pow_sum _ _ _
      rw [h1, h2, hcoll e]
    have hmon_ne : (∏ j : Fin r, monProd D_pq (S.twoValExp p q (H j)) ^ α j) ≠ 0 := by
      refine Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ ?_
      refine Finset.prod_ne_zero_iff.mpr fun e _ => pow_ne_zero _ (hD_pq.ne_zero e)
    have hZ_lhs : ∏ j : Fin r, S.twoVal p q (H j) ^ α j =
        algebraMap A B (∏ j : Fin r, (c j : A) ^ α j) *
          ∏ j : Fin r, monProd D_pq (S.twoValExp p q (H j)) ^ α j := by
      have hrew : ∀ j : Fin r, S.twoVal p q (H j) =
          algebraMap A B (c j : A) * monProd D_pq (S.twoValExp p q (H j)) := fun j => congrFun hZ j
      simp_rw [hrew, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
    have hZ_rhs : ∏ j : Fin r, S.twoVal p q (H j) ^ β j =
        algebraMap A B (∏ j : Fin r, (c j : A) ^ β j) *
          ∏ j : Fin r, monProd D_pq (S.twoValExp p q (H j)) ^ β j := by
      have hrew : ∀ j : Fin r, S.twoVal p q (H j) =
          algebraMap A B (c j : A) * monProd D_pq (S.twoValExp p q (H j)) := fun j => congrFun hZ j
      simp_rw [hrew, mul_pow, Finset.prod_mul_distrib, map_prod, map_pow]
    rw [hZ_lhs, hZ_rhs, ← hmon_eq] at hZ_eq
    exact (algebraMap A B).injective (mul_right_cancel₀ hmon_ne hZ_eq)
  have hideal : relIdeal A (fun j : Fin r => S.twoVal p q (H j)) =
      relIdeal A (fun j : Fin r => S.zetaFn (H j)) := by
    have hfn_bin : relIdeal A (fun j : Fin r => S.zetaFn (H j)) =
        binomialIdeal A (fun j : Fin r => S.twoValExp p q (H j)) := by
      have hmon : (fun j : Fin r => S.zetaFn (H j)) =
          (fun j : Fin r => monProd S.artinL (fun ρ : S.Irrep => S.dimFixed (H j) ρ)) := by
        ext j; exact S.hzetaFn_eq (H j)
      rw [hmon, binomialIdeal_eq_relIdeal S.artinL S.hartinL_indep]
      unfold binomialIdeal
      congr 1
      ext p
      simp only [Set.mem_ofPred_eq]
      constructor <;> rintro ⟨α, β, hαβ, rfl⟩
      · exact ⟨α, β, (twoValExp_collision_iff_all_irrep S hp2 hq2 hp hq H α β).mpr hαβ, rfl⟩
      · exact ⟨α, β, (twoValExp_collision_iff_all_irrep S hp2 hq2 hp hq H α β).mp hαβ, rfl⟩
    rw [hfn_bin, hZ, relIdeal_smul_units D_pq hD_pq c (fun j => S.twoValExp p q (H j))]
    apply le_antisymm
    · rw [scaledBinomialIdeal, Ideal.span_le]
      rintro P ⟨α, β, hαβ, rfl⟩
      have hc_eq : (∏ j : Fin r, ((c j : A)⁻¹) ^ α j) = (∏ j : Fin r, ((c j : A)⁻¹) ^ β j) := by
        simp_rw [inv_pow]
        rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib]
        exact congrArg Inv.inv (hcancel (fun j => α j) (fun j => β j) hαβ)
      rw [hc_eq]
      have hrew : MvPolynomial.monomial α (∏ j : Fin r, ((c j : A)⁻¹) ^ β j) -
          MvPolynomial.monomial β (∏ j : Fin r, ((c j : A)⁻¹) ^ β j) =
          MvPolynomial.C (∏ j : Fin r, ((c j : A)⁻¹) ^ β j) *
            (MvPolynomial.monomial α (1 : A) - MvPolynomial.monomial β (1 : A)) := by
        rw [mul_sub, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial]
        simp
      rw [hrew]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨α, β, hαβ, rfl⟩)
    · rw [binomialIdeal, Ideal.span_le]
      rintro P ⟨α, β, hαβ, rfl⟩
      have hc_eq : (∏ j : Fin r, ((c j : A)⁻¹) ^ α j) = (∏ j : Fin r, ((c j : A)⁻¹) ^ β j) := by
        simp_rw [inv_pow]
        rw [Finset.prod_inv_distrib, Finset.prod_inv_distrib]
        exact congrArg Inv.inv (hcancel (fun j => α j) (fun j => β j) hαβ)
      have hprod_ne : (∏ j : Fin r, (c j : A) ^ β j) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun j _ => pow_ne_zero _ (Units.ne_zero (c j))
      have hrew : MvPolynomial.monomial α (1 : A) - MvPolynomial.monomial β (1 : A) =
          MvPolynomial.C (∏ j : Fin r, (c j : A) ^ β j) *
            (MvPolynomial.monomial α (∏ j : Fin r, ((c j : A)⁻¹) ^ α j) -
             MvPolynomial.monomial β (∏ j : Fin r, ((c j : A)⁻¹) ^ β j)) := by
        rw [hc_eq, mul_sub, MvPolynomial.C_mul_monomial, MvPolynomial.C_mul_monomial]
        have hinv : (∏ j : Fin r, (c j : A) ^ β j) * (∏ j : Fin r, ((c j : A)⁻¹) ^ β j) = 1 := by
          simp_rw [inv_pow]
          rw [Finset.prod_inv_distrib, mul_inv_cancel₀ hprod_ne]
        rw [hinv]
      rw [hrew]
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨α, β, hαβ, rfl⟩)
  have htrdeg : Algebra.trdeg A
      (IntermediateField.adjoin A (Set.range (fun j : Fin r => S.twoVal p q (H j)))) =
      (Module.finrank ℚ (Submodule.span ℚ (Set.range (fun j : Fin r => permChar (H j)))) : Cardinal) := by
    rw [hZ, adjoin_range_smul_units,
      (lem_4_1_monomial_binomial_ideal_and_trdeg_proved D_pq hD_pq (fun j => S.twoValExp p q (H j))).2]
    congr 1
    let f₁ : (Fin r → ℚ) →ₗ[ℚ]
        ({ ρ : S.Irrep // 0 < S.mult p ρ } ⊕ { ρ : S.Irrep // 0 < S.mult q ρ } → ℚ) :=
      { toFun := fun a e => ∑ j : Fin r, a j * (S.twoValExp p q (H j) e : ℚ)
        map_add' := fun a b => by ext e; simp [add_mul, Finset.sum_add_distrib]
        map_smul' := fun t a => by ext e; simp [mul_assoc, ← Finset.mul_sum] }
    let f₂ : (Fin r → ℚ) →ₗ[ℚ] (G → ℚ) :=
      { toFun := fun a => ∑ j : Fin r, a j • permChar (H j)
        map_add' := fun a b => by simp [add_smul, Finset.sum_add_distrib]
        map_smul' := fun t a => by simp [smul_smul, Finset.smul_sum] }
    have hker : LinearMap.ker f₁ = LinearMap.ker f₂ := by
      ext a
      simp only [LinearMap.mem_ker, f₁, f₂, LinearMap.coe_mk, AddHom.coe_mk,
        ← S.hdimFixed_linRel_iff_permChar H a]
      constructor
      · intro h ρ
        have hsum := S.hmult_parity hp2 hq2 hp hq ρ
        have hpos := S.hirrepDim_pos ρ
        have hor : 0 < S.mult p ρ ∨ 0 < S.mult q ρ := by omega
        rcases hor with hpρ | hqρ
        · exact congrFun h (Sum.inl ⟨ρ, hpρ⟩)
        · exact congrFun h (Sum.inr ⟨ρ, hqρ⟩)
      · intro h
        ext (ρ | ρ)
        · exact h ρ.1
        · exact h ρ.1
    have hr1 : LinearMap.range f₁ =
        Submodule.span ℚ (Set.range (fun j : Fin r => fun e => (S.twoValExp p q (H j) e : ℚ))) := by
      apply le_antisymm
      · rintro _ ⟨a, rfl⟩
        have hrew : f₁ a = ∑ j : Fin r, a j • (fun e => (S.twoValExp p q (H j) e : ℚ)) := by
          ext e; simp [f₁, Finset.sum_apply, smul_eq_mul]
        rw [hrew]
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        refine ⟨Pi.single j (1 : ℚ), ?_⟩
        ext e
        simp [f₁, Pi.single_apply]
    have hr2 : LinearMap.range f₂ = Submodule.span ℚ (Set.range (fun j : Fin r => permChar (H j))) := by
      apply le_antisymm
      · rintro _ ⟨a, rfl⟩
        change (∑ j : Fin r, a j • permChar (H j)) ∈ _
        exact Submodule.sum_mem _ fun j _ =>
          Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)
      · rw [Submodule.span_le]
        rintro _ ⟨j, rfl⟩
        refine ⟨Pi.single j (1 : ℚ), ?_⟩
        simp [f₂, Pi.single_apply]
    have h1 := LinearMap.finrank_range_add_finrank_ker f₁
    have h2 := LinearMap.finrank_range_add_finrank_ker f₂
    rw [hker] at h1
    unfold expRank
    rw [← hr1, ← hr2]
    omega
  exact ⟨hcancel, hideal, htrdeg⟩

/-! ### 5. Theorem 1.1(2b) & (2c): Two-Field Recognition & Single-Parity Blind Spots -/

theorem thm_1_1_2c_single_parity_blind_spots_proved
    {A B : Type*} [Field A] [Field B] [Algebra A B]
    {x y : B} (hy : y ≠ 0) (c : Aˣ)
    (hratio : x / y = algebraMap A B (c : A)) :
    IsAlgebraic A (x / y) ∧ ¬ AlgebraicIndependent A ![x, y] := by
  refine ⟨?_, ?_⟩
  · rw [hratio]
    exact isAlgebraic_algebraMap (c : A)
  · intro hind
    have hxy : x = algebraMap A B (c : A) * y := by
      rw [← hratio, div_mul_cancel₀ _ hy]
    let P : MvPolynomial (Fin 2) A := MvPolynomial.X 0 - MvPolynomial.C (c : A) * MvPolynomial.X 1
    have hP0 : MvPolynomial.aeval (R := A) ![x, y] P = 0 := by
      simp [P, hxy]
    have hPne : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun q : MvPolynomial (Fin 2) A => q.coeff (Finsupp.single (0 : Fin 2) 1)) h0
      have h10 : Finsupp.single (0 : Fin 2) 1 ≠ Finsupp.single (1 : Fin 2) 1 := by
        intro heq
        have := congrFun (congrArg DFunLike.coe heq) 0
        simp at this
      simp [P, MvPolynomial.coeff_X, MvPolynomial.coeff_C_mul, h10.symm] at hc
    exact hPne (algebraicIndependent_iff_injective_aeval.mp hind (by simpa using hP0))

lemma not_algebraicIndependent_of_isAlgebraic_div
    {A B : Type*} [Field A] [Field B] [Algebra A B]
    {x y : B} (hy : y ≠ 0) (halg : IsAlgebraic A (x / y)) :
    ¬ AlgebraicIndependent A ![x, y] := by
  intro hind
  rcases halg with ⟨p, hp0, hproot⟩
  let d := p.natDegree
  let Q : MvPolynomial (Fin 2) A :=
    ∑ k ∈ Finset.range (d + 1),
      MvPolynomial.C (p.coeff k) * MvPolynomial.X 0 ^ k * MvPolynomial.X 1 ^ (d - k)
  have hQ0 : MvPolynomial.aeval (R := A) ![x, y] Q = 0 := by
    simp only [Q, map_sum, map_mul, map_pow, MvPolynomial.aeval_C, MvPolynomial.aeval_X,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    have hmul : ∑ k ∈ Finset.range (d + 1),
        algebraMap A B (p.coeff k) * x ^ k * y ^ (d - k) =
        y ^ d * Polynomial.aeval (x / y) p := by
      rw [Polynomial.aeval_eq_sum_range, Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hkd : k ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      rw [div_pow]
      have hyk : y ^ k ≠ 0 := pow_ne_zero k hy
      have hyd : y ^ d = y ^ (d - k) * y ^ k := by
        rw [← pow_add, Nat.sub_add_cancel hkd]
      rw [hyd, Algebra.smul_def]
      field_simp [hyk]
    rw [hmul, hproot, mul_zero]
  have hQne : Q ≠ 0 := by
    intro h0
    let α : Fin 2 →₀ ℕ := Finsupp.single 0 d
    have hc := congrArg (fun q : MvPolynomial (Fin 2) A => q.coeff α) h0
    have h0α : (0 : MvPolynomial (Fin 2) A).coeff α = 0 := rfl
    rw [h0α] at hc
    have hcoeffQ : Q.coeff α = p.coeff d := by
      simp only [Q, MvPolynomial.coeff_sum]
      rw [Finset.sum_eq_single d]
      · have hmon : MvPolynomial.C (p.coeff d) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) A) ^ d *
            MvPolynomial.X 1 ^ (d - d) = MvPolynomial.monomial α (p.coeff d) := by
          rw [Nat.sub_self, pow_zero, mul_one, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.C_mul_monomial, mul_one]
        rw [hmon, MvPolynomial.coeff_monomial, ite_eq_left_iff.mpr (fun h => absurd rfl h)]
      · intro k hk hkd
        have hmon : MvPolynomial.C (p.coeff k) * (MvPolynomial.X 0 : MvPolynomial (Fin 2) A) ^ k *
            MvPolynomial.X 1 ^ (d - k) =
            MvPolynomial.monomial (Finsupp.single 0 k + Finsupp.single 1 (d - k)) (p.coeff k) := by
          rw [MvPolynomial.X_pow_eq_monomial, MvPolynomial.X_pow_eq_monomial,
            MvPolynomial.C_mul_monomial, mul_one, MvPolynomial.monomial_mul_monomial, mul_one]
        rw [hmon, MvPolynomial.coeff_monomial]
        have hne_exp : Finsupp.single (0 : Fin 2) k + Finsupp.single (1 : Fin 2) (d - k) ≠ α := by
          intro heq
          have := congrFun (congrArg DFunLike.coe heq) 0
          simp [α] at this
          exact hkd this
        exact ite_eq_right_iff.mpr fun h => absurd h hne_exp
      · intro h
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self d)) h
    rw [hcoeffQ] at hc
    exact Polynomial.leadingCoeff_ne_zero.mpr hp0 hc
  exact hQne (algebraicIndependent_iff_injective_aeval.mp hind (by simpa using hQ0))

theorem thm_1_1_2b_two_field_recognition_proved
    {A B G : Type*} [Field A] [Field B] [Algebra A B] [Group G] [Fintype G]
    (S : ZetaFactorizationSystem A B G)
    {p q : ℕ} (hp2 : 2 ≤ p) (hq2 : 2 ≤ q) (hp : Even p) (hq : Odd q)
    (HF HK : Subgroup G) :
    (GassmannEquiv HF HK ↔ S.twoVal p q HF = S.twoVal p q HK) ∧
    (S.twoVal p q HF = S.twoVal p q HK ↔
      IsAlgebraic A (S.twoVal p q HF / S.twoVal p q HK)) ∧
    (IsAlgebraic A (S.twoVal p q HF / S.twoVal p q HK) ↔
      ¬ AlgebraicIndependent A ![S.twoVal p q HF, S.twoVal p q HK]) := by
  have hD_pq := twoVal_D_indep S hp2 hq2 hp hq
  have hZK_ne : S.twoVal p q HK ≠ 0 := by
    rw [twoVal_eq_mul_monProd S hp2 hq2 HK]
    refine mul_ne_zero (by simp [Units.ne_zero]) ?_
    exact Finset.prod_ne_zero_iff.mpr fun e _ => pow_ne_zero _ (hD_pq.ne_zero e)
  have h12 : GassmannEquiv HF HK → S.twoVal p q HF = S.twoVal p q HK := by
    intro hgass
    have hdim : ∀ ρ : S.Irrep, S.dimFixed HF ρ = S.dimFixed HK ρ :=
      (S.dimFixed_eq_iff_gassmann HF HK).mpr hgass
    have hfn : S.zetaFn HF = S.zetaFn HK := by
      rw [S.hzetaFn_eq HF, S.hzetaFn_eq HK]
      refine Finset.prod_congr rfl fun ρ _ => by rw [hdim ρ]
    unfold ZetaFactorizationSystem.twoVal
    rw [← S.hevalAt p hp2 HF, ← S.hevalAt p hp2 HK, ← S.hevalAt q hq2 HF, ← S.hevalAt q hq2 HK, hfn]
  have h23 : S.twoVal p q HF = S.twoVal p q HK →
      IsAlgebraic A (S.twoVal p q HF / S.twoVal p q HK) := by
    intro heq
    rw [heq, div_self hZK_ne]
    exact isAlgebraic_one
  have h34 : IsAlgebraic A (S.twoVal p q HF / S.twoVal p q HK) →
      ¬ AlgebraicIndependent A ![S.twoVal p q HF, S.twoVal p q HK] :=
    not_algebraicIndependent_of_isAlgebraic_div hZK_ne
  have h41 : ¬ AlgebraicIndependent A ![S.twoVal p q HF, S.twoVal p q HK] →
      GassmannEquiv HF HK := by
    intro hdep
    let H : Fin 2 → Subgroup G := ![HF, HK]
    have h2a := thm_1_1_2a_exact_ideal_and_trdeg_proved S hp2 hq2 hp hq H
    have hker_ne : relIdeal A (fun j : Fin 2 => S.twoVal p q (H j)) ≠ ⊥ := by
      intro hbot
      apply hdep
      have hfun : ![S.twoVal p q HF, S.twoVal p q HK] = fun j : Fin 2 => S.twoVal p q (H j) := by
        ext j; fin_cases j <;> rfl
      rw [hfun, algebraicIndependent_iff_injective_aeval, injective_iff_map_eq_zero]
      intro P hP
      have hmem : P ∈ relIdeal A (fun j : Fin 2 => S.twoVal p q (H j)) := hP
      rw [hbot] at hmem
      exact hmem
    rw [h2a.2.1, lem_4_1_artin_binomial_ideal_proved S H] at hker_ne
    have hex : ∃ α β : Fin 2 →₀ ℕ, α ≠ β ∧
        (∏ j : Fin 2, S.zetaFn (H j) ^ α j = ∏ j : Fin 2, S.zetaFn (H j) ^ β j) := by
      by_contra hall
      push Not at hall
      apply hker_ne
      rw [Ideal.span_eq_bot]
      rintro p ⟨α, β, hprod, rfl⟩
      by_cases hab : α = β
      · rw [hab, sub_self]
      · exact absurd hprod (hall α β hab)
    rcases hex with ⟨α, β, hne, hprod⟩
    have hdim_eq : ∀ ρ : S.Irrep,
        α 0 * S.dimFixed HF ρ + α 1 * S.dimFixed HK ρ =
        β 0 * S.dimFixed HF ρ + β 1 * S.dimFixed HK ρ := by
      have heq : MvPolynomial.aeval (R := A) S.artinL
          (MvPolynomial.monomial (monExpMap (fun j ρ => S.dimFixed (H j) ρ) α) (1 : A)) =
        MvPolynomial.aeval (R := A) S.artinL
          (MvPolynomial.monomial (monExpMap (fun j ρ => S.dimFixed (H j) ρ) β) (1 : A)) := by
        have h1 := aeval_monomial_monProd (A := A) S.artinL (fun j ρ => S.dimFixed (H j) ρ) α 1
        have h2 := aeval_monomial_monProd (A := A) S.artinL (fun j ρ => S.dimFixed (H j) ρ) β 1
        simp only [map_one, one_mul] at h1 h2
        rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, one_mul]
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          ← h1, ← h2]
        rw [MvPolynomial.aeval_monomial, MvPolynomial.aeval_monomial, map_one, one_mul, one_mul]
        rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _),
          Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
        have hmon : ∀ j, monProd S.artinL (fun ρ => S.dimFixed (H j) ρ) = S.zetaFn (H j) :=
          fun j => (S.hzetaFn_eq (H j)).symm
        simp_rw [hmon]
        exact hprod
      have hinj := algebraicIndependent_iff_injective_aeval.mp S.hartinL_indep
      have hmon_eq := hinj heq
      have hexp_eq : monExpMap (fun j ρ => S.dimFixed (H j) ρ) α =
          monExpMap (fun j ρ => S.dimFixed (H j) ρ) β := by
        by_contra hneq
        have hc := congrArg (fun q : MvPolynomial S.Irrep A =>
          q.coeff (monExpMap (fun j ρ => S.dimFixed (H j) ρ) α)) hmon_eq
        simp only [MvPolynomial.coeff_monomial, ↓reduceIte, Ne.symm hneq] at hc
        exact one_ne_zero hc
      intro ρ
      have := congrFun (congrArg DFunLike.coe hexp_eq) ρ
      simpa [monExpMap_apply, Fin.sum_univ_two, H] using this
    have htriv := hdim_eq S.triv
    rw [S.hdimFixed_triv HF, S.hdimFixed_triv HK, mul_one, mul_one, mul_one, mul_one] at htriv
    have hdiff_ne : (α 0 : ℤ) - (β 0 : ℤ) ≠ 0 := by
      intro h0
      have ha0 : α 0 = β 0 := by omega
      have ha1 : α 1 = β 1 := by omega
      apply hne
      ext j
      fin_cases j
      · exact ha0
      · exact ha1
    rw [← S.dimFixed_eq_iff_gassmann HF HK]
    intro ρ
    have hρ := hdim_eq ρ
    have hmul : ((α 0 : ℤ) - (β 0 : ℤ)) * ((S.dimFixed HF ρ : ℤ) - (S.dimFixed HK ρ : ℤ)) = 0 := by
      have h1 : (α 0 : ℤ) + (α 1 : ℤ) = (β 0 : ℤ) + (β 1 : ℤ) := by exact_mod_cast htriv
      have h2 : (α 0 : ℤ) * (S.dimFixed HF ρ : ℤ) + (α 1 : ℤ) * (S.dimFixed HK ρ : ℤ) =
          (β 0 : ℤ) * (S.dimFixed HF ρ : ℤ) + (β 1 : ℤ) * (S.dimFixed HK ρ : ℤ) := by
        exact_mod_cast hρ
      nlinarith
    have hsub0 : (S.dimFixed HF ρ : ℤ) - (S.dimFixed HK ρ : ℤ) = 0 :=
      (mul_eq_zero.mp hmul).resolve_left hdiff_ne
    omega
  exact ⟨⟨h12, fun h => h41 (h34 (h23 h))⟩, ⟨h23, fun h => h12 (h41 (h34 h))⟩,
    ⟨h34, fun h => h23 (h12 (h41 h))⟩⟩

/-! ### 6. Theorem 1.1(3): All-Weight Algebraic Independence per Number Field -/

lemma algebraicIndependent_sum_elim_of_transcendental
    {K₀ B ι : Type*} [Field K₀] [Field B] [Algebra K₀ B]
    (piVal : B) (hpi : Transcendental K₀ piVal)
    (f : ι → B)
    (hf : AlgebraicIndependent (IntermediateField.adjoin K₀ ({piVal} : Set B)) f) :
    AlgebraicIndependent K₀ (Sum.elim (fun _ : Unit => piVal) f) := by
  classical
  let A := IntermediateField.adjoin K₀ ({piVal} : Set B)
  rw [algebraicIndependent_iff_injective_aeval] at hf ⊢
  rw [injective_iff_map_eq_zero]
  intro P hP
  let piA : A := ⟨piVal, IntermediateField.subset_adjoin K₀ _ rfl⟩
  let φ : MvPolynomial (Unit ⊕ ι) K₀ →ₐ[K₀] MvPolynomial ι A :=
    MvPolynomial.aeval (Sum.elim (fun _ : Unit => MvPolynomial.C piA) (fun i => MvPolynomial.X i))
  have hcomp : ((MvPolynomial.aeval (R := A) f).restrictScalars K₀).comp φ =
      MvPolynomial.aeval (R := K₀) (Sum.elim (fun _ : Unit => piVal) f) := by
    apply MvPolynomial.algHom_ext
    rintro (⟨⟩ | i)
    · simp [φ, piA]
    · simp [φ]
  have hφP : φ P = 0 := by
    have h1 : MvPolynomial.aeval (R := A) f (φ P) = 0 := by
      have := AlgHom.congr_fun hcomp P
      simpa using this.trans hP
    exact hf (by simpa using h1)
  ext α
  have hzero_α : (0 : MvPolynomial (Unit ⊕ ι) K₀).coeff α = 0 := rfl
  rw [hzero_α]
  let β : ι →₀ ℕ := α.comapDomain Sum.inr Sum.inr_injective.injOn
  let k₀ : ℕ := α (Sum.inl ())
  let S_k : Finset ℕ := (P.support.image (fun γ => γ (Sum.inl ()))) ∪ {k₀}
  let poly : Polynomial K₀ :=
    ∑ k ∈ S_k, Polynomial.C (P.coeff (Finsupp.single (Sum.inl ()) k +
      Finsupp.mapDomain Sum.inr β)) * Polynomial.X ^ k
  have hpoly_eval : Polynomial.aeval piVal poly = 0 := by
    have hcoeff0 : ((φ P).coeff β : B) = 0 := by
      have h0 : (φ P).coeff β = 0 := by rw [hφP]; rfl
      rw [h0]
      rfl
    have hcalc : ((φ P).coeff β : B) = Polynomial.aeval piVal poly := by
      rw [MvPolynomial.as_sum P, map_sum, MvPolynomial.coeff_sum]
      rw [AddSubmonoidClass.coe_finsetSum]
      have hterm : ∀ γ ∈ P.support,
          ((φ (MvPolynomial.monomial γ (P.coeff γ))).coeff β : B) =
            if γ.comapDomain Sum.inr Sum.inr_injective.injOn = β then
              algebraMap K₀ B (P.coeff γ) * piVal ^ (γ (Sum.inl ()))
            else 0 := by
        intro γ _
        have hφm : φ (MvPolynomial.monomial γ (P.coeff γ)) =
            MvPolynomial.monomial (γ.comapDomain Sum.inr Sum.inr_injective.injOn)
              (algebraMap K₀ A (P.coeff γ) * piA ^ (γ (Sum.inl ()))) := by
          rw [MvPolynomial.aeval_monomial, MvPolynomial.monomial_eq]
          simp only [map_mul, map_pow]
          rw [mul_assoc]
          congr 1
          have hγ_split : γ = Finsupp.single (Sum.inl ()) (γ (Sum.inl ())) +
              Finsupp.mapDomain Sum.inr (γ.comapDomain Sum.inr Sum.inr_injective.injOn) := by
            ext (⟨⟩ | i)
            · simp [mapDomain_inr_apply_inl]
            · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, reduceCtorEq,
                ↓reduceIte, zero_add, mapDomain_inr_apply_inr]
              rfl
          conv_lhs => rw [hγ_split]
          rw [Finsupp.prod_add_index' (fun _ => pow_zero _) (fun _ _ _ => pow_add _ _ _)]
          congr 1
          · rw [Finsupp.prod_single_index (by simp)]
            rfl
          · rw [Finsupp.prod_mapDomain_index_inj Sum.inr_injective]
            rfl
        rw [hφm, MvPolynomial.coeff_monomial]
        split_ifs <;> simp [piA]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter]
      simp only [poly, map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
      have hsub : (P.support.filter (fun γ => γ.comapDomain Sum.inr Sum.inr_injective.injOn = β)) =
          (S_k.image (fun k => Finsupp.single (Sum.inl ()) k + Finsupp.mapDomain Sum.inr β)).filter
            (fun γ => γ ∈ P.support) := by
        ext γ
        simp only [Finset.mem_filter, Finset.mem_image, S_k, Finset.mem_union, Finset.mem_singleton]
        constructor
        · rintro ⟨hγP, hγβ⟩
          refine ⟨⟨γ (Sum.inl ()), Or.inl ⟨γ, hγP, rfl⟩, ?_⟩, hγP⟩
          ext (⟨⟩ | i)
          · simp [mapDomain_inr_apply_inl]
          · have hi := congrFun (congrArg DFunLike.coe hγβ) i
            simp only [Finsupp.comapDomain_apply] at hi
            simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, reduceCtorEq,
              ↓reduceIte, zero_add, mapDomain_inr_apply_inr, hi]
        · rintro ⟨⟨k, _, rfl⟩, hγP⟩
          refine ⟨hγP, ?_⟩
          ext i
          simp only [Finsupp.comapDomain_apply, Finsupp.coe_add, Pi.add_apply,
            Finsupp.single_apply, reduceCtorEq, ↓reduceIte, zero_add, mapDomain_inr_apply_inr]
      rw [hsub, Finset.sum_filter]
      have hinj_k : Function.Injective
          (fun k : ℕ => Finsupp.single (Sum.inl ()) k + Finsupp.mapDomain Sum.inr β) := by
        intro k₁ k₂ h
        have := congrFun (congrArg DFunLike.coe h) (Sum.inl ())
        simpa [mapDomain_inr_apply_inl] using this
      rw [Finset.sum_image (fun _ _ _ _ h => hinj_k h)]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk_val :
          ((Finsupp.single (Sum.inl () : Unit ⊕ ι) k + Finsupp.mapDomain Sum.inr β : Unit ⊕ ι →₀ ℕ)
            (Sum.inl ())) = k := by
        simp [mapDomain_inr_apply_inl]
      by_cases hmem : Finsupp.single (Sum.inl ()) k + Finsupp.mapDomain Sum.inr β ∈ P.support
      · simp only [hmem, ↓reduceIte, hk_val]
      · simp only [hmem, ↓reduceIte, MvPolynomial.notMem_support_iff.mp hmem, map_zero, zero_mul]
    rw [← hcalc, hcoeff0]
  have hpoly0 : poly = 0 := by
    by_contra hne
    exact hpi ⟨poly, hne, hpoly_eval⟩
  have hck0 : poly.coeff k₀ = 0 := by rw [hpoly0, Polynomial.coeff_zero]
  have hpoly_coeff : poly.coeff k₀ =
      P.coeff (Finsupp.single (Sum.inl ()) k₀ + Finsupp.mapDomain Sum.inr β) := by
    simp only [poly, Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    rw [Finset.sum_eq_single k₀]
    · simp
    · intro k _ hk
      simp [hk.symm]
    · intro h
      exact absurd (Finset.mem_union_right _ (Finset.mem_singleton_self k₀)) h
  have hα_eq : α = Finsupp.single (Sum.inl ()) k₀ + Finsupp.mapDomain Sum.inr β := by
    ext (⟨⟩ | i)
    · simp [k₀, mapDomain_inr_apply_inl]
    · simp only [Finsupp.coe_add, Pi.add_apply, Finsupp.single_apply, reduceCtorEq, ↓reduceIte,
        zero_add, mapDomain_inr_apply_inr]
      rfl
  rw [hα_eq, ← hpoly_coeff, hck0]

theorem thm_1_1_3_all_weight_indep_proved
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
          (fun n : S_wt => S.zetaVal H n.1))) := by
  classical
  let A := IntermediateField.adjoin K₀ ({piVal} : Set B)
  have hind_zeta : AlgebraicIndependent A (fun n : S_wt => S.zetaVal H n.1) := by
    let E_P := (n : S_wt) × { ρ : S.Irrep // 0 < S.mult n.1 ρ }
    let D_P : E_P → B := fun e => S.D e.1.1 e.2
    have hD_P : AlgebraicIndependent A D_P := by
      let emb : E_P → (n : { n : ℕ // 1 ≤ n }) × { ρ : S.Irrep // 0 < S.mult n.1 ρ } :=
        fun e => ⟨⟨e.1.1, le_trans (by decide : 1 ≤ 2) (hS_ge2 e.1.1 e.1.2)⟩, e.2⟩
      have hemb : Function.Injective emb := by
        rintro ⟨⟨n₁, hn₁⟩, ρ₁⟩ ⟨⟨n₂, hn₂⟩, ρ₂⟩ h
        have hn : n₁ = n₂ := congrArg (fun p => p.1.1) h
        subst hn
        have hρ : ρ₁ = ρ₂ := by simpa [emb] using h
        subst hρ; rfl
      exact S.hD_indep.comp emb hemb
    let u : S_wt → E_P → ℕ := fun n e => if n = e.1 then S.dimFixed H e.2.1 else 0
    have hlin : LinearIndependent ℚ (fun n : S_wt => fun e : E_P => (u n e : ℚ)) := by
      rw [Fintype.linearIndependent_iff]
      intro c hc n
      obtain ⟨ρ, hρ⟩ := hS_pos n.1 n.2
      have heval := congrFun hc ⟨n, ρ⟩
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u] at heval
      rw [Finset.sum_eq_single n] at heval
      · simp only [↓reduceIte] at heval
        have hpos : (S.dimFixed H ρ.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hρ)
        exact (mul_eq_zero.mp heval).resolve_right hpos
      · intro m _ hmn
        simp [hmn]
      · intro h
        exact absurd (Finset.mem_univ n) h
    have hmon_ind := algebraicIndependent_monProd_of_linearIndependent D_P hD_P u hlin
    have hzeta_eq : ∀ n : S_wt, S.zetaVal H n.1 =
        algebraMap A B (S.aVal H n.1 : A) * monProd D_P (u n) := by
      intro n
      rw [S.hzetaVal_eq H n.1 (hS_ge2 n.1 n.2)]
      congr 1
      unfold monProd
      rw [Fintype.prod_sigma, Finset.prod_eq_single n]
      · refine Finset.prod_congr rfl fun ρ _ => by simp [D_P, u]
      · intro m _ hmn
        have hnm : n ≠ m := Ne.symm hmn
        simp [u, hnm]
      · intro h; exact absurd (Finset.mem_univ n) h
    exact prop_2_3_joint_eigenspace_indep_proved
      (fun n : S_wt => monProd D_P (u n)) (fun n : S_wt => S.zetaVal H n.1)
      (fun n : S_wt => (S.aVal H n.1)⁻¹) (fun _ => 0)
      hmon_ind
      (fun n => by
        rw [hzeta_eq n, map_zero, add_zero, ← mul_assoc, ← map_mul]
        have : (((S.aVal H n.1)⁻¹ : Aˣ) : A) * (S.aVal H n.1 : A) = 1 := by
          exact_mod_cast Units.inv_mul (S.aVal H n.1)
        rw [this, map_one, one_mul])
  refine ⟨algebraicIndependent_sum_elim_of_transcendental piVal hpi _ hind_zeta, ?_⟩
  intro ⟨ρ₁, hρ₁⟩
  -- Use `S_ext := insert 1 S_wt : Finset ℕ` (already has `Fintype`!)
  let S_ext : Finset ℕ := insert 1 S_wt
  let E_ext := (n : S_ext) × { ρ : S.Irrep // 0 < S.mult n.1 ρ }
  let D_ext : E_ext → B := fun e => S.D e.1.1 e.2
  have hD_ext : AlgebraicIndependent A D_ext := by
    let emb : E_ext → (n : { n : ℕ // 1 ≤ n }) × { ρ : S.Irrep // 0 < S.mult n.1 ρ } :=
      fun e => ⟨⟨e.1.1, by
        rcases Finset.mem_insert.mp e.1.2 with h1 | hn
        · omega
        · exact le_trans (by decide : 1 ≤ 2) (hS_ge2 e.1.1 hn)⟩, e.2⟩
    have hemb : Function.Injective emb := by
      rintro ⟨⟨n₁, hn₁⟩, r₁⟩ ⟨⟨n₂, hn₂⟩, r₂⟩ h
      have hn : n₁ = n₂ := congrArg (fun p => p.1.1) h
      subst hn
      have hr : r₁ = r₂ := by simpa [emb] using h
      subst hr; rfl
    exact S.hD_indep.comp emb hemb
  let f_ext : Option S_wt → B := Option.elim' (S.regVal H) (fun n : S_wt => S.zetaVal H n.1)
  let wt : Option S_wt → S_ext :=
    Option.elim' ⟨1, Finset.mem_insert_self 1 S_wt⟩
      (fun n => ⟨n.1, Finset.mem_insert_of_mem n.2⟩)
  have hwt_inj : Function.Injective wt := by
    rintro (none | n₁) (none | n₂) h
    · rfl
    · have h1 : (1 : ℕ) = n₂.1 := congrArg Subtype.val h
      have := hS_ge2 n₂.1 n₂.2; omega
    · have h1 : n₁.1 = 1 := congrArg Subtype.val h
      have := hS_ge2 n₁.1 n₁.2; omega
    · have hn : n₁.1 = n₂.1 := congrArg (fun x : S_ext => x.1) h
      exact congrArg some (Subtype.ext hn)
  let u : Option S_wt → E_ext → ℕ := fun o e => if wt o = e.1 then S.dimFixed H e.2.1 else 0
  have hlin : LinearIndependent ℚ (fun o : Option S_wt => fun e : E_ext => (u o e : ℚ)) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc o
    have hpos_o : ∃ ρ : { ρ : S.Irrep // 0 < S.mult (wt o).1 ρ }, 0 < S.dimFixed H ρ.1 := by
      cases o with
      | none => exact ⟨ρ₁, hρ₁⟩
      | some n => exact hS_pos n.1 n.2
    obtain ⟨ρ, hρ⟩ := hpos_o
    have heval := congrFun hc ⟨wt o, ρ⟩
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, u] at heval
    rw [Finset.sum_eq_single o] at heval
    · simp only [↓reduceIte] at heval
      have hpos : (S.dimFixed H ρ.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hρ)
      exact (mul_eq_zero.mp heval).resolve_right hpos
    · intro m _ hmo
      have hne : wt m ≠ wt o := fun h => hmo (hwt_inj h)
      simp [hne]
    · intro h; exact absurd (Finset.mem_univ o) h
  have hmon_ind := algebraicIndependent_monProd_of_linearIndependent D_ext hD_ext u hlin
  let sc : Option S_wt → Aˣ := Option.elim' (S.bVal H) (fun n => S.aVal H n.1)
  have hf_eq : ∀ o : Option S_wt, f_ext o = algebraMap A B (sc o : A) * monProd D_ext (u o) := by
    intro o
    cases o with
    | none =>
      simp only [f_ext, sc, Option.elim'_none]
      rw [S.hregVal_eq H]
      congr 1
      unfold monProd
      rw [Fintype.prod_sigma, Finset.prod_eq_single (wt none)]
      · refine Finset.prod_congr rfl fun ρ _ => by simp [D_ext, u, wt]
      · intro m _ hm
        have hne : wt none ≠ m := Ne.symm hm
        simp [u, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
    | some n =>
      simp only [f_ext, sc, Option.elim'_some]
      rw [S.hzetaVal_eq H n.1 (hS_ge2 n.1 n.2)]
      congr 1
      unfold monProd
      rw [Fintype.prod_sigma, Finset.prod_eq_single (wt (some n))]
      · refine Finset.prod_congr rfl fun ρ _ => by simp [D_ext, u, wt]
      · intro m _ hm
        have hne : wt (some n) ≠ m := Ne.symm hm
        simp [u, hne]
      · intro h; exact absurd (Finset.mem_univ _) h
  have hind_ext : AlgebraicIndependent A f_ext :=
    prop_2_3_joint_eigenspace_indep_proved
      (fun o : Option S_wt => monProd D_ext (u o)) f_ext (fun o => (sc o)⁻¹) (fun _ => 0)
      hmon_ind
      (fun o => by
        rw [hf_eq o, map_zero, add_zero, ← mul_assoc, ← map_mul]
        have : (((sc o)⁻¹ : Aˣ) : A) * (sc o : A) = 1 := by exact_mod_cast Units.inv_mul (sc o)
        rw [this, map_one, one_mul])
  have hind_full := algebraicIndependent_sum_elim_of_transcendental piVal hpi f_ext hind_ext
  let e : Bool ⊕ S_wt ≃ Unit ⊕ Option S_wt :=
    { toFun := Sum.elim (fun b => if b then Sum.inl () else Sum.inr none) (fun n => Sum.inr (some n))
      invFun := Sum.elim (fun _ => Sum.inl true) (Option.elim' (Sum.inl false) Sum.inr)
      left_inv := by rintro ((_ | _) | n) <;> rfl
      right_inv := by rintro (⟨⟩ | (none | n)) <;> rfl }
  have hcomp : Sum.elim (fun b : Bool => if b then piVal else S.regVal H)
      (fun n : S_wt => S.zetaVal H n.1) =
      Sum.elim (fun _ : Unit => piVal) f_ext ∘ e := by
    ext ((_ | _) | n) <;> rfl
  rw [hcomp]
  exact hind_full.comp e e.injective

end TwoZeta.Proofs
