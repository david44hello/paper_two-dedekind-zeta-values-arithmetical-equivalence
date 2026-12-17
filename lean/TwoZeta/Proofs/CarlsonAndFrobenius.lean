/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

Complex-conjugation projection, joint eigenspace independence, Frobenius reciprocity,
multiplicity formula, and parity covering proofs:
  - Lemma 2.1 (`lem_2_1_conj_equiv_and_proj_proved`)
  - Proposition 2.3 (`prop_2_3_joint_eigenspace_indep_proved`)
  - Lemma 3.1 (`lem_3_1_frob_reciprocity_ge_two_proved`, `lem_3_1_frob_reciprocity_weight_one_proved`,
               `lem_3_1_joint_genericity_proved`)
  - Section 3.2 multiplicity formula (`wedderburn_mult_eq_eigenspace_dim_proved`)
  - Theorem 1.1(2) parity covering (`parity_covering_proved`)
-/

import TwoZeta.Defs.Core

noncomputable section

namespace TwoZeta.Proofs

open scoped BigOperators
open TwoZeta

/-! ### Helper lemmas on `paritySign`, `conjProj`, `etaCoord`, and `opEigenspace` -/

lemma mem_opEigenspace_iff {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (T : E →ₗ[K] E) (s : K) (x : E) :
    x ∈ opEigenspace T s ↔ T x = s • x := by
  simp [opEigenspace, LinearMap.mem_ker, sub_eq_zero]

lemma paritySign_of_odd {n : ℕ} (hn : Odd n) : paritySign n = 1 := by
  rcases hn with ⟨k, rfl⟩
  simp [paritySign]

lemma paritySign_of_even {n : ℕ} (hn2 : 2 ≤ n) (hn : Even n) : paritySign n = -1 := by
  rcases hn with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have hsub : k + k - 1 = 2 * (k - 1) + 1 := by omega
  simp [paritySign, hsub, pow_add, pow_mul]

lemma paritySign_sq (n : ℕ) : paritySign n * paritySign n = 1 := by
  unfold paritySign
  rcases Nat.even_or_odd (n - 1) with ⟨k, hk⟩ | ⟨k, hk⟩
  · simp [hk, ← two_mul, pow_mul]
  · simp [hk, pow_add, pow_mul]

lemma paritySign_sq_cast {K : Type*} [Ring K] (n : ℕ) :
    (paritySign n : K) * (paritySign n : K) = 1 := by
  have h := congrArg (Int.cast : ℤ → K) (paritySign_sq n)
  simpa using h

lemma paritySign_mul_neg_one_pow {n : ℕ} (hn : 1 ≤ n) :
    (paritySign n : ℂ) * (-1 : ℂ) ^ n = -1 := by
  unfold paritySign
  rw [Int.cast_pow, Int.cast_neg, Int.cast_one, ← pow_add]
  have h2 : n - 1 + n = 2 * (n - 1) + 1 := by omega
  rw [h2, pow_add, pow_mul]
  norm_num

lemma conjProj_eq_etaCoord {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    conjProj n z = if Odd n then (etaCoord n z : ℂ) else (etaCoord n z : ℂ) * Complex.I := by
  by_cases hodd : Odd n
  · have hs : paritySign n = 1 := paritySign_of_odd hodd
    simp only [conjProj, etaCoord, hodd, ↓reduceIte, hs, Int.cast_one, one_mul]
    apply Complex.ext <;> simp
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    have hn2 : 2 ≤ n := by
      rcases heven with ⟨k, rfl⟩
      omega
    have hs : paritySign n = -1 := paritySign_of_even hn2 heven
    simp only [conjProj, etaCoord, hodd, ↓reduceIte, hs, Int.cast_neg, Int.cast_one, neg_mul,
      one_mul]
    apply Complex.ext <;> simp

lemma conjProj_smul_rat (n : ℕ) (q : ℚ) (z : ℂ) :
    conjProj n ((q : ℂ) * z) = (q : ℂ) * conjProj n z := by
  simp only [conjProj, map_mul, map_ratCast]
  ring

lemma conjProj_eq_zero_iff_etaCoord_eq_zero {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    conjProj n z = 0 ↔ etaCoord n z = 0 := by
  rw [conjProj_eq_etaCoord hn]
  by_cases hodd : Odd n
  · simp [hodd]
  · simp [hodd, Complex.I_ne_zero]

lemma conjProj_vanishes_periodLattice {n : ℕ} (hn : 1 ≤ n) :
    ∀ w ∈ periodLattice n, conjProj n w = 0 := by
  rintro w ⟨q, rfl⟩
  rw [conjProj_smul_rat]
  suffices h : conjProj n ((2 * Real.pi * Complex.I) ^ n) = 0 by
    rw [h, mul_zero]
  have hconj : starRingEnd ℂ ((2 * Real.pi * Complex.I) ^ n) =
      (-1 : ℂ) ^ n * (2 * Real.pi * Complex.I) ^ n := by
    rw [map_pow, map_mul, map_mul, map_ofNat, Complex.conj_ofReal, Complex.conj_I, ← mul_pow]
    congr 1
    ring
  unfold conjProj
  rw [hconj, ← mul_assoc, paritySign_mul_neg_one_pow hn]
  ring

lemma etaCoord_add (n : ℕ) (z w : ℂ) : etaCoord n (z + w) = etaCoord n z + etaCoord n w := by
  unfold etaCoord
  split_ifs <;> simp

lemma etaCoord_sub (n : ℕ) (z w : ℂ) : etaCoord n (z - w) = etaCoord n z - etaCoord n w := by
  unfold etaCoord
  split_ifs <;> simp

lemma etaCoord_smul_rat (n : ℕ) (q : ℚ) (z : ℂ) :
    etaCoord n ((q : ℂ) * z) = (q : ℝ) * etaCoord n z := by
  unfold etaCoord
  have hq : (q : ℂ) = ((q : ℝ) : ℂ) := by push_cast; rfl
  rw [hq]
  split_ifs <;> simp

lemma etaCoord_conj {n : ℕ} (hn : 1 ≤ n) (z : ℂ) :
    etaCoord n (starRingEnd ℂ z) = (paritySign n : ℝ) * etaCoord n z := by
  by_cases hodd : Odd n
  · have hs : paritySign n = 1 := paritySign_of_odd hodd
    simp [etaCoord, hodd, hs]
  · have heven : Even n := Nat.not_odd_iff_even.mp hodd
    have hn2 : 2 ≤ n := by
      rcases heven with ⟨k, rfl⟩
      omega
    have hs : paritySign n = -1 := paritySign_of_even hn2 heven
    simp [etaCoord, hodd, hs]

lemma periodLattice_sub {n : ℕ} {w₁ w₂ : ℂ}
    (h₁ : w₁ ∈ periodLattice n) (h₂ : w₂ ∈ periodLattice n) :
    w₁ - w₂ ∈ periodLattice n := by
  rcases h₁ with ⟨q₁, rfl⟩
  rcases h₂ with ⟨q₂, rfl⟩
  refine ⟨q₁ - q₂, ?_⟩
  push_cast
  ring

lemma periodLattice_smul_rat {n : ℕ} (r : ℚ) {w : ℂ} (hw : w ∈ periodLattice n) :
    (r : ℂ) * w ∈ periodLattice n := by
  rcases hw with ⟨q, rfl⟩
  refine ⟨r * q, ?_⟩
  push_cast
  ring

/-! ### Proof of Lemma 2.1 -/

theorem lem_2_1_conj_equiv_and_proj_proved
    {n : ℕ} (hn : 1 ≤ n) {E : Type*} [AddCommGroup E] [Module ℚ E]
    (D : CarlsonData n E) :
    (∀ w ∈ periodLattice n, conjProj n w = 0) ∧
    (∃ η : E →ₗ[ℚ] ℝ,
      (∀ x : E, η x = etaCoord n (D.z x)) ∧
      (∀ x : E, η (D.cAct x) = (paritySign n : ℝ) * η x) ∧
      (∀ x ∈ opEigenspace D.cAct (-(paritySign n : ℚ)), η x = 0) ∧
      (∀ x ∈ opEigenspace D.cAct (paritySign n : ℚ),
        D.z x - conjProj n (D.z x) ∈ periodLattice n)) := by
  have hvan : ∀ w ∈ periodLattice n, conjProj n w = 0 := conjProj_vanishes_periodLattice hn
  have heta_van : ∀ w ∈ periodLattice n, etaCoord n w = 0 := fun w hw =>
    (conjProj_eq_zero_iff_etaCoord_eq_zero hn w).mp (hvan w hw)
  refine ⟨hvan, ?_⟩
  let η : E →ₗ[ℚ] ℝ :=
    { toFun := fun x => etaCoord n (D.z x)
      map_add' := fun x y => by
        have h0 := heta_van _ (D.h_add x y)
        rw [etaCoord_sub, etaCoord_add] at h0
        linarith
      map_smul' := fun q x => by
        have h0 := heta_van _ (D.h_smul q x)
        rw [etaCoord_sub, etaCoord_smul_rat] at h0
        simp only [RingHom.id_apply, Rat.smul_def]
        linarith }
  have h_equiv : ∀ x : E, η (D.cAct x) = (paritySign n : ℝ) * η x := by
    intro x
    have h0 := heta_van _ (D.h_conj x)
    rw [etaCoord_sub, etaCoord_conj hn] at h0
    change etaCoord n (D.z (D.cAct x)) = (paritySign n : ℝ) * etaCoord n (D.z x)
    linarith
  refine ⟨η, fun _ => rfl, h_equiv, ?_, ?_⟩
  · intro x hx
    have hcx : D.cAct x = (-(paritySign n : ℚ)) • x := (mem_opEigenspace_iff _ _ _).mp hx
    have h1 := h_equiv x
    rw [hcx, map_smul, Rat.smul_def] at h1
    push_cast at h1
    have hne : (paritySign n : ℝ) ≠ 0 := by
      have hsq : (paritySign n : ℝ) * (paritySign n : ℝ) = 1 := paritySign_sq_cast n
      intro hz
      rw [hz, zero_mul] at hsq
      exact zero_ne_one hsq
    have h2 : (2 * (paritySign n : ℝ)) * η x = 0 := by linarith
    exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero two_ne_zero hne)
  · intro x hx
    have hcx : D.cAct x = (paritySign n : ℚ) • x := (mem_opEigenspace_iff _ _ _).mp hx
    have h1 : D.z (D.cAct x) - (paritySign n : ℂ) * D.z x ∈ periodLattice n := by
      rw [hcx]
      simpa using D.h_smul (paritySign n : ℚ) x
    have h2 : D.z (D.cAct x) - starRingEnd ℂ (D.z x) ∈ periodLattice n := D.h_conj x
    have h3 : (paritySign n : ℂ) * D.z x - starRingEnd ℂ (D.z x) ∈ periodLattice n := by
      have heq : (paritySign n : ℂ) * D.z x - starRingEnd ℂ (D.z x) =
          (D.z (D.cAct x) - starRingEnd ℂ (D.z x)) - (D.z (D.cAct x) - (paritySign n : ℂ) * D.z x) := by
        ring
      rw [heq]
      exact periodLattice_sub h2 h1
    have h4 : (((paritySign n : ℚ) / 2 : ℚ) : ℂ) *
        ((paritySign n : ℂ) * D.z x - starRingEnd ℂ (D.z x)) ∈ periodLattice n :=
      periodLattice_smul_rat ((paritySign n : ℚ) / 2) h3
    have hsq : (paritySign n : ℂ) * (paritySign n : ℂ) = 1 := paritySign_sq_cast n
    have heq2 : D.z x - conjProj n (D.z x) =
        (((paritySign n : ℚ) / 2 : ℚ) : ℂ) *
          ((paritySign n : ℂ) * D.z x - starRingEnd ℂ (D.z x)) := by
      unfold conjProj
      push_cast
      calc
        D.z x - (D.z x + (paritySign n : ℂ) * starRingEnd ℂ (D.z x)) / 2
            = (1 * D.z x - (paritySign n : ℂ) * starRingEnd ℂ (D.z x)) / 2 := by ring
        _ = ((paritySign n : ℂ) * (paritySign n : ℂ) * D.z x -
              (paritySign n : ℂ) * starRingEnd ℂ (D.z x)) / 2 := by rw [hsq]
        _ = (paritySign n : ℂ) / 2 * ((paritySign n : ℂ) * D.z x - starRingEnd ℂ (D.z x)) := by
            ring
    rw [heq2]
    exact h4

/-! ### Proof of Proposition 2.3 (invertible affine shift preserves algebraic independence) -/

theorem prop_2_3_joint_eigenspace_indep_proved
    {A B ι : Type*} [Field A] [CommRing B] [IsDomain B] [Algebra A B]
    (zA η : ι → B) (u : ι → Aˣ) (v : ι → A)
    (h_indep : AlgebraicIndependent A zA)
    (h_affine : ∀ i : ι, zA i = algebraMap A B (u i : A) * η i + algebraMap A B (v i)) :
    AlgebraicIndependent A η := by
  let g : MvPolynomial ι A →ₐ[A] MvPolynomial ι A :=
    MvPolynomial.aeval (fun i : ι =>
      MvPolynomial.C (((u i)⁻¹ : Aˣ) : A) * (MvPolynomial.X i - MvPolynomial.C (v i)))
  let f : MvPolynomial ι A →ₐ[A] MvPolynomial ι A :=
    MvPolynomial.aeval (fun i : ι =>
      MvPolynomial.C (u i : A) * MvPolynomial.X i + MvPolynomial.C (v i))
  have hfg : f.comp g = AlgHom.id A (MvPolynomial ι A) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, g, f, MvPolynomial.aeval_X, map_mul, map_sub,
      MvPolynomial.aeval_C]
    have hu : (u i : A) * (((u i)⁻¹ : Aˣ) : A) = 1 := by
      exact_mod_cast Units.mul_inv (u i)
    calc
      MvPolynomial.C (((u i)⁻¹ : Aˣ) : A) *
          (MvPolynomial.C (u i : A) * MvPolynomial.X i + MvPolynomial.C (v i) -
            MvPolynomial.C (v i))
          = (MvPolynomial.C ((u i : A) * (((u i)⁻¹ : Aˣ) : A))) * MvPolynomial.X i := by
              rw [map_mul]; ring
      _ = MvPolynomial.X i := by rw [hu, map_one, one_mul]
  have hg_inj : Function.Injective g :=
    Function.LeftInverse.injective (g := f) (fun p => AlgHom.congr_fun hfg p)
  have hcomp : (MvPolynomial.aeval (R := A) zA).comp g = MvPolynomial.aeval (R := A) η := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, g, MvPolynomial.aeval_X, map_mul, map_sub, MvPolynomial.aeval_C]
    rw [h_affine i]
    have hu : (((u i)⁻¹ : Aˣ) : A) * (u i : A) = 1 := by
      exact_mod_cast Units.inv_mul (u i)
    calc
      algebraMap A B (((u i)⁻¹ : Aˣ) : A) *
          (algebraMap A B (u i : A) * η i + algebraMap A B (v i) - algebraMap A B (v i))
          = algebraMap A B ((((u i)⁻¹ : Aˣ) : A) * (u i : A)) * η i := by
              rw [map_mul]; ring
      _ = η i := by rw [hu, map_one, one_mul]
  rw [algebraicIndependent_iff_injective_aeval] at h_indep ⊢
  rw [← hcomp]
  exact h_indep.comp hg_inj

/-! ### Involution eigenspace splitting & Frobenius reciprocity (Lemma 3.1, §3.2, Parity Covering) -/

/-- Projection onto the `s`-eigenspace (`s = ±1`) of an involution `T` (`T ∘ T = id`) over a
characteristic-zero field `K`: `P_s(v) = (1/2) • (v + s • T v)`. -/
def involProj {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    (T : E →ₗ[K] E) (hT : T.comp T = LinearMap.id) (s : K) (hs : s * s = 1) :
    E →ₗ[K] opEigenspace T s where
  toFun v :=
    ⟨(2 : K)⁻¹ • (v + s • T v), by
      rw [mem_opEigenspace_iff]
      have hTT : T (T v) = v := LinearMap.congr_fun hT v
      have hcoeff : s * ((2 : K)⁻¹ * s) = (2 : K)⁻¹ := by
        calc
          s * ((2 : K)⁻¹ * s) = (2 : K)⁻¹ * (s * s) := by ring
          _ = (2 : K)⁻¹ := by rw [hs, mul_one]
      simp only [map_smul, map_add, hTT, smul_add, smul_smul]
      rw [mul_comm s (2 : K)⁻¹, hcoeff, add_comm]⟩
  map_add' u v := by
    ext
    simp only [Submodule.coe_add, map_add, smul_add]
    abel
  map_smul' a v := by
    ext
    simp only [RingHom.id_apply, SetLike.val_smul, map_smul, smul_add, smul_smul]
    congr 1
    · rw [mul_comm]
    · congr 1
      ring

lemma involProj_apply_val {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    (T : E →ₗ[K] E) (hT : T.comp T = LinearMap.id) (s : K) (hs : s * s = 1) (v : E) :
    (involProj T hT s hs v : E) = (2 : K)⁻¹ • (v + s • T v) := rfl

lemma involProj_self {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    (T : E →ₗ[K] E) (hT : T.comp T = LinearMap.id) (s : K) (hs : s * s = 1)
    (v : opEigenspace T s) :
    involProj T hT s hs v.1 = v := by
  ext
  have hv : T v.1 = s • v.1 := (mem_opEigenspace_iff T s v.1).mp v.2
  rw [involProj_apply_val, hv, smul_smul, hs, one_smul, ← two_smul K v.1, smul_smul]
  have h2 : (2 : K)⁻¹ * 2 = 1 := inv_mul_cancel₀ two_ne_zero
  rw [h2, one_smul]

lemma involProj_comp_T {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    (T : E →ₗ[K] E) (hT : T.comp T = LinearMap.id) (s : K) (hs : s * s = 1) (v : E) :
    involProj T hT s hs (T v) = s • involProj T hT s hs v := by
  ext
  have hTT : T (T v) = v := LinearMap.congr_fun hT v
  have hcoeff : s * ((2 : K)⁻¹ * s) = (2 : K)⁻¹ := by
    calc
      s * ((2 : K)⁻¹ * s) = (2 : K)⁻¹ * (s * s) := by ring
      _ = (2 : K)⁻¹ := by rw [hs, mul_one]
  simp only [involProj_apply_val, SetLike.val_smul, hTT, smul_add, smul_smul]
  rw [mul_comm s (2 : K)⁻¹, hcoeff, add_comm]

lemma isCompl_opEigenspace_invol {K E : Type*} [Field K] [CharZero K] [AddCommGroup E] [Module K E]
    (T : E →ₗ[K] E) (hT : T.comp T = LinearMap.id) :
    IsCompl (opEigenspace T (1 : K)) (opEigenspace T (-1 : K)) := by
  rw [isCompl_iff]
  constructor
  · rw [disjoint_iff, Submodule.eq_bot_iff]
    intro v ⟨hv1, hvm1⟩
    have h1 : T v = v := by simpa using (mem_opEigenspace_iff T (1 : K) v).mp hv1
    have h2 : T v = -v := by simpa using (mem_opEigenspace_iff T (-1 : K) v).mp hvm1
    have h3 : (2 : K) • v = 0 := by
      have hv : v = -v := h1.symm.trans h2
      rw [two_smul]
      nth_rw 2 [hv]
      exact add_neg_cancel v
    exact (smul_eq_zero.mp h3).resolve_left two_ne_zero
  · rw [codisjoint_iff, Submodule.eq_top_iff']
    intro v
    have h1 : (involProj T hT (1 : K) (by norm_num) v : E) ∈ opEigenspace T (1 : K) :=
      (involProj T hT (1 : K) (by norm_num) v).2
    have h2 : (involProj T hT (-1 : K) (by norm_num) v : E) ∈ opEigenspace T (-1 : K) :=
      (involProj T hT (-1 : K) (by norm_num) v).2
    have hsum : (involProj T hT (1 : K) (by norm_num) v : E) +
        (involProj T hT (-1 : K) (by norm_num) v : E) = v := by
      simp only [involProj_apply_val, one_smul, neg_smul]
      rw [← smul_add]
      have hadd : v + T v + (v + -T v) = (2 : K) • v := by
        rw [two_smul]
        abel
      rw [hadd, smul_smul, inv_mul_cancel₀ two_ne_zero, one_smul]
    rw [← hsum]
    exact Submodule.add_mem_sup h1 h2

lemma rep_invol {K G E : Type*} [Field K] [Group G] [AddCommGroup E] [Module K E]
    (ρ : Representation K G E) (c : G) (hc : c * c = 1) :
    (ρ c).comp (ρ c) = LinearMap.id := by
  have hmul : (ρ c).comp (ρ c) = ρ (c * c) := (map_mul ρ c c).symm
  rw [hmul, hc, map_one]
  rfl

/-! ### Proof of Theorem 1.1(2) Parity Covering (`I_p ∪ I_q = G-hat`) -/

theorem parity_covering_proved
    {K G V : Type*} [Field K] [CharZero K] [Group G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V] [Nontrivial V]
    (ρ : Representation K G V) (c : G) (hc : c * c = 1)
    {p q : ℕ} (hp2 : 2 ≤ p) (_hq2 : 2 ≤ q) (hp : Even p) (hq : Odd q) :
    Module.finrank K (repEigenspace ρ c (paritySign p : K)) +
      Module.finrank K (repEigenspace ρ c (paritySign q : K)) = Module.finrank K V ∧
    (0 < Module.finrank K (repEigenspace ρ c (paritySign p : K)) ∨
      0 < Module.finrank K (repEigenspace ρ c (paritySign q : K))) := by
  have hsp : (paritySign p : K) = -1 := by
    rw [paritySign_of_even hp2 hp]
    norm_num
  have hsq : (paritySign q : K) = 1 := by
    rw [paritySign_of_odd hq]
    norm_num
  have hcompl : IsCompl (repEigenspace ρ c (1 : K)) (repEigenspace ρ c (-1 : K)) :=
    isCompl_opEigenspace_invol (ρ c) (rep_invol ρ c hc)
  have hsum : Module.finrank K (repEigenspace ρ c (paritySign p : K)) +
      Module.finrank K (repEigenspace ρ c (paritySign q : K)) = Module.finrank K V := by
    rw [hsp, hsq, add_comm]
    exact Submodule.finrank_add_eq_of_isCompl hcompl
  have hpos : 0 < Module.finrank K V := Module.finrank_pos
  refine ⟨hsum, ?_⟩
  omega

/-! ### Proof of Lemma 3.1(1a) (Frobenius reciprocity for `n ≥ 2`) -/

theorem lem_3_1_frob_reciprocity_ge_two_proved
    {K G E : Type*} [Field K] [CharZero K] [Group G]
    [AddCommGroup E] [Module K E]
    (c : G) (hc : c * c = 1) (n : ℕ) (ρ : Representation K G E) :
    ∃ e : EquivMap ρ (WRep K G c n) ≃ₗ[K]
        Module.Dual K (repEigenspace ρ c (paritySign n : K)),
      ∀ (Φ : EquivMap ρ (WRep K G c n)) (x : repEigenspace ρ c (paritySign n : K)),
        e Φ x = (Φ.1 x.1).1 1 := by
  let s : K := (paritySign n : K)
  have hs : s * s = 1 := paritySign_sq_cast n
  have hT : (ρ c).comp (ρ c) = LinearMap.id := rep_invol ρ c hc
  let P : E →ₗ[K] repEigenspace ρ c s := involProj (ρ c) hT s hs
  have hPc : ∀ v : E, P (ρ c v) = s • P v := fun v => involProj_comp_T (ρ c) hT s hs v
  have hPs : ∀ x : repEigenspace ρ c s, P x.1 = x := fun x => involProj_self (ρ c) hT s hs x
  let toFun : EquivMap ρ (WRep K G c n) →ₗ[K] Module.Dual K (repEigenspace ρ c s) :=
    { toFun := fun Φ =>
        { toFun := fun x => (Φ.1 x.1).1 1
          map_add' := fun x y => by simp
          map_smul' := fun a x => by simp }
      map_add' := fun Φ₁ Φ₂ => by ext x; simp
      map_smul' := fun a Φ => by ext x; simp }
  let invFun : Module.Dual K (repEigenspace ρ c s) →ₗ[K] EquivMap ρ (WRep K G c n) :=
    { toFun := fun ℓ =>
        ⟨{ toFun := fun x =>
             ⟨fun g => ℓ (P (ρ g x)), fun g => by
               dsimp only
               have hcg : ρ (c * g) x = ρ c (ρ g x) := by
                 rw [map_mul]
                 rfl
               rw [hcg, hPc, map_smul, smul_eq_mul]⟩
           map_add' := fun x y => by
             ext g
             simp [map_add]
           map_smul' := fun a x => by
             ext g
             simp [map_smul] },
         by
           intro h
           ext x g
           change ℓ (P (ρ g (ρ h x))) = ℓ (P (ρ (g * h) x))
           rw [map_mul]
           rfl⟩
      map_add' := fun ℓ₁ ℓ₂ => by ext x g; rfl
      map_smul' := fun a ℓ => by ext x g; rfl }
  have hleft : ∀ Φ : EquivMap ρ (WRep K G c n), invFun (toFun Φ) = Φ := by
    intro Φ
    ext x g
    change (Φ.1 (P (ρ g x)).1).1 1 = (Φ.1 x).1 g
    have hPval : (P (ρ g x)).1 = (2 : K)⁻¹ • (ρ g x + s • ρ c (ρ g x)) := rfl
    rw [hPval, map_smul, map_add, map_smul]
    have hΦg : ∀ y : E, ∀ h : G, Φ.1 (ρ h y) = WRep K G c n h (Φ.1 y) := by
      intro y h
      exact LinearMap.congr_fun (Φ.2 h) y
    rw [hΦg (ρ g x) c, hΦg x g]
    change (2 : K)⁻¹ * ((Φ.1 x).1 (1 * g) + s * (Φ.1 x).1 ((1 * c) * g)) = (Φ.1 x).1 g
    rw [one_mul, one_mul, (Φ.1 x).2 g, ← mul_assoc, hs, one_mul]
    ring
  have hright : ∀ ℓ : Module.Dual K (repEigenspace ρ c s), toFun (invFun ℓ) = ℓ := by
    intro ℓ
    ext x
    change ℓ (P (ρ 1 x.1)) = ℓ x
    rw [map_one]
    exact congrArg ℓ (hPs x)
  exact ⟨LinearEquiv.ofLinearMap toFun invFun
    (by ext ℓ x; exact LinearMap.congr_fun (hright ℓ) x)
    (by ext Φ x g; exact congrArg (fun Ψ : EquivMap ρ (WRep K G c n) => (Ψ.1 x).1 g) (hleft Φ)),
    fun _ _ => rfl⟩

/-! ### Proof of Lemma 3.1(1b) (Frobenius reciprocity for weight `n = 1`) -/

theorem lem_3_1_frob_reciprocity_weight_one_proved
    {K G E : Type*} [Field K] [CharZero K] [Group G] [Fintype G]
    [AddCommGroup E] [Module K E]
    (c : G) (hc : c * c = 1) (ρ : Representation K G E)
    (h_no_triv : fixedSubmodule ρ ⊤ = ⊥) :
    ∃ e : EquivMap ρ (W1Rep K G c) ≃ₗ[K] Module.Dual K (repEigenspace ρ c (1 : K)),
      ∀ (Φ : EquivMap ρ (W1Rep K G c)) (x : repEigenspace ρ c (1 : K)),
        e Φ x = (Φ.1 x.1).1 1 := by
  have hT : (ρ c).comp (ρ c) = LinearMap.id := rep_invol ρ c hc
  let P : E →ₗ[K] repEigenspace ρ c (1 : K) := involProj (ρ c) hT (1 : K) (by norm_num)
  have hPc : ∀ v : E, P (ρ c v) = (1 : K) • P v := fun v => involProj_comp_T (ρ c) hT (1 : K) (by norm_num) v
  have hPs : ∀ x : repEigenspace ρ c (1 : K), P x.1 = x :=
    fun x => involProj_self (ρ c) hT (1 : K) (by norm_num) x
  have hsum_zero : ∀ x : E, ∑ g : G, ρ g x = 0 := by
    intro x
    have hmem : (∑ g : G, ρ g x) ∈ fixedSubmodule ρ ⊤ := by
      intro h _
      rw [map_sum]
      have hcomp : ∀ g : G, ρ h (ρ g x) = ρ (h * g) x := fun g => by rw [map_mul]; rfl
      simp_rw [hcomp]
      exact Fintype.sum_bijective (fun g : G => h * g) (Equiv.mulLeft h).bijective _ _
        (fun _ => rfl)
    rw [h_no_triv] at hmem
    exact hmem
  let toFun : EquivMap ρ (W1Rep K G c) →ₗ[K] Module.Dual K (repEigenspace ρ c (1 : K)) :=
    { toFun := fun Φ =>
        { toFun := fun x => (Φ.1 x.1).1 1
          map_add' := fun x y => by simp
          map_smul' := fun a x => by simp }
      map_add' := fun Φ₁ Φ₂ => by ext x; simp
      map_smul' := fun a Φ => by ext x; simp }
  let invFun : Module.Dual K (repEigenspace ρ c (1 : K)) →ₗ[K] EquivMap ρ (W1Rep K G c) :=
    { toFun := fun ℓ =>
        ⟨{ toFun := fun x =>
             ⟨fun g => ℓ (P (ρ g x)),
              ⟨fun g => by
                dsimp only
                have hcg : ρ (c * g) x = ρ c (ρ g x) := by rw [map_mul]; rfl
                rw [hcg, hPc, one_smul],
               by
                rw [← map_sum, ← map_sum, hsum_zero x, map_zero, map_zero]⟩⟩
           map_add' := fun x y => by
             ext g
             simp [map_add]
           map_smul' := fun a x => by
             ext g
             simp [map_smul] },
         by
           intro h
           ext x g
           change ℓ (P (ρ g (ρ h x))) = ℓ (P (ρ (g * h) x))
           rw [map_mul]
           rfl⟩
      map_add' := fun ℓ₁ ℓ₂ => by ext x g; rfl
      map_smul' := fun a ℓ => by ext x g; rfl }
  have hleft : ∀ Φ : EquivMap ρ (W1Rep K G c), invFun (toFun Φ) = Φ := by
    intro Φ
    ext x g
    change (Φ.1 (P (ρ g x)).1).1 1 = (Φ.1 x).1 g
    have hPval : (P (ρ g x)).1 = (2 : K)⁻¹ • (ρ g x + (1 : K) • ρ c (ρ g x)) := rfl
    rw [hPval, one_smul, map_smul, map_add]
    have hΦg : ∀ y : E, ∀ h : G, Φ.1 (ρ h y) = W1Rep K G c h (Φ.1 y) := by
      intro y h
      exact LinearMap.congr_fun (Φ.2 h) y
    rw [hΦg (ρ g x) c, hΦg x g]
    change (2 : K)⁻¹ * ((Φ.1 x).1 (1 * g) + (Φ.1 x).1 ((1 * c) * g)) = (Φ.1 x).1 g
    rw [one_mul, one_mul, (Φ.1 x).2.1 g]
    ring
  have hright : ∀ ℓ : Module.Dual K (repEigenspace ρ c (1 : K)), toFun (invFun ℓ) = ℓ := by
    intro ℓ
    ext x
    change ℓ (P (ρ 1 x.1)) = ℓ x
    rw [map_one]
    exact congrArg ℓ (hPs x)
  exact ⟨LinearEquiv.ofLinearMap toFun invFun
    (by ext ℓ x; exact LinearMap.congr_fun (hright ℓ) x)
    (by ext Φ x g; exact congrArg (fun Ψ : EquivMap ρ (W1Rep K G c) => (Ψ.1 x).1 g) (hleft Φ)),
    fun _ _ => rfl⟩

/-! ### Proof of Lemma 3.1(2) (joint genericity under `GL_ι(A)` basis change) -/

theorem lem_3_1_joint_genericity_proved
    {A B ι : Type*} [Field A] [CommRing B] [IsDomain B] [Algebra A B] [Fintype ι] [DecidableEq ι]
    (x y : ι → B) (M : Matrix.GeneralLinearGroup ι A)
    (hx : AlgebraicIndependent A x)
    (hy : ∀ i : ι, y i = ∑ j : ι, algebraMap A B (M.1 i j) * x j) :
    AlgebraicIndependent A y := by
  let g : MvPolynomial ι A →ₐ[A] MvPolynomial ι A :=
    MvPolynomial.aeval (fun i : ι => ∑ j : ι, MvPolynomial.C (M.1 i j) * MvPolynomial.X j)
  let f : MvPolynomial ι A →ₐ[A] MvPolynomial ι A :=
    MvPolynomial.aeval (fun j : ι => ∑ k : ι, MvPolynomial.C ((M⁻¹).1 j k) * MvPolynomial.X k)
  have hfg : f.comp g = AlgHom.id A (MvPolynomial ι A) := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, AlgHom.id_apply, g, f, MvPolynomial.aeval_X, map_sum, map_mul,
      MvPolynomial.aeval_C]
    have hmul : M.1 * (M⁻¹).1 = 1 := by simp
    calc
      ∑ j : ι, MvPolynomial.C (M.1 i j) * ∑ k : ι, MvPolynomial.C ((M⁻¹).1 j k) * MvPolynomial.X k
          = ∑ k : ι, (∑ j : ι, MvPolynomial.C (M.1 i j * (M⁻¹).1 j k)) * MvPolynomial.X k := by
              simp_rw [Finset.mul_sum, Finset.sum_mul, ← mul_assoc, ← map_mul]
              exact Finset.sum_comm
      _ = ∑ k : ι, MvPolynomial.C ((M.1 * (M⁻¹).1) i k) * MvPolynomial.X k := by
              refine Finset.sum_congr rfl fun k _ => ?_
              rw [← map_sum, Matrix.mul_apply]
      _ = MvPolynomial.X i := by
              rw [hmul]
              simp [Matrix.one_apply]
  have hg_inj : Function.Injective g :=
    Function.LeftInverse.injective (g := f) (fun p => AlgHom.congr_fun hfg p)
  have hcomp : (MvPolynomial.aeval (R := A) x).comp g = MvPolynomial.aeval (R := A) y := by
    apply MvPolynomial.algHom_ext
    intro i
    simp only [AlgHom.comp_apply, g, MvPolynomial.aeval_X, map_sum, map_mul, MvPolynomial.aeval_C]
    exact (hy i).symm
  rw [algebraicIndependent_iff_injective_aeval] at hx ⊢
  rw [← hcomp]
  exact hx.comp hg_inj

/-! ### Proof of Section 3.2 Multiplicity Formula -/

theorem wedderburn_mult_eq_eigenspace_dim_proved
    {K G V : Type*} [Field K] [CharZero K] [Group G] [Fintype G]
    [AddCommGroup V] [Module K V] [FiniteDimensional K V]
    (c : G) (hc : c * c = 1) (n : ℕ) (ρ : Representation K G V) :
    Module.finrank K (EquivMap ρ (WRep K G c n)) =
      Module.finrank K (repEigenspace ρ c (paritySign n : K)) ∧
    (fixedSubmodule ρ ⊤ = ⊥ →
      Module.finrank K (EquivMap ρ (W1Rep K G c)) =
        Module.finrank K (repEigenspace ρ c (1 : K))) := by
  constructor
  · obtain ⟨e, _⟩ := lem_3_1_frob_reciprocity_ge_two_proved c hc n ρ
    rw [e.finrank_eq, Subspace.dual_finrank_eq]
  · intro h_no_triv
    obtain ⟨e, _⟩ := lem_3_1_frob_reciprocity_weight_one_proved c hc ρ h_no_triv
    rw [e.finrank_eq, Subspace.dual_finrank_eq]

end TwoZeta.Proofs
