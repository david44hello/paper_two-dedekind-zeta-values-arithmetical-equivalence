/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

Generic block determinant independence, block-diagonal determinant identity,
Lagrange character separation, monomial binomial ideal & transcendence degree, and Artin ideal proofs:
  - Theorem 1.2(1) (`thm_1_2_1_generic_block_det_indep_proved`)
  - Theorem 1.2(2) core block determinant (`thm_1_2_2_block_det_invariants_proved`)
  - Lemma 4.1 algebraic core A (`lem_4_1_character_lagrange_indep_proved`)
  - Lemma 4.1 & Thm 1.1(1) algebraic core B (`lem_4_1_monomial_binomial_ideal_and_trdeg_proved`)
  - Lemma 4.1 full statement (`lem_4_1_artin_binomial_ideal_proved`)
-/

import TwoZeta.Defs.Core

noncomputable section

namespace TwoZeta.Proofs

open scoped BigOperators
open TwoZeta

/-! ### 1. Theorem 1.2(1): Generic Block Determinant Independence via Diagonal Specialization -/

theorem thm_1_2_1_generic_block_det_indep_proved
    {A B κ : Type*} [Field A] [CommRing B] [IsDomain B] [Algebra A B]
    (m : κ → ℕ) (hm : ∀ k : κ, 0 < m k)
    (X : (k : κ) → Matrix (Fin (m k)) (Fin (m k)) B)
    (hX : AlgebraicIndependent A
      (fun p : (k : κ) × Fin (m k) × Fin (m k) => X p.1 p.2.1 p.2.2)) :
    AlgebraicIndependent A (fun k : κ => (X k).det) ∧ (∀ k : κ, (X k).det ≠ 0) := by
  classical
  let S := (k : κ) × Fin (m k) × Fin (m k)
  let detPoly : κ → MvPolynomial S A := fun k =>
    (Matrix.of (fun i j : Fin (m k) => (MvPolynomial.X (⟨k, i, j⟩ : S) : MvPolynomial S A))).det
  let spec : MvPolynomial S A →ₐ[A] MvPolynomial κ A :=
    MvPolynomial.aeval (fun p : S =>
      if p.2.1 = p.2.2 then
        if p.2.1.1 = 0 then MvPolynomial.X p.1 else (1 : MvPolynomial κ A)
      else 0)
  have hspec_det : ∀ k : κ, spec (detPoly k) = MvPolynomial.X k := by
    intro k
    have hmap : spec (detPoly k) =
        (spec.toRingHom.mapMatrix
          (Matrix.of (fun i j : Fin (m k) => MvPolynomial.X (⟨k, i, j⟩ : S)))).det :=
      RingHom.map_det spec.toRingHom _
    rw [hmap]
    have hdiag : spec.toRingHom.mapMatrix
        (Matrix.of (fun i j : Fin (m k) => MvPolynomial.X (⟨k, i, j⟩ : S))) =
        Matrix.diagonal (fun i : Fin (m k) =>
          if i.1 = 0 then MvPolynomial.X k else (1 : MvPolynomial κ A)) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [spec, Matrix.diagonal]
      · simp [spec, Matrix.diagonal, hij]
    rw [hdiag, Matrix.det_diagonal]
    have h0 : (⟨0, hm k⟩ : Fin (m k)) ∈ (Finset.univ : Finset (Fin (m k))) := Finset.mem_univ _
    rw [Finset.prod_eq_single ⟨0, hm k⟩]
    · simp
    · intro b _ hb
      have hb0 : b.1 ≠ 0 := fun h => hb (Fin.ext h)
      simp [hb0]
    · intro h
      exact absurd h0 h
  let g : MvPolynomial κ A →ₐ[A] MvPolynomial S A := MvPolynomial.aeval detPoly
  have hsg : spec.comp g = AlgHom.id A (MvPolynomial κ A) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp [g, hspec_det k]
  have hg_inj : Function.Injective g :=
    Function.LeftInverse.injective (g := spec) (fun p => AlgHom.congr_fun hsg p)
  have hcomp :
      (MvPolynomial.aeval (R := A) (fun p : S => X p.1 p.2.1 p.2.2)).comp g =
        MvPolynomial.aeval (R := A) (fun k : κ => (X k).det) := by
    apply MvPolynomial.algHom_ext
    intro k
    simp only [AlgHom.comp_apply, g, MvPolynomial.aeval_X]
    have hmap : (MvPolynomial.aeval (R := A) (fun p : S => X p.1 p.2.1 p.2.2)) (detPoly k) =
        ((MvPolynomial.aeval (R := A) (fun p : S => X p.1 p.2.1 p.2.2)).toRingHom.mapMatrix
          (Matrix.of (fun i j : Fin (m k) => MvPolynomial.X (⟨k, i, j⟩ : S)))).det :=
      RingHom.map_det _ _
    rw [hmap]
    congr 1
    ext i j
    simp
  have hind : AlgebraicIndependent A (fun k : κ => (X k).det) := by
    rw [algebraicIndependent_iff_injective_aeval] at hX ⊢
    rw [← hcomp]
    exact hX.comp hg_inj
  refine ⟨hind, ?_⟩
  intro k hk
  exact hind.ne_zero k hk

/-! ### 2. Theorem 1.2(2) Core: Block-Diagonal Determinant on `H`-Invariants -/

lemma det_singleBlock {B : Type*} [CommRing B] (d m : ℕ) (X : Matrix (Fin m) (Fin m) B) :
    let T : (Fin d → Fin m → B) →ₗ[B] (Fin d → Fin m → B) :=
      { toFun := fun v a => X.mulVec (v a)
        map_add' := fun u v => by ext a b; simp [Matrix.mulVec_add]
        map_smul' := fun r v => by ext a b; simp [Matrix.mulVec_smul] }
    LinearMap.det T = X.det ^ d := by
  intro T
  let e : (Fin d → Fin m → B) ≃ₗ[B] (Fin m × Fin d → B) :=
    { toFun := fun v p => v p.2 p.1
      invFun := fun w a b => w (b, a)
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let M : Matrix (Fin m × Fin d) (Fin m × Fin d) B := Matrix.blockDiagonal (fun _ : Fin d => X)
  have hconj : e.toLinearMap.comp (T.comp e.symm.toLinearMap) = Matrix.toLin' M := by
    apply LinearMap.ext
    intro w
    ext ⟨b, a⟩
    simp only [LinearMap.comp_apply, LinearEquiv.coe_toLinearMap, e, T, Matrix.toLin'_apply,
      Matrix.mulVec, dotProduct, M, Matrix.blockDiagonal_apply, LinearMap.coe_mk, AddHom.coe_mk]
    rw [Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun b' _ => ?_
    rw [Finset.sum_eq_single a]
    · simp
    · intro a' _ ha'
      have hne : a ≠ a' := Ne.symm ha'
      simp [hne]
    · intro h
      exact absurd (Finset.mem_univ a) h
  have hdet1 : LinearMap.det T = LinearMap.det (e.toLinearMap.comp (T.comp e.symm.toLinearMap)) := by
    rw [LinearMap.det_conj]
  rw [hdet1, hconj, LinearMap.det_toLin', Matrix.det_blockDiagonal]
  simp [Finset.prod_const]

lemma det_piMap_fin {B : Type*} [CommRing B] {ι : Type*} [Fintype ι] [DecidableEq ι]
    (n : ι → ℕ) (M : (i : ι) → Matrix (Fin (n i)) (Fin (n i)) B) :
    let T : ((i : ι) → Fin (n i) → B) →ₗ[B] ((i : ι) → Fin (n i) → B) :=
      { toFun := fun v i => (M i).mulVec (v i)
        map_add' := fun u v => by ext i b; simp [Matrix.mulVec_add]
        map_smul' := fun r v => by ext i b; simp [Matrix.mulVec_smul] }
    LinearMap.det T = ∏ i : ι, (M i).det := by
  classical
  -- Induct on a `Finset ι` via `Matrix.det_fromBlocks_zero₂₁`
  suffices hgen : ∀ (s : Finset ι),
      let Ts : ((i : s) → Fin (n i.1) → B) →ₗ[B] ((i : s) → Fin (n i.1) → B) :=
        { toFun := fun v i => (M i.1).mulVec (v i)
          map_add' := fun u v => by ext i b; simp [Matrix.mulVec_add]
          map_smul' := fun r v => by ext i b; simp [Matrix.mulVec_smul] }
      LinearMap.det Ts = ∏ i ∈ s, (M i).det by
    intro T
    let e : ((i : ι) → Fin (n i) → B) ≃ₗ[B] ((i : (Finset.univ : Finset ι)) → Fin (n i.1) → B) :=
      { toFun := fun v i => v i.1
        invFun := fun w i => w ⟨i, Finset.mem_univ i⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hconj : e.toLinearMap.comp (T.comp e.symm.toLinearMap) =
        { toFun := fun v i => (M i.1).mulVec (v i)
          map_add' := fun u v => by ext i b; simp [Matrix.mulVec_add]
          map_smul' := fun r v => by ext i b; simp [Matrix.mulVec_smul] } := rfl
    rw [← LinearMap.det_conj T e, hconj]
    exact hgen Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    have hsub : Subsingleton ((i : (∅ : Finset ι)) → Fin (n i.1) → B) := by
      refine ⟨fun u v => ?_⟩
      ext ⟨i, hi⟩
      exact absurd hi (Finset.notMem_empty i)
    have hid : ({ toFun := fun v (i : (∅ : Finset ι)) => (M i.1).mulVec (v i)
                  map_add' := fun u v => by ext i b; simp [Matrix.mulVec_add]
                  map_smul' := fun r v => by ext i b; simp [Matrix.mulVec_smul] } :
        ((i : (∅ : Finset ι)) → Fin (n i.1) → B) →ₗ[B] _) = LinearMap.id := by
      apply LinearMap.ext
      intro v
      ext ⟨i, hi⟩ b
      exact absurd hi (Finset.notMem_empty i)
    rw [hid, LinearMap.det_id]
  | @insert a s ha ih =>
    intro Ts
    rw [Finset.prod_insert ha]
    let V1 := Fin (n a) → B
    let V2 := (i : s) → Fin (n i.1) → B
    let T1 : V1 →ₗ[B] V1 := Matrix.toLin' (M a)
    let T2 : V2 →ₗ[B] V2 :=
      { toFun := fun v i => (M i.1).mulVec (v i)
        map_add' := fun u v => by ext i b; exact congrFun (Matrix.mulVec_add (M i.1) (u i) (v i)) b
        map_smul' := fun r v => by ext i b; exact congrFun (Matrix.mulVec_smul (M i.1) r (v i)) b }
    let e : ((i : (insert a s : Finset ι)) → Fin (n i.1) → B) ≃ₗ[B] V1 × V2 :=
      { toFun := fun v => (v ⟨a, Finset.mem_insert_self a s⟩,
          fun i => v ⟨i.1, Finset.mem_insert_of_mem i.2⟩)
        invFun := fun p i =>
          if h : i.1 = a then (h.symm ▸ p.1)
          else p.2 ⟨i.1, (Finset.mem_insert.mp i.2).resolve_left h⟩
        left_inv := fun v => by
          ext ⟨i, hi⟩ b
          by_cases h : i = a
          · subst h; simp
          · simp [h]
        right_inv := fun ⟨u, w⟩ => by
          apply Prod.ext
          · ext b; simp
          · ext ⟨i, hi⟩ b
            have hne : i ≠ a := ne_of_mem_of_not_mem hi ha
            simp [hne]
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    have hconj : e.toLinearMap.comp (Ts.comp e.symm.toLinearMap) = T1.prodMap T2 := by
      apply LinearMap.ext
      rintro ⟨u, w⟩
      apply Prod.ext
      · ext b; simp [e, Ts, T1]; rfl
      · ext ⟨i, hi⟩ b
        have hne : i ≠ a := ne_of_mem_of_not_mem hi ha
        simp [e, Ts, T2, hne]
    have hdet_prod : LinearMap.det (T1.prodMap T2) = LinearMap.det T1 * LinearMap.det T2 := by
      let b1 : Module.Basis (Fin (n a)) B V1 := Pi.basisFun B (Fin (n a))
      let e2 : V2 ≃ₗ[B] ((i : s) × Fin (n i.1) → B) :=
        { toFun := fun v p => v p.1 p.2
          invFun := fun w i b => w ⟨i, b⟩
          left_inv := fun _ => rfl
          right_inv := fun _ => rfl
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      let b2 : Module.Basis ((i : s) × Fin (n i.1)) B V2 := (Pi.basisFun B _).map e2.symm
      let b12 : Module.Basis (Fin (n a) ⊕ (i : s) × Fin (n i.1)) B (V1 × V2) := b1.prod b2
      rw [← LinearMap.det_toMatrix b12, ← LinearMap.det_toMatrix b1, ← LinearMap.det_toMatrix b2]
      have hmat : LinearMap.toMatrix b12 b12 (T1.prodMap T2) =
          Matrix.fromBlocks (LinearMap.toMatrix b1 b1 T1) 0 0 (LinearMap.toMatrix b2 b2 T2) := by
        ext (i | i) (j | j) <;>
          simp [b12, LinearMap.toMatrix_apply, Matrix.fromBlocks]
      rw [hmat, Matrix.det_fromBlocks_zero₂₁]
    rw [← LinearMap.det_conj Ts e, hconj, hdet_prod, LinearMap.det_toLin', ih]

theorem thm_1_2_2_block_det_invariants_proved
    {B I : Type*} [CommRing B] [Fintype I] [DecidableEq I]
    (d m : I → ℕ) (X : (ρ : I) → Matrix (Fin (m ρ)) (Fin (m ρ)) B) :
    LinearMap.det (blockDiagEnd d m X) = ∏ ρ : I, (X ρ).det ^ (d ρ) := by
  classical
  -- Identify `Fin (d ρ) → Fin (m ρ) → B` with `Fin (d ρ * m ρ) → B` via `finProdFinEquiv`
  let eqρ : (ρ : I) → (Fin (d ρ) → Fin (m ρ) → B) ≃ₗ[B] (Fin (d ρ * m ρ) → B) := fun ρ =>
    { toFun := fun v k => v (finProdFinEquiv.symm k).1 (finProdFinEquiv.symm k).2
      invFun := fun w a b => w (finProdFinEquiv (a, b))
      left_inv := fun v => by ext a b; simp
      right_inv := fun w => by ext k; exact congrArg w (finProdFinEquiv.apply_symm_apply k)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  let Tρ : (ρ : I) → (Fin (d ρ) → Fin (m ρ) → B) →ₗ[B] (Fin (d ρ) → Fin (m ρ) → B) := fun ρ =>
    { toFun := fun v a => (X ρ).mulVec (v a)
      map_add' := fun u v => by ext a b; simp [Matrix.mulVec_add]
      map_smul' := fun r v => by ext a b; simp [Matrix.mulVec_smul] }
  let M : (ρ : I) → Matrix (Fin (d ρ * m ρ)) (Fin (d ρ * m ρ)) B := fun ρ =>
    LinearMap.toMatrix' ((eqρ ρ).toLinearMap.comp ((Tρ ρ).comp (eqρ ρ).symm.toLinearMap))
  let e : ((ρ : I) → Fin (d ρ) → Fin (m ρ) → B) ≃ₗ[B] ((ρ : I) → Fin (d ρ * m ρ) → B) :=
    { toFun := fun v ρ => eqρ ρ (v ρ)
      invFun := fun w ρ => (eqρ ρ).symm (w ρ)
      left_inv := fun v => by ext ρ a b; exact congrFun (congrFun ((eqρ ρ).left_inv (v ρ)) a) b
      right_inv := fun w => by ext ρ k; exact congrFun ((eqρ ρ).right_inv (w ρ)) k
      map_add' := fun _ _ => by ext ρ k; simp
      map_smul' := fun _ _ => by ext ρ k; simp }
  have hconj : e.toLinearMap.comp ((blockDiagEnd d m X).comp e.symm.toLinearMap) =
      { toFun := fun v ρ => (M ρ).mulVec (v ρ)
        map_add' := fun u v => by ext ρ k; simp [Matrix.mulVec_add]
        map_smul' := fun r v => by ext ρ k; simp [Matrix.mulVec_smul] } := by
    apply LinearMap.ext
    intro v
    ext ρ k
    change (eqρ ρ) (Tρ ρ ((eqρ ρ).symm (v ρ))) k = (Matrix.toLin' (M ρ) (v ρ)) k
    rw [Matrix.toLin'_toMatrix']
    rfl
  rw [← LinearMap.det_conj (blockDiagEnd d m X) e, hconj, det_piMap_fin]
  refine Finset.prod_congr rfl fun ρ _ => ?_
  rw [← LinearMap.det_toLin', Matrix.toLin'_toMatrix', LinearMap.det_conj]
  exact det_singleBlock (d ρ) (m ρ) (X ρ)

/-! ### 3. Lemma 4.1 Core A: Character Separation via Lagrange Interpolation -/

lemma list_prod_eq_fin_prod {K G : Type*} [CommMonoid K] (f : G → K) :
    ∀ L : List G, (L.map f).prod = ∏ k : Fin L.length, f (L.get k) := by
  intro L
  induction L with
  | nil => simp
  | cons a t ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, Fin.prod_univ_succ,
      List.get_eq_getElem]
    congr 1

theorem lem_4_1_character_lagrange_indep_proved
    {K G : Type*} [Field K] [Fintype G] [DecidableEq G]
    {m : ℕ} (χ : Fin m → G → K) (hχ : Function.Injective χ)
    (κ : Fin m → K)
    (h_vanish : ∀ (a : ℕ) (g : Fin a → G), ∑ i : Fin m, κ i * ∏ k : Fin a, χ i (g k) = 0) :
    ∀ i : Fin m, κ i = 0 := by
  have h_poly : ∀ Q : MvPolynomial G K,
      ∑ i : Fin m, κ i * MvPolynomial.aeval (χ i) Q = 0 := by
    intro Q
    refine MvPolynomial.induction_on' (p := Q) ?_ ?_
    · intro d c
      have hexL : ∀ s : Finset G, ∃ L : List G,
          ∀ i : Fin m, (∏ g ∈ s, χ i g ^ d g) = (L.map (χ i)).prod := by
        intro s
        induction s using Finset.induction_on with
        | empty => exact ⟨[], fun _ => by simp⟩
        | @insert a s ha ih =>
          rcases ih with ⟨L, hL⟩
          refine ⟨List.replicate (d a) a ++ L, fun i => ?_⟩
          rw [Finset.prod_insert ha, hL i, List.map_append, List.prod_append,
            List.map_replicate, List.prod_replicate]
      obtain ⟨L, hL⟩ := hexL d.support
      have hprod : ∀ i : Fin m,
          MvPolynomial.aeval (χ i) (MvPolynomial.monomial d c) =
            c * ∏ k : Fin L.length, χ i (L.get k) := by
        intro i
        rw [MvPolynomial.aeval_monomial, Algebra.algebraMap_self, RingHom.id_apply]
        congr 1
        rw [Finsupp.prod, hL i, list_prod_eq_fin_prod]
      simp_rw [hprod]
      calc
        ∑ i : Fin m, κ i * (c * ∏ k : Fin L.length, χ i (L.get k))
            = c * ∑ i : Fin m, κ i * ∏ k : Fin L.length, χ i (L.get k) := by
                rw [Finset.mul_sum]
                refine Finset.sum_congr rfl fun i _ => ?_
                ring
        _ = 0 := by rw [h_vanish L.length (fun k => L.get k), mul_zero]
    · intro p q hp hq
      simp only [map_add, mul_add, Finset.sum_add_distrib, hp, hq, add_zero]
  intro i₀
  have hsep : ∀ j : Fin m, j ≠ i₀ → ∃ g : G, χ j g ≠ χ i₀ g := by
    intro j hj
    by_contra hall
    push Not at hall
    exact hj (hχ (funext hall))
  choose g hg using hsep
  let Q : MvPolynomial G K :=
    ∏ j ∈ (Finset.univ.erase i₀).attach,
      (MvPolynomial.X (g j.1 (Finset.mem_erase.mp j.2).1) -
        MvPolynomial.C (χ j.1 (g j.1 (Finset.mem_erase.mp j.2).1)))
  have hQ_zero : ∀ j : Fin m, j ≠ i₀ → MvPolynomial.aeval (χ j) Q = 0 := by
    intro j hj
    have hjmem : j ∈ Finset.univ.erase i₀ := Finset.mem_erase.mpr ⟨hj, Finset.mem_univ j⟩
    simp only [Q, map_prod]
    exact Finset.prod_eq_zero (Finset.mem_attach _ ⟨j, hjmem⟩) (by simp)
  have hQ_ne : MvPolynomial.aeval (χ i₀) Q ≠ 0 := by
    simp only [Q, map_prod]
    rw [Finset.prod_ne_zero_iff]
    intro j _
    simp only [map_sub, MvPolynomial.aeval_X, MvPolynomial.aeval_C, Algebra.algebraMap_self,
      RingHom.id_apply]
    exact sub_ne_zero.mpr (Ne.symm (hg j.1 (Finset.mem_erase.mp j.2).1))
  have hsum := h_poly Q
  rw [Finset.sum_eq_single i₀] at hsum
  · exact (mul_eq_zero.mp hsum).resolve_right hQ_ne
  · intro j _ hj
    rw [hQ_zero j hj, mul_zero]
  · intro h
    exact absurd (Finset.mem_univ i₀) h

/-! ### 4. Lemma 4.1 Core B: Binomial Relation Ideal & `trdeg = expRank` for Monomials -/

/-- Monomial exponent linear map `(ι →₀ ℕ) → (E →₀ ℕ)` sending `α ↦ ∑ j, α j • u j`. -/
def monExpMap {ι E : Type*} [Fintype ι] [Fintype E]
    (u : ι → E → ℕ) (α : ι →₀ ℕ) : E →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun e : E => ∑ j : ι, α j * u j e)

lemma monExpMap_apply {ι E : Type*} [Fintype ι] [Fintype E]
    (u : ι → E → ℕ) (α : ι →₀ ℕ) (e : E) :
    monExpMap u α e = ∑ j : ι, α j * u j e := rfl

lemma aeval_monomial_monProd {A B ι E : Type*} [CommRing A] [CommRing B] [Algebra A B]
    [Fintype ι] [Fintype E] (D : E → B) (u : ι → E → ℕ) (α : ι →₀ ℕ) (c : A) :
    MvPolynomial.aeval (R := A) (fun j : ι => monProd D (u j)) (MvPolynomial.monomial α c) =
      algebraMap A B c * ∏ e : E, D e ^ (monExpMap u α e) := by
  rw [MvPolynomial.aeval_monomial]
  congr 1
  rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
  simp only [monProd, monExpMap_apply]
  simp_rw [← Finset.prod_pow]
  rw [Finset.prod_comm]
  refine Finset.prod_congr rfl fun e _ => ?_
  calc
    ∏ j : ι, (D e ^ u j e) ^ α j = ∏ j : ι, D e ^ (u j e * α j) :=
      Finset.prod_congr rfl fun j _ => (pow_mul _ _ _).symm
    _ = ∏ j : ι, D e ^ (α j * u j e) :=
      Finset.prod_congr rfl fun j _ => by rw [mul_comm]
    _ = D e ^ ∑ j : ι, α j * u j e := Finset.prod_pow_eq_pow_sum _ _ _

lemma binomialIdeal_eq_relIdeal {A B ι E : Type*} [Field A] [CommRing B] [Algebra A B]
    [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
    (D : E → B) (hD : AlgebraicIndependent A D) (u : ι → E → ℕ) :
    relIdeal A (fun j : ι => monProd D (u j)) = binomialIdeal A u := by
  apply le_antisymm
  · intro P hP
    have hP0 : MvPolynomial.aeval (R := A) (fun j : ι => monProd D (u j)) P = 0 := hP
    let φ : MvPolynomial ι A →ₐ[A] MvPolynomial E A :=
      MvPolynomial.aeval (fun j : ι => ∏ e : E, (MvPolynomial.X e : MvPolynomial E A) ^ u j e)
    have hcomp : (MvPolynomial.aeval (R := A) D).comp φ =
        MvPolynomial.aeval (R := A) (fun j : ι => monProd D (u j)) := by
      apply MvPolynomial.algHom_ext
      intro j
      simp [φ, monProd]
    have hφP : φ P = 0 := by
      have h1 : MvPolynomial.aeval (R := A) D (φ P) = 0 := by
        rw [← AlgHom.comp_apply, hcomp]
        exact hP0
      rw [algebraicIndependent_iff_injective_aeval] at hD
      exact hD (by simpa using h1)
    have hφ_mon : ∀ (α : ι →₀ ℕ) (c : A),
        φ (MvPolynomial.monomial α c) = MvPolynomial.monomial (monExpMap u α) c := by
      intro α c
      have h1 := aeval_monomial_monProd (A := A) (B := MvPolynomial E A)
        (fun e => (MvPolynomial.X e : MvPolynomial E A)) u α c
      change MvPolynomial.aeval (R := A) (fun j : ι => monProd (MvPolynomial.X (R := A)) (u j))
        (MvPolynomial.monomial α c) = _
      rw [h1, MvPolynomial.monomial_eq, MvPolynomial.algebraMap_eq]
      congr 1
      rw [Finsupp.prod_of_support_subset _ (Finset.subset_univ _) _ (fun _ _ => pow_zero _)]
    have hcoeff_sum : ∀ w : E →₀ ℕ,
        ∑ α ∈ P.support.filter (fun α => monExpMap u α = w), P.coeff α = 0 := by
      intro w
      have hw : (φ P).coeff w = 0 := by rw [hφP]; simp
      rw [MvPolynomial.as_sum P, map_sum] at hw
      simp_rw [hφ_mon] at hw
      rw [MvPolynomial.coeff_sum] at hw
      simp_rw [MvPolynomial.coeff_monomial] at hw
      simpa [Finset.sum_filter] using hw
    have hP_decomp : P =
        ∑ w ∈ P.support.image (monExpMap u),
          ∑ α ∈ P.support.filter (fun α => monExpMap u α = w),
            MvPolynomial.monomial α (P.coeff α) := by
      conv_lhs => rw [MvPolynomial.as_sum P]
      rw [← Finset.sum_fiberwise_of_maps_to (fun α hα => Finset.mem_image_of_mem (monExpMap u) hα)]
    rw [hP_decomp]
    refine Ideal.sum_mem _ fun w hw => ?_
    obtain ⟨α₀, hα₀, rfl⟩ := Finset.mem_image.mp hw
    have hzero : ∑ α ∈ P.support.filter (fun α => monExpMap u α = monExpMap u α₀),
        MvPolynomial.C (P.coeff α) * MvPolynomial.monomial α₀ (1 : A) = 0 := by
      rw [← Finset.sum_mul, ← map_sum, hcoeff_sum (monExpMap u α₀), map_zero, zero_mul]
    have hrew :
        (∑ α ∈ P.support.filter (fun α => monExpMap u α = monExpMap u α₀),
          MvPolynomial.monomial α (P.coeff α)) =
        ∑ α ∈ P.support.filter (fun α => monExpMap u α = monExpMap u α₀),
          MvPolynomial.C (P.coeff α) *
            (MvPolynomial.monomial α (1 : A) - MvPolynomial.monomial α₀ (1 : A)) := by
      simp_rw [mul_sub, MvPolynomial.C_mul_monomial, mul_one, Finset.sum_sub_distrib]
      have hzero' : ∑ α ∈ P.support.filter (fun α => monExpMap u α = monExpMap u α₀),
          MvPolynomial.monomial α₀ (P.coeff α) = 0 := by
        simpa [MvPolynomial.C_mul_monomial, mul_one] using hzero
      rw [hzero', sub_zero]
    rw [hrew]
    refine Ideal.sum_mem _ fun α hα => ?_
    have heq : monExpMap u α = monExpMap u α₀ := (Finset.mem_filter.mp hα).2
    refine Ideal.mul_mem_left _ _ (Ideal.subset_span ?_)
    exact ⟨α, α₀, fun e => congrFun (congrArg DFunLike.coe heq) e, rfl⟩
  · rw [binomialIdeal, Ideal.span_le]
    rintro p ⟨α, β, hαβ, rfl⟩
    change MvPolynomial.aeval (R := A) (fun j : ι => monProd D (u j))
      (MvPolynomial.monomial α (1 : A) - MvPolynomial.monomial β (1 : A)) = 0
    rw [map_sub, aeval_monomial_monProd, aeval_monomial_monProd]
    have heq : monExpMap u α = monExpMap u β := by
      ext e
      exact hαβ e
    rw [heq, sub_self]

lemma algebraicIndependent_monProd_of_linearIndependent
    {A B ι E : Type*} [Field A] [CommRing B] [Algebra A B]
    [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
    (D : E → B) (hD : AlgebraicIndependent A D) (u : ι → E → ℕ)
    (hlin : LinearIndependent ℚ (fun j : ι => fun e : E => (u j e : ℚ))) :
    AlgebraicIndependent A (fun j : ι => monProd D (u j)) := by
  rw [algebraicIndependent_iff_injective_aeval]
  rw [injective_iff_map_eq_zero]
  intro P hP
  have hmem : P ∈ relIdeal A (fun j : ι => monProd D (u j)) := hP
  rw [binomialIdeal_eq_relIdeal D hD u] at hmem
  have hbot : binomialIdeal A u = ⊥ := by
    rw [binomialIdeal, Ideal.span_eq_bot]
    rintro p ⟨α, β, hαβ, rfl⟩
    have hq : ∑ j : ι, (((α j : ℚ) - (β j : ℚ)) • (fun e : E => (u j e : ℚ))) = 0 := by
      ext e
      simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply, sub_mul,
        Finset.sum_sub_distrib, sub_eq_zero]
      exact_mod_cast hαβ e
    have hcoeff := Fintype.linearIndependent_iff.mp hlin (fun j => (α j : ℚ) - (β j : ℚ)) hq
    have hαeqβ : α = β := by
      ext j
      have hj : (α j : ℚ) = (β j : ℚ) := sub_eq_zero.mp (hcoeff j)
      exact_mod_cast hj
    rw [hαeqβ, sub_self]
  rw [hbot] at hmem
  exact hmem

lemma exists_finset_basis_of_exp {ι E : Type*} [Fintype ι] [DecidableEq ι]
    (u : ι → E → ℕ) :
    ∃ J : Finset ι,
      LinearIndependent ℚ (fun j : J => fun e : E => (u j.1 e : ℚ)) ∧
      Submodule.span ℚ (Set.range (fun j : J => fun e : E => (u j.1 e : ℚ))) =
        Submodule.span ℚ (Set.range (fun j : ι => fun e : E => (u j e : ℚ))) ∧
      J.card = expRank u := by
  classical
  let v : ι → (E → ℚ) := fun j e => (u j e : ℚ)
  obtain ⟨s, hs_sub, hs_span, hs_ind⟩ := exists_linearIndependent ℚ (Set.range v)
  have hs_fin : s.Finite := (Set.finite_range v).subset hs_sub
  have hchoose : ∀ x : s, ∃ j : ι, v j = x.1 := fun x => hs_sub x.2
  choose f hf using hchoose
  let J : Finset ι := hs_fin.toFinset.attach.image (fun x => f ⟨x.1, hs_fin.mem_toFinset.mp x.2⟩)
  have hJ_range : Set.range (fun j : J => v j.1) = s := by
    ext y
    constructor
    · rintro ⟨⟨j, hj⟩, rfl⟩
      simp only [J, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hj
      rcases hj with ⟨z, hz, rfl⟩
      dsimp only
      rw [hf]
      exact hs_fin.mem_toFinset.mp hz
    · intro hy
      have hj : f ⟨y, hy⟩ ∈ J := by
        simp only [J, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists]
        exact ⟨y, hs_fin.mem_toFinset.mpr hy, rfl⟩
      exact ⟨⟨f ⟨y, hy⟩, hj⟩, hf ⟨y, hy⟩⟩
  have hJ_inj : Function.Injective (fun j : J => v j.1) := by
    rintro ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩ h
    simp only [J, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at hj₁ hj₂
    rcases hj₁ with ⟨z₁, hz₁, rfl⟩
    rcases hj₂ with ⟨z₂, hz₂, rfl⟩
    dsimp only at h
    rw [hf, hf] at h
    apply Subtype.ext
    have hzz : (⟨z₁, hs_fin.mem_toFinset.mp hz₁⟩ : s) = ⟨z₂, hs_fin.mem_toFinset.mp hz₂⟩ :=
      Subtype.ext h
    exact congrArg f hzz
  have hJ_ind : LinearIndependent ℚ (fun j : J => v j.1) := by
    have hcomp : (fun j : J => v j.1) =
        ((↑) : s → E → ℚ) ∘ (fun j : J => ⟨v j.1, hJ_range ▸ Set.mem_range_self j⟩) := rfl
    rw [hcomp]
    refine hs_ind.comp _ ?_
    intro j₁ j₂ h
    exact hJ_inj (congrArg Subtype.val h)
  have hJ_span : Submodule.span ℚ (Set.range (fun j : J => v j.1)) =
      Submodule.span ℚ (Set.range v) := by
    rw [hJ_range, hs_span]
  have hJ_card : J.card = expRank u := by
    unfold expRank
    rw [← hJ_span]
    have hfin := finrank_span_eq_card hJ_ind
    simpa [Fintype.card_coe] using hfin.symm
  exact ⟨J, hJ_ind, hJ_span, hJ_card⟩

theorem lem_4_1_monomial_binomial_ideal_and_trdeg_proved
    {A B ι E : Type*} [Field A] [Field B] [Algebra A B]
    [Fintype ι] [DecidableEq ι] [Fintype E] [DecidableEq E]
    (D : E → B) (hD : AlgebraicIndependent A D) (u : ι → E → ℕ) :
    relIdeal A (fun j : ι => monProd D (u j)) = binomialIdeal A u ∧
    Algebra.trdeg A (IntermediateField.adjoin A (Set.range (fun j : ι => monProd D (u j)))) =
      (expRank u : Cardinal) := by
  refine ⟨binomialIdeal_eq_relIdeal D hD u, ?_⟩
  let M : ι → B := fun j => monProd D (u j)
  let K : IntermediateField A B := IntermediateField.adjoin A (Set.range M)
  obtain ⟨J, hJ_ind, hJ_span, hJ_card⟩ := exists_finset_basis_of_exp u
  let MJ : J → K := fun j => ⟨M j.1, IntermediateField.subset_adjoin A _ ⟨j.1, rfl⟩⟩
  have hMJ_ind : AlgebraicIndependent A MJ := by
    have h1 : AlgebraicIndependent A (fun j : J => M j.1) :=
      algebraicIndependent_monProd_of_linearIndependent D hD (fun j : J => u j.1) hJ_ind
    exact h1.of_comp K.val
  have hD_ne : ∀ e : E, D e ≠ 0 := fun e => hD.ne_zero e
  have hM_ne : ∀ j : ι, M j ≠ 0 := fun j =>
    Finset.prod_ne_zero_iff.mpr fun e _ => pow_ne_zero _ (hD_ne e)
  let L : IntermediateField A B := IntermediateField.adjoin A (Set.range (fun i : J => M i.1))
  have h_alg_gen : ∀ j : ι, IsAlgebraic L (M j) := by
    intro j
    have hv_mem : (fun e : E => (u j e : ℚ)) ∈
        Submodule.span ℚ (Set.range (fun i : J => fun e : E => (u i.1 e : ℚ))) := by
      rw [hJ_span]
      exact Submodule.subset_span ⟨j, rfl⟩
    rw [Finsupp.mem_span_range_iff_exists_finsupp] at hv_mem
    rcases hv_mem with ⟨q, hq⟩
    let N : ℕ := ∏ i : J, (q i).den
    have hN_pos : 0 < N := Finset.prod_pos fun i _ => (q i).den_pos
    have hN_int : ∀ i : J, ∃ m : ℤ, (N : ℚ) * q i = (m : ℚ) := by
      intro i
      have hdvd : (q i).den ∣ N := Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      rcases hdvd with ⟨k, hk⟩
      refine ⟨(q i).num * (k : ℤ), ?_⟩
      have hmul : (q i) * ((q i).den : ℚ) = ((q i).num : ℚ) := Rat.mul_den_eq_num (q i)
      rw [hk]
      push_cast
      calc
        ((q i).den : ℚ) * (k : ℚ) * q i = (q i * ((q i).den : ℚ)) * (k : ℚ) := by ring
        _ = ((q i).num : ℚ) * (k : ℚ) := by rw [hmul]
    choose m hm using hN_int
    let a : J → ℕ := fun i => (m i).toNat
    let b : J → ℕ := fun i => (-m i).toNat
    have hab : ∀ i : J, (a i : ℤ) - (b i : ℤ) = m i := by
      intro i
      dsimp only [a, b]
      omega
    have hexp : ∀ e : E, N * u j e + ∑ i : J, b i * u i.1 e = ∑ i : J, a i * u i.1 e := by
      intro e
      have he0 : ∑ i : J, q i * (u i.1 e : ℚ) = (u j e : ℚ) := by
        have := congrFun hq e
        simpa [Finsupp.sum_fintype, smul_eq_mul] using this
      have he1 : (N : ℚ) * (u j e : ℚ) = ∑ i : J, (m i : ℚ) * (u i.1 e : ℚ) := by
        rw [← he0, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← mul_assoc, hm i]
      have he2 : (N : ℚ) * (u j e : ℚ) + ∑ i : J, (b i : ℚ) * (u i.1 e : ℚ) =
          ∑ i : J, (a i : ℚ) * (u i.1 e : ℚ) := by
        rw [he1, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hmi : (m i : ℚ) + (b i : ℚ) = (a i : ℚ) := by
          have := congrArg (Int.cast : ℤ → ℚ) (hab i)
          push_cast at this
          linarith
        rw [← add_mul, hmi]
      exact_mod_cast he2
    have hpow : M j ^ N * ∏ i : J, M i.1 ^ b i = ∏ i : J, M i.1 ^ a i := by
      simp only [M, monProd]
      simp_rw [← Finset.prod_pow]
      rw [Finset.prod_comm (f := fun i e => (D e ^ u i.1 e) ^ b i),
        Finset.prod_comm (f := fun i e => (D e ^ u i.1 e) ^ a i), ← Finset.prod_mul_distrib]
      refine Finset.prod_congr rfl fun e _ => ?_
      have hb' : ∏ i : J, (D e ^ u i.1 e) ^ b i = D e ^ ∑ i : J, b i * u i.1 e := by
        calc
          ∏ i : J, (D e ^ u i.1 e) ^ b i = ∏ i : J, D e ^ (b i * u i.1 e) :=
            Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
          _ = D e ^ ∑ i : J, b i * u i.1 e := Finset.prod_pow_eq_pow_sum _ _ _
      have ha' : ∏ i : J, (D e ^ u i.1 e) ^ a i = D e ^ ∑ i : J, a i * u i.1 e := by
        calc
          ∏ i : J, (D e ^ u i.1 e) ^ a i = ∏ i : J, D e ^ (a i * u i.1 e) :=
            Finset.prod_congr rfl fun i _ => by rw [← pow_mul, mul_comm]
          _ = D e ^ ∑ i : J, a i * u i.1 e := Finset.prod_pow_eq_pow_sum _ _ _
      rw [hb', ha', ← pow_mul, mul_comm (u j e) N, ← pow_add, hexp e]
    have hprod_mem : ∀ c : J → ℕ, (∏ i : J, M i.1 ^ c i) ∈ L := fun c =>
      prod_mem fun i _ => pow_mem (IntermediateField.subset_adjoin A _ (Set.mem_range_self i)) _
    let rhs : L := ⟨(∏ i : J, M i.1 ^ a i) * (∏ i : J, M i.1 ^ b i)⁻¹,
      mul_mem (hprod_mem a) (inv_mem (hprod_mem b))⟩
    have hroot : Polynomial.aeval (M j) (Polynomial.X ^ N - Polynomial.C rhs) = 0 := by
      simp only [map_sub, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
        IntermediateField.algebraMap_apply, rhs]
      have hbnz : (∏ i : J, M i.1 ^ b i) ≠ 0 :=
        Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hM_ne i.1)
      rw [sub_eq_zero]
      rw [← eq_div_iff hbnz] at hpow
      exact hpow.trans (div_eq_mul_inv _ _)
    have hne0 : (Polynomial.X ^ N - Polynomial.C rhs : Polynomial L) ≠ 0 := by
      intro h0
      have hc := congrArg (fun p : Polynomial L => p.coeff N) h0
      simp only [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_C,
        Nat.ne_of_gt hN_pos, ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc
      exact one_ne_zero hc
    exact ⟨Polynomial.X ^ N - Polynomial.C rhs, hne0, hroot⟩
  -- Every element of `K` is algebraic over `L` (`K` is generated over `L` by `{M j}`), and
  -- every element of `L` is algebraic over `Algebra.adjoin A (range MJ)` (fraction field!).
  have hLK : L ≤ K := IntermediateField.adjoin_le_iff.mpr (by
    rintro _ ⟨i, rfl⟩
    exact IntermediateField.subset_adjoin A _ ⟨i.1, rfl⟩)
  let L_in_K : IntermediateField A K := IntermediateField.adjoin A (Set.range MJ)
  let hsub_le : Algebra.adjoin A (Set.range MJ) ≤ L_in_K.toSubalgebra :=
    Algebra.adjoin_le fun x hx => IntermediateField.subset_adjoin A _ hx
  let : Algebra (Algebra.adjoin A (Set.range MJ)) L_in_K :=
    (Subalgebra.inclusion hsub_le).toRingHom.toAlgebra
  have h_alg_L_over_sub : Algebra.IsAlgebraic (Algebra.adjoin A (Set.range MJ)) L_in_K := by
    refine ⟨fun x => ?_⟩
    have hmem : x.1 ∈ IntermediateField.adjoin A (Set.range MJ) := x.2
    rw [IntermediateField.mem_adjoin_iff_div] at hmem
    rcases hmem with ⟨p, hp, q, hq, hxq⟩
    by_cases hq0 : q = 0
    · rw [hq0, div_zero] at hxq
      have hx0 : x = 0 := Subtype.ext hxq
      rw [hx0]
      exact isAlgebraic_zero
    · refine ⟨Polynomial.C ⟨q, hq⟩ * Polynomial.X - Polynomial.C ⟨p, hp⟩, ?_, ?_⟩
      · intro h0
        have hc := congrArg (fun f : Polynomial (Algebra.adjoin A (Set.range MJ)) => f.coeff 1) h0
        simp only [Polynomial.coeff_sub, Polynomial.coeff_C_mul_X, Polynomial.coeff_C, one_ne_zero,
          ↓reduceIte, sub_zero, Polynomial.coeff_zero] at hc
        exact hq0 (congrArg Subtype.val hc)
      · apply Subtype.ext
        rw [map_sub, map_mul, Polynomial.aeval_C, Polynomial.aeval_C, Polynomial.aeval_X]
        change q * x.1 - p = 0
        rw [hxq, mul_div_cancel₀ _ hq0, sub_self]
  have hK_alg_over_L : Algebra.IsAlgebraic L_in_K K := by
    let φ : L ≃ₐ[A] L_in_K :=
      { toFun := fun z => ⟨⟨z.1, hLK z.2⟩, by
          have hz : z.1 ∈ L := z.2
          let S2 : IntermediateField A B := L_in_K.map (IsScalarTower.toAlgHom A K B)
          have hLS : L ≤ S2 := by
            rw [IntermediateField.adjoin_le_iff]
            rintro _ ⟨i, rfl⟩
            exact ⟨MJ i, IntermediateField.subset_adjoin A _ ⟨i, rfl⟩, rfl⟩
          rcases hLS hz with ⟨w, hw, hwx⟩
          have : w = ⟨z.1, hLK z.2⟩ := Subtype.ext hwx
          rwa [← this]⟩
        invFun := fun z => ⟨z.1.1, by
          have hz : z.1 ∈ L_in_K := z.2
          let S3 : IntermediateField A K := L.comap (IsScalarTower.toAlgHom A K B)
          have hL3 : L_in_K ≤ S3 := by
            rw [IntermediateField.adjoin_le_iff]
            rintro _ ⟨i, rfl⟩
            exact IntermediateField.subset_adjoin A _ ⟨i, rfl⟩
          exact hL3 hz⟩
        left_inv := fun _ => rfl
        right_inv := fun _ => rfl
        map_mul' := fun _ _ => rfl
        map_add' := fun _ _ => rfl
        commutes' := fun _ => rfl }
    have hgen_alg : ∀ y ∈ Set.range (fun j : ι =>
        (⟨M j, IntermediateField.subset_adjoin A _ ⟨j, rfl⟩⟩ : K)),
        IsIntegral L_in_K y := by
      rintro _ ⟨j, rfl⟩
      rw [← isAlgebraic_iff_isIntegral]
      obtain ⟨P, hP0, hProot⟩ := h_alg_gen j
      refine ⟨P.map φ.toRingHom, (Polynomial.map_ne_zero_iff φ.injective).mpr hP0, ?_⟩
      apply Subtype.ext
      have hval : ∀ Q : Polynomial L,
          (Polynomial.aeval (⟨M j, IntermediateField.subset_adjoin A _ ⟨j, rfl⟩⟩ : K)
            (Q.map φ.toRingHom) : K).1 = Polynomial.aeval (M j) Q := by
        intro Q
        induction Q using Polynomial.induction_on' with
        | add p q hp hq =>
          simp only [Polynomial.map_add, map_add, IntermediateField.coe_add, hp, hq]
        | monomial n a => simp [Polynomial.map_monomial, φ]
      rw [hval P, hProot]
      rfl
    have h_alg_adjoin := IntermediateField.isAlgebraic_adjoin hgen_alg
    refine ⟨fun x => ?_⟩
    have hx_mem : x ∈ IntermediateField.adjoin L_in_K
        (Set.range (fun j : ι => (⟨M j, IntermediateField.subset_adjoin A _ ⟨j, rfl⟩⟩ : K))) := by
      let S : IntermediateField A B :=
        ((IntermediateField.adjoin L_in_K
          (Set.range (fun j : ι => (⟨M j, IntermediateField.subset_adjoin A _ ⟨j, rfl⟩⟩ : K)))).restrictScalars A).map
          (IsScalarTower.toAlgHom A K B)
      have hKS : K ≤ S := by
        rw [IntermediateField.adjoin_le_iff]
        rintro _ ⟨j, rfl⟩
        exact ⟨⟨M j, IntermediateField.subset_adjoin A _ ⟨j, rfl⟩⟩,
          IntermediateField.subset_adjoin L_in_K _ ⟨j, rfl⟩, rfl⟩
      rcases hKS x.2 with ⟨y, hy, hyx⟩
      have : y = x := Subtype.ext hyx
      rwa [← this]
    have h1 := h_alg_adjoin.isAlgebraic ⟨x, hx_mem⟩
    rcases h1 with ⟨P, hP0, hProot⟩
    refine ⟨P, hP0, ?_⟩
    have hval := Polynomial.aeval_algHom_apply
      (IntermediateField.val (IntermediateField.adjoin L_in_K
        (Set.range (fun j : ι => (⟨M j, IntermediateField.subset_adjoin A _ ⟨j, rfl⟩⟩ : K)))))
      ⟨x, hx_mem⟩ P
    simpa [hProot] using hval
  have h_isAlg : Algebra.IsAlgebraic (Algebra.adjoin A (Set.range MJ)) K := by
    have : IsScalarTower (Algebra.adjoin A (Set.range MJ)) L_in_K K :=
      IsScalarTower.of_algebraMap_eq (fun _ => rfl)
    exact Algebra.IsAlgebraic.trans (Algebra.adjoin A (Set.range MJ)) L_in_K K
  have hTB : IsTranscendenceBasis A MJ :=
    isTranscendenceBasis_iff_algebraicIndependent_isAlgebraic.mpr ⟨hMJ_ind, h_isAlg⟩
  have htrdeg := hTB.lift_cardinalMk_eq_trdeg
  simpa [hJ_card] using htrdeg.symm

/-! ### 5. Lemma 4.1 Full Statement (Artin Binomial Ideal) -/

theorem lem_4_1_artin_binomial_ideal_proved
    {A B G ι : Type*} [Field A] [Field B] [Algebra A B] [Group G] [Fintype G]
    [Fintype ι] [DecidableEq ι]
    (S : ZetaFactorizationSystem A B G) (H : ι → Subgroup G) :
    relIdeal A (fun j : ι => S.zetaFn (H j)) =
      Ideal.span
        { p : MvPolynomial ι A |
          ∃ α β : ι →₀ ℕ,
            (∏ j : ι, S.zetaFn (H j) ^ α j = ∏ j : ι, S.zetaFn (H j) ^ β j) ∧
            p = MvPolynomial.monomial α (1 : A) - MvPolynomial.monomial β (1 : A) } := by
  have hmon : (fun j : ι => S.zetaFn (H j)) =
      (fun j : ι => monProd S.artinL (fun ρ : S.Irrep => S.dimFixed (H j) ρ)) := by
    ext j
    exact S.hzetaFn_eq (H j)
  rw [hmon, binomialIdeal_eq_relIdeal S.artinL S.hartinL_indep]
  unfold binomialIdeal
  congr 1
  ext p
  simp only [Set.mem_ofPred_eq]
  constructor
  · rintro ⟨α, β, hαβ, rfl⟩
    refine ⟨α, β, ?_, rfl⟩
    simp_rw [S.hzetaFn_eq, ← Finset.prod_pow]
    rw [Finset.prod_comm, Finset.prod_comm (f := fun j ρ => (S.artinL ρ ^ S.dimFixed (H j) ρ) ^ β j)]
    refine Finset.prod_congr rfl fun ρ _ => ?_
    have h1 : ∏ j : ι, (S.artinL ρ ^ S.dimFixed (H j) ρ) ^ α j =
        S.artinL ρ ^ ∑ j : ι, α j * S.dimFixed (H j) ρ := by
      calc
        ∏ j : ι, (S.artinL ρ ^ S.dimFixed (H j) ρ) ^ α j =
            ∏ j : ι, S.artinL ρ ^ (α j * S.dimFixed (H j) ρ) :=
          Finset.prod_congr rfl fun j _ => by rw [← pow_mul, mul_comm]
        _ = S.artinL ρ ^ ∑ j : ι, α j * S.dimFixed (H j) ρ := Finset.prod_pow_eq_pow_sum _ _ _
    have h2 : ∏ j : ι, (S.artinL ρ ^ S.dimFixed (H j) ρ) ^ β j =
        S.artinL ρ ^ ∑ j : ι, β j * S.dimFixed (H j) ρ := by
      calc
        ∏ j : ι, (S.artinL ρ ^ S.dimFixed (H j) ρ) ^ β j =
            ∏ j : ι, S.artinL ρ ^ (β j * S.dimFixed (H j) ρ) :=
          Finset.prod_congr rfl fun j _ => by rw [← pow_mul, mul_comm]
        _ = S.artinL ρ ^ ∑ j : ι, β j * S.dimFixed (H j) ρ := Finset.prod_pow_eq_pow_sum _ _ _
    rw [h1, h2, hαβ ρ]
  · rintro ⟨α, β, hprod, rfl⟩
    refine ⟨α, β, ?_, rfl⟩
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
      have hmon' : ∀ j : ι, monProd S.artinL (fun ρ => S.dimFixed (H j) ρ) = S.zetaFn (H j) :=
        fun j => (S.hzetaFn_eq (H j)).symm
      simp_rw [hmon']
      exact hprod
    have hinj := algebraicIndependent_iff_injective_aeval.mp S.hartinL_indep
    have hmon_eq := hinj heq
    have hexp_eq : monExpMap (fun j ρ => S.dimFixed (H j) ρ) α =
        monExpMap (fun j ρ => S.dimFixed (H j) ρ) β := by
      by_contra hne
      have hc := congrArg (fun q : MvPolynomial S.Irrep A =>
        q.coeff (monExpMap (fun j ρ => S.dimFixed (H j) ρ) α)) hmon_eq
      simp only [MvPolynomial.coeff_monomial, ↓reduceIte, Ne.symm hne] at hc
      exact one_ne_zero hc
    intro ρ
    exact congrFun (congrArg DFunLike.coe hexp_eq) ρ

end TwoZeta.Proofs
