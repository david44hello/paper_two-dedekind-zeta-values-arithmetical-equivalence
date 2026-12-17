/-
Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.

Core definitions and explicit data bundles for:
  "Two Dedekind Zeta Values Recognize Arithmetical Equivalence of Number Fields" (v1.07).

Design principles:
- Zero custom kernel declarations anywhere in the project (only standard Lean foundations).
- Every external/prior or upstream input enters transparently as an explicit named hypothesis
  with proved non-vacuity witnesses (`ZetaFactorizationSystem.nonempty_trivial_witness`,
  `CarlsonData.nonempty_witness`).
- All algebraic, representation-theoretic, polynomial-ideal, transcendence-degree,
  linear-disjointness, cyclic-subgroup-rank, normal-closure-tower, A_4, S_3, and
  Perlis GL_3(F_2) results are stated directly in Mathlib types without abstract wrappers.
-/

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Basic.Complex.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.LinearDisjoint
import Mathlib.GroupTheory.Coset.Basic
import Mathlib.GroupTheory.Index
import Mathlib.GroupTheory.SpecificGroups.Alternating
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs
import Mathlib.RepresentationTheory.Basic
import Mathlib.RingTheory.AlgebraicIndependent.TranscendenceBasis

noncomputable section

namespace TwoZeta

open scoped BigOperators

/-! ### 1. Parity Signs, Complex-Conjugation Projection, and Period Lattice (§1, §2.1) -/

/-- The parity sign `s_n := (-1)^(n - 1)` (`+1` for odd `n ≥ 1`, `-1` for even `n ≥ 2`).
Frozen v1.07 TeX L322, L509. -/
def paritySign (n : ℕ) : ℤ := (-1 : ℤ) ^ (n - 1)

/-- Complex-conjugation projection onto the `s_n`-eigenspace of `ℂ`:
`pr_n(z) := (z + s_n * conj(z)) / 2`. Frozen v1.07 TeX Lemma 2.1, L549. -/
def conjProj (n : ℕ) (z : ℂ) : ℂ :=
  (z + (paritySign n : ℂ) * starRingEnd ℂ z) / 2

/-- Real regulator coordinate `η_n(z)`: `Re(z)` for odd `n`, `Im(z)` for even `n`.
Frozen v1.07 TeX Lemma 2.1, L555. -/
def etaCoord (n : ℕ) (z : ℂ) : ℝ :=
  if Odd n then z.re else z.im

/-- The rational period lattice `(2πi)^n ℚ ⊂ ℂ`. Frozen v1.07 TeX §2.1, L528. -/
def periodLattice (n : ℕ) : Set ℂ :=
  { w : ℂ | ∃ q : ℚ, w = (q : ℂ) * (2 * Real.pi * Complex.I) ^ n }

/-- Explicit input data for the projection half of Lemma 2.1 (`paperB_106_v1.07.tex` L540–565).
Note: `h_conj` (`z(cx) ≡ conj(z(x)) mod (2πi)^n ℚ`) is the first conclusion of Lemma 2.1 (proved
in the paper from motivic Betti–de Rham comparison functoriality `[Car80, DG05]`, not formalized
here due to missing motivic cohomology in Mathlib); `lem_2_1_conj_equiv_and_proj` proves all
subsequent projection deductions (1), (2), and (3) unconditionally from `CarlsonData`. -/
structure CarlsonData (n : ℕ) (E : Type*) [AddCommGroup E] [Module ℚ E] where
  cAct : E →ₗ[ℚ] E
  hcAct : cAct.comp cAct = LinearMap.id
  z : E → ℂ
  h_add : ∀ x y : E, z (x + y) - (z x + z y) ∈ periodLattice n
  h_smul : ∀ (q : ℚ) (x : E), z (q • x) - (q : ℂ) * z x ∈ periodLattice n
  h_conj : ∀ x : E, z (cAct x) - starRingEnd ℂ (z x) ∈ periodLattice n

/-- Eigenspace `{x ∈ E | cAct x = s • x}` of a `K`-linear operator `cAct`. -/
def opEigenspace {K E : Type*} [Field K] [AddCommGroup E] [Module K E]
    (cAct : E →ₗ[K] E) (s : K) : Submodule K E :=
  LinearMap.ker (cAct - s • LinearMap.id)

/-! ### 2. `G`-Representations, `W_n`, `W_1`, Block Endomorphisms, and Equivariant Maps (§3) -/

/-- Left `G`-action on `G → K` by right translation `(h · f)(g) := f(g * h)`.
Frozen v1.07 TeX §3, L669. -/
def rightTransLinear (K G : Type*) [Field K] [Group G] (h : G) :
    (G → K) →ₗ[K] (G → K) where
  toFun f g := f (g * h)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Regular left representation of `G` on `G → K` via right translation. -/
def rightTransRep (K G : Type*) [Field K] [Group G] : Representation K G (G → K) where
  toFun := rightTransLinear K G
  map_one' := by
    ext f g
    simp [rightTransLinear]
  map_mul' h₁ h₂ := by
    ext f g
    simp [rightTransLinear, mul_assoc]

/-- The `K`-subspace `W_n := {f : G → K | ∀ g, f(c * g) = s_n * f(g)}` for `n ≥ 2`.
Frozen v1.07 TeX §3, L668. -/
def WSpace (K G : Type*) [Field K] [Group G] (c : G) (n : ℕ) : Submodule K (G → K) where
  carrier := { f : G → K | ∀ g : G, f (c * g) = (paritySign n : K) * f g }
  zero_mem' _ := by simp
  add_mem' hf₁ hf₂ g := by simp [hf₁ g, hf₂ g, mul_add]
  smul_mem' a f hf g := by simp [hf g]; ring

/-- The weight-1 sum-zero `K`-subspace
`W_1 := {f : G → K | (∀ g, f(c * g) = f(g)) ∧ ∑ g, f(g) = 0}`.
Frozen v1.07 TeX §3, L673. -/
def W1Space (K G : Type*) [Field K] [Group G] [Fintype G] (c : G) : Submodule K (G → K) where
  carrier := { f : G → K | (∀ g : G, f (c * g) = f g) ∧ ∑ g : G, f g = 0 }
  zero_mem' := ⟨fun _ => rfl, by simp⟩
  add_mem' hf₁ hf₂ :=
    ⟨fun g => by simp [hf₁.1 g, hf₂.1 g], by simp [Finset.sum_add_distrib, hf₁.2, hf₂.2]⟩
  smul_mem' a f hf :=
    ⟨fun g => by simp [hf.1 g], by simp [← Finset.mul_sum, hf.2]⟩

/-- Left `G`-representation on `W_n` (`n ≥ 2`) induced by right translation. -/
def WRep (K G : Type*) [Field K] [Group G] (c : G) (n : ℕ) :
    Representation K G (WSpace K G c n) where
  toFun h :=
    { toFun := fun f =>
        ⟨fun g => f.1 (g * h), fun g => by
          have := f.2 (g * h)
          simpa [mul_assoc] using this⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f g
    simp
  map_mul' h₁ h₂ := by
    ext f g
    simp [mul_assoc]

/-- Left `G`-representation on `W_1` induced by right translation. -/
def W1Rep (K G : Type*) [Field K] [Group G] [Fintype G] (c : G) :
    Representation K G (W1Space K G c) where
  toFun h :=
    { toFun := fun f =>
        ⟨fun g => f.1 (g * h),
          ⟨fun g => by
            have := f.2.1 (g * h)
            simpa [mul_assoc] using this,
           by
            have hbij : Function.Bijective (fun g : G => g * h) :=
              (Equiv.mulRight h).bijective
            simpa using Fintype.sum_bijective (fun g : G => g * h) hbij _ _ (fun _ => rfl) |>.trans f.2.2⟩⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext f g
    simp
  map_mul' h₁ h₂ := by
    ext f g
    simp [mul_assoc]

/-- The `s`-eigenspace of `ρ c` inside a `G`-representation `ρ`. -/
def repEigenspace {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (c : G) (s : K) : Submodule K V :=
  opEigenspace (ρ c) s

/-- The `H`-fixed submodule `V^H := {v ∈ V | ∀ h ∈ H, ρ h v = v}`. -/
def fixedSubmodule {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (H : Subgroup G) : Submodule K V where
  carrier := { v : V | ∀ h ∈ H, ρ h v = v }
  zero_mem' h _ := map_zero (ρ h)
  add_mem' hv₁ hv₂ h hh := by simp [map_add, hv₁ h hh, hv₂ h hh]
  smul_mem' a v hv h hh := by simp [map_smul, hv h hh]

/-- Submodule of `G`-equivariant `K`-linear maps `Hom_{K[G]}(V₁, V₂)`. -/
def EquivMap {K G V₁ V₂ : Type*} [Field K] [Group G]
    [AddCommGroup V₁] [Module K V₁] [AddCommGroup V₂] [Module K V₂]
    (ρ₁ : Representation K G V₁) (ρ₂ : Representation K G V₂) :
    Submodule K (V₁ →ₗ[K] V₂) where
  carrier := { Φ : V₁ →ₗ[K] V₂ | ∀ g : G, Φ.comp (ρ₁ g) = (ρ₂ g).comp Φ }
  zero_mem' g := by simp
  add_mem' h₁ h₂ g := by
    ext v
    have e1 := congrArg (fun f => f v) (h₁ g)
    have e2 := congrArg (fun f => f v) (h₂ g)
    simp only [LinearMap.comp_apply, LinearMap.add_apply] at e1 e2 ⊢
    rw [map_add, e1, e2]
  smul_mem' a Φ hΦ g := by
    ext v
    have e := congrArg (fun f => f v) (hΦ g)
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at e ⊢
    rw [map_smul, e]

/-- The multiplicity `m_{n,ρ}` from eq. (1.1), L325:
`dim ρ^{(c = s_n)}` for `n ≥ 2`, and `0` if `(n = 1 ∧ isTriv)` else `dim ρ^{(c = +1)}`. -/
def repMult {K G V : Type*} [Field K] [Group G] [AddCommGroup V] [Module K V]
    (ρ : Representation K G V) (c : G) (n : ℕ) (isTriv : Bool := false) : ℕ :=
  if n = 1 ∧ isTriv then 0 else Module.finrank K (repEigenspace ρ c (paritySign n : K))

/-- The block-diagonal linear endomorphism `⨁_{ρ ∈ I} (id_{ρ^H} ⊗ X_ρ)` acting on
`((ρ : I) → Fin (d ρ) → Fin (m ρ) → B)`. Used in Theorem 1.2(2) (`eq:det-invariants`, L888). -/
def blockDiagEnd {B I : Type*} [CommRing B]
    (d m : I → ℕ) (X : (ρ : I) → Matrix (Fin (m ρ)) (Fin (m ρ)) B) :
    ((ρ : I) → Fin (d ρ) → Fin (m ρ) → B) →ₗ[B] ((ρ : I) → Fin (d ρ) → Fin (m ρ) → B) where
  toFun v ρ a := Matrix.mulVec (X ρ) (v ρ a)
  map_add' u v := by ext ρ a b; simp [Matrix.mulVec_add]
  map_smul' r v := by ext ρ a b; simp [Matrix.mulVec_smul]

/-! ### 3. Polynomial Relation Ideals, Monomials, and Permutation Characters (§1, §4, §5) -/

/-- The polynomial relation ideal `I_A(f)` over a base field `A` of a family `f : ι → B`,
defined as the kernel of `MvPolynomial.aeval f : MvPolynomial ι A →ₐ[A] B`. -/
def relIdeal (A : Type*) {B ι : Type*} [CommRing A] [CommRing B] [Algebra A B]
    (f : ι → B) : Ideal (MvPolynomial ι A) :=
  RingHom.ker (MvPolynomial.aeval (R := A) f).toRingHom

/-- The monomial `∏ e, D e ^ u e` in a family `D : E → B` with exponent vector `u : E → ℕ`. -/
def monProd {B E : Type*} [CommMonoid B] [Fintype E] (D : E → B) (u : E → ℕ) : B :=
  ∏ e : E, D e ^ u e

/-- The binomial ideal `⟨Y^α - Y^β : ∑ j, α j * u j = ∑ j, β j * u j⟩` in `MvPolynomial ι A`. -/
def binomialIdeal (A : Type*) {ι E : Type*} [CommRing A] [Fintype ι]
    (u : ι → E → ℕ) : Ideal (MvPolynomial ι A) :=
  Ideal.span
    { p : MvPolynomial ι A |
      ∃ α β : ι →₀ ℕ,
        (∀ e : E, ∑ j : ι, α j * u j e = ∑ j : ι, β j * u j e) ∧
        p = MvPolynomial.monomial α (1 : A) - MvPolynomial.monomial β (1 : A) }

/-- The scaled binomial ideal
`⟨∏ (a_j⁻¹ Y_j)^{α_j} - ∏ (a_j⁻¹ Y_j)^{β_j} : ∑ α_j u_j = ∑ β_j u_j⟩` in `MvPolynomial ι A`
for nonzero scalars `a : ι → Aˣ`. Frozen v1.07 TeX Theorem 1.1(1), L354–358. -/
def scaledBinomialIdeal (A : Type*) {ι E : Type*} [Field A] [Fintype ι]
    (a : ι → Aˣ) (u : ι → E → ℕ) : Ideal (MvPolynomial ι A) :=
  Ideal.span
    { p : MvPolynomial ι A |
      ∃ α β : ι →₀ ℕ,
        (∀ e : E, ∑ j : ι, α j * u j e = ∑ j : ι, β j * u j e) ∧
        p = MvPolynomial.monomial α (∏ j : ι, ((a j : A)⁻¹) ^ (α j)) -
            MvPolynomial.monomial β (∏ j : ι, ((a j : A)⁻¹) ^ (β j)) }

/-- The `ℚ`-rank of a finite family of exponent vectors `u : ι → E → ℕ`. -/
def expRank {ι E : Type*} (u : ι → E → ℕ) : ℕ :=
  Module.finrank ℚ (Submodule.span ℚ (Set.range (fun j : ι => fun e : E => (u j e : ℚ))))

/-- The permutation character `θ_H = Ind_H^G 1` of a subgroup `H ≤ G`, evaluated at `g ∈ G`:
`θ_H(g) := #{xH ∈ G/H | g • (xH) = xH}` as a rational number. Frozen v1.07 TeX §1, §4, §5. -/
def permChar {G : Type*} [Group G] [Fintype G] (H : Subgroup G) (g : G) : ℚ :=
  (Nat.card { q : G ⧸ H // g • q = q } : ℚ)

/-- For `H = ⊤` (corresponding to `F = ℚ`), `permChar ⊤ g = 1` for every `g ∈ G`. -/
theorem permChar_top {G : Type*} [Group G] [Fintype G] (g : G) :
    permChar (⊤ : Subgroup G) g = 1 := by
  unfold permChar
  rw [Nat.cast_eq_one]
  have hfix : ∀ q : G ⧸ (⊤ : Subgroup G), g • q = q := by
    intro q
    induction q using Quotient.inductionOn' with
    | h x =>
      exact QuotientGroup.eq.mpr trivial
  refine (Nat.card_congr
    { toFun := Subtype.val
      invFun := fun q => ⟨q, hfix q⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }).trans ?_
  rw [← Subgroup.index_eq_card, Subgroup.index_top]

/-- Two subgroups `H₁, H₂ ≤ G` are Gassmann equivalent iff they have the same permutation
character `Ind_{H₁}^G 1 ≅ Ind_{H₂}^G 1`. Frozen v1.07 TeX §1, L99. -/
def GassmannEquiv {G : Type*} [Group G] [Fintype G] (H₁ H₂ : Subgroup G) : Prop :=
  permChar H₁ = permChar H₂

/-- Conjugacy relation on subgroups of `G`. -/
def SubgroupConj {G : Type*} [Group G] (H₁ H₂ : Subgroup G) : Prop :=
  ∃ g : G, Subgroup.map (MulAut.conj g).toMonoidHom H₁ = H₂

/-- Conjugacy is an equivalence relation on subgroups of `G`. -/
theorem subgroupConj_equivalence (G : Type*) [Group G] :
    Equivalence (SubgroupConj (G := G)) where
  refl H := ⟨1, by ext x; simp [Subgroup.mem_map]⟩
  symm := by
    rintro H₁ H₂ ⟨g, rfl⟩
    refine ⟨g⁻¹, ?_⟩
    ext x
    simp [Subgroup.mem_map, mul_assoc]
  trans := by
    rintro H₁ H₂ H₃ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩
    refine ⟨g₂ * g₁, ?_⟩
    ext x
    simp [Subgroup.mem_map, mul_assoc]

/-- Setoid of conjugacy classes of cyclic subgroups of `G`. Frozen v1.07 TeX Thm 1.1(4), L409. -/
def cyclicSubgroupConjSetoid (G : Type*) [Group G] :
    Setoid { H : Subgroup G // IsCyclic H } where
  r H₁ H₂ := SubgroupConj H₁.1 H₂.1
  iseqv :=
    { refl := fun H => (subgroupConj_equivalence G).refl H.1
      symm := fun h => (subgroupConj_equivalence G).symm h
      trans := fun h₁ h₂ => (subgroupConj_equivalence G).trans h₁ h₂ }

/-- Exact number of conjugacy classes of cyclic subgroups of a finite group `G`. -/
def numCyclicConjClasses (G : Type*) [Group G] [Fintype G] : ℕ :=
  Nat.card (Quotient (cyclicSubgroupConjSetoid G))

/-! ### 4. Named Concrete Objects for Examples 5.2 and 5.3 (§5) -/

/-- The trivial `1`-dimensional `ℚ`-representation of `S_3 = Equiv.Perm (Fin 3)`. -/
def s3TrivRep : Representation ℚ (Equiv.Perm (Fin 3)) (Fin 1 → ℚ) where
  toFun _ := 1
  map_one' := rfl
  map_mul' _ _ := by simp

/-- The sign `1`-dimensional `ℚ`-representation of `S_3 = Equiv.Perm (Fin 3)`. -/
def s3SgnRep : Representation ℚ (Equiv.Perm (Fin 3)) (Fin 1 → ℚ) where
  toFun σ := ((Equiv.Perm.sign σ : ℤ) : ℚ) • (1 : Module.End ℚ (Fin 1 → ℚ))
  map_one' := by simp
  map_mul' σ τ := by
    ext v i
    simp [map_mul]
    ring

/-- The standard `2`-dimensional subspace `{v : Fin 3 → ℚ | v 0 + v 1 + v 2 = 0}`. -/
def s3StdSpace : Submodule ℚ (Fin 3 → ℚ) where
  carrier := { v : Fin 3 → ℚ | v 0 + v 1 + v 2 = 0 }
  zero_mem' := by simp
  add_mem' {u v} hu hv := by
    change u 0 + u 1 + u 2 = 0 at hu
    change v 0 + v 1 + v 2 = 0 at hv
    change (u 0 + v 0) + (u 1 + v 1) + (u 2 + v 2) = 0
    linarith
  smul_mem' a {v} hv := by
    change v 0 + v 1 + v 2 = 0 at hv
    change a * v 0 + a * v 1 + a * v 2 = 0
    linear_combination a * hv

/-- The standard `2`-dimensional irreducible `ℚ`-representation `V_2` of `S_3` on `s3StdSpace`
via coordinate permutation `(σ · v)(i) = v(σ⁻¹ i)`. -/
def s3StdRep : Representation ℚ (Equiv.Perm (Fin 3)) s3StdSpace where
  toFun σ :=
    { toFun := fun v =>
        ⟨fun i => v.1 (σ⁻¹ i), by
          have hv0 : v.1 0 + v.1 1 + v.1 2 = 0 := v.2
          have hv : ∑ i : Fin 3, v.1 i = 0 := by
            rw [Fin.sum_univ_three]
            exact hv0
          have hsum : ∑ i : Fin 3, v.1 (σ⁻¹ i) = ∑ i : Fin 3, v.1 i :=
            Equiv.sum_comp σ⁻¹ v.1
          have h1 := hsum.trans hv
          rw [Fin.sum_univ_three] at h1
          exact h1⟩
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  map_one' := by
    ext v i
    simp
  map_mul' σ τ := by
    ext v i
    simp [mul_inv_rev]

/-- Perlis's first degree-7 subgroup `H₁ ≤ GL_3(F_2)`: stabilizer of the nonzero vector
`e₀ = ![1, 0, 0] ∈ (ZMod 2)^3`. Frozen v1.07 TeX Example 5.3, L1147. -/
def perlisH1 : Subgroup (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) where
  carrier := { g | g.1.mulVec ![1, 0, 0] = ![1, 0, 0] }
  one_mem' := by simp
  mul_mem' {a b} ha hb := by
    change (a.1 * b.1).mulVec ![1, 0, 0] = ![1, 0, 0]
    rw [← Matrix.mulVec_mulVec, hb, ha]
  inv_mem' {a} ha := by
    change (a⁻¹.1).mulVec ![1, 0, 0] = ![1, 0, 0]
    have hinv : a⁻¹.1 * a.1 = 1 := by simp
    have h1 : (a⁻¹.1 * a.1).mulVec ![1, 0, 0] = ![1, 0, 0] := by simp
    rw [← Matrix.mulVec_mulVec, ha] at h1
    exact h1

/-- Perlis's second degree-7 subgroup `H₂ ≤ GL_3(F_2)`: stabilizer of the `2`-dimensional
subspace `{v : Fin 3 → ZMod 2 | v 2 = 0}`. Frozen v1.07 TeX Example 5.3, L1147. -/
def perlisH2 : Subgroup (Matrix.GeneralLinearGroup (Fin 3) (ZMod 2)) where
  carrier := { g | ∀ v : Fin 3 → ZMod 2, v 2 = 0 → (g.1.mulVec v) 2 = 0 }
  one_mem' v hv := by simpa using hv
  mul_mem' {a b} ha hb v hv := by
    change ((a.1 * b.1).mulVec v) 2 = 0
    rw [← Matrix.mulVec_mulVec]
    exact ha _ (hb v hv)
  inv_mem' {a} ha v hv := by
    classical
    let S : Finset (Fin 3 → ZMod 2) := Finset.univ.filter (fun w => w 2 = 0)
    have hinv : a⁻¹.1 * a.1 = 1 := by simp
    have hinj : Set.InjOn (fun w => a.1.mulVec w) (S : Set (Fin 3 → ZMod 2)) := by
      intro x _ y _ hxy
      dsimp only at hxy
      have := congrArg (a⁻¹.1.mulVec) hxy
      rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec,
        Matrix.one_mulVec] at this
      exact this
    have hmaps : Set.MapsTo (fun w => a.1.mulVec w) (S : Set (Fin 3 → ZMod 2))
        (S : Set (Fin 3 → ZMod 2)) := by
      intro w hw
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
      exact ha w hw
    have hsurj : Set.SurjOn (fun w => a.1.mulVec w) (S : Set (Fin 3 → ZMod 2))
        (S : Set (Fin 3 → ZMod 2)) :=
      Finset.surjOn_of_injOn_of_card_le _ hmaps hinj le_rfl
    have hvS : v ∈ (S : Set (Fin 3 → ZMod 2)) := by simp [S, hv]
    obtain ⟨w, hwS, hwv⟩ := hsurj hvS
    dsimp only at hwv
    have hw2 : w 2 = 0 := by
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_univ, true_and] at hwS
      exact hwS
    have hwa : a⁻¹.1.mulVec v = w := by
      rw [← hwv, Matrix.mulVec_mulVec, hinv, Matrix.one_mulVec]
    rw [hwa]
    exact hw2

/-! ### 5. Conditional Transfer Bundle for Theorem 1.1 & Corollary 1.3 -/

/-- Supplied factorization and analytic-evaluation data for conditional transfer of
Theorem 1.1, Corollary 1.3, and the two-value consequence of Proposition 1.4.

Provenance & scope (see `AUDIT_NOTES.md` and `WHAT_TO_READ.md`):
- `hD_indep`, `hzetaVal_eq`, `hregVal_eq` package the outputs of **Theorem 1.2** (whose algebraic
  cores — Frobenius reciprocity `lem_3_1_*`, generic block determinant independence
  `thm_1_2_1_generic_block_det_indep`, and block-diagonal determinant identity
  `thm_1_2_2_block_det_invariants` — are proved separately; the full arithmetic-Borel bridge
  connecting `T_n` to `ζ_F(n)` and `Reg(F)` via `[Goe26a, Cor. 1.3]` (UNREFEREED) and
  `[Bor77, BG02, Zag91]` (refereed) is NOT formalized here).
- `hartinL_indep` is algebraic independence of irreducible Artin `L`-functions on `Re(s) > 1`
  (prior refereed theorem `[CN19, Cor. 9]`, and the character-separation core of Lemma 4.1 is
  proved unconditionally in `lem_4_1_character_lagrange_indep`); `hzetaFn_eq` is Artin
  factorization including ramified Euler factors (Dokchitser–Dokchitser, `arXiv:0709.2852`,
  Example 2.6, with Artin additivity).
- `evalAt n : ZetaRing →* B` with `heval` models evaluation of holomorphic Dedekind zeta
  products at `s = n ≥ 2`; scalar cancellation (`eq:scalar-cancel`) is NOT assumed — it is
  PROVED from `hzetaFn_eq` and `heval` in `thm_1_1_2a_exact_ideal_and_trdeg`. -/
structure ZetaFactorizationSystem (A B : Type*) [Field A] [Field B] [Algebra A B]
    (G : Type*) [Group G] [Fintype G] where
  /-- Index type for `G-hat` (irreducible representations of `G` over `Qbar`). -/
  Irrep : Type
  [fintypeIrrep : Fintype Irrep]
  [decEqIrrep : DecidableEq Irrep]
  /-- Distinguished trivial representation `1 ∈ G-hat`. -/
  triv : Irrep
  /-- Dimension `dim ρ > 0` of each irreducible `ρ ∈ G-hat`. -/
  irrepDim : Irrep → ℕ
  hirrepDim_pos : ∀ ρ : Irrep, 0 < irrepDim ρ
  /-- Multiplicity `m_{n,ρ} = dim ρ^{(c = s_n)}` (`n ≥ 2`) and `m_{1,ρ}` (`m_{1,1} = 0`). -/
  mult : ℕ → Irrep → ℕ
  /-- Opposite-parity eigenspace splitting `m_{p,ρ} + m_{q,ρ} = dim ρ` for `p` even, `q` odd
  (proved from representation theory in `parity_covering`). -/
  hmult_parity : ∀ {p q : ℕ}, 2 ≤ p → 2 ≤ q → Even p → Odd q →
    ∀ ρ : Irrep, mult p ρ + mult q ρ = irrepDim ρ
  /-- Trivial representation always lies in odd-weight `I_q` (`q ≥ 3` odd) with `m_{q,1} = 1`. -/
  hmult_triv_odd : ∀ {q : ℕ}, 2 ≤ q → Odd q → mult q triv = 1
  /-- Trivial representation is excluded from weight `1` (`m_{1,1} = 0`). -/
  hmult_triv_one : mult 1 triv = 0
  /-- Invariant dimension `dim ρ^H` for each subgroup `H ≤ G` and `ρ ∈ G-hat`. -/
  dimFixed : Subgroup G → Irrep → ℕ
  /-- `dim 1^H = 1` for every subgroup `H ≤ G`. -/
  hdimFixed_triv : ∀ H : Subgroup G, dimFixed H triv = 1
  /-- `ℚ`-linear relations among `(dim ρ^{H_j})_{ρ ∈ G-hat}` coincide with `ℚ`-linear relations
  among permutation characters `permChar H_j` (character orthogonality; refereed). -/
  hdimFixed_linRel_iff_permChar : ∀ {k : ℕ} (H : Fin k → Subgroup G) (c : Fin k → ℚ),
    (∀ ρ : Irrep, ∑ j : Fin k, c j * (dimFixed (H j) ρ : ℚ) = 0) ↔
      (∑ j : Fin k, c j • permChar (H j) = 0)
  /-- Generic Artin–Borel block determinants `D_{n,ρ} ∈ B` for `n ≥ 1` and `ρ ∈ I_n`. -/
  D : (n : ℕ) → { ρ : Irrep // 0 < mult n ρ } → B
  /-- Supplied Theorem 1.2(1) output: joint algebraic independence over `A` of `{D_{n,ρ}}`. -/
  hD_indep : AlgebraicIndependent A
    (fun p : (n : { n : ℕ // 1 ≤ n }) × { ρ : Irrep // 0 < mult n.1 ρ } => D p.1.1 p.2)
  /-- Nonzero scalar prefactors `a_{F,n} ∈ Aˣ` (`n ≥ 2`) and `b_F ∈ Aˣ` (`n = 1`). -/
  aVal : Subgroup G → ℕ → Aˣ
  bVal : Subgroup G → Aˣ
  /-- Dedekind zeta values `ζ_{L^H}(n) ∈ B` (`n ≥ 2`) and Dirichlet regulators `Reg(L^H) ∈ B`. -/
  zetaVal : Subgroup G → ℕ → B
  regVal : Subgroup G → B
  /-- Supplied Theorem 1.2(2) output for `n ≥ 2` (eq. (1.5)). -/
  hzetaVal_eq : ∀ (H : Subgroup G) (n : ℕ), 2 ≤ n →
    zetaVal H n = algebraMap A B (aVal H n : A) *
      ∏ ρ : { ρ : Irrep // 0 < mult n ρ }, D n ρ ^ dimFixed H ρ.1
  /-- Supplied Theorem 1.2(2) output for `n = 1` (eq. (1.6)). -/
  hregVal_eq : ∀ H : Subgroup G,
    regVal H = algebraMap A B (bVal H : A) *
      ∏ ρ : { ρ : Irrep // 0 < mult 1 ρ }, D 1 ρ ^ dimFixed H ρ.1
  /-- Analytic Dedekind zeta function ring `ZetaRing` (holomorphic functions on `Re(s) > 1`)
  carrying irreducible Artin `L`-functions `artinL ρ` (refereed `[CN19, Cor. 9]`). -/
  ZetaRing : Type
  [commRingZeta : CommRing ZetaRing]
  [algebraZeta : Algebra A ZetaRing]
  artinL : Irrep → ZetaRing
  hartinL_indep : AlgebraicIndependent A artinL
  zetaFn : Subgroup G → ZetaRing
  hzetaFn_eq : ∀ H : Subgroup G,
    zetaFn H = ∏ ρ : Irrep, artinL ρ ^ dimFixed H ρ
  /-- Evaluation of analytic Dedekind zeta functions at integer `s = n ≥ 2`. -/
  evalAt : ℕ → ZetaRing →* B
  hevalAt : ∀ (n : ℕ), 2 ≤ n → ∀ H : Subgroup G, evalAt n (zetaFn H) = zetaVal H n

attribute [instance] ZetaFactorizationSystem.fintypeIrrep
attribute [instance] ZetaFactorizationSystem.decEqIrrep
attribute [instance] ZetaFactorizationSystem.commRingZeta
attribute [instance] ZetaFactorizationSystem.algebraZeta

/-- Two-value product `Z_{p,q}(L^H) := ζ_{L^H}(p) * ζ_{L^H}(q)`. Frozen v1.07 TeX Thm 1.1(2), L363. -/
def ZetaFactorizationSystem.twoVal {A B G : Type*} [Field A] [Field B] [Algebra A B]
    [Group G] [Fintype G] (S : ZetaFactorizationSystem A B G)
    (p q : ℕ) (H : Subgroup G) : B :=
  S.zetaVal H p * S.zetaVal H q

/-- The combined exponent vector `w_H ∈ ℕ^{I_p ⊕ I_q}` of `Z_{p,q}(L^H)`. Frozen v1.07 TeX L945. -/
def ZetaFactorizationSystem.twoValExp {A B G : Type*} [Field A] [Field B] [Algebra A B]
    [Group G] [Fintype G] (S : ZetaFactorizationSystem A B G)
    (p q : ℕ) (H : Subgroup G) :
    { ρ : S.Irrep // 0 < S.mult p ρ } ⊕ { ρ : S.Irrep // 0 < S.mult q ρ } → ℕ
  | Sum.inl ρ => S.dimFixed H ρ.1
  | Sum.inr ρ => S.dimFixed H ρ.1

/-- Derived fidelity: `∀ ρ, dimFixed H₁ ρ = dimFixed H₂ ρ ↔ GassmannEquiv H₁ H₂`, proved directly
from `hdimFixed_linRel_iff_permChar` without redundancy. -/
theorem ZetaFactorizationSystem.dimFixed_eq_iff_gassmann
    {A B G : Type*} [Field A] [Field B] [Algebra A B] [Group G] [Fintype G]
    (S : ZetaFactorizationSystem A B G) (H₁ H₂ : Subgroup G) :
    (∀ ρ : S.Irrep, S.dimFixed H₁ ρ = S.dimFixed H₂ ρ) ↔ GassmannEquiv H₁ H₂ := by
  have h := S.hdimFixed_linRel_iff_permChar (k := 2) ![H₁, H₂] ![1, -1]
  simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, one_mul, neg_mul,
    one_smul, neg_smul, ← sub_eq_add_neg, sub_eq_zero, Nat.cast_inj] at h
  exact h

/-- Non-vacuity witness: `ZetaFactorizationSystem` is canonically inhabited for the trivial group
`G = Unit` (modeling `L = ℚ`) over `A = ℚ`, `B = FractionRing (MvPolynomial ℕ ℚ)`. -/
theorem ZetaFactorizationSystem.nonempty_trivial_witness :
    Nonempty (ZetaFactorizationSystem ℚ (FractionRing (MvPolynomial ℕ ℚ)) Unit) := by
  classical
  let f : MvPolynomial ℕ ℚ →ₐ[ℚ] FractionRing (MvPolynomial ℕ ℚ) :=
    IsScalarTower.toAlgHom ℚ (MvPolynomial ℕ ℚ) (FractionRing (MvPolynomial ℕ ℚ))
  have hf : Function.Injective f := IsFractionRing.injective (MvPolynomial ℕ ℚ) _
  have hx : AlgebraicIndependent ℚ (fun n : ℕ => f (MvPolynomial.X n)) :=
    (MvPolynomial.algebraicIndependent_X ℕ ℚ).map' hf
  refine ⟨{
    Irrep := Unit
    triv := ()
    irrepDim := fun _ => 1
    hirrepDim_pos := fun _ => Nat.one_pos
    mult := fun n _ => if n = 1 then 0 else if Odd n then 1 else 0
    hmult_parity := by
      intro p q _ _ hp hq _
      have hp' : ¬ Odd p := Nat.not_odd_iff_even.mpr hp
      have hp1 : p ≠ 1 := by omega
      have hq1 : q ≠ 1 := by omega
      simp [hp1, hq1, hp', hq]
    hmult_triv_odd := by
      intro q hq2 hq
      have hq1 : q ≠ 1 := by omega
      simp [hq1, hq]
    hmult_triv_one := by simp
    dimFixed := fun _ _ => 1
    hdimFixed_triv := fun _ => rfl
    hdimFixed_linRel_iff_permChar := by
      intro k H c
      have hpc : ∀ j : Fin k, permChar (H j) = fun _ => (1 : ℚ) := by
        intro j
        ext g
        have htop : H j = ⊤ := Subsingleton.elim _ _
        rw [htop]
        exact permChar_top g
      constructor
      · intro h
        ext g
        have h0 := h ()
        simp [hpc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢
        simpa using h0
      · intro h _
        have h0 := congrFun h ()
        simp [hpc, Finset.sum_apply, Pi.smul_apply, smul_eq_mul] at h0 ⊢
        simpa using h0
    D := fun n _ => f (MvPolynomial.X n)
    hD_indep := by
      let emb : (n : { n : ℕ // 1 ≤ n }) ×
          { _ρ : Unit // 0 < (if n.1 = 1 then 0 else if Odd n.1 then 1 else 0) } → ℕ :=
        fun p => p.1.1
      have hemb : Function.Injective emb := by
        intro p₁ p₂ h
        cases p₁ with | mk n₁ r₁ =>
        cases p₂ with | mk n₂ r₂ =>
        dsimp [emb] at h
        have hn : n₁ = n₂ := Subtype.ext h
        subst hn
        congr 1
        exact Subsingleton.elim _ _
      exact hx.comp emb hemb
    aVal := fun _ _ => 1
    bVal := fun _ => 1
    zetaVal := fun _ n => if n = 1 then 1 else if Odd n then f (MvPolynomial.X n) else 1
    regVal := fun _ => 1
    hzetaVal_eq := by
      intro H n hn
      have hn1 : n ≠ 1 := by omega
      by_cases hodd : Odd n <;> simp [hn1, hodd]
    hregVal_eq := by
      intro H
      simp
    ZetaRing := MvPolynomial Unit ℚ
    artinL := MvPolynomial.X
    hartinL_indep := MvPolynomial.algebraicIndependent_X Unit ℚ
    zetaFn := fun _ => MvPolynomial.X ()
    hzetaFn_eq := by
      intro H
      simp
    evalAt := fun n =>
      (MvPolynomial.aeval (R := ℚ) (fun _ : Unit =>
        if n = 1 then (1 : FractionRing (MvPolynomial ℕ ℚ))
        else if Odd n then f (MvPolynomial.X n) else 1)).toRingHom.toMonoidHom
    hevalAt := by
      intro n hn H
      simp
  }⟩

/-- Non-vacuity witness for `CarlsonData`: the zero map on `Unit` satisfies `CarlsonData n`. -/
theorem CarlsonData.nonempty_witness (n : ℕ) :
    Nonempty (CarlsonData n Unit) :=
  ⟨{ cAct := LinearMap.id
     hcAct := rfl
     z := fun _ => 0
     h_add := fun _ _ => ⟨0, by simp⟩
     h_smul := fun _ _ => ⟨0, by simp⟩
     h_conj := fun _ => ⟨0, by simp⟩ }⟩

end TwoZeta
