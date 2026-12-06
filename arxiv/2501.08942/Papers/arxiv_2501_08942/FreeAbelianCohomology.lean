module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuri Bazlov, Runyang Chen, "Quantum Segre
   maps via cocycle twists", arXiv:2501.08942 (v1), https://arxiv.org/abs/2501.08942v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.QuantumGroup.QuantumAffineSpace.Basic
public import Mathlib.Logic.Equiv.Fin.Basic
public import Papers.arxiv_2501_08942.MonoidCohomology

/-!
# Second Cohomology of Free Abelian Monoids and Multiplicatively Antisymmetric Matrices

This module develops under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) the
second cohomology theory of finite-rank multiplicative free commutative monoids
`FreeAbMonoid ι = Multiplicative (ι → ℕ)` with values in a trivial-action commutative group `Γ`,
establishing the vanishing of `H²(ℕ¹, Γ)` and of the abelian cohomology subgroup
`H²_{abel}(ℕⁿ, Γ)`, the antisymmetrization isomorphism `H²(ℕⁿ, Γ) ≃* P_{a.s.}(ℕⁿ, Γ)`, the
canonical isomorphism between multiplicatively antisymmetric matrices `MultAntisymMatrix ι Γ` and
`H²(ℕⁿ, Γ)` via unique upper-triangular bimultiplicative representative cocycles, and the matrix
block interpretation of the Yamazaki isomorphism and factorizability criterion on `ℕᵃ × ℕᵇ`.

## Main declarations

* `Papers.arxiv_2501_08942.FreeAbMonoid`, `Papers.arxiv_2501_08942.freeAbGen`,
  `Papers.arxiv_2501_08942.freeAbMonoidLift`, `Papers.arxiv_2501_08942.freeAbMonoid_hom_ext`,
  `Papers.arxiv_2501_08942.bimultPairing_freeAbMonoid_ext`: The multiplicative free commutative
  monoid `ℕ^ι`, its standard generators `g_i`, universal monoid-homomorphism lift, and generator
  extensionality for monoid homomorphisms and bimultiplicative pairings.
* `Papers.arxiv_2501_08942.freeAbMonoidFinOneEquiv`,
  `Papers.arxiv_2501_08942.freeAbMonoidSumEquiv`,
  `Papers.arxiv_2501_08942.freeAbMonoidFinAddEquiv`: Canonical multiplicative decompositions of
  `FreeAbMonoid (Fin 1)`, `FreeAbMonoid (ι ⊕ κ)`, and `FreeAbMonoid (Fin (a + b))`.
* `Papers.arxiv_2501_08942.mem_coboundarySubgroup_multiplicative_nat`,
  `Papers.arxiv_2501_08942.secondCohomology_multiplicative_nat_subsingleton`,
  `Papers.arxiv_2501_08942.abelianCohomologySubgroup_freeAbMonoid_eq_bot`,
  `Papers.arxiv_2501_08942.exists_coboundary_gen_eq_one_of_isCohomologous`: Triviality of
  `H²(ℕ¹, Γ)` and `H²_{abel}(ℕ^ι, Γ)` together with generator-normalized coboundary witnesses.
* `Papers.arxiv_2501_08942.antisymCohomologyEquiv`,
  `Papers.arxiv_2501_08942.antisymCohomologyFinEquiv`: Group isomorphism
  `H²(ℕ^ι, Γ) ≃* P_{a.s.}(ℕ^ι, Γ)` induced by `antisymCohomologyHom`.
* `Papers.arxiv_2501_08942.MultAntisymMatrix`, `Papers.arxiv_2501_08942.matrixCocycle`,
  `Papers.arxiv_2501_08942.eq_matrixCocycle_of_bimult`,
  `Papers.arxiv_2501_08942.existsUnique_bimult_upper_cocycle_in_class`,
  `Papers.arxiv_2501_08942.matrixToCohomologyEquiv`: Multiplicatively antisymmetric matrices
  `M_{a.s.}^n(Γ)`, the canonical upper-triangular bimultiplicative cocycle `μ_q`, its uniqueness in
  each cohomology class, and the group isomorphism `M_{a.s.}^n(Γ) ≃* H²(ℕⁿ, Γ)`.
* `Papers.arxiv_2501_08942.matrixToBimultPairingEquiv`,
  `Papers.arxiv_2501_08942.multAntisymBlockEquiv`,
  `Papers.arxiv_2501_08942.yamazakiMap_comap_matrixCocycle`,
  `Papers.arxiv_2501_08942.yamazakiCohomologyEquiv_matrixToCohomologyFinEquiv`,
  `Papers.arxiv_2501_08942.isFactorizable_freeAbMonoid_iff`,
  `Papers.arxiv_2501_08942.isFactorizable_comap_matrixCocycle_iff`: Matrix block decomposition of
  the Yamazaki isomorphism on `ℕᵃ × ℕᵇ` and the upper-right block criterion for factorizable
  cocycles.

## Source correspondence (`arXiv:2501.08942v1`)

* Lemma 2.8 & Eq. (2.11) (`Segre_maps_via_twists.tex:460–473`) —
  `mem_coboundarySubgroup_multiplicative_nat`, `secondCohomology_multiplicative_nat_subsingleton`,
  `secondCohomology_freeAbMonoid_fin_one_subsingleton`,
  `abelianCohomologySubgroup_freeAbMonoid_eq_bot`,
  `abelianCohomologySubgroup_freeAbMonoid_fin_eq_bot`, and
  `isCoboundary_of_isAbelianCocycle_freeAbMonoid`.
* Proposition 2.9 (`Segre_maps_via_twists.tex:490–493`) — `antisymCohomologyHom_bijective`,
  `antisymCohomologyEquiv`, and `antisymCohomologyFinEquiv`.
* Theorem 2.10 (`Segre_maps_via_twists.tex:502–519`) — `MultAntisymMatrix`, `matrixCocycle`,
  `eq_matrixCocycle_of_bimult`, `existsUnique_bimult_upper_cocycle_in_class`,
  `matrixToCohomologyEquiv`, and `matrixToCohomologyFinEquiv`.
* Section 2.4 matrix Yamazaki decomposition and Corollary 2.11
  (`Segre_maps_via_twists.tex:520–544`) — `matrixToBimultPairingEquiv`, `multAntisymBlockEquiv`,
  `yamazakiMap_comap_matrixCocycle`, `yamazakiCohomologyEquiv_matrixToCohomologyFinEquiv`,
  `isFactorizable_freeAbMonoid_iff`, `isFactorizable_freeAbMonoid_iff_gen`, and
  `isFactorizable_comap_matrixCocycle_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_08942

/-! ### Multiplicative free commutative monoid `ℕ^ι` and standard generators -/

/-- The multiplicative free commutative monoid `ℕ^ι` on an index type `ι`, realized as
`Multiplicative (ι → ℕ)`. -/
abbrev FreeAbMonoid (ι : Type*) : Type _ :=
  Multiplicative (ι → ℕ)

/-- The `i`-th canonical generator `g_i` of `FreeAbMonoid ι`, corresponding to `Pi.single i 1`. -/
@[expose]
def freeAbGen {ι : Type*} [DecidableEq ι] (i : ι) : FreeAbMonoid ι :=
  Multiplicative.ofAdd (Pi.single i 1)

theorem freeAbGen_def {ι : Type*} [DecidableEq ι] (i : ι) :
    freeAbGen i = Multiplicative.ofAdd (Pi.single i 1) := rfl

@[simp, grind =]
theorem toAdd_freeAbGen {ι : Type*} [DecidableEq ι] (i : ι) :
    (freeAbGen i).toAdd = Pi.single i 1 := rfl

theorem toAdd_freeAbGen_self {ι : Type*} [DecidableEq ι] (i : ι) :
    (freeAbGen i).toAdd i = 1 :=
  Pi.single_eq_same i 1

theorem toAdd_freeAbGen_of_ne {ι : Type*} [DecidableEq ι] {i j : ι} (h : j ≠ i) :
    (freeAbGen i).toAdd j = 0 :=
  Pi.single_eq_of_ne h 1

theorem toAdd_freeAbGen_pow {ι : Type*} [DecidableEq ι] (i : ι) (k : ℕ) :
    (freeAbGen i ^ k).toAdd = Pi.single i k := by
  ext j
  rw [toAdd_pow, toAdd_freeAbGen, Pi.smul_apply, smul_eq_mul]
  by_cases hji : j = i
  · subst hji; simp
  · simp [Pi.single_eq_of_ne hji]

/-- Every element `x` of a finite-rank free commutative monoid `FreeAbMonoid ι` factors uniquely
as the product `∏ i, g_i ^ (x_i)` of powers of the canonical generators. -/
theorem eq_prod_freeAbGen_pow {ι : Type*} [Fintype ι] [DecidableEq ι] (x : FreeAbMonoid ι) :
    x = ∏ i : ι, freeAbGen i ^ x.toAdd i := by
  apply Multiplicative.toAdd.injective
  ext j
  rw [toAdd_prod]
  simp only [toAdd_freeAbGen_pow, Finset.sum_apply, Pi.single_apply, Finset.sum_ite_eq,
    Finset.mem_univ, ↓reduceIte]

private lemma monoidHom_map_finset_prod {ι S M : Type*} [CommMonoid S] [Monoid M]
    {f g : S →* M} (s : Finset ι) (z : ι → S) (h : ∀ i ∈ s, f (z i) = g (z i)) :
    f (∏ i ∈ s, z i) = g (∏ i ∈ s, z i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, map_mul, map_mul, h a (Finset.mem_insert_self a s),
      ih (fun i hi ↦ h i (Finset.mem_insert_of_mem hi))]

/-- Two monoid homomorphisms out of `FreeAbMonoid ι` (`[Finite ι]`) are equal if they agree on all
canonical generators `freeAbGen i`. -/
theorem freeAbMonoid_hom_ext {ι M : Type*} [Finite ι] [DecidableEq ι] [Monoid M]
    {f g : FreeAbMonoid ι →* M} (h : ∀ i : ι, f (freeAbGen i) = g (freeAbGen i)) : f = g := by
  let _ := Fintype.ofFinite ι
  apply MonoidHom.ext
  intro x
  rw [eq_prod_freeAbGen_pow x]
  exact monoidHom_map_finset_prod Finset.univ (fun i ↦ freeAbGen i ^ Multiplicative.toAdd x i)
    fun i _ ↦ by rw [map_pow, map_pow, h i]

/-- Universal property of `FreeAbMonoid ι` as a free commutative monoid: maps `ι → M` into any
commutative monoid `M` correspond bijectively to monoid homomorphisms `FreeAbMonoid ι →* M`. -/
@[expose]
def freeAbMonoidLift {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M] :
    (ι → M) ≃ (FreeAbMonoid ι →* M) where
  toFun φ :=
    { toFun := fun x ↦ ∏ i : ι, φ i ^ x.toAdd i
      map_one' := by simp
      map_mul' := fun x y ↦ by
        simp only [toAdd_mul, Pi.add_apply, pow_add, Finset.prod_mul_distrib] }
  invFun f i := f (freeAbGen i)
  left_inv φ := by
    ext i
    change (∏ j : ι, φ j ^ (freeAbGen i).toAdd j) = φ i
    rw [Finset.prod_eq_single i
      (fun j _ hji ↦ by simp [toAdd_freeAbGen_of_ne hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp
  right_inv f := by
    apply freeAbMonoid_hom_ext
    intro i
    change (∏ j : ι, f (freeAbGen j) ^ (freeAbGen i).toAdd j) = f (freeAbGen i)
    rw [Finset.prod_eq_single i
      (fun j _ hji ↦ by simp [toAdd_freeAbGen_of_ne hji])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    simp

@[simp, grind =]
theorem freeAbMonoidLift_apply {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (φ : ι → M) (x : FreeAbMonoid ι) :
    freeAbMonoidLift φ x = ∏ i : ι, φ i ^ x.toAdd i := rfl

@[grind =]
theorem freeAbMonoidLift_freeAbGen {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (φ : ι → M) (i : ι) :
    freeAbMonoidLift φ (freeAbGen i) = φ i :=
  congrFun (freeAbMonoidLift.left_inv φ) i

@[simp, grind =]
theorem freeAbMonoidLift_symm_apply {ι M : Type*} [Fintype ι] [DecidableEq ι] [CommMonoid M]
    (f : FreeAbMonoid ι →* M) (i : ι) :
    freeAbMonoidLift.symm f i = f (freeAbGen i) := rfl

section BimultPairingProd

variable {S T Γ : Type*} [CommGroup Γ]

/-- Left power rule `α (s ^ k) t = α s t ^ k` for a bimultiplicative pairing. -/
theorem BimultPairing.map_pow_left [Monoid S] [Monoid T] (α : BimultPairing S T Γ)
    (s : S) (k : ℕ) (t : T) : α (s ^ k) t = α s t ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, α.map_mul_left, ih, pow_succ]

/-- Right power rule `α s (t ^ k) = α s t ^ k` for a bimultiplicative pairing. -/
theorem BimultPairing.map_pow_right [Monoid S] [Monoid T] (α : BimultPairing S T Γ)
    (s : S) (t : T) (k : ℕ) : α s (t ^ k) = α s t ^ k := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, α.map_mul_right, ih, pow_succ]

/-- Left finite-product rule for a bimultiplicative pairing on a commutative monoid. -/
theorem BimultPairing.map_prod_left {ι : Type*} [CommMonoid S] [Monoid T]
    (α : BimultPairing S T Γ) (u : Finset ι) (f : ι → S) (t : T) :
    α (∏ i ∈ u, f i) t = ∏ i ∈ u, α (f i) t := by
  classical
  induction u using Finset.induction with
  | empty => simp
  | insert a u ha ih => rw [Finset.prod_insert ha, α.map_mul_left, ih, Finset.prod_insert ha]

/-- Right finite-product rule for a bimultiplicative pairing on a commutative monoid. -/
theorem BimultPairing.map_prod_right {κ : Type*} [Monoid S] [CommMonoid T]
    (α : BimultPairing S T Γ) (s : S) (v : Finset κ) (g : κ → T) :
    α s (∏ j ∈ v, g j) = ∏ j ∈ v, α s (g j) := by
  classical
  induction v using Finset.induction with
  | empty => simp
  | insert b v hb ih => rw [Finset.prod_insert hb, α.map_mul_right, ih, Finset.prod_insert hb]

/-- Expansion of any bimultiplicative pairing on `FreeAbMonoid ι × FreeAbMonoid κ` in terms of its
values on pairs of canonical generators. -/
theorem bimultPairing_freeAbMonoid_apply_eq_prod {ι κ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] (α : BimultPairing (FreeAbMonoid ι) (FreeAbMonoid κ) Γ)
    (x : FreeAbMonoid ι) (y : FreeAbMonoid κ) :
    α x y = ∏ i : ι, ∏ j : κ, α (freeAbGen i) (freeAbGen j) ^ (x.toAdd i * y.toAdd j) := by
  conv_lhs => rw [eq_prod_freeAbGen_pow x, eq_prod_freeAbGen_pow y]
  rw [α.map_prod_left]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [α.map_pow_left, α.map_prod_right, ← Finset.prod_pow]
  refine Finset.prod_congr rfl fun j _ ↦ ?_
  rw [α.map_pow_right, ← pow_mul, Nat.mul_comm]

/-- Two bimultiplicative pairings on `FreeAbMonoid ι × FreeAbMonoid κ` are equal if they agree on
all pairs of canonical generators `(freeAbGen i, freeAbGen j)`. -/
theorem bimultPairing_freeAbMonoid_ext {ι κ : Type*} [Finite ι] [DecidableEq ι]
    [Finite κ] [DecidableEq κ] {α β : BimultPairing (FreeAbMonoid ι) (FreeAbMonoid κ) Γ}
    (h : ∀ (i : ι) (j : κ), α (freeAbGen i) (freeAbGen j) = β (freeAbGen i) (freeAbGen j)) :
    α = β := by
  let _ := Fintype.ofFinite ι
  let _ := Fintype.ofFinite κ
  ext x y
  rw [bimultPairing_freeAbMonoid_apply_eq_prod α, bimultPairing_freeAbMonoid_apply_eq_prod β]
  refine Finset.prod_congr rfl fun i _ ↦ Finset.prod_congr rfl fun j _ ↦ ?_
  rw [h i j]

/-- Two antisymmetric bimultiplicative pairings on `FreeAbMonoid ι` are equal if they agree on all
pairs of canonical generators `(freeAbGen i, freeAbGen j)`. -/
theorem antisymPairing_freeAbMonoid_ext {ι : Type*} [Finite ι] [DecidableEq ι]
    {a b : AntisymPairing (FreeAbMonoid ι) Γ}
    (h : ∀ i j : ι, a (freeAbGen i) (freeAbGen j) = b (freeAbGen i) (freeAbGen j)) :
    a = b := by
  have hb : a.toBimultPairing = b.toBimultPairing := bimultPairing_freeAbMonoid_ext h
  ext x y
  exact congr(($hb : BimultPairing (FreeAbMonoid ι) (FreeAbMonoid ι) Γ) x y)

end BimultPairingProd

/-! ### Canonical multiplicative equivalences on `FreeAbMonoid` -/

/-- Reindexing the basis `ι ≃ κ` induces a monoid isomorphism
`FreeAbMonoid ι ≃* FreeAbMonoid κ`. -/
@[expose]
def freeAbMonoidCongr {ι κ : Type*} (e : ι ≃ κ) : FreeAbMonoid ι ≃* FreeAbMonoid κ where
  toFun x := Multiplicative.ofAdd (x.toAdd ∘ e.symm)
  invFun y := Multiplicative.ofAdd (y.toAdd ∘ e)
  left_inv x := Multiplicative.toAdd.injective (funext fun i ↦ by simp)
  right_inv y := Multiplicative.toAdd.injective (funext fun j ↦ by simp)
  map_mul' _ _ := rfl

@[simp, grind =]
theorem toAdd_freeAbMonoidCongr {ι κ : Type*} (e : ι ≃ κ) (x : FreeAbMonoid ι) (k : κ) :
    (freeAbMonoidCongr e x).toAdd k = x.toAdd (e.symm k) := rfl

@[simp]
theorem freeAbMonoidCongr_symm {ι κ : Type*} (e : ι ≃ κ) :
    (freeAbMonoidCongr e).symm = freeAbMonoidCongr e.symm := rfl

@[simp, grind =]
theorem freeAbMonoidCongr_freeAbGen {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (e : ι ≃ κ) (i : ι) :
    freeAbMonoidCongr e (freeAbGen i) = freeAbGen (e i) := by
  apply Multiplicative.toAdd.injective
  ext k
  simp only [toAdd_freeAbMonoidCongr, toAdd_freeAbGen, Pi.single_apply, Equiv.symm_apply_eq]

/-- Canonical monoid isomorphism `FreeAbMonoid (Fin 1) ≃* Multiplicative ℕ`. -/
@[expose]
def freeAbMonoidFinOneEquiv : FreeAbMonoid (Fin 1) ≃* Multiplicative ℕ where
  toFun x := Multiplicative.ofAdd (x.toAdd 0)
  invFun n := Multiplicative.ofAdd (fun _ ↦ n.toAdd)
  left_inv x := Multiplicative.toAdd.injective (funext fun i ↦ by rw [Fin.eq_zero i]; rfl)
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem freeAbMonoidFinOneEquiv_apply (x : FreeAbMonoid (Fin 1)) :
    freeAbMonoidFinOneEquiv x = Multiplicative.ofAdd (x.toAdd 0) := rfl

@[simp, grind =]
theorem freeAbMonoidFinOneEquiv_symm_apply (n : Multiplicative ℕ) :
    freeAbMonoidFinOneEquiv.symm n = Multiplicative.ofAdd (fun _ ↦ n.toAdd) := rfl

theorem freeAbMonoidFinOneEquiv_freeAbGen :
    freeAbMonoidFinOneEquiv (freeAbGen 0) = Multiplicative.ofAdd 1 := rfl

/-- Direct-product decomposition `FreeAbMonoid (ι ⊕ κ) ≃* FreeAbMonoid ι × FreeAbMonoid κ` along a
disjoint union of index types. -/
@[expose] def freeAbMonoidSumEquiv (ι κ : Type*) :
    FreeAbMonoid (ι ⊕ κ) ≃* FreeAbMonoid ι × FreeAbMonoid κ where
  toFun x :=
    (Multiplicative.ofAdd (fun i ↦ x.toAdd (Sum.inl i)),
      Multiplicative.ofAdd (fun j ↦ x.toAdd (Sum.inr j)))
  invFun p := Multiplicative.ofAdd (Sum.elim p.1.toAdd p.2.toAdd)
  left_inv x := Multiplicative.toAdd.injective (funext fun s ↦ by cases s <;> rfl)
  right_inv _ := Prod.ext rfl rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem toAdd_fst_freeAbMonoidSumEquiv (ι κ : Type*) (x : FreeAbMonoid (ι ⊕ κ)) (i : ι) :
    (freeAbMonoidSumEquiv ι κ x).1.toAdd i = x.toAdd (Sum.inl i) := rfl

@[simp, grind =]
theorem toAdd_snd_freeAbMonoidSumEquiv (ι κ : Type*) (x : FreeAbMonoid (ι ⊕ κ)) (j : κ) :
    (freeAbMonoidSumEquiv ι κ x).2.toAdd j = x.toAdd (Sum.inr j) := rfl

@[simp]
theorem freeAbMonoidSumEquiv_freeAbGen_inl {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (i : ι) :
    freeAbMonoidSumEquiv ι κ (freeAbGen (Sum.inl i)) = (freeAbGen i, 1) := by
  ext : 1
  · apply Multiplicative.toAdd.injective
    ext i'
    simp [Pi.single_apply]
  · apply Multiplicative.toAdd.injective
    ext j
    simp

@[simp]
theorem freeAbMonoidSumEquiv_freeAbGen_inr {ι κ : Type*} [DecidableEq ι] [DecidableEq κ] (j : κ) :
    freeAbMonoidSumEquiv ι κ (freeAbGen (Sum.inr j)) = (1, freeAbGen j) := by
  ext : 1
  · apply Multiplicative.toAdd.injective
    ext i
    simp
  · apply Multiplicative.toAdd.injective
    ext j'
    simp [Pi.single_apply]

@[simp]
theorem freeAbMonoidSumEquiv_symm_freeAbGen_left {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (i : ι) :
    (freeAbMonoidSumEquiv ι κ).symm (freeAbGen i, 1) = freeAbGen (Sum.inl i) := by
  apply (freeAbMonoidSumEquiv ι κ).injective
  simp

@[simp]
theorem freeAbMonoidSumEquiv_symm_freeAbGen_right {ι κ : Type*} [DecidableEq ι] [DecidableEq κ]
    (j : κ) :
    (freeAbMonoidSumEquiv ι κ).symm (1, freeAbGen j) = freeAbGen (Sum.inr j) := by
  apply (freeAbMonoidSumEquiv ι κ).injective
  simp

/-- Canonical monoid isomorphism
`FreeAbMonoid (Fin (a + b)) ≃* FreeAbMonoid (Fin a) × FreeAbMonoid (Fin b)` induced by
`finSumFinEquiv`. -/
@[expose] def freeAbMonoidFinAddEquiv (a b : ℕ) :
    FreeAbMonoid (Fin (a + b)) ≃* FreeAbMonoid (Fin a) × FreeAbMonoid (Fin b) :=
  (freeAbMonoidCongr finSumFinEquiv.symm).trans (freeAbMonoidSumEquiv (Fin a) (Fin b))

@[simp]
theorem freeAbMonoidFinAddEquiv_freeAbGen_castAdd (a b : ℕ) (i : Fin a) :
    freeAbMonoidFinAddEquiv a b (freeAbGen (Fin.castAdd b i)) = (freeAbGen i, 1) := by
  simp [freeAbMonoidFinAddEquiv]

@[simp]
theorem freeAbMonoidFinAddEquiv_freeAbGen_natAdd (a b : ℕ) (j : Fin b) :
    freeAbMonoidFinAddEquiv a b (freeAbGen (Fin.natAdd a j)) = (1, freeAbGen j) := by
  simp [freeAbMonoidFinAddEquiv]

@[simp]
theorem freeAbMonoidFinAddEquiv_symm_freeAbGen_left (a b : ℕ) (i : Fin a) :
    (freeAbMonoidFinAddEquiv a b).symm (freeAbGen i, 1) = freeAbGen (Fin.castAdd b i) := by
  apply (freeAbMonoidFinAddEquiv a b).injective
  simp

@[simp]
theorem freeAbMonoidFinAddEquiv_symm_freeAbGen_right (a b : ℕ) (j : Fin b) :
    (freeAbMonoidFinAddEquiv a b).symm (1, freeAbGen j) = freeAbGen (Fin.natAdd a j) := by
  apply (freeAbMonoidFinAddEquiv a b).injective
  simp

/-! ### Vanishing of `H²(ℕ¹, Γ)` and `H²_{abel}(ℕⁿ, Γ)`, and coboundary normalization -/

private def natCoboundaryWitness {Γ : Type*} [CommGroup Γ]
    (μ : MonoidTwoCocycle (Multiplicative ℕ) Γ) : ℕ → Γ
  | 0 => 1
  | p + 1 => natCoboundaryWitness μ p / μ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd p)

private lemma natCoboundaryWitness_one {Γ : Type*} [CommGroup Γ]
    (μ : MonoidTwoCocycle (Multiplicative ℕ) Γ) :
    natCoboundaryWitness μ 1 = 1 := by
  change natCoboundaryWitness μ 0 / μ (Multiplicative.ofAdd 1) 1 = 1
  simp [natCoboundaryWitness]

private lemma natCoboundaryWitness_cocycle_eq {Γ : Type*} [CommGroup Γ]
    (μ : MonoidTwoCocycle (Multiplicative ℕ) Γ) :
    ∀ p q : ℕ,
      μ (Multiplicative.ofAdd p) (Multiplicative.ofAdd q) =
        (natCoboundaryWitness μ p * natCoboundaryWitness μ q) /
          natCoboundaryWitness μ (p + q)
  | 0, q => by
    change μ 1 (Multiplicative.ofAdd q) = _
    simp [natCoboundaryWitness]
  | p + 1, q => by
    let h := natCoboundaryWitness μ
    have ih_q1 := natCoboundaryWitness_cocycle_eq μ p (q + 1)
    have ih_1 := natCoboundaryWitness_cocycle_eq μ p 1
    have hcoc := μ.cocycle (Multiplicative.ofAdd p) (Multiplicative.ofAdd 1)
      (Multiplicative.ofAdd q)
    have h1q : Multiplicative.ofAdd 1 * Multiplicative.ofAdd q = Multiplicative.ofAdd (q + 1) := by
      rw [← ofAdd_add, Nat.add_comm]
    have hp1 : Multiplicative.ofAdd p * Multiplicative.ofAdd 1 = Multiplicative.ofAdd (p + 1) := by
      rw [← ofAdd_add]
    rw [h1q, hp1] at hcoc
    have hstep_q : μ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd q) = h q / h (q + 1) := by
      change μ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd q) =
        h q / (h q / μ (Multiplicative.ofAdd 1) (Multiplicative.ofAdd q))
      rw [div_div_cancel]
    have h1 : h 1 = 1 := natCoboundaryWitness_one μ
    apply mul_left_cancel (a := μ (Multiplicative.ofAdd p) (Multiplicative.ofAdd 1))
    rw [← hcoc, ih_q1, hstep_q, ih_1]
    change (h p * h (q + 1) / h (p + (q + 1))) * (h q / h (q + 1)) =
      (h p * h 1 / h (p + 1)) * (h (p + 1) * h q / h (p + 1 + q))
    rw [h1, mul_one, show p + (q + 1) = p + 1 + q by omega]
    rw [div_mul_div_comm, div_mul_div_comm, div_eq_div_iff_mul_eq_mul]
    ac_rfl

/-- Every normalized 2-cocycle on `Multiplicative ℕ` is a coboundary. -/
theorem mem_coboundarySubgroup_multiplicative_nat {Γ : Type*} [CommGroup Γ]
    (μ : MonoidTwoCocycle (Multiplicative ℕ) Γ) :
    μ ∈ coboundarySubgroup (Multiplicative ℕ) Γ := by
  rw [mem_coboundarySubgroup_iff_exists]
  refine ⟨fun x ↦ natCoboundaryWitness μ x.toAdd, fun x y ↦ ?_⟩
  exact natCoboundaryWitness_cocycle_eq μ x.toAdd y.toAdd

/-- The second cohomology group `H²(ℕ¹, Γ)` of `Multiplicative ℕ` is trivial. -/
instance secondCohomology_multiplicative_nat_subsingleton (Γ : Type*) [CommGroup Γ] :
    Subsingleton (MonoidSecondCohomology (Multiplicative ℕ) Γ) := by
  refine ⟨fun c₁ c₂ ↦ ?_⟩
  induction c₁ using MonoidSecondCohomology.induction_on with
  | h μ =>
    induction c₂ using MonoidSecondCohomology.induction_on with
    | h ν =>
      rw [cohomologyMk_eq_one_iff.mpr (mem_coboundarySubgroup_multiplicative_nat μ),
        cohomologyMk_eq_one_iff.mpr (mem_coboundarySubgroup_multiplicative_nat ν)]

/-- The second cohomology group `H²(FreeAbMonoid (Fin 1), Γ)` is trivial. -/
instance secondCohomology_freeAbMonoid_fin_one_subsingleton (Γ : Type*) [CommGroup Γ] :
    Subsingleton (MonoidSecondCohomology (FreeAbMonoid (Fin 1)) Γ) :=
  (secondCohomologyCongr (Γ := Γ) freeAbMonoidFinOneEquiv).symm.toEquiv.subsingleton

private lemma secondCohomology_subsingleton_of_subsingleton {S Γ : Type*} [Monoid S]
    [Subsingleton S] [CommGroup Γ] :
    Subsingleton (MonoidSecondCohomology S Γ) := by
  refine ⟨fun c₁ c₂ ↦ ?_⟩
  induction c₁ using MonoidSecondCohomology.induction_on with
  | h μ =>
    induction c₂ using MonoidSecondCohomology.induction_on with
    | h ν =>
      congr 1
      ext x y
      rw [Subsingleton.elim x 1, μ.apply_one_left, ν.apply_one_left]

private lemma abelianCohomologySubgroup_eq_bot_of_mulEquiv {S T Γ : Type*}
    [CommMonoid S] [CommMonoid T] [CommGroup Γ] (e : S ≃* T)
    (h : abelianCohomologySubgroup T Γ = ⊥) :
    abelianCohomologySubgroup S Γ = ⊥ := by
  rw [eq_bot_iff]
  rintro c ⟨μ, hμ, rfl⟩
  rw [Subgroup.mem_bot]
  have hmem : cohomologyMk (μ.comap e.symm.toMonoidHom) ∈ abelianCohomologySubgroup T Γ :=
    cohomologyMk_mem_abelianCohomologySubgroup_iff.mpr (hμ.comap e.symm.toMonoidHom)
  rw [h, Subgroup.mem_bot] at hmem
  have hpull := congrArg (secondCohomologyComap e.toMonoidHom) hmem
  simp only [map_one, secondCohomologyComap_mk] at hpull
  have heq : (μ.comap e.symm.toMonoidHom).comap e.toMonoidHom = μ := by ext x y; simp
  rwa [heq] at hpull

private lemma subgroup_subsingleton_of_eq_bot {G : Type*} [Group G] {H : Subgroup G}
    (h : H = ⊥) : Subsingleton H :=
  ⟨fun x y ↦ Subtype.ext ((Subgroup.mem_bot.mp (h ▸ x.2)).trans
    (Subgroup.mem_bot.mp (h ▸ y.2)).symm)⟩

/-- For every rank `n : ℕ` and commutative group `Γ`, the abelian second cohomology subgroup
`H²_{abel}(FreeAbMonoid (Fin n), Γ)` is trivial. -/
theorem abelianCohomologySubgroup_freeAbMonoid_fin_eq_bot (n : ℕ) (Γ : Type*) [CommGroup Γ] :
    abelianCohomologySubgroup (FreeAbMonoid (Fin n)) Γ = ⊥ := by
  induction n with
  | zero =>
    have : Subsingleton (MonoidSecondCohomology (FreeAbMonoid (Fin 0)) Γ) :=
      secondCohomology_subsingleton_of_subsingleton
    exact Subsingleton.elim _ _
  | succ k ih =>
    refine abelianCohomologySubgroup_eq_bot_of_mulEquiv (freeAbMonoidFinAddEquiv k 1) ?_
    have : Subsingleton (abelianCohomologySubgroup (FreeAbMonoid (Fin k)) Γ) :=
      subgroup_subsingleton_of_eq_bot ih
    have : Subsingleton (abelianCohomologySubgroup (FreeAbMonoid (Fin 1)) Γ) := inferInstance
    have hsub : Subsingleton
        (abelianCohomologySubgroup (FreeAbMonoid (Fin k) × FreeAbMonoid (Fin 1)) Γ) :=
      abelianCohomologyProdEquiv.toEquiv.subsingleton
    rw [eq_bot_iff]
    intro c hc
    rw [Subgroup.mem_bot]
    exact congrArg Subtype.val
      (@Subsingleton.elim _ hsub ⟨c, hc⟩ (1 : abelianCohomologySubgroup _ Γ))

/-- For any finite index type `ι` and commutative group `Γ`, the abelian second cohomology subgroup
`H²_{abel}(FreeAbMonoid ι, Γ)` is trivial. -/
theorem abelianCohomologySubgroup_freeAbMonoid_eq_bot (ι Γ : Type*) [Finite ι] [CommGroup Γ] :
    abelianCohomologySubgroup (FreeAbMonoid ι) Γ = ⊥ := by
  classical
  let _ := Fintype.ofFinite ι
  exact abelianCohomologySubgroup_eq_bot_of_mulEquiv (freeAbMonoidCongr (Fintype.equivFin ι))
    (abelianCohomologySubgroup_freeAbMonoid_fin_eq_bot (Fintype.card ι) Γ)

/-- Every abelian (symmetric) normalized 2-cocycle on a finite-rank free commutative monoid
`FreeAbMonoid ι` is a coboundary. -/
theorem isCoboundary_of_isAbelianCocycle_freeAbMonoid {ι Γ : Type*} [Finite ι] [CommGroup Γ]
    {μ : MonoidTwoCocycle (FreeAbMonoid ι) Γ} (hμ : μ.IsAbelianCocycle) :
    μ ∈ coboundarySubgroup (FreeAbMonoid ι) Γ := by
  have hm : cohomologyMk μ ∈ abelianCohomologySubgroup (FreeAbMonoid ι) Γ :=
    cohomologyMk_mem_abelianCohomologySubgroup_iff.mpr hμ
  rwa [abelianCohomologySubgroup_freeAbMonoid_eq_bot, Subgroup.mem_bot, cohomologyMk_eq_one_iff]
    at hm

/-- The coboundary of any monoid homomorphism `χ : S →* Γ` is trivial. -/
@[simp]
theorem coboundary_monoidHom {S Γ : Type*} [Monoid S] [CommGroup Γ] (χ : S →* Γ) :
    coboundary χ (map_one χ) = 1 := by
  ext x y
  simp [map_mul]

/-- Generator-normalized coboundary witness on `FreeAbMonoid ι`: whenever `μ` and `ν` are
cohomologous 2-cocycles on `FreeAbMonoid ι`, there exists `h : FreeAbMonoid ι → Γ` satisfying
`h 1 = 1`, `h (freeAbGen i) = 1` for all `i : ι`, and `μ = coboundary h hh * ν`. -/
theorem exists_coboundary_gen_eq_one_of_isCohomologous {ι Γ : Type*} [Finite ι] [DecidableEq ι]
    [CommGroup Γ] {μ ν : MonoidTwoCocycle (FreeAbMonoid ι) Γ} (hμν : IsCohomologous μ ν) :
    ∃ (h : FreeAbMonoid ι → Γ) (hh : h 1 = 1),
      (∀ i : ι, h (freeAbGen i) = 1) ∧ μ = coboundary h hh * ν := by
  let _ := Fintype.ofFinite ι
  rcases isCohomologous_iff.mp hμν with ⟨h₀, hh₀, H₀⟩
  let χ : FreeAbMonoid ι →* Γ := freeAbMonoidLift (fun i ↦ h₀ (freeAbGen i))
  let h : FreeAbMonoid ι → Γ := h₀ * (⇑χ)⁻¹
  have hh : h 1 = 1 := by simp [h, hh₀]
  refine ⟨h, hh, fun i ↦ ?_, ?_⟩
  · change h₀ (freeAbGen i) * (χ (freeAbGen i))⁻¹ = 1
    rw [freeAbMonoidLift_freeAbGen, mul_inv_cancel]
  · have hcob : coboundary h hh = coboundary h₀ hh₀ := by
      rw [coboundary_mul h₀ (⇑χ)⁻¹ hh₀ (by simp), coboundary_inv (⇑χ) (map_one χ),
        coboundary_monoidHom, inv_one, mul_one]
    rw [hcob]
    exact MonoidTwoCocycle.ext H₀

/-! ### Multiplicatively antisymmetric matrices and upper-triangular matrix cocycles -/

/-- The type `M_{a.s.}(ι, Γ)` of multiplicatively antisymmetric `ι × ι` matrices over a monoid `Γ`,
i.e. matrices `q` satisfying `q i i = 1` and `q i j * q j i = 1` for all `i, j : ι`. -/
@[expose] def MultAntisymMatrix (ι Γ : Type*) [Monoid Γ] : Type _ :=
  { q : Matrix ι ι Γ // q.IsMultAntisymmetric }

namespace MultAntisymMatrix

section Monoid

variable {ι Γ : Type*} [Monoid Γ]

/-- Coercion of a multiplicatively antisymmetric matrix to its underlying `Matrix ι ι Γ`. -/
instance instCoeOutMatrix : CoeOut (MultAntisymMatrix ι Γ) (Matrix ι ι Γ) :=
  ⟨Subtype.val⟩

/-- Two multiplicatively antisymmetric matrices are equal iff all their entries agree. -/
@[ext]
theorem ext {q₁ q₂ : MultAntisymMatrix ι Γ} (h : ∀ i j : ι, q₁.1 i j = q₂.1 i j) : q₁ = q₂ :=
  Subtype.ext (Matrix.ext h)

/-- The underlying matrix of `q : MultAntisymMatrix ι Γ` is multiplicatively antisymmetric. -/
theorem isMultAntisymmetric (q : MultAntisymMatrix ι Γ) : q.1.IsMultAntisymmetric :=
  q.2

@[simp, grind =]
theorem diag (q : MultAntisymMatrix ι Γ) (i : ι) : q.1 i i = 1 :=
  q.2.diag i

theorem mul_swap (q : MultAntisymMatrix ι Γ) (i j : ι) : q.1 i j * q.1 j i = 1 :=
  q.2.mul_swap i j

end Monoid

section CommGroup

variable {ι Γ : Type*} [CommGroup Γ]

/-- In a group, opposite entries of a multiplicatively antisymmetric matrix are inverses:
`(q.1 i j)⁻¹ = q.1 j i`. -/
theorem inv_entry (q : MultAntisymMatrix ι Γ) (i j : ι) : (q.1 i j)⁻¹ = q.1 j i :=
  inv_eq_of_mul_eq_one_right (q.2.mul_swap i j)

/-- Multiplicatively antisymmetric matrices over a commutative group form a commutative group under
entrywise multiplication. -/
instance instCommGroup : CommGroup (MultAntisymMatrix ι Γ) where
  one := ⟨Matrix.of fun _ _ ↦ 1, Matrix.isMultAntisymmetric_of_all_ones⟩
  mul q₁ q₂ :=
    ⟨Matrix.of fun i j ↦ q₁.1 i j * q₂.1 i j,
      ⟨fun i ↦ by simp, fun i j ↦ by
        simp only [Matrix.of_apply]
        calc (q₁.1 i j * q₂.1 i j) * (q₁.1 j i * q₂.1 j i)
            = (q₁.1 i j * q₁.1 j i) * (q₂.1 i j * q₂.1 j i) := by ac_rfl
          _ = 1 := by rw [q₁.mul_swap, q₂.mul_swap, mul_one]⟩⟩
  inv q :=
    ⟨Matrix.of fun i j ↦ (q.1 i j)⁻¹,
      ⟨fun i ↦ by simp, fun i j ↦ by
        simp only [Matrix.of_apply, ← mul_inv, q.mul_swap, inv_one]⟩⟩
  div q₁ q₂ :=
    ⟨Matrix.of fun i j ↦ q₁.1 i j / q₂.1 i j,
      ⟨fun i ↦ by simp, fun i j ↦ by
        simp only [Matrix.of_apply, div_mul_div_comm, q₁.mul_swap, q₂.mul_swap, one_div_one]⟩⟩
  mul_assoc _ _ _ := by ext; exact mul_assoc _ _ _
  one_mul _ := by ext; exact one_mul _
  mul_one _ := by ext; exact mul_one _
  inv_mul_cancel _ := by ext; exact inv_mul_cancel _
  mul_comm _ _ := by ext; exact mul_comm _ _
  div_eq_mul_inv _ _ := by ext; exact div_eq_mul_inv _ _

@[simp]
theorem one_val_apply (i j : ι) : (1 : MultAntisymMatrix ι Γ).1 i j = 1 := rfl

@[simp, grind =]
theorem mul_val_apply (q₁ q₂ : MultAntisymMatrix ι Γ) (i j : ι) :
    (q₁ * q₂).1 i j = q₁.1 i j * q₂.1 i j := rfl

@[simp, grind =]
theorem inv_val_apply (q : MultAntisymMatrix ι Γ) (i j : ι) :
    (q⁻¹).1 i j = (q.1 i j)⁻¹ := rfl

@[simp, grind =]
theorem div_val_apply (q₁ q₂ : MultAntisymMatrix ι Γ) (i j : ι) :
    (q₁ / q₂).1 i j = q₁.1 i j / q₂.1 i j := rfl

/-- Entry evaluation `(i, j) ↦ q.1 i j` as a group homomorphism `MultAntisymMatrix ι Γ →* Γ`. -/
@[expose] def entryHom (i j : ι) : MultAntisymMatrix ι Γ →* Γ where
  toFun q := q.1 i j
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp, grind =]
theorem entryHom_apply (i j : ι) (q : MultAntisymMatrix ι Γ) : entryHom i j q = q.1 i j := rfl

@[simp, grind =]
theorem pow_val_apply (q : MultAntisymMatrix ι Γ) (n : ℕ) (i j : ι) :
    (q ^ n).1 i j = q.1 i j ^ n :=
  (entryHom i j).map_pow q n

@[simp, grind =]
theorem zpow_val_apply (q : MultAntisymMatrix ι Γ) (n : ℤ) (i j : ι) :
    (q ^ n).1 i j = q.1 i j ^ n :=
  (entryHom i j).map_zpow q n

end CommGroup

end MultAntisymMatrix

section MatrixCocycle

variable {ι Γ : Type*} [Fintype ι] [LinearOrder ι] [CommGroup Γ]

/-- Every bimultiplicative pairing `α : BimultPairing S S Γ` on a monoid `S` defines a normalized
2-cocycle on `S`. -/
@[expose]
def BimultPairing.toCocycle {S : Type*} [Monoid S] (α : BimultPairing S S Γ) :
    MonoidTwoCocycle S Γ where
  toFun := α
  cocycle' x y z := by rw [α.map_mul_right, α.map_mul_left, mul_assoc]
  one_right' := α.map_one_right
  one_left' := α.map_one_left

@[simp, grind =]
theorem BimultPairing.toCocycle_apply {S : Type*} [Monoid S] (α : BimultPairing S S Γ) (x y : S) :
    α.toCocycle x y = α x y := rfl

/-- The upper-triangular bimultiplicative pairing on `FreeAbMonoid ι` associated to a matrix
`q : Matrix ι ι Γ`, sending `(x, y)` to `∏ i, ∏ j > i, q i j ^ (x_i * y_j)`. -/
@[expose] def matrixCocyclePairing (q : Matrix ι ι Γ) :
    BimultPairing (FreeAbMonoid ι) (FreeAbMonoid ι) Γ where
  toFun x y := ∏ i : ι, ∏ j ∈ Finset.univ.filter (i < ·), (q i j) ^ (x.toAdd i * y.toAdd j)
  map_mul_left' x x' y := by
    simp only [toAdd_mul, Pi.add_apply, add_mul, pow_add, Finset.prod_mul_distrib]
  map_mul_right' x y y' := by
    simp only [toAdd_mul, Pi.add_apply, mul_add, pow_add, Finset.prod_mul_distrib]

/-- The canonical upper-triangular bimultiplicative 2-cocycle `μ_q` on `FreeAbMonoid ι` associated
to a matrix `q : Matrix ι ι Γ`, defined by
`∏ i : ι, ∏ j ∈ Finset.univ.filter (i < ·), (q i j) ^ (x.toAdd i * y.toAdd j)`. -/
@[expose]
def matrixCocycle (q : Matrix ι ι Γ) : MonoidTwoCocycle (FreeAbMonoid ι) Γ :=
  (matrixCocyclePairing q).toCocycle

theorem matrixCocycle_def (q : Matrix ι ι Γ) (x y : FreeAbMonoid ι) :
    matrixCocycle q x y =
      ∏ i : ι, ∏ j ∈ Finset.univ.filter (i < ·), (q i j) ^ (x.toAdd i * y.toAdd j) := rfl

@[simp, grind =]
theorem matrixCocyclePairing_apply (q : Matrix ι ι Γ) (x y : FreeAbMonoid ι) :
    matrixCocyclePairing q x y = matrixCocycle q x y := rfl

/-- Left multiplicativity of `matrixCocycle q`. -/
theorem matrixCocycle_mul_left (q : Matrix ι ι Γ) (x x' y : FreeAbMonoid ι) :
    matrixCocycle q (x * x') y = matrixCocycle q x y * matrixCocycle q x' y :=
  (matrixCocyclePairing q).map_mul_left x x' y

/-- Right multiplicativity of `matrixCocycle q`. -/
theorem matrixCocycle_mul_right (q : Matrix ι ι Γ) (x y y' : FreeAbMonoid ι) :
    matrixCocycle q x (y * y') = matrixCocycle q x y * matrixCocycle q x y' :=
  (matrixCocyclePairing q).map_mul_right x y y'

@[simp]
theorem matrixCocycle_all_ones :
    matrixCocycle (Matrix.of fun _ _ : ι ↦ (1 : Γ)) = 1 := by
  ext x y
  simp [matrixCocycle_def]

/-- Entrywise multiplication of matrices corresponds to pointwise multiplication of
`matrixCocycle`. -/
theorem matrixCocycle_entrywise_mul (q₁ q₂ : Matrix ι ι Γ) :
    matrixCocycle (Matrix.of fun i j : ι ↦ q₁ i j * q₂ i j) =
      matrixCocycle q₁ * matrixCocycle q₂ := by
  ext x y
  simp only [matrixCocycle_def, Matrix.of_apply, mul_pow, Finset.prod_mul_distrib,
    MonoidTwoCocycle.mul_apply]

/-- Evaluation of `matrixCocycle q` on canonical generators: `q i j` when `i < j`, and `1` when
`j ≤ i`. -/
@[simp, grind =]
theorem matrixCocycle_freeAbGen (q : Matrix ι ι Γ) (i j : ι) :
    matrixCocycle q (freeAbGen i) (freeAbGen j) = if i < j then q i j else 1 := by
  rw [matrixCocycle_def]
  rw [Finset.prod_eq_single i
    (fun a _ hai ↦ Finset.prod_eq_one fun b _ ↦ by
      simp [toAdd_freeAbGen_of_ne hai])
    (fun hi ↦ absurd (Finset.mem_univ i) hi)]
  split_ifs with hij
  · rw [Finset.prod_eq_single j
      (fun b _ hbj ↦ by simp [toAdd_freeAbGen_of_ne hbj])
      (fun hj ↦ absurd (Finset.mem_filter.mpr ⟨Finset.mem_univ j, hij⟩) hj)]
    simp
  · refine Finset.prod_eq_one fun b hb ↦ ?_
    have hne : b ≠ j := fun h ↦ hij (h ▸ (Finset.mem_filter.mp hb).2)
    simp [toAdd_freeAbGen_of_ne hne]

/-- For `i < j`, `matrixCocycle q (freeAbGen i) (freeAbGen j) = q i j`. -/
theorem matrixCocycle_freeAbGen_of_lt (q : Matrix ι ι Γ) {i j : ι} (h : i < j) :
    matrixCocycle q (freeAbGen i) (freeAbGen j) = q i j := by
  simp [h]

/-- For `j ≤ i`, `matrixCocycle q (freeAbGen i) (freeAbGen j) = 1`. -/
theorem matrixCocycle_freeAbGen_of_ge (q : Matrix ι ι Γ) {i j : ι} (h : j ≤ i) :
    matrixCocycle q (freeAbGen i) (freeAbGen j) = 1 := by
  simp [not_lt_of_ge h]

/-- For a multiplicatively antisymmetric matrix `q`, the antisymmetrization pairing of
`matrixCocycle q` evaluates on `(freeAbGen i, freeAbGen j)` to `q i j`. -/
theorem antisymMap_matrixCocycle_freeAbGen {q : Matrix ι ι Γ} (hq : q.IsMultAntisymmetric)
    (i j : ι) :
    antisymMap (matrixCocycle q) (freeAbGen i) (freeAbGen j) = q i j := by
  rw [antisymMap_apply, matrixCocycle_freeAbGen, matrixCocycle_freeAbGen]
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [hij, not_lt_of_gt hij]
  · simp [hq.diag i]
  · simp [hji, not_lt_of_gt hji, inv_eq_of_mul_eq_one_right (hq.mul_swap j i)]

end MatrixCocycle

/-! ### Isomorphism with antisymmetric pairings (`H²(ℕ^ι, Γ) ≃* P_{a.s.}(ℕ^ι, Γ)`) -/

private lemma antisymCohomologyHom_comap {S T Γ : Type*} [CommMonoid S] [CommMonoid T]
    [CommGroup Γ] (f : S →* T) (c : MonoidSecondCohomology T Γ) :
    AntisymPairing.comap f (antisymCohomologyHom c) =
      antisymCohomologyHom (secondCohomologyComap f c) := by
  induction c using MonoidSecondCohomology.induction_on with
  | h μ => rfl

/-- On any finite-rank free commutative monoid `FreeAbMonoid ι`, the antisymmetrization
homomorphism `antisymCohomologyHom : H²(FreeAbMonoid ι, Γ) →* P_{a.s.}(FreeAbMonoid ι, Γ)` is
bijective. -/
theorem antisymCohomologyHom_bijective (ι Γ : Type*) [Finite ι] [CommGroup Γ] :
    Function.Bijective (antisymCohomologyHom (S := FreeAbMonoid ι) (Γ := Γ)) := by
  classical
  let _ := Fintype.ofFinite ι
  refine ⟨?_, ?_⟩
  · rw [← MonoidHom.ker_eq_bot_iff, ker_antisymCohomologyHom]
    exact abelianCohomologySubgroup_freeAbMonoid_eq_bot ι Γ
  · intro b
    let e : FreeAbMonoid ι ≃* FreeAbMonoid (Fin (Fintype.card ι)) :=
      freeAbMonoidCongr (Fintype.equivFin ι)
    let b' : AntisymPairing (FreeAbMonoid (Fin (Fintype.card ι))) Γ :=
      AntisymPairing.congr e.symm b
    let q : Matrix (Fin (Fintype.card ι)) (Fin (Fintype.card ι)) Γ :=
      fun i j ↦ b' (freeAbGen i) (freeAbGen j)
    have hq : q.IsMultAntisymmetric :=
      ⟨fun i ↦ b'.diag_eq_one (freeAbGen i),
        fun i j ↦ b'.mul_swap_eq_one (freeAbGen i) (freeAbGen j)⟩
    have hb' : antisymCohomologyHom (cohomologyMk (matrixCocycle q)) = b' := by
      rw [antisymCohomologyHom_mk]
      exact antisymPairing_freeAbMonoid_ext fun i j ↦ antisymMap_matrixCocycle_freeAbGen hq i j
    refine ⟨secondCohomologyComap e.toMonoidHom (cohomologyMk (matrixCocycle q)), ?_⟩
    rw [← antisymCohomologyHom_comap, hb']
    ext x y
    simp [b', AntisymPairing.congr_apply]

/-- Canonical group isomorphism `H²(FreeAbMonoid ι, Γ) ≃* P_{a.s.}(FreeAbMonoid ι, Γ)` between
second monoid cohomology and antisymmetric bimultiplicative pairings on `FreeAbMonoid ι`. -/
@[expose]
noncomputable def antisymCohomologyEquiv (ι Γ : Type*) [Fintype ι] [CommGroup Γ] :
    MonoidSecondCohomology (FreeAbMonoid ι) Γ ≃* AntisymPairing (FreeAbMonoid ι) Γ :=
  MulEquiv.ofBijective antisymCohomologyHom (antisymCohomologyHom_bijective ι Γ)

@[simp, grind =]
theorem antisymCohomologyEquiv_apply {ι Γ : Type*} [Fintype ι] [CommGroup Γ]
    (c : MonoidSecondCohomology (FreeAbMonoid ι) Γ) :
    antisymCohomologyEquiv ι Γ c = antisymCohomologyHom c := rfl

/-- Specialization of `antisymCohomologyEquiv` to `FreeAbMonoid (Fin n)`. -/
@[expose]
def antisymCohomologyFinEquiv (n : ℕ) (Γ : Type*) [CommGroup Γ] :
    MonoidSecondCohomology (FreeAbMonoid (Fin n)) Γ ≃* AntisymPairing (FreeAbMonoid (Fin n)) Γ where
  toFun := antisymCohomologyHom
  invFun b := cohomologyMk (matrixCocycle (fun i j ↦ b (freeAbGen i) (freeAbGen j)))
  left_inv c := by
    apply (antisymCohomologyHom_bijective (Fin n) Γ).1
    rw [antisymCohomologyHom_mk]
    refine antisymPairing_freeAbMonoid_ext fun i j ↦ ?_
    exact antisymMap_matrixCocycle_freeAbGen
      ⟨fun k ↦ (antisymCohomologyHom c).diag_eq_one (freeAbGen k),
        fun k l ↦ (antisymCohomologyHom c).mul_swap_eq_one (freeAbGen k) (freeAbGen l)⟩ i j
  right_inv b := by
    rw [antisymCohomologyHom_mk]
    exact antisymPairing_freeAbMonoid_ext fun i j ↦
      antisymMap_matrixCocycle_freeAbGen
        ⟨fun k ↦ b.diag_eq_one (freeAbGen k),
          fun k l ↦ b.mul_swap_eq_one (freeAbGen k) (freeAbGen l)⟩ i j
  map_mul' := map_mul _

@[simp, grind =]
theorem antisymCohomologyFinEquiv_apply (n : ℕ) {Γ : Type*} [CommGroup Γ]
    (c : MonoidSecondCohomology (FreeAbMonoid (Fin n)) Γ) :
    antisymCohomologyFinEquiv n Γ c = antisymCohomologyHom c := rfl

/-! ### Uniqueness of bimultiplicative representatives and `M_{a.s.}^n(Γ) ≃* H²(ℕⁿ, Γ)` -/

/-- Any bimultiplicative normalized 2-cocycle `μ` on `FreeAbMonoid ι` taking values `q i j` for
`i < j` and `1` for `j ≤ i` on `(freeAbGen i, freeAbGen j)` is equal to `matrixCocycle q`. -/
theorem eq_matrixCocycle_of_bimult {ι Γ : Type*} [Fintype ι] [LinearOrder ι] [CommGroup Γ]
    {q : Matrix ι ι Γ} {μ : MonoidTwoCocycle (FreeAbMonoid ι) Γ}
    (hleft : ∀ x x' y : FreeAbMonoid ι, μ (x * x') y = μ x y * μ x' y)
    (hright : ∀ x y y' : FreeAbMonoid ι, μ x (y * y') = μ x y * μ x y')
    (hgen : ∀ i j : ι, μ (freeAbGen i) (freeAbGen j) = if i < j then q i j else 1) :
    μ = matrixCocycle q := by
  let α : BimultPairing (FreeAbMonoid ι) (FreeAbMonoid ι) Γ := ⟨μ, hleft, hright⟩
  have hα : α = matrixCocyclePairing q :=
    bimultPairing_freeAbMonoid_ext fun i j ↦ (hgen i j).trans (matrixCocycle_freeAbGen q i j).symm
  ext x y
  exact congr(($hα : BimultPairing (FreeAbMonoid ι) (FreeAbMonoid ι) Γ) x y)

/-- Every cohomology class `c ∈ H²(FreeAbMonoid ι, Γ)` contains a unique bimultiplicative
2-cocycle `μ` satisfying `μ (freeAbGen i) (freeAbGen j) = 1` whenever `j ≤ i`. -/
theorem existsUnique_bimult_upper_cocycle_in_class {ι Γ : Type*} [Finite ι] [LinearOrder ι]
    [CommGroup Γ] (c : MonoidSecondCohomology (FreeAbMonoid ι) Γ) :
    ∃! μ : MonoidTwoCocycle (FreeAbMonoid ι) Γ,
      cohomologyMk μ = c ∧
        (∀ x x' y : FreeAbMonoid ι, μ (x * x') y = μ x y * μ x' y) ∧
        (∀ x y y' : FreeAbMonoid ι, μ x (y * y') = μ x y * μ x y') ∧
        (∀ i j : ι, j ≤ i → μ (freeAbGen i) (freeAbGen j) = 1) := by
  let _ := Fintype.ofFinite ι
  let b := antisymCohomologyHom c
  let q : Matrix ι ι Γ := fun i j ↦ b (freeAbGen i) (freeAbGen j)
  have hq : q.IsMultAntisymmetric :=
    ⟨fun i ↦ b.diag_eq_one (freeAbGen i), fun i j ↦ b.mul_swap_eq_one (freeAbGen i) (freeAbGen j)⟩
  have hc_mk : cohomologyMk (matrixCocycle q) = c := by
    apply (antisymCohomologyHom_bijective ι Γ).1
    rw [antisymCohomologyHom_mk]
    exact antisymPairing_freeAbMonoid_ext fun i j ↦ antisymMap_matrixCocycle_freeAbGen hq i j
  refine ⟨matrixCocycle q,
    ⟨hc_mk, matrixCocycle_mul_left q, matrixCocycle_mul_right q,
      fun i j hji ↦ matrixCocycle_freeAbGen_of_ge q hji⟩, ?_⟩
  rintro ν ⟨hνc, hνl, hνr, hνge⟩
  apply eq_matrixCocycle_of_bimult hνl hνr
  intro i j
  have hβ : antisymMap ν = b := by rw [← antisymCohomologyHom_mk, hνc]
  split_ifs with hij
  · have hswap : ν (freeAbGen j) (freeAbGen i) = 1 := hνge j i hij.le
    have hij_val := congr(($hβ : AntisymPairing (FreeAbMonoid ι) Γ) (freeAbGen i) (freeAbGen j))
    rw [antisymMap_apply, hswap, div_one] at hij_val
    exact hij_val
  · exact hνge i j (le_of_not_gt hij)

/-- Canonical group isomorphism `M_{a.s.}(ι, Γ) ≃* H²(FreeAbMonoid ι, Γ)` sending a
multiplicatively antisymmetric matrix `q` to the cohomology class `[matrixCocycle q.1]`. -/
@[expose]
def matrixToCohomologyEquiv (ι Γ : Type*) [Fintype ι] [LinearOrder ι] [CommGroup Γ] :
    MultAntisymMatrix ι Γ ≃* MonoidSecondCohomology (FreeAbMonoid ι) Γ where
  toFun q := cohomologyMk (matrixCocycle q.1)
  invFun c :=
    ⟨Matrix.of fun i j ↦ antisymCohomologyHom c (freeAbGen i) (freeAbGen j),
      ⟨fun i ↦ (antisymCohomologyHom c).diag_eq_one (freeAbGen i),
        fun i j ↦ (antisymCohomologyHom c).mul_swap_eq_one (freeAbGen i) (freeAbGen j)⟩⟩
  left_inv q := by
    ext i j
    simp only [antisymCohomologyHom_mk, Matrix.of_apply]
    exact antisymMap_matrixCocycle_freeAbGen q.2 i j
  right_inv c := by
    apply (antisymCohomologyHom_bijective ι Γ).1
    rw [antisymCohomologyHom_mk]
    refine antisymPairing_freeAbMonoid_ext fun i j ↦ ?_
    exact antisymMap_matrixCocycle_freeAbGen
      ⟨fun k ↦ (antisymCohomologyHom c).diag_eq_one (freeAbGen k),
        fun k l ↦ (antisymCohomologyHom c).mul_swap_eq_one (freeAbGen k) (freeAbGen l)⟩ i j
  map_mul' q₁ q₂ := by
    change cohomologyMk (matrixCocycle (Matrix.of fun i j ↦ q₁.1 i j * q₂.1 i j)) = _
    rw [matrixCocycle_entrywise_mul, map_mul]

section MatrixCohomologyIso

variable {ι Γ : Type*} [Fintype ι] [LinearOrder ι] [CommGroup Γ]

@[simp, grind =]
theorem matrixToCohomologyEquiv_apply (q : MultAntisymMatrix ι Γ) :
    matrixToCohomologyEquiv ι Γ q = cohomologyMk (matrixCocycle q.1) := rfl

@[simp, grind =]
theorem matrixToCohomologyEquiv_symm_val_apply (c : MonoidSecondCohomology (FreeAbMonoid ι) Γ)
    (i j : ι) :
    ((matrixToCohomologyEquiv ι Γ).symm c).1 i j =
      antisymCohomologyHom c (freeAbGen i) (freeAbGen j) := rfl

/-- Evaluating `antisymCohomologyHom (matrixToCohomologyEquiv ι Γ q)` on generators recovers the
entries of `q`. -/
theorem antisymCohomologyHom_matrixToCohomologyEquiv (q : MultAntisymMatrix ι Γ) (i j : ι) :
    antisymCohomologyHom (matrixToCohomologyEquiv ι Γ q) (freeAbGen i) (freeAbGen j) = q.1 i j := by
  rw [matrixToCohomologyEquiv_apply, antisymCohomologyHom_mk]
  exact antisymMap_matrixCocycle_freeAbGen q.2 i j

end MatrixCohomologyIso

/-- Specialization of `matrixToCohomologyEquiv` to `n × n` multiplicatively antisymmetric matrices
and `H²(FreeAbMonoid (Fin n), Γ)`. -/
@[expose]
def matrixToCohomologyFinEquiv (n : ℕ) (Γ : Type*) [CommGroup Γ] :
    MultAntisymMatrix (Fin n) Γ ≃* MonoidSecondCohomology (FreeAbMonoid (Fin n)) Γ :=
  matrixToCohomologyEquiv (Fin n) Γ

@[simp, grind =]
theorem matrixToCohomologyFinEquiv_apply (n : ℕ) {Γ : Type*} [CommGroup Γ]
    (q : MultAntisymMatrix (Fin n) Γ) :
    matrixToCohomologyFinEquiv n Γ q = cohomologyMk (matrixCocycle q.1) := rfl

@[simp, grind =]
theorem matrixToCohomologyFinEquiv_symm_val_apply (n : ℕ) {Γ : Type*} [CommGroup Γ]
    (c : MonoidSecondCohomology (FreeAbMonoid (Fin n)) Γ) (i j : Fin n) :
    ((matrixToCohomologyFinEquiv n Γ).symm c).1 i j =
      antisymCohomologyHom c (freeAbGen i) (freeAbGen j) := rfl

/-! ### Matrix Yamazaki block decomposition and factorizability criterion on `ℕᵃ × ℕᵇ` -/

/-- Canonical bijection `Matrix ι κ Γ ≃ P(FreeAbMonoid ι, FreeAbMonoid κ, Γ)` identifying arbitrary
`ι × κ` matrices over `Γ` with bimultiplicative pairings by generator evaluation. -/
@[expose]
def matrixToBimultPairingEquiv (ι κ Γ : Type*) [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommGroup Γ] :
    Matrix ι κ Γ ≃ BimultPairing (FreeAbMonoid ι) (FreeAbMonoid κ) Γ where
  toFun M :=
    { toFun := fun x y ↦ ∏ i : ι, ∏ j : κ, (M i j) ^ (x.toAdd i * y.toAdd j)
      map_mul_left' := fun x x' y ↦ by
        simp only [toAdd_mul, Pi.add_apply, add_mul, pow_add, Finset.prod_mul_distrib]
      map_mul_right' := fun x y y' ↦ by
        simp only [toAdd_mul, Pi.add_apply, mul_add, pow_add, Finset.prod_mul_distrib] }
  invFun α := Matrix.of fun i j ↦ α (freeAbGen i) (freeAbGen j)
  left_inv M := by
    ext i j
    change (∏ a : ι, ∏ b : κ, M a b ^ ((freeAbGen i).toAdd a * (freeAbGen j).toAdd b)) = M i j
    rw [Finset.prod_eq_single i
      (fun a _ hai ↦ Finset.prod_eq_one fun b _ ↦ by simp [toAdd_freeAbGen_of_ne hai])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    rw [Finset.prod_eq_single j
      (fun b _ hbj ↦ by simp [toAdd_freeAbGen_of_ne hbj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp
  right_inv α := by
    refine bimultPairing_freeAbMonoid_ext fun i j ↦ ?_
    change (∏ a : ι, ∏ b : κ,
      (Matrix.of fun r s ↦ α (freeAbGen r) (freeAbGen s)) a b ^
        ((freeAbGen i).toAdd a * (freeAbGen j).toAdd b)) = α (freeAbGen i) (freeAbGen j)
    rw [Finset.prod_eq_single i
      (fun a _ hai ↦ Finset.prod_eq_one fun b _ ↦ by simp [toAdd_freeAbGen_of_ne hai])
      (fun hi ↦ absurd (Finset.mem_univ i) hi)]
    rw [Finset.prod_eq_single j
      (fun b _ hbj ↦ by simp [toAdd_freeAbGen_of_ne hbj])
      (fun hj ↦ absurd (Finset.mem_univ j) hj)]
    simp

theorem matrixToBimultPairingEquiv_apply {ι κ Γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommGroup Γ] (M : Matrix ι κ Γ)
    (x : FreeAbMonoid ι) (y : FreeAbMonoid κ) :
    matrixToBimultPairingEquiv ι κ Γ M x y =
      ∏ i : ι, ∏ j : κ, (M i j) ^ (x.toAdd i * y.toAdd j) := rfl

@[simp, grind =]
theorem matrixToBimultPairingEquiv_freeAbGen {ι κ Γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommGroup Γ] (M : Matrix ι κ Γ) (i : ι) (j : κ) :
    matrixToBimultPairingEquiv ι κ Γ M (freeAbGen i) (freeAbGen j) = M i j :=
  congrFun₂ ((matrixToBimultPairingEquiv ι κ Γ).left_inv M) i j

@[simp, grind =]
theorem matrixToBimultPairingEquiv_symm_apply {ι κ Γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommGroup Γ]
    (α : BimultPairing (FreeAbMonoid ι) (FreeAbMonoid κ) Γ) (i : ι) (j : κ) :
    (matrixToBimultPairingEquiv ι κ Γ).symm α i j = α (freeAbGen i) (freeAbGen j) := rfl

@[simp]
theorem matrixToBimultPairingEquiv_all_ones {ι κ Γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommGroup Γ] :
    matrixToBimultPairingEquiv ι κ Γ (Matrix.of fun _ _ ↦ (1 : Γ)) = 1 :=
  bimultPairing_freeAbMonoid_ext fun i j ↦ by simp

/-- Entrywise multiplication of `ι × κ` matrices corresponds to multiplication in
`BimultPairing (FreeAbMonoid ι) (FreeAbMonoid κ) Γ`. -/
theorem matrixToBimultPairingEquiv_entrywise_mul {ι κ Γ : Type*} [Fintype ι] [DecidableEq ι]
    [Fintype κ] [DecidableEq κ] [CommGroup Γ] (M₁ M₂ : Matrix ι κ Γ) :
    matrixToBimultPairingEquiv ι κ Γ (Matrix.of fun i j ↦ M₁ i j * M₂ i j) =
      matrixToBimultPairingEquiv ι κ Γ M₁ * matrixToBimultPairingEquiv ι κ Γ M₂ :=
  bimultPairing_freeAbMonoid_ext fun i j ↦ by simp

/-- Block decomposition equivalence for `(a + b) × (a + b)` multiplicatively antisymmetric
matrices into their diagonal `a × a` and `b × b` multiplicatively antisymmetric blocks and their
arbitrary upper-right `a × b` block. -/
@[expose] def multAntisymBlockEquiv (a b : ℕ) (Γ : Type*) [CommGroup Γ] :
    MultAntisymMatrix (Fin (a + b)) Γ ≃
      MultAntisymMatrix (Fin a) Γ × MultAntisymMatrix (Fin b) Γ × Matrix (Fin a) (Fin b) Γ where
  toFun q :=
    (⟨q.1.submatrix (Fin.castAdd b) (Fin.castAdd b), q.2.submatrix (Fin.castAdd b)⟩,
      ⟨q.1.submatrix (Fin.natAdd a) (Fin.natAdd a), q.2.submatrix (Fin.natAdd a)⟩,
      q.1.submatrix (Fin.castAdd b) (Fin.natAdd a))
  invFun t :=
    ⟨Matrix.of fun u v ↦
        match finSumFinEquiv.symm u, finSumFinEquiv.symm v with
        | Sum.inl i, Sum.inl i' => t.1.1 i i'
        | Sum.inl i, Sum.inr j => t.2.2 i j
        | Sum.inr j, Sum.inl i => (t.2.2 i j)⁻¹
        | Sum.inr j, Sum.inr j' => t.2.1.1 j j',
      by
        refine ⟨fun u ↦ ?_, fun u v ↦ ?_⟩
        · simp only [Matrix.of_apply]
          cases finSumFinEquiv.symm u <;> simp
        · simp only [Matrix.of_apply]
          cases finSumFinEquiv.symm u <;> cases finSumFinEquiv.symm v <;>
            simp [t.1.mul_swap, t.2.1.mul_swap]⟩
  left_inv q := by
    ext u v
    rcases finSumFinEquiv.surjective u with ⟨s, rfl⟩
    rcases finSumFinEquiv.surjective v with ⟨t, rfl⟩
    cases s <;> cases t <;> simp [q.inv_entry]
  right_inv := by
    rintro ⟨qA, qB, M⟩
    refine Prod.ext ?_ (Prod.ext ?_ ?_)
    · ext i i'; simp
    · ext j j'; simp
    · ext i j; simp

@[simp, grind =]
theorem multAntisymBlockEquiv_fst_val (a b : ℕ) {Γ : Type*} [CommGroup Γ]
    (q : MultAntisymMatrix (Fin (a + b)) Γ) :
    (multAntisymBlockEquiv a b Γ q).1.1 = q.1.submatrix (Fin.castAdd b) (Fin.castAdd b) := rfl

@[simp, grind =]
theorem multAntisymBlockEquiv_snd_fst_val (a b : ℕ) {Γ : Type*} [CommGroup Γ]
    (q : MultAntisymMatrix (Fin (a + b)) Γ) :
    (multAntisymBlockEquiv a b Γ q).2.1.1 = q.1.submatrix (Fin.natAdd a) (Fin.natAdd a) := rfl

@[simp, grind =]
theorem multAntisymBlockEquiv_snd_snd (a b : ℕ) {Γ : Type*} [CommGroup Γ]
    (q : MultAntisymMatrix (Fin (a + b)) Γ) :
    (multAntisymBlockEquiv a b Γ q).2.2 = q.1.submatrix (Fin.castAdd b) (Fin.natAdd a) := rfl

/-- Explicit cocycle-level compatibility between the Yamazaki map on
`FreeAbMonoid (Fin a) × FreeAbMonoid (Fin b)` and `matrixCocycle q` pulled back along
`(freeAbMonoidFinAddEquiv a b).symm`. -/
theorem yamazakiMap_comap_matrixCocycle (a b : ℕ) {Γ : Type*} [CommGroup Γ]
    (q : Matrix (Fin (a + b)) (Fin (a + b)) Γ) :
    yamazakiMap ((matrixCocycle q).comap (freeAbMonoidFinAddEquiv a b).symm.toMonoidHom) =
      (matrixCocycle (q.submatrix (Fin.castAdd b) (Fin.castAdd b)),
        matrixCocycle (q.submatrix (Fin.natAdd a) (Fin.natAdd a)),
        matrixToBimultPairingEquiv (Fin a) (Fin b) Γ
          (q.submatrix (Fin.castAdd b) (Fin.natAdd a))) := by
  rw [yamazakiMap_apply]
  let fL : FreeAbMonoid (Fin a) →* FreeAbMonoid (Fin (a + b)) :=
    (freeAbMonoidFinAddEquiv a b).symm.toMonoidHom.comp (MonoidHom.inl _ _)
  let fR : FreeAbMonoid (Fin b) →* FreeAbMonoid (Fin (a + b)) :=
    (freeAbMonoidFinAddEquiv a b).symm.toMonoidHom.comp (MonoidHom.inr _ _)
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · apply eq_matrixCocycle_of_bimult
    · intro x x' y
      change matrixCocycle q (fL (x * x')) (fL y) =
        matrixCocycle q (fL x) (fL y) * matrixCocycle q (fL x') (fL y)
      rw [map_mul, matrixCocycle_mul_left]
    · intro x y y'
      change matrixCocycle q (fL x) (fL (y * y')) =
        matrixCocycle q (fL x) (fL y) * matrixCocycle q (fL x) (fL y')
      rw [map_mul, matrixCocycle_mul_right]
    · intro i i'
      have hcmp : Fin.castAdd b i < Fin.castAdd b i' ↔ i < i' := by
        rw [← Fin.val_fin_lt, ← Fin.val_fin_lt, Fin.val_castAdd, Fin.val_castAdd]
      simp [hcmp]
  · apply eq_matrixCocycle_of_bimult
    · intro x x' y
      change matrixCocycle q (fR (x * x')) (fR y) =
        matrixCocycle q (fR x) (fR y) * matrixCocycle q (fR x') (fR y)
      rw [map_mul, matrixCocycle_mul_left]
    · intro x y y'
      change matrixCocycle q (fR x) (fR (y * y')) =
        matrixCocycle q (fR x) (fR y) * matrixCocycle q (fR x) (fR y')
      rw [map_mul, matrixCocycle_mul_right]
    · intro j j'
      have hcmp : Fin.natAdd a j < Fin.natAdd a j' ↔ j < j' := by
        rw [← Fin.val_fin_lt, ← Fin.val_fin_lt, Fin.val_natAdd, Fin.val_natAdd]
        omega
      simp [hcmp]
  · refine bimultPairing_freeAbMonoid_ext fun i j ↦ ?_
    rw [yamazakiPairing_apply, matrixToBimultPairingEquiv_freeAbGen]
    simp only [MonoidTwoCocycle.comap_apply, MulEquiv.coe_toMonoidHom,
      freeAbMonoidFinAddEquiv_symm_freeAbGen_left, freeAbMonoidFinAddEquiv_symm_freeAbGen_right]
    have hlt : Fin.castAdd b i < Fin.natAdd a j := by
      rw [← Fin.val_fin_lt, Fin.val_castAdd, Fin.val_natAdd]
      omega
    rw [matrixCocycle_freeAbGen_of_lt q hlt, matrixCocycle_freeAbGen_of_ge q hlt.le, div_one,
      Matrix.submatrix_apply]

/-- Cohomology-level compatibility identifying `yamazakiCohomologyEquiv` on
`FreeAbMonoid (Fin a) × FreeAbMonoid (Fin b)` with `multAntisymBlockEquiv` under
`matrixToCohomologyFinEquiv` and `matrixToBimultPairingEquiv`. -/
theorem yamazakiCohomologyEquiv_matrixToCohomologyFinEquiv (a b : ℕ) {Γ : Type*} [CommGroup Γ]
    (q : MultAntisymMatrix (Fin (a + b)) Γ) :
    yamazakiCohomologyEquiv
        (secondCohomologyCongr (freeAbMonoidFinAddEquiv a b).symm
          (matrixToCohomologyFinEquiv (a + b) Γ q)) =
      (matrixToCohomologyFinEquiv a Γ (multAntisymBlockEquiv a b Γ q).1,
        matrixToCohomologyFinEquiv b Γ (multAntisymBlockEquiv a b Γ q).2.1,
        matrixToBimultPairingEquiv (Fin a) (Fin b) Γ (multAntisymBlockEquiv a b Γ q).2.2) := by
  have hY := yamazakiMap_comap_matrixCocycle a b q.1
  have h1 : restrictLeft ((matrixCocycle q.1).comap
      (freeAbMonoidFinAddEquiv a b).symm.toMonoidHom) =
      matrixCocycle (q.1.submatrix (Fin.castAdd b) (Fin.castAdd b)) := congrArg Prod.fst hY
  have h2 : restrictRight ((matrixCocycle q.1).comap
      (freeAbMonoidFinAddEquiv a b).symm.toMonoidHom) =
      matrixCocycle (q.1.submatrix (Fin.natAdd a) (Fin.natAdd a)) :=
    congrArg (Prod.fst ∘ Prod.snd) hY
  have h3 : yamazakiPairing ((matrixCocycle q.1).comap
      (freeAbMonoidFinAddEquiv a b).symm.toMonoidHom) =
      matrixToBimultPairingEquiv (Fin a) (Fin b) Γ (q.1.submatrix (Fin.castAdd b) (Fin.natAdd a)) :=
    congrArg (Prod.snd ∘ Prod.snd) hY
  simp only [matrixToCohomologyFinEquiv_apply, secondCohomologyCongr_mk,
    yamazakiCohomologyEquiv_mk, multAntisymBlockEquiv_fst_val, multAntisymBlockEquiv_snd_fst_val,
    multAntisymBlockEquiv_snd_snd, h1, h2, h3]

/-- A normalized 2-cocycle `μ` on `FreeAbMonoid (Fin a) × FreeAbMonoid (Fin b)` is factorizable if
and only if its Yamazaki pairing `yamazakiPairing μ` is identically `1`. -/
theorem isFactorizable_freeAbMonoid_iff {a b : ℕ} {Γ : Type*} [CommGroup Γ]
    (μ : MonoidTwoCocycle (FreeAbMonoid (Fin a) × FreeAbMonoid (Fin b)) Γ) :
    μ.IsFactorizable ↔ yamazakiPairing μ = 1 :=
  isFactorizable_iff_yamazakiPairing_eq_one μ

/-- Generator-level factorizability criterion on `FreeAbMonoid (Fin a) × FreeAbMonoid (Fin b)`: a
2-cocycle `μ` is factorizable if and only if `yamazakiPairing μ (freeAbGen i) (freeAbGen j) = 1`
for all `i : Fin a` and `j : Fin b`. -/
theorem isFactorizable_freeAbMonoid_iff_gen {a b : ℕ} {Γ : Type*} [CommGroup Γ]
    (μ : MonoidTwoCocycle (FreeAbMonoid (Fin a) × FreeAbMonoid (Fin b)) Γ) :
    μ.IsFactorizable ↔
      ∀ (i : Fin a) (j : Fin b), yamazakiPairing μ (freeAbGen i) (freeAbGen j) = 1 := by
  rw [isFactorizable_freeAbMonoid_iff]
  exact ⟨fun h i j ↦ by simp [h],
    fun h ↦ bimultPairing_freeAbMonoid_ext fun i j ↦ (h i j).trans rfl⟩

/-- Matrix upper-right block criterion for factorizability: for a multiplicatively antisymmetric
matrix `q` of size `(a + b) × (a + b)`, the cocycle on
`FreeAbMonoid (Fin a) × FreeAbMonoid (Fin b)` obtained from `matrixCocycle q.1` is factorizable if
and only if `q.1 (Fin.castAdd b i) (Fin.natAdd a j) = 1` for all `i : Fin a` and `j : Fin b`. -/
theorem isFactorizable_comap_matrixCocycle_iff {a b : ℕ} {Γ : Type*} [CommGroup Γ]
    (q : MultAntisymMatrix (Fin (a + b)) Γ) :
    ((matrixCocycle q.1).comap (freeAbMonoidFinAddEquiv a b).symm.toMonoidHom).IsFactorizable ↔
      ∀ (i : Fin a) (j : Fin b), q.1 (Fin.castAdd b i) (Fin.natAdd a j) = 1 := by
  have h3 : yamazakiPairing ((matrixCocycle q.1).comap
      (freeAbMonoidFinAddEquiv a b).symm.toMonoidHom) =
      matrixToBimultPairingEquiv (Fin a) (Fin b) Γ (q.1.submatrix (Fin.castAdd b) (Fin.natAdd a)) :=
    congrArg (Prod.snd ∘ Prod.snd) (yamazakiMap_comap_matrixCocycle a b q.1)
  rw [isFactorizable_freeAbMonoid_iff_gen, h3]
  simp

/-- Matrix upper-right block criterion for an arbitrary 2-cocycle `μ` on
`FreeAbMonoid (Fin a) × FreeAbMonoid (Fin b)` in terms of its corresponding `(a + b) × (a + b)`
multiplicatively antisymmetric matrix. -/
theorem isFactorizable_iff_corresponding_matrix_block_eq_one {a b : ℕ} {Γ : Type*} [CommGroup Γ]
    (μ : MonoidTwoCocycle (FreeAbMonoid (Fin a) × FreeAbMonoid (Fin b)) Γ) :
    μ.IsFactorizable ↔
      ∀ (i : Fin a) (j : Fin b),
        (((matrixToCohomologyFinEquiv (a + b) Γ).symm
            (secondCohomologyCongr (freeAbMonoidFinAddEquiv a b) (cohomologyMk μ))).1
          (Fin.castAdd b i) (Fin.natAdd a j)) = 1 := by
  let q := (matrixToCohomologyFinEquiv (a + b) Γ).symm
    (secondCohomologyCongr (freeAbMonoidFinAddEquiv a b) (cohomologyMk μ))
  have hcoh : IsCohomologous μ
      ((matrixCocycle q.1).comap (freeAbMonoidFinAddEquiv a b).symm.toMonoidHom) := by
    have hq : cohomologyMk (matrixCocycle q.1) =
        secondCohomologyCongr (freeAbMonoidFinAddEquiv a b) (cohomologyMk μ) :=
      (matrixToCohomologyFinEquiv (a + b) Γ).apply_symm_apply _
    have hpull := congrArg (secondCohomologyCongr (freeAbMonoidFinAddEquiv a b).symm) hq
    simp only [secondCohomologyCongr_mk] at hpull
    have hid : ((μ.comap (freeAbMonoidFinAddEquiv a b).toMonoidHom).comap
        (freeAbMonoidFinAddEquiv a b).symm.toMonoidHom) = μ := by ext x y; simp
    rw [hid] at hpull
    exact hpull.symm
  rw [hcoh.isFactorizable_iff]
  exact isFactorizable_comap_matrixCocycle_iff q

/-! ### Non-degenerate benchmark witness over `ℤˣ` -/

/-- Concrete `2 × 2` multiplicatively antisymmetric matrix over `ℤˣ` with off-diagonal entries
`-1`, witnessing nontriviality of `H²(ℕ², ℤˣ)` and existence of non-factorizable cocycles on
`ℕ¹ × ℕ¹`. -/
@[expose] def signMultAntisymMatrix : MultAntisymMatrix (Fin 2) ℤˣ :=
  ⟨Matrix.of fun i j ↦ if i = j then 1 else -1,
    ⟨fun i ↦ by simp, fun i j ↦ by
      by_cases hij : i = j
      · subst hij; simp
      · simp [hij, Ne.symm hij]⟩⟩

/-- The cohomology class in `H²(ℕ², ℤˣ)` corresponding to `signMultAntisymMatrix` is nontrivial,
and its pullback to `ℕ¹ × ℕ¹` is not factorizable. -/
theorem signMultAntisymMatrix_nontrivial_and_not_isFactorizable :
    matrixToCohomologyFinEquiv 2 ℤˣ signMultAntisymMatrix ≠ 1 ∧
      ¬ ((matrixCocycle (signMultAntisymMatrix : Matrix (Fin 2) (Fin 2) ℤˣ)).comap
          (freeAbMonoidFinAddEquiv 1 1).symm.toMonoidHom).IsFactorizable := by
  refine ⟨fun h1 ↦ ?_, fun hf ↦ ?_⟩
  · have hq := (matrixToCohomologyFinEquiv 2 ℤˣ).injective (h1.trans (map_one _).symm)
    have h01 : signMultAntisymMatrix.1 0 1 = (1 : MultAntisymMatrix (Fin 2) ℤˣ).1 0 1 :=
      congrFun₂ (congrArg Subtype.val hq) 0 1
    simp [signMultAntisymMatrix] at h01
  · rw [isFactorizable_comap_matrixCocycle_iff (a := 1) (b := 1) signMultAntisymMatrix] at hf
    have h01 := hf 0 0
    simp [signMultAntisymMatrix] at h01

end Papers.arxiv_2501_08942
