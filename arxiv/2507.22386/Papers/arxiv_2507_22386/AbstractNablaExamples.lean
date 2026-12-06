module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Darij Grinberg, "Rook sums in the symmetric
   group algebra", arXiv:2507.22386, https://arxiv.org/abs/2507.22386. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.RingTheory.AdjoinRoot
public import Papers.arxiv_2507_22386.AbstractNablaAlgebra

/-!
# Concrete Examples of the Abstract Nabla-Algebra (`n = 1, 2, 3`)

This module formalizes the concrete examples (`n = 1`, `n = 2` (`exa.Nabla-alg.n=2`), and `n = 3`)
in Section 1.6 of Darij Grinberg, *Rook sums in the symmetric group algebra* (`arXiv:2507.22386`),
including the isomorphism `AbstractNabla k 1 ≃ k[X]/(X^2 - X)`, explicit multiplication rules and
unity characterization (`IsUnit (2 : k)`) for `n = 2`, and an explicit unity for `n = 3` when `6`
is invertible.

## Main declarations

* **`n = 1`**: `pairOneU`, `pairOneV`, `basis_pairOneV_mul`, `mul_basis_pairOneV`,
  `toAdjoinRootHom`, `ofAdjoinRootHom`, `equivAdjoinRootRing`, `equivAdjoinRootLinear`.
* **`n = 2` (`exa.Nabla-alg.n=2`)**: `pairTwoU`, `pairTwoV`, `pairTwoW`, multiplication rules,
  `unityTwo`, `unityTwo_mul`, `mul_unityTwo`, `exists_unity_abstractNabla_two_iff`.
* **`n = 3`**: `card_nablaPair_three`, `isUnit_two_three_of_six`, `unityThree`, `unityThree_mul`,
  `mul_unityThree`, `exists_unity_abstractNabla_three`.

## Source correspondence

* `rooksn.tex`:
  - Example `n = 1` (`lines 1833–1844`): `equivAdjoinRootRing`, `equivAdjoinRootLinear`,
    `basis_pairOneV_mul`, `mul_basis_pairOneV`.
  - Example `exa.Nabla-alg.n=2` (`lines 1846–1863`): multiplication table for `n = 2`
    and `exists_unity_abstractNabla_two_iff`.
  - Example `n = 3` (`lines 1865–1880`): `card_nablaPair_three`, `unityThree`,
    `exists_unity_abstractNabla_three`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_22386

open scoped BigOperators Polynomial
open AbstractNabla

section NOne

/-- Basis index `u = Δ_{∅,∅}` for `n = 1`. -/
def pairOneU : NablaPair 1 := ⟨∅, ∅, rfl⟩

/-- Basis index `v = Δ_{[1],[1]}` for `n = 1`. -/
def pairOneV : NablaPair 1 := ⟨Finset.univ, Finset.univ, rfl⟩

theorem pairOneU_ne_pairOneV : pairOneU ≠ pairOneV := by
  intro h; have := congrArg NablaPair.left h; simp [pairOneU, pairOneV] at this

theorem eq_pairOneU_or_pairOneV (p : NablaPair 1) : p = pairOneU ∨ p = pairOneV := by
  rcases p with ⟨L, R, hLR⟩
  by_cases h0 : (0 : Fin 1) ∈ L
  · right
    have hL : L = Finset.univ := by ext i; fin_cases i; simp [h0]
    have hR : R = Finset.univ := Finset.eq_univ_of_card R (by simpa [hL] using hLR)
    subst hL hR; rfl
  · left
    have hL : L = ∅ := by ext i; fin_cases i; simp [h0]
    have hR : R = ∅ := Finset.card_eq_zero.mp (by simpa [hL] using hLR)
    subst hL hR; rfl

theorem eq_coeff_pairOne {k : Type*} [Semiring k] (x : AbstractNabla k 1) :
    x = x.coeff pairOneU • basis pairOneU + x.coeff pairOneV • basis pairOneV := by
  ext p
  rcases eq_pairOneU_or_pairOneV p with rfl | rfl <;>
    simp [pairOneU_ne_pairOneV, pairOneU_ne_pairOneV.symm]

private lemma fin_one_compl_singleton_card : ({0} : Finset (Fin 1))ᶜ.card = 0 := by decide

@[simp]
theorem basis_pairOneU_mul_basis_pairOneU {k : Type*} [Ring k] :
    basis (k := k) pairOneU * basis pairOneU = basis pairOneU := by
  ext p
  rcases eq_pairOneU_or_pairOneV p with rfl | rfl
  · simp [mulCoeff_def, pairOneU, omegaBC_def]
  · simp [mulCoeff_def, pairOneU, pairOneV, Finset.subset_iff]

@[simp]
theorem basis_pairOneU_mul_basis_pairOneV {k : Type*} [Ring k] :
    basis (k := k) pairOneU * basis pairOneV = basis pairOneU := by
  ext p
  rcases eq_pairOneU_or_pairOneV p with rfl | rfl
  · simp [mulCoeff_def, pairOneU, pairOneV, omegaBC_def, fin_one_compl_singleton_card]
  · simp [mulCoeff_def, pairOneU, pairOneV, Finset.subset_iff]

@[simp]
theorem basis_pairOneV_mul_basis_pairOneU {k : Type*} [Ring k] :
    basis (k := k) pairOneV * basis pairOneU = basis pairOneU := by
  ext p
  rcases eq_pairOneU_or_pairOneV p with rfl | rfl
  · simp [mulCoeff_def, pairOneU, pairOneV, omegaBC_def, fin_one_compl_singleton_card]
  · simp [mulCoeff_def, pairOneU, pairOneV, Finset.subset_iff]

@[simp]
theorem basis_pairOneV_mul_basis_pairOneV {k : Type*} [Ring k] :
    basis (k := k) pairOneV * basis pairOneV = basis pairOneV := by
  ext p
  rcases eq_pairOneU_or_pairOneV p with rfl | rfl
  · simp [mulCoeff_def, pairOneU, pairOneV, omegaBC_def]
  · simp [mulCoeff_def, pairOneV, omegaBC_def, fin_one_compl_singleton_card]

/-- `v = Δ_{[1],[1]}` is a left unity of `AbstractNabla k 1`. -/
theorem basis_pairOneV_mul {k : Type*} [CommRing k] (x : AbstractNabla k 1) :
    basis pairOneV * x = x := by
  conv_lhs => rw [eq_coeff_pairOne x]
  rw [mul_add, mul_smul_comm, mul_smul_comm, basis_pairOneV_mul_basis_pairOneU,
    basis_pairOneV_mul_basis_pairOneV]
  exact (eq_coeff_pairOne x).symm

/-- `v = Δ_{[1],[1]}` is a right unity of `AbstractNabla k 1`. -/
theorem mul_basis_pairOneV {k : Type*} [CommRing k] (x : AbstractNabla k 1) :
    x * basis pairOneV = x := by
  conv_lhs => rw [eq_coeff_pairOne x]
  rw [add_mul, smul_mul_assoc, smul_mul_assoc, basis_pairOneU_mul_basis_pairOneV,
    basis_pairOneV_mul_basis_pairOneV]
  exact (eq_coeff_pairOne x).symm

/-- Underlying linear map `AbstractNabla k 1 →ₗ[k] k[X]/(X^2 - X)`. -/
noncomputable def toAdjoinRootLinear (k : Type*) [CommRing k] :
    AbstractNabla k 1 →ₗ[k] AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X : k[X]) where
  toFun x :=
    x.coeff pairOneU • AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.X : k[X]) +
      x.coeff pairOneV • (1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X : k[X]))
  map_add' x y := by simp [add_smul]; abel
  map_smul' r x := by simp [smul_add, mul_smul]

private theorem root_sq_eq_root (k : Type*) [CommRing k] :
    (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.X : k[X])) ^ 2 =
      AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.X : k[X]) := by
  have h := AdjoinRoot.eval₂_root (Polynomial.X ^ 2 - Polynomial.X : k[X])
  simp only [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_X] at h
  exact sub_eq_zero.mp h

/-- Nonunital `k`-algebra homomorphism `AbstractNabla k 1 →ₙₐ[k] k[X]/(X^2 - X)` sending
`u ↦ x̄` and `v ↦ 1`. -/
noncomputable def toAdjoinRootHom (k : Type*) [CommRing k] :
    AbstractNabla k 1 →ₙₐ[k] AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X : k[X]) :=
  { toAdjoinRootLinear k with
    map_zero' := by simp [toAdjoinRootLinear]
    map_mul' := fun x y ↦ by
      have hx := eq_coeff_pairOne x
      have hy := eq_coeff_pairOne y
      have hmul :
          x * y =
            (x.coeff pairOneU * y.coeff pairOneU + x.coeff pairOneU * y.coeff pairOneV +
              x.coeff pairOneV * y.coeff pairOneU) • basis pairOneU +
            (x.coeff pairOneV * y.coeff pairOneV) • basis pairOneV := by
        conv_lhs => rw [hx, hy]
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add,
          basis_pairOneU_mul_basis_pairOneU, basis_pairOneU_mul_basis_pairOneV,
          basis_pairOneV_mul_basis_pairOneU, basis_pairOneV_mul_basis_pairOneV]
        simp_rw [smul_smul]
        rw [mul_comm (y.coeff pairOneU) (x.coeff pairOneU),
          mul_comm (y.coeff pairOneU) (x.coeff pairOneV),
          mul_comm (y.coeff pairOneV) (x.coeff pairOneU),
          mul_comm (y.coeff pairOneV) (x.coeff pairOneV)]
        module
      rw [hmul]
      simp only [toAdjoinRootLinear, coeff_add, coeff_smul, coeff_basis,
        pairOneU_ne_pairOneV, pairOneU_ne_pairOneV.symm, ↓reduceIte, smul_eq_mul,
        mul_one, mul_zero, add_zero, zero_add]
      have hr2' : AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.X : k[X]) *
          AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.X : k[X]) =
          AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.X : k[X]) := by
        rw [← sq, root_sq_eq_root k]
      simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add, hr2', mul_one,
        one_mul]
      simp_rw [smul_smul]
      rw [mul_comm (y.coeff pairOneU) (x.coeff pairOneU),
        mul_comm (y.coeff pairOneU) (x.coeff pairOneV),
        mul_comm (y.coeff pairOneV) (x.coeff pairOneU),
        mul_comm (y.coeff pairOneV) (x.coeff pairOneV)]
      module }

/-- Evaluation map `k[X] →ₗ[k] AbstractNabla k 1` sending `1 ↦ v` and `X ↦ u`. -/
noncomputable def evalToNablaLinear (k : Type*) [CommRing k] :
    k[X] →ₗ[k] AbstractNabla k 1 where
  toFun p := p.eval 0 • basis pairOneV + (p.eval 1 - p.eval 0) • basis pairOneU
  map_add' p q := by
    simp only [Polynomial.eval_add, add_smul]
    rw [show Polynomial.eval 1 p + Polynomial.eval 1 q -
        (Polynomial.eval 0 p + Polynomial.eval 0 q) =
      (Polynomial.eval 1 p - Polynomial.eval 0 p) +
        (Polynomial.eval 1 q - Polynomial.eval 0 q) by ring, add_smul]
    abel
  map_smul' r p := by
    simp only [Polynomial.eval_smul, smul_eq_mul, RingHom.id_apply, smul_add, smul_smul, mul_sub]

/-- Kernel containment for factoring `evalToNablaLinear` through `k[X]/(X^2 - X)`. -/
lemma ker_evalToNablaLinear (k : Type*) [CommRing k] :
    (Ideal.span {(Polynomial.X ^ 2 - Polynomial.X : k[X])}).restrictScalars k ≤
      LinearMap.ker (evalToNablaLinear k) := by
  intro p hp
  change p ∈ Ideal.span {(Polynomial.X ^ 2 - Polynomial.X : k[X])} at hp
  rcases Ideal.mem_span_singleton.mp hp with ⟨q, rfl⟩
  rw [LinearMap.mem_ker]
  simp [evalToNablaLinear, Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_pow]

/-- Nonunital `k`-algebra homomorphism `k[X]/(X^2 - X) →ₙₐ[k] AbstractNabla k 1` sending
`1 ↦ v` and `x̄ ↦ u`. -/
noncomputable def ofAdjoinRootHom (k : Type*) [CommRing k] :
    AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X : k[X]) →ₙₐ[k] AbstractNabla k 1 :=
  let lin : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X : k[X]) →ₗ[k] AbstractNabla k 1 :=
    ((Ideal.span {(Polynomial.X ^ 2 - Polynomial.X : k[X])}).restrictScalars k).liftQ
      (evalToNablaLinear k) (ker_evalToNablaLinear k)
  { lin with
    map_zero' := map_zero lin
    map_mul' := fun x y ↦ by
      induction x using AdjoinRoot.induction_on with | ih p =>
      induction y using AdjoinRoot.induction_on with | ih q =>
      change lin (AdjoinRoot.mk _ (p * q)) = lin (AdjoinRoot.mk _ p) * lin (AdjoinRoot.mk _ q)
      have hmk : ∀ r : k[X], lin (AdjoinRoot.mk _ r) = evalToNablaLinear k r := fun r ↦
        Submodule.liftQ_apply _ _ _
      rw [hmk (p * q), hmk p, hmk q]
      simp only [evalToNablaLinear, LinearMap.coe_mk, AddHom.coe_mk, Polynomial.eval_mul,
        add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
        basis_pairOneV_mul_basis_pairOneV, basis_pairOneV_mul_basis_pairOneU,
        basis_pairOneU_mul_basis_pairOneV, basis_pairOneU_mul_basis_pairOneU]
      ext r
      rcases eq_pairOneU_or_pairOneV r with rfl | rfl <;>
        simp [pairOneU_ne_pairOneV, pairOneU_ne_pairOneV.symm] <;> ring }

private lemma ofAdjoinRootHom_mk (k : Type*) [CommRing k] (p : k[X]) :
    ofAdjoinRootHom k (AdjoinRoot.mk _ p) =
      p.eval 0 • basis pairOneV + (p.eval 1 - p.eval 0) • basis pairOneU :=
  Submodule.liftQ_apply _ (evalToNablaLinear k) p (h := ker_evalToNablaLinear k)

theorem toAdjoinRootHom_ofAdjoinRootHom (k : Type*) [CommRing k]
    (y : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X : k[X])) :
    toAdjoinRootHom k (ofAdjoinRootHom k y) = y := by
  induction y using AdjoinRoot.induction_on with | ih p =>
  rw [ofAdjoinRootHom_mk]
  change (p.eval 0 • basis (k := k) pairOneV +
        (p.eval 1 - p.eval 0) • basis (k := k) pairOneU).coeff pairOneU •
      AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.X : k[X]) +
    (p.eval 0 • basis (k := k) pairOneV +
        (p.eval 1 - p.eval 0) • basis (k := k) pairOneU).coeff pairOneV •
      (1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X : k[X])) = AdjoinRoot.mk _ p
  simp only [coeff_add, coeff_smul, coeff_basis, pairOneU_ne_pairOneV, pairOneU_ne_pairOneV.symm,
    ↓reduceIte, smul_eq_mul, mul_one, mul_zero, zero_add, add_zero]
  have hmk :
      (p.eval 1 - p.eval 0) • AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.X : k[X]) +
        p.eval 0 • (1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X : k[X])) =
      AdjoinRoot.mk _ (Polynomial.C (p.eval 0) +
        Polynomial.C (p.eval 1 - p.eval 0) * Polynomial.X) := by
    rw [Algebra.smul_def, Algebra.smul_def, AdjoinRoot.algebraMap_eq, mul_one]
    simp only [AdjoinRoot.root]
    rw [add_comm]
    rfl
  rw [hmk, AdjoinRoot.mk_eq_mk]
  let g : k[X] := Polynomial.C (p.eval 0) + Polynomial.C (p.eval 1 - p.eval 0) * Polynomial.X - p
  have hg0 : g.IsRoot 0 := by simp [g]
  obtain ⟨h, hh⟩ := Polynomial.dvd_iff_isRoot.mpr hg0
  rw [Polynomial.C_0, sub_zero] at hh
  have hh1 : h.IsRoot 1 := by
    have hg1 : g.IsRoot 1 := by simp [g]
    rwa [hh, Polynomial.IsRoot, Polynomial.eval_mul, Polynomial.eval_X, one_mul] at hg1
  obtain ⟨q, hq⟩ := Polynomial.dvd_iff_isRoot.mpr hh1
  exact ⟨q, by change g = _; rw [hh, hq, map_one]; ring⟩

theorem ofAdjoinRootHom_toAdjoinRootHom (k : Type*) [CommRing k] (x : AbstractNabla k 1) :
    ofAdjoinRootHom k (toAdjoinRootHom k x) = x := by
  have hx := eq_coeff_pairOne x
  have h1 : ofAdjoinRootHom k (1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X : k[X])) =
      basis pairOneV := by
    change ofAdjoinRootHom k (AdjoinRoot.mk _ 1) = basis pairOneV
    rw [ofAdjoinRootHom_mk]; simp
  have hX : ofAdjoinRootHom k (AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.X : k[X])) =
      basis pairOneU := by
    change ofAdjoinRootHom k (AdjoinRoot.mk _ Polynomial.X) = basis pairOneU
    rw [ofAdjoinRootHom_mk]; simp
  change ofAdjoinRootHom k
      (x.coeff pairOneU • AdjoinRoot.root (Polynomial.X ^ 2 - Polynomial.X : k[X]) +
        x.coeff pairOneV • (1 : AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X : k[X]))) = x
  rw [map_add, map_smul, map_smul, hX, h1]
  exact hx.symm

/-- Ring isomorphism `AbstractNabla k 1 ≃+* k[X]/(X^2 - X)`. -/
noncomputable def equivAdjoinRootRing (k : Type*) [CommRing k] :
    AbstractNabla k 1 ≃+* AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X : k[X]) where
  toFun := toAdjoinRootHom k
  invFun := ofAdjoinRootHom k
  left_inv := ofAdjoinRootHom_toAdjoinRootHom k
  right_inv := toAdjoinRootHom_ofAdjoinRootHom k
  map_mul' := (toAdjoinRootHom k).map_mul
  map_add' := (toAdjoinRootHom k).map_add

/-- `k`-linear isomorphism `AbstractNabla k 1 ≃ₗ[k] k[X]/(X^2 - X)`. -/
noncomputable def equivAdjoinRootLinear (k : Type*) [CommRing k] :
    AbstractNabla k 1 ≃ₗ[k] AdjoinRoot (Polynomial.X ^ 2 - Polynomial.X : k[X]) where
  toFun := toAdjoinRootHom k
  invFun := ofAdjoinRootHom k
  left_inv := ofAdjoinRootHom_toAdjoinRootHom k
  right_inv := toAdjoinRootHom_ofAdjoinRootHom k
  map_add' := (toAdjoinRootHom k).map_add
  map_smul' := (toAdjoinRootHom k).map_smul

end NOne

section NTwo

/-- Basis index `u = Δ_{∅,∅}` for `n = 2`. -/
def pairTwoU : NablaPair 2 := ⟨∅, ∅, rfl⟩

/-- Basis index `v_{i,j} = Δ_{{i},{j}}` for `n = 2`. -/
def pairTwoV (i j : Fin 2) : NablaPair 2 := ⟨{i}, {j}, by simp⟩

/-- Basis index `w = Δ_{[2],[2]}` for `n = 2`. -/
def pairTwoW : NablaPair 2 := ⟨Finset.univ, Finset.univ, rfl⟩

theorem card_nablaPair_two : Fintype.card (NablaPair 2) = 6 := by
  rw [card_nablaPair]; decide

theorem eq_pairTwo (p : NablaPair 2) :
    p = pairTwoU ∨ (∃ i j : Fin 2, p = pairTwoV i j) ∨ p = pairTwoW := by
  rcases p with ⟨L, R, hLR⟩
  have hcard : L.card ≤ 2 := by simpa using Finset.card_le_univ L
  have hle : L.card = 0 ∨ L.card = 1 ∨ L.card = 2 := by omega
  rcases hle with hc | hc | hc
  · left
    have hL : L = ∅ := Finset.card_eq_zero.mp hc
    have hR : R = ∅ := Finset.card_eq_zero.mp (hLR.trans hc)
    subst hL hR; rfl
  · right; left
    obtain ⟨i, hi⟩ := Finset.card_eq_one.mp hc
    obtain ⟨j, hj⟩ := Finset.card_eq_one.mp (hLR.trans hc)
    exact ⟨i, j, by subst hi hj; rfl⟩
  · right; right
    have hL : L = Finset.univ := Finset.eq_univ_of_card L (by simpa using hc)
    have hR : R = Finset.univ := Finset.eq_univ_of_card R (by simpa using hLR.trans hc)
    subst hL hR; rfl

private lemma fin_two_cases (i : Fin 2) : i = 0 ∨ i = 1 := by fin_cases i <;> simp

private lemma pairTwo_disjoint_UV (i j : Fin 2) : pairTwoU ≠ pairTwoV i j := fun h ↦
  absurd (congrArg (fun p ↦ p.left.card) h) (by simp [pairTwoU, pairTwoV])

private lemma pairTwo_disjoint_UW : pairTwoU ≠ pairTwoW := fun h ↦
  absurd (congrArg (fun p ↦ p.left.card) h) (by simp [pairTwoU, pairTwoW])

private lemma pairTwo_disjoint_VW (i j : Fin 2) : pairTwoV i j ≠ pairTwoW := fun h ↦
  absurd (congrArg (fun p ↦ p.left.card) h) (by simp [pairTwoV, pairTwoW])

private lemma pairTwoV_inj {i₁ j₁ i₂ j₂ : Fin 2} (h : pairTwoV i₁ j₁ = pairTwoV i₂ j₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hl := congrArg NablaPair.left h
  have hr := congrArg NablaPair.right h
  simp only [pairTwoV, Finset.singleton_inj] at hl hr
  exact ⟨hl, hr⟩

private lemma pairTwoV_eq_iff {i₁ j₁ i₂ j₂ : Fin 2} :
    pairTwoV i₁ j₁ = pairTwoV i₂ j₂ ↔ i₁ = i₂ ∧ j₁ = j₂ :=
  ⟨pairTwoV_inj, fun ⟨h1, h2⟩ ↦ by subst h1 h2; rfl⟩

private lemma basis_pairTwo_mul_eq_two_smul_U {k : Type*} [Ring k] (a b : NablaPair 2)
    (hU : mulCoeff 2 a b pairTwoU = 2)
    (hV : ∀ i j : Fin 2, mulCoeff 2 a b (pairTwoV i j) = 0)
    (hW : mulCoeff 2 a b pairTwoW = 0) :
    basis (k := k) a * basis b = (2 : k) • basis pairTwoU := by
  ext p
  rw [coeff_basis_mul_basis, coeff_smul, coeff_basis, smul_eq_mul]
  rcases eq_pairTwo p with rfl | ⟨i, j, rfl⟩ | rfl
  · simp [hU]
  · simp [pairTwo_disjoint_UV i j, hV i j]
  · simp [pairTwo_disjoint_UW, hW]

@[simp]
theorem basis_pairTwoU_mul_U {k : Type*} [Ring k] :
    basis (k := k) pairTwoU * basis pairTwoU = (2 : k) • basis pairTwoU :=
  basis_pairTwo_mul_eq_two_smul_U pairTwoU pairTwoU (by decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide) (by decide)

@[simp]
theorem basis_pairTwoU_mul_W {k : Type*} [Ring k] :
    basis (k := k) pairTwoU * basis pairTwoW = (2 : k) • basis pairTwoU :=
  basis_pairTwo_mul_eq_two_smul_U pairTwoU pairTwoW (by decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide) (by decide)

@[simp]
theorem basis_pairTwoW_mul_U {k : Type*} [Ring k] :
    basis (k := k) pairTwoW * basis pairTwoU = (2 : k) • basis pairTwoU :=
  basis_pairTwo_mul_eq_two_smul_U pairTwoW pairTwoU (by decide)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> decide) (by decide)

@[simp]
theorem basis_pairTwoU_mul_V {k : Type*} [Ring k] (i j : Fin 2) :
    basis (k := k) pairTwoU * basis (pairTwoV i j) = basis pairTwoU := by
  ext p
  rw [coeff_basis_mul_basis, coeff_basis]
  rcases eq_pairTwo p with rfl | ⟨a, b, rfl⟩ | rfl
  · have hm : mulCoeff 2 pairTwoU (pairTwoV i j) pairTwoU = 1 := by
      fin_cases i <;> fin_cases j <;> decide
    simp [hm]
  · have hm : mulCoeff 2 pairTwoU (pairTwoV i j) (pairTwoV a b) = 0 := by
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> decide
    simp [pairTwo_disjoint_UV a b, hm]
  · have hm : mulCoeff 2 pairTwoU (pairTwoV i j) pairTwoW = 0 := by
      fin_cases i <;> fin_cases j <;> decide
    simp [pairTwo_disjoint_UW, hm]

@[simp]
theorem basis_pairTwoV_mul_U {k : Type*} [Ring k] (i j : Fin 2) :
    basis (k := k) (pairTwoV i j) * basis pairTwoU = basis pairTwoU := by
  ext p
  rw [coeff_basis_mul_basis, coeff_basis]
  rcases eq_pairTwo p with rfl | ⟨a, b, rfl⟩ | rfl
  · have hm : mulCoeff 2 (pairTwoV i j) pairTwoU pairTwoU = 1 := by
      fin_cases i <;> fin_cases j <;> decide
    simp [hm]
  · have hm : mulCoeff 2 (pairTwoV i j) pairTwoU (pairTwoV a b) = 0 := by
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> decide
    simp [pairTwo_disjoint_UV a b, hm]
  · have hm : mulCoeff 2 (pairTwoV i j) pairTwoU pairTwoW = 0 := by
      fin_cases i <;> fin_cases j <;> decide
    simp [pairTwo_disjoint_UW, hm]

theorem basis_pairTwoV_mul_V_of_ne {k : Type*} [Ring k] {d c b a : Fin 2} (hbc : b ≠ c) :
    basis (k := k) (pairTwoV d c) * basis (pairTwoV b a) =
      basis pairTwoU - basis (pairTwoV d a) := by
  ext p
  rw [coeff_basis_mul_basis, coeff_sub, coeff_basis, coeff_basis]
  rcases eq_pairTwo p with rfl | ⟨i, j, rfl⟩ | rfl
  · have hm : mulCoeff 2 (pairTwoV d c) (pairTwoV b a) pairTwoU = 1 := by
      fin_cases d <;> fin_cases c <;> fin_cases b <;> fin_cases a <;>
        first | exact absurd rfl hbc | decide
    simp [(pairTwo_disjoint_UV d a).symm, hm]
  · by_cases hEq : pairTwoV d a = pairTwoV i j
    · rcases pairTwoV_inj hEq with ⟨rfl, rfl⟩
      have hm : mulCoeff 2 (pairTwoV d c) (pairTwoV b a) (pairTwoV d a) = -1 := by
        fin_cases d <;> fin_cases c <;> fin_cases b <;> fin_cases a <;>
          first | exact absurd rfl hbc | decide
      simp [pairTwo_disjoint_UV d a, hm]
    · have hm : mulCoeff 2 (pairTwoV d c) (pairTwoV b a) (pairTwoV i j) = 0 := by
        fin_cases d <;> fin_cases c <;> fin_cases b <;>
          fin_cases a <;> fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hbc | exact absurd rfl hEq | decide
      simp [pairTwo_disjoint_UV i j, hEq, hm]
  · have hm : mulCoeff 2 (pairTwoV d c) (pairTwoV b a) pairTwoW = 0 := by
      fin_cases d <;> fin_cases c <;> fin_cases b <;> fin_cases a <;> decide
    simp [pairTwo_disjoint_UW, pairTwo_disjoint_VW d a, hm]

theorem basis_pairTwoV_mul_V_of_eq {k : Type*} [Ring k] (d b a : Fin 2) :
    basis (k := k) (pairTwoV d b) * basis (pairTwoV b a) = basis (pairTwoV d a) := by
  ext p
  rw [coeff_basis_mul_basis, coeff_basis]
  rcases eq_pairTwo p with rfl | ⟨i, j, rfl⟩ | rfl
  · have hm : mulCoeff 2 (pairTwoV d b) (pairTwoV b a) pairTwoU = 0 := by
      fin_cases d <;> fin_cases b <;> fin_cases a <;> decide
    simp [(pairTwo_disjoint_UV d a).symm, hm]
  · by_cases hEq : pairTwoV d a = pairTwoV i j
    · rcases pairTwoV_inj hEq with ⟨rfl, rfl⟩
      have hm : mulCoeff 2 (pairTwoV d b) (pairTwoV b a) (pairTwoV d a) = 1 := by
        fin_cases d <;> fin_cases b <;> fin_cases a <;> decide
      simp [hm]
    · have hm : mulCoeff 2 (pairTwoV d b) (pairTwoV b a) (pairTwoV i j) = 0 := by
        fin_cases d <;> fin_cases b <;> fin_cases a <;> fin_cases i <;> fin_cases j <;>
          first | exact absurd rfl hEq | decide
      simp [hEq, hm]
  · have hm : mulCoeff 2 (pairTwoV d b) (pairTwoV b a) pairTwoW = 0 := by
      fin_cases d <;> fin_cases b <;> fin_cases a <;> decide
    simp [pairTwo_disjoint_VW d a, hm]

@[simp]
theorem basis_pairTwoV_mul_W {k : Type*} [Ring k] (i j : Fin 2) :
    basis (k := k) (pairTwoV i j) * basis pairTwoW =
      basis (pairTwoV i 0) + basis (pairTwoV i 1) := by
  ext p
  rw [coeff_basis_mul_basis, coeff_add, coeff_basis, coeff_basis]
  rcases eq_pairTwo p with rfl | ⟨a, b, rfl⟩ | rfl
  · have hm : mulCoeff 2 (pairTwoV i j) pairTwoW pairTwoU = 0 := by
      fin_cases i <;> fin_cases j <;> decide
    simp [(pairTwo_disjoint_UV i 0).symm, (pairTwo_disjoint_UV i 1).symm, hm]
  · have hm : mulCoeff 2 (pairTwoV i j) pairTwoW (pairTwoV a b) =
        (if i = a ∧ 0 = b then (1 : ℤ) else 0) + (if i = a ∧ 1 = b then 1 else 0) := by
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> decide
    rw [hm]
    simp only [pairTwoV_eq_iff, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero]
  · have hm : mulCoeff 2 (pairTwoV i j) pairTwoW pairTwoW = 0 := by
      fin_cases i <;> fin_cases j <;> decide
    simp [pairTwo_disjoint_VW i 0, pairTwo_disjoint_VW i 1, hm]

@[simp]
theorem basis_pairTwoW_mul_V {k : Type*} [Ring k] (i j : Fin 2) :
    basis (k := k) pairTwoW * basis (pairTwoV i j) =
      basis (pairTwoV 0 j) + basis (pairTwoV 1 j) := by
  ext p
  rw [coeff_basis_mul_basis, coeff_add, coeff_basis, coeff_basis]
  rcases eq_pairTwo p with rfl | ⟨a, b, rfl⟩ | rfl
  · have hm : mulCoeff 2 pairTwoW (pairTwoV i j) pairTwoU = 0 := by
      fin_cases i <;> fin_cases j <;> decide
    simp [(pairTwo_disjoint_UV 0 j).symm, (pairTwo_disjoint_UV 1 j).symm, hm]
  · have hm : mulCoeff 2 pairTwoW (pairTwoV i j) (pairTwoV a b) =
        (if 0 = a ∧ j = b then (1 : ℤ) else 0) + (if 1 = a ∧ j = b then 1 else 0) := by
      fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;> decide
    rw [hm]
    simp only [pairTwoV_eq_iff, Int.cast_add, Int.cast_ite, Int.cast_one, Int.cast_zero]
  · have hm : mulCoeff 2 pairTwoW (pairTwoV i j) pairTwoW = 0 := by
      fin_cases i <;> fin_cases j <;> decide
    simp [pairTwo_disjoint_VW 0 j, pairTwo_disjoint_VW 1 j, hm]

@[simp]
theorem basis_pairTwoW_mul_W {k : Type*} [Ring k] :
    basis (k := k) pairTwoW * basis pairTwoW = (2 : k) • basis pairTwoW := by
  ext p
  rw [coeff_basis_mul_basis, coeff_smul, coeff_basis, smul_eq_mul]
  rcases eq_pairTwo p with rfl | ⟨i, j, rfl⟩ | rfl
  · have hm : mulCoeff 2 pairTwoW pairTwoW pairTwoU = 0 := by decide
    simp [pairTwo_disjoint_UW.symm, hm]
  · have hm : mulCoeff 2 pairTwoW pairTwoW (pairTwoV i j) = 0 := by
      fin_cases i <;> fin_cases j <;> decide
    simp [(pairTwo_disjoint_VW i j).symm, hm]
  · have hm : mulCoeff 2 pairTwoW pairTwoW pairTwoW = 2 := by decide
    simp [hm]

/-- The element `(1/4) * (v₀₀ + v₁₁ - v₀₁ - v₁₀ + 2w)` of `AbstractNabla k 2` (defined using
`Ring.inverse (2 : k)`), which is the unity whenever `IsUnit (2 : k)`. -/
noncomputable def unityTwo (k : Type*) [CommRing k] : AbstractNabla k 2 :=
  (Ring.inverse (2 : k)) ^ 2 •
    (basis (pairTwoV 0 0) + basis (pairTwoV 1 1) -
      basis (pairTwoV 0 1) - basis (pairTwoV 1 0) + (2 : k) • basis pairTwoW)

private lemma four_mul_inverse_two_sq {k : Type*} [CommRing k] (h2 : IsUnit (2 : k)) :
    (4 : k) * (Ring.inverse (2 : k)) ^ 2 = 1 := by
  have hcancel : (2 : k) * Ring.inverse (2 : k) = 1 := Ring.mul_inverse_cancel 2 h2
  calc
    (4 : k) * (Ring.inverse (2 : k)) ^ 2 = ((2 : k) * Ring.inverse (2 : k)) ^ 2 := by ring
    _ = 1 ^ 2 := by rw [hcancel]
    _ = 1 := one_pow 2

private lemma unityTwo_mul_basis {k : Type*} [CommRing k] (h2 : IsUnit (2 : k)) (p : NablaPair 2) :
    unityTwo k * basis p = basis p := by
  have h4 := four_mul_inverse_two_sq h2
  have hS :
      (basis (k := k) (pairTwoV 0 0) + basis (pairTwoV 1 1) -
        basis (pairTwoV 0 1) - basis (pairTwoV 1 0) + (2 : k) • basis pairTwoW) * basis p =
      (4 : k) • basis p := by
    rcases eq_pairTwo p with rfl | ⟨i, j, rfl⟩ | rfl
    · simp only [sub_mul, add_mul, smul_mul_assoc, basis_pairTwoV_mul_U, basis_pairTwoW_mul_U]
      module
    · rcases fin_two_cases i with rfl | rfl
      · simp only [sub_mul, add_mul, smul_mul_assoc, basis_pairTwoW_mul_V, smul_add]
        rw [basis_pairTwoV_mul_V_of_eq 0 0 j,
          basis_pairTwoV_mul_V_of_ne (show (0 : Fin 2) ≠ 1 by decide),
          basis_pairTwoV_mul_V_of_ne (show (0 : Fin 2) ≠ 1 by decide),
          basis_pairTwoV_mul_V_of_eq 1 0 j]
        module
      · simp only [sub_mul, add_mul, smul_mul_assoc, basis_pairTwoW_mul_V, smul_add]
        rw [basis_pairTwoV_mul_V_of_ne (show (1 : Fin 2) ≠ 0 by decide),
          basis_pairTwoV_mul_V_of_eq 1 1 j,
          basis_pairTwoV_mul_V_of_eq 0 1 j,
          basis_pairTwoV_mul_V_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
        module
    · simp only [sub_mul, add_mul, smul_mul_assoc, basis_pairTwoV_mul_W, basis_pairTwoW_mul_W]
      module
  rw [unityTwo, smul_mul_assoc, hS, smul_smul, mul_comm _ (4 : k), h4, one_smul]

private lemma basis_mul_unityTwo {k : Type*} [CommRing k] (h2 : IsUnit (2 : k)) (p : NablaPair 2) :
    basis p * unityTwo k = basis p := by
  have h4 := four_mul_inverse_two_sq h2
  have hS :
      basis (k := k) p * (basis (pairTwoV 0 0) + basis (pairTwoV 1 1) -
        basis (pairTwoV 0 1) - basis (pairTwoV 1 0) + (2 : k) • basis pairTwoW) =
      (4 : k) • basis p := by
    rcases eq_pairTwo p with rfl | ⟨i, j, rfl⟩ | rfl
    · simp only [mul_sub, mul_add, mul_smul_comm, basis_pairTwoU_mul_V, basis_pairTwoU_mul_W]
      module
    · rcases fin_two_cases j with rfl | rfl
      · simp only [mul_sub, mul_add, mul_smul_comm, basis_pairTwoV_mul_W, smul_add]
        rw [basis_pairTwoV_mul_V_of_eq i 0 0,
          basis_pairTwoV_mul_V_of_ne (show (1 : Fin 2) ≠ 0 by decide),
          basis_pairTwoV_mul_V_of_eq i 0 1,
          basis_pairTwoV_mul_V_of_ne (show (1 : Fin 2) ≠ 0 by decide)]
        module
      · simp only [mul_sub, mul_add, mul_smul_comm, basis_pairTwoV_mul_W, smul_add]
        rw [basis_pairTwoV_mul_V_of_ne (show (0 : Fin 2) ≠ 1 by decide),
          basis_pairTwoV_mul_V_of_eq i 1 1,
          basis_pairTwoV_mul_V_of_ne (show (0 : Fin 2) ≠ 1 by decide),
          basis_pairTwoV_mul_V_of_eq i 1 0]
        module
    · simp only [mul_sub, mul_add, mul_smul_comm, basis_pairTwoW_mul_V, basis_pairTwoW_mul_W]
      module
  rw [unityTwo, mul_smul_comm, hS, smul_smul, mul_comm _ (4 : k), h4, one_smul]

theorem unityTwo_mul {k : Type*} [CommRing k] (h2 : IsUnit (2 : k)) (x : AbstractNabla k 2) :
    unityTwo k * x = x := by
  calc
    unityTwo k * x = unityTwo k * ∑ p : NablaPair 2, x.coeff p • basis p :=
      congrArg (unityTwo k * ·) (eq_sum_coeff_smul_basis x)
    _ = ∑ p : NablaPair 2, x.coeff p • (unityTwo k * basis p) := by
      simp_rw [Finset.mul_sum, mul_smul_comm]
    _ = ∑ p : NablaPair 2, x.coeff p • basis p :=
      Finset.sum_congr rfl fun p _ ↦ by rw [unityTwo_mul_basis h2 p]
    _ = x := (eq_sum_coeff_smul_basis x).symm

theorem mul_unityTwo {k : Type*} [CommRing k] (h2 : IsUnit (2 : k)) (x : AbstractNabla k 2) :
    x * unityTwo k = x := by
  calc
    x * unityTwo k = (∑ p : NablaPair 2, x.coeff p • basis p) * unityTwo k :=
      congrArg (· * unityTwo k) (eq_sum_coeff_smul_basis x)
    _ = ∑ p : NablaPair 2, x.coeff p • (basis p * unityTwo k) := by
      simp_rw [Finset.sum_mul, smul_mul_assoc]
    _ = ∑ p : NablaPair 2, x.coeff p • basis p :=
      Finset.sum_congr rfl fun p _ ↦ by rw [basis_mul_unityTwo h2 p]
    _ = x := (eq_sum_coeff_smul_basis x).symm

/-- Example `exa.Nabla-alg.n=2`: `AbstractNabla k 2` has a two-sided unity iff `IsUnit (2 : k)`. -/
theorem exists_unity_abstractNabla_two_iff (k : Type*) [CommRing k] :
    (∃ e : AbstractNabla k 2, ∀ x, e * x = x ∧ x * e = x) ↔ IsUnit (2 : k) := by
  constructor
  · rintro ⟨e, he⟩
    have hcoeff := congrArg (fun x : AbstractNabla k 2 ↦ x.coeff pairTwoW) (he (basis pairTwoW)).1
    rw [coeff_mul, coeff_basis, ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn)] at hcoeff
    have hinner :
        ∀ p₁ : NablaPair 2,
          (∑ p₂ : NablaPair 2,
            (mulCoeff 2 p₁ p₂ pairTwoW : k) * e.coeff p₁ * (basis (k := k) pairTwoW).coeff p₂) =
          (mulCoeff 2 p₁ pairTwoW pairTwoW : k) * e.coeff p₁ := fun p₁ ↦ by
      rw [Finset.sum_eq_single pairTwoW]
      · simp
      · intro p₂ _ hp₂; simp [hp₂.symm]
      · intro hnot; exact absurd (Finset.mem_univ pairTwoW) hnot
    rw [Finset.sum_congr rfl fun p₁ _ ↦ hinner p₁] at hcoeff
    have houter :
        (∑ p₁ : NablaPair 2, (mulCoeff 2 p₁ pairTwoW pairTwoW : k) * e.coeff p₁) =
          (2 : k) * e.coeff pairTwoW := by
      rw [Finset.sum_eq_single pairTwoW]
      · rw [mulCoeff_def, ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨le_rfl, le_rfl⟩ hn)]
        simp [pairTwoW, omegaBC_def]
      · intro p₁ _ hp₁
        have hnot : ¬(pairTwoW.left ⊆ p₁.left ∧ pairTwoW.right ⊆ pairTwoW.right) := by
          rintro ⟨hsub, _⟩
          have hL : p₁.left = Finset.univ :=
            Finset.eq_univ_iff_forall.mpr fun x ↦ hsub (Finset.mem_univ x)
          have hR : p₁.right = Finset.univ :=
            Finset.eq_univ_of_card p₁.right (by rw [p₁.card_eq, hL, Finset.card_univ])
          exact hp₁ (NablaPair.ext hL hR)
        rw [mulCoeff_def, ite_eq_right_iff.mpr (fun hp ↦ absurd hp hnot), Int.cast_zero, zero_mul]
      · intro hnot; exact absurd (Finset.mem_univ pairTwoW) hnot
    rw [houter] at hcoeff
    exact IsUnit.of_mul_eq_one (e.coeff pairTwoW) hcoeff
  · intro h2
    exact ⟨unityTwo k, fun x ↦ ⟨unityTwo_mul h2 x, mul_unityTwo h2 x⟩⟩

end NTwo

section NThree

theorem card_nablaPair_three : Fintype.card (NablaPair 3) = 20 := by
  rw [card_nablaPair]; decide

/-- If `6` is a unit in a commutative ring `k`, then `2`, `3`, `12`, `18`, `36` are units. -/
theorem isUnit_two_three_of_six {k : Type*} [CommRing k] (h6 : IsUnit (6 : k)) :
    IsUnit (2 : k) ∧ IsUnit (3 : k) ∧ IsUnit (12 : k) ∧ IsUnit (18 : k) ∧ IsUnit (36 : k) := by
  have h23 : IsUnit ((2 : k) * 3) := by
    have : (2 : k) * 3 = 6 := by norm_num
    rwa [this]
  have h2 : IsUnit (2 : k) := isUnit_of_mul_isUnit_left h23
  have h3 : IsUnit (3 : k) := isUnit_of_mul_isUnit_right h23
  have h12 : IsUnit (12 : k) := by
    have : (12 : k) = 2 * 6 := by norm_num
    rw [this]; exact h2.mul h6
  have h18 : IsUnit (18 : k) := by
    have : (18 : k) = 3 * 6 := by norm_num
    rw [this]; exact h3.mul h6
  have h36 : IsUnit (36 : k) := by
    have : (36 : k) = 6 * 6 := by norm_num
    rw [this]; exact h6.mul h6
  exact ⟨h2, h3, h12, h18, h36⟩

/-- Explicit unity of `AbstractNabla k 3` when `IsUnit (6 : k)` (`3! = 6` invertible). -/
noncomputable def unityThree (k : Type*) [CommRing k] : AbstractNabla k 3 :=
  Ring.inverse (18 : k) • (∑ i : Fin 3, basis ⟨{i}, {i}, rfl⟩) -
    Ring.inverse (36 : k) •
      (∑ i : Fin 3, ∑ j : Fin 3, if i ≠ j then basis ⟨{i}, {j}, by simp⟩ else 0) +
    Ring.inverse (6 : k) •
      (∑ i : Fin 3, ∑ j : Fin 3, if i < j then basis ⟨{i, j}, {i, j}, rfl⟩ else 0) -
    Ring.inverse (12 : k) • (∑ i : Fin 3, ∑ j : Fin 3, ∑ k' : Fin 3,
      if hij : i ≠ j then
        if hjk : j ≠ k' then
          if hki : k' ≠ i then basis ⟨{i, j}, {i, k'}, by simp [hij, hki.symm]⟩ else 0
        else 0
      else 0) +
    Ring.inverse (6 : k) • basis ⟨Finset.univ, Finset.univ, rfl⟩

private def toMask (s : Finset (Fin 3)) : Fin 3 → Bool := fun i ↦ decide (i ∈ s)

private lemma toMask_inj : Function.Injective toMask := fun s t h ↦ by
  ext i
  exact decide_eq_decide.mp (congrFun h i)

private def maskInter (B A : Fin 3 → Bool) : Fin 3 → Bool := fun i ↦ B i && A i
private def maskSdiff (B A : Fin 3 → Bool) : Fin 3 → Bool := fun i ↦ B i && !A i
private def maskUnion (B A : Fin 3 → Bool) : Fin 3 → Bool := fun i ↦ B i || A i
private def maskSubset (B A : Fin 3 → Bool) : Bool :=
  (!B 0 || A 0) && (!B 1 || A 1) && (!B 2 || A 2)
private def maskCard (B : Fin 3 → Bool) : ℕ :=
  (if B 0 then 1 else 0) + (if B 1 then 1 else 0) + (if B 2 then 1 else 0)

private def omegaMask (B C : Fin 3 → Bool) : ℕ :=
  Nat.factorial (maskCard (maskInter B C)) *
    Nat.factorial (maskCard (maskSdiff B C)) *
    Nat.factorial (maskCard (maskSdiff C B)) *
    Nat.factorial (3 - maskCard (maskUnion B C))

private def mulCoeffMask (D C B A U V : Fin 3 → Bool) : ℤ :=
  if maskSubset U D && maskSubset V A && (maskCard U == maskCard V) then
    (omegaMask B C : ℤ) *
      ((Int.negOnePow ((maskCard U : ℤ) - (maskCard (maskInter B C) : ℤ)) : ℤ) *
        (Nat.choose (maskCard U) (maskCard (maskInter B C)) : ℤ))
  else 0

private def unityThreeMaskCoeff (B A : Fin 3 → Bool) : ℤ :=
  if maskCard B ≠ maskCard A then 0
  else if maskCard B = 1 then if B = A then 2 else -1
  else if maskCard B = 2 then if B = A then 6 else -3
  else if maskCard B = 3 then 6
  else 0

private def unityThreeSumMask (B A : Fin 3 → Bool) : ℤ :=
  let s1 := ∑ i : Fin 3,
    if B = (fun x ↦ x == i) ∧ A = (fun x ↦ x == i) then (1 : ℤ) else 0
  let s2 := ∑ i : Fin 3, ∑ j : Fin 3,
    if i ≠ j then if B = (fun x ↦ x == i) ∧ A = (fun x ↦ x == j) then (1 : ℤ) else 0 else 0
  let s3 := ∑ i : Fin 3, ∑ j : Fin 3,
    if i < j then
      if B = (fun x ↦ (x == i) || (x == j)) ∧ A = (fun x ↦ (x == i) || (x == j)) then (1 : ℤ)
      else 0
    else 0
  let s4 := ∑ i : Fin 3, ∑ j : Fin 3, ∑ k' : Fin 3,
    if i ≠ j then
      if j ≠ k' then
        if k' ≠ i then
          if B = (fun x ↦ (x == i) || (x == j)) ∧ A = (fun x ↦ (x == i) || (x == k')) then
            (1 : ℤ)
          else 0
        else 0
      else 0
    else 0
  let s5 := if B = (fun _ ↦ true) ∧ A = (fun _ ↦ true) then (1 : ℤ) else 0
  2 * s1 - s2 + 6 * s3 - 3 * s4 + 6 * s5

private def fin3Bools : List (Fin 3 → Bool) :=
  [fun _ ↦ false, fun i ↦ i == 0, fun i ↦ i == 1, fun i ↦ i == 2,
   fun i ↦ i != 2, fun i ↦ i != 1, fun i ↦ i != 0, fun _ ↦ true]

private def checkUnityThreeSumEq : Bool :=
  fin3Bools.all fun B ↦ fin3Bools.all fun A ↦ unityThreeSumMask B A == unityThreeMaskCoeff B A

private def checkUnityThreeMask : Bool :=
  fin3Bools.all fun B ↦
    fin3Bools.all fun A ↦
      if maskCard B == maskCard A then
        fin3Bools.all fun U ↦
          fin3Bools.all fun V ↦
            if maskCard U == maskCard V then
              let lhs := (fin3Bools.map fun D ↦
                (fin3Bools.map fun C ↦
                  unityThreeMaskCoeff D C * mulCoeffMask D C B A U V).sum).sum
              let rhs := (fin3Bools.map fun D ↦
                (fin3Bools.map fun C ↦
                  mulCoeffMask B A D C U V * unityThreeMaskCoeff D C).sum).sum
              let target : ℤ := if (U == B) && (V == A) then 36 else 0
              (lhs == target) && (rhs == target)
            else true
      else true

private lemma checkUnityThreeSumEq_eq_true : checkUnityThreeSumEq = true := by decide
private lemma checkUnityThreeMask_eq_true : checkUnityThreeMask = true := by decide
private lemma fin3Bools_nodup : fin3Bools.Nodup := by decide

private lemma mem_fin3Bools (f : Fin 3 → Bool) : f ∈ fin3Bools := by
  have h : (fin3Bools.contains f) = true := by
    cases h0 : f 0 <;> cases h1 : f 1 <;> cases h2 : f 2
    all_goals
      have hf : f = (fun i : Fin 3 ↦ if i == 0 then f 0 else if i == 1 then f 1 else f 2) := by
        funext i; fin_cases i <;> rfl
      rw [hf, h0, h1, h2]
      decide
  exact List.mem_of_elem_eq_true h

private lemma maskCard_toMask (s : Finset (Fin 3)) : maskCard (toMask s) = s.card := by
  have h : s = Finset.univ.filter (· ∈ s) := by ext x; simp
  conv_rhs => rw [h, Finset.card_filter, Fin.sum_univ_three]
  simp [maskCard, toMask]

private lemma toMask_inter (s t : Finset (Fin 3)) :
    toMask (s ∩ t) = maskInter (toMask s) (toMask t) := by
  funext i; simp [toMask, maskInter, Bool.decide_and]

private lemma toMask_sdiff (s t : Finset (Fin 3)) :
    toMask (s \ t) = maskSdiff (toMask s) (toMask t) := by
  funext i; simp [toMask, maskSdiff]

private lemma toMask_union (s t : Finset (Fin 3)) :
    toMask (s ∪ t) = maskUnion (toMask s) (toMask t) := by
  funext i; simp [toMask, maskUnion, Bool.decide_or]

private lemma maskSubset_toMask (s t : Finset (Fin 3)) :
    maskSubset (toMask s) (toMask t) = decide (s ⊆ t) := by
  by_cases h : s ⊆ t
  · rw [decide_eq_true h]
    have h0 : (!toMask s 0 || toMask t 0) = true := by
      by_cases hs : (0 : Fin 3) ∈ s <;> simp [toMask, hs, (fun hx ↦ h hx)]
    have h1 : (!toMask s 1 || toMask t 1) = true := by
      by_cases hs : (1 : Fin 3) ∈ s <;> simp [toMask, hs, (fun hx ↦ h hx)]
    have h2 : (!toMask s 2 || toMask t 2) = true := by
      by_cases hs : (2 : Fin 3) ∈ s <;> simp [toMask, hs, (fun hx ↦ h hx)]
    simp [maskSubset, h0, h1, h2]
  · rw [decide_eq_false h]
    rw [Finset.not_subset] at h
    rcases h with ⟨i, his, hit⟩
    have hcases : i = 0 ∨ i = 1 ∨ i = 2 := by fin_cases i <;> simp
    rcases hcases with rfl | rfl | rfl <;> simp [maskSubset, toMask, his, hit]

private lemma mulCoeff_toMask (p₁ p₂ p : NablaPair 3) :
    mulCoeff 3 p₁ p₂ p =
      mulCoeffMask (toMask p₁.left) (toMask p₁.right) (toMask p₂.left) (toMask p₂.right)
        (toMask p.left) (toMask p.right) := by
  rw [mulCoeff_def, mulCoeffMask]
  have hcard : (maskCard (toMask p.left) == maskCard (toMask p.right)) = true := by
    simp [maskCard_toMask, p.card_eq]
  rw [maskSubset_toMask, maskSubset_toMask, hcard, Bool.and_true]
  have hcompl :
      (p₂.left ∪ p₁.right)ᶜ.card =
        3 - maskCard (maskUnion (toMask p₂.left) (toMask p₁.right)) := by
    rw [← toMask_union, maskCard_toMask, Finset.card_compl, Fintype.card_fin]
  have hom : omegaBC p₂.left p₁.right = omegaMask (toMask p₂.left) (toMask p₁.right) := by
    rw [omegaBC_def, omegaMask, ← toMask_inter, ← toMask_sdiff, ← toMask_sdiff,
      maskCard_toMask, maskCard_toMask, maskCard_toMask, hcompl]
  rw [← toMask_inter, maskCard_toMask, maskCard_toMask, hom]
  by_cases hsub : p.left ⊆ p₁.left ∧ p.right ⊆ p₂.right
  · simp [hsub]
  · simp [hsub]

private lemma toMask_singleton (i : Fin 3) : toMask ({i} : Finset (Fin 3)) = fun x ↦ x == i := by
  funext x; revert i x; decide

private lemma toMask_pair (i j : Fin 3) :
    toMask ({i, j} : Finset (Fin 3)) = fun x ↦ (x == i) || (x == j) := by
  funext x; revert i j x; decide

private lemma toMask_univ : toMask (Finset.univ : Finset (Fin 3)) = fun _ ↦ true := by
  funext x; simp [toMask]

private lemma pair_eq_iff_toMask (L R : Finset (Fin 3)) (h : R.card = L.card) (p : NablaPair 3) :
    ((⟨L, R, h⟩ : NablaPair 3) = p) ↔
      toMask p.left = toMask L ∧ toMask p.right = toMask R := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl⟩
  · rintro ⟨hl, hr⟩
    exact NablaPair.ext (toMask_inj hl).symm (toMask_inj hr).symm

private lemma unityThreeCoeff_mul_36 {k : Type*} [CommRing k] (h6 : IsUnit (6 : k))
    (p : NablaPair 3) :
    (36 : k) * (unityThree k).coeff p =
      (unityThreeMaskCoeff (toMask p.left) (toMask p.right) : k) := by
  obtain ⟨h2, h3, h12, h18, h36⟩ := isUnit_two_three_of_six h6
  have hi18 : (36 : k) * Ring.inverse 18 = 2 := by
    calc (36 : k) * Ring.inverse 18 = 2 * (18 * Ring.inverse 18) := by ring
      _ = 2 := by rw [Ring.mul_inverse_cancel 18 h18, mul_one]
  have hi36 : (36 : k) * Ring.inverse 36 = 1 := Ring.mul_inverse_cancel 36 h36
  have hi6 : (36 : k) * Ring.inverse 6 = 6 := by
    calc (36 : k) * Ring.inverse 6 = 6 * (6 * Ring.inverse 6) := by ring
      _ = 6 := by rw [Ring.mul_inverse_cancel 6 h6, mul_one]
  have hi12 : (36 : k) * Ring.inverse 12 = 3 := by
    calc (36 : k) * Ring.inverse 12 = 3 * (12 * Ring.inverse 12) := by ring
      _ = 3 := by rw [Ring.mul_inverse_cancel 12 h12, mul_one]
  have hsum : unityThreeSumMask (toMask p.left) (toMask p.right) =
      unityThreeMaskCoeff (toMask p.left) (toMask p.right) := by
    have h := checkUnityThreeSumEq_eq_true
    simp only [checkUnityThreeSumEq, List.all_eq_true, beq_iff_eq] at h
    exact h _ (mem_fin3Bools _) _ (mem_fin3Bools _)
  rw [← hsum]
  simp only [unityThree, coeff_add, coeff_sub, coeff_smul, coeff_sum, smul_eq_mul, mul_add, mul_sub,
    ← mul_assoc, hi18, hi36, hi6, hi12, one_mul]
  simp only [apply_ite (coeff · p), apply_dite (coeff · p), coeff_zero, coeff_basis,
    pair_eq_iff_toMask, toMask_singleton, toMask_pair, toMask_univ]
  simp only [unityThreeSumMask, Int.cast_add, Int.cast_sub, Int.cast_mul, Int.cast_sum,
    Int.cast_ofNat]
  refine congrArg₂ (· + ·) (congrArg₂ (· - ·)
    (congrArg₂ (· + ·) (congrArg₂ (· - ·) ?_ ?_) ?_) ?_) ?_
  · exact congrArg ((2 : k) * ·) (Finset.sum_congr rfl fun i _ ↦ by split_ifs <;> simp)
  · exact Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp
  · exact congrArg ((6 : k) * ·)
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by split_ifs <;> simp)
  · exact congrArg ((3 : k) * ·) (Finset.sum_congr rfl fun i _ ↦
      Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k' _ ↦ by split_ifs <;> simp)
  · exact congrArg ((6 : k) * ·) (by split_ifs <;> simp)

private lemma sum_nablaPair_eq_sum_fin3Bools (f : (Fin 3 → Bool) → (Fin 3 → Bool) → ℤ) :
    (∑ p : NablaPair 3, f (toMask p.left) (toMask p.right)) =
      (fin3Bools.map fun D ↦ (fin3Bools.map fun C ↦
        if maskCard D = maskCard C then f D C else 0).sum).sum := by
  let S : Finset ((Fin 3 → Bool) × (Fin 3 → Bool)) :=
    Finset.univ.filter fun dc ↦ maskCard dc.1 = maskCard dc.2
  have hbij :
      (∑ p : NablaPair 3, f (toMask p.left) (toMask p.right)) =
        ∑ dc ∈ S, f dc.1 dc.2 := by
    refine Finset.sum_bij (fun p _ ↦ (toMask p.left, toMask p.right)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
    · intro p _
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp [maskCard_toMask, p.card_eq]⟩
    · intro p q _ _ heq
      simp only [Prod.mk.injEq] at heq
      exact NablaPair.ext (toMask_inj heq.1) (toMask_inj heq.2)
    · rintro ⟨D, C⟩ hDC
      have hcard := (Finset.mem_filter.mp hDC).2
      let L : Finset (Fin 3) := Finset.univ.filter fun i ↦ D i = true
      let R : Finset (Fin 3) := Finset.univ.filter fun i ↦ C i = true
      have hDL : toMask L = D := by funext i; simp [toMask, L]
      have hCR : toMask R = C := by funext i; simp [toMask, R]
      have hLR : R.card = L.card := by
        rw [← maskCard_toMask R, ← maskCard_toMask L, hDL, hCR, hcard]
      exact ⟨⟨L, R, hLR⟩, Finset.mem_univ _, Prod.ext hDL hCR⟩
  rw [hbij]
  have hS :
      (∑ dc ∈ S, f dc.1 dc.2) =
        ∑ D : Fin 3 → Bool, ∑ C : Fin 3 → Bool, if maskCard D = maskCard C then f D C else 0 := by
    rw [← Finset.sum_product']
    simp only [Finset.univ_product_univ, S, Finset.sum_filter]
  rw [hS]
  have hlist : ∀ g : (Fin 3 → Bool) → ℤ,
      (∑ D : Fin 3 → Bool, g D) = (fin3Bools.map g).sum := fun g ↦ by
    rw [← List.sum_toFinset _ fin3Bools_nodup]
    have huniv : fin3Bools.toFinset = Finset.univ := by
      ext D; simp [mem_fin3Bools D]
    rw [huniv]
  rw [hlist]
  exact congrArg List.sum (List.map_congr_left fun D _ ↦ hlist _)

private lemma unityThree_mul_basis {k : Type*} [CommRing k] (h6 : IsUnit (6 : k))
    (p : NablaPair 3) : unityThree k * basis p = basis p := by
  have h36 : IsUnit (36 : k) := (isUnit_two_three_of_six h6).2.2.2.2
  have hmul : (36 : k) • (unityThree k * basis p) = (36 : k) • basis p := by
    ext r
    rw [coeff_smul, coeff_mul, smul_eq_mul, Finset.mul_sum, coeff_smul, smul_eq_mul, coeff_basis]
    have hrhs :
        (∑ q : NablaPair 3, (36 : k) * ∑ p₂ : NablaPair 3,
          (mulCoeff 3 q p₂ r : k) * (unityThree k).coeff q * (basis (k := k) p).coeff p₂) =
        ((∑ q : NablaPair 3, unityThreeMaskCoeff (toMask q.left) (toMask q.right) *
          mulCoeff 3 q p r : ℤ) : k) := by
      push_cast
      refine Finset.sum_congr rfl fun q _ ↦ ?_
      rw [Finset.sum_eq_single p]
      · simp only [coeff_basis, ↓reduceIte, mul_one]
        rw [← mul_assoc, mul_comm (36 : k), mul_assoc, unityThreeCoeff_mul_36 h6 q, mul_comm]
      · intro p₂ _ hp₂; simp [hp₂.symm]
      · intro hnot; exact absurd (Finset.mem_univ p) hnot
    rw [hrhs]
    have hmask :
        (∑ q : NablaPair 3,
          unityThreeMaskCoeff (toMask q.left) (toMask q.right) * mulCoeff 3 q p r) =
        if p = r then (36 : ℤ) else 0 := by
      simp_rw [mulCoeff_toMask]
      rw [sum_nablaPair_eq_sum_fin3Bools fun D C ↦
        unityThreeMaskCoeff D C *
          mulCoeffMask D C (toMask p.left) (toMask p.right) (toMask r.left) (toMask r.right)]
      have hchk := checkUnityThreeMask_eq_true
      simp only [checkUnityThreeMask, List.all_eq_true, beq_iff_eq] at hchk
      have hp_card : maskCard (toMask p.left) = maskCard (toMask p.right) := by
        simp [maskCard_toMask, p.card_eq]
      have hr_card : maskCard (toMask r.left) = maskCard (toMask r.right) := by
        simp [maskCard_toMask, r.card_eq]
      have hspec := hchk (toMask p.left) (mem_fin3Bools _) (toMask p.right) (mem_fin3Bools _)
      simp only [hp_card, ↓reduceIte, List.all_eq_true] at hspec
      have hspec2 := hspec (toMask r.left) (mem_fin3Bools _) (toMask r.right) (mem_fin3Bools _)
      simp only [hr_card, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hspec2
      have hl := hspec2.1
      have hsum_eq :
          (fin3Bools.map fun D ↦ (fin3Bools.map fun C ↦
            if maskCard D = maskCard C then
              unityThreeMaskCoeff D C *
                mulCoeffMask D C (toMask p.left) (toMask p.right) (toMask r.left) (toMask r.right)
            else 0).sum).sum =
          (fin3Bools.map fun D ↦ (fin3Bools.map fun C ↦
            unityThreeMaskCoeff D C *
              mulCoeffMask D C (toMask p.left) (toMask p.right)
                (toMask r.left) (toMask r.right)).sum).sum := by
        refine congrArg List.sum (List.map_congr_left fun D _ ↦
          congrArg List.sum (List.map_congr_left fun C _ ↦ ?_))
        split_ifs with hc
        · rfl
        · simp [unityThreeMaskCoeff, hc]
      rw [hsum_eq, hl]
      by_cases hpr : p = r
      · subst hpr; simp
      · have hnot : ¬(toMask r.left = toMask p.left ∧ toMask r.right = toMask p.right) :=
          fun ⟨h1, h2⟩ ↦ hpr (NablaPair.ext (toMask_inj h1).symm (toMask_inj h2).symm)
        simp [hpr, hnot]
    rw [hmask]
    split_ifs <;> simp
  calc
    unityThree k * basis p = (Ring.inverse (36 : k) * 36) • (unityThree k * basis p) := by
      rw [Ring.inverse_mul_cancel 36 h36, one_smul]
    _ = Ring.inverse (36 : k) • ((36 : k) • (unityThree k * basis p)) := mul_smul _ _ _
    _ = Ring.inverse (36 : k) • ((36 : k) • basis p) := by rw [hmul]
    _ = basis p := by rw [← mul_smul, Ring.inverse_mul_cancel 36 h36, one_smul]

private lemma basis_mul_unityThree {k : Type*} [CommRing k] (h6 : IsUnit (6 : k))
    (p : NablaPair 3) : basis p * unityThree k = basis p := by
  have h36 : IsUnit (36 : k) := (isUnit_two_three_of_six h6).2.2.2.2
  have hmul : (36 : k) • (basis p * unityThree k) = (36 : k) • basis p := by
    ext r
    rw [coeff_smul, coeff_mul, smul_eq_mul, Finset.mul_sum, coeff_smul, smul_eq_mul, coeff_basis]
    have hrhs :
        (∑ p₁ : NablaPair 3, (36 : k) * ∑ q : NablaPair 3,
          (mulCoeff 3 p₁ q r : k) * (basis (k := k) p).coeff p₁ * (unityThree k).coeff q) =
        ((∑ q : NablaPair 3, mulCoeff 3 p q r *
          unityThreeMaskCoeff (toMask q.left) (toMask q.right) : ℤ) : k) := by
      rw [Finset.sum_eq_single p]
      · rw [Finset.mul_sum]
        push_cast
        refine Finset.sum_congr rfl fun q _ ↦ ?_
        simp only [coeff_basis, ↓reduceIte, mul_one]
        rw [← mul_assoc, mul_comm (36 : k), mul_assoc, unityThreeCoeff_mul_36 h6 q]
      · intro p₁ _ hp₁
        refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun q _ ↦ ?_)
        simp [hp₁.symm]
      · intro hnot; exact absurd (Finset.mem_univ p) hnot
    rw [hrhs]
    have hmask :
        (∑ q : NablaPair 3,
          mulCoeff 3 p q r * unityThreeMaskCoeff (toMask q.left) (toMask q.right)) =
        if p = r then (36 : ℤ) else 0 := by
      simp_rw [mulCoeff_toMask]
      rw [sum_nablaPair_eq_sum_fin3Bools fun D C ↦
        mulCoeffMask (toMask p.left) (toMask p.right) D C (toMask r.left) (toMask r.right) *
          unityThreeMaskCoeff D C]
      have hchk := checkUnityThreeMask_eq_true
      simp only [checkUnityThreeMask, List.all_eq_true, beq_iff_eq] at hchk
      have hp_card : maskCard (toMask p.left) = maskCard (toMask p.right) := by
        simp [maskCard_toMask, p.card_eq]
      have hr_card : maskCard (toMask r.left) = maskCard (toMask r.right) := by
        simp [maskCard_toMask, r.card_eq]
      have hspec := hchk (toMask p.left) (mem_fin3Bools _) (toMask p.right) (mem_fin3Bools _)
      simp only [hp_card, ↓reduceIte, List.all_eq_true] at hspec
      have hspec2 := hspec (toMask r.left) (mem_fin3Bools _) (toMask r.right) (mem_fin3Bools _)
      simp only [hr_card, ↓reduceIte, Bool.and_eq_true, beq_iff_eq] at hspec2
      have hl := hspec2.2
      have hsum_eq :
          (fin3Bools.map fun D ↦ (fin3Bools.map fun C ↦
            if maskCard D = maskCard C then
              mulCoeffMask (toMask p.left) (toMask p.right) D C (toMask r.left) (toMask r.right) *
                unityThreeMaskCoeff D C
            else 0).sum).sum =
          (fin3Bools.map fun D ↦ (fin3Bools.map fun C ↦
            mulCoeffMask (toMask p.left) (toMask p.right) D C (toMask r.left) (toMask r.right) *
              unityThreeMaskCoeff D C).sum).sum := by
        refine congrArg List.sum (List.map_congr_left fun D _ ↦
          congrArg List.sum (List.map_congr_left fun C _ ↦ ?_))
        split_ifs with hc
        · rfl
        · simp [unityThreeMaskCoeff, hc]
      rw [hsum_eq, hl]
      by_cases hpr : p = r
      · subst hpr; simp
      · have hnot : ¬(toMask r.left = toMask p.left ∧ toMask r.right = toMask p.right) :=
          fun ⟨h1, h2⟩ ↦ hpr (NablaPair.ext (toMask_inj h1).symm (toMask_inj h2).symm)
        simp [hpr, hnot]
    rw [hmask]
    split_ifs <;> simp
  calc
    basis p * unityThree k = (Ring.inverse (36 : k) * 36) • (basis p * unityThree k) := by
      rw [Ring.inverse_mul_cancel 36 h36, one_smul]
    _ = Ring.inverse (36 : k) • ((36 : k) • (basis p * unityThree k)) := mul_smul _ _ _
    _ = Ring.inverse (36 : k) • ((36 : k) • basis p) := by rw [hmul]
    _ = basis p := by rw [← mul_smul, Ring.inverse_mul_cancel 36 h36, one_smul]

theorem unityThree_mul {k : Type*} [CommRing k] (h6 : IsUnit (6 : k)) (x : AbstractNabla k 3) :
    unityThree k * x = x := by
  calc
    unityThree k * x = unityThree k * ∑ p : NablaPair 3, x.coeff p • basis p :=
      congrArg (unityThree k * ·) (eq_sum_coeff_smul_basis x)
    _ = ∑ p : NablaPair 3, x.coeff p • (unityThree k * basis p) := by
      simp_rw [Finset.mul_sum, mul_smul_comm]
    _ = ∑ p : NablaPair 3, x.coeff p • basis p :=
      Finset.sum_congr rfl fun p _ ↦ by rw [unityThree_mul_basis h6 p]
    _ = x := (eq_sum_coeff_smul_basis x).symm

theorem mul_unityThree {k : Type*} [CommRing k] (h6 : IsUnit (6 : k)) (x : AbstractNabla k 3) :
    x * unityThree k = x := by
  calc
    x * unityThree k = (∑ p : NablaPair 3, x.coeff p • basis p) * unityThree k :=
      congrArg (· * unityThree k) (eq_sum_coeff_smul_basis x)
    _ = ∑ p : NablaPair 3, x.coeff p • (basis p * unityThree k) := by
      simp_rw [Finset.sum_mul, smul_mul_assoc]
    _ = ∑ p : NablaPair 3, x.coeff p • basis p :=
      Finset.sum_congr rfl fun p _ ↦ by rw [basis_mul_unityThree h6 p]
    _ = x := (eq_sum_coeff_smul_basis x).symm

/-- When `3! = 6` is invertible in `k`, `unityThree k` is a two-sided unity of
`AbstractNabla k 3`. -/
theorem exists_unity_abstractNabla_three {k : Type*} [CommRing k] (h6 : IsUnit (6 : k)) :
    ∃ e : AbstractNabla k 3, ∀ x, e * x = x ∧ x * e = x :=
  ⟨unityThree k, fun x ↦ ⟨unityThree_mul h6 x, mul_unityThree h6 x⟩⟩

end NThree

end Papers.arxiv_2507_22386
