module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew W. Scroggs, Pablo D. Brubeck,
   Joseph P. Dean, Jørgen S. Dokken, India Marsden, "DefElement: an encyclopedia of finite
   element definitions", arXiv:2506.20188, https://arxiv.org/abs/2506.20188. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_20188.ReferenceCells3D
public import Papers.arxiv_2506_20188.PolynomialSpaces
public import Papers.arxiv_2506_20188.DualAndPiola
public import PaperLib.NumericalAnalysis.FiniteElement.RaviartThomas
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.LinearAlgebra.CrossProduct
public import Mathlib.RingTheory.MvPolynomial.Basic
public import Mathlib.RingTheory.MvPolynomial.Homogeneous
public import TauCeti.RingTheory.MvPolynomial.RestrictTotalDegree

import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.RingTheory.MvPolynomial.EulerIdentity

/-!
# Three-Dimensional Discrete De Rham Complex and Lowest-Order Tetrahedral Elements

This module formalizes the three-dimensional polynomial discrete de Rham complex
`P_k ->[∇] Nédélec_1^k ->[∇×] FiniteElement.localRTSpace 3 (k - 1) ->[∇·] P_{k-1}` for all
`k ≥ 1` (complex inclusions and full exactness at every node via Koszul contractions and Euler's
homogeneous polynomial identity) and constructs the concrete lowest-order (`k = 1`) 3D Ciarlet
finite elements on `tetrahedronCell` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2506_20188.Poly3`, `PolyVec3`, `polyGrad3`, `polyCurl3`,
  `polyCurl3_polyGrad3`, `polyDiv_polyCurl3`, `koszulCross3`: 3D polynomial differential operators,
  cochain identities, and Koszul cross-product contraction on `MvPolynomial (Fin 3) ℝ` (reusing
  `FiniteElement.polyDiv` and `FiniteElement.polyMulX`).
* `Papers.arxiv_2506_20188.lagrange3DPolySpace`, `nedelec13DPolySpace`, `dg3DPolySpace`,
  `polyGrad3_mem_nedelec13DPolySpace`, `polyCurl3_mem_localRTSpace`, `ker_polyGrad3`,
  `exact_nedelec13DPolySpace`, `exact_localRTSpace`, `surjective_polyDiv_localRTSpace`: degree-`k`
  polynomial de Rham spaces (reusing `FiniteElement.localBDMSpace` and
  `FiniteElement.localRTSpace`), inclusions, and full exactness for all `k ≥ 1`.
* `Papers.arxiv_2506_20188.lagrangeP1Tet`, `nedelec1Tet`, `rt1Tet`, `dg0Tet`, `tetGradP1`,
  `tetCurl1`, `tetDiv1`: concrete lowest-order (`k = 1`) 3D Ciarlet elements on `tetrahedronCell`,
  dimension theorems (`4, 6, 4, 1`), and discrete complex maps.

## Source correspondence

* `main.tex` (`arXiv:2506.20188`, Section 2.2, lines 920–931,
  ): `lagrange3DPolySpace`, `nedelec13DPolySpace`,
  `FiniteElement.localRTSpace`, `dg3DPolySpace`, `polyGrad3_mem_nedelec13DPolySpace`,
  `polyCurl3_mem_localRTSpace`, `FiniteElement.polyDiv_mem_restrictTotalDegree_of_mem_localRTSpace`,
  `ker_polyGrad3`, `exact_nedelec13DPolySpace`, `exact_localRTSpace`,
  `surjective_polyDiv_localRTSpace`, `lagrangeP1Tet`, `nedelec1Tet`, `rt1Tet`, `dg0Tet`,
  `tetGradP1`, `tetCurl1`, `tetDiv1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_20188

open FiniteElement
open scoped InnerProductSpace Matrix

attribute [local instance] PolytopeCell.entityFintype PolytopeCell.entityDecEq
attribute [local instance] EmbeddedPolytopeCell.entityFintype EmbeddedPolytopeCell.entityDecEq
/-! ### 1. 3D Polynomial Differential Operators and Koszul Contractions -/

section PolynomialOperators

/-- Scalar polynomials in three variables over `ℝ`. -/
abbrev Poly3 : Type := MvPolynomial (Fin 3) ℝ

/-- Three-component polynomial vector fields over `ℝ`. -/
abbrev PolyVec3 : Type := Fin 3 → MvPolynomial (Fin 3) ℝ

/-- Polynomial gradient `∇ : Poly3 →ₗ[ℝ] PolyVec3`. -/
@[expose] noncomputable def polyGrad3 : Poly3 →ₗ[ℝ] PolyVec3 where
  toFun p i := MvPolynomial.pderiv i p
  map_add' p q := by funext i; simp
  map_smul' c p := by funext i; simp

theorem polyGrad3_def (p : Poly3) : polyGrad3 p = fun i ↦ MvPolynomial.pderiv i p := rfl

@[simp, grind =] theorem polyGrad3_apply (p : Poly3) (i : Fin 3) :
    polyGrad3 p i = MvPolynomial.pderiv i p := rfl

/-- Polynomial curl `∇× : PolyVec3 →ₗ[ℝ] PolyVec3`. -/
@[expose] noncomputable def polyCurl3 : PolyVec3 →ₗ[ℝ] PolyVec3 where
  toFun v :=
    ![MvPolynomial.pderiv 1 (v 2) - MvPolynomial.pderiv 2 (v 1),
      MvPolynomial.pderiv 2 (v 0) - MvPolynomial.pderiv 0 (v 2),
      MvPolynomial.pderiv 0 (v 1) - MvPolynomial.pderiv 1 (v 0)]
  map_add' u v := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by funext i; fin_cases i <;> simp [smul_sub]

theorem polyCurl3_def (v : PolyVec3) :
    polyCurl3 v =
      ![MvPolynomial.pderiv 1 (v 2) - MvPolynomial.pderiv 2 (v 1),
        MvPolynomial.pderiv 2 (v 0) - MvPolynomial.pderiv 0 (v 2),
        MvPolynomial.pderiv 0 (v 1) - MvPolynomial.pderiv 1 (v 0)] := rfl

@[simp, grind =] theorem polyCurl3_apply_zero (v : PolyVec3) :
    polyCurl3 v 0 = MvPolynomial.pderiv 1 (v 2) - MvPolynomial.pderiv 2 (v 1) := rfl

@[simp, grind =] theorem polyCurl3_apply_one (v : PolyVec3) :
    polyCurl3 v 1 = MvPolynomial.pderiv 2 (v 0) - MvPolynomial.pderiv 0 (v 2) := rfl

@[simp, grind =] theorem polyCurl3_apply_two (v : PolyVec3) :
    polyCurl3 v 2 = MvPolynomial.pderiv 0 (v 1) - MvPolynomial.pderiv 1 (v 0) := rfl

private lemma polyDiv_fin3_eq_sum_three (v : PolyVec3) :
    polyDiv v =
      MvPolynomial.pderiv 0 (v 0) + MvPolynomial.pderiv 1 (v 1) + MvPolynomial.pderiv 2 (v 2) := by
  simp [polyDiv_apply, Fin.sum_univ_three, add_assoc]

/-- The curl of any polynomial gradient vanishes identically: `∇ × (∇p) = 0`. -/
theorem polyCurl3_polyGrad3 (p : Poly3) : polyCurl3 (polyGrad3 p) = 0 := by
  funext i
  fin_cases i <;>
    simp [polyCurl3_apply_zero, polyCurl3_apply_one, polyCurl3_apply_two,
      MvPolynomial.pderiv_comm]

/-- The divergence of any polynomial curl vanishes identically: `∇ · (∇ × v) = 0`. -/
theorem polyDiv_polyCurl3 (v : PolyVec3) : polyDiv (polyCurl3 v) = 0 := by
  rw [polyDiv_fin3_eq_sum_three, polyCurl3_apply_zero, polyCurl3_apply_one, polyCurl3_apply_two]
  simp only [map_sub, MvPolynomial.pderiv_comm (0 : Fin 3) 1,
    MvPolynomial.pderiv_comm (0 : Fin 3) 2, MvPolynomial.pderiv_comm (1 : Fin 3) 2]
  ring

/-- Koszul cross-product contraction `v ↦ X × v` on 3D polynomial vector fields. -/
@[expose] noncomputable def koszulCross3 : PolyVec3 →ₗ[ℝ] PolyVec3 where
  toFun v :=
    ![MvPolynomial.X 1 * v 2 - MvPolynomial.X 2 * v 1,
      MvPolynomial.X 2 * v 0 - MvPolynomial.X 0 * v 2,
      MvPolynomial.X 0 * v 1 - MvPolynomial.X 1 * v 0]
  map_add' u v := by funext i; fin_cases i <;> simp <;> ring
  map_smul' c v := by funext i; fin_cases i <;> simp [smul_sub]

theorem koszulCross3_def (v : PolyVec3) :
    koszulCross3 v =
      ![MvPolynomial.X 1 * v 2 - MvPolynomial.X 2 * v 1,
        MvPolynomial.X 2 * v 0 - MvPolynomial.X 0 * v 2,
        MvPolynomial.X 0 * v 1 - MvPolynomial.X 1 * v 0] := rfl

@[simp, grind =] theorem koszulCross3_apply_zero (v : PolyVec3) :
    koszulCross3 v 0 = MvPolynomial.X 1 * v 2 - MvPolynomial.X 2 * v 1 := rfl

@[simp, grind =] theorem koszulCross3_apply_one (v : PolyVec3) :
    koszulCross3 v 1 = MvPolynomial.X 2 * v 0 - MvPolynomial.X 0 * v 2 := rfl

@[simp, grind =] theorem koszulCross3_apply_two (v : PolyVec3) :
    koszulCross3 v 2 = MvPolynomial.X 0 * v 1 - MvPolynomial.X 1 * v 0 := rfl

/-- `koszulCross3 v` agrees with `crossProduct X v` over `Poly3`. -/
theorem koszulCross3_eq_crossProduct (v : PolyVec3) :
    koszulCross3 v = crossProduct (fun i : Fin 3 ↦ (MvPolynomial.X i : Poly3)) v := by
  funext i
  fin_cases i <;> simp [cross_apply]

/-- Orthogonality of `X` and `X × v`: `∑ i, X_i * (X × v)_i = 0`. -/
theorem sum_X_mul_koszulCross3 (v : PolyVec3) :
    (∑ i : Fin 3, MvPolynomial.X i * koszulCross3 v i) = 0 := by
  rw [Fin.sum_univ_three]
  simp only [koszulCross3_apply_zero, koszulCross3_apply_one, koszulCross3_apply_two]
  ring

end PolynomialOperators

/-! ### 2. 3D Polynomial De Rham Spaces (`k ≥ 1`), Inclusions, and Exactness -/

section PolynomialDeRhamComplex

/-- Degree-`k` scalar Lagrange polynomial space `P_k(ℝ³)`. -/
@[expose] noncomputable def lagrange3DPolySpace (k : ℕ) : Submodule ℝ Poly3 :=
  MvPolynomial.restrictTotalDegree (Fin 3) ℝ k

theorem lagrange3DPolySpace_def (k : ℕ) :
    lagrange3DPolySpace k = MvPolynomial.restrictTotalDegree (Fin 3) ℝ k := rfl

/-- Degree-`k` first-kind Nédélec polynomial space `N_1^k = BDM_{k-1} + (H_{k-1})³ × X`. -/
@[expose] noncomputable def nedelec13DPolySpace (k : ℕ) : Submodule ℝ PolyVec3 :=
  localBDMSpace 3 (k - 1) ⊔
    (Submodule.pi Set.univ fun _ ↦ MvPolynomial.homogeneousSubmodule (Fin 3) ℝ (k - 1)).map
      koszulCross3

theorem nedelec13DPolySpace_def (k : ℕ) :
    nedelec13DPolySpace k =
      localBDMSpace 3 (k - 1) ⊔
        (Submodule.pi Set.univ fun _ ↦ MvPolynomial.homogeneousSubmodule (Fin 3) ℝ (k - 1)).map
          koszulCross3 := rfl

/-- Degree-`k` discontinuous Lagrange polynomial space `P_{k-1}(ℝ³)`. -/
@[expose] noncomputable def dg3DPolySpace (k : ℕ) : Submodule ℝ Poly3 :=
  MvPolynomial.restrictTotalDegree (Fin 3) ℝ (k - 1)

theorem dg3DPolySpace_def (k : ℕ) :
    dg3DPolySpace k = MvPolynomial.restrictTotalDegree (Fin 3) ℝ (k - 1) := rfl

private lemma pderiv_X_fin3 (i j : Fin 3) :
    MvPolynomial.pderiv i (MvPolynomial.X j : Poly3) = if j = i then 1 else 0 := by
  split_ifs with h
  · rw [h, MvPolynomial.pderiv_X_self]
  · rw [MvPolynomial.pderiv_X_of_ne h]

private lemma isHomogeneous_smul_real {m : ℕ} {p : Poly3} (c : ℝ) (hp : p.IsHomogeneous m) :
    (c • p).IsHomogeneous m := by
  rw [MvPolynomial.smul_eq_C_mul]
  exact hp.C_mul c

private lemma pderiv_mem_restrictTotalDegree {N : ℕ} {f : Poly3}
    (hf : f ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ (N + 1)) (j : Fin 3) :
    MvPolynomial.pderiv j f ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ N := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hf ⊢
  rw [MvPolynomial.totalDegree]
  refine Finset.sup_le fun s hs ↦ ?_
  have hcoeff : (MvPolynomial.pderiv j f).coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  rw [MvPolynomial.coeff_pderiv] at hcoeff
  have hf_supp : s + Finsupp.single j 1 ∈ f.support :=
    MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hcoeff)
  have hdeg : (s + Finsupp.single j 1).degree ≤ N + 1 := (Finset.le_sup hf_supp).trans hf
  rw [map_add, Finsupp.degree_single, Finsupp.degree_apply] at hdeg
  dsimp only [Finsupp.sum]
  omega

private lemma pderiv_eq_zero_of_mem_restrictTotalDegree_zero {f : Poly3}
    (hf : f ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ 0) (j : Fin 3) :
    MvPolynomial.pderiv j f = 0 := by
  rw [MvPolynomial.mem_restrictTotalDegree] at hf
  have h0 : f.totalDegree = 0 := Nat.le_zero.mp hf
  ext s
  rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
  by_cases hmem : s + Finsupp.single j 1 ∈ f.support
  · have hzero := (MvPolynomial.totalDegree_eq_zero_iff (p := f)).mp h0 _ hmem j
    simp at hzero
  · simp [MvPolynomial.notMem_support_iff.mp hmem]

private lemma sum_homogeneousComponent_of_totalDegree_le {N : ℕ} {f : Poly3}
    (hf : f.totalDegree ≤ N) :
    (∑ m ∈ Finset.range (N + 1), MvPolynomial.homogeneousComponent m f) = f := by
  have hsum := MvPolynomial.sum_homogeneousComponent (R := ℝ) (σ := Fin 3) (φ := f)
  conv_rhs => rw [← hsum]
  symm
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hf))
  intro m _ hm
  rw [Finset.mem_range, not_lt] at hm
  exact MvPolynomial.homogeneousComponent_eq_zero m f hm

private lemma homogeneousComponent_pderiv (m : ℕ) (j : Fin 3) (f : Poly3) :
    MvPolynomial.homogeneousComponent m (MvPolynomial.pderiv j f) =
      MvPolynomial.pderiv j (MvPolynomial.homogeneousComponent (m + 1) f) := by
  set N := max f.totalDegree (m + 1)
  have hfN : f.totalDegree ≤ N := le_max_left _ _
  have hmN : m + 1 ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
  conv_lhs => rw [← sum_homogeneousComponent_of_totalDegree_le hfN]
  rw [map_sum, map_sum, Finset.sum_eq_single (m + 1)]
  · have hhom : MvPolynomial.pderiv j (MvPolynomial.homogeneousComponent (m + 1) f) ∈
        MvPolynomial.homogeneousSubmodule (Fin 3) ℝ m :=
      (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
        (MvPolynomial.homogeneousComponent_isHomogeneous (m + 1) f).pderiv
    rw [MvPolynomial.homogeneousComponent_of_mem hhom]
    simp
  · intro n _ hn
    rcases n with _ | n
    · rw [MvPolynomial.homogeneousComponent_zero, MvPolynomial.pderiv_C, map_zero]
    · have hhom : MvPolynomial.pderiv j (MvPolynomial.homogeneousComponent (n + 1) f) ∈
          MvPolynomial.homogeneousSubmodule (Fin 3) ℝ n :=
        (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
          (MvPolynomial.homogeneousComponent_isHomogeneous (n + 1) f).pderiv
      rw [MvPolynomial.homogeneousComponent_of_mem hhom]
      exact ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)
  · intro hnot; exact absurd hmN hnot

private noncomputable def vecHomog (m : ℕ) (v : PolyVec3) : PolyVec3 :=
  fun i ↦ MvPolynomial.homogeneousComponent m (v i)

private lemma polyCurl3_vecHomog_zero (v : PolyVec3) : polyCurl3 (vecHomog 0 v) = 0 := by
  funext i
  fin_cases i <;> simp [vecHomog, MvPolynomial.homogeneousComponent_zero]

private lemma polyCurl3_vecHomog_succ (m : ℕ) (v : PolyVec3) :
    polyCurl3 (vecHomog (m + 1) v) = vecHomog m (polyCurl3 v) := by
  funext i
  fin_cases i <;>
    simp [vecHomog, polyCurl3_apply_zero, polyCurl3_apply_one, polyCurl3_apply_two,
      homogeneousComponent_pderiv]

private lemma polyDiv_vecHomog_zero (v : PolyVec3) : polyDiv (vecHomog 0 v) = 0 := by
  simp [polyDiv_apply, vecHomog, MvPolynomial.homogeneousComponent_zero]

private lemma polyDiv_vecHomog_succ (m : ℕ) (v : PolyVec3) :
    polyDiv (vecHomog (m + 1) v) = MvPolynomial.homogeneousComponent m (polyDiv v) := by
  simp [polyDiv_apply, vecHomog, homogeneousComponent_pderiv, map_sum]

/-- Koszul-Euler identity for `∇ × (q × X)` on homogeneous polynomial vector fields `q`. -/
theorem polyCurl3_koszulCross3_of_isHomogeneous {m : ℕ} {q : PolyVec3}
    (hq : ∀ i : Fin 3, (q i).IsHomogeneous m) :
    polyCurl3 (koszulCross3 q) = polyMulX (polyDiv q) - ((m + 2 : ℕ) : ℝ) • q := by
  have hcomp : ∀ i : Fin 3, i = 0 ∨ i = 1 ∨ i = 2 := fun i ↦ by fin_cases i <;> simp
  funext i
  have heuler := (hq i).sum_X_mul_pderiv
  rw [Fin.sum_univ_three, ← Nat.cast_smul_eq_nsmul ℝ] at heuler
  have h2 : ((m + 2 : ℕ) : ℝ) • q i = (m : ℝ) • q i + (q i + q i) := by
    rw [Nat.cast_add, add_smul, Nat.cast_ofNat, two_smul]
  rcases hcomp i with rfl | rfl | rfl
  · simp only [polyCurl3_apply_zero, koszulCross3_apply_two, koszulCross3_apply_one,
      polyMulX_apply, polyDiv_fin3_eq_sum_three, Pi.sub_apply, Pi.smul_apply, h2,
      map_sub, MvPolynomial.pderiv_mul, pderiv_X_fin3]
    norm_num
    linear_combination -heuler
  · simp only [polyCurl3_apply_one, koszulCross3_apply_zero, koszulCross3_apply_two,
      polyMulX_apply, polyDiv_fin3_eq_sum_three, Pi.sub_apply, Pi.smul_apply, h2,
      map_sub, MvPolynomial.pderiv_mul, pderiv_X_fin3]
    norm_num
    linear_combination -heuler
  · simp only [polyCurl3_apply_two, koszulCross3_apply_one, koszulCross3_apply_zero,
      polyMulX_apply, polyDiv_fin3_eq_sum_three, Pi.sub_apply, Pi.smul_apply, h2,
      map_sub, MvPolynomial.pderiv_mul, pderiv_X_fin3]
    norm_num
    linear_combination -heuler

private lemma polyMulX_mem_localRTSpace {k m : ℕ} (hm : m ≤ k - 1) {q : Poly3}
    (hq : q.IsHomogeneous m) : polyMulX q ∈ localRTSpace 3 (k - 1) := by
  by_cases heq : m = k - 1
  · subst heq
    exact Submodule.mem_sup_right ⟨q, (MvPolynomial.mem_homogeneousSubmodule _ _).mpr hq, rfl⟩
  · refine Submodule.mem_sup_left (mem_localBDMSpace_iff.mpr fun i ↦ ?_)
    have hmul : (q * MvPolynomial.X i).IsHomogeneous (m + 1) :=
      hq.mul (MvPolynomial.isHomogeneous_X ℝ i)
    exact (MvPolynomial.mem_restrictTotalDegree (Fin 3) (k - 1) _).mp
      (MvPolynomial.homogeneousSubmodule_le_restrictTotalDegree (Fin 3) ℝ (by omega)
        ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hmul))

/-- `∇(P_k) ⊆ N_1^k` for all `k ≥ 1`. -/
theorem polyGrad3_mem_nedelec13DPolySpace {k : ℕ} (hk : 1 ≤ k) {p : Poly3}
    (hp : p ∈ lagrange3DPolySpace k) : polyGrad3 p ∈ nedelec13DPolySpace k := by
  refine Submodule.mem_sup_left (mem_localBDMSpace_iff.mpr fun i ↦ ?_)
  have hp' : p ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ ((k - 1) + 1) := by
    rwa [Nat.sub_add_cancel hk]
  exact (MvPolynomial.mem_restrictTotalDegree (Fin 3) (k - 1) _).mp
    (pderiv_mem_restrictTotalDegree hp' i)

/-- `∇×(N_1^k) ⊆ FiniteElement.localRTSpace 3 (k - 1)` for all `k ≥ 1`. -/
theorem polyCurl3_mem_localRTSpace {k : ℕ} (hk : 1 ≤ k) {v : PolyVec3}
    (hv : v ∈ nedelec13DPolySpace k) : polyCurl3 v ∈ localRTSpace 3 (k - 1) := by
  rcases Submodule.mem_sup.mp hv with ⟨a, ha, _, ⟨q, hq, rfl⟩, rfl⟩
  rw [map_add]
  refine Submodule.add_mem _ (localBDMSpace_le_localRTSpace 3 (k - 1)
    (mem_localBDMSpace_iff.mpr fun i ↦ ?_)) ?_
  · have hpd : ∀ j l, MvPolynomial.pderiv j (a l) ∈
        MvPolynomial.restrictTotalDegree (Fin 3) ℝ (k - 1) := fun j l ↦
      MvPolynomial.restrictTotalDegree_mono (Fin 3) ℝ (Nat.sub_le (k - 1) 1)
        (pderiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace ha l j)
    refine (MvPolynomial.mem_restrictTotalDegree (Fin 3) (k - 1) _).mp ?_
    fin_cases i <;> exact Submodule.sub_mem _ (hpd _ _) (hpd _ _)
  · have hq' : ∀ i : Fin 3, (q i).IsHomogeneous (k - 1) :=
      fun i ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mp
        (Submodule.mem_pi.mp hq i (Set.mem_univ i))
    rw [polyCurl3_koszulCross3_of_isHomogeneous hq']
    refine Submodule.sub_mem _ (localBDMSpace_le_localRTSpace 3 (k - 1)
      (mem_localBDMSpace_iff.mpr fun i ↦ ?_)) ?_
    · refine (MvPolynomial.mem_restrictTotalDegree (Fin 3) (k - 1) _).mp ?_
      rw [polyMulX_apply, polyDiv_apply, Finset.sum_mul]
      refine Submodule.sum_mem _ fun j _ ↦ ?_
      rcases eq_or_ne k 1 with rfl | hk2
      · have h0 : MvPolynomial.pderiv j (q j) = 0 :=
          pderiv_eq_zero_of_mem_restrictTotalDegree_zero
            (MvPolynomial.homogeneousSubmodule_le_restrictTotalDegree (Fin 3) ℝ le_rfl
              ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (hq' j))) j
        rw [h0, zero_mul]
        exact Submodule.zero_mem _
      · have hpj : (MvPolynomial.pderiv j (q j)).IsHomogeneous (k - 2) := by
          have h1 : (MvPolynomial.pderiv j (q j)).IsHomogeneous ((k - 1) - 1) := (hq' j).pderiv
          rwa [Nat.sub_sub] at h1
        have hmul : (MvPolynomial.pderiv j (q j) * MvPolynomial.X i).IsHomogeneous (k - 1) := by
          have h1 := hpj.mul (MvPolynomial.isHomogeneous_X ℝ i)
          rwa [show (k - 2) + 1 = k - 1 by omega] at h1
        exact MvPolynomial.homogeneousSubmodule_le_restrictTotalDegree (Fin 3) ℝ le_rfl
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hmul)
    · exact Submodule.smul_mem _ _ (localBDMSpace_le_localRTSpace 3 (k - 1)
        (mem_localBDMSpace_iff.mpr fun i ↦
          (MvPolynomial.mem_restrictTotalDegree (Fin 3) (k - 1) _).mp
            (MvPolynomial.homogeneousSubmodule_le_restrictTotalDegree (Fin 3) ℝ le_rfl
              ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr (hq' i)))))

/-- Exactness at `P_k`: any polynomial with `∇p = 0` is constant (`p ∈ P_0`). -/
theorem ker_polyGrad3 {p : Poly3} (hp : polyGrad3 p = 0) :
    p ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ 0 := by
  rw [MvPolynomial.mem_restrictTotalDegree, Nat.le_zero, MvPolynomial.totalDegree_eq_zero_iff]
  intro s hs i
  by_contra hne
  have hi : 1 ≤ s i := Nat.one_le_iff_ne_zero.mpr hne
  let s' : Fin 3 →₀ ℕ := s - Finsupp.single i 1
  have hs' : s' + Finsupp.single i 1 = s := by
    ext j
    simp only [s', Finsupp.coe_add, Finsupp.coe_tsub, Pi.add_apply, Pi.sub_apply,
      Finsupp.single_apply]
    split_ifs with h
    · subst h; omega
    · omega
  have hpd : MvPolynomial.pderiv i p = 0 := congrFun hp i
  have hcoeff := congrArg (fun f : Poly3 ↦ f.coeff s') hpd
  rw [MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero, hs'] at hcoeff
  have h1 : p.coeff s ≠ 0 := MvPolynomial.mem_support_iff.mp hs
  have h2 : (s' i : ℝ) + 1 ≠ 0 := by positivity
  exact mul_ne_zero h1 h2 hcoeff

private lemma polyGrad3_dot_X_eq_of_polyCurl3_eq_zero {m : ℕ} {u : PolyVec3}
    (hu : ∀ i : Fin 3, (u i).IsHomogeneous m) (hcurl : polyCurl3 u = 0) :
    polyGrad3 (∑ i : Fin 3, MvPolynomial.X i * u i) = ((m + 1 : ℕ) : ℝ) • u := by
  have hsym : ∀ i j : Fin 3, MvPolynomial.pderiv j (u i) = MvPolynomial.pderiv i (u j) := by
    intro i j
    have h0 := congrFun hcurl 0
    have h1 := congrFun hcurl 1
    have h2 := congrFun hcurl 2
    simp only [polyCurl3_apply_zero, polyCurl3_apply_one, polyCurl3_apply_two,
      Pi.zero_apply, sub_eq_zero] at h0 h1 h2
    fin_cases i <;> fin_cases j <;>
      (first | rfl | exact h0 | exact h0.symm | exact h1 | exact h1.symm | exact h2 | exact h2.symm)
  funext j
  rw [polyGrad3_apply, map_sum, Pi.smul_apply]
  have hterm : ∀ i : Fin 3, MvPolynomial.pderiv j (MvPolynomial.X i * u i) =
      (if i = j then 1 else 0) * u i + MvPolynomial.X i * MvPolynomial.pderiv i (u j) := by
    intro i
    rw [MvPolynomial.pderiv_mul, pderiv_X_fin3, hsym i j]
  simp_rw [hterm, Finset.sum_add_distrib]
  have hfirst : (∑ i : Fin 3, (if i = j then (1 : Poly3) else 0) * u i) = u j := by
    rw [Finset.sum_eq_single j]
    · simp
    · intro i _ hij; simp [hij]
    · intro hj; exact absurd (Finset.mem_univ j) hj
  rw [hfirst, (hu j).sum_X_mul_pderiv, ← Nat.cast_smul_eq_nsmul ℝ m (u j), Nat.cast_add,
    Nat.cast_one, add_comm, add_smul, one_smul]

/-- Exactness at `N_1^k` (`k ≥ 1`): every curl-free field in `N_1^k` is `∇p` for some `p ∈ P_k`. -/
theorem exact_nedelec13DPolySpace {k : ℕ} (hk : 1 ≤ k) {v : PolyVec3}
    (hv : v ∈ nedelec13DPolySpace k) (hcurl : polyCurl3 v = 0) :
    ∃ p ∈ lagrange3DPolySpace k, polyGrad3 p = v := by
  rcases Submodule.mem_sup.mp hv with ⟨a, ha, _, ⟨q, hq, rfl⟩, rfl⟩
  have ha_i : ∀ i : Fin 3, a i ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ (k - 1) :=
    fun i ↦ (MvPolynomial.mem_restrictTotalDegree (Fin 3) (k - 1) (a i)).mpr
      (mem_localBDMSpace_iff.mp ha i)
  have hq_i : ∀ i : Fin 3, (q i).IsHomogeneous (k - 1) :=
    fun i ↦ (MvPolynomial.mem_homogeneousSubmodule _ _).mp
      (Submodule.mem_pi.mp hq i (Set.mem_univ i))
  set w := koszulCross3 q
  have hw_hom : ∀ i : Fin 3, (w i).IsHomogeneous k := by
    intro i
    have hmul : ∀ j l : Fin 3, (MvPolynomial.X j * q l).IsHomogeneous k := fun j l ↦ by
      have h1 := (MvPolynomial.isHomogeneous_X ℝ j).mul (hq_i l)
      rwa [Nat.add_sub_cancel' hk] at h1
    fin_cases i
    · exact (hmul 1 2).sub (hmul 2 1)
    · exact (hmul 2 0).sub (hmul 0 2)
    · exact (hmul 0 1).sub (hmul 1 0)
  have hcurl_sum : polyCurl3 a + polyCurl3 w = 0 := by
    rw [← map_add]; exact hcurl
  have hcurl_w : polyCurl3 w = 0 := by
    funext i
    have hcw_hom : (polyCurl3 w i).IsHomogeneous (k - 1) := by
      fin_cases i <;> exact (hw_hom _).pderiv.sub (hw_hom _).pderiv
    have hcw_eq : polyCurl3 w i = -polyCurl3 a i :=
      eq_neg_of_add_eq_zero_right (congrFun hcurl_sum i)
    rcases eq_or_ne k 1 with rfl | hk2
    · have ha0 : polyCurl3 a = 0 := by
        funext j
        fin_cases j <;>
          simp [polyCurl3_apply_zero, polyCurl3_apply_one, polyCurl3_apply_two,
            pderiv_eq_zero_of_mem_restrictTotalDegree_zero (ha_i _)]
      rw [hcw_eq, ha0, Pi.zero_apply, neg_zero]
    · by_contra hne
      have hdeg_eq : (polyCurl3 w i).totalDegree = k - 1 := hcw_hom.totalDegree hne
      have hpd_le : ∀ j l, MvPolynomial.pderiv j (a l) ∈
          MvPolynomial.restrictTotalDegree (Fin 3) ℝ (k - 2) := fun j l ↦ by
        have h1 := pderiv_mem_restrictTotalDegree_pred_of_mem_localBDMSpace ha l j
        rwa [Nat.sub_sub] at h1
      have hca_mem : polyCurl3 a i ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ (k - 2) := by
        fin_cases i <;> exact Submodule.sub_mem _ (hpd_le _ _) (hpd_le _ _)
      have hdeg_le : (polyCurl3 w i).totalDegree ≤ k - 2 := by
        rw [hcw_eq, MvPolynomial.totalDegree_neg]
        exact (MvPolynomial.mem_restrictTotalDegree (Fin 3) _ _).mp hca_mem
      omega
  have hw_zero : w = 0 := by
    have hgrad := polyGrad3_dot_X_eq_of_polyCurl3_eq_zero hw_hom hcurl_w
    rw [sum_X_mul_koszulCross3 q, map_zero] at hgrad
    have hne : ((k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    exact (smul_eq_zero.mp hgrad.symm).resolve_left hne
  have hcurl_a : polyCurl3 a = 0 := by simpa [hw_zero] using hcurl_sum
  have hcurl_am : ∀ m : ℕ, polyCurl3 (vecHomog m a) = 0 := by
    intro m
    rcases m with _ | m
    · exact polyCurl3_vecHomog_zero a
    · rw [polyCurl3_vecHomog_succ, hcurl_a]; funext i; simp [vecHomog]
  let p_m : ℕ → Poly3 := fun m ↦
    (((m + 1 : ℕ) : ℝ)⁻¹) • ∑ i : Fin 3, MvPolynomial.X i * vecHomog m a i
  have hp_m_grad : ∀ m : ℕ, polyGrad3 (p_m m) = vecHomog m a := fun m ↦ by
    dsimp only [p_m]
    rw [map_smul, polyGrad3_dot_X_eq_of_polyCurl3_eq_zero (u := vecHomog m a)
      (fun i ↦ MvPolynomial.homogeneousComponent_isHomogeneous m (a i)) (hcurl_am m),
      smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]
  refine ⟨∑ m ∈ Finset.range k, p_m m, Submodule.sum_mem _ fun m hm ↦ ?_, ?_⟩
  · have hm_le : m ≤ k - 1 := by rw [Finset.mem_range] at hm; omega
    refine Submodule.smul_mem _ _ (Submodule.sum_mem _ fun i _ ↦ ?_)
    have hmul : (MvPolynomial.X i * vecHomog m a i).IsHomogeneous (m + 1) := by
      rw [add_comm]
      exact (MvPolynomial.isHomogeneous_X ℝ i).mul
        (MvPolynomial.homogeneousComponent_isHomogeneous m (a i))
    exact MvPolynomial.homogeneousSubmodule_le_restrictTotalDegree (Fin 3) ℝ (by omega)
      ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hmul)
  · funext i
    rw [map_sum, Finset.sum_apply]
    simp_rw [hp_m_grad]
    have hdeg_i : (a i).totalDegree ≤ k - 1 :=
      (MvPolynomial.mem_restrictTotalDegree (Fin 3) _ _).mp (ha_i i)
    have hrange : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    rw [hw_zero, add_zero, hrange]
    exact sum_homogeneousComponent_of_totalDegree_le hdeg_i

/-- Exactness at `localRTSpace 3 (k - 1)` (`k ≥ 1`): every divergence-free field in `RT_k` is
`∇×u` for some `u ∈ N_1^k`. -/
theorem exact_localRTSpace {k : ℕ} (hk : 1 ≤ k) {v : PolyVec3}
    (hv : v ∈ localRTSpace 3 (k - 1)) (hdiv : polyDiv v = 0) :
    ∃ u ∈ nedelec13DPolySpace k, polyCurl3 u = v := by
  have ha : v ∈ localBDMSpace 3 (k - 1) :=
    mem_localBDMSpace_of_mem_localRTSpace_of_polyDiv_eq_zero (by decide) hv hdiv
  have ha_i : ∀ i : Fin 3, v i ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ (k - 1) :=
    fun i ↦ (MvPolynomial.mem_restrictTotalDegree (Fin 3) (k - 1) (v i)).mpr
      (mem_localBDMSpace_iff.mp ha i)
  have hdiv_am : ∀ m : ℕ, polyDiv (vecHomog m v) = 0 := by
    intro m
    rcases m with _ | m
    · exact polyDiv_vecHomog_zero v
    · rw [polyDiv_vecHomog_succ, hdiv, map_zero]
  let u_m : ℕ → PolyVec3 := fun m ↦ -(((m + 2 : ℕ) : ℝ)⁻¹) • koszulCross3 (vecHomog m v)
  have hu_m_curl : ∀ m : ℕ, polyCurl3 (u_m m) = vecHomog m v := fun m ↦ by
    dsimp only [u_m]
    rw [map_smul, polyCurl3_koszulCross3_of_isHomogeneous (q := vecHomog m v)
      (fun i ↦ MvPolynomial.homogeneousComponent_isHomogeneous m (v i)), hdiv_am m, map_zero,
      zero_sub, neg_smul, smul_neg, neg_neg, smul_smul,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]
  have hu_m_mem : ∀ m ≤ k - 1, u_m m ∈ nedelec13DPolySpace k := by
    intro m hm
    refine Submodule.smul_mem _ _ ?_
    by_cases heq : m = k - 1
    · rw [heq]
      exact Submodule.mem_sup_right ⟨vecHomog (k - 1) v, Submodule.mem_pi.mpr fun i _ ↦
        (MvPolynomial.mem_homogeneousSubmodule _ _).mpr
          (MvPolynomial.homogeneousComponent_isHomogeneous (k - 1) (v i)), rfl⟩
    · refine Submodule.mem_sup_left (mem_localBDMSpace_iff.mpr fun i ↦ ?_)
      have hmul : ∀ j l : Fin 3, (MvPolynomial.X j * vecHomog m v l).IsHomogeneous (m + 1) := by
        intro j l
        rw [add_comm]
        exact (MvPolynomial.isHomogeneous_X ℝ j).mul
          (MvPolynomial.homogeneousComponent_isHomogeneous m (v l))
      have hhom : (koszulCross3 (vecHomog m v) i).IsHomogeneous (m + 1) := by
        fin_cases i
        · exact (hmul 1 2).sub (hmul 2 1)
        · exact (hmul 2 0).sub (hmul 0 2)
        · exact (hmul 0 1).sub (hmul 1 0)
      exact (MvPolynomial.mem_restrictTotalDegree (Fin 3) (k - 1) _).mp
        (MvPolynomial.homogeneousSubmodule_le_restrictTotalDegree (Fin 3) ℝ (by omega)
          ((MvPolynomial.mem_homogeneousSubmodule _ _).mpr hhom))
  refine ⟨∑ m ∈ Finset.range k, u_m m,
    Submodule.sum_mem _ fun m hm ↦ hu_m_mem m (by rw [Finset.mem_range] at hm; omega), ?_⟩
  funext i
  rw [map_sum, Finset.sum_apply]
  simp_rw [hu_m_curl]
  have hdeg_i : (v i).totalDegree ≤ k - 1 :=
    (MvPolynomial.mem_restrictTotalDegree (Fin 3) _ _).mp (ha_i i)
  have hrange : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
  rw [hrange]
  exact sum_homogeneousComponent_of_totalDegree_le hdeg_i

/-- Exactness at `P_{k-1}` (`k ≥ 1`): `∇· : localRTSpace 3 (k - 1) → P_{k-1}` is surjective. -/
theorem surjective_polyDiv_localRTSpace {k : ℕ} (hk : 1 ≤ k) :
    ∀ q ∈ dg3DPolySpace k, ∃ v ∈ localRTSpace 3 (k - 1), polyDiv v = q := by
  intro q hq
  let v_m : ℕ → PolyVec3 := fun m ↦
    (((m + 3 : ℕ) : ℝ)⁻¹) • polyMulX (MvPolynomial.homogeneousComponent m q)
  refine ⟨∑ m ∈ Finset.range k, v_m m, Submodule.sum_mem _ fun m hm ↦ ?_, ?_⟩
  · have hm_le : m ≤ k - 1 := by rw [Finset.mem_range] at hm; omega
    exact Submodule.smul_mem _ _ (polyMulX_mem_localRTSpace hm_le
      (MvPolynomial.homogeneousComponent_isHomogeneous m q))
  · rw [map_sum]
    have hterm : ∀ m : ℕ, polyDiv (v_m m) = MvPolynomial.homogeneousComponent m q := fun m ↦ by
      dsimp only [v_m]
      rw [map_smul, polyDiv_polyMulX_of_isHomogeneous
        (MvPolynomial.homogeneousComponent_isHomogeneous m q), smul_smul,
        inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (by omega)), one_smul]
    simp_rw [hterm]
    have hdeg : q.totalDegree ≤ k - 1 :=
      (MvPolynomial.mem_restrictTotalDegree (Fin 3) _ _).mp hq
    have hrange : k = (k - 1) + 1 := (Nat.sub_add_cancel hk).symm
    rw [hrange]
    exact sum_homogeneousComponent_of_totalDegree_le hdeg

end PolynomialDeRhamComplex

/-! ### 3. Concrete Lowest-Order (`k = 1`) 3D Ciarlet Finite Elements on `tetrahedronCell` -/

section ConcreteTetElements

/-- Construct a vector in `EuclideanSpace ℝ (Fin 3)` from its three real coordinates. -/
@[expose] def vec3 (a b c : ℝ) : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![a, b, c]

theorem vec3_def (a b c : ℝ) : vec3 a b c = WithLp.toLp 2 ![a, b, c] := rfl
@[simp, grind =] theorem vec3_apply_zero (a b c : ℝ) : vec3 a b c 0 = a := rfl
@[simp, grind =] theorem vec3_apply_one (a b c : ℝ) : vec3 a b c 1 = b := rfl
@[simp, grind =] theorem vec3_apply_two (a b c : ℝ) : vec3 a b c 2 = c := rfl

/-- Euclidean inner product formula for `vec3`. -/
@[simp, grind =] theorem inner_vec3 (a₁ b₁ c₁ a₂ b₂ c₂ : ℝ) :
    ⟪vec3 a₁ b₁ c₁, vec3 a₂ b₂ c₂⟫_ℝ = a₁ * a₂ + b₁ * b₂ + c₁ * c₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm, add_assoc]

/-- Pointwise inner-product evaluation functional `u ↦ ⟪u x, t⟫` on 3D vector fields. -/
@[expose] noncomputable def vec3DotAt (x t : Fin 3 → ℝ) :
    ((Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ where
  toFun u := ⟪u x, WithLp.toLp 2 t⟫_ℝ
  map_add' u v := by simp [inner_add_left]
  map_smul' c u := by simp [real_inner_smul_left]

@[simp, grind =] theorem vec3DotAt_apply (x t : Fin 3 → ℝ)
    (u : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) :
    vec3DotAt x t u = ⟪u x, WithLp.toLp 2 t⟫_ℝ := rfl

theorem vec3DotAt_eq_sum (x t : Fin 3 → ℝ)
    (u : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) :
    vec3DotAt x t u = t 0 * u x 0 + t 1 * u x 1 + t 2 * u x 2 := by
  rw [vec3DotAt_apply, PiLp.inner_apply, Fin.sum_univ_three]
  simp

/-- Pointwise scalar evaluation functional `p ↦ p x` on 3D scalar functions. -/
@[expose] def scalarEvalAt (x : Fin 3 → ℝ) : ((Fin 3 → ℝ) → ℝ) →ₗ[ℝ] ℝ where
  toFun p := p x
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp, grind =] theorem scalarEvalAt_apply (x : Fin 3 → ℝ) (p : (Fin 3 → ℝ) → ℝ) :
    scalarEvalAt x p = p x := rfl

private lemma ciarlet_span_props {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    (g : Fin n → (Fin 3 → ℝ) → W)
    (L : Fin n → ((Fin 3 → ℝ) → W) →ₗ[ℝ] ℝ)
    (hinj : ∀ c : Fin n → ℝ,
      (∀ j : Fin n, L j (∑ i : Fin n, c i • g i) = 0) → ∀ i : Fin n, c i = 0) :
    LinearIndependent ℝ g ∧
      Module.finrank ℝ (Submodule.span ℝ (Set.range g)) = n ∧
      Function.Bijective (fun (p : Submodule.span ℝ (Set.range g)) (j : Fin n) ↦
        ((L j).comp (Submodule.span ℝ (Set.range g)).subtype) p) := by
  have hli : LinearIndependent ℝ g := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    refine hinj c fun j ↦ ?_
    rw [hc, map_zero]
  have hfin : Module.finrank ℝ (Submodule.span ℝ (Set.range g)) = n := by
    rw [finrank_span_eq_card hli, Fintype.card_fin]
  let b := Module.Basis.span hli
  have hfin_mod : Module.Finite ℝ (Submodule.span ℝ (Set.range g)) := Module.Finite.of_basis b
  let T : Submodule.span ℝ (Set.range g) →ₗ[ℝ] (Fin n → ℝ) :=
    { toFun := fun p j ↦ L j p.1, map_add' := fun _ _ ↦ by ext; simp,
      map_smul' := fun _ _ ↦ by ext; simp }
  have hTinj : Function.Injective T := by
    rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
    intro p hp
    have hp_val : p.1 = ∑ i : Fin n, b.repr p i • g i := by
      rw [congrArg Subtype.val (b.sum_repr p).symm, Submodule.coe_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [SetLike.val_smul]; exact congrArg (_ • ·) (Module.Basis.coe_span_apply _ i)
    have hcz := hinj (b.repr p) fun j ↦ by
      rw [← hp_val]; exact congrFun (LinearMap.mem_ker.mp hp) j
    exact Subtype.ext (hp_val.trans <| Finset.sum_eq_zero fun i _ ↦ by rw [hcz i, zero_smul])
  have hdim : Module.finrank ℝ (Submodule.span ℝ (Set.range g)) = Module.finrank ℝ (Fin n → ℝ) := by
    rw [hfin, Module.finrank_fin_fun]
  exact ⟨hli, hfin, hTinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp hTinj⟩

private lemma ciarlet_equiv_bijective {n : ℕ} {W : Type*} [AddCommGroup W] [Module ℝ W]
    {V : Submodule ℝ ((Fin 3 → ℝ) → W)} (g : Fin n → (Fin 3 → ℝ) → W)
    (hspan : Submodule.span ℝ (Set.range g) = V)
    (L : Fin n → ((Fin 3 → ℝ) → W) →ₗ[ℝ] ℝ)
    (hinj : ∀ c : Fin n → ℝ,
      (∀ j : Fin n, L j (∑ i : Fin n, c i • g i) = 0) → ∀ i : Fin n, c i = 0) :
    Function.Bijective (fun (p : V) (j : Fin n) ↦ ((L j).comp V.subtype) p) := by
  let e := LinearEquiv.ofEq _ _ hspan
  have hcomp : (fun (p : V) (j : Fin n) ↦ ((L j).comp V.subtype) p) =
      (fun (p : Submodule.span ℝ (Set.range g)) (j : Fin n) ↦
        ((L j).comp (Submodule.span ℝ (Set.range g)).subtype) p) ∘ e.symm := by
    ext p j; rfl
  rw [hcomp]
  exact (ciarlet_span_props g L hinj).2.2.comp e.symm.bijective

/-! #### 3a. Lowest-Order (`P_1`) Scalar Lagrange Element on `tetrahedronCell` -/

/-- The four vertices `v0..v3` of the reference tetrahedron. -/
@[expose] def tetVertex : Fin 4 → (Fin 3 → ℝ)
  | 0 => ![0, 0, 0]
  | 1 => ![1, 0, 0]
  | 2 => ![0, 1, 0]
  | 3 => ![0, 0, 1]

/-- Sub-entity association for the four vertex DOFs of `lagrangeP1Tet`. -/
@[expose] def lagrangeP1TetEntityOf : Fin 4 → TetrahedronEntity
  | 0 => .v0 | 1 => .v1 | 2 => .v2 | 3 => .v3

/-- Ambient point-evaluation functionals at vertices `v0..v3` for `lagrangeP1Tet`. -/
@[expose] def lagrangeP1TetDofFun (i : Fin 4) : ((Fin 3 → ℝ) → ℝ) →ₗ[ℝ] ℝ :=
  scalarEvalAt (tetVertex i)

private def p1TetGen : Fin 4 → (Fin 3 → ℝ) → ℝ
  | 0 => fun _ ↦ 1 | 1 => fun x ↦ x 0 | 2 => fun x ↦ x 1 | 3 => fun x ↦ x 2

private lemma p1TetGen_hinj (c : Fin 4 → ℝ)
    (hzero : ∀ j : Fin 4, lagrangeP1TetDofFun j (∑ i : Fin 4, c i • p1TetGen i) = 0) :
    ∀ i : Fin 4, c i = 0 := by
  intro i
  have h0 := hzero 0; have h1 := hzero 1; have h2 := hzero 2; have h3 := hzero 3
  simp [lagrangeP1TetDofFun, scalarEvalAt, tetVertex, Fin.sum_univ_four, p1TetGen]
    at h0 h1 h2 h3
  fin_cases i <;> dsimp <;> linarith

private lemma span_p1TetGen_eq :
    Submodule.span ℝ (Set.range p1TetGen) = tetrahedronPolySpace 1 := by
  have hle : Submodule.span ℝ (Set.range p1TetGen) ≤ tetrahedronPolySpace 1 := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    · exact Submodule.subset_span ⟨0, 0, 0, by omega, by funext x; simp [p1TetGen]⟩
    · exact Submodule.subset_span ⟨1, 0, 0, by omega, by funext x; simp [p1TetGen]⟩
    · exact Submodule.subset_span ⟨0, 1, 0, by omega, by funext x; simp [p1TetGen]⟩
    · exact Submodule.subset_span ⟨0, 0, 1, by omega, by funext x; simp [p1TetGen]⟩
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_span_eq_card (ciarlet_span_props p1TetGen lagrangeP1TetDofFun p1TetGen_hinj).1,
    Fintype.card_fin]
  exact ((finrank_completePolySpace .tetrahedron 1).trans (by decide)).symm

/-- Unisolvence of the four vertex DOFs on `tetrahedronPolySpace 1`. -/
theorem lagrangeP1TetDual_evalBijective :
    Function.Bijective (fun (p : tetrahedronPolySpace 1) (j : Fin 4) ↦
      ((lagrangeP1TetDofFun j).comp (tetrahedronPolySpace 1).subtype) p) :=
  ciarlet_equiv_bijective p1TetGen span_p1TetGen_eq lagrangeP1TetDofFun p1TetGen_hinj

/-- Ciarlet dual basis for lowest-order (`P_1`) scalar Lagrange on `tetrahedronCell`. -/
@[expose] noncomputable def lagrangeP1TetDual :
    CiarletDualBasis tetrahedronCell (tetrahedronPolySpace 1) where
  dim := 4
  dofs i := (lagrangeP1TetDofFun i).comp (tetrahedronPolySpace 1).subtype
  evalBijective := lagrangeP1TetDual_evalBijective
  entityOf := lagrangeP1TetEntityOf
  dof_local i p q heq := by
    have hv : tetVertex i ∈ tetrahedronCell.entitySet (lagrangeP1TetEntityOf i) := by
      rw [tetrahedronCell_entitySet]
      fin_cases i <;>
        (dsimp [lagrangeP1TetEntityOf, tetVertex]; refine ⟨?_, ?_, ?_⟩ <;> norm_num)
    exact heq hv

/-- Concrete lowest-order (`P_1`) scalar Lagrange Ciarlet finite element on `tetrahedronCell`. -/
@[expose] noncomputable def lagrangeP1Tet : CiarletElement 3 ℝ where
  cell := tetrahedronCell
  space := tetrahedronPolySpace 1
  dual := lagrangeP1TetDual

@[simp] theorem lagrangeP1Tet_cell : lagrangeP1Tet.cell = tetrahedronCell := rfl
@[simp] theorem lagrangeP1Tet_space : lagrangeP1Tet.space = tetrahedronPolySpace 1 := rfl
@[simp] theorem lagrangeP1Tet_dual : lagrangeP1Tet.dual = lagrangeP1TetDual := rfl
theorem finrank_lagrangeP1Tet_space : Module.finrank ℝ lagrangeP1Tet.space = 4 :=
  (finrank_completePolySpace .tetrahedron 1).trans (by decide)
theorem lagrangeP1Tet_dual_dim : lagrangeP1Tet.dual.dim = 4 := rfl

/-! #### 3b. Lowest-Order (`N_1^1`) First-Kind Nédélec Element on `tetrahedronCell` -/

/-- The six spanning generators `e_0, e_1, e_2, (0, -z, y), (z, 0, -x), (-y, x, 0)` of the
lowest-order first-kind Nédélec space on `tetrahedronCell`. -/
@[expose] def nedelec1TetGen : Fin 6 → (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)
  | 0 => fun _ ↦ vec3 1 0 0
  | 1 => fun _ ↦ vec3 0 1 0
  | 2 => fun _ ↦ vec3 0 0 1
  | 3 => fun x ↦ vec3 0 (-x 2) (x 1)
  | 4 => fun x ↦ vec3 (x 2) 0 (-x 0)
  | 5 => fun x ↦ vec3 (-x 1) (x 0) 0

/-- The 6-dimensional lowest-order first-kind Nédélec space `N_1^1` on `tetrahedronCell`. -/
@[expose] def nedelec1TetSpace : Submodule ℝ ((Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ (Set.range nedelec1TetGen)

theorem nedelec1TetSpace_def :
    nedelec1TetSpace = Submodule.span ℝ (Set.range nedelec1TetGen) := rfl

/-- Sub-entity association for the six edge DOFs of `nedelec1Tet`. -/
@[expose] def nedelec1TetEntityOf : Fin 6 → TetrahedronEntity
  | 0 => .e0 | 1 => .e1 | 2 => .e2 | 3 => .e3 | 4 => .e4 | 5 => .e5

/-- Midpoints of edges `e0..e5` of `tetrahedronCell`. -/
@[expose] noncomputable def nedelec1TetMidpoint : Fin 6 → (Fin 3 → ℝ)
  | 0 => ![0, 1 / 2, 1 / 2]
  | 1 => ![1 / 2, 0, 1 / 2]
  | 2 => ![1 / 2, 1 / 2, 0]
  | 3 => ![0, 0, 1 / 2]
  | 4 => ![0, 1 / 2, 0]
  | 5 => ![1 / 2, 0, 0]

/-- Edge tangent vectors `v_b - v_a` along edges `e0..e5` (`(v2,v3), (v1,v3), (v1,v2),
(v0,v3), (v0,v2), (v0,v1)`). -/
@[expose] def nedelec1TetTangent : Fin 6 → (Fin 3 → ℝ)
  | 0 => tetVertex 3 - tetVertex 2
  | 1 => tetVertex 3 - tetVertex 1
  | 2 => tetVertex 2 - tetVertex 1
  | 3 => tetVertex 3 - tetVertex 0
  | 4 => tetVertex 2 - tetVertex 0
  | 5 => tetVertex 1 - tetVertex 0

/-- Ambient tangential evaluation functionals at edge midpoints for `nedelec1Tet`. -/
@[expose] noncomputable def nedelec1TetDofFun (i : Fin 6) :
    ((Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ :=
  vec3DotAt (nedelec1TetMidpoint i) (nedelec1TetTangent i)

private lemma nedelec1Tet_span_props :
    LinearIndependent ℝ nedelec1TetGen ∧
      Module.finrank ℝ nedelec1TetSpace = 6 ∧
      Function.Bijective (fun (p : nedelec1TetSpace) (j : Fin 6) ↦
        ((nedelec1TetDofFun j).comp nedelec1TetSpace.subtype) p) := by
  have hsum (x t : Fin 3 → ℝ) (c : Fin 6 → ℝ) :
      vec3DotAt x t (∑ i : Fin 6, c i • nedelec1TetGen i) =
        ∑ i : Fin 6, c i * vec3DotAt x t (nedelec1TetGen i) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, smul_eq_mul]
  refine ciarlet_span_props nedelec1TetGen nedelec1TetDofFun fun c hzero i ↦ ?_
  have h0 := hzero 0; have h1 := hzero 1; have h2 := hzero 2
  have h3 := hzero 3; have h4 := hzero 4; have h5 := hzero 5
  rw [nedelec1TetDofFun, hsum, Fin.sum_univ_six] at h0 h1 h2 h3 h4 h5
  simp only [nedelec1TetMidpoint, nedelec1TetTangent, tetVertex, vec3DotAt_eq_sum,
    nedelec1TetGen, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
    Pi.sub_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    at h0 h1 h2 h3 h4 h5
  norm_num at h0 h1 h2 h3 h4 h5
  fin_cases i <;> dsimp <;> linarith

/-- The six Nédélec generators `nedelec1TetGen` are linearly independent over `ℝ`. -/
theorem linearIndependent_nedelec1TetGen : LinearIndependent ℝ nedelec1TetGen :=
  nedelec1Tet_span_props.1

/-- The lowest-order Nédélec space `nedelec1TetSpace` has dimension `6`. -/
theorem finrank_nedelec1TetSpace : Module.finrank ℝ nedelec1TetSpace = 6 :=
  nedelec1Tet_span_props.2.1

/-- Unisolvence of the six edge DOFs on `nedelec1TetSpace`. -/
theorem nedelec1TetDual_evalBijective :
    Function.Bijective (fun (p : nedelec1TetSpace) (j : Fin 6) ↦
      ((nedelec1TetDofFun j).comp nedelec1TetSpace.subtype) p) :=
  nedelec1Tet_span_props.2.2

/-- Ciarlet dual basis for lowest-order first-kind Nédélec on `tetrahedronCell`. -/
@[expose]
noncomputable def nedelec1TetDual : CiarletDualBasis tetrahedronCell nedelec1TetSpace where
  dim := 6
  dofs i := (nedelec1TetDofFun i).comp nedelec1TetSpace.subtype
  evalBijective := nedelec1TetDual_evalBijective
  entityOf := nedelec1TetEntityOf
  dof_local i p q heq := by
    have hmid : nedelec1TetMidpoint i ∈ tetrahedronCell.entitySet (nedelec1TetEntityOf i) := by
      rw [tetrahedronCell_entitySet]
      fin_cases i <;>
        (dsimp [nedelec1TetEntityOf, nedelec1TetMidpoint]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num)
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, nedelec1TetDofFun, vec3DotAt_apply,
      heq hmid]

/-- Concrete lowest-order first-kind Nédélec Ciarlet finite element on `tetrahedronCell`. -/
@[expose] noncomputable def nedelec1Tet : CiarletElement 3 (EuclideanSpace ℝ (Fin 3)) where
  cell := tetrahedronCell
  space := nedelec1TetSpace
  dual := nedelec1TetDual

@[simp] theorem nedelec1Tet_cell : nedelec1Tet.cell = tetrahedronCell := rfl
@[simp] theorem nedelec1Tet_space : nedelec1Tet.space = nedelec1TetSpace := rfl
@[simp] theorem nedelec1Tet_dual : nedelec1Tet.dual = nedelec1TetDual := rfl
theorem finrank_nedelec1Tet_space : Module.finrank ℝ nedelec1Tet.space = 6 :=
  finrank_nedelec1TetSpace
theorem nedelec1Tet_dual_dim : nedelec1Tet.dual.dim = 6 := rfl

/-! #### 3c. Lowest-Order (`RT_1`) Raviart–Thomas Element on `tetrahedronCell` -/

/-- The four spanning generators `(1, 0, 0), (0, 1, 0), (0, 0, 1), (x, y, z)` of the lowest-order
Raviart–Thomas space on `tetrahedronCell`. -/
@[expose] def rtTetGen : Fin 4 → (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)
  | 0 => fun _ ↦ vec3 1 0 0
  | 1 => fun _ ↦ vec3 0 1 0
  | 2 => fun _ ↦ vec3 0 0 1
  | 3 => fun x ↦ vec3 (x 0) (x 1) (x 2)

/-- The 4-dimensional lowest-order Raviart–Thomas space `RT_1` on `tetrahedronCell`. -/
@[expose] def rtTetSpace : Submodule ℝ ((Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) :=
  Submodule.span ℝ (Set.range rtTetGen)

theorem rtTetSpace_def : rtTetSpace = Submodule.span ℝ (Set.range rtTetGen) := rfl

/-- Sub-entity association for the four face DOFs of `rt1Tet`. -/
@[expose] def rt1TetEntityOf : Fin 4 → TetrahedronEntity
  | 0 => .f0 | 1 => .f1 | 2 => .f2 | 3 => .f3

/-- Centroids of faces `f0..f3` of `tetrahedronCell`. -/
@[expose] noncomputable def rt1TetCentroid : Fin 4 → (Fin 3 → ℝ)
  | 0 => ![1 / 3, 1 / 3, 1 / 3]
  | 1 => ![0, 1 / 3, 1 / 3]
  | 2 => ![1 / 3, 0, 1 / 3]
  | 3 => ![1 / 3, 1 / 3, 0]

/-- Outward normal vectors `(1, 1, 1), (-1, 0, 0), (0, -1, 0), (0, 0, -1)` on faces `f0..f3`. -/
@[expose] def rt1TetNormal : Fin 4 → (Fin 3 → ℝ)
  | 0 => ![1, 1, 1]
  | 1 => ![-1, 0, 0]
  | 2 => ![0, -1, 0]
  | 3 => ![0, 0, -1]

/-- Ambient normal evaluation functionals at face centroids for `rt1Tet`. -/
@[expose] noncomputable def rt1TetDofFun (i : Fin 4) :
    ((Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) →ₗ[ℝ] ℝ :=
  vec3DotAt (rt1TetCentroid i) (rt1TetNormal i)

private lemma rt1Tet_span_props :
    LinearIndependent ℝ rtTetGen ∧
      Module.finrank ℝ rtTetSpace = 4 ∧
      Function.Bijective (fun (p : rtTetSpace) (j : Fin 4) ↦
        ((rt1TetDofFun j).comp rtTetSpace.subtype) p) := by
  have hsum (x t : Fin 3 → ℝ) (c : Fin 4 → ℝ) :
      vec3DotAt x t (∑ i : Fin 4, c i • rtTetGen i) =
        ∑ i : Fin 4, c i * vec3DotAt x t (rtTetGen i) := by
    rw [map_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [map_smul, smul_eq_mul]
  refine ciarlet_span_props rtTetGen rt1TetDofFun fun c hzero i ↦ ?_
  have h0 := hzero 0; have h1 := hzero 1; have h2 := hzero 2; have h3 := hzero 3
  rw [rt1TetDofFun, hsum, Fin.sum_univ_four] at h0 h1 h2 h3
  simp only [rt1TetCentroid, rt1TetNormal, vec3DotAt_eq_sum,
    rtTetGen, vec3_apply_zero, vec3_apply_one, vec3_apply_two,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h0 h1 h2 h3
  norm_num at h0 h1 h2 h3
  fin_cases i <;> dsimp <;> linarith

/-- The four Raviart–Thomas generators `rtTetGen` are linearly independent over `ℝ`. -/
theorem linearIndependent_rtTetGen : LinearIndependent ℝ rtTetGen :=
  rt1Tet_span_props.1

/-- The lowest-order Raviart–Thomas space `rtTetSpace` has dimension `4`. -/
theorem finrank_rtTetSpace : Module.finrank ℝ rtTetSpace = 4 :=
  rt1Tet_span_props.2.1

/-- Unisolvence of the four face DOFs on `rtTetSpace`. -/
theorem rt1TetDual_evalBijective :
    Function.Bijective (fun (p : rtTetSpace) (j : Fin 4) ↦
      ((rt1TetDofFun j).comp rtTetSpace.subtype) p) :=
  rt1Tet_span_props.2.2

/-- Ciarlet dual basis for lowest-order Raviart–Thomas on `tetrahedronCell`. -/
@[expose] noncomputable def rt1TetDual : CiarletDualBasis tetrahedronCell rtTetSpace where
  dim := 4
  dofs i := (rt1TetDofFun i).comp rtTetSpace.subtype
  evalBijective := rt1TetDual_evalBijective
  entityOf := rt1TetEntityOf
  dof_local i p q heq := by
    have hcent : rt1TetCentroid i ∈ tetrahedronCell.entitySet (rt1TetEntityOf i) := by
      rw [tetrahedronCell_entitySet]
      fin_cases i <;>
        (dsimp [rt1TetEntityOf, rt1TetCentroid]; refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num)
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, rt1TetDofFun, vec3DotAt_apply,
      heq hcent]

/-- Concrete lowest-order Raviart–Thomas Ciarlet finite element on `tetrahedronCell`. -/
@[expose] noncomputable def rt1Tet : CiarletElement 3 (EuclideanSpace ℝ (Fin 3)) where
  cell := tetrahedronCell
  space := rtTetSpace
  dual := rt1TetDual

@[simp] theorem rt1Tet_cell : rt1Tet.cell = tetrahedronCell := rfl
@[simp] theorem rt1Tet_space : rt1Tet.space = rtTetSpace := rfl
@[simp] theorem rt1Tet_dual : rt1Tet.dual = rt1TetDual := rfl

theorem finrank_rt1Tet_space : Module.finrank ℝ rt1Tet.space = 4 := finrank_rtTetSpace
theorem rt1Tet_dual_dim : rt1Tet.dual.dim = 4 := rfl

/-! #### 3d. Lowest-Order (`DG_0`) Discontinuous Lagrange Element on `tetrahedronCell` -/

/-- Ambient centroid evaluation functional at `(1/4, 1/4, 1/4)` for `dg0Tet`. -/
@[expose] noncomputable def dg0TetDofFun (_ : Fin 1) : ((Fin 3 → ℝ) → ℝ) →ₗ[ℝ] ℝ :=
  scalarEvalAt ![1 / 4, 1 / 4, 1 / 4]

private def dg0TetGen : Fin 1 → (Fin 3 → ℝ) → ℝ
  | 0 => fun _ ↦ 1

private lemma dg0TetGen_hinj (c : Fin 1 → ℝ)
    (hzero : ∀ j : Fin 1, dg0TetDofFun j (∑ i : Fin 1, c i • dg0TetGen i) = 0) :
    ∀ i : Fin 1, c i = 0 := by
  intro i
  have h0 := hzero 0
  simp only [dg0TetDofFun, scalarEvalAt_apply, Fin.sum_univ_one] at h0
  rcases i with ⟨_ | i, hi⟩
  · change c ⟨0, hi⟩ * (1 : ℝ) = 0 at h0; linarith
  · omega

private lemma span_dg0TetGen_eq :
    Submodule.span ℝ (Set.range dg0TetGen) = tetrahedronPolySpace 0 := by
  have hle : Submodule.span ℝ (Set.range dg0TetGen) ≤ tetrahedronPolySpace 0 := by
    rw [Submodule.span_le]; rintro _ ⟨i, rfl⟩; fin_cases i
    exact Submodule.subset_span ⟨0, 0, 0, le_rfl, by funext x; simp [dg0TetGen]⟩
  refine Submodule.eq_of_le_of_finrank_eq hle ?_
  rw [finrank_span_eq_card (ciarlet_span_props dg0TetGen dg0TetDofFun dg0TetGen_hinj).1,
    Fintype.card_fin]
  exact ((finrank_completePolySpace .tetrahedron 0).trans (by decide)).symm

/-- Unisolvence of the cell centroid DOF on `tetrahedronPolySpace 0`. -/
theorem dg0TetDual_evalBijective :
    Function.Bijective (fun (p : tetrahedronPolySpace 0) (j : Fin 1) ↦
      ((dg0TetDofFun j).comp (tetrahedronPolySpace 0).subtype) p) :=
  ciarlet_equiv_bijective dg0TetGen span_dg0TetGen_eq dg0TetDofFun dg0TetGen_hinj

/-- Ciarlet dual basis for lowest-order (`DG_0`) discontinuous Lagrange on `tetrahedronCell`. -/
@[expose]
noncomputable def dg0TetDual : CiarletDualBasis tetrahedronCell (tetrahedronPolySpace 0) where
  dim := 1
  dofs i := (dg0TetDofFun i).comp (tetrahedronPolySpace 0).subtype
  evalBijective := dg0TetDual_evalBijective
  entityOf _ := .vol0
  dof_local i p q heq := by
    have hcent : ![(1 : ℝ) / 4, 1 / 4, 1 / 4] ∈ tetrahedronCell.entitySet .vol0 := by
      rw [tetrahedronCell_entitySet]
      refine ⟨?_, ?_, ?_, ?_⟩ <;> norm_num
    simp only [LinearMap.comp_apply, Submodule.coe_subtype, dg0TetDofFun, scalarEvalAt_apply,
      heq hcent]

/-- Concrete lowest-order (`DG_0`) discontinuous Lagrange Ciarlet element on `tetrahedronCell`. -/
@[expose] noncomputable def dg0Tet : CiarletElement 3 ℝ where
  cell := tetrahedronCell
  space := tetrahedronPolySpace 0
  dual := dg0TetDual

@[simp] theorem dg0Tet_cell : dg0Tet.cell = tetrahedronCell := rfl
@[simp] theorem dg0Tet_space : dg0Tet.space = tetrahedronPolySpace 0 := rfl
@[simp] theorem dg0Tet_dual : dg0Tet.dual = dg0TetDual := rfl
theorem finrank_dg0Tet_space : Module.finrank ℝ dg0Tet.space = 1 :=
  (finrank_completePolySpace .tetrahedron 0).trans (by decide)
theorem dg0Tet_dual_dim : dg0Tet.dual.dim = 1 := rfl

end ConcreteTetElements

/-! ### 4. Polynomial-to-Function Isomorphisms and Concrete `k = 1` Discrete Complex -/

section ConcreteDiscreteComplex

/-- Evaluation linear map from scalar polynomials `Poly3` to scalar functions `(Fin 3 → ℝ) → ℝ`. -/
@[expose] noncomputable def evalPoly3 : Poly3 →ₗ[ℝ] ((Fin 3 → ℝ) → ℝ) :=
  MvPolynomial.evalFunLM (AffineEquiv.refl ℝ (Fin 3 → ℝ))
theorem evalPoly3_def : evalPoly3 = MvPolynomial.evalFunLM (AffineEquiv.refl ℝ (Fin 3 → ℝ)) := rfl
@[simp, grind =] theorem evalPoly3_apply (p : Poly3) (x : Fin 3 → ℝ) :
    evalPoly3 p x = MvPolynomial.eval x p := rfl
theorem evalPoly3_injective : Function.Injective evalPoly3 :=
  MvPolynomial.evalFunLM_injective (AffineEquiv.refl ℝ (Fin 3 → ℝ))

/-- Evaluation linear map from polynomial vector fields `PolyVec3` to vector fields
`(Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)`. -/
@[expose]
noncomputable def evalPolyVec3 : PolyVec3 →ₗ[ℝ] ((Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) where
  toFun v x := WithLp.toLp 2 (fun i ↦ MvPolynomial.eval x (v i))
  map_add' u v := by ext x i; simp
  map_smul' c v := by ext x i; simp
theorem evalPolyVec3_def (v : PolyVec3) :
    evalPolyVec3 v = fun x ↦ WithLp.toLp 2 (fun i ↦ MvPolynomial.eval x (v i)) := rfl
@[simp, grind =] theorem evalPolyVec3_apply (v : PolyVec3) (x : Fin 3 → ℝ) :
    evalPolyVec3 v x = WithLp.toLp 2 (fun i ↦ MvPolynomial.eval x (v i)) := rfl

theorem evalPolyVec3_injective : Function.Injective evalPolyVec3 := by
  intro u v huv
  funext i
  refine evalPoly3_injective (funext fun x ↦ ?_)
  exact congrArg (fun f : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3) ↦ f x i) huv

/-- Image of `lagrange3DPolySpace k` under `evalPoly3` is `tetrahedronPolySpace k`. -/
theorem map_evalPoly3_lagrange3DPolySpace (k : ℕ) :
    (lagrange3DPolySpace k).map evalPoly3 = tetrahedronPolySpace k := by
  have h1 := completePolySpace_eq_polyFunSubmodule .tetrahedron k
  have h2 := Module.polyFunSubmodule_eq_evalFunSubmodule (AffineEquiv.refl ℝ (Fin 3 → ℝ)) k
  exact (h1.trans h2).symm

/-- Image of `dg3DPolySpace 1` under `evalPoly3` is `tetrahedronPolySpace 0`. -/
theorem map_evalPoly3_dg3DPolySpace_one :
    (dg3DPolySpace 1).map evalPoly3 = tetrahedronPolySpace 0 :=
  map_evalPoly3_lagrange3DPolySpace 0

private lemma eq_C_coeff_zero_of_mem_restrictTotalDegree_zero {p : Poly3}
    (hp : p ∈ MvPolynomial.restrictTotalDegree (Fin 3) ℝ 0) :
    p = MvPolynomial.C (p.coeff 0) := by
  have h := MvPolynomial.homogeneousComponent_of_mem (m := 0) (n := 0)
    ((MvPolynomial.mem_homogeneousSubmodule 0 p).mpr
      ((MvPolynomial.totalDegree_zero_iff_isHomogeneous (Fin 3)).mp
        (Nat.le_zero.mp ((MvPolynomial.mem_restrictTotalDegree (Fin 3) 0 p).mp hp))))
  simpa [MvPolynomial.homogeneousComponent_zero] using h.symm

private lemma eq_C_coeff_zero_of_mem_homogeneousSubmodule_zero {p : Poly3}
    (hp : p ∈ MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 0) :
    p = MvPolynomial.C (p.coeff 0) := by
  have h := MvPolynomial.homogeneousComponent_of_mem (m := 0) (n := 0) hp
  simpa [MvPolynomial.homogeneousComponent_zero] using h.symm

private noncomputable def polyBasisVec3 : Fin 3 → PolyVec3
  | 0 => ![1, 0, 0] | 1 => ![0, 1, 0] | 2 => ![0, 0, 1]

private lemma vec_eq_sum_polyBasisVec3 {v : PolyVec3}
    (hc : ∀ i : Fin 3, ∃ c : ℝ, v i = MvPolynomial.C c) :
    ∃ c : Fin 3 → ℝ, v = ∑ i : Fin 3, c i • polyBasisVec3 i := by
  choose c hc using hc
  refine ⟨c, ?_⟩
  funext j
  rw [Finset.sum_apply, Fin.sum_univ_three]
  fin_cases j <;> simp [hc, polyBasisVec3, MvPolynomial.smul_eq_C_mul]

private lemma polyBasisVec3_mem_localBDM_zero (i : Fin 3) :
    polyBasisVec3 i ∈ localBDMSpace 3 0 :=
  mem_localBDMSpace_iff.mpr fun j ↦ by
    fin_cases i <;> fin_cases j <;> simp [polyBasisVec3]

private lemma polyBasisVec3_mem_pi_homog (i : Fin 3) :
    polyBasisVec3 i ∈ Submodule.pi Set.univ fun _ ↦ MvPolynomial.homogeneousSubmodule (Fin 3) ℝ 0 :=
  Submodule.mem_pi.mpr fun j _ ↦
    (MvPolynomial.mem_homogeneousSubmodule 0 _).mpr (by
      fin_cases i <;> fin_cases j <;>
        simp [polyBasisVec3, MvPolynomial.isHomogeneous_one, MvPolynomial.isHomogeneous_zero])

private lemma evalPolyVec3_pb_ned (i : Fin 3) :
    evalPolyVec3 (polyBasisVec3 i) = nedelec1TetGen ⟨i.1, by omega⟩ := by
  funext x; ext j; fin_cases i <;> fin_cases j <;> simp [polyBasisVec3, nedelec1TetGen, vec3]

private lemma evalPolyVec3_neg_cross_pb (i : Fin 3) :
    evalPolyVec3 (-koszulCross3 (polyBasisVec3 i)) = nedelec1TetGen ⟨i.1 + 3, by omega⟩ := by
  funext x; ext j; fin_cases i <;> fin_cases j <;> simp [polyBasisVec3, nedelec1TetGen, vec3]

private lemma evalPolyVec3_pb_rt (i : Fin 3) :
    evalPolyVec3 (polyBasisVec3 i) = rtTetGen ⟨i.1, by omega⟩ := by
  funext x; ext j; fin_cases i <;> fin_cases j <;> simp [polyBasisVec3, rtTetGen, vec3]

/-- Image of `nedelec13DPolySpace 1` under `evalPolyVec3` is `nedelec1TetSpace`. -/
theorem map_evalPolyVec3_nedelec13DPolySpace_one :
    (nedelec13DPolySpace 1).map evalPolyVec3 = nedelec1TetSpace := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, nedelec13DPolySpace_def, sup_le_iff]
    refine ⟨?_, ?_⟩
    · intro a ha
      rw [Submodule.mem_comap]
      obtain ⟨c, rfl⟩ := vec_eq_sum_polyBasisVec3 fun i ↦
        ⟨(a i).coeff 0, eq_C_coeff_zero_of_mem_restrictTotalDegree_zero
          ((MvPolynomial.mem_restrictTotalDegree (Fin 3) 0 (a i)).mpr
            (mem_localBDMSpace_iff.mp ha i))⟩
      rw [map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul]
      exact Submodule.smul_mem _ (c i)
        (Submodule.subset_span ⟨⟨i.1, by omega⟩, (evalPolyVec3_pb_ned i).symm⟩)
    · rw [Submodule.map_le_iff_le_comap]
      intro q hq
      rw [Submodule.mem_comap, Submodule.mem_comap]
      obtain ⟨c, rfl⟩ := vec_eq_sum_polyBasisVec3 fun i ↦
        ⟨(q i).coeff 0, eq_C_coeff_zero_of_mem_homogeneousSubmodule_zero
          (Submodule.mem_pi.mp hq i (Set.mem_univ i))⟩
      rw [map_sum, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul, map_smul, ← neg_neg (evalPolyVec3 _), ← map_neg]
      exact Submodule.smul_mem _ (c i) (Submodule.neg_mem _
        (Submodule.subset_span ⟨⟨i.1 + 3, by omega⟩, (evalPolyVec3_neg_cross_pb i).symm⟩))
  · rw [nedelec1TetSpace_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    have hmem : ∀ j : Fin 3, -koszulCross3 (polyBasisVec3 j) ∈ nedelec13DPolySpace 1 := fun j ↦
      Submodule.neg_mem _
        (Submodule.mem_sup_right ⟨polyBasisVec3 j, polyBasisVec3_mem_pi_homog j, rfl⟩)
    rcases i with ⟨_ | _ | _ | _ | _ | _ | i, hi⟩
    · exact ⟨polyBasisVec3 0, Submodule.mem_sup_left (polyBasisVec3_mem_localBDM_zero 0),
        evalPolyVec3_pb_ned 0⟩
    · exact ⟨polyBasisVec3 1, Submodule.mem_sup_left (polyBasisVec3_mem_localBDM_zero 1),
        evalPolyVec3_pb_ned 1⟩
    · exact ⟨polyBasisVec3 2, Submodule.mem_sup_left (polyBasisVec3_mem_localBDM_zero 2),
        evalPolyVec3_pb_ned 2⟩
    · exact ⟨-koszulCross3 (polyBasisVec3 0), hmem 0, evalPolyVec3_neg_cross_pb 0⟩
    · exact ⟨-koszulCross3 (polyBasisVec3 1), hmem 1, evalPolyVec3_neg_cross_pb 1⟩
    · exact ⟨-koszulCross3 (polyBasisVec3 2), hmem 2, evalPolyVec3_neg_cross_pb 2⟩
    · omega

/-- Image of `FiniteElement.localRTSpace 3 0` under `evalPolyVec3` is `rtTetSpace`. -/
theorem map_evalPolyVec3_localRTSpace_zero :
    (localRTSpace 3 0).map evalPolyVec3 = rtTetSpace := by
  apply le_antisymm
  · rw [Submodule.map_le_iff_le_comap, localRTSpace_def, sup_le_iff]
    refine ⟨?_, ?_⟩
    · intro a ha
      rw [Submodule.mem_comap]
      obtain ⟨c, rfl⟩ := vec_eq_sum_polyBasisVec3 fun i ↦
        ⟨(a i).coeff 0, eq_C_coeff_zero_of_mem_restrictTotalDegree_zero
          ((MvPolynomial.mem_restrictTotalDegree (Fin 3) 0 (a i)).mpr
            (mem_localBDMSpace_iff.mp ha i))⟩
      rw [map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul]
      exact Submodule.smul_mem _ (c i)
        (Submodule.subset_span ⟨⟨i.1, by omega⟩, (evalPolyVec3_pb_rt i).symm⟩)
    · rw [Submodule.map_le_iff_le_comap]
      intro q hq
      rw [Submodule.mem_comap, Submodule.mem_comap]
      have hqC : q = (q.coeff 0) • (1 : Poly3) := by
        conv_lhs => rw [eq_C_coeff_zero_of_mem_homogeneousSubmodule_zero hq]
        simp [MvPolynomial.smul_eq_C_mul]
      rw [hqC, map_smul, map_smul]
      refine Submodule.smul_mem _ (q.coeff 0) (Submodule.subset_span ⟨3, ?_⟩)
      funext x; ext j; fin_cases j <;> simp [rtTetGen, vec3]
  · rw [rtTetSpace_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    rcases i with ⟨_ | _ | _ | _ | i, hi⟩
    · exact ⟨polyBasisVec3 0, Submodule.mem_sup_left (polyBasisVec3_mem_localBDM_zero 0),
        evalPolyVec3_pb_rt 0⟩
    · exact ⟨polyBasisVec3 1, Submodule.mem_sup_left (polyBasisVec3_mem_localBDM_zero 1),
        evalPolyVec3_pb_rt 1⟩
    · exact ⟨polyBasisVec3 2, Submodule.mem_sup_left (polyBasisVec3_mem_localBDM_zero 2),
        evalPolyVec3_pb_rt 2⟩
    · refine ⟨polyMulX 1, Submodule.mem_sup_right ⟨1,
        (MvPolynomial.mem_homogeneousSubmodule 0 (1 : Poly3)).mpr
          (MvPolynomial.isHomogeneous_one (Fin 3) ℝ), rfl⟩, ?_⟩
      funext x; ext j; fin_cases j <;> simp [rtTetGen, vec3]
    · omega

/-- Linear equivalence `lagrange3DPolySpace 1 ≃ₗ[ℝ] lagrangeP1Tet.space`. -/
@[expose]
noncomputable def lagrange3DPolySpaceOneEquiv : lagrange3DPolySpace 1 ≃ₗ[ℝ] lagrangeP1Tet.space :=
  (Submodule.equivMapOfInjective evalPoly3 evalPoly3_injective (lagrange3DPolySpace 1)).trans
    (LinearEquiv.ofEq _ _ (map_evalPoly3_lagrange3DPolySpace 1))

/-- Linear equivalence `nedelec13DPolySpace 1 ≃ₗ[ℝ] nedelec1Tet.space`. -/
@[expose]
noncomputable def nedelec13DPolySpaceOneEquiv : nedelec13DPolySpace 1 ≃ₗ[ℝ] nedelec1Tet.space :=
  (Submodule.equivMapOfInjective evalPolyVec3 evalPolyVec3_injective (nedelec13DPolySpace 1)).trans
    (LinearEquiv.ofEq _ _ map_evalPolyVec3_nedelec13DPolySpace_one)

/-- Linear equivalence `localRTSpace 3 0 ≃ₗ[ℝ] rt1Tet.space`. -/
@[expose] noncomputable def localRTSpaceZeroEquiv : localRTSpace 3 0 ≃ₗ[ℝ] rt1Tet.space :=
  (Submodule.equivMapOfInjective evalPolyVec3 evalPolyVec3_injective (localRTSpace 3 0)).trans
    (LinearEquiv.ofEq _ _ map_evalPolyVec3_localRTSpace_zero)

/-- Linear equivalence `dg3DPolySpace 1 ≃ₗ[ℝ] dg0Tet.space`. -/
@[expose] noncomputable def dg3DPolySpaceOneEquiv : dg3DPolySpace 1 ≃ₗ[ℝ] dg0Tet.space :=
  (Submodule.equivMapOfInjective evalPoly3 evalPoly3_injective (dg3DPolySpace 1)).trans
    (LinearEquiv.ofEq _ _ map_evalPoly3_dg3DPolySpace_one)

theorem coe_lagrange3DPolySpaceOneEquiv_apply (p : lagrange3DPolySpace 1) :
    (lagrange3DPolySpaceOneEquiv p : (Fin 3 → ℝ) → ℝ) = evalPoly3 p.1 := rfl
theorem coe_nedelec13DPolySpaceOneEquiv_apply (v : nedelec13DPolySpace 1) :
    (nedelec13DPolySpaceOneEquiv v : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) =
      evalPolyVec3 v.1 := rfl
theorem coe_localRTSpaceZeroEquiv_apply (v : localRTSpace 3 0) :
    (localRTSpaceZeroEquiv v : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) = evalPolyVec3 v.1 := rfl
theorem coe_dg3DPolySpaceOneEquiv_apply (q : dg3DPolySpace 1) :
    (dg3DPolySpaceOneEquiv q : (Fin 3 → ℝ) → ℝ) = evalPoly3 q.1 := rfl

theorem finrank_nedelec13DPolySpace_one : Module.finrank ℝ (nedelec13DPolySpace 1) = 6 := by
  rw [nedelec13DPolySpaceOneEquiv.finrank_eq, finrank_nedelec1Tet_space]
theorem finrank_localRTSpace_zero : Module.finrank ℝ (localRTSpace 3 0) = 4 := by
  rw [localRTSpaceZeroEquiv.finrank_eq, finrank_rt1Tet_space]

/-- Restricted polynomial gradient `∇ : lagrange3DPolySpace k →ₗ[ℝ] nedelec13DPolySpace k`. -/
@[expose] noncomputable def polyGrad3Restricted (k : ℕ) (hk : 1 ≤ k) :
    lagrange3DPolySpace k →ₗ[ℝ] nedelec13DPolySpace k where
  toFun p := ⟨polyGrad3 p.1, polyGrad3_mem_nedelec13DPolySpace hk p.2⟩
  map_add' p q := Subtype.ext (map_add polyGrad3 p.1 q.1)
  map_smul' c p := Subtype.ext (map_smul polyGrad3 c p.1)

/-- Restricted polynomial curl `∇× : nedelec13DPolySpace k →ₗ[ℝ] localRTSpace 3 (k - 1)`. -/
@[expose] noncomputable def polyCurl3Restricted (k : ℕ) (hk : 1 ≤ k) :
    nedelec13DPolySpace k →ₗ[ℝ] localRTSpace 3 (k - 1) where
  toFun v := ⟨polyCurl3 v.1, polyCurl3_mem_localRTSpace hk v.2⟩
  map_add' u v := Subtype.ext (map_add polyCurl3 u.1 v.1)
  map_smul' c v := Subtype.ext (map_smul polyCurl3 c v.1)

/-- Restricted polynomial divergence `∇· : localRTSpace 3 (k - 1) →ₗ[ℝ] dg3DPolySpace k`. -/
@[expose] noncomputable def polyDiv3Restricted (k : ℕ) :
    localRTSpace 3 (k - 1) →ₗ[ℝ] dg3DPolySpace k where
  toFun v := ⟨polyDiv v.1, polyDiv_mem_restrictTotalDegree_of_mem_localRTSpace v.2⟩
  map_add' u v := Subtype.ext (map_add polyDiv u.1 v.1)
  map_smul' c v := Subtype.ext (map_smul polyDiv c v.1)

/-- Concrete `k = 1` discrete gradient `∇ : lagrangeP1Tet.space →ₗ[ℝ] nedelec1Tet.space`. -/
@[expose] noncomputable def tetGradP1 : lagrangeP1Tet.space →ₗ[ℝ] nedelec1Tet.space :=
  nedelec13DPolySpaceOneEquiv.toLinearMap.comp
    ((polyGrad3Restricted 1 le_rfl).comp lagrange3DPolySpaceOneEquiv.symm.toLinearMap)

/-- Concrete `k = 1` discrete curl `∇× : nedelec1Tet.space →ₗ[ℝ] rt1Tet.space`. -/
@[expose] noncomputable def tetCurl1 : nedelec1Tet.space →ₗ[ℝ] rt1Tet.space :=
  localRTSpaceZeroEquiv.toLinearMap.comp
    ((polyCurl3Restricted 1 le_rfl).comp nedelec13DPolySpaceOneEquiv.symm.toLinearMap)

/-- Concrete `k = 1` discrete divergence `∇· : rt1Tet.space →ₗ[ℝ] dg0Tet.space`. -/
@[expose] noncomputable def tetDiv1 : rt1Tet.space →ₗ[ℝ] dg0Tet.space :=
  dg3DPolySpaceOneEquiv.toLinearMap.comp
    ((polyDiv3Restricted 1).comp localRTSpaceZeroEquiv.symm.toLinearMap)

theorem tetGradP1_evalPoly3 (p : lagrange3DPolySpace 1) :
    (tetGradP1 (lagrange3DPolySpaceOneEquiv p) : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) =
      evalPolyVec3 (polyGrad3 p.1) := by
  dsimp only [tetGradP1, polyGrad3Restricted, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.symm_apply_apply]; rfl
theorem tetCurl1_evalPolyVec3 (v : nedelec13DPolySpace 1) :
    (tetCurl1 (nedelec13DPolySpaceOneEquiv v) : (Fin 3 → ℝ) → EuclideanSpace ℝ (Fin 3)) =
      evalPolyVec3 (polyCurl3 v.1) := by
  dsimp only [tetCurl1, polyCurl3Restricted, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.symm_apply_apply]; rfl
theorem tetDiv1_evalPolyVec3 (v : localRTSpace 3 0) :
    (tetDiv1 (localRTSpaceZeroEquiv v) : (Fin 3 → ℝ) → ℝ) = evalPoly3 (polyDiv v.1) := by
  dsimp only [tetDiv1, polyDiv3Restricted, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap]
  rw [LinearEquiv.symm_apply_apply]; rfl

/-- Complex property `∇× ∘ ∇ = 0` on the concrete `k = 1` tetrahedral elements. -/
theorem tetCurl1_comp_tetGradP1 : tetCurl1.comp tetGradP1 = 0 := by
  ext p : 1
  apply localRTSpaceZeroEquiv.symm.injective
  simp only [tetCurl1, tetGradP1, LinearMap.comp_apply, LinearMap.zero_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, map_zero]
  exact Subtype.ext (polyCurl3_polyGrad3 _)
theorem tetCurl1_tetGradP1 (p : lagrangeP1Tet.space) : tetCurl1 (tetGradP1 p) = 0 :=
  DFunLike.congr_fun tetCurl1_comp_tetGradP1 p

/-- Complex property `∇· ∘ ∇× = 0` on the concrete `k = 1` tetrahedral elements. -/
theorem tetDiv1_comp_tetCurl1 : tetDiv1.comp tetCurl1 = 0 := by
  ext v : 1
  apply dg3DPolySpaceOneEquiv.symm.injective
  simp only [tetDiv1, tetCurl1, LinearMap.comp_apply, LinearMap.zero_apply,
    LinearEquiv.coe_toLinearMap, LinearEquiv.symm_apply_apply, map_zero]
  exact Subtype.ext (polyDiv_polyCurl3 _)
theorem tetDiv1_tetCurl1 (v : nedelec1Tet.space) : tetDiv1 (tetCurl1 v) = 0 :=
  DFunLike.congr_fun tetDiv1_comp_tetCurl1 v

/-- Surjectivity of `tetDiv1 : rt1Tet.space →ₗ[ℝ] dg0Tet.space`. -/
theorem surjective_tetDiv1 : Function.Surjective tetDiv1 := fun q ↦ by
  obtain ⟨v, hv, hdiv⟩ := surjective_polyDiv_localRTSpace le_rfl
    (dg3DPolySpaceOneEquiv.symm q).1 (dg3DPolySpaceOneEquiv.symm q).2
  refine ⟨localRTSpaceZeroEquiv ⟨v, hv⟩, dg3DPolySpaceOneEquiv.symm.injective ?_⟩
  simp only [tetDiv1, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]
  exact Subtype.ext hdiv

private lemma range_conj_eq_ker_of_exact {A B C A' B' C' : Type*}
    [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B] [AddCommGroup C] [Module ℝ C]
    [AddCommGroup A'] [Module ℝ A'] [AddCommGroup B'] [Module ℝ B'] [AddCommGroup C'] [Module ℝ C']
    (eA : A ≃ₗ[ℝ] A') (eB : B ≃ₗ[ℝ] B') (eC : C ≃ₗ[ℝ] C')
    (f : A →ₗ[ℝ] B) (g : B →ₗ[ℝ] C)
    (hfg : ∀ a, g (f a) = 0) (hexact : ∀ b, g b = 0 → ∃ a, f a = b) :
    LinearMap.range (eB.toLinearMap.comp (f.comp eA.symm.toLinearMap)) =
      LinearMap.ker (eC.toLinearMap.comp (g.comp eB.symm.toLinearMap)) := by
  refine le_antisymm (by rintro _ ⟨a, rfl⟩; simp [LinearMap.mem_ker, hfg]) ?_
  intro b' hb'
  have hg0 : g (eB.symm b') = 0 := by
    have h2 : eC.symm ((eC.toLinearMap.comp (g.comp eB.symm.toLinearMap)) b') = 0 := by
      rw [LinearMap.mem_ker.mp hb', map_zero]
    simpa using h2
  obtain ⟨a, ha⟩ := hexact (eB.symm b') hg0
  exact ⟨eA a, eB.symm.injective (by simp [ha])⟩

/-- Exactness at `nedelec1Tet.space`: `range tetGradP1 = ker tetCurl1`. -/
theorem range_tetGradP1_eq_ker_tetCurl1 : LinearMap.range tetGradP1 = LinearMap.ker tetCurl1 :=
  range_conj_eq_ker_of_exact lagrange3DPolySpaceOneEquiv nedelec13DPolySpaceOneEquiv
    localRTSpaceZeroEquiv (polyGrad3Restricted 1 le_rfl) (polyCurl3Restricted 1 le_rfl)
    (fun p ↦ Subtype.ext (polyCurl3_polyGrad3 p.1))
    (fun v hv ↦ by
      obtain ⟨p, hp, h⟩ := exact_nedelec13DPolySpace le_rfl v.2 (congrArg Subtype.val hv)
      exact ⟨⟨p, hp⟩, Subtype.ext h⟩)

/-- Exactness at `rt1Tet.space`: `range tetCurl1 = ker tetDiv1`. -/
theorem range_tetCurl1_eq_ker_tetDiv1 : LinearMap.range tetCurl1 = LinearMap.ker tetDiv1 :=
  range_conj_eq_ker_of_exact nedelec13DPolySpaceOneEquiv localRTSpaceZeroEquiv
    dg3DPolySpaceOneEquiv (polyCurl3Restricted 1 le_rfl) (polyDiv3Restricted 1)
    (fun v ↦ Subtype.ext (polyDiv_polyCurl3 v.1))
    (fun v hv ↦ by
      obtain ⟨u, hu, h⟩ := exact_localRTSpace le_rfl v.2 (congrArg Subtype.val hv)
      exact ⟨⟨u, hu⟩, Subtype.ext h⟩)

/-- Dimension of `ker tetDiv1` is `3`. -/
theorem finrank_ker_tetDiv1 : Module.finrank ℝ (LinearMap.ker tetDiv1) = 3 := by
  have hfin : Module.Finite ℝ rt1Tet.space := rt1Tet.dual.finite_space
  have h := LinearMap.finrank_range_add_finrank_ker tetDiv1
  rw [LinearMap.range_eq_top.mpr surjective_tetDiv1, finrank_top, finrank_dg0Tet_space,
    finrank_rt1Tet_space] at h
  omega

/-- Dimension of `ker tetCurl1` is `3`. -/
theorem finrank_ker_tetCurl1 : Module.finrank ℝ (LinearMap.ker tetCurl1) = 3 := by
  have hfin : Module.Finite ℝ nedelec1Tet.space := nedelec1Tet.dual.finite_space
  have h := LinearMap.finrank_range_add_finrank_ker tetCurl1
  rw [range_tetCurl1_eq_ker_tetDiv1, finrank_ker_tetDiv1, finrank_nedelec1Tet_space] at h
  omega

/-- Dimension of `ker tetGradP1` is `1`. -/
theorem finrank_ker_tetGradP1 : Module.finrank ℝ (LinearMap.ker tetGradP1) = 1 := by
  have hfin : Module.Finite ℝ lagrangeP1Tet.space := lagrangeP1Tet.dual.finite_space
  have h := LinearMap.finrank_range_add_finrank_ker tetGradP1
  rw [range_tetGradP1_eq_ker_tetCurl1, finrank_ker_tetCurl1, finrank_lagrangeP1Tet_space] at h
  omega

end ConcreteDiscreteComplex

end Papers.arxiv_2506_20188
