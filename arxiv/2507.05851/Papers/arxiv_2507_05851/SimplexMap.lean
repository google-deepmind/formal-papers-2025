module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vladimir Gol'dshtein, Yaroslav Kopylov,
   Roman Panenko, "Some Poincaré--Sobolev inequalities for differential forms",
   arXiv:2507.05851v2, https://arxiv.org/abs/2507.05851. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.Sets.Opens

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.OfCompLeft
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Regular Simplex Geometry and Radial-Angular Bi-Lipschitz Map

This module formalizes the centered open regular `n`-simplex in `EuclideanSpace ℝ (Fin n)`
for `n ≥ 2` and circumradius `R > 0`, constructs an explicit standard inhabitant, defines
the piecewise radial-angular homeomorphism `simplexToBallMap` onto the circumscribed open
ball `Metric.ball 0 R` together with its explicit inverse `ballToSimplexMap`, proves both
maps are `n ^ 2`-Lipschitz under standard Lean axioms, and proves compiling counterexamples
to two intermediate derivative and inverse-Lipschitz claims.
-/

public section

namespace Papers.arxiv_2507_05851

open Metric Set Filter
open scoped InnerProductSpace NNReal Topology

/-! ### 1. Centered Open Regular `n`-Simplex -/

/-- A centered regular `n`-simplex in `EuclideanSpace ℝ (Fin n)` (`n ≥ 2`) with circumradius
`R > 0`, given by `n + 1` vertices on the sphere of radius `R` whose pairwise distinct inner
products equal `-R ^ 2 / n`. -/
structure RegularSimplex (n : ℕ) (R : ℝ) where
  /-- The `n + 1` vertices of the regular simplex. -/
  v : Fin (n + 1) → EuclideanSpace ℝ (Fin n)
  /-- Dimension lower bound `n ≥ 2`. -/
  hn : 2 ≤ n
  /-- Positivity of the circumradius. -/
  hR : 0 < R
  /-- Every vertex lies on the sphere of radius `R`. -/
  norm_vertex : ∀ i, ‖v i‖ = R
  /-- Distinct vertices have inner product `-R ^ 2 / n`. -/
  inner_vertex_ne : ∀ i j, i ≠ j → ⟪v i, v j⟫_ℝ = -(R ^ 2) / (n : ℝ)

namespace RegularSimplex

variable {n : ℕ} {R : ℝ}

/-- Positivity of `(n : ℝ)` for a regular simplex. -/
theorem n_pos (S : RegularSimplex n R) : (0 : ℝ) < (n : ℝ) := by
  exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) S.hn

/-- The vertices of a centered regular simplex sum to zero. -/
theorem sum_vertices_eq_zero (S : RegularSimplex n R) : ∑ i, S.v i = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt S.n_pos
  have hsq : ⟪∑ i, S.v i, ∑ j, S.v j⟫_ℝ = 0 := by
    rw [sum_inner]; refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      real_inner_self_eq_norm_sq, S.norm_vertex i]
    have her : ∑ j ∈ Finset.univ.erase i, ⟪S.v i, S.v j⟫_ℝ = -(R ^ 2) := by
      rw [Finset.sum_congr rfl fun j hj ↦ S.inner_vertex_ne i j (Finset.ne_of_mem_erase hj).symm,
        Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ i),
        Finset.card_fin, Nat.add_sub_cancel, nsmul_eq_mul]; field_simp [hn0]
    linarith
  exact inner_self_eq_zero.mp hsq

/-- The inradius `r = R / n` of a centered regular `n`-simplex of circumradius `R`. -/
@[nolint defsWithUnderscore] noncomputable def inradius (_S : RegularSimplex n R) : ℝ := R / (n : ℝ)
/-- Positivity of the inradius. -/
theorem inradius_pos (S : RegularSimplex n R) : 0 < S.inradius := div_pos S.hR S.n_pos
/-- Unit outward normal `u_i = -v_i / R` to the facet opposite vertex `v_i`. -/
@[nolint defsWithUnderscore] noncomputable def facetNormal (S : RegularSimplex n R)
    (i : Fin (n + 1)) : EuclideanSpace ℝ (Fin n) := -(R⁻¹ • S.v i)
/-- Every facet outward normal has unit norm. -/
@[simp] theorem norm_facetNormal (S : RegularSimplex n R) (i : Fin (n + 1)) :
    ‖S.facetNormal i‖ = 1 := by
  rw [facetNormal, norm_neg, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr S.hR),
    S.norm_vertex i, inv_mul_cancel₀ (ne_of_gt S.hR)]
/-- Self inner product of a facet outward normal equals `1`. -/
theorem inner_facetNormal_self (S : RegularSimplex n R) (i : Fin (n + 1)) :
    ⟪S.facetNormal i, S.facetNormal i⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, S.norm_facetNormal i, one_pow]
/-- Distinct facet outward normals have inner product `-1 / n`. -/
theorem inner_facetNormal_ne (S : RegularSimplex n R) {i j : Fin (n + 1)} (hij : i ≠ j) :
    ⟪S.facetNormal i, S.facetNormal j⟫_ℝ = -(1 / (n : ℝ)) := by
  rw [facetNormal, facetNormal, inner_neg_left, inner_neg_right, neg_neg, inner_smul_left,
    inner_smul_right, RCLike.conj_to_real, S.inner_vertex_ne i j hij]; field_simp [ne_of_gt S.hR]
/-- Distinct facet outward normals are unequal. -/
theorem facetNormal_ne (S : RegularSimplex n R) {i j : Fin (n + 1)} (hij : i ≠ j) :
    S.facetNormal i ≠ S.facetNormal j := fun h ↦ by
  have h1 := S.inner_facetNormal_ne hij
  rw [h, S.inner_facetNormal_self] at h1; linarith [one_div_pos.mpr S.n_pos]
/-- The facet outward normals sum to zero. -/
theorem sum_facetNormal_eq_zero (S : RegularSimplex n R) : ∑ i, S.facetNormal i = 0 := by
  simp_rw [facetNormal]
  rw [Finset.sum_neg_distrib, ← Finset.smul_sum, S.sum_vertices_eq_zero, smul_zero, neg_zero]
/-- The barycenter of the facet opposite vertex `v_i` equals `inradius • facetNormal i`. -/
theorem faceBarycenter_eq (S : RegularSimplex n R) (i : Fin (n + 1)) :
    (n : ℝ)⁻¹ • ∑ j ∈ Finset.univ.erase i, S.v j = S.inradius • S.facetNormal i := by
  have hsum : ∑ j ∈ Finset.univ.erase i, S.v j = -S.v i :=
    eq_neg_of_add_eq_zero_right
      ((Finset.add_sum_erase _ _ (Finset.mem_univ i)).trans S.sum_vertices_eq_zero)
  rw [hsum, facetNormal, inradius, smul_neg, smul_neg, smul_smul, div_eq_mul_inv,
    mul_assoc, mul_comm (n : ℝ)⁻¹ R⁻¹, ← mul_assoc, mul_inv_cancel₀ (ne_of_gt S.hR), one_mul]

/-- The first `n` facet outward normals are linearly independent in `EuclideanSpace ℝ (Fin n)`. -/
private theorem linearIndependent_facetNormal_castSucc (S : RegularSimplex n R) :
    LinearIndependent ℝ (fun j : Fin n ↦ S.facetNormal j.castSucc) := by
  rw [Fintype.linearIndependent_iff]; intro c hc
  have hn0 : (n : ℝ) ≠ 0 := ne_of_gt S.n_pos
  have hinner : ⟪∑ j : Fin n, c j • S.facetNormal j.castSucc,
      ∑ k : Fin n, c k • S.facetNormal k.castSucc⟫_ℝ = 0 := by rw [hc, inner_zero_left]
  have hexpand : ⟪∑ j : Fin n, c j • S.facetNormal j.castSucc,
      ∑ k : Fin n, c k • S.facetNormal k.castSucc⟫_ℝ =
      (((n : ℝ) + 1) / (n : ℝ)) * (∑ j : Fin n, c j ^ 2) -
        (1 / (n : ℝ)) * (∑ j : Fin n, c j) ^ 2 := by
    rw [sum_inner]
    have hterm : ∀ j : Fin n,
        ⟪c j • S.facetNormal j.castSucc, ∑ k : Fin n, c k • S.facetNormal k.castSucc⟫_ℝ =
          (((n : ℝ) + 1) / (n : ℝ)) * c j ^ 2 - (1 / (n : ℝ)) * (c j * ∑ k : Fin n, c k) := by
      intro j
      rw [inner_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ j),
        inner_smul_left, inner_smul_right, RCLike.conj_to_real, S.inner_facetNormal_self]
      have her : ∑ k ∈ Finset.univ.erase j,
          ⟪c j • S.facetNormal j.castSucc, c k • S.facetNormal k.castSucc⟫_ℝ =
          -(1 / (n : ℝ)) * c j * ∑ k ∈ Finset.univ.erase j, c k := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hne := (Fin.castSucc_injective n).ne (Finset.ne_of_mem_erase hk).symm
        rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, S.inner_facetNormal_ne hne]
        ring
      have hsumk : ∑ k ∈ Finset.univ.erase j, c k = (∑ k : Fin n, c k) - c j := by
        rw [eq_sub_iff_add_eq, add_comm, Finset.add_sum_erase _ _ (Finset.mem_univ j)]
      rw [her, hsumk]; field_simp [hn0]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]; ring
  have hdiv : (1 / (n : ℝ)) * (∑ j : Fin n, c j) ^ 2 ≤ ∑ j : Fin n, c j ^ 2 := by
    rw [one_div, inv_mul_le_iff₀ S.n_pos]
    simpa [Finset.card_fin] using
      sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin n))) (f := c)
  have hsum_zero : ∑ j : Fin n, c j ^ 2 = 0 := le_antisymm
    (by have := show (((n : ℝ) + 1) / (n : ℝ)) * (∑ j : Fin n, c j ^ 2) - ∑ j : Fin n, c j ^ 2 =
          (1 / (n : ℝ)) * (∑ j : Fin n, c j ^ 2) by field_simp [hn0]; ring
        nlinarith [one_div_pos.mpr S.n_pos])
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact fun j ↦ sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg fun k _ ↦ sq_nonneg (c k)).mp
    hsum_zero j (Finset.mem_univ j))

/-- Tight-frame identity for the facet outward normals of a regular simplex. -/
theorem frame_identity (S : RegularSimplex n R) (x : EuclideanSpace ℝ (Fin n)) :
    ∑ i, ⟪x, S.facetNormal i⟫_ℝ • S.facetNormal i = (((n : ℝ) + 1) / (n : ℝ)) • x := by
  let T₁ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    { toFun := fun y ↦ ∑ i, ⟪y, S.facetNormal i⟫_ℝ • S.facetNormal i
      map_add' := fun _ _ ↦ by simp [inner_add_left, add_smul, Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [inner_smul_left, mul_smul, Finset.smul_sum] }
  let T₂ : EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (((n : ℝ) + 1) / (n : ℝ)) • LinearMap.id
  have hagree : ∀ k : Fin (n + 1), T₁ (S.facetNormal k) = T₂ (S.facetNormal k) := fun k ↦ by
    change ∑ i, ⟪S.facetNormal k, S.facetNormal i⟫_ℝ • S.facetNormal i =
      (((n : ℝ) + 1) / (n : ℝ)) • S.facetNormal k
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k), S.inner_facetNormal_self, one_smul]
    have her : ∑ i ∈ Finset.univ.erase k, ⟪S.facetNormal k, S.facetNormal i⟫_ℝ • S.facetNormal i =
        (-(1 / (n : ℝ))) • ∑ i ∈ Finset.univ.erase k, S.facetNormal i := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun i hi ↦ by
        rw [S.inner_facetNormal_ne (Finset.ne_of_mem_erase hi).symm]
    have hsumk : ∑ i ∈ Finset.univ.erase k, S.facetNormal i = -S.facetNormal k :=
      eq_neg_of_add_eq_zero_right
        ((Finset.add_sum_erase _ _ (Finset.mem_univ k)).trans S.sum_facetNormal_eq_zero)
    rw [her, hsumk, smul_neg, neg_smul, neg_neg,
      ← show (1 : ℝ) + 1 / (n : ℝ) = ((n : ℝ) + 1) / (n : ℝ) by field_simp [ne_of_gt S.n_pos],
      add_smul, one_smul]
  have hspan : Submodule.span ℝ (Set.range (fun j : Fin n ↦ S.facetNormal j.castSucc)) = ⊤ :=
    S.linearIndependent_facetNormal_castSucc.span_eq_top_of_card_eq_finrank'
      (by rw [Fintype.card_fin, finrank_euclideanSpace_fin])
  exact LinearMap.congr_fun (LinearMap.ext_on_range hspan (fun j : Fin n ↦ hagree j.castSucc)) x

/-- Maximum inner product of `x` with the facet outward normals of `S`. -/
noncomputable def maxFacetDot (S : RegularSimplex n R) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i ↦ ⟪x, S.facetNormal i⟫_ℝ)

/-- Upper bound `maxFacetDot S x ≤ ‖x‖`. -/
theorem maxFacetDot_le (S : RegularSimplex n R) (x : EuclideanSpace ℝ (Fin n)) :
    S.maxFacetDot x ≤ ‖x‖ := by
  rw [maxFacetDot, Finset.sup'_le_iff]; intro i _
  calc ⟪x, S.facetNormal i⟫_ℝ ≤ |⟪x, S.facetNormal i⟫_ℝ| := le_abs_self _
    _ ≤ ‖x‖ * ‖S.facetNormal i‖ := abs_real_inner_le_norm x (S.facetNormal i)
    _ = ‖x‖ := by rw [S.norm_facetNormal i, mul_one]

/-- Lower bound `‖x‖ / n ≤ maxFacetDot S x` deduced from the tight-frame identity. -/
theorem maxFacetDot_ge (S : RegularSimplex n R) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ / (n : ℝ) ≤ S.maxFacetDot x := by
  set m := S.maxFacetDot x; have hn1 : (0 : ℝ) < (n : ℝ) + 1 := by linarith [S.n_pos]
  have hle : ∀ i, ⟪x, S.facetNormal i⟫_ℝ ≤ m := fun i ↦
    Finset.le_sup' (f := fun j ↦ ⟪x, S.facetNormal j⟫_ℝ) (Finset.mem_univ i)
  have hshift : (((n : ℝ) + 1) / (n : ℝ)) • x =
      ∑ i, (m - ⟪x, S.facetNormal i⟫_ℝ) • (-S.facetNormal i) := by
    rw [← S.frame_identity x, show ∑ i, (m - ⟪x, S.facetNormal i⟫_ℝ) • (-S.facetNormal i) =
        ∑ i, m • (-S.facetNormal i) + ∑ i, ⟪x, S.facetNormal i⟫_ℝ • S.facetNormal i by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [sub_smul, smul_neg, smul_neg, sub_neg_eq_add],
      show ∑ i, m • (-S.facetNormal i) = 0 by
        rw [← Finset.smul_sum, Finset.sum_neg_distrib, S.sum_facetNormal_eq_zero,
          neg_zero, smul_zero], zero_add]
  have hnorm : (((n : ℝ) + 1) / (n : ℝ)) * ‖x‖ ≤ ((n : ℝ) + 1) * m := by
    calc (((n : ℝ) + 1) / (n : ℝ)) * ‖x‖ = ‖(((n : ℝ) + 1) / (n : ℝ)) • x‖ := by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg hn1.le S.n_pos.le)]
      _ = ‖∑ i, (m - ⟪x, S.facetNormal i⟫_ℝ) • (-S.facetNormal i)‖ := by rw [hshift]
      _ ≤ ∑ i, ‖(m - ⟪x, S.facetNormal i⟫_ℝ) • (-S.facetNormal i)‖ := norm_sum_le _ _
      _ = ∑ i, (m - ⟪x, S.facetNormal i⟫_ℝ) := Finset.sum_congr rfl fun i _ ↦ by
            rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr (hle i)),
              norm_neg, S.norm_facetNormal i, mul_one]
      _ = ((n : ℝ) + 1) * m := by
            rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
              ← inner_sum, S.sum_facetNormal_eq_zero, inner_zero_right, sub_zero]; push_cast; ring
  exact le_of_mul_le_mul_left
    (by linarith [show ((n : ℝ) + 1) * (‖x‖ / (n : ℝ)) = (((n : ℝ) + 1) / (n : ℝ)) * ‖x‖ by ring])
    hn1

/-- Positive homogeneity of `maxFacetDot`. -/
theorem maxFacetDot_smul (S : RegularSimplex n R) {c : ℝ} (hc : 0 ≤ c)
    (x : EuclideanSpace ℝ (Fin n)) : S.maxFacetDot (c • x) = c * S.maxFacetDot x := by
  simp only [maxFacetDot]; refine le_antisymm ?_ ?_
  · rw [Finset.sup'_le_iff]; intro i _; rw [inner_smul_left, RCLike.conj_to_real]
    exact mul_le_mul_of_nonneg_left
      (Finset.le_sup' (f := fun j ↦ ⟪x, S.facetNormal j⟫_ℝ) (Finset.mem_univ i)) hc
  · obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun j ↦ ⟪x, S.facetNormal j⟫_ℝ)
    rw [hi, ← show ⟪c • x, S.facetNormal i⟫_ℝ = c * ⟪x, S.facetNormal i⟫_ℝ by
      rw [inner_smul_left, RCLike.conj_to_real]]
    exact Finset.le_sup' (f := fun j ↦ ⟪c • x, S.facetNormal j⟫_ℝ) (Finset.mem_univ i)

/-- Continuity of `maxFacetDot`. -/
theorem continuous_maxFacetDot (S : RegularSimplex n R) : Continuous S.maxFacetDot :=
  Continuous.finset_sup'_apply (f := fun i y ↦ ⟪y, S.facetNormal i⟫_ℝ) Finset.univ_nonempty
    fun _ _ ↦ continuous_id.inner continuous_const

/-- The open regular `n`-simplex `{x | ∀ i, ⟪x, u_i⟫ < inradius}`. -/
@[nolint defsWithUnderscore] noncomputable def openSet (S : RegularSimplex n R) :
    TopologicalSpace.Opens (EuclideanSpace ℝ (Fin n)) where
  carrier := {x | ∀ i, ⟪x, S.facetNormal i⟫_ℝ < S.inradius}
  is_open' := by
    rw [show {x : EuclideanSpace ℝ (Fin n) | ∀ i, ⟪x, S.facetNormal i⟫_ℝ < S.inradius} =
        ⋂ i : Fin (n + 1), {x | ⟪x, S.facetNormal i⟫_ℝ < S.inradius} by ext x; simp]
    exact isOpen_iInter_of_finite fun _ ↦
      isOpen_lt (continuous_id.inner continuous_const) continuous_const

/-- Membership characterization of `S.openSet`. -/
@[simp]
theorem mem_openSet_iff (S : RegularSimplex n R) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ S.openSet ↔ ∀ i, ⟪x, S.facetNormal i⟫_ℝ < S.inradius := by rfl

/-- Membership characterization of `S.openSet` via `maxFacetDot`. -/
theorem mem_openSet_iff_maxFacetDot_lt (S : RegularSimplex n R) (x : EuclideanSpace ℝ (Fin n)) :
    x ∈ (S.openSet : Set (EuclideanSpace ℝ (Fin n))) ↔ S.maxFacetDot x < S.inradius := by
  rw [SetLike.mem_coe, S.mem_openSet_iff, maxFacetDot, Finset.sup'_lt_iff]; simp

/-- The open regular simplex is open. -/
theorem isOpen_openSet (S : RegularSimplex n R) :
    IsOpen (S.openSet : Set (EuclideanSpace ℝ (Fin n))) := S.openSet.isOpen

/-- The open regular simplex is convex. -/
theorem convex_openSet (S : RegularSimplex n R) :
    Convex ℝ (S.openSet : Set (EuclideanSpace ℝ (Fin n))) := by
  intro x hx y hy a b ha hb hab i
  rw [SetLike.mem_coe, mem_openSet_iff] at hx hy
  rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real, RCLike.conj_to_real]
  rcases eq_or_lt_of_le ha with rfl | ha'
  · have hb1 : b = 1 := by linarith
    subst hb1; simpa using hy i
  · calc a * ⟪x, S.facetNormal i⟫_ℝ + b * ⟪y, S.facetNormal i⟫_ℝ
        < a * S.inradius + b * S.inradius := add_lt_add_of_lt_of_le
            (mul_lt_mul_of_pos_left (hx i) ha') (mul_le_mul_of_nonneg_left (hy i).le hb)
      _ = S.inradius := by rw [← add_mul, hab, one_mul]

/-- The origin belongs to the open regular simplex. -/
theorem zero_mem_openSet (S : RegularSimplex n R) :
    (0 : EuclideanSpace ℝ (Fin n)) ∈ (S.openSet : Set (EuclideanSpace ℝ (Fin n))) := by
  rw [SetLike.mem_coe, mem_openSet_iff]; intro i; rw [inner_zero_left]; exact S.inradius_pos

/-- The inscribed open ball of radius `inradius` is contained in the open regular simplex. -/
theorem ball_inradius_subset_openSet (S : RegularSimplex n R) :
    Metric.ball (0 : EuclideanSpace ℝ (Fin n)) S.inradius ⊆ (S.openSet : Set _) := fun x hx ↦ by
  rw [Metric.mem_ball, dist_zero_right] at hx
  exact (S.mem_openSet_iff_maxFacetDot_lt x).mpr (lt_of_le_of_lt (S.maxFacetDot_le x) hx)

/-- The open regular simplex is contained in the circumscribed open ball of radius `R`. -/
theorem openSet_subset_ball_circumradius (S : RegularSimplex n R) :
    (S.openSet : Set (EuclideanSpace ℝ (Fin n))) ⊆ Metric.ball 0 R := fun x hx ↦ by
  rw [mem_openSet_iff_maxFacetDot_lt, inradius] at hx; rw [Metric.mem_ball, dist_zero_right]
  exact (div_lt_div_iff_of_pos_right S.n_pos).mp (lt_of_le_of_lt (S.maxFacetDot_ge x) hx)

end RegularSimplex

/-- Explicit construction of a centered regular `n`-simplex of circumradius `R > 0` for every
`n ≥ 2`, obtained by projecting the standard simplex in `ℝ^{n+1}` onto the zero-sum hyperplane
and identifying that hyperplane isometrically with `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def standardRegularSimplex (n : ℕ) (hn : 2 ≤ n) (R : ℝ) (hR : 0 < R) :
    RegularSimplex n R := by
  let sumMap : EuclideanSpace ℝ (Fin (n + 1)) →ₗ[ℝ] ℝ :=
    { toFun := fun y ↦ ∑ i, y i
      map_add' := fun _ _ ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun _ _ ↦ by simp [Finset.mul_sum] }
  have hrange : LinearMap.range sumMap = ⊤ := LinearMap.range_eq_top.mpr fun r ↦
    ⟨WithLp.toLp 2 (fun i : Fin (n + 1) ↦ if i = 0 then r else 0), by
      change ∑ i : Fin (n + 1), (if i = 0 then r else 0) = r; simp⟩
  have hdim : Module.finrank ℝ (LinearMap.ker sumMap) = n := by
    have hrk := LinearMap.finrank_range_add_finrank_ker sumMap
    rw [hrange, finrank_top, Module.finrank_self, finrank_euclideanSpace_fin] at hrk; omega
  let e : LinearMap.ker sumMap ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n) :=
    (stdOrthonormalBasis ℝ (LinearMap.ker sumMap)).repr.trans
      (LinearIsometryEquiv.piLpCongrLeft 2 ℝ ℝ (finCongr hdim))
  let c : ℝ := ((n : ℝ) + 1)⁻¹
  let w : Fin (n + 1) → EuclideanSpace ℝ (Fin (n + 1)) := fun i ↦
    WithLp.toLp 2 (fun k ↦ (if k = i then (1 : ℝ) else 0) - c)
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by linarith
  have hn1_ne : (n : ℝ) + 1 ≠ 0 := ne_of_gt hn1_pos
  have hw_mem : ∀ i, w i ∈ LinearMap.ker sumMap := fun i ↦ by
    change ∑ k : Fin (n + 1), ((if k = i then (1 : ℝ) else 0) - c) = 0
    rw [Finset.sum_sub_distrib, Finset.sum_ite_eq' Finset.univ i, Finset.sum_const,
      Finset.card_fin, nsmul_eq_mul]; simp only [Finset.mem_univ, ↓reduceIte]
    push_cast; dsimp [c]; field_simp [hn1_ne]; ring
  have hw_inner : ∀ i j, ⟪w i, w j⟫_ℝ = (if i = j then (1 : ℝ) else 0) - c := fun i j ↦ by
    rw [PiLp.inner_apply]; simp only [RCLike.inner_apply, conj_trivial]
    have hprod : ∀ k : Fin (n + 1), w j k * w i k =
        (if k = j then (if k = i then (1 : ℝ) else 0) else 0) -
          c * (if k = j then 1 else 0) - c * (if k = i then 1 else 0) + c ^ 2 := fun k ↦ by
      change ((if k = j then (1 : ℝ) else 0) - c) * ((if k = i then (1 : ℝ) else 0) - c) = _
      split_ifs <;> ring
    simp_rw [hprod, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      Finset.sum_ite_eq' Finset.univ, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    simp only [Finset.mem_univ, ↓reduceIte, @eq_comm _ j i]
    push_cast; dsimp [c]; field_simp [hn1_ne]; ring
  let s : ℝ := R * Real.sqrt (((n : ℝ) + 1) / (n : ℝ))
  have hs_pos : 0 < s := mul_pos hR (Real.sqrt_pos.mpr (div_pos hn1_pos hn_pos))
  refine ⟨fun i ↦ s • e ⟨w i, hw_mem i⟩, hn, hR, fun i ↦ ?_, fun i j hij ↦ ?_⟩
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos, e.norm_map]
    change s * ‖w i‖ = R
    rw [← Real.sqrt_sq (norm_nonneg (w i)), ← real_inner_self_eq_norm_sq, hw_inner i i]
    simp only [↓reduceIte]; dsimp [s, c]
    rw [mul_assoc, ← Real.sqrt_mul (div_pos hn1_pos hn_pos).le,
      show (((n : ℝ) + 1) / (n : ℝ)) * (1 - ((n : ℝ) + 1)⁻¹) = 1 by
        field_simp [ne_of_gt hn_pos, hn1_ne]; ring, Real.sqrt_one, mul_one]
  · rw [inner_smul_left, inner_smul_right, RCLike.conj_to_real, e.inner_map_map]
    change s * (s * ⟪w i, w j⟫_ℝ) = -(R ^ 2) / (n : ℝ)
    rw [hw_inner i j, ite_eq_right_iff.mpr (fun h ↦ (hij h).elim), zero_sub, ← mul_assoc,
      show s * s = R ^ 2 * (((n : ℝ) + 1) / (n : ℝ)) by
        dsimp [s]; rw [mul_mul_mul_comm, Real.mul_self_sqrt (div_pos hn1_pos hn_pos).le]; ring]
    dsimp [c]; field_simp [ne_of_gt hn_pos, hn1_ne]

/-! ### 2. Radial-Angular Homeomorphism and Its Explicit Inverse -/

namespace RegularSimplex

variable {n : ℕ} {R : ℝ}

/-- Radial slope coefficient `m(μ) = 3 μ (n μ - 1) / (r (3 - μ))`. -/
@[nolint defsWithUnderscore] noncomputable def radialSlope (S : RegularSimplex n R) (μ : ℝ) : ℝ :=
  3 * μ * ((n : ℝ) * μ - 1) / (S.inradius * (3 - μ))

/-- Nonnegativity of `radialSlope S μ` for `μ ∈ [1 / n, 1]`. -/
theorem radialSlope_nonneg (S : RegularSimplex n R) {μ : ℝ}
    (hμ1 : (n : ℝ)⁻¹ ≤ μ) (hμ2 : μ ≤ 1) : 0 ≤ S.radialSlope μ := by
  have hμ_pos : 0 < μ := lt_of_lt_of_le (inv_pos.mpr S.n_pos) hμ1
  have hnμ : 1 ≤ (n : ℝ) * μ := (inv_le_iff_one_le_mul₀' S.n_pos).mp hμ1
  exact div_nonneg (mul_nonneg (mul_nonneg (by norm_num) hμ_pos.le) (by linarith))
    (mul_nonneg S.inradius_pos.le (by linarith))

/-- Cosine ratio `μ(x) = maxFacetDot S x / ‖x‖`. -/
@[nolint defsWithUnderscore] noncomputable def angularCos (S : RegularSimplex n R)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ := S.maxFacetDot x / ‖x‖

/-- Bounds `1 / n ≤ angularCos S x ≤ 1` for every nonzero `x`. -/
theorem angularCos_bounds (S : RegularSimplex n R) {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    (n : ℝ)⁻¹ ≤ S.angularCos x ∧ S.angularCos x ≤ 1 := by
  have hnorm : 0 < ‖x‖ := norm_pos_iff.mpr hx
  refine ⟨?_, (div_le_one hnorm).mpr (S.maxFacetDot_le x)⟩
  rw [angularCos, le_div_iff₀ hnorm]
  have hge := S.maxFacetDot_ge x; rw [div_eq_mul_inv, mul_comm] at hge; exact hge

/-- Positive scale invariance of `angularCos`. -/
theorem angularCos_smul (S : RegularSimplex n R) {c : ℝ} (hc : 0 < c)
    (x : EuclideanSpace ℝ (Fin n)) : S.angularCos (c • x) = S.angularCos x := by
  rw [angularCos, angularCos, S.maxFacetDot_smul hc.le, norm_smul, Real.norm_eq_abs,
    abs_of_pos hc, mul_div_mul_left _ _ (ne_of_gt hc)]

/-- The radial stretching factor `λ(x)` mapping `S.openSet` onto `Metric.ball 0 R`. -/
noncomputable def simplexLambda (S : RegularSimplex n R) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖x‖ ≤ S.inradius / 3 then 1
  else 1 + S.radialSlope (S.angularCos x) * (‖x‖ - S.inradius / 3)

/-- Lower bound `1 ≤ simplexLambda S x`. -/
theorem one_le_simplexLambda (S : RegularSimplex n R) (x : EuclideanSpace ℝ (Fin n)) :
    1 ≤ S.simplexLambda x := by
  unfold simplexLambda; split_ifs with h
  · exact le_rfl
  · push Not at h
    obtain ⟨hμ1, hμ2⟩ := S.angularCos_bounds (norm_ne_zero_iff.mp (by linarith [S.inradius_pos]))
    nlinarith [S.radialSlope_nonneg hμ1 hμ2]

/-- Positivity of `simplexLambda S x`. -/
theorem simplexLambda_pos (S : RegularSimplex n R) (x : EuclideanSpace ℝ (Fin n)) :
    0 < S.simplexLambda x := lt_of_lt_of_le zero_lt_one (S.one_le_simplexLambda x)

/-- Rationalized inverse radial scaling factor for `ballToSimplexMap`. -/
@[nolint defsWithUnderscore] noncomputable def ballToSimplexFactor (S : RegularSimplex n R)
    (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  if ‖y‖ ≤ S.inradius / 3 then 1
  else
    let a := S.radialSlope (S.angularCos y)
    let b := 1 - S.inradius / 3 * a
    2 / (Real.sqrt (b ^ 2 + 4 * a * ‖y‖) + b)

/-- Lower bound `2 ≤ √(b^2 + 4 a ρ) + b` for `ρ ≥ r / 3` and `a ≥ 0`. -/
private theorem two_le_inv_denom {r a ρ : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hρ : r / 3 ≤ ρ) :
    2 ≤ Real.sqrt ((1 - r / 3 * a) ^ 2 + 4 * a * ρ) + (1 - r / 3 * a) := by
  have h2 : 1 + r / 3 * a ≤ Real.sqrt ((1 - r / 3 * a) ^ 2 + 4 * a * ρ) := by
    rw [← Real.sqrt_sq (by nlinarith : 0 ≤ 1 + r / 3 * a)]
    exact Real.sqrt_le_sqrt (by nlinarith)
  linarith

/-- Positivity of `ballToSimplexFactor S y`. -/
theorem ballToSimplexFactor_pos (S : RegularSimplex n R) (y : EuclideanSpace ℝ (Fin n)) :
    0 < S.ballToSimplexFactor y := by
  unfold ballToSimplexFactor; split_ifs with h
  · exact zero_lt_one
  · push Not at h
    obtain ⟨hμ1, hμ2⟩ := S.angularCos_bounds (norm_ne_zero_iff.mp (by linarith [S.inradius_pos]))
    exact div_pos two_pos
      (by linarith [two_le_inv_denom S.inradius_pos (S.radialSlope_nonneg hμ1 hμ2) h.le])

theorem inradius_def (S : RegularSimplex n R) : S.inradius = R / (n : ℝ) := by rfl
theorem facetNormal_def (S : RegularSimplex n R) (i : Fin (n + 1)) :
    S.facetNormal i = -(R⁻¹ • S.v i) := by rfl
theorem maxFacetDot_def (S : RegularSimplex n R) (x : EuclideanSpace ℝ (Fin n)) :
    S.maxFacetDot x = Finset.univ.sup' Finset.univ_nonempty
      (fun i ↦ ⟪x, S.facetNormal i⟫_ℝ) := by rfl
theorem radialSlope_def (S : RegularSimplex n R) (μ : ℝ) :
    S.radialSlope μ = 3 * μ * ((n : ℝ) * μ - 1) / (S.inradius * (3 - μ)) := by rfl
theorem angularCos_def (S : RegularSimplex n R) (x : EuclideanSpace ℝ (Fin n)) :
    S.angularCos x = S.maxFacetDot x / ‖x‖ := by rfl
theorem simplexLambda_def (S : RegularSimplex n R) (x : EuclideanSpace ℝ (Fin n)) :
    S.simplexLambda x = if ‖x‖ ≤ S.inradius / 3 then 1
      else 1 + S.radialSlope (S.angularCos x) * (‖x‖ - S.inradius / 3) := by rfl
theorem ballToSimplexFactor_def (S : RegularSimplex n R) (y : EuclideanSpace ℝ (Fin n)) :
    S.ballToSimplexFactor y = if ‖y‖ ≤ S.inradius / 3 then 1
      else let a := S.radialSlope (S.angularCos y); let b := 1 - S.inradius / 3 * a
        2 / (Real.sqrt (b ^ 2 + 4 * a * ‖y‖) + b) := by rfl
end RegularSimplex
/-- The radial-angular homeomorphism `φ : Δ_R → B(0, R)` defined by `x ↦ λ(x) • x`. -/
noncomputable def simplexToBallMap {n : ℕ} {R : ℝ} (S : RegularSimplex n R)
    (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := S.simplexLambda x • x
theorem simplexToBallMap_apply {n : ℕ} {R : ℝ} (S : RegularSimplex n R)
    (x : EuclideanSpace ℝ (Fin n)) : simplexToBallMap S x = S.simplexLambda x • x := by rfl
/-- Explicit closed-form inverse `φ⁻¹ : B(0, R) → Δ_R` of `simplexToBallMap`. -/
noncomputable def ballToSimplexMap {n : ℕ} {R : ℝ} (S : RegularSimplex n R)
    (y : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) := S.ballToSimplexFactor y • y
theorem ballToSimplexMap_apply {n : ℕ} {R : ℝ} (S : RegularSimplex n R)
    (y : EuclideanSpace ℝ (Fin n)) : ballToSimplexMap S y = S.ballToSimplexFactor y • y := by rfl
attribute [nolint defsWithUnderscore] RegularSimplex.v RegularSimplex.maxFacetDot
  standardRegularSimplex RegularSimplex.simplexLambda simplexToBallMap ballToSimplexMap

/-- Key boundary identity: at `t = r / μ`, `(1 + m(μ) (r / μ - r / 3)) (r / μ) = R`. -/
private theorem radialSlope_boundary {n : ℕ} {R : ℝ} (S : RegularSimplex n R) {μ : ℝ}
    (hμ1 : (n : ℝ)⁻¹ ≤ μ) (hμ2 : μ ≤ 1) :
    (1 + S.radialSlope μ * (S.inradius / μ - S.inradius / 3)) * (S.inradius / μ) = R := by
  have hμ_pos : 0 < μ := lt_of_lt_of_le (inv_pos.mpr S.n_pos) hμ1
  have hval : 1 + S.radialSlope μ * (S.inradius / μ - S.inradius / 3) = (n : ℝ) * μ := by
    rw [RegularSimplex.radialSlope]
    field_simp [ne_of_gt S.inradius_pos, ne_of_gt hμ_pos, (by linarith : 3 - μ ≠ 0)]; ring
  rw [hval, RegularSimplex.inradius]; field_simp [ne_of_gt hμ_pos, ne_of_gt S.n_pos]

/-- `simplexToBallMap S` maps `S.openSet` into `Metric.ball 0 R`. -/
theorem mapsTo_simplexToBallMap {n : ℕ} {R : ℝ} (S : RegularSimplex n R) :
    Set.MapsTo (simplexToBallMap S) (S.openSet : Set _) (Metric.ball 0 R) := by
  intro x hx
  rw [Metric.mem_ball, dist_zero_right, simplexToBallMap, norm_smul, Real.norm_eq_abs,
    abs_of_pos (S.simplexLambda_pos x)]
  unfold RegularSimplex.simplexLambda; split_ifs with h
  · rw [one_mul]
    have hR : S.inradius < R := by
      rw [RegularSimplex.inradius, div_lt_iff₀ S.n_pos]
      have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast S.hn
      nlinarith [S.hR]
    linarith [S.inradius_pos]
  · push Not at h
    have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (by linarith [S.inradius_pos])
    obtain ⟨hμ1, hμ2⟩ := S.angularCos_bounds hx_ne
    have hμ_pos : 0 < S.angularCos x := lt_of_lt_of_le (inv_pos.mpr S.n_pos) hμ1
    have htx : ‖x‖ < S.inradius / S.angularCos x := by
      rw [lt_div_iff₀ hμ_pos, RegularSimplex.angularCos,
        mul_div_cancel₀ _ (norm_ne_zero_iff.mpr hx_ne)]
      exact (S.mem_openSet_iff_maxFacetDot_lt x).mp hx
    have hm : 0 ≤ S.radialSlope (S.angularCos x) := S.radialSlope_nonneg hμ1 hμ2
    have hfac1 : 1 + S.radialSlope (S.angularCos x) * (‖x‖ - S.inradius / 3) ≤
        1 + S.radialSlope (S.angularCos x) * (S.inradius / S.angularCos x - S.inradius / 3) := by
      nlinarith
    have hpos1 : 0 < 1 + S.radialSlope (S.angularCos x) * (‖x‖ - S.inradius / 3) := by nlinarith
    calc (1 + S.radialSlope (S.angularCos x) * (‖x‖ - S.inradius / 3)) * ‖x‖
        < (1 + S.radialSlope (S.angularCos x) *
            (S.inradius / S.angularCos x - S.inradius / 3)) *
            (S.inradius / S.angularCos x) := by nlinarith [norm_pos_iff.mpr hx_ne]
      _ = R := radialSlope_boundary S hμ1 hμ2

/-- Quadratic identity satisfied by the rationalized inverse radial factor. -/
private theorem inv_factor_quad {r a ρ : ℝ} (hr : 0 < r) (ha : 0 ≤ a) (hρ : r / 3 ≤ ρ) :
    let b := 1 - r / 3 * a
    let c := 2 / (Real.sqrt (b ^ 2 + 4 * a * ρ) + b)
    let t := c * ρ
    (1 + a * (t - r / 3)) * t = ρ := by
  intro b c t; set s := Real.sqrt (b ^ 2 + 4 * a * ρ)
  have hden_ge : 2 ≤ s + b := RegularSimplex.two_le_inv_denom hr ha hρ
  have hden_ne : s + b ≠ 0 := by linarith
  have hsq : s ^ 2 = b ^ 2 + 4 * a * ρ := Real.sq_sqrt (by nlinarith [sq_nonneg b])
  rw [show 1 + a * (t - r / 3) = a * t + b by dsimp [b]; ring]
  change (a * (2 / (s + b) * ρ) + b) * (2 / (s + b) * ρ) = ρ
  field_simp [hden_ne]
  nlinarith [show (2 * a * ρ + b * (s + b)) * 2 = (s + b) ^ 2 by nlinarith [hsq]]

/-- Strict lower bound `r / 3 < ‖ballToSimplexMap S y‖` for `r / 3 < ‖y‖`, together with the
quadratic identity relating `‖ballToSimplexMap S y‖` and `‖y‖`. -/
private theorem ballToSimplexMap_norm_gt {n : ℕ} {R : ℝ} (S : RegularSimplex n R)
    {y : EuclideanSpace ℝ (Fin n)} (hy : S.inradius / 3 < ‖y‖) :
    S.inradius / 3 < ‖ballToSimplexMap S y‖ ∧
      (1 + S.radialSlope (S.angularCos y) * (‖ballToSimplexMap S y‖ - S.inradius / 3)) *
        ‖ballToSimplexMap S y‖ = ‖y‖ := by
  have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by linarith [S.inradius_pos])
  obtain ⟨hμ1, hμ2⟩ := S.angularCos_bounds hy_ne
  set a := S.radialSlope (S.angularCos y); have ha : 0 ≤ a := S.radialSlope_nonneg hμ1 hμ2
  have hc_pos : 0 < S.ballToSimplexFactor y := S.ballToSimplexFactor_pos y
  have hnorm_x : ‖ballToSimplexMap S y‖ = S.ballToSimplexFactor y * ‖y‖ := by
    rw [ballToSimplexMap, norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
  have hquad : (1 + a * (‖ballToSimplexMap S y‖ - S.inradius / 3)) * ‖ballToSimplexMap S y‖ =
      ‖y‖ := by
    rw [hnorm_x, show S.ballToSimplexFactor y =
        2 / (Real.sqrt ((1 - S.inradius / 3 * a) ^ 2 + 4 * a * ‖y‖) +
          (1 - S.inradius / 3 * a)) from
      ite_eq_right_iff.mpr (fun h ↦ (not_le_of_gt hy h).elim)]
    exact inv_factor_quad S.inradius_pos ha hy.le
  have hx_pos : 0 < ‖ballToSimplexMap S y‖ := by
    rw [hnorm_x]; exact mul_pos hc_pos (norm_pos_iff.mpr hy_ne)
  have hfac : (‖ballToSimplexMap S y‖ - S.inradius / 3) * (1 + a * ‖ballToSimplexMap S y‖) =
      ‖y‖ - S.inradius / 3 := by linarith [hquad]
  exact ⟨by nlinarith [show 0 < 1 + a * ‖ballToSimplexMap S y‖ by nlinarith], hquad⟩

/-- `ballToSimplexMap S` maps `Metric.ball 0 R` into `S.openSet`. -/
theorem mapsTo_ballToSimplexMap {n : ℕ} {R : ℝ} (S : RegularSimplex n R) :
    Set.MapsTo (ballToSimplexMap S) (Metric.ball 0 R) (S.openSet : Set _) := by
  intro y hy; rw [Metric.mem_ball, dist_zero_right] at hy
  rw [RegularSimplex.mem_openSet_iff_maxFacetDot_lt, ballToSimplexMap,
    S.maxFacetDot_smul (S.ballToSimplexFactor_pos y).le]
  by_cases h : ‖y‖ ≤ S.inradius / 3
  · rw [show S.ballToSimplexFactor y = 1 from ite_eq_left_iff.mpr (fun h' ↦ (h' h).elim), one_mul]
    exact lt_of_le_of_lt (le_trans (S.maxFacetDot_le y) h) (by linarith [S.inradius_pos])
  · push Not at h
    have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by linarith [S.inradius_pos])
    obtain ⟨hμ1, hμ2⟩ := S.angularCos_bounds hy_ne
    set μ := S.angularCos y; set a := S.radialSlope μ; set t := ‖ballToSimplexMap S y‖
    obtain ⟨ht_gt, hquad⟩ := ballToSimplexMap_norm_gt S h
    have ha : 0 ≤ a := S.radialSlope_nonneg hμ1 hμ2
    have hμ_pos : 0 < μ := lt_of_lt_of_le (inv_pos.mpr S.n_pos) hμ1
    have hrmu : S.inradius / 3 < S.inradius / μ := by
      have := div_le_div_of_nonneg_left S.inradius_pos.le hμ_pos hμ2; linarith [S.inradius_pos]
    have ht_lt : t < S.inradius / μ := by
      have hbdry := radialSlope_boundary S hμ1 hμ2
      have hdiff : R - ‖y‖ =
          (S.inradius / μ - t) * (1 + a * (S.inradius / μ - S.inradius / 3 + t)) := by
        linarith [hbdry, hquad,
          show (1 + a * (S.inradius / μ - S.inradius / 3)) * (S.inradius / μ) -
              (1 + a * (t - S.inradius / 3)) * t =
            (S.inradius / μ - t) * (1 + a * (S.inradius / μ - S.inradius / 3 + t)) by ring]
      have hfac_pos : 0 < 1 + a * (S.inradius / μ - S.inradius / 3 + t) := by
        have ht_pos : 0 < t := lt_trans (by linarith [S.inradius_pos]) ht_gt; nlinarith
      nlinarith
    have hdot : S.ballToSimplexFactor y * S.maxFacetDot y = t * μ := by
      have ht_eq : t = S.ballToSimplexFactor y * ‖y‖ := by
        dsimp [t]; rw [ballToSimplexMap, norm_smul, Real.norm_eq_abs,
          abs_of_pos (S.ballToSimplexFactor_pos y)]
      rw [ht_eq]; dsimp [μ, RegularSimplex.angularCos]; field_simp [norm_ne_zero_iff.mpr hy_ne]
    rw [hdot]; exact (lt_div_iff₀ hμ_pos).mp ht_lt

/-- `ballToSimplexMap S` is a left inverse to `simplexToBallMap S` on `S.openSet`. -/
theorem leftInvOn_ballToSimplexMap {n : ℕ} {R : ℝ} (S : RegularSimplex n R) :
    Set.LeftInvOn (ballToSimplexMap S) (simplexToBallMap S) (S.openSet : Set _) := by
  intro x _; rw [ballToSimplexMap, simplexToBallMap, smul_smul]
  have hlam_pos : 0 < S.simplexLambda x := S.simplexLambda_pos x
  have hnorm_y : ‖S.simplexLambda x • x‖ = S.simplexLambda x * ‖x‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hlam_pos]
  unfold RegularSimplex.ballToSimplexFactor
  by_cases hx : ‖x‖ ≤ S.inradius / 3
  · have hlam1 : S.simplexLambda x = 1 := ite_eq_left_iff.mpr (fun h ↦ (h hx).elim)
    have hy : ‖S.simplexLambda x • x‖ ≤ S.inradius / 3 := by rw [hnorm_y, hlam1, one_mul]; exact hx
    rw [ite_eq_left_iff.mpr (fun h ↦ (h hy).elim), hlam1, one_mul, one_smul]
  · push Not at hx
    have hy : ¬‖S.simplexLambda x • x‖ ≤ S.inradius / 3 := by
      rw [hnorm_y]; nlinarith [S.inradius_pos, S.one_le_simplexLambda x]
    rw [ite_eq_right_iff.mpr (fun h ↦ (hy h).elim), S.angularCos_smul hlam_pos, hnorm_y]
    obtain ⟨hμ1, hμ2⟩ := S.angularCos_bounds (norm_ne_zero_iff.mp (by linarith [S.inradius_pos]))
    set a := S.radialSlope (S.angularCos x); set b := 1 - S.inradius / 3 * a
    have ha : 0 ≤ a := S.radialSlope_nonneg hμ1 hμ2
    have hlam_eq : S.simplexLambda x = a * ‖x‖ + b := by
      unfold RegularSimplex.simplexLambda
      rw [ite_eq_right_iff.mpr (fun h ↦ (not_le_of_gt hx h).elim)]; dsimp [a, b]; ring
    dsimp only []
    rw [show b ^ 2 + 4 * a * (S.simplexLambda x * ‖x‖) = (2 * a * ‖x‖ + b) ^ 2 by
        rw [hlam_eq]; ring, Real.sqrt_sq (by dsimp [b]; nlinarith [S.inradius_pos]),
      show 2 * a * ‖x‖ + b + b = 2 * S.simplexLambda x by rw [hlam_eq]; ring,
      show 2 / (2 * S.simplexLambda x) * S.simplexLambda x = 1 by
        field_simp [ne_of_gt hlam_pos], one_smul]

/-- `ballToSimplexMap S` is a right inverse to `simplexToBallMap S` on `Metric.ball 0 R`. -/
theorem rightInvOn_ballToSimplexMap {n : ℕ} {R : ℝ} (S : RegularSimplex n R) :
    Set.RightInvOn (ballToSimplexMap S) (simplexToBallMap S) (Metric.ball 0 R) := by
  intro y _; rw [simplexToBallMap, ballToSimplexMap, smul_smul]
  have hc_pos : 0 < S.ballToSimplexFactor y := S.ballToSimplexFactor_pos y
  have hnorm_x : ‖S.ballToSimplexFactor y • y‖ = S.ballToSimplexFactor y * ‖y‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hc_pos]
  by_cases hy : ‖y‖ ≤ S.inradius / 3
  · have hc1 : S.ballToSimplexFactor y = 1 := ite_eq_left_iff.mpr (fun h ↦ (h hy).elim)
    have hx : ‖S.ballToSimplexFactor y • y‖ ≤ S.inradius / 3 := by
      rw [hnorm_x, hc1, one_mul]; exact hy
    rw [show S.simplexLambda (S.ballToSimplexFactor y • y) = 1 from
      ite_eq_left_iff.mpr (fun h ↦ (h hx).elim), hc1, one_mul, one_smul]
  · push Not at hy
    have hy_ne : y ≠ 0 := norm_ne_zero_iff.mp (by linarith [S.inradius_pos])
    obtain ⟨hgt, hquad⟩ := ballToSimplexMap_norm_gt S hy; rw [ballToSimplexMap] at hgt hquad
    have hlam_eq : S.simplexLambda (S.ballToSimplexFactor y • y) =
        1 + S.radialSlope (S.angularCos y) * (‖S.ballToSimplexFactor y • y‖ - S.inradius / 3) := by
      unfold RegularSimplex.simplexLambda
      rw [ite_eq_right_iff.mpr (fun h ↦ (not_le_of_gt hgt h).elim), S.angularCos_smul hc_pos]
    rw [hlam_eq, show (1 + S.radialSlope (S.angularCos y) *
        (‖S.ballToSimplexFactor y • y‖ - S.inradius / 3)) * S.ballToSimplexFactor y = 1 from
      mul_right_cancel₀ (norm_ne_zero_iff.mpr hy_ne) (by rw [one_mul, mul_assoc, ← hnorm_x, hquad]),
      one_smul]

/-- Continuity of `x ↦ S.radialSlope (S.angularCos x)` on `{x | r / 3 ≤ ‖x‖}`. -/
private theorem continuousOn_radialSlope_angularCos {n : ℕ} {R : ℝ} (S : RegularSimplex n R) :
    ContinuousOn (fun x ↦ S.radialSlope (S.angularCos x))
      {x : EuclideanSpace ℝ (Fin n) | S.inradius / 3 ≤ ‖x‖} := by
  have hnorm_ne : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | S.inradius / 3 ≤ ‖x‖}, ‖x‖ ≠ 0 :=
    fun _ hx ↦ ne_of_gt (lt_of_lt_of_le (by linarith [S.inradius_pos]) hx)
  have hcos : ContinuousOn S.angularCos {x | S.inradius / 3 ≤ ‖x‖} :=
    S.continuous_maxFacetDot.continuousOn.div continuous_norm.continuousOn hnorm_ne
  have hden_ne : ∀ x ∈ {x : EuclideanSpace ℝ (Fin n) | S.inradius / 3 ≤ ‖x‖},
      S.inradius * (3 - S.angularCos x) ≠ 0 := fun x hx ↦
    mul_ne_zero (ne_of_gt S.inradius_pos)
      (by linarith [(S.angularCos_bounds (norm_ne_zero_iff.mp (hnorm_ne x hx))).2])
  unfold RegularSimplex.radialSlope
  exact ((continuousOn_const.mul hcos).mul
    ((continuousOn_const.mul hcos).sub continuousOn_const)).div
    (continuousOn_const.mul (continuousOn_const.sub hcos)) hden_ne

/-- Global continuity helper gluing `{‖x‖ ≤ r / 3}` and `{r / 3 ≤ ‖x‖}` for a radial factor. -/
private theorem continuous_piecewise_norm {n : ℕ} {c : ℝ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    (h1 : ContinuousOn f {x | ‖x‖ ≤ c}) (h2 : ContinuousOn f {x | c ≤ ‖x‖}) : Continuous f := by
  rw [← continuousOn_univ, ← show {x : EuclideanSpace ℝ (Fin n) | ‖x‖ ≤ c} ∪ {x | c ≤ ‖x‖} =
      Set.univ by ext x; simp [le_total]]
  exact h1.union_of_isClosed h2 (isClosed_le continuous_norm continuous_const)
    (isClosed_le continuous_const continuous_norm)

/-- Global continuity of `simplexToBallMap S`. -/
theorem continuous_simplexToBallMap {n : ℕ} {R : ℝ} (S : RegularSimplex n R) :
    Continuous (simplexToBallMap S) := by
  have hg : ContinuousOn
      (fun x ↦ 1 + S.radialSlope (S.angularCos x) * (‖x‖ - S.inradius / 3))
      {x | S.inradius / 3 ≤ ‖x‖} := continuousOn_const.add
    ((continuousOn_radialSlope_angularCos S).mul
      (continuous_norm.continuousOn.sub continuousOn_const))
  have hcont : Continuous S.simplexLambda := continuous_piecewise_norm (c := S.inradius / 3)
    (continuousOn_const.congr fun x hx ↦ ite_eq_left_iff.mpr (fun h ↦ (h hx).elim))
    (hg.congr fun x hx ↦ by
      unfold RegularSimplex.simplexLambda; split_ifs with hle
      · dsimp only []; rw [le_antisymm hle hx, sub_self, mul_zero, add_zero]
      · rfl)
  exact hcont.smul continuous_id

/-- Continuity of `simplexToBallMap S` on `S.openSet`. -/
theorem continuousOn_simplexToBallMap {n : ℕ} {R : ℝ} (S : RegularSimplex n R) :
    ContinuousOn (simplexToBallMap S) (S.openSet : Set _) :=
  (continuous_simplexToBallMap S).continuousOn

/-- Global continuity of `ballToSimplexMap S`. -/
theorem continuous_ballToSimplexMap {n : ℕ} {R : ℝ} (S : RegularSimplex n R) :
    Continuous (ballToSimplexMap S) := by
  have ha := continuousOn_radialSlope_angularCos S
  have hb : ContinuousOn (fun y ↦ 1 - S.inradius / 3 * S.radialSlope (S.angularCos y))
      {y | S.inradius / 3 ≤ ‖y‖} := continuousOn_const.sub (continuousOn_const.mul ha)
  have hden2 : ∀ y ∈ {y : EuclideanSpace ℝ (Fin n) | S.inradius / 3 ≤ ‖y‖},
      Real.sqrt ((1 - S.inradius / 3 * S.radialSlope (S.angularCos y)) ^ 2 +
        4 * S.radialSlope (S.angularCos y) * ‖y‖) +
        (1 - S.inradius / 3 * S.radialSlope (S.angularCos y)) ≠ 0 := fun y hy ↦ by
    obtain ⟨hμ1, hμ2⟩ := S.angularCos_bounds
      (norm_ne_zero_iff.mp (ne_of_gt (lt_of_lt_of_le (by linarith [S.inradius_pos]) hy)))
    linarith [RegularSimplex.two_le_inv_denom S.inradius_pos (S.radialSlope_nonneg hμ1 hμ2) hy]
  have hg : ContinuousOn
      (fun y ↦ 2 / (Real.sqrt ((1 - S.inradius / 3 * S.radialSlope (S.angularCos y)) ^ 2 +
        4 * S.radialSlope (S.angularCos y) * ‖y‖) +
        (1 - S.inradius / 3 * S.radialSlope (S.angularCos y))))
      {y | S.inradius / 3 ≤ ‖y‖} := continuousOn_const.div
    ((((hb.pow 2).add ((continuousOn_const.mul ha).mul
      continuous_norm.continuousOn)).sqrt).add hb) hden2
  have hcont : Continuous S.ballToSimplexFactor := continuous_piecewise_norm (c := S.inradius / 3)
    (continuousOn_const.congr fun y hy ↦ ite_eq_left_iff.mpr (fun h ↦ (h hy).elim))
    (hg.congr fun y hy ↦ by
      unfold RegularSimplex.ballToSimplexFactor; split_ifs with hle
      · have heq : ‖y‖ = S.inradius / 3 := le_antisymm hle hy
        obtain ⟨hμ1, hμ2⟩ := S.angularCos_bounds
          (norm_ne_zero_iff.mp (by linarith [S.inradius_pos]))
        have ha_nn : 0 ≤ S.radialSlope (S.angularCos y) := S.radialSlope_nonneg hμ1 hμ2
        set a := S.radialSlope (S.angularCos y); dsimp only []
        rw [heq, show (1 - S.inradius / 3 * a) ^ 2 + 4 * a * (S.inradius / 3) =
            (1 + S.inradius / 3 * a) ^ 2 by ring, Real.sqrt_sq (by nlinarith [S.inradius_pos])]
        ring
      · rfl)
  exact hcont.smul continuous_id

/-- Continuity of `ballToSimplexMap S` on `Metric.ball 0 R`. -/
theorem continuousOn_ballToSimplexMap {n : ℕ} {R : ℝ} (S : RegularSimplex n R) :
    ContinuousOn (ballToSimplexMap S) (Metric.ball 0 R) :=
  (continuous_ballToSimplexMap S).continuousOn

/-! ### 3. Fréchet Derivatives on Smooth Chambers and `n ^ 2`-Bi-Lipschitz Bounds -/

/-- Pythagoras identity for a linear combination of two orthogonal vectors. -/
private theorem norm_sq_orth_smul_add {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {u v : E} (huv : ⟪u, v⟫_ℝ = 0) (a b : ℝ) :
    ‖a • u + b • v‖ ^ 2 = a ^ 2 * ‖u‖ ^ 2 + b ^ 2 * ‖v‖ ^ 2 := by
  rw [norm_add_sq_real, inner_smul_left, inner_smul_right, RCLike.conj_to_real, huv,
    norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs]
  ring

/-- Elementary operator-norm quadratic criterion for the polar Jacobian block. -/
private theorem polar_block_norm_le {A B D K : ℝ} (hA : 0 ≤ A) (hK : 0 < K) (hAK : A < K)
    (hquad : K ^ 2 * B ^ 2 ≤ (K ^ 2 - A ^ 2) * (K ^ 2 - D ^ 2)) (p q : ℝ) :
    (A * p + B * q) ^ 2 + D ^ 2 * q ^ 2 ≤ K ^ 2 * (p ^ 2 + q ^ 2) := by
  have hpos : 0 < K ^ 2 - A ^ 2 := by nlinarith
  have hdiff :
      (K ^ 2 - A ^ 2) * (K ^ 2 * (p ^ 2 + q ^ 2) - ((A * p + B * q) ^ 2 + D ^ 2 * q ^ 2)) =
      ((K ^ 2 - A ^ 2) * p - A * B * q) ^ 2 +
        ((K ^ 2 - A ^ 2) * (K ^ 2 - D ^ 2) - K ^ 2 * B ^ 2) * q ^ 2 := by ring
  nlinarith [sq_nonneg ((K ^ 2 - A ^ 2) * p - A * B * q), sq_nonneg q]

/-- Polynomial positivity helper for `n ≥ 3` used in `chamber_jacobian_ineq`. -/
private theorem poly_chamber_ge_three {n : ℕ} (hn : 3 ≤ n) :
    0 ≤ 4 * (n : ℝ) ^ 6 - 54 * (n : ℝ) ^ 4 + 60 * (n : ℝ) ^ 3 +
      7 * (n : ℝ) ^ 2 - 30 * (n : ℝ) + 9 := by
  by_cases hn3 : n = 3
  · subst hn3; norm_num
  · have hn4 : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 4 ≤ n)
    have hn_sq : (16 : ℝ) ≤ (n : ℝ) ^ 2 := by nlinarith
    linarith [mul_nonneg (pow_nonneg (by linarith : (0 : ℝ) ≤ n) 4)
        (by linarith : 0 ≤ 4 * (n : ℝ) ^ 2 - 54),
      mul_nonneg (by linarith : (0 : ℝ) ≤ n)
        (by linarith : 0 ≤ 60 * (n : ℝ) ^ 2 + 7 * (n : ℝ) - 30),
      show 4 * (n : ℝ) ^ 6 - 54 * (n : ℝ) ^ 4 + 60 * (n : ℝ) ^ 3 +
          7 * (n : ℝ) ^ 2 - 30 * (n : ℝ) + 9 =
        (n : ℝ) ^ 4 * (4 * (n : ℝ) ^ 2 - 54) +
          (n : ℝ) * (60 * (n : ℝ) ^ 2 + 7 * (n : ℝ) - 30) + 9 by ring]

/-- Algebraic inequality establishing `(n^4 - A^2)(n^4 - D^2) ≥ n^4 B^2` for all `n ≥ 2`
and all `μ ∈ [1 / n, 1]` on each open chamber. -/
private theorem chamber_jacobian_ineq {n : ℕ} (hn : 2 ≤ n) {μ A B D : ℝ}
    (hμ1 : (n : ℝ)⁻¹ ≤ μ) (hμ2 : μ ≤ 1) (hA0 : 0 ≤ A) (hB0 : 0 ≤ B) (hD0 : 0 ≤ D)
    (hD : D ≤ (n : ℝ) * μ) (hA : A ≤ 1 + ((n : ℝ) * μ - 1) * (6 - μ) / (3 - μ))
    (hB : B ≤ (6 * (n : ℝ) * μ - (n : ℝ) * μ ^ 2 - 3) / (μ * (3 - μ)) *
      Real.sqrt (1 - μ ^ 2)) :
    A < ((n : ℝ) ^ 2) ∧ ((n : ℝ) ^ 2) ^ 2 * B ^ 2 ≤
      (((n : ℝ) ^ 2) ^ 2 - A ^ 2) * (((n : ℝ) ^ 2) ^ 2 - D ^ 2) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast lt_of_lt_of_le (by norm_num : 0 < 2) hn
  have hn2 : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hμ_pos : 0 < μ := lt_of_lt_of_le (inv_pos.mpr hn_pos) hμ1
  have h3μ : 0 < 3 - μ := by linarith
  have h1μ2 : 0 ≤ 1 - μ ^ 2 := by nlinarith
  have hA_le_top : A ≤ (5 * (n : ℝ) - 3) / 2 := by
    have hstep : 1 + ((n : ℝ) * μ - 1) * (6 - μ) / (3 - μ) ≤ (5 * (n : ℝ) - 3) / 2 := by
      rw [← sub_nonneg, show (5 * (n : ℝ) - 3) / 2 - (1 + ((n : ℝ) * μ - 1) * (6 - μ) / (3 - μ)) =
          (1 - μ) * ((n : ℝ) * (15 - 2 * μ) - 3) / (2 * (3 - μ)) by
          field_simp [ne_of_gt h3μ]; ring]
      exact div_nonneg (mul_nonneg (by linarith) (by nlinarith)) (by linarith)
    linarith
  have hB_ratio : (6 * (n : ℝ) * μ - (n : ℝ) * μ ^ 2 - 3) / (μ * (3 - μ)) ≤
      (5 * (n : ℝ) - 3) / 2 := by
    rw [div_le_div_iff₀ (mul_pos hμ_pos h3μ) two_pos]
    linarith [mul_nonneg (by linarith : 0 ≤ 3 * (1 - μ)) (by nlinarith : 0 ≤ (n : ℝ) * μ - μ + 2),
      show (5 * (n : ℝ) - 3) * (μ * (3 - μ)) - 2 * (6 * (n : ℝ) * μ - (n : ℝ) * μ ^ 2 - 3) =
        3 * (1 - μ) * ((n : ℝ) * μ - μ + 2) by ring]
  have hB_sq : B ^ 2 ≤ ((5 * (n : ℝ) - 3) / 2) ^ 2 * (1 - μ ^ 2) := by
    have h1 := mul_self_le_mul_self hB0
      (le_trans hB (mul_le_mul_of_nonneg_right hB_ratio (Real.sqrt_nonneg _)))
    have h2 : ((5 * (n : ℝ) - 3) / 2 * Real.sqrt (1 - μ ^ 2)) *
        ((5 * (n : ℝ) - 3) / 2 * Real.sqrt (1 - μ ^ 2)) =
        ((5 * (n : ℝ) - 3) / 2) ^ 2 * (1 - μ ^ 2) := by
      rw [mul_mul_mul_comm, Real.mul_self_sqrt h1μ2]; ring
    nlinarith
  have hD_le_n : D ≤ (n : ℝ) := by nlinarith
  by_cases hn2eq : n = 2
  · subst hn2eq; norm_num at hμ1 hA hB_sq hD_le_n ⊢
    have hA_lin : A ≤ 5 * μ - 3 / 2 := by
      have hstep : 1 + (2 * μ - 1) * (6 - μ) / (3 - μ) ≤ 5 * μ - 3 / 2 := by
        rw [← sub_nonneg, show (5 * μ - 3 / 2) - (1 + (2 * μ - 1) * (6 - μ) / (3 - μ)) =
            3 * (μ - 1 / 2) * (1 - μ) / (3 - μ) by field_simp [ne_of_gt h3μ]; ring]
        exact div_nonneg (mul_nonneg (by linarith) (by linarith)) h3μ.le
      linarith
    refine ⟨by linarith, ?_⟩
    have hpoly : 16 * ((7 / 2) ^ 2 * (1 - μ ^ 2)) ≤ 12 * (16 - (5 * μ - 3 / 2) ^ 2) := by
      linarith [mul_nonneg (by linarith : 0 ≤ 104 * (μ - 1 / 2)) (by linarith : 0 ≤ 1 - μ),
        show 12 * (16 - (5 * μ - 3 / 2) ^ 2) - 16 * ((7 / 2) ^ 2 * (1 - μ ^ 2)) =
          104 * (μ - 1 / 2) * (1 - μ) + 24 * μ + 21 by ring]
    have hA_sq : A ^ 2 ≤ (5 * μ - 3 / 2) ^ 2 := by nlinarith
    have hD_sq : D ^ 2 ≤ 4 := by nlinarith
    have h16A : 0 ≤ 16 - (5 * μ - 3 / 2) ^ 2 := by nlinarith
    nlinarith
  · have hn3 : 3 ≤ n := by omega
    have hn3r : (3 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn3
    have ha0_lt : (5 * (n : ℝ) - 3) / 2 < (n : ℝ) ^ 2 := by nlinarith
    refine ⟨lt_of_le_of_lt hA_le_top ha0_lt, ?_⟩
    set a₀ := (5 * (n : ℝ) - 3) / 2; set K2 := ((n : ℝ) ^ 2) ^ 2
    have hB_sq_le : B ^ 2 ≤ a₀ ^ 2 := by nlinarith [sq_nonneg μ]
    have hA_sq_le : A ^ 2 ≤ a₀ ^ 2 := pow_le_pow_left₀ hA0 hA_le_top 2
    have hD_sq_le : D ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ hD0 hD_le_n 2
    have htop : K2 * a₀ ^ 2 ≤ (K2 - a₀ ^ 2) * (K2 - (n : ℝ) ^ 2) := by
      have hfac : 4 * ((K2 - a₀ ^ 2) * (K2 - (n : ℝ) ^ 2) - K2 * a₀ ^ 2) =
          (n : ℝ) ^ 2 * (4 * (n : ℝ) ^ 6 - 54 * (n : ℝ) ^ 4 + 60 * (n : ℝ) ^ 3 +
            7 * (n : ℝ) ^ 2 - 30 * (n : ℝ) + 9) := by dsimp [a₀, K2]; ring
      linarith [mul_nonneg (sq_nonneg (n : ℝ)) (poly_chamber_ge_three hn3)]
    have hK2D : 0 ≤ K2 - (n : ℝ) ^ 2 :=
      sub_nonneg.mpr (pow_le_pow_left₀ hn_pos.le (by nlinarith : (n : ℝ) ≤ (n : ℝ) ^ 2) 2)
    have hK2A : 0 ≤ K2 - a₀ ^ 2 := sub_nonneg.mpr (pow_le_pow_left₀ (by linarith) ha0_lt.le 2)
    calc K2 * B ^ 2 ≤ K2 * a₀ ^ 2 := mul_le_mul_of_nonneg_left hB_sq_le (sq_nonneg _)
      _ ≤ (K2 - a₀ ^ 2) * (K2 - (n : ℝ) ^ 2) := htop
      _ ≤ (K2 - A ^ 2) * (K2 - D ^ 2) :=
          mul_le_mul (by linarith) (by linarith) hK2D (by linarith)

/-- Operator norm bound for a rank-1 perturbed scalar operator in the `(θ, w)` polar basis. -/
private theorem opNorm_polar_block_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {θ w : E} (hθ : ‖θ‖ = 1)
    {A B C D K α β δ : ℝ} (hA : 0 ≤ A) (hC : 0 ≤ C) (hK : 0 < K) (hAK : A < K)
    (hB : B = C * ‖w‖) (hquad : K ^ 2 * B ^ 2 ≤ (K ^ 2 - A ^ 2) * (K ^ 2 - D ^ 2))
    (hα0 : 0 ≤ α) (hαA : α ≤ A) (hβC : |β| ≤ C) (hδ0 : 0 ≤ δ) (hδD : δ ≤ D)
    (T : E →L[ℝ] E)
    (hT : ∀ v, T v = (α * ⟪θ, v⟫_ℝ + β * ⟪w, v - ⟪θ, v⟫_ℝ • θ⟫_ℝ) • θ +
      δ • (v - ⟪θ, v⟫_ℝ • θ)) : ‖T‖ ≤ K := by
  have hθ_inner : ⟪θ, θ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hθ, one_pow]
  refine ContinuousLinearMap.opNorm_le_bound T hK.le fun v ↦ ?_
  set p := |⟪θ, v⟫_ℝ|; set vperp := v - ⟪θ, v⟫_ℝ • θ; set q := ‖vperp‖
  have horth : ⟪θ, vperp⟫_ℝ = 0 := by
    rw [inner_sub_right, inner_smul_right, hθ_inner, mul_one, sub_self]
  have hpyth_v : ‖v‖ ^ 2 = p ^ 2 + q ^ 2 := by
    conv_lhs => rw [show v = ⟪θ, v⟫_ℝ • θ + (1 : ℝ) • vperp by simp [vperp]]
    rw [norm_sq_orth_smul_add horth, hθ]; simp [p, q, sq_abs]
  have hTv_sq : ‖T v‖ ^ 2 = (α * ⟪θ, v⟫_ℝ + β * ⟪w, vperp⟫_ℝ) ^ 2 + δ ^ 2 * q ^ 2 := by
    rw [hT v, norm_sq_orth_smul_add horth, hθ, one_pow, mul_one]
  have htri : |α * ⟪θ, v⟫_ℝ + β * ⟪w, vperp⟫_ℝ| ≤ A * p + B * q := by
    have hcs : |β * ⟪w, vperp⟫_ℝ| ≤ B * q := by
      rw [abs_mul, hB, mul_assoc]
      exact mul_le_mul hβC (abs_real_inner_le_norm w vperp) (abs_nonneg _) hC
    calc |α * ⟪θ, v⟫_ℝ + β * ⟪w, vperp⟫_ℝ|
        ≤ |α * ⟪θ, v⟫_ℝ| + |β * ⟪w, vperp⟫_ℝ| := abs_add_le _ _
      _ = α * p + |β * ⟪w, vperp⟫_ℝ| := by rw [abs_mul, abs_of_nonneg hα0]
      _ ≤ A * p + B * q := by linarith [mul_le_mul_of_nonneg_right hαA (abs_nonneg ⟪θ, v⟫_ℝ)]
  have h1 : (α * ⟪θ, v⟫_ℝ + β * ⟪w, vperp⟫_ℝ) ^ 2 ≤ (A * p + B * q) ^ 2 := by
    rw [← sq_abs (α * ⟪θ, v⟫_ℝ + β * ⟪w, vperp⟫_ℝ)]
    exact pow_le_pow_left₀ (abs_nonneg _) htri 2
  have h2 : δ ^ 2 * q ^ 2 ≤ D ^ 2 * q ^ 2 :=
    mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδ0 hδD 2) (sq_nonneg q)
  have hsq : ‖T v‖ ^ 2 ≤ (K * ‖v‖) ^ 2 := by
    rw [hTv_sq, mul_pow, hpyth_v]; linarith [polar_block_norm_le hA hK hAK hquad p q]
  nlinarith [norm_nonneg (T v), mul_nonneg hK.le (norm_nonneg v)]

/-- Derivative of `S.radialSlope` at any `μ < 3`. -/
private theorem hasDerivAt_radialSlope {n : ℕ} {R : ℝ} (S : RegularSimplex n R) {μ : ℝ}
    (h3μ : 0 < 3 - μ) :
    HasDerivAt S.radialSlope
      (3 * (6 * (n : ℝ) * μ - (n : ℝ) * μ ^ 2 - 3) / (S.inradius * (3 - μ) ^ 2)) μ := by
  have hnum : HasDerivAt (fun s : ℝ ↦ 3 * s * ((n : ℝ) * s - 1))
      (3 * (2 * (n : ℝ) * μ - 1)) μ := by
    have h1 : HasDerivAt (fun s : ℝ ↦ 3 * s) 3 μ := by
      simpa using (hasDerivAt_id μ).const_mul (3 : ℝ)
    have h2 : HasDerivAt (fun s : ℝ ↦ (n : ℝ) * s - 1) (n : ℝ) μ := by
      simpa using ((hasDerivAt_id μ).const_mul (n : ℝ)).sub_const (1 : ℝ)
    exact (h1.mul h2).congr_deriv (by ring)
  have hden : HasDerivAt (fun s : ℝ ↦ S.inradius * (3 - s)) (-S.inradius) μ :=
    (((hasDerivAt_const μ (3 : ℝ)).sub (hasDerivAt_id μ)).const_mul S.inradius).congr_deriv
      (by ring)
  have hdiv : HasDerivAt S.radialSlope _ μ :=
    (hnum.div hden (mul_ne_zero (ne_of_gt S.inradius_pos) (ne_of_gt h3μ))).congr_of_eventuallyEq
      (Eventually.of_forall fun _ ↦ rfl)
  exact hdiv.congr_deriv (by field_simp [ne_of_gt S.inradius_pos, ne_of_gt h3μ]; ring)

/-- Explicit Fréchet derivative of `simplexToBallMap S` on a smooth open chamber, bundled as a
`ContinuousLinearEquiv` whose forward and inverse operator norms are both at most `n ^ 2`. -/
private theorem hasFDerivAt_simplexToBallMap_chamber {n : ℕ} {R : ℝ} (S : RegularSimplex n R)
    {x : EuclideanSpace ℝ (Fin n)} (hx_open : x ∈ (S.openSet : Set _))
    (hx_rad : S.inradius / 3 < ‖x‖) {i : Fin (n + 1)}
    (hi : ∀ j, j ≠ i → ⟪x, S.facetNormal j⟫_ℝ < ⟪x, S.facetNormal i⟫_ℝ) :
    ∃ L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n),
      HasFDerivAt (simplexToBallMap S) L.toContinuousLinearMap x ∧
      ‖L.toContinuousLinearMap‖ ≤ (n : ℝ) ^ 2 ∧
      ‖L.symm.toContinuousLinearMap‖ ≤ (n : ℝ) ^ 2 := by
  set r := S.inradius; set u := S.facetNormal i; set t := ‖x‖
  have ht_pos : 0 < t := lt_trans (by linarith [S.inradius_pos]) hx_rad
  have hx_ne : x ≠ 0 := norm_ne_zero_iff.mp (ne_of_gt ht_pos)
  set θ : EuclideanSpace ℝ (Fin n) := t⁻¹ • x
  have hθ_norm : ‖θ‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr ht_pos),
      inv_mul_cancel₀ (ne_of_gt ht_pos)]
  have hθ_inner : ⟪θ, θ⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hθ_norm, one_pow]
  have hmax_eq : S.maxFacetDot x = ⟪x, u⟫_ℝ := le_antisymm
    (Finset.sup'_le _ _ fun j _ ↦ if hji : j = i then hji ▸ le_rfl else (hi j hji).le)
    (Finset.le_sup' (f := fun j ↦ ⟪x, S.facetNormal j⟫_ℝ) (Finset.mem_univ i))
  set μ := ⟪x, u⟫_ℝ / t
  have hμ_eq : μ = S.angularCos x := by rw [RegularSimplex.angularCos, hmax_eq]
  obtain ⟨hμ1, hμ2⟩ := hμ_eq ▸ S.angularCos_bounds hx_ne
  have hμ_pos : 0 < μ := lt_of_lt_of_le (inv_pos.mpr S.n_pos) hμ1
  have h3μ : 0 < 3 - μ := by linarith
  have hθu : ⟪θ, u⟫_ℝ = μ := by
    dsimp [θ, μ]; rw [inner_smul_left, RCLike.conj_to_real, div_eq_inv_mul]
  set w : EuclideanSpace ℝ (Fin n) := u - μ • θ
  have hwθ : ⟪w, θ⟫_ℝ = 0 := by
    rw [inner_sub_left, inner_smul_left, RCLike.conj_to_real, hθ_inner, real_inner_comm, hθu]; ring
  have hw_norm : ‖w‖ = Real.sqrt (1 - μ ^ 2) := by
    rw [← Real.sqrt_sq (norm_nonneg w)]; congr 1; dsimp only [w]
    rw [norm_sub_sq_real, S.norm_facetNormal, inner_smul_right, real_inner_comm, hθu,
      norm_smul, Real.norm_eq_abs, hθ_norm, mul_one, sq_abs]; ring
  set m := S.radialSlope μ
  set m' := 3 * (6 * (n : ℝ) * μ - (n : ℝ) * μ ^ 2 - 3) / (r * (3 - μ) ^ 2)
  set D := 1 + m * (t - r / 3); set A := 1 + m * (2 * t - r / 3)
  set C := m' * (t - r / 3); set B := C * Real.sqrt (1 - μ ^ 2)
  have hm_nn : 0 ≤ m := S.radialSlope_nonneg hμ1 hμ2
  have hnμ_ge : 1 ≤ (n : ℝ) * μ := by
    calc (1 : ℝ) = (n : ℝ) * (n : ℝ)⁻¹ := (mul_inv_cancel₀ (ne_of_gt S.n_pos)).symm
    _ ≤ (n : ℝ) * μ := mul_le_mul_of_nonneg_left hμ1 S.n_pos.le
  have hm'_nn : 0 ≤ m' := div_nonneg (by nlinarith) (mul_nonneg S.inradius_pos.le (sq_nonneg _))
  have hD_ge1 : 1 ≤ D := le_add_of_nonneg_right (mul_nonneg hm_nn (by linarith))
  have hA_ge1 : 1 ≤ A := le_add_of_nonneg_right (mul_nonneg hm_nn (by linarith [S.inradius_pos]))
  have hC_nn : 0 ≤ C := mul_nonneg hm'_nn (by linarith)
  have hD_pos : 0 < D := lt_of_lt_of_le zero_lt_one hD_ge1
  have hA_pos : 0 < A := lt_of_lt_of_le zero_lt_one hA_ge1
  let Lmap : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    D • ContinuousLinearMap.id ℝ _ + (((A - D) • innerSL ℝ θ + C • innerSL ℝ w).smulRight θ)
  let Mmap : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    D⁻¹ • ContinuousLinearMap.id ℝ _ +
      (((A⁻¹ - D⁻¹) • innerSL ℝ θ - (C / (A * D)) • innerSL ℝ w).smulRight θ)
  have hL_apply : ∀ v, Lmap v = D • v + ((A - D) * ⟪θ, v⟫_ℝ + C * ⟪w, v⟫_ℝ) • θ := fun _ ↦ by
    simp [Lmap]
  have hM_apply : ∀ v, Mmap v =
      D⁻¹ • v + ((A⁻¹ - D⁻¹) * ⟪θ, v⟫_ℝ - (C / (A * D)) * ⟪w, v⟫_ℝ) • θ := fun _ ↦ by
    simp [Mmap]
  have hML : ∀ h, Mmap (Lmap h) = h := fun h ↦ by
    rw [hL_apply, hM_apply, smul_add, inner_add_right, inner_add_right]
    simp only [inner_smul_right, hθ_inner, hwθ]
    rw [smul_smul, smul_smul, inv_mul_cancel₀ (ne_of_gt hD_pos), one_smul, add_assoc, ← add_smul,
      show D⁻¹ * ((A - D) * ⟪θ, h⟫_ℝ + C * ⟪w, h⟫_ℝ) +
        ((A⁻¹ - D⁻¹) * (D * ⟪θ, h⟫_ℝ + ((A - D) * ⟪θ, h⟫_ℝ + C * ⟪w, h⟫_ℝ) * 1) -
          C / (A * D) * (D * ⟪w, h⟫_ℝ + ((A - D) * ⟪θ, h⟫_ℝ + C * ⟪w, h⟫_ℝ) * 0)) = 0 by
        field_simp [ne_of_gt hA_pos, ne_of_gt hD_pos]; ring, zero_smul, add_zero]
  have hLM : ∀ v, Lmap (Mmap v) = v := fun v ↦ by
    rw [hM_apply, hL_apply, smul_add, inner_add_right, inner_add_right]
    simp only [inner_smul_right, hθ_inner, hwθ]
    rw [smul_smul, smul_smul, mul_inv_cancel₀ (ne_of_gt hD_pos), one_smul, add_assoc, ← add_smul,
      show D * ((A⁻¹ - D⁻¹) * ⟪θ, v⟫_ℝ - C / (A * D) * ⟪w, v⟫_ℝ) +
        ((A - D) * (D⁻¹ * ⟪θ, v⟫_ℝ + ((A⁻¹ - D⁻¹) * ⟪θ, v⟫_ℝ - C / (A * D) * ⟪w, v⟫_ℝ) * 1) +
          C * (D⁻¹ * ⟪w, v⟫_ℝ + ((A⁻¹ - D⁻¹) * ⟪θ, v⟫_ℝ - C / (A * D) * ⟪w, v⟫_ℝ) * 0)) = 0 by
        field_simp [ne_of_gt hA_pos, ne_of_gt hD_pos]; ring, zero_smul, add_zero]
  let L : EuclideanSpace ℝ (Fin n) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
    ⟨⟨Lmap.toLinearMap, Mmap, hML, hLM⟩, Lmap.continuous, Mmap.continuous⟩
  have hderiv : HasFDerivAt (simplexToBallMap S) Lmap x := by
    let U : Set (EuclideanSpace ℝ (Fin n)) :=
      {y | r / 3 < ‖y‖} ∩ ⋂ j ∈ Finset.univ.erase i, {y | ⟪y, S.facetNormal j⟫_ℝ < ⟪y, u⟫_ℝ}
    have hU_open : IsOpen U := (isOpen_lt continuous_const continuous_norm).inter
      (isOpen_biInter_finset fun _ _ ↦
        isOpen_lt (continuous_id.inner continuous_const) (continuous_id.inner continuous_const))
    have hxU : x ∈ U := ⟨hx_rad, by
      simp only [Set.mem_iInter, Set.mem_ofPred_eq]
      exact fun j hj ↦ hi j (Finset.ne_of_mem_erase hj)⟩
    have heq_ev : simplexToBallMap S =ᶠ[𝓝 x]
        fun y ↦ (1 + S.radialSlope (⟪y, u⟫_ℝ / ‖y‖) * (‖y‖ - r / 3)) • y := by
      filter_upwards [hU_open.mem_nhds hxU] with y hy
      rw [simplexToBallMap, RegularSimplex.simplexLambda,
        ite_eq_right_iff.mpr (fun h ↦ (not_le_of_gt hy.1 h).elim), RegularSimplex.angularCos,
        show S.maxFacetDot y = ⟪y, u⟫_ℝ from le_antisymm
          (Finset.sup'_le _ _ fun j _ ↦ if hji : j = i then hji ▸ le_rfl else by
            have hj := hy.2; simp only [Set.mem_iInter, Set.mem_ofPred_eq] at hj
            exact (hj j (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)).le)
          (Finset.le_sup' (f := fun j ↦ ⟪y, S.facetNormal j⟫_ℝ) (Finset.mem_univ i))]
    have hnorm_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖) (innerSL ℝ θ) x :=
      (((Real.hasDerivAt_sqrt (pow_ne_zero 2 (ne_of_gt ht_pos))).comp_hasFDerivAt x
        (hasFDerivAt_id x).norm_sq).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ by simp [Real.sqrt_sq (norm_nonneg y)])).congr_fderiv (by
          ext h; simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
            smul_apply, innerSL_apply_apply, smul_eq_mul, θ, inner_smul_left, RCLike.conj_to_real]
          rw [Real.sqrt_sq (norm_nonneg x)]; dsimp [t]; field_simp [ne_of_gt ht_pos]; ring)
    have hdot_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, u⟫_ℝ) (innerSL ℝ u) x :=
      ((innerSL ℝ u).hasFDerivAt (x := x)).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ real_inner_comm u y)
    have hmu_fd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ⟪y, u⟫_ℝ / ‖y‖)
        (t⁻¹ • innerSL ℝ w) x := by
      have hinv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖⁻¹)
          (-(t ^ 2)⁻¹ • innerSL ℝ θ) x :=
        ((hasDerivAt_inv (ne_of_gt ht_pos)).comp_hasFDerivAt x hnorm_fd).congr_fderiv
          (by ext h; simp [t])
      exact ((hdot_fd.mul hinv).congr_of_eventuallyEq
        (Eventually.of_forall fun y ↦ (div_eq_mul_inv _ _).symm)).congr_fderiv (by
          ext h; simp only [add_apply, smul_apply, innerSL_apply_apply, smul_eq_mul, w,
            inner_sub_left, inner_smul_left, RCLike.conj_to_real]
          dsimp [μ, t]; field_simp [ne_of_gt ht_pos]; ring)
    have hm_fd : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) ↦ S.radialSlope (⟪y, u⟫_ℝ / ‖y‖))
        ((m' * t⁻¹) • innerSL ℝ w) x := by
      have hcomp := (hasDerivAt_radialSlope S h3μ).comp_hasFDerivAt x hmu_fd
      exact (hcomp.congr_of_eventuallyEq (Eventually.of_forall fun _ ↦ rfl)).congr_fderiv
        (by ext h; simp [m', r]; ring)
    have hlam_fd : HasFDerivAt
        (fun y : EuclideanSpace ℝ (Fin n) ↦ 1 + S.radialSlope (⟪y, u⟫_ℝ / ‖y‖) * (‖y‖ - r / 3))
        (m • innerSL ℝ θ + (C * t⁻¹) • innerSL ℝ w) x :=
      ((hasFDerivAt_const (1 : ℝ) x).add (hm_fd.mul (hnorm_fd.sub_const (r / 3)))).congr_fderiv (by
        ext h; simp only [add_apply, smul_apply, zero_add, innerSL_apply_apply, smul_eq_mul]
        dsimp [m, C, μ, t]; ring)
    exact ((hlam_fd.smul (hasFDerivAt_id x)).congr_fderiv (by
      ext h; rw [hL_apply]
      simp only [add_apply, smul_apply, ContinuousLinearMap.id_apply,
        ContinuousLinearMap.smulRight_apply, innerSL_apply_apply, smul_eq_mul]
      have hx_eq : id x = t • θ := by
        dsimp only [id, θ]; rw [smul_smul, mul_inv_cancel₀ (ne_of_gt ht_pos), one_smul]
      rw [show 1 + S.radialSlope (⟪x, u⟫_ℝ / ‖x‖) * (‖x‖ - r / 3) = D from rfl, hx_eq, smul_smul,
        show (m * ⟪θ, h⟫_ℝ + C * t⁻¹ * ⟪w, h⟫_ℝ) * t = (A - D) * ⟪θ, h⟫_ℝ + C * ⟪w, h⟫_ℝ by
          dsimp [A, D]; field_simp [ne_of_gt ht_pos]; ring, add_comm])).congr_of_eventuallyEq heq_ev
  have htx : t < r / μ := by
    have hlt : ⟪x, u⟫_ℝ < r := hmax_eq ▸ (S.mem_openSet_iff_maxFacetDot_lt x).mp hx_open
    rw [lt_div_iff₀ hμ_pos]
    linarith [show t * μ = ⟪x, u⟫_ℝ by dsimp [μ]; rw [mul_div_cancel₀ _ (ne_of_gt ht_pos)]]
  have hD_le : D ≤ (n : ℝ) * μ := by
    have h2 : 1 + m * (r / μ - r / 3) = (n : ℝ) * μ := by
      dsimp [m]; rw [RegularSimplex.radialSlope]
      field_simp [ne_of_gt S.inradius_pos, ne_of_gt hμ_pos, ne_of_gt h3μ]; ring
    dsimp only [D]
    linarith [mul_le_mul_of_nonneg_left (by linarith : t - r / 3 ≤ r / μ - r / 3) hm_nn]
  have hA_le : A ≤ 1 + ((n : ℝ) * μ - 1) * (6 - μ) / (3 - μ) := by
    have h2 : 1 + m * (2 * (r / μ) - r / 3) = 1 + ((n : ℝ) * μ - 1) * (6 - μ) / (3 - μ) := by
      dsimp [m]; rw [RegularSimplex.radialSlope]
      field_simp [ne_of_gt S.inradius_pos, ne_of_gt hμ_pos, ne_of_gt h3μ]; ring
    dsimp only [A]
    linarith [mul_le_mul_of_nonneg_left (by linarith : 2 * t - r / 3 ≤ 2 * (r / μ) - r / 3) hm_nn]
  have hB_le : B ≤ (6 * (n : ℝ) * μ - (n : ℝ) * μ ^ 2 - 3) / (μ * (3 - μ)) *
      Real.sqrt (1 - μ ^ 2) := by
    have hC_le : C ≤ (6 * (n : ℝ) * μ - (n : ℝ) * μ ^ 2 - 3) / (μ * (3 - μ)) := by
      have h2 : m' * (r / μ - r / 3) = (6 * (n : ℝ) * μ - (n : ℝ) * μ ^ 2 - 3) / (μ * (3 - μ)) := by
        dsimp only [m']; have hr0 : r ≠ 0 := ne_of_gt S.inradius_pos
        field_simp [hr0, ne_of_gt hμ_pos, ne_of_gt h3μ]
      dsimp only [C]
      linarith [mul_le_mul_of_nonneg_left (by linarith : t - r / 3 ≤ r / μ - r / 3) hm'_nn]
    exact mul_le_mul_of_nonneg_right hC_le (Real.sqrt_nonneg _)
  obtain ⟨hA_lt_K, hquad_K⟩ := chamber_jacobian_ineq S.hn hμ1 hμ2 hA_pos.le
    (mul_nonneg hC_nn (Real.sqrt_nonneg _)) hD_pos.le hD_le hA_le hB_le
  have hK_pos : 0 < (n : ℝ) ^ 2 := sq_pos_of_pos S.n_pos
  have hw_perp : ∀ v, ⟪w, v⟫_ℝ = ⟪w, v - ⟪θ, v⟫_ℝ • θ⟫_ℝ := fun v ↦ by
    rw [inner_sub_right, inner_smul_right, hwθ, mul_zero, sub_zero]
  have hL_norm : ‖Lmap‖ ≤ (n : ℝ) ^ 2 :=
    opNorm_polar_block_le hθ_norm hA_pos.le hC_nn hK_pos hA_lt_K (by rw [hw_norm]) hquad_K
      hA_pos.le le_rfl (by rw [abs_of_nonneg hC_nn]) hD_pos.le le_rfl Lmap fun v ↦ by
        rw [hL_apply, hw_perp v]; module
  have hM_norm : ‖Mmap‖ ≤ (n : ℝ) ^ 2 :=
    opNorm_polar_block_le hθ_norm hA_pos.le hC_nn hK_pos hA_lt_K (by rw [hw_norm]) hquad_K
      (inv_nonneg.mpr hA_pos.le) (le_trans (inv_le_one_of_one_le₀ hA_ge1) hA_ge1)
      (by rw [abs_neg, abs_of_nonneg (div_nonneg hC_nn (mul_pos hA_pos hD_pos).le)]
          exact div_le_self hC_nn (by nlinarith))
      (inv_nonneg.mpr hD_pos.le) (le_trans (inv_le_one_of_one_le₀ hD_ge1) hD_ge1) Mmap fun v ↦ by
        rw [hM_apply, hw_perp v]; module
  exact ⟨L, (by ext v; rfl : L.toContinuousLinearMap = Lmap).symm ▸ hderiv,
    (by ext v; rfl : L.toContinuousLinearMap = Lmap).symm ▸ hL_norm,
    (by ext v; rfl : L.symm.toContinuousLinearMap = Mmap).symm ▸ hM_norm⟩

/-! ### 4. Segment-Splitting Mean-Value Criterion off Finite Quadrics -/

/-- A real quadratic with nonzero leading coefficient has at most two roots. -/
private theorem finite_quad_roots {a b c : ℝ} (ha : a ≠ 0) :
    {t : ℝ | a * t ^ 2 + b * t + c = 0}.Finite := by
  let d := Real.sqrt (b ^ 2 - 4 * a * c)
  refine (Set.toFinite ({(-b + d) / (2 * a), (-b - d) / (2 * a)} : Set ℝ)).subset fun t ht ↦ ?_
  simp only [Set.mem_ofPred_eq] at ht
  have hsq : (2 * a * t + b) ^ 2 = b ^ 2 - 4 * a * c := by linear_combination 4 * a * ht
  have hd_sq : d ^ 2 = (2 * a * t + b) ^ 2 := by
    dsimp only [d]; rw [← hsq]; exact Real.sq_sqrt (sq_nonneg _)
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hd_sq.symm with h | h
  · left; field_simp [ha]; linarith
  · right; field_simp [ha]; linarith

/-- One-dimensional mean value estimate on `[a, b]` with finitely many exceptional points in
`(a, b)`. -/
private theorem norm_sub_le_of_hasDerivAt_off_finset {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {g : ℝ → E} {M : ℝ} (F : Finset ℝ) :
    ∀ k : ℕ, ∀ a b : ℝ, a ≤ b → (F.filter (fun t ↦ a < t ∧ t < b)).card ≤ k →
      ContinuousOn g (Set.Icc a b) →
      (∀ t ∈ Set.Ioo a b, t ∉ F → ∃ g', HasDerivAt g g' t ∧ ‖g'‖ ≤ M) →
      ‖g b - g a‖ ≤ M * (b - a) := by
  intro k; induction k with
  | zero =>
    intro a b hab hcard hcont hderiv
    rcases eq_or_lt_of_le hab with rfl | hlt
    · simp
    · have hempty : ∀ t ∈ Set.Ioo a b, t ∉ F := fun t ht htF ↦ by
        have : 0 < (F.filter (fun s ↦ a < s ∧ s < b)).card :=
          Finset.card_pos.mpr ⟨t, Finset.mem_filter.mpr ⟨htF, ht.1, ht.2⟩⟩
        omega
      have hopen : ∀ x ∈ Set.Ioo a b, ∀ y ∈ Set.Ioo a b, x ≤ y → ‖g y - g x‖ ≤ M * (y - x) := by
        intro x hx y hy hxy; classical
        let g' : ℝ → E := fun t ↦
          if h : t ∈ Set.Ioo a b then (hderiv t h (hempty t h)).choose else 0
        have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le (f' := g')
          (fun t ht ↦ by
            dsimp only [g']; rw [dite_eq_left_of_eq_true (eq_true ht)]
            exact (hderiv t ht (hempty t ht)).choose_spec.1.hasDerivWithinAt)
          (fun t ht ↦ by
            dsimp only [g']; rw [dite_eq_left_of_eq_true (eq_true ht)]
            exact (hderiv t ht (hempty t ht)).choose_spec.2)
          (convex_Ioo a b) hx hy
        rwa [Real.norm_eq_abs, abs_of_nonneg (sub_nonneg.mpr hxy)] at hmvt
      have hfix_y : ∀ y ∈ Set.Ioo a b, ‖g y - g a‖ ≤ M * (y - a) := fun y hy ↦ by
        have hca : ContinuousWithinAt g (Set.Ioo a y) a :=
          (hcont a ⟨le_rfl, hab⟩).mono (fun t ht ↦ ⟨ht.1.le, (lt_trans ht.2 hy.2).le⟩)
        refine le_of_tendsto_of_tendsto
          (((continuousWithinAt_const.sub hca).norm).mono_left
            (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hy.1)))
          (continuousWithinAt_const.mul (continuousWithinAt_const.sub continuousWithinAt_id)) ?_
        filter_upwards [Ioo_mem_nhdsGT hy.1] with x hx
        exact hopen x ⟨hx.1, lt_trans hx.2 hy.2⟩ y hy hx.2.le
      have hcb : ContinuousWithinAt g (Set.Ioo a b) b :=
        (hcont b ⟨hab, le_rfl⟩).mono (fun t ht ↦ ⟨ht.1.le, ht.2.le⟩)
      refine le_of_tendsto_of_tendsto
        (((hcb.sub continuousWithinAt_const).norm).mono_left
          (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsLT hlt)))
        (continuousWithinAt_const.mul (continuousWithinAt_id.sub continuousWithinAt_const)) ?_
      filter_upwards [Ioo_mem_nhdsLT hlt] with y hy; exact hfix_y y hy
  | succ k ih =>
    intro a b hab hcard hcont hderiv
    set S := F.filter (fun t ↦ a < t ∧ t < b)
    by_cases hne : S.Nonempty
    · set c := S.min' hne; have hcS : c ∈ S := Finset.min'_mem S hne
      have hcab : a < c ∧ c < b := (Finset.mem_filter.mp hcS).2
      have hleft_card : (F.filter (fun t ↦ a < t ∧ t < c)).card ≤ 0 := by
        rw [Nat.le_zero, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        exact fun t htF ⟨hat, htc⟩ ↦ not_le_of_gt htc
          (Finset.min'_le S t (Finset.mem_filter.mpr ⟨htF, hat, lt_trans htc hcab.2⟩))
      have hright_card : (F.filter (fun t ↦ c < t ∧ t < b)).card ≤ k := by
        have hss : F.filter (fun t ↦ c < t ∧ t < b) ⊂ S :=
          (Finset.ssubset_iff_of_subset fun t ht ↦ by
            obtain ⟨htF, hct, htb⟩ := Finset.mem_filter.mp ht
            exact Finset.mem_filter.mpr ⟨htF, lt_trans hcab.1 hct, htb⟩).mpr ⟨c, hcS, by simp⟩
        have hlt := Finset.card_lt_card hss; omega
      have h1 := ih a c hcab.1.le (le_trans hleft_card (Nat.zero_le k))
        (hcont.mono (Set.Icc_subset_Icc_right hcab.2.le))
        (fun t ht htF ↦ hderiv t ⟨ht.1, lt_trans ht.2 hcab.2⟩ htF)
      have h2 := ih c b hcab.2.le hright_card
        (hcont.mono (Set.Icc_subset_Icc_left hcab.1.le))
        (fun t ht htF ↦ hderiv t ⟨lt_trans hcab.1 ht.1, ht.2⟩ htF)
      calc ‖g b - g a‖ = ‖(g b - g c) + (g c - g a)‖ := by abel_nf
        _ ≤ ‖g b - g c‖ + ‖g c - g a‖ := norm_add_le _ _
        _ ≤ M * (b - c) + M * (c - a) := add_le_add h2 h1
        _ = M * (b - a) := by ring
    · rw [Finset.not_nonempty_iff_eq_empty] at hne
      exact ih a b hab (by change S.card ≤ k; rw [hne]; simp) hcont hderiv

/-- Dense open complement of finitely many hyperplanes `{⟪·, w⟫ = 0}` with `w ≠ 0`. -/
private theorem dense_iInter_inner_ne_zero {n : ℕ} (W : Finset (EuclideanSpace ℝ (Fin n)))
    (hW : ∀ w ∈ W, w ≠ 0) : Dense (⋂ w ∈ W, {z : EuclideanSpace ℝ (Fin n) | ⟪z, w⟫_ℝ ≠ 0}) := by
  have haux : ∀ S : Finset (EuclideanSpace ℝ (Fin n)), (∀ w ∈ S, w ≠ 0) →
      IsOpen (⋂ w ∈ S, {z : EuclideanSpace ℝ (Fin n) | ⟪z, w⟫_ℝ ≠ 0}) ∧
      Dense (⋂ w ∈ S, {z : EuclideanSpace ℝ (Fin n) | ⟪z, w⟫_ℝ ≠ 0}) := by
    intro S; classical
    induction S using Finset.induction with
    | empty => intro _; simp [isOpen_univ, dense_univ]
    | @insert w S _ ih =>
      intro hne
      obtain ⟨hS_open, hS_dense⟩ := ih (fun u hu ↦ hne u (Finset.mem_insert_of_mem hu))
      have hw0 : w ≠ 0 := hne w (Finset.mem_insert_self w S)
      have hGw_open : IsOpen {z : EuclideanSpace ℝ (Fin n) | ⟪z, w⟫_ℝ ≠ 0} :=
        isOpen_ne_fun (continuous_id.inner continuous_const) continuous_const
      have hGw_dense : Dense {z : EuclideanSpace ℝ (Fin n) | ⟪z, w⟫_ℝ ≠ 0} :=
        Metric.dense_iff.mpr fun z ε hε ↦ by
          by_cases hzw : ⟪z, w⟫_ℝ = 0
          · refine ⟨z + (ε / (2 * ‖w‖)) • w, ?_, ?_⟩
            · rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul,
                Real.norm_eq_abs, abs_of_pos (div_pos hε (mul_pos two_pos (norm_pos_iff.mpr hw0))),
                div_mul_eq_mul_div, mul_div_mul_right _ _ (norm_ne_zero_iff.mpr hw0)]; linarith
            · rw [Set.mem_ofPred_eq, inner_add_left, hzw, zero_add, inner_smul_left,
                RCLike.conj_to_real, real_inner_self_eq_norm_sq]
              exact mul_ne_zero (div_ne_zero (ne_of_gt hε)
                (mul_ne_zero two_ne_zero (norm_ne_zero_iff.mpr hw0)))
                (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw0))
          · exact ⟨z, Metric.mem_ball_self hε, hzw⟩
      rw [show (⋂ u ∈ insert w S, {z : EuclideanSpace ℝ (Fin n) | ⟪z, u⟫_ℝ ≠ 0}) =
          {z | ⟪z, w⟫_ℝ ≠ 0} ∩ ⋂ u ∈ S, {z | ⟪z, u⟫_ℝ ≠ 0} by ext z; simp]
      exact ⟨hGw_open.inter hS_open, hGw_dense.inter_of_isOpen_left hS_dense hGw_open⟩
  exact (haux W hW).2

/-- General Lipschitz criterion on an open convex set in `EuclideanSpace ℝ (Fin n)` from an
operator-norm bound on the Fréchet derivative outside the origin, a sphere, and finitely many
hyperplanes. -/
private theorem lipschitzOnWith_of_fderiv_norm_le_off_finite_quadrics {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU_open : IsOpen U) (hU_conv : Convex ℝ U)
    {f : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hf_cont : ContinuousOn f U)
    {K : ℝ≥0} {c : ℝ} {W : Finset (EuclideanSpace ℝ (Fin n))} (hW : ∀ w ∈ W, w ≠ 0)
    (hderiv : ∀ x ∈ U, x ≠ 0 → ‖x‖ ≠ c → (∀ w ∈ W, ⟪x, w⟫_ℝ ≠ 0) →
      ∃ L : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n),
        HasFDerivAt f L x ∧ ‖L‖ ≤ (K : ℝ)) : LipschitzOnWith K f U := by
  rw [lipschitzOnWith_iff_dist_le_mul]
  let G : Set (EuclideanSpace ℝ (Fin n)) := ⋂ w ∈ W, {z | ⟪z, w⟫_ℝ ≠ 0}
  have hG_dense : Dense G := dense_iInter_inner_ne_zero W hW
  have hgood : ∀ x ∈ U ∩ G, ∀ y ∈ U, ‖f y - f x‖ ≤ (K : ℝ) * ‖y - x‖ := by
    intro x ⟨hxU, hxG⟩ y hyU
    by_cases hxy : y = x
    · subst hxy; simp
    · set v := y - x; have hv : v ≠ 0 := sub_ne_zero.mpr hxy
      let γ : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ x + t • v
      have hγ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ U := fun t ht ↦ by
        rw [show γ t = (1 - t) • x + t • y by dsimp [γ, v]; module]
        exact hU_conv hxU hyU (by linarith [ht.2]) ht.1 (by ring)
      have hfin0 : {t : ℝ | γ t = 0}.Finite := Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ by
        have hsub : (t₁ - t₂) • v = 0 := by
          rw [sub_smul]; calc t₁ • v - t₂ • v = (x + t₁ • v) - (x + t₂ • v) := by abel
            _ = 0 := by rw [show x + t₁ • v = 0 from ht₁, show x + t₂ • v = 0 from ht₂, sub_self]
        exact sub_eq_zero.mp ((smul_eq_zero.mp hsub).resolve_right hv)
      have hfinc : {t : ℝ | ‖γ t‖ = c}.Finite := by
        refine (finite_quad_roots (a := ‖v‖ ^ 2) (b := 2 * ⟪x, v⟫_ℝ) (c := ‖x‖ ^ 2 - c ^ 2)
          (pow_ne_zero 2 (norm_ne_zero_iff.mpr hv))).subset fun t ht ↦ ?_
        simp only [Set.mem_ofPred_eq] at ht ⊢
        have hnorm2 : ‖x + t • v‖ ^ 2 = c ^ 2 := by rw [show x + t • v = γ t from rfl, ht]
        rw [norm_add_sq_real, inner_smul_right, norm_smul, Real.norm_eq_abs, mul_pow,
          sq_abs] at hnorm2; linarith
      have hfinW : (⋃ w ∈ W, {t : ℝ | ⟪γ t, w⟫_ℝ = 0}).Finite :=
        W.finite_toSet.biUnion fun w hw ↦ by
          have hxw : ⟪x, w⟫_ℝ ≠ 0 := by
            simp only [G, Set.mem_iInter, Set.mem_ofPred_eq] at hxG; exact hxG w hw
          by_cases hvw : ⟪v, w⟫_ℝ = 0
          · rw [show {t : ℝ | ⟪γ t, w⟫_ℝ = 0} = ∅ by
              ext t; simp [γ, inner_add_left, inner_smul_left, hvw, hxw]]; exact Set.finite_empty
          · refine (Set.finite_singleton (-⟪x, w⟫_ℝ / ⟪v, w⟫_ℝ)).subset fun t ht ↦ ?_
            simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff, γ, inner_add_left,
              inner_smul_left, RCLike.conj_to_real] at ht ⊢
            field_simp [hvw]; linarith
      let F : Finset ℝ := ((hfin0.union hfinc).union hfinW).toFinset
      have hg_cont : ContinuousOn (f ∘ γ) (Set.Icc (0 : ℝ) 1) := hf_cont.comp
        (continuous_const.add (continuous_id.smul continuous_const)).continuousOn hγ_mem
      have hg_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, t ∉ F →
          ∃ g', HasDerivAt (f ∘ γ) g' t ∧ ‖g'‖ ≤ (K : ℝ) * ‖v‖ := fun t ht htF ↦ by
        have hnot : t ∉ ({s : ℝ | γ s = 0} ∪ {s : ℝ | ‖γ s‖ = c} ∪
            ⋃ w ∈ W, {s : ℝ | ⟪γ s, w⟫_ℝ = 0}) := by simpa [F] using htF
        obtain ⟨L, hL, hLnorm⟩ := hderiv (γ t) (hγ_mem t ⟨ht.1.le, ht.2.le⟩)
          (fun h ↦ hnot (Or.inl (Or.inl h))) (fun h ↦ hnot (Or.inl (Or.inr h)))
          (fun w hw h ↦ hnot (Or.inr (Set.mem_biUnion hw h)))
        have hγd : HasDerivAt γ v t := by
          have h0 := (hasDerivAt_const t x).add ((hasDerivAt_id t).smul_const v)
          rwa [zero_add, one_smul] at h0
        exact ⟨L v, hL.comp_hasDerivAt t hγd,
          le_trans (L.le_opNorm v) (mul_le_mul_of_nonneg_right hLnorm (norm_nonneg v))⟩
      simpa [γ, v] using norm_sub_le_of_hasDerivAt_off_finset F
        (F.filter (fun t ↦ (0 : ℝ) < t ∧ t < 1)).card 0 1 zero_le_one le_rfl hg_cont hg_deriv
  intro x hx y hy; rw [dist_eq_norm, dist_eq_norm]
  have hne : (𝓝[U ∩ G] x).NeBot := nhdsWithin_neBot.mpr fun s hs ↦ by
    obtain ⟨z, ⟨hz_int, hzU⟩, hzG⟩ := hG_dense.inter_open_nonempty (interior s ∩ U)
      (isOpen_interior.inter hU_open) ⟨x, mem_interior_iff_mem_nhds.mpr hs, hx⟩
    exact ⟨z, interior_subset hz_int, hzU, hzG⟩
  have hle : ‖f y - f x‖ ≤ (K : ℝ) * ‖y - x‖ := le_of_tendsto_of_tendsto
    (continuousWithinAt_const.sub ((hf_cont x hx).mono Set.inter_subset_left)).norm
    (continuousWithinAt_const.mul (continuousWithinAt_const.sub continuousWithinAt_id).norm)
    (Filter.mem_of_superset self_mem_nhdsWithin fun z hz ↦ hgood z hz y hy)
  rwa [norm_sub_rev (f x) (f y), norm_sub_rev x y]

/-- Off the bisector hyperplanes `{⟪x, u_i - u_j⟫ = 0}`, the maximum facet inner product is
attained at a unique index `i`. -/
private theorem exists_strict_max_facet {n : ℕ} {R : ℝ} (S : RegularSimplex n R)
    {x : EuclideanSpace ℝ (Fin n)}
    (hxW : ∀ p ∈ ((Finset.univ : Finset (Fin (n + 1))).offDiag),
      ⟪x, S.facetNormal p.1 - S.facetNormal p.2⟫_ℝ ≠ 0) :
    ∃ i : Fin (n + 1), ∀ j, j ≠ i → ⟪x, S.facetNormal j⟫_ℝ < ⟪x, S.facetNormal i⟫_ℝ := by
  obtain ⟨i, _, hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
    (fun j ↦ ⟪x, S.facetNormal j⟫_ℝ)
  refine ⟨i, fun j hji ↦ lt_of_le_of_ne
    (hi ▸ Finset.le_sup' (f := fun k ↦ ⟪x, S.facetNormal k⟫_ℝ) (Finset.mem_univ j)) fun heq ↦
    hxW (j, i) (Finset.mem_offDiag.mpr ⟨Finset.mem_univ j, Finset.mem_univ i, hji⟩)
      (by rw [inner_sub_right, heq, sub_self])⟩

/-- Finite set of nonzero bisector normals `u_i - u_j` (`i ≠ j`) for `S`. -/
private noncomputable def bisectorNormals {n : ℕ} {R : ℝ} (S : RegularSimplex n R) :
    Finset (EuclideanSpace ℝ (Fin n)) := by
  classical
  exact ((Finset.univ : Finset (Fin (n + 1))).offDiag).image
    (fun p ↦ S.facetNormal p.1 - S.facetNormal p.2)

private theorem bisectorNormals_ne_zero {n : ℕ} {R : ℝ} (S : RegularSimplex n R) :
    ∀ w ∈ bisectorNormals S, w ≠ 0 := fun w hw ↦ by
  classical
  obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hw
  exact sub_ne_zero.mpr (S.facetNormal_ne (Finset.mem_offDiag.mp hp).2.2)

private theorem norm_id_le_n_sq {n : ℕ} {R : ℝ} (S : RegularSimplex n R) :
    ‖ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))‖ ≤ (((n : ℝ≥0) ^ 2 : ℝ≥0) : ℝ) := by
  have hn2 : (1 : ℝ) ≤ (n : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast S.hn
    nlinarith
  exact le_trans ContinuousLinearMap.norm_id_le (by exact_mod_cast hn2)

/-- `simplexToBallMap S` is `n ^ 2`-Lipschitz on the open regular simplex `S.openSet`. -/
theorem lipschitzOnWith_simplexToBallMap {n : ℕ} {R : ℝ} (S : RegularSimplex n R) :
    LipschitzOnWith ((n : ℝ≥0) ^ 2) (simplexToBallMap S) (S.openSet : Set _) := by
  classical
  refine lipschitzOnWith_of_fderiv_norm_le_off_finite_quadrics S.isOpen_openSet S.convex_openSet
    (continuousOn_simplexToBallMap S) (bisectorNormals_ne_zero S) (c := S.inradius / 3) ?_
  intro x hx _ hxrad hxW
  rcases lt_or_gt_of_ne hxrad with hlt | hgt
  · refine ⟨ContinuousLinearMap.id ℝ _, (hasFDerivAt_id x).congr_of_eventuallyEq ?_,
      norm_id_le_n_sq S⟩
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with y hy
    rw [simplexToBallMap, RegularSimplex.simplexLambda,
      ite_eq_left_iff.mpr (fun h ↦ (h hy.le).elim), one_smul, id]
  · obtain ⟨i, hstrict⟩ := exists_strict_max_facet S fun p hp ↦
      hxW _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    obtain ⟨L, hL, hLnorm, _⟩ := hasFDerivAt_simplexToBallMap_chamber S hx hgt hstrict
    exact ⟨L.toContinuousLinearMap, hL, by simpa using hLnorm⟩

/-- `ballToSimplexMap S` is `n ^ 2`-Lipschitz on the circumscribed open ball `Metric.ball 0 R`. -/
theorem lipschitzOnWith_ballToSimplexMap {n : ℕ} {R : ℝ} (S : RegularSimplex n R) :
    LipschitzOnWith ((n : ℝ≥0) ^ 2) (ballToSimplexMap S) (Metric.ball 0 R) := by
  classical
  refine lipschitzOnWith_of_fderiv_norm_le_off_finite_quadrics Metric.isOpen_ball
    (convex_ball 0 R) (continuousOn_ballToSimplexMap S) (bisectorNormals_ne_zero S)
    (c := S.inradius / 3) ?_
  intro y hy _ hyrad hyW
  rcases lt_or_gt_of_ne hyrad with hlt | hgt
  · refine ⟨ContinuousLinearMap.id ℝ _, (hasFDerivAt_id y).congr_of_eventuallyEq ?_,
      norm_id_le_n_sq S⟩
    filter_upwards [(isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with z hz
    rw [ballToSimplexMap, RegularSimplex.ballToSimplexFactor,
      ite_eq_left_iff.mpr (fun h ↦ (h hz.le).elim), one_smul, id]
  · set x := ballToSimplexMap S y
    have hx_open : x ∈ (S.openSet : Set _) := mapsTo_ballToSimplexMap S hy
    obtain ⟨i, hstrict_y⟩ := exists_strict_max_facet S fun p hp ↦
      hyW _ (Finset.mem_image.mpr ⟨p, hp, rfl⟩)
    have hstrict_x : ∀ j, j ≠ i → ⟪x, S.facetNormal j⟫_ℝ < ⟪x, S.facetNormal i⟫_ℝ := fun j hji ↦ by
      dsimp [x]; rw [ballToSimplexMap, inner_smul_left, inner_smul_left, RCLike.conj_to_real]
      exact mul_lt_mul_of_pos_left (hstrict_y j hji) (S.ballToSimplexFactor_pos y)
    obtain ⟨L, hL, _, hMinv⟩ := hasFDerivAt_simplexToBallMap_chamber S hx_open
      (ballToSimplexMap_norm_gt S hgt).1 hstrict_x
    exact ⟨L.symm.toContinuousLinearMap,
      hL.of_local_left_inverse (continuous_ballToSimplexMap S).continuousAt
        (Filter.mem_of_superset (Metric.isOpen_ball.mem_nhds hy) fun z hz ↦
          rightInvOn_ballToSimplexMap S hz),
      by simpa using hMinv⟩

/-! ### 5. Counterexamples to Intermediate Derivative and Inverse-Lipschitz Claims -/

/-- Along the face-barycenter ray `t ↦ t • u₀` of the standard regular triangle (`n = 2`, `R = 2`,
inradius `r = 1`), the radial directional derivative of `simplexToBallMap` at `t = 19 / 20` equals
`(67 / 20) • u₀` of norm `67 / 20 > 2 = n`, and there exist two points in `S.openSet` stretched by
more than `2`. -/
theorem counterexample_simplex_radial_deriv_gt_n :
    let S := standardRegularSimplex 2 (by norm_num) 2 (by norm_num)
    let u := S.facetNormal 0
    ((19 / 20 : ℝ) • u ∈ (S.openSet : Set _) ∧
      HasDerivAt (fun t : ℝ ↦ simplexToBallMap S (t • u)) ((67 / 20 : ℝ) • u) (19 / 20) ∧
      (2 : ℝ) < ‖(67 / 20 : ℝ) • u‖) ∧
    (∃ x₁ ∈ (S.openSet : Set _), ∃ x₂ ∈ (S.openSet : Set _),
      2 * ‖x₂ - x₁‖ < ‖simplexToBallMap S x₂ - simplexToBallMap S x₁‖) := by
  intro S u; have hr : S.inradius = 1 := by simp [RegularSimplex.inradius]
  have hu : ‖u‖ = 1 := S.norm_facetNormal 0
  have hu_dot : S.maxFacetDot u = 1 := le_antisymm (le_trans (S.maxFacetDot_le u) hu.le) (by
    rw [RegularSimplex.maxFacetDot, ← S.inner_facetNormal_self 0]
    exact Finset.le_sup' (f := fun j ↦ ⟪u, S.facetNormal j⟫_ℝ) (Finset.mem_univ (0 : Fin 3)))
  have hdot : ∀ t : ℝ, 0 < t → S.maxFacetDot (t • u) = t := fun t ht ↦ by
    rw [S.maxFacetDot_smul ht.le, hu_dot, mul_one]
  have hmem : ∀ t : ℝ, 0 < t → t < 1 → t • u ∈ (S.openSet : Set _) := fun t ht hlt ↦ by
    rw [RegularSimplex.mem_openSet_iff_maxFacetDot_lt, hdot t ht, hr]; exact hlt
  have hphi : ∀ t : ℝ, 1 / 3 < t →
      simplexToBallMap S (t • u) = ((3 / 2 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * t) • u := fun t ht ↦ by
    have ht0 : 0 < t := by linarith
    have hnorm : ‖t • u‖ = t := by rw [norm_smul, Real.norm_eq_abs, abs_of_pos ht0, hu, mul_one]
    have hcos : S.angularCos (t • u) = 1 := by
      rw [RegularSimplex.angularCos, hdot t ht0, hnorm, div_self (ne_of_gt ht0)]
    have hslope : S.radialSlope 1 = 3 / 2 := by rw [RegularSimplex.radialSlope, hr]; norm_num
    rw [simplexToBallMap, RegularSimplex.simplexLambda, hnorm, hr,
      ite_eq_right_iff.mpr (fun h ↦ (not_le_of_gt ht h).elim), hcos, hslope, smul_smul]
    congr 1; ring
  refine ⟨⟨hmem (19 / 20) (by norm_num) (by norm_num), ?_, ?_⟩, ?_⟩
  · have hs : HasDerivAt (fun t : ℝ ↦ (3 / 2 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * t)
        (67 / 20 : ℝ) (19 / 20) :=
      (((hasDerivAt_pow 2 (19 / 20 : ℝ)).const_mul (3 / 2 : ℝ)).add
        ((hasDerivAt_id (19 / 20 : ℝ)).const_mul (1 / 2 : ℝ))).congr_deriv (by norm_num)
    have hev : (fun t : ℝ ↦ simplexToBallMap S (t • u)) =ᶠ[𝓝 (19 / 20 : ℝ)]
        (fun t : ℝ ↦ ((3 / 2 : ℝ) * t ^ 2 + (1 / 2 : ℝ) * t) • u) :=
      Filter.mem_of_superset ((isOpen_lt continuous_const continuous_id).mem_nhds
        (by norm_num : (1 / 3 : ℝ) < 19 / 20)) fun t ht ↦ hphi t ht
    exact (hs.smul_const u).congr_of_eventuallyEq hev
  · rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hu, mul_one]; norm_num
  · refine ⟨(9 / 10 : ℝ) • u, hmem (9 / 10) (by norm_num) (by norm_num),
      (19 / 20 : ℝ) • u, hmem (19 / 20) (by norm_num) (by norm_num), ?_⟩
    rw [hphi (9 / 10) (by norm_num), hphi (19 / 20) (by norm_num), ← sub_smul, ← sub_smul,
      norm_smul, norm_smul, hu, mul_one, mul_one, Real.norm_eq_abs, Real.norm_eq_abs]; norm_num

/-- For the standard regular triangle (`n = 2`, `R = 2`), `ballToSimplexMap` is not `1`-Lipschitz
on `Metric.ball 0 2`: near a vertex, two points of `Metric.ball 0 2` have their distance strictly
expanded by `ballToSimplexMap`. -/
theorem counterexample_simplex_inv_not_one_lipschitz :
    let S := standardRegularSimplex 2 (by norm_num) 2 (by norm_num)
    ∃ y₁ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2,
      ∃ y₂ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 2,
        ‖y₁ - y₂‖ < ‖ballToSimplexMap S y₁ - ballToSimplexMap S y₂‖ := by
  intro S; set u₀ := S.facetNormal 0; set u₁ := S.facetNormal 1; set u₂ := S.facetNormal 2
  have hr : S.inradius = 1 := by simp [RegularSimplex.inradius]
  have hu00 : ⟪u₀, u₀⟫_ℝ = 1 := S.inner_facetNormal_self 0
  have hu11 : ⟪u₁, u₁⟫_ℝ = 1 := S.inner_facetNormal_self 1
  have hu01 : ⟪u₀, u₁⟫_ℝ = -(1 / 2 : ℝ) := by
    simpa using S.inner_facetNormal_ne (by decide : (0 : Fin 3) ≠ 1)
  have hu02 : ⟪u₀, u₂⟫_ℝ = -(1 / 2 : ℝ) := by
    simpa using S.inner_facetNormal_ne (by decide : (0 : Fin 3) ≠ 2)
  have hu12 : ⟪u₁, u₂⟫_ℝ = -(1 / 2 : ℝ) := by
    simpa using S.inner_facetNormal_ne (by decide : (1 : Fin 3) ≠ 2)
  have hu10 : ⟪u₁, u₀⟫_ℝ = -(1 / 2 : ℝ) := by rw [real_inner_comm, hu01]
  let x₁ : EuclideanSpace ℝ (Fin 2) := (-(7 / 5 : ℝ)) • u₀
  let x₂ : EuclideanSpace ℝ (Fin 2) := (-(5 / 7 : ℝ)) • u₀ + (3 / 7 : ℝ) • u₁
  have hx1_norm : ‖x₁‖ = 7 / 5 := by simp [x₁, norm_smul, u₀, S.norm_facetNormal 0]
  have hx2_norm : ‖x₂‖ = 1 := by
    have hsq : ‖x₂‖ ^ 2 = 1 := by
      dsimp [x₂]; rw [norm_add_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
        S.norm_facetNormal 0, S.norm_facetNormal 1, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hu01]; norm_num
    nlinarith [norm_nonneg x₂]
  have hx1_max : S.maxFacetDot x₁ = 7 / 10 := by
    rw [RegularSimplex.maxFacetDot]
    have h1 : ⟪x₁, u₁⟫_ℝ = 7 / 10 := by
      dsimp [x₁]; rw [inner_smul_left, RCLike.conj_to_real, hu01]; norm_num
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (h1 ▸ Finset.le_sup' (f := fun j ↦ ⟪x₁, S.facetNormal j⟫_ℝ) (Finset.mem_univ (1 : Fin 3)))
    fin_cases i <;> dsimp [x₁] <;> rw [inner_smul_left, RCLike.conj_to_real]
    · rw [hu00]; norm_num
    · rw [hu01]; norm_num
    · rw [hu02]; norm_num
  have hx2_max : S.maxFacetDot x₂ = 11 / 14 := by
    rw [RegularSimplex.maxFacetDot]
    have h1 : ⟪x₂, u₁⟫_ℝ = 11 / 14 := by
      dsimp [x₂]; rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real,
        hu01, hu11]; norm_num
    refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_)
      (h1 ▸ Finset.le_sup' (f := fun j ↦ ⟪x₂, S.facetNormal j⟫_ℝ) (Finset.mem_univ (1 : Fin 3)))
    fin_cases i <;> dsimp [x₂] <;>
      rw [inner_add_left, inner_smul_left, inner_smul_left, RCLike.conj_to_real]
    · rw [hu00, hu10]; norm_num
    · rw [hu01, hu11]; norm_num
    · rw [hu02, hu12]; norm_num
  have hx1_open : x₁ ∈ (S.openSet : Set _) := by
    rw [RegularSimplex.mem_openSet_iff_maxFacetDot_lt, hx1_max, hr]; norm_num
  have hx2_open : x₂ ∈ (S.openSet : Set _) := by
    rw [RegularSimplex.mem_openSet_iff_maxFacetDot_lt, hx2_max, hr]; norm_num
  have hphi1 : simplexToBallMap S x₁ = x₁ := by
    rw [simplexToBallMap, RegularSimplex.simplexLambda, hx1_norm, hr,
      ite_eq_right_iff.mpr (by norm_num), RegularSimplex.angularCos, hx1_max, hx1_norm,
      RegularSimplex.radialSlope, hr]; norm_num
  have hphi2 : simplexToBallMap S x₂ = (305 / 217 : ℝ) • x₂ := by
    rw [simplexToBallMap, RegularSimplex.simplexLambda, hx2_norm, hr,
      ite_eq_right_iff.mpr (by norm_num), RegularSimplex.angularCos, hx2_max, hx2_norm,
      RegularSimplex.radialSlope, hr]; norm_num
  refine ⟨simplexToBallMap S x₁, mapsTo_simplexToBallMap S hx1_open,
    simplexToBallMap S x₂, mapsTo_simplexToBallMap S hx2_open, ?_⟩
  rw [leftInvOn_ballToSimplexMap S hx1_open, leftInvOn_ballToSimplexMap S hx2_open, hphi1, hphi2]
  have hx12 : ⟪x₁, x₂⟫_ℝ = 13 / 10 := by
    dsimp [x₁, x₂]; rw [inner_add_right, inner_smul_left, inner_smul_right, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, hu00, hu01]; norm_num
  have hny : ‖(305 / 217 : ℝ) • x₂‖ = 305 / 217 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by norm_num), hx2_norm, mul_one]
  have hsq_x : ‖x₁ - x₂‖ ^ 2 = 9 / 25 := by
    rw [norm_sub_sq_real, hx1_norm, hx2_norm, hx12]; norm_num
  have hsq_y : ‖x₁ - (305 / 217 : ℝ) • x₂‖ ^ 2 =
      (7 / 5 : ℝ) ^ 2 + (305 / 217 : ℝ) ^ 2 - 2 * (305 / 217 : ℝ) * (13 / 10 : ℝ) := by
    rw [norm_sub_sq_real, inner_smul_right, hx1_norm, hny, hx12]; norm_num
  have hlt_sq : ‖x₁ - (305 / 217 : ℝ) • x₂‖ ^ 2 < ‖x₁ - x₂‖ ^ 2 := by rw [hsq_x, hsq_y]; norm_num
  nlinarith [norm_nonneg (x₁ - x₂), norm_nonneg (x₁ - (305 / 217 : ℝ) • x₂)]

end Papers.arxiv_2507_05851
