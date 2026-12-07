module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Yuhki Hosoya, "An Equivalence Result on the
Order of Differentiability in Frobenius' Theorem", arXiv:2512.24218 (v3),
https://arxiv.org/abs/2512.24218 (DOI: 10.23952/cot.2027.11). Original paper copyright (c)
2025-2026 Yuhki Hosoya, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original author is implied. See README.md. -/

public import Mathlib.Data.List.TFAE
public import Papers.arxiv_2512_24218.Defs

import Mathlib.Analysis.Calculus.BumpFunction.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LineDeriv.Basic
import Mathlib.Analysis.Calculus.LineDeriv.Measurable
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Convolution
import Mathlib.Analysis.Normed.Lp.ProdLp
import Mathlib.Data.List.Pairwise
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.MetricSpace.Thickening

/-!
# Jacobi Integrability Reductions, Ratio Vector Fields, and Mollifier Commutators

Pointwise and almost-everywhere reductions of Jacobi's integrability condition, equivalence with
Nikliborc's integrability condition for the reduced ratio vector field `f_i = -g_i / g_n`, and
Friedrichs smooth bump-convolution approximation with linear commutator decay for locally Lipschitz
Nikliborc-integrable fields, formalizing Yuhki Hosoya's "An Equivalence Result on the Order of
Differentiability in Frobenius' Theorem" (`arXiv:2512.24218v3`).

## Main declarations

- **Algebraic identities and index reductions for Jacobi's expression**:
  `TotalDiffEq.jacobiExpr_swap_first_second`, `TotalDiffEq.jacobiExpr_swap_second_third`,
  `TotalDiffEq.jacobiExpr_swap_first_third`, `TotalDiffEq.jacobiExpr_rotate`,
  `TotalDiffEq.jacobiExpr_four_index_identity`,
  `TotalDiffEq.satisfiesJacobiAt_iff_pairwise_distinct`,
  `TotalDiffEq.satisfiesJacobiAt_iff_fixed_coord`, `TotalDiffEq.satisfiesJacobiAt_tfae`,
  `TotalDiffEq.satisfiesJacobiAt_of_le_two`, `TotalDiffEq.satisfiesJacobi_of_le_two`.
- **Reduced ratio field and Jacobi-Nikliborc equivalence**:
  `TotalDiffEq.nikliborcRatioField`, `TotalDiffEq.isOpen_setOf_joinLast_mem`,
  `TotalDiffEq.contDiffOn_nikliborcRatioField`,
  `TotalDiffEq.locallyLipschitzOn_nikliborcRatioField`,
  `TotalDiffEq.differentiableAt_nikliborcRatioField`,
  `TotalDiffEq.fderiv_nikliborcRatioField_apply`,
  `TotalDiffEq.fderiv_nikliborcRatioField_eVec_zero`,
  `TotalDiffEq.fderiv_nikliborcRatioField_zero_one`,
  `TotalDiffEq.measurePreserving_joinLast`,
  `TotalDiffEq.measurePreserving_projInit_coordLast`,
  `TotalDiffEq.nikliborcEntry_sub_nikliborcEntry_ratio`,
  `TotalDiffEq.satisfiesJacobiAt_iff_satisfiesNikliborcAt_ratio`,
  `TotalDiffEq.satisfiesJacobi_iff_isNikliborcIntegrable_ratio`.
- **Friedrichs smooth bump-convolution commutator approximation**:
  `TotalDiffEq.exists_smooth_approx_of_isNikliborcIntegrable`.

## Source correspondence

Read against `LI4.tex` (`arXiv:2512.24218v3`):
- Section 3.2, `\label{KEY2}` (lines 253-281): reduction of Jacobi's integrability condition at `x`
  to pairwise distinct indices and to triples fixing a coordinate `kStar` with `g x kStar ≠ 0`
  (`TotalDiffEq.satisfiesJacobiAt_tfae`, `TotalDiffEq.satisfiesJacobiAt_iff_pairwise_distinct`,
  `TotalDiffEq.satisfiesJacobiAt_iff_fixed_coord`), together with unconditional satisfaction for
  `n ≤ 2` (`TotalDiffEq.satisfiesJacobiAt_of_le_two`, `TotalDiffEq.satisfiesJacobi_of_le_two`).
- Section 3.2, `\label{KEY3}` and corollary (lines 285-307): reduced ratio field
  `f_i = -g_i / g_n` (`TotalDiffEq.nikliborcRatioField`), pointwise equivalence between Jacobi's
  condition and Nikliborc symmetry (`TotalDiffEq.satisfiesJacobiAt_iff_satisfiesNikliborcAt_ratio`),
  and almost-everywhere equivalence (`TotalDiffEq.satisfiesJacobi_iff_isNikliborcIntegrable_ratio`).
- Section 3.2, `\label{KEY}` preparation (lines 227-246): Friedrichs mollifier approximation with
  uniform Lipschitz bound and `O(ε)` Nikliborc commutator decay on compactly contained open sets
  (`TotalDiffEq.exists_smooth_approx_of_isNikliborcIntegrable`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open ContinuousLinearMap Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff Convolution ENNReal NNReal Pointwise

namespace Papers.arxiv_2512_24218

namespace TotalDiffEq

/-! ### 1. Algebraic Symmetries and Index Reductions for Jacobi's Integrability Condition -/

section JacobiAlgebra

/-- Swapping the first two indices negates `jacobiExpr`. -/
theorem jacobiExpr_swap_first_second {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    jacobiExpr g x j i k = -jacobiExpr g x i j k := by
  simp only [jacobiExpr_def]
  ring

/-- Swapping the last two indices negates `jacobiExpr`. -/
theorem jacobiExpr_swap_second_third {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    jacobiExpr g x i k j = -jacobiExpr g x i j k := by
  simp only [jacobiExpr_def]
  ring

/-- Swapping the first and third indices negates `jacobiExpr`. -/
theorem jacobiExpr_swap_first_third {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    jacobiExpr g x k j i = -jacobiExpr g x i j k := by
  simp only [jacobiExpr_def]
  ring

/-- Cyclic permutation of `(i, j, k)` preserves `jacobiExpr`. -/
theorem jacobiExpr_rotate {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j k : Fin n) :
    jacobiExpr g x j k i = jacobiExpr g x i j k := by
  simp only [jacobiExpr_def]
  ring

@[simp]
theorem jacobiExpr_self_left {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i k : Fin n) :
    jacobiExpr g x i i k = 0 := by
  simp only [jacobiExpr_def]
  ring

@[simp]
theorem jacobiExpr_self_right {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    jacobiExpr g x i j j = 0 := by
  simp only [jacobiExpr_def]
  ring

@[simp]
theorem jacobiExpr_self_outer {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j : Fin n) :
    jacobiExpr g x i j i = 0 := by
  simp only [jacobiExpr_def]
  ring

/-- Four-index linear identity relating `jacobiExpr g x i j k` with a fourth index `kStar`. -/
theorem jacobiExpr_four_index_identity {n : ℕ}
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) (i j k kStar : Fin n) :
    g x k * jacobiExpr g x i j kStar +
      g x i * jacobiExpr g x j k kStar +
      g x j * jacobiExpr g x k i kStar =
      g x kStar * jacobiExpr g x i j k := by
  simp only [jacobiExpr_def]
  ring

/-- Pointwise Jacobi integrability at `x` holds if and only if `jacobiExpr g x i j k = 0` for all
pairwise distinct triples `(i, j, k)`. -/
theorem satisfiesJacobiAt_iff_pairwise_distinct {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} :
    SatisfiesJacobiAt g x ↔
      ∀ i j k : Fin n, i ≠ j → j ≠ k → k ≠ i → jacobiExpr g x i j k = 0 := by
  rw [satisfiesJacobiAt_iff]
  refine ⟨fun h i j k _ _ _ ↦ h i j k, fun h i j k ↦ ?_⟩
  by_cases hij : i = j
  · subst hij; exact jacobiExpr_self_left g x i k
  · by_cases hjk : j = k
    · subst hjk; exact jacobiExpr_self_right g x i j
    · by_cases hki : k = i
      · subst hki; exact jacobiExpr_self_outer g x k j
      · exact h i j k hij hjk hki

/-- When `g x kStar ≠ 0`, pointwise Jacobi integrability at `x` holds if and only if
`jacobiExpr g x i j kStar = 0` for all `i, j` distinct from each other and from `kStar`. -/
theorem satisfiesJacobiAt_iff_fixed_coord {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {kStar : Fin n} (hg : g x kStar ≠ 0) :
    SatisfiesJacobiAt g x ↔
      ∀ i j : Fin n, i ≠ j → j ≠ kStar → kStar ≠ i → jacobiExpr g x i j kStar = 0 := by
  rw [satisfiesJacobiAt_iff_pairwise_distinct]
  refine ⟨fun h i j hij hjk hki ↦ h i j kStar hij hjk hki, fun h i j k hij hjk hki ↦ ?_⟩
  by_cases hikS : i = kStar
  · subst hikS
    rw [← jacobiExpr_rotate]
    exact h j k hjk hki hij
  · by_cases hjkS : j = kStar
    · subst hjkS
      rw [← jacobiExpr_rotate, ← jacobiExpr_rotate]
      exact h k i hki hij hjk
    · by_cases hkkS : k = kStar
      · subst hkkS
        exact h i j hij hjk hki
      · have hid := jacobiExpr_four_index_identity g x i j k kStar
        rw [h i j hij hjkS (Ne.symm hikS), h j k hjk hkkS (Ne.symm hjkS),
          h k i hki hikS (Ne.symm hkkS)] at hid
        simp only [mul_zero, add_zero] at hid
        exact (mul_eq_zero.1 hid.symm).resolve_left hg

/-- Equivalence of the three pointwise formulations of Jacobi's integrability condition at `x`
when `g x kStar ≠ 0`: all index triples `(i, j, k)`, pairwise distinct index triples, and pairwise
distinct triples with third index fixed at `kStar`. -/
theorem satisfiesJacobiAt_tfae {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} {kStar : Fin n} (hg : g x kStar ≠ 0) :
    List.TFAE [
      SatisfiesJacobiAt g x,
      ∀ i j k : Fin n, i ≠ j → j ≠ k → k ≠ i → jacobiExpr g x i j k = 0,
      ∀ i j : Fin n, i ≠ j → j ≠ kStar → kStar ≠ i → jacobiExpr g x i j kStar = 0] := by
  rw [List.tfae_cons_cons, List.tfae_cons_cons]
  exact ⟨satisfiesJacobiAt_iff_pairwise_distinct,
    satisfiesJacobiAt_iff_pairwise_distinct.symm.trans (satisfiesJacobiAt_iff_fixed_coord hg),
    List.tfae_singleton _⟩

/-- In ambient dimension `n ≤ 2`, every vector field `g` satisfies Jacobi's integrability condition
at every point `x`. -/
theorem satisfiesJacobiAt_of_le_two {n : ℕ} (hn : n ≤ 2)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    SatisfiesJacobiAt g x := by
  rw [satisfiesJacobiAt_iff_pairwise_distinct]
  intro i j k hij hjk hki
  exfalso
  have hij' : i.1 ≠ j.1 := Fin.val_ne_of_ne hij
  have hjk' : j.1 ≠ k.1 := Fin.val_ne_of_ne hjk
  have hki' : k.1 ≠ i.1 := Fin.val_ne_of_ne hki
  have hi := i.2
  have hj := j.2
  have hk := k.2
  omega

/-- In ambient dimension `n ≤ 2`, every vector field `g` satisfies Jacobi's integrability condition
almost everywhere on every set `U`. -/
theorem satisfiesJacobi_of_le_two {n : ℕ} (hn : n ≤ 2)
    (U : Set (EuclideanSpace ℝ (Fin n)))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    SatisfiesJacobi U g := by
  rw [satisfiesJacobi_iff]
  exact Eventually.of_forall fun x _ ↦ satisfiesJacobiAt_of_le_two hn g x

end JacobiAlgebra

/-! ### 2. Reduced Ratio Vector Field and Equivalence with Nikliborc Integrability -/

section RatioVectorField

/-- Reduced `(n - 1)`-dimensional ratio vector field `f_i(y, z) = -g_i(y, z) / g_n(y, z)` on
`EuclideanSpace ℝ (Fin (n - 1)) × ℝ` associated to `g : EuclideanSpace ℝ (Fin n) →
EuclideanSpace ℝ (Fin n)`. -/
def nikliborcRatioField {n : ℕ} [NeZero n]
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) : EuclideanSpace ℝ (Fin (n - 1)) :=
  WithLp.toLp 2 fun i ↦ -g (joinLast p.1 p.2) (castInit n i) / coordLast (g (joinLast p.1 p.2))

/-- Unfolding formula for `TotalDiffEq.nikliborcRatioField`. -/
theorem nikliborcRatioField_def {n : ℕ} [NeZero n]
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :
    nikliborcRatioField g p =
      WithLp.toLp 2 fun i ↦
        -g (joinLast p.1 p.2) (castInit n i) / coordLast (g (joinLast p.1 p.2)) :=
  rfl

@[simp, grind =]
theorem nikliborcRatioField_apply {n : ℕ} [NeZero n]
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) (i : Fin (n - 1)) :
    nikliborcRatioField g p i =
      -g (joinLast p.1 p.2) (castInit n i) / coordLast (g (joinLast p.1 p.2)) :=
  rfl

/-- Coordinate-free representation of `nikliborcRatioField` as scalar multiplication of `projInit`
by `-(coordLast _)⁻¹`. -/
theorem nikliborcRatioField_eq_smul_projInit {n : ℕ} [NeZero n]
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :
    nikliborcRatioField g p =
      (-(coordLast (g (joinLast p.1 p.2)))⁻¹) • projInit (g (joinLast p.1 p.2)) := by
  ext i
  simp only [nikliborcRatioField_apply, PiLp.smul_apply, smul_eq_mul, projInit_apply]
  ring

private def joinLastCLE (n : ℕ) [NeZero n] :
    (EuclideanSpace ℝ (Fin (n - 1)) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin n) :=
  (WithLp.prodContinuousLinearEquiv 2 ℝ (EuclideanSpace ℝ (Fin (n - 1))) ℝ).symm.trans
    (splitLastLIE n).symm.toContinuousLinearEquiv

private lemma joinLastCLE_apply {n : ℕ} [NeZero n]
    (p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ) :
    joinLastCLE n p = joinLast p.1 p.2 :=
  rfl

/-- If `U ⊆ EuclideanSpace ℝ (Fin n)` is open, its preimage under `(y, z) ↦ joinLast y z` in
`EuclideanSpace ℝ (Fin (n - 1)) × ℝ` is open. -/
theorem isOpen_setOf_joinLast_mem {n : ℕ} [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U) :
    IsOpen {p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ | joinLast p.1 p.2 ∈ U} :=
  hU.preimage continuous_joinLast

/-- Smoothness transfer: if `g` is `C^r` on `U` and `coordLast (g x) ≠ 0` on `U`, then
`nikliborcRatioField g` is `C^r` on `{p | joinLast p.1 p.2 ∈ U}`. -/
theorem contDiffOn_nikliborcRatioField {n : ℕ} [NeZero n] {r : WithTop ℕ∞}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : ContDiffOn ℝ r g U) (hlast : ∀ x ∈ U, coordLast (g x) ≠ 0) :
    ContDiffOn ℝ r (nikliborcRatioField g)
      {p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ | joinLast p.1 p.2 ∈ U} := by
  have hfun : nikliborcRatioField g =
      fun p ↦ (-(coordLast (g (joinLast p.1 p.2)))⁻¹) • projInit (g (joinLast p.1 p.2)) :=
    funext (nikliborcRatioField_eq_smul_projInit g)
  rw [hfun]
  have hG : ContDiffOn ℝ r (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ g (joinLast p.1 p.2))
      {p | joinLast p.1 p.2 ∈ U} :=
    hg.comp contDiff_joinLast.contDiffOn fun _ hp ↦ hp
  have hden : ContDiffOn ℝ r
      (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ -(coordLast (g (joinLast p.1 p.2)))⁻¹)
      {p | joinLast p.1 p.2 ∈ U} :=
    ((contDiff_coordLast.comp_contDiffOn hG).inv fun _ hp ↦ hlast _ hp).neg
  have hnum : ContDiffOn ℝ r
      (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ projInit (g (joinLast p.1 p.2)))
      {p | joinLast p.1 p.2 ∈ U} :=
    contDiff_projInit.comp_contDiffOn hG
  exact hden.smul hnum

/-- Local Lipschitz transfer: if `g` is locally Lipschitz on `U` and `coordLast (g x) ≠ 0` on `U`,
then `nikliborcRatioField g` is locally Lipschitz on `{p | joinLast p.1 p.2 ∈ U}`. -/
theorem locallyLipschitzOn_nikliborcRatioField {n : ℕ} [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : LocallyLipschitzOn U g) (hlast : ∀ x ∈ U, coordLast (g x) ≠ 0) :
    LocallyLipschitzOn {p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ | joinLast p.1 p.2 ∈ U}
      (nikliborcRatioField g) := by
  intro p hp
  let x : EuclideanSpace ℝ (Fin n) := joinLast p.1 p.2
  have hxU : x ∈ U := hp
  let Φ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin (n - 1)) :=
    fun y ↦ (-(coordLast y)⁻¹) • projInit y
  have hΦ_cd : ContDiffAt ℝ 1 Φ (g x) :=
    ((contDiff_coordLast.contDiffAt.inv (hlast x hxU)).neg).smul contDiff_projInit.contDiffAt
  obtain ⟨KΦ, tΦ, htΦ, hLΦ⟩ := hΦ_cd.exists_lipschitzOnWith
  obtain ⟨Kg, tg, htg, hLg⟩ := hg hxU
  have hpre_g : g ⁻¹' tΦ ∈ 𝓝[U] x := (hg.continuousOn x hxU).tendsto htΦ
  have hcont_j : ContinuousWithinAt (joinLastCLE n)
      {q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ | joinLast q.1 q.2 ∈ U} p :=
    (joinLastCLE n).continuous.continuousWithinAt
  have hmaps_j : MapsTo (joinLastCLE n)
      {q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ | joinLast q.1 q.2 ∈ U} U :=
    fun _ hq ↦ hq
  have hnhds : (joinLastCLE n) ⁻¹' (tg ∩ g ⁻¹' tΦ) ∈
      𝓝[{q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ | joinLast q.1 q.2 ∈ U}] p :=
    hcont_j.tendsto_nhdsWithin hmaps_j (inter_mem htg hpre_g)
  have hLj : LipschitzWith ‖(joinLastCLE n).toContinuousLinearMap‖₊ (joinLastCLE n) :=
    (joinLastCLE n).toContinuousLinearMap.lipschitzWith
  let S := (joinLastCLE n) ⁻¹' (tg ∩ g ⁻¹' tΦ)
  have hL_gj : LipschitzOnWith (Kg * ‖(joinLastCLE n).toContinuousLinearMap‖₊)
      (g ∘ joinLastCLE n) S :=
    hLg.comp hLj.lipschitzOnWith fun _ hq ↦ hq.1
  have hL_all : LipschitzOnWith (KΦ * (Kg * ‖(joinLastCLE n).toContinuousLinearMap‖₊))
      (Φ ∘ (g ∘ joinLastCLE n)) S :=
    hLΦ.comp hL_gj fun _ hq ↦ hq.2
  have heq : Φ ∘ (g ∘ joinLastCLE n) = nikliborcRatioField g := by
    funext q
    exact (nikliborcRatioField_eq_smul_projInit g q).symm
  rw [heq] at hL_all
  exact ⟨_, S, hnhds, hL_all⟩

private lemma hasFDerivAt_nikliborcRatioField {n : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ}
    (hg : DifferentiableAt ℝ g (joinLast p.1 p.2))
    (hlast : coordLast (g (joinLast p.1 p.2)) ≠ 0) :
    HasFDerivAt (nikliborcRatioField g)
      ((-(coordLast (g (joinLast p.1 p.2)))⁻¹) •
          ((projInitCLM n).comp (fderiv ℝ g (joinLast p.1 p.2) ∘L
            (joinLastCLE n).toContinuousLinearMap)) +
        (((coordLast (g (joinLast p.1 p.2)) ^ 2)⁻¹ •
          ((EuclideanSpace.proj (𝕜 := ℝ) (lastIdx n)).comp
            (fderiv ℝ g (joinLast p.1 p.2) ∘L
              (joinLastCLE n).toContinuousLinearMap))).smulRight
          (projInit (g (joinLast p.1 p.2))))) p := by
  have hfun : nikliborcRatioField g =
      fun q ↦ (-(coordLast (g (joinLast q.1 q.2)))⁻¹) • projInit (g (joinLast q.1 q.2)) :=
    funext (nikliborcRatioField_eq_smul_projInit g)
  rw [hfun]
  have hG : HasFDerivAt (fun q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ g (joinLast q.1 q.2))
      (fderiv ℝ g (joinLast p.1 p.2) ∘L (joinLastCLE n).toContinuousLinearMap) p :=
    hg.hasFDerivAt.comp p (joinLastCLE n).hasFDerivAt
  have hnum : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ projInit (g (joinLast q.1 q.2)))
      ((projInitCLM n).comp (fderiv ℝ g (joinLast p.1 p.2) ∘L
        (joinLastCLE n).toContinuousLinearMap)) p :=
    (projInitCLM n).hasFDerivAt.comp p hG
  have hlast_fd : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ coordLast (g (joinLast q.1 q.2)))
      ((EuclideanSpace.proj (𝕜 := ℝ) (lastIdx n)).comp
        (fderiv ℝ g (joinLast p.1 p.2) ∘L (joinLastCLE n).toContinuousLinearMap)) p :=
    (EuclideanSpace.proj (𝕜 := ℝ) (lastIdx n)).hasFDerivAt.comp p hG
  have hinv : HasDerivAt (fun y : ℝ ↦ y⁻¹) (-(coordLast (g (joinLast p.1 p.2)) ^ 2)⁻¹)
      (coordLast (g (joinLast p.1 p.2))) :=
    hasDerivAt_inv hlast
  have hinv_comp : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ (coordLast (g (joinLast q.1 q.2)))⁻¹)
      ((-(coordLast (g (joinLast p.1 p.2)) ^ 2)⁻¹) •
        ((EuclideanSpace.proj (𝕜 := ℝ) (lastIdx n)).comp
          (fderiv ℝ g (joinLast p.1 p.2) ∘L (joinLastCLE n).toContinuousLinearMap))) p :=
    hinv.comp_hasFDerivAt p hlast_fd
  have hden : HasFDerivAt
      (fun q : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ -(coordLast (g (joinLast q.1 q.2)))⁻¹)
      ((coordLast (g (joinLast p.1 p.2)) ^ 2)⁻¹ •
        ((EuclideanSpace.proj (𝕜 := ℝ) (lastIdx n)).comp
          (fderiv ℝ g (joinLast p.1 p.2) ∘L (joinLastCLE n).toContinuousLinearMap))) p := by
    simpa only [neg_smul, neg_neg] using hinv_comp.fun_neg
  exact hden.smul hnum

/-- Differentiability of `nikliborcRatioField g` at `p` when `g` is differentiable at
`joinLast p.1 p.2` and `coordLast (g (joinLast p.1 p.2)) ≠ 0`. -/
theorem differentiableAt_nikliborcRatioField {n : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ}
    (hg : DifferentiableAt ℝ g (joinLast p.1 p.2))
    (hlast : coordLast (g (joinLast p.1 p.2)) ≠ 0) :
    DifferentiableAt ℝ (nikliborcRatioField g) p :=
  (hasFDerivAt_nikliborcRatioField hg hlast).differentiableAt

/-- Directional derivative formula for `nikliborcRatioField g` at `p` along any displacement `w`
via the quotient rule. -/
theorem fderiv_nikliborcRatioField_apply {n : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p w : EuclideanSpace ℝ (Fin (n - 1)) × ℝ}
    (hg : DifferentiableAt ℝ g (joinLast p.1 p.2))
    (hlast : coordLast (g (joinLast p.1 p.2)) ≠ 0) (i : Fin (n - 1)) :
    fderiv ℝ (nikliborcRatioField g) p w i =
      -(fderiv ℝ g (joinLast p.1 p.2) (joinLast w.1 w.2) (castInit n i) *
          coordLast (g (joinLast p.1 p.2)) -
        g (joinLast p.1 p.2) (castInit n i) *
          fderiv ℝ g (joinLast p.1 p.2) (joinLast w.1 w.2) (lastIdx n)) /
        coordLast (g (joinLast p.1 p.2)) ^ 2 := by
  rw [(hasFDerivAt_nikliborcRatioField hg hlast).fderiv]
  simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearEquiv.coe_coe,
    coe_projInitCLM, EuclideanSpace.coe_proj, PiLp.add_apply, PiLp.smul_apply,
    projInit_apply, smul_eq_mul]
  rw [joinLastCLE_apply]
  field_simp [hlast]
  ring

/-- Partial derivative formula for `(nikliborcRatioField g)_i` with respect to the `j`-th initial
coordinate `(eVec j, 0)`. -/
theorem fderiv_nikliborcRatioField_eVec_zero {n : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ}
    (hg : DifferentiableAt ℝ g (joinLast p.1 p.2))
    (hlast : coordLast (g (joinLast p.1 p.2)) ≠ 0) (i j : Fin (n - 1)) :
    fderiv ℝ (nikliborcRatioField g) p (eVec j, 0) i =
      -(fderiv ℝ g (joinLast p.1 p.2) (eVec (castInit n j)) (castInit n i) *
          coordLast (g (joinLast p.1 p.2)) -
        g (joinLast p.1 p.2) (castInit n i) *
          fderiv ℝ g (joinLast p.1 p.2) (eVec (castInit n j)) (lastIdx n)) /
        coordLast (g (joinLast p.1 p.2)) ^ 2 := by
  simpa only [joinLast_eVec_castInit] using
    fderiv_nikliborcRatioField_apply (w := (eVec j, 0)) hg hlast i

/-- Partial derivative formula for `(nikliborcRatioField g)_i` with respect to the last coordinate
`(0, 1)`. -/
theorem fderiv_nikliborcRatioField_zero_one {n : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ}
    (hg : DifferentiableAt ℝ g (joinLast p.1 p.2))
    (hlast : coordLast (g (joinLast p.1 p.2)) ≠ 0) (i : Fin (n - 1)) :
    fderiv ℝ (nikliborcRatioField g) p (0, 1) i =
      -(fderiv ℝ g (joinLast p.1 p.2) (eVec (lastIdx n)) (castInit n i) *
          coordLast (g (joinLast p.1 p.2)) -
        g (joinLast p.1 p.2) (castInit n i) *
          fderiv ℝ g (joinLast p.1 p.2) (eVec (lastIdx n)) (lastIdx n)) /
        coordLast (g (joinLast p.1 p.2)) ^ 2 := by
  simpa only [joinLast_zero_one] using
    fderiv_nikliborcRatioField_apply (w := (0, 1)) hg hlast i

/-- Lebesgue volume preservation of `(y, z) ↦ joinLast y z` from
`EuclideanSpace ℝ (Fin (n - 1)) × ℝ` to `EuclideanSpace ℝ (Fin n)`. -/
theorem measurePreserving_joinLast (n : ℕ) [NeZero n] :
    MeasurePreserving (fun p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ ↦ joinLast p.1 p.2)
      volume volume :=
  (LinearIsometryEquiv.measurePreserving (splitLastLIE n).symm).comp
    (WithLp.volume_preserving_toLp (EuclideanSpace ℝ (Fin (n - 1))) ℝ)

/-- Lebesgue volume preservation of `x ↦ (projInit x, coordLast x)` from
`EuclideanSpace ℝ (Fin n)` to `EuclideanSpace ℝ (Fin (n - 1)) × ℝ`. -/
theorem measurePreserving_projInit_coordLast (n : ℕ) [NeZero n] :
    MeasurePreserving (fun x : EuclideanSpace ℝ (Fin n) ↦ (projInit x, coordLast x))
      volume volume :=
  (WithLp.volume_preserving_ofLp (EuclideanSpace ℝ (Fin (n - 1))) ℝ).comp
    (LinearIsometryEquiv.measurePreserving (splitLastLIE n))

/-- Algebraic identity expressing the antisymmetric part `s_{ji}(p) - s_{ij}(p)` of the Nikliborc
entries of `nikliborcRatioField g` as `jacobiExpr / g_n^2`. -/
theorem nikliborcEntry_sub_nikliborcEntry_ratio {n : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ}
    (hg : DifferentiableAt ℝ g (joinLast p.1 p.2))
    (hlast : coordLast (g (joinLast p.1 p.2)) ≠ 0) (i j : Fin (n - 1)) :
    nikliborcEntry (nikliborcRatioField g) p j i -
        nikliborcEntry (nikliborcRatioField g) p i j =
      jacobiExpr g (joinLast p.1 p.2) (castInit n i) (castInit n j) (lastIdx n) /
        coordLast (g (joinLast p.1 p.2)) ^ 2 := by
  rw [nikliborcEntry_def, nikliborcEntry_def,
    fderiv_nikliborcRatioField_eVec_zero hg hlast j i,
    fderiv_nikliborcRatioField_eVec_zero hg hlast i j,
    fderiv_nikliborcRatioField_zero_one hg hlast j,
    fderiv_nikliborcRatioField_zero_one hg hlast i,
    nikliborcRatioField_apply, nikliborcRatioField_apply,
    jacobiExpr_def]
  have hlast_eq : g (joinLast p.1 p.2) (lastIdx n) = coordLast (g (joinLast p.1 p.2)) :=
    (coordLast_def _).symm
  rw [hlast_eq]
  field_simp [hlast]
  ring

/-- Pointwise equivalence between Jacobi's integrability condition for `g` at `joinLast p.1 p.2`
and Nikliborc symmetry for `nikliborcRatioField g` at `p`, when `g` is differentiable at
`joinLast p.1 p.2` and `coordLast (g (joinLast p.1 p.2)) ≠ 0`. -/
theorem satisfiesJacobiAt_iff_satisfiesNikliborcAt_ratio {n : ℕ} [NeZero n]
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ}
    (hg : DifferentiableAt ℝ g (joinLast p.1 p.2))
    (hlast : coordLast (g (joinLast p.1 p.2)) ≠ 0) :
    SatisfiesJacobiAt g (joinLast p.1 p.2) ↔
      SatisfiesNikliborcAt (nikliborcRatioField g) p := by
  have hlast' : g (joinLast p.1 p.2) (lastIdx n) ≠ 0 := by rwa [← coordLast_def]
  rw [satisfiesJacobiAt_iff_fixed_coord hlast', satisfiesNikliborcAt_iff]
  have hsq_ne : coordLast (g (joinLast p.1 p.2)) ^ 2 ≠ 0 := pow_ne_zero 2 hlast
  constructor
  · intro hJ i j
    have hid := nikliborcEntry_sub_nikliborcEntry_ratio hg hlast i j
    by_cases hij : i = j
    · subst hij; rfl
    · have hci : castInit n i ≠ castInit n j := fun h ↦ hij (castInit_injective n h)
      rw [hJ (castInit n i) (castInit n j) hci (castInit_ne_lastIdx n j)
        (castInit_ne_lastIdx n i).symm, zero_div, sub_eq_zero] at hid
      exact hid.symm
  · intro hN a b hab hb ha
    rcases eq_lastIdx_or_exists_castInit a with rfl | ⟨i, rfl⟩
    · exact (ha rfl).elim
    · rcases eq_lastIdx_or_exists_castInit b with rfl | ⟨j, rfl⟩
      · exact (hb rfl).elim
      · have hid := nikliborcEntry_sub_nikliborcEntry_ratio hg hlast i j
        rw [hN j i, sub_self] at hid
        exact (div_eq_zero_iff.1 hid.symm).resolve_right hsq_ne

/-- Almost-everywhere equivalence on an open set `U` where `g` is locally Lipschitz and
`coordLast (g x) ≠ 0`: `g` satisfies Jacobi's integrability condition on `U` if and only if
`nikliborcRatioField g` is Nikliborc-integrable on `{p | joinLast p.1 p.2 ∈ U}`. -/
theorem satisfiesJacobi_iff_isNikliborcIntegrable_ratio {n : ℕ} [NeZero n]
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg : LocallyLipschitzOn U g) (hlast : ∀ x ∈ U, coordLast (g x) ≠ 0) :
    SatisfiesJacobi U g ↔
      IsNikliborcIntegrable {p : EuclideanSpace ℝ (Fin (n - 1)) × ℝ | joinLast p.1 p.2 ∈ U}
        (nikliborcRatioField g) := by
  have hae_diff : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
      x ∈ U → DifferentiableAt ℝ g x :=
    LocallyLipschitzOn.ae_differentiableAt_of_isOpen hU hg
  rw [satisfiesJacobi_iff, isNikliborcIntegrable_iff]
  constructor
  · intro hJ
    have hboth : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin n))),
        x ∈ U → SatisfiesJacobiAt g x ∧ DifferentiableAt ℝ g x := by
      filter_upwards [hJ, hae_diff] with x hxJ hxd hxU
      exact ⟨hxJ hxU, hxd hxU⟩
    filter_upwards [(measurePreserving_joinLast n).quasiMeasurePreserving.ae hboth] with p hp hpU
    obtain ⟨hJp, hdp⟩ := hp hpU
    exact (satisfiesJacobiAt_iff_satisfiesNikliborcAt_ratio hdp (hlast _ hpU)).1 hJp
  · intro hN
    have hN' := (measurePreserving_projInit_coordLast n).quasiMeasurePreserving.ae hN
    filter_upwards [hN', hae_diff] with x hxN hxd hxU
    have hx_split : joinLast (projInit x) (coordLast x) ∈ U := by
      simpa only [joinLast_projInit_coordLast] using hxU
    have hdx : DifferentiableAt ℝ g (joinLast (projInit x) (coordLast x)) := by
      simpa only [joinLast_projInit_coordLast] using hxd hxU
    have hlx : coordLast (g (joinLast (projInit x) (coordLast x))) ≠ 0 := by
      simpa only [joinLast_projInit_coordLast] using hlast x hxU
    have hJx := (satisfiesJacobiAt_iff_satisfiesNikliborcAt_ratio hdx hlx).2 (hxN hx_split)
    simpa only [joinLast_projInit_coordLast] using hJx

end RatioVectorField

/-! ### 3. Friedrichs Smooth Bump-Convolution Approximation for `IsNikliborcIntegrable` -/

section FriedrichsApproximation

private instance instIsAddHaarMeasureVolumeProd {m : ℕ} :
    (volume : Measure (EuclideanSpace ℝ (Fin m) × ℝ)).IsAddHaarMeasure :=
  MeasureTheory.Measure.prod.instIsAddHaarMeasure
    (volume : Measure (EuclideanSpace ℝ (Fin m))) (volume : Measure ℝ)

private lemma lipschitzWith_normed_convolution {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
    (φ : ContDiffBump (0 : G)) {L₀ : ℝ≥0} {F : G → ℝ} (hF : LipschitzWith L₀ F) :
    LipschitzWith L₀ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] F) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro p q
  let ρ : G → ℝ := φ.normed μ
  have hint_p : Integrable (fun z ↦ ρ z * F (p - z)) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      φ.continuous_normed (hF.continuous.locallyIntegrable) p
  have hint_q : Integrable (fun z ↦ ρ z * F (q - z)) μ :=
    φ.hasCompactSupport_normed.convolutionExists_left (lsmul ℝ ℝ)
      φ.continuous_normed (hF.continuous.locallyIntegrable) q
  rw [dist_eq_norm, convolution_lsmul, convolution_lsmul]
  simp only [smul_eq_mul]
  rw [← integral_sub hint_p hint_q]
  have hsub : (fun t ↦ ρ t * F (p - t) - ρ t * F (q - t)) =
      fun t ↦ ρ t * (F (p - t) - F (q - t)) := by
    ext t; ring
  rw [hsub]
  refine (norm_integral_le_of_norm_le ((φ.integrable_normed).const_mul ((L₀ : ℝ) * dist p q))
    (Eventually.of_forall fun t ↦ ?_)).trans ?_
  · rw [norm_mul, Real.norm_of_nonneg (φ.nonneg_normed t), mul_comm]
    refine mul_le_mul_of_nonneg_right ?_ (φ.nonneg_normed t)
    calc ‖F (p - t) - F (q - t)‖
        = dist (F (p - t)) (F (q - t)) := (dist_eq_norm _ _).symm
      _ ≤ (L₀ : ℝ) * dist (p - t) (q - t) := hF.dist_le_mul _ _
      _ = (L₀ : ℝ) * dist p q := by rw [dist_sub_right]
  · rw [integral_const_mul, φ.integral_normed, mul_one]

private lemma fderiv_normed_convolution_eq_integral_lineDeriv {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
    (φ : ContDiffBump (0 : G)) {L₀ : ℝ≥0} {F : G → ℝ} (hF : LipschitzWith L₀ F)
    (p v : G) :
    fderiv ℝ (φ.normed μ ⋆[lsmul ℝ ℝ, μ] F) p v =
      ∫ z, lineDeriv ℝ F z v * φ.normed μ (p - z) ∂μ := by
  let ρ : G → ℝ := φ.normed μ
  have hflip : (lsmul ℝ ℝ : ℝ →L[ℝ] ℝ →L[ℝ] ℝ).flip = lsmul ℝ ℝ := by
    ext
    simp
  have hconv_symm : (ρ ⋆[lsmul ℝ ℝ, μ] F) = (F ⋆[lsmul ℝ ℝ, μ] ρ) :=
    convolution_symm (lsmul ℝ ℝ) hflip
  have hfd_conv : HasFDerivAt (F ⋆[lsmul ℝ ℝ, μ] ρ)
      ((F ⋆[(lsmul ℝ ℝ).precompR G, μ] fderiv ℝ ρ) p) p :=
    φ.hasCompactSupport_normed.hasFDerivAt_convolution_right (lsmul ℝ ℝ)
      hF.continuous.locallyIntegrable (φ.contDiff_normed (n := 1)) p
  have hfd_eval : fderiv ℝ (ρ ⋆[lsmul ℝ ℝ, μ] F) p v =
      ∫ z, fderiv ℝ ρ (p - z) v * F z ∂μ := by
    rw [hconv_symm, hfd_conv.fderiv,
      convolution_precompR_apply (lsmul ℝ ℝ) hF.continuous.locallyIntegrable
        (φ.hasCompactSupport_normed.fderiv ℝ)
        ((φ.contDiff_normed (n := 1)).continuous_fderiv one_ne_zero) p v,
      convolution_lsmul]
    simp_rw [smul_eq_mul, mul_comm (F _)]
    rfl
  let ψ : G → ℝ := fun z ↦ ρ (p - z)
  have hψ_cd : ContDiff ℝ ∞ ψ := φ.contDiff_normed.comp (contDiff_const.sub contDiff_id)
  have hψ_comp : HasCompactSupport ψ :=
    φ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft p)
  obtain ⟨D, hψ_lip⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hψ_comp hψ_cd (by simp)
  have hibp := hF.integral_lineDeriv_mul_eq (μ := μ) hψ_lip hψ_comp v
  have hψ_ld : ∀ z : G, lineDeriv ℝ ψ z (-v) = fderiv ℝ ρ (p - z) v := by
    intro z
    have h1 : HasFDerivAt (fun w : G ↦ p - w) (-ContinuousLinearMap.id ℝ G) z := by
      simpa using (hasFDerivAt_const p z).fun_sub (hasFDerivAt_id z)
    have h2 : HasFDerivAt ψ ((fderiv ℝ ρ (p - z)).comp (-ContinuousLinearMap.id ℝ G)) z :=
      ((φ.contDiff_normed (n := 1)).differentiable one_ne_zero (p - z)).hasFDerivAt.comp z h1
    rw [h2.differentiableAt.lineDeriv_eq_fderiv, h2.fderiv]
    simp
  rw [hfd_eval, hibp]
  congr 1 with z
  rw [hψ_ld z]

private lemma integrable_lineDeriv_mul_shifted_normed {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
    (φ : ContDiffBump (0 : G)) {L₀ : ℝ≥0} {F : G → ℝ} (hF : LipschitzWith L₀ F)
    (p v : G) :
    Integrable (fun z ↦ lineDeriv ℝ F z v * φ.normed μ (p - z)) μ := by
  have hψ_int : Integrable (fun z ↦ φ.normed μ (p - z)) μ :=
    (φ.continuous_normed.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft p))
  exact hψ_int.bdd_mul (aestronglyMeasurable_lineDeriv hF.continuous μ)
    (Eventually.of_forall fun z ↦ norm_lineDeriv_le_of_lipschitz ℝ hF)

private lemma integrable_lineDeriv_mul_fun_mul_shifted_normed {G : Type*}
    [NormedAddCommGroup G] [NormedSpace ℝ G] [FiniteDimensional ℝ G]
    [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsAddHaarMeasure]
    (φ : ContDiffBump (0 : G)) {L₀ : ℝ≥0} {F₁ F₂ : G → ℝ}
    (hF₁ : LipschitzWith L₀ F₁) (hF₂ : LipschitzWith L₀ F₂) (p v : G) :
    Integrable (fun z ↦ lineDeriv ℝ F₁ z v * F₂ z * φ.normed μ (p - z)) μ := by
  have hψ_comp : HasCompactSupport (fun z ↦ φ.normed μ (p - z)) :=
    φ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft p)
  have hprod_int : Integrable (fun z ↦ F₂ z * φ.normed μ (p - z)) μ :=
    (hF₂.continuous.mul (φ.continuous_normed.comp
      (continuous_const.sub continuous_id))).integrable_of_hasCompactSupport hψ_comp.mul_left
  have hmul := hprod_int.bdd_mul (aestronglyMeasurable_lineDeriv (v := v) hF₁.continuous μ)
    (Eventually.of_forall fun z ↦ norm_lineDeriv_le_of_lipschitz ℝ hF₁ (x₀ := z) (v := v))
  simpa only [mul_assoc] using hmul

private lemma nikliborcEntry_mollified_sub_integral_le {m : ℕ}
    (φ : ContDiffBump (0 : EuclideanSpace ℝ (Fin m) × ℝ))
    {L₀ : ℝ≥0} {F : Fin m → EuclideanSpace ℝ (Fin m) × ℝ → ℝ}
    (hFLip : ∀ k, LipschitzWith L₀ (F k))
    (p : EuclideanSpace ℝ (Fin m) × ℝ) (i j : Fin m) :
    |nikliborcEntry
        (fun q ↦ WithLp.toLp 2 fun k ↦
          (φ.normed (volume : Measure (EuclideanSpace ℝ (Fin m) × ℝ)) ⋆[lsmul ℝ ℝ, volume] F k) q)
        p i j -
      ∫ z, (lineDeriv ℝ (F i) z (eVec j, 0) + lineDeriv ℝ (F i) z (0, 1) * F j z) *
        φ.normed (volume : Measure (EuclideanSpace ℝ (Fin m) × ℝ)) (p - z) ∂volume| ≤
      2 * (L₀ : ℝ) ^ 2 * φ.rOut := by
  let ρ : EuclideanSpace ℝ (Fin m) × ℝ → ℝ :=
    φ.normed (volume : Measure (EuclideanSpace ℝ (Fin m) × ℝ))
  let g : Fin m → EuclideanSpace ℝ (Fin m) × ℝ → ℝ := fun k ↦ ρ ⋆[lsmul ℝ ℝ, volume] F k
  let fApp : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m) :=
    fun q ↦ WithLp.toLp 2 fun k ↦ g k q
  have hg_cd : ∀ k, ContDiff ℝ ∞ (g k) := fun k ↦
    φ.hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      φ.contDiff_normed (hFLip k).continuous.locallyIntegrable
  have hfApp_cd : ContDiff ℝ ∞ fApp := (contDiff_piLp 2).2 hg_cd
  have hfApp_coord (w : EuclideanSpace ℝ (Fin m) × ℝ) :
      fderiv ℝ fApp p w i = fderiv ℝ (g i) p w := by
    have hcomp : HasFDerivAt ((EuclideanSpace.proj (𝕜 := ℝ) i) ∘ fApp)
        ((EuclideanSpace.proj (𝕜 := ℝ) i).comp (fderiv ℝ fApp p)) p :=
      (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp p
        (hfApp_cd.differentiable (by simp) p).hasFDerivAt
    have heq : (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ fApp = g i := rfl
    rw [heq] at hcomp
    exact (DFunLike.congr_fun hcomp.fderiv w).symm
  have hint1 : Integrable (fun z ↦ lineDeriv ℝ (F i) z (eVec j, 0) * ρ (p - z)) volume :=
    integrable_lineDeriv_mul_shifted_normed φ (hFLip i) p (eVec j, 0)
  have hint0 : Integrable (fun z ↦ lineDeriv ℝ (F i) z (0, 1) * ρ (p - z)) volume :=
    integrable_lineDeriv_mul_shifted_normed φ (hFLip i) p (0, 1)
  have hint2 : Integrable (fun z ↦ lineDeriv ℝ (F i) z (0, 1) * F j z * ρ (p - z)) volume :=
    integrable_lineDeriv_mul_fun_mul_shifted_normed φ (hFLip i) (hFLip j) p (0, 1)
  have hsplit_int :
      ∫ z, (lineDeriv ℝ (F i) z (eVec j, 0) + lineDeriv ℝ (F i) z (0, 1) * F j z) * ρ (p - z)
        ∂volume =
      (∫ z, lineDeriv ℝ (F i) z (eVec j, 0) * ρ (p - z) ∂volume) +
        ∫ z, lineDeriv ℝ (F i) z (0, 1) * F j z * ρ (p - z) ∂volume := by
    simp_rw [add_mul]
    exact integral_add hint1 hint2
  have hdiff_eq :
      nikliborcEntry fApp p i j -
        ∫ z, (lineDeriv ℝ (F i) z (eVec j, 0) + lineDeriv ℝ (F i) z (0, 1) * F j z) * ρ (p - z)
          ∂volume =
      ∫ z, lineDeriv ℝ (F i) z (0, 1) * (g j p - F j z) * ρ (p - z) ∂volume := by
    rw [nikliborcEntry_def, hfApp_coord (eVec j, 0), hfApp_coord (0, 1),
      fderiv_normed_convolution_eq_integral_lineDeriv φ (hFLip i) p (eVec j, 0),
      fderiv_normed_convolution_eq_integral_lineDeriv φ (hFLip i) p (0, 1),
      hsplit_int]
    have hfApp_j : fApp p j = g j p := rfl
    rw [hfApp_j, add_sub_add_left_eq_sub, ← integral_mul_const,
      ← integral_sub (hint0.mul_const (g j p)) hint2]
    congr 1 with z
    ring
  change |nikliborcEntry fApp p i j -
    ∫ z, (lineDeriv ℝ (F i) z (eVec j, 0) + lineDeriv ℝ (F i) z (0, 1) * F j z) * ρ (p - z)
      ∂volume| ≤
    2 * (L₀ : ℝ) ^ 2 * φ.rOut
  rw [hdiff_eq, ← Real.norm_eq_abs]
  have hdist_conv : |g j p - F j p| ≤ (L₀ : ℝ) * φ.rOut := by
    rw [← Real.dist_eq]
    refine ContDiffBump.dist_normed_convolution_le (hFLip j).continuous.aestronglyMeasurable
      fun z hz ↦ ?_
    exact ((hFLip j).dist_le_mul z p).trans
      (mul_le_mul_of_nonneg_left (mem_ball.1 hz).le L₀.coe_nonneg)
  have hnorm01 : ‖((0 : EuclideanSpace ℝ (Fin m)), (1 : ℝ))‖ = 1 := by
    simp [Prod.norm_def]
  have hψ_int : Integrable (fun z ↦ ρ (p - z)) volume :=
    (φ.continuous_normed.comp (continuous_const.sub continuous_id)).integrable_of_hasCompactSupport
      (φ.hasCompactSupport_normed.comp_homeomorph (Homeomorph.subLeft p))
  have hψ_one : ∫ z, ρ (p - z) ∂volume = 1 := by
    rw [integral_sub_left_eq_self ρ volume p]
    exact φ.integral_normed
  refine (norm_integral_le_of_norm_le (hψ_int.const_mul (2 * (L₀ : ℝ) ^ 2 * φ.rOut))
    (Eventually.of_forall fun z ↦ ?_)).trans ?_
  · by_cases hz : p - z ∈ Function.support ρ
    · rw [φ.support_normed_eq, mem_ball_zero_iff, norm_sub_rev, ← dist_eq_norm] at hz
      have hld : ‖lineDeriv ℝ (F i) z (0, 1)‖ ≤ (L₀ : ℝ) := by
        simpa only [hnorm01, mul_one] using norm_lineDeriv_le_of_lipschitz ℝ (hFLip i) (x₀ := z)
          (v := ((0 : EuclideanSpace ℝ (Fin m)), (1 : ℝ)))
      have hFz : |F j p - F j z| ≤ (L₀ : ℝ) * φ.rOut := by
        rw [← Real.dist_eq, dist_comm]
        exact ((hFLip j).dist_le_mul z p).trans
          (mul_le_mul_of_nonneg_left hz.le L₀.coe_nonneg)
      have hsum : |g j p - F j z| ≤ 2 * (L₀ : ℝ) * φ.rOut := by
        calc |g j p - F j z|
            = |(g j p - F j p) + (F j p - F j z)| := by ring_nf
          _ ≤ |g j p - F j p| + |F j p - F j z| := abs_add_le _ _
          _ ≤ (L₀ : ℝ) * φ.rOut + (L₀ : ℝ) * φ.rOut := add_le_add hdist_conv hFz
          _ = 2 * (L₀ : ℝ) * φ.rOut := by ring
      rw [norm_mul, norm_mul, Real.norm_eq_abs (g j p - F j z),
        Real.norm_of_nonneg (φ.nonneg_normed (p - z))]
      calc ‖lineDeriv ℝ (F i) z (0, 1)‖ * |g j p - F j z| * ρ (p - z)
          ≤ (L₀ : ℝ) * (2 * (L₀ : ℝ) * φ.rOut) * ρ (p - z) := by
            gcongr
            exact φ.nonneg_normed (p - z)
        _ = 2 * (L₀ : ℝ) ^ 2 * φ.rOut * ρ (p - z) := by ring
    · rw [Function.notMem_support] at hz
      simp only [hz, mul_zero, norm_zero, le_rfl]
  · rw [integral_const_mul, hψ_one, mul_one]

private lemma norm_euclidean_le_sqrt_mul_of_coord_le {m : ℕ}
    {v : EuclideanSpace ℝ (Fin m)} {B : ℝ} (hB : 0 ≤ B)
    (hcoord : ∀ i : Fin m, |v i| ≤ B) :
    ‖v‖ ≤ √(m : ℝ) * B := by
  rw [← sq_le_sq₀ (norm_nonneg v) (mul_nonneg (Real.sqrt_nonneg m) hB),
    EuclideanSpace.real_norm_sq_eq]
  calc ∑ i : Fin m, (v i) ^ 2
      ≤ ∑ _i : Fin m, B ^ 2 := Finset.sum_le_sum fun i _ ↦ by
        rw [← sq_abs (v i)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hcoord i) 2
    _ = (m : ℝ) * B ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = √(m : ℝ) ^ 2 * B ^ 2 := by rw [Real.sq_sqrt (Nat.cast_nonneg m)]
    _ = (√(m : ℝ) * B) ^ 2 := by ring

/-- **Friedrichs smooth bump-convolution approximation for `IsNikliborcIntegrable`.**
Given an open set `U ⊆ EuclideanSpace ℝ (Fin m) × ℝ`, a locally Lipschitz Nikliborc-integrable map
`f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)` on `U`, and any compact subset
`K₀ ⊆ U`, there exist a relatively compact open neighborhood `W₀` of `K₀` with `closure W₀ ⊆ U`, a
uniform Lipschitz constant `L : ℝ≥0`, a constant `C ≥ 0`, and a family of globally smooth maps
`fApprox ε` such that for every `ε ∈ (0, 1)`, `fApprox ε` is `L`-Lipschitz on `W₀`, uniformly `C ε`
close to `f` on `W₀`, and its antisymmetric Nikliborc commutator `|s_{ij} - s_{ji}|` is bounded by
`C ε` everywhere on `W₀`. -/
theorem exists_smooth_approx_of_isNikliborcIntegrable {m : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (hU : IsOpen U)
    {f : EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)}
    (hf : LocallyLipschitzOn U f) (hint : IsNikliborcIntegrable U f)
    {K₀ : Set (EuclideanSpace ℝ (Fin m) × ℝ)} (hK₀ : IsCompact K₀) (hK₀U : K₀ ⊆ U) :
    ∃ (W₀ : Set (EuclideanSpace ℝ (Fin m) × ℝ)) (L : ℝ≥0) (C : ℝ)
      (fApprox : ℝ → EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m)),
      IsOpen W₀ ∧ K₀ ⊆ W₀ ∧ closure W₀ ⊆ U ∧ 0 ≤ C ∧
      ∀ ε ∈ Ioo (0 : ℝ) 1,
        ContDiff ℝ ∞ (fApprox ε) ∧
        LipschitzOnWith L (fApprox ε) W₀ ∧
        (∀ p ∈ W₀, ‖fApprox ε p - f p‖ ≤ C * ε) ∧
        (∀ p ∈ W₀, ∀ i j : Fin m,
          |nikliborcEntry (fApprox ε) p i j - nikliborcEntry (fApprox ε) p j i| ≤ C * ε) := by
  obtain ⟨δ, hδ_pos, hδU⟩ := hK₀.exists_cthickening_subset_open hU hK₀U
  let r : ℝ := δ / 2
  have hr_pos : 0 < r := half_pos hδ_pos
  have h2r : 2 * r = δ := by ring
  let W₀ : Set (EuclideanSpace ℝ (Fin m) × ℝ) := thickening r K₀
  let W₁ : Set (EuclideanSpace ℝ (Fin m) × ℝ) := thickening (2 * r) K₀
  let K : Set (EuclideanSpace ℝ (Fin m) × ℝ) := cthickening (2 * r) K₀
  have hK_comp : IsCompact K := hK₀.cthickening
  have hKU : K ⊆ U := by simpa only [K, h2r] using hδU
  have hW₀_open : IsOpen W₀ := isOpen_thickening
  have hW₁_open : IsOpen W₁ := isOpen_thickening
  have hK₀_sub : K₀ ⊆ W₀ := self_subset_thickening hr_pos K₀
  have hW₀_cl : closure W₀ ⊆ U :=
    (closure_thickening_subset_cthickening r K₀).trans
      ((cthickening_mono (by linarith) K₀).trans hKU)
  have hW₁_sub_K : W₁ ⊆ K := thickening_subset_cthickening (2 * r) K₀
  have hW₀_sub_K : W₀ ⊆ K :=
    (thickening_mono (by linarith) K₀).trans hW₁_sub_K
  obtain ⟨L₀, hL₀⟩ := (locallyLipschitzOn_iff_forall_isCompact hU).1 hf K hKU hK_comp
  have hLip_coord (i : Fin m) :
      LipschitzOnWith L₀ (fun p : EuclideanSpace ℝ (Fin m) × ℝ ↦ f p i) K := by
    rw [lipschitzOnWith_iff_dist_le_mul]
    intro p₁ hp₁ p₂ hp₂
    calc dist (f p₁ i) (f p₂ i)
        = ‖(f p₁ - f p₂) i‖ := by rw [Real.dist_eq, Real.norm_eq_abs, PiLp.sub_apply]
      _ ≤ ‖f p₁ - f p₂‖ := PiLp.norm_apply_le (f p₁ - f p₂) i
      _ = dist (f p₁) (f p₂) := (dist_eq_norm _ _).symm
      _ ≤ (L₀ : ℝ) * dist p₁ p₂ := hL₀.dist_le_mul p₁ hp₁ p₂ hp₂
  choose F hFLip hFeq using fun i : Fin m ↦ (hLip_coord i).extend_real
  let φ : ℝ → ContDiffBump (0 : EuclideanSpace ℝ (Fin m) × ℝ) := fun ε ↦
    { rIn := if 0 < ε then r * ε / 2 else r / 2
      rOut := if 0 < ε then r * ε else r
      rIn_pos := by
        split_ifs with hε
        · exact half_pos (mul_pos hr_pos hε)
        · exact half_pos hr_pos
      rIn_lt_rOut := by
        split_ifs with hε
        · exact half_lt_self (mul_pos hr_pos hε)
        · exact half_lt_self hr_pos }
  let fApprox : ℝ → EuclideanSpace ℝ (Fin m) × ℝ → EuclideanSpace ℝ (Fin m) := fun ε q ↦
    WithLp.toLp 2 fun i ↦
      ((φ ε).normed (volume : Measure (EuclideanSpace ℝ (Fin m) × ℝ)) ⋆[lsmul ℝ ℝ, volume] F i) q
  let L : ℝ≥0 := Real.toNNReal √(m : ℝ) * L₀
  let C : ℝ := max (√(m : ℝ) * (L₀ : ℝ) * r) (4 * (L₀ : ℝ) ^ 2 * r)
  have hC_nonneg : 0 ≤ C :=
    le_max_of_le_left (mul_nonneg (mul_nonneg (Real.sqrt_nonneg m) L₀.coe_nonneg) hr_pos.le)
  have hae_diff : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin m) × ℝ)),
      z ∈ U → DifferentiableAt ℝ f z :=
    LocallyLipschitzOn.ae_differentiableAt_of_isOpen hU hf
  have hae_nik : ∀ᵐ z ∂(volume : Measure (EuclideanSpace ℝ (Fin m) × ℝ)),
      z ∈ U → SatisfiesNikliborcAt f z :=
    isNikliborcIntegrable_iff.1 hint
  refine ⟨W₀, L, C, fApprox, hW₀_open, hK₀_sub, hW₀_cl, hC_nonneg, ?_⟩
  rintro ε ⟨hε_pos, hε_lt⟩
  have hrOut : (φ ε).rOut = r * ε := by simp [φ, hε_pos]
  have hball_sub_W₁ : ∀ p ∈ W₀, ball p (r * ε) ⊆ W₁ := by
    intro p hp z hz
    obtain ⟨q, hqK₀, hpq⟩ := mem_thickening_iff.1 hp
    refine mem_thickening_iff.2 ⟨q, hqK₀, ?_⟩
    have hzp : dist z p < r * ε := mem_ball.1 hz
    have hrε : r * ε < r := by nlinarith
    calc dist z q ≤ dist z p + dist p q := dist_triangle z p q
      _ < r * ε + r := add_lt_add hzp hpq
      _ < r + r := by linarith
      _ = 2 * r := by ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · refine (contDiff_piLp 2).2 fun i ↦ ?_
    exact (φ ε).hasCompactSupport_normed.contDiff_convolution_left (lsmul ℝ ℝ)
      (φ ε).contDiff_normed (hFLip i).continuous.locallyIntegrable
  · refine (LipschitzWith.of_dist_le_mul fun p q ↦ ?_).lipschitzOnWith
    rw [dist_eq_norm]
    have hle := norm_euclidean_le_sqrt_mul_of_coord_le (v := fApprox ε p - fApprox ε q)
      (mul_nonneg L₀.coe_nonneg dist_nonneg) fun i ↦ by
        have hlip_i := lipschitzWith_normed_convolution
          (μ := (volume : Measure (EuclideanSpace ℝ (Fin m) × ℝ))) (φ ε) (hFLip i)
        simpa only [Real.dist_eq, PiLp.sub_apply] using hlip_i.dist_le_mul p q
    have hL_coe : (L : ℝ) = √(m : ℝ) * (L₀ : ℝ) := by
      simp only [L, NNReal.coe_mul, Real.coe_toNNReal _ (Real.sqrt_nonneg m)]
    rwa [← mul_assoc, ← hL_coe] at hle
  · intro p hp
    have hpK : p ∈ K := hW₀_sub_K hp
    have hnorm_le : ‖fApprox ε p - f p‖ ≤ √(m : ℝ) * ((L₀ : ℝ) * (r * ε)) :=
      norm_euclidean_le_sqrt_mul_of_coord_le
        (mul_nonneg L₀.coe_nonneg (mul_nonneg hr_pos.le hε_pos.le)) fun i ↦ by
          have hfp : f p i = F i p := hFeq i hpK
          change |((φ ε).normed (volume : Measure (EuclideanSpace ℝ (Fin m) × ℝ))
            ⋆[lsmul ℝ ℝ, volume] F i) p - f p i| ≤ _
          rw [hfp, ← Real.dist_eq, ← hrOut]
          refine ContDiffBump.dist_normed_convolution_le (hFLip i).continuous.aestronglyMeasurable
            fun z hz ↦ ?_
          exact ((hFLip i).dist_le_mul z p).trans
            (mul_le_mul_of_nonneg_left (mem_ball.1 hz).le L₀.coe_nonneg)
    have hnorm_le' : ‖fApprox ε p - f p‖ ≤ √(m : ℝ) * (L₀ : ℝ) * r * ε := by
      linarith
    exact hnorm_le'.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hε_pos.le)
  · intro p hp i j
    let ρ : EuclideanSpace ℝ (Fin m) × ℝ → ℝ :=
      (φ ε).normed (volume : Measure (EuclideanSpace ℝ (Fin m) × ℝ))
    let I_ij : ℝ := ∫ z,
      (lineDeriv ℝ (F i) z (eVec j, 0) + lineDeriv ℝ (F i) z (0, 1) * F j z) * ρ (p - z) ∂volume
    let I_ji : ℝ := ∫ z,
      (lineDeriv ℝ (F j) z (eVec i, 0) + lineDeriv ℝ (F j) z (0, 1) * F i z) * ρ (p - z) ∂volume
    have hI_eq : I_ij = I_ji := by
      refine integral_congr_ae ?_
      filter_upwards [hae_diff, hae_nik] with z hzd hzn
      by_cases hz_supp : p - z ∈ Function.support ρ
      · rw [(φ ε).support_normed_eq, hrOut, mem_ball_zero_iff, norm_sub_rev,
          ← dist_eq_norm] at hz_supp
        have hzW₁ : z ∈ W₁ := hball_sub_W₁ p hp (mem_ball.2 hz_supp)
        have hzK : z ∈ K := hW₁_sub_K hzW₁
        have hzU : z ∈ U := hKU hzK
        have hld_eq (k : Fin m) (v : EuclideanSpace ℝ (Fin m) × ℝ) :
            lineDeriv ℝ (F k) z v = fderiv ℝ f z v k := by
          have hev : F k =ᶠ[𝓝 z] fun q ↦ f q k :=
            eventually_of_mem (hW₁_open.mem_nhds hzW₁) fun q hq ↦ (hFeq k (hW₁_sub_K hq)).symm
          have hfk_fd : HasFDerivAt (fun q ↦ f q k)
              ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ f z)) z :=
            (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt.comp z (hzd hzU).hasFDerivAt
          have hFk_fd : HasFDerivAt (F k)
              ((EuclideanSpace.proj (𝕜 := ℝ) k).comp (fderiv ℝ f z)) z :=
            hfk_fd.congr_of_eventuallyEq hev
          rw [hFk_fd.differentiableAt.lineDeriv_eq_fderiv, hFk_fd.fderiv]
          rfl
        have hfjz : F j z = f z j := (hFeq j hzK).symm
        have hfiz : F i z = f z i := (hFeq i hzK).symm
        rw [hld_eq i (eVec j, 0), hld_eq i (0, 1), hld_eq j (eVec i, 0), hld_eq j (0, 1),
          hfjz, hfiz, ← nikliborcEntry_def, ← nikliborcEntry_def,
          satisfiesNikliborcAt_iff.1 (hzn hzU) i j]
      · rw [Function.notMem_support] at hz_supp
        simp only [hz_supp, mul_zero]
    have hb_ij := nikliborcEntry_mollified_sub_integral_le (φ ε) hFLip p i j
    have hb_ji := nikliborcEntry_mollified_sub_integral_le (φ ε) hFLip p j i
    rw [hrOut] at hb_ij hb_ji
    have hcomm_le : |nikliborcEntry (fApprox ε) p i j - nikliborcEntry (fApprox ε) p j i| ≤
        4 * (L₀ : ℝ) ^ 2 * r * ε := by
      calc |nikliborcEntry (fApprox ε) p i j - nikliborcEntry (fApprox ε) p j i|
          = |(nikliborcEntry (fApprox ε) p i j - I_ij) -
              (nikliborcEntry (fApprox ε) p j i - I_ji)| := by
                rw [hI_eq]; ring_nf
        _ ≤ |nikliborcEntry (fApprox ε) p i j - I_ij| +
              |nikliborcEntry (fApprox ε) p j i - I_ji| := abs_sub _ _
        _ ≤ 2 * (L₀ : ℝ) ^ 2 * (r * ε) + 2 * (L₀ : ℝ) ^ 2 * (r * ε) := add_le_add hb_ij hb_ji
        _ = 4 * (L₀ : ℝ) ^ 2 * r * ε := by ring
    exact hcomm_le.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hε_pos.le)

end FriedrichsApproximation

end TotalDiffEq

end Papers.arxiv_2512_24218
