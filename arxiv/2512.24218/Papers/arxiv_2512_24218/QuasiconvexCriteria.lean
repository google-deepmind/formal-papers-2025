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

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Order.LiminfLimsup
import Mathlib.Topology.Algebra.Group.Order
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2512_24218.NormalSolutionLemmas
import Papers.arxiv_2512_24218.OptimizationKKT
import Papers.arxiv_2512_24218.SubmanifoldDefs

/-!
# Quasiconvexity and Strict Quasiconvexity Criteria for Regular TDE Solutions

Necessary and sufficient differential-geometric and tangential-monotonicity criteria for
quasiconvexity and strict quasiconvexity of regular solutions to total differential equations
(`∇u = λ g`), formalizing Section 4, Theorem 3 and Proposition 3
of Yuhki Hosoya's "An Equivalence Result on the Order of Differentiability in Frobenius' Theorem"
(`arXiv:2512.24218v3`).

## Main declarations

- **Quasiconvexity criteria (Theorem 3)**:
  `TotalDiffEq.hasNonnegTangentialLimsup_of_hasLocalSemimonotoneField`,
  `TotalDiffEq.hasLocalSemimonotoneField_of_forall_exists_isNormalSolutionAround`,
  `TotalDiffEq.allRegularSolutionsQuasiconvex_of_hasNonnegTangentialLimsup`,
  `TotalDiffEq.tfae_quasiconvex_criteria_of_forall_exists`,
  `TotalDiffEq.localSemimonotone_iff_quasiconvex_of_forall_exists`,
  `TotalDiffEq.nonnegTangentialLimsup_iff_quasiconvex_of_forall_exists`, and
  `TotalDiffEq.localSemimonotone_iff_nonnegTangentialLimsup_of_forall_exists`.
- **Strict quasiconvexity criteria (Proposition 3)**:
  `TotalDiffEq.hasLocalSemimonotoneField_of_hasLocalStrictSemimonotoneField`,
  `TotalDiffEq.hasNonnegTangentialLimsup_of_hasPosTangentialLimsup`,
  `TotalDiffEq.allRegularSolutionsStrictQuasiconvex_of_hasLocalStrictSemimonotoneField`,
  `TotalDiffEq.hasLocalStrictSemimonotoneField_of_forall_exists_isNormalSolutionAround`,
  `TotalDiffEq.allRegularSolutionsStrictQuasiconvex_of_hasPosTangentialLimsup`,
  `TotalDiffEq.hasLocalStrictSemimonotoneField_of_hasPosTangentialLimsup_of_forall_exists`,
  `TotalDiffEq.tfae_strictQuasiconvex_criteria_of_forall_exists`, and
  `TotalDiffEq.localStrictSemimonotone_iff_strictQuasiconvex_of_forall_exists`.

## Source correspondence

Read against `LI4.tex` (`arXiv:2512.24218v3`):
- Section 4, Theorem 3 (`\label{QC}`, lines 545-611): three-way equivalence between local
  semimonotonicity of `g`, nonnegative tangential `limsup`, and quasiconvexity of every regular
  solution on a convex domain.
- Section 4, Proposition 3 (`\label{QC2}`, lines 619-657): equivalence between local strict
  semimonotonicity of `g` and strict quasiconvexity of every regular solution on a convex domain,
  and sufficiency of positive tangential `limsup` for both properties.

## Formalization Notes

None.
-/

public section

noncomputable section

open Filter Metric Module Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2512_24218

namespace TotalDiffEq

/-! ### 1. Local Regular Solutions and Semimonotonicity Equivalence -/

section QuasiconvexityCriteria

/-- Around every `xStar ∈ U`, existence of a local normal solution yields a local regular
solution on an open convex ball centered at `xStar`. -/
private lemma exists_convex_isRegularSolutionAround {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hex : ∀ xStar ∈ U, ∃ V u, IsNormalSolutionAround U g xStar V u)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : xStar ∈ U) :
    ∃ (V : Set (EuclideanSpace ℝ (Fin n))) (u : EuclideanSpace ℝ (Fin n) → ℝ),
      IsOpen V ∧ Convex ℝ V ∧ xStar ∈ V ∧ IsRegularSolution U g V u := by
  obtain ⟨V₀, u₀, hxStarV₀, hu₀⟩ := hex xStar hxStar
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hu₀.isOpen xStar hxStarV₀
  let B : Set (EuclideanSpace ℝ (Fin n)) := Metric.ball xStar r
  have hB_open : IsOpen B := Metric.isOpen_ball
  have hB_conv : Convex ℝ B := convex_ball xStar r
  have hB_conn : IsConnected B := ⟨⟨xStar, Metric.mem_ball_self hr⟩, hB_conv.isPreconnected⟩
  have hu₀_B : IsNormalSolution U g B u₀ := hu₀.restrict_isOpen hB_open hball
  rcases isRegularSolution_or_neg hg_lip hg0 hu₀_B hB_conn with hreg | hreg_neg
  · exact ⟨B, u₀, hB_open, hB_conv, Metric.mem_ball_self hr, hreg⟩
  · exact ⟨B, -u₀, hB_open, hB_conv, Metric.mem_ball_self hr, hreg_neg⟩

/-- Theorem 3, `(i) → (ii)`: local semimonotonicity of a locally Lipschitz vector
field `g` on an open set `U` implies `0 ≤ limsup_{t → 0⁺} t⁻¹ ⟪v, g (x + t • v)⟫` whenever
`⟪g x, v⟫ = 0`. -/
theorem hasNonnegTangentialLimsup_of_hasLocalSemimonotoneField {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g)
    (hsemi : HasLocalSemimonotoneField U g) :
    HasNonnegTangentialLimsup U g := by
  intro x hx v hperp
  obtain ⟨V, hV_open, hxV, hV_mono⟩ := hsemi x hx
  have hcont : Continuous (fun t : ℝ ↦ x + t • v) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hevV : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), x + t • v ∈ V :=
    hcont.continuousAt.tendsto.eventually (hV_open.mem_nhds (by simpa using hxV))
  have hev_nonneg : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), 0 ≤ t⁻¹ * ⟪v, g (x + t • v)⟫ := by
    filter_upwards [hevV.filter_mono nhdsWithin_le_nhds, self_mem_nhdsWithin] with t htV ht_pos
    have hgx_ge : ⟪g x, x + t • v⟫ ≥ ⟪g x, x⟫ := by
      rw [inner_add_right, inner_smul_right, hperp, mul_zero, add_zero]
    have hgt_le : ⟪g (x + t • v), x⟫ ≤ ⟪g (x + t • v), x + t • v⟫ :=
      hV_mono x hxV (x + t • v) htV hgx_ge
    rw [inner_add_right, inner_smul_right] at hgt_le
    have hinner_nonneg : 0 ≤ ⟪v, g (x + t • v)⟫ := by
      rw [real_inner_comm]
      exact nonneg_of_mul_nonneg_right (by linarith) ht_pos
    exact mul_nonneg (inv_nonneg.2 (le_of_lt ht_pos)) hinner_nonneg
  have hbdd := (isBoundedUnder_tangentialSlope_of_locallyLipschitzOn hU hg_lip hx hperp).1
  exact le_limsup_of_frequently_le hev_nonneg.frequently hbdd

/-- Theorem 3, `(iii) → (i)`: if local normal solutions exist around every point
of `U` and every regular solution on a convex domain is quasiconvex, then `g` is locally
semimonotone on `U`. -/
theorem hasLocalSemimonotoneField_of_forall_exists_isNormalSolutionAround {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hex : ∀ xStar ∈ U, ∃ V u, IsNormalSolutionAround U g xStar V u)
    (hqc : AllRegularSolutionsQuasiconvex U g) :
    HasLocalSemimonotoneField U g := by
  intro xStar hxStar
  obtain ⟨V, u, hV_open, hV_conv, hxStarV, hu⟩ :=
    exists_convex_isRegularSolutionAround hg_lip hg0 hex hxStar
  have hu_qc : QuasiconvexOn ℝ V u := hqc V u hV_conv hu
  refine ⟨V, hV_open, hxStarV, fun x hx y hy hxy ↦ ?_⟩
  have hux_le : u x ≤ u y :=
    le_of_inner_ge_of_quasiconvex_regularSolution hV_open hV_conv hg0 hu hu_qc hx hy hxy
  by_contra! hgt
  have hcont : Continuous (fun t : ℝ ↦ ⟪g y, x - t • g x⟫) :=
    continuous_const.inner (continuous_const.sub (continuous_id.smul continuous_const))
  have hev_inner : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), ⟪g y, y⟫ < ⟪g y, x - t • g x⟫ :=
    hcont.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds (by simpa using hgt))
  have hev_all : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ),
      (x - t • g x ∈ V ∧ u (x - t • g x) < u x) ∧ ⟪g y, y⟫ < ⟪g y, x - t • g x⟫ :=
    (hu.eventually_lt_sub_smul_field hx).and (hev_inner.filter_mono nhdsWithin_le_nhds)
  obtain ⟨t, ⟨hx'V, hux'_lt⟩, hy_lt⟩ := hev_all.exists
  have huy_le : u y ≤ u (x - t • g x) :=
    le_of_inner_ge_of_quasiconvex_regularSolution hV_open hV_conv hg0 hu hu_qc hy hx'V hy_lt.le
  linarith

/-! ### 2. Tangential Nonnegative Limsup Implies Quasiconvexity (`Theorem 3, (ii) → (iii)`) -/

/-- Along a segment violating quasiconvexity, the last maximizer `tStar` lies strictly inside
`(0, 1)` and strictly dominates all points to its right. -/
private lemma exists_interior_line_argmax {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {V : Set E} (hV_conv : Convex ℝ V) {u : E → ℝ} (hu_cont : ContinuousOn u V)
    {x y : E} (hx : x ∈ V) (hy : y ∈ V) {t₀ : ℝ} (ht₀ : t₀ ∈ Icc (0 : ℝ) 1)
    (hviol : max (u x) (u y) < u ((1 - t₀) • x + t₀ • y)) :
    ∃ tStar : ℝ, tStar ∈ Ioo (0 : ℝ) 1 ∧
      (∀ t ∈ Icc (0 : ℝ) 1, u ((1 - t) • x + t • y) ≤ u ((1 - tStar) • x + tStar • y)) ∧
      (∀ t ∈ Ioc tStar 1, u ((1 - t) • x + t • y) < u ((1 - tStar) • x + tStar • y)) := by
  let xLine : ℝ → E := fun t ↦ (1 - t) • x + t • y
  have hxLine_mem : MapsTo xLine (Icc (0 : ℝ) 1) V := fun t ht ↦
    hV_conv hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
  have hcont_line : ContinuousOn (fun t ↦ u (xLine t)) (Icc (0 : ℝ) 1) :=
    hu_cont.comp (by fun_prop) hxLine_mem
  obtain ⟨tMax, htMax, hmax⟩ :=
    isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 zero_le_one) hcont_line
  let M : ℝ := u (xLine tMax)
  have hM_gt : max (u x) (u y) < M := hviol.trans_le (hmax ht₀)
  let S : Set ℝ := {t ∈ Icc (0 : ℝ) 1 | u (xLine t) = M}
  have hS_ne : S.Nonempty := ⟨tMax, htMax, rfl⟩
  have hS_bdd : BddAbove S := ⟨1, fun _ ht ↦ ht.1.2⟩
  have hS_eq : S = Icc (0 : ℝ) 1 ∩ (fun t : ℝ ↦ u (xLine t)) ⁻¹' {M} := by
    ext t
    simp [S]
  have hS_closed : IsClosed S := by
    rw [hS_eq]
    exact hcont_line.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  let tStar : ℝ := sSup S
  have htStar_mem : tStar ∈ S := hS_closed.csSup_mem hS_ne hS_bdd
  have htStar_val : u (xLine tStar) = M := htStar_mem.2
  have htStar_pos : 0 < tStar := by
    refine lt_of_le_of_ne htStar_mem.1.1 fun h0 ↦ ?_
    have hval : u (xLine tStar) = u x := by simp [xLine, ← h0]
    linarith [le_max_left (u x) (u y)]
  have htStar_lt_one : tStar < 1 := by
    refine lt_of_le_of_ne htStar_mem.1.2 fun h1 ↦ ?_
    have hval : u (xLine tStar) = u y := by simp [xLine, h1]
    linarith [le_max_right (u x) (u y)]
  refine ⟨tStar, ⟨htStar_pos, htStar_lt_one⟩, fun t ht ↦ ?_, fun t ht ↦ ?_⟩
  · rw [htStar_val]
    exact hmax ht
  · have ht_Icc : t ∈ Icc (0 : ℝ) 1 := ⟨htStar_pos.le.trans ht.1.le, ht.2⟩
    refine lt_of_le_of_ne (htStar_val ▸ hmax ht_Icc) fun heq ↦ ?_
    have htS : t ∈ S := ⟨ht_Icc, heq.trans htStar_val⟩
    exact not_lt_of_ge (le_csSup hS_bdd htS) ht.1

/-- At an interior line-segment maximizer `zStar = (1 - tStar) • x + tStar • y`, the
regular-solution field `g zStar` is orthogonal to `y - x`. -/
private lemma inner_field_segment_eq_zero_of_isMax {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ z ∈ U, g z ≠ 0)
    (hu : IsRegularSolution U g V u)
    {x y : EuclideanSpace ℝ (Fin n)} {tStar : ℝ} (htStar : tStar ∈ Ioo (0 : ℝ) 1)
    (hzStarV : (1 - tStar) • x + tStar • y ∈ V)
    (hmax : ∀ t ∈ Icc (0 : ℝ) 1,
      u ((1 - t) • x + t • y) ≤ u ((1 - tStar) • x + tStar • y)) :
    ⟪g ((1 - tStar) • x + tStar • y), y - x⟫ = 0 := by
  let zStar : EuclideanSpace ℝ (Fin n) := (1 - tStar) • x + tStar • y
  let v : EuclideanSpace ℝ (Fin n) := y - x
  have hshift (s : ℝ) : zStar + s • v = (1 - (tStar + s)) • x + (tStar + s) • y := by
    simp only [zStar, v]
    module
  rcases lt_trichotomy ⟪g zStar, v⟫ 0 with hneg | hzero | hpos
  · obtain ⟨δ, hδ, -, hanti⟩ :=
      hu.strictAntiOn_around_zero_of_inner_neg hg_lip hg0 hzStarV hneg
    let s : ℝ := min (δ / 2) (tStar / 2)
    have hs_pos : 0 < s := lt_min (half_pos hδ) (half_pos htStar.1)
    have hns_mem : -s ∈ Ioo (-δ) δ :=
      ⟨neg_lt_neg ((min_le_left _ _).trans_lt (half_lt_self hδ)),
       (neg_lt_zero.2 hs_pos).trans hδ⟩
    have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
    have hlt := hanti hns_mem h0_mem (neg_lt_zero.2 hs_pos)
    simp only [zero_smul, add_zero] at hlt
    have ht_Icc : tStar + -s ∈ Icc (0 : ℝ) 1 := by
      have hs_le : s ≤ tStar / 2 := min_le_right _ _
      constructor <;> linarith [htStar.1, htStar.2]
    have hle := hmax (tStar + -s) ht_Icc
    rw [← hshift (-s)] at hle
    exact absurd (hlt.trans_le hle) (lt_irrefl _)
  · exact hzero
  · obtain ⟨δ, hδ, -, hmono⟩ :=
      hu.strictMonoOn_around_zero_of_inner_pos hg_lip hg0 hzStarV hpos
    let s : ℝ := min (δ / 2) ((1 - tStar) / 2)
    have hs_pos : 0 < s := lt_min (half_pos hδ) (half_pos (sub_pos.2 htStar.2))
    have hs_mem : s ∈ Ioo (-δ) δ :=
      ⟨(neg_lt_zero.2 hδ).trans hs_pos,
       (min_le_left _ _).trans_lt (half_lt_self hδ)⟩
    have h0_mem : (0 : ℝ) ∈ Ioo (-δ) δ := ⟨neg_lt_zero.2 hδ, hδ⟩
    have hlt := hmono h0_mem hs_mem hs_pos
    simp only [zero_smul, add_zero] at hlt
    have ht_Icc : tStar + s ∈ Icc (0 : ℝ) 1 := by
      have hs_le : s ≤ (1 - tStar) / 2 := min_le_right _ _
      constructor <;> linarith [htStar.1, htStar.2]
    have hle := hmax (tStar + s) ht_Icc
    rw [← hshift s] at hle
    exact absurd (hlt.trans_le hle) (lt_irrefl _)

/-- Implicit-function slice parameterization of the level set `{z ∈ V | u z = u zStar}` in the
2-plane `zStar + span {v, g zStar}` around `zStar`. -/
private lemma exists_levelSet_normal_curve {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {u : EuclideanSpace ℝ (Fin n) → ℝ}
    (hg0 : ∀ z ∈ U, g z ≠ 0) (hu : IsNormalSolution U g V u)
    {zStar : EuclideanSpace ℝ (Fin n)} (hzStarV : zStar ∈ V)
    (v : EuclideanSpace ℝ (Fin n)) :
    ∃ (δ₁ : ℝ) (α : ℝ → ℝ), 0 < δ₁ ∧ α 0 = 0 ∧ ContDiffOn ℝ 1 α (Ioo (-δ₁) δ₁) ∧
      ∀ s ∈ Ioo (-δ₁) δ₁, zStar + s • v + α s • g zStar ∈ {z ∈ V | u z = u zStar} := by
  let X : Set (EuclideanSpace ℝ (Fin n)) := {z ∈ V | u z = u zStar}
  let pStar : EuclideanSpace ℝ (Fin n) := g zStar
  have hpStar_ne : pStar ≠ 0 := hg0 zStar (hu.subset hzStarV)
  have : NeZero n := neZero_of_vec_ne_zero hpStar_ne
  have hX_sub : IsEuclideanSubmanifold 1 (n - 1) X := hu.2.2.2.1 (u zStar)
  have hX_norm : IsNormalVectorField X g := hu.2.2.2.2.1 (u zStar)
  obtain ⟨Z, W, e, hZ, hzStarZ, hW, _, h0W, he_zStar, he_src, he_tgt, hslice, he_cd, hes_cd⟩ :=
    hX_sub.exists_slice_chart ⟨hzStarV, rfl⟩
  have hdiff_e : DifferentiableAt ℝ e zStar :=
    (he_cd.contDiffAt (hZ.mem_nhds hzStarZ)).differentiableAt one_ne_zero
  have hdiff_es : DifferentiableAt ℝ e.symm 0 :=
    (hes_cd.contDiffAt (hW.mem_nhds h0W)).differentiableAt one_ne_zero
  have hinv_deriv : fderiv ℝ e.symm 0 ∘L fderiv ℝ e zStar = ContinuousLinearMap.id ℝ _ := by
    have hleft : e.symm ∘ e =ᶠ[𝓝 zStar] id :=
      eventually_of_mem (hZ.mem_nhds hzStarZ) fun z hz ↦ e.left_inv (he_src ▸ hz)
    have hes' : HasFDerivAt e.symm (fderiv ℝ e.symm 0) (e zStar) := by
      rw [he_zStar]
      exact hdiff_es.hasFDerivAt
    exact ((hes'.comp zStar hdiff_e.hasFDerivAt).congr_of_eventuallyEq hleft.symm).unique
      (hasFDerivAt_id zStar)
  have hpStar_snd_ne : (fderiv ℝ e zStar pStar).2 ≠ 0 := by
    intro hzero
    let u₁ : Fin (n - 1) → ℝ := (fderiv ℝ e zStar pStar).1
    have hu₁_eq : (u₁, (0 : Fin (n - (n - 1)) → ℝ)) = fderiv ℝ e zStar pStar :=
      Prod.ext rfl hzero.symm
    have hcont_line : Continuous (fun t : ℝ ↦ (t • u₁, (0 : Fin (n - (n - 1)) → ℝ))) := by
      fun_prop
    have h0_line : ((0 : ℝ) • u₁, (0 : Fin (n - (n - 1)) → ℝ)) ∈ W := by
      rw [zero_smul]
      exact h0W
    obtain ⟨ε, hε, hεW⟩ := Metric.mem_nhds_iff.1
      ((hcont_line.continuousAt (x := (0 : ℝ))).tendsto.eventually (hW.mem_nhds h0_line))
    let c : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ e.symm (t • u₁, 0)
    have hc_maps : MapsTo c (Ioo (-ε) ε) X := by
      intro t ht
      have ht_ball : t ∈ Metric.ball (0 : ℝ) ε := by
        rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
        exact ht
      have htW : (t • u₁, (0 : Fin (n - (n - 1)) → ℝ)) ∈ e.target := by
        rw [he_tgt]
        exact hεW ht_ball
      exact (hslice _ (he_src ▸ e.map_target htW)).2 (by simp [c, e.right_inv htW])
    have hc_diff : DifferentiableAt ℝ c 0 := by
      have hline_diff : DifferentiableAt ℝ
          (fun t : ℝ ↦ (t • u₁, (0 : Fin (n - (n - 1)) → ℝ))) 0 := by fun_prop
      have h0_prod : ((0 : ℝ) • u₁, (0 : Fin (n - (n - 1)) → ℝ)) = 0 := by ext <;> simp
      have hes' : DifferentiableAt ℝ e.symm
          ((0 : ℝ) • u₁, (0 : Fin (n - (n - 1)) → ℝ)) := h0_prod.symm ▸ hdiff_es
      exact DifferentiableAt.comp (f := fun t : ℝ ↦ (t • u₁, (0 : Fin (n - (n - 1)) → ℝ)))
        (g := e.symm) 0 hes' hline_diff
    have hc0 : c 0 = zStar := by
      simp only [c, zero_smul]
      change e.symm (0 : (Fin (n - 1) → ℝ) × (Fin (n - (n - 1)) → ℝ)) = zStar
      rw [← he_zStar, e.left_inv (he_src ▸ hzStarZ)]
    have hderiv_c : deriv c 0 = pStar := by
      have hline_deriv : HasDerivAt (fun t : ℝ ↦ (t • u₁, (0 : Fin (n - (n - 1)) → ℝ)))
          (u₁, (0 : Fin (n - (n - 1)) → ℝ)) 0 := by
        have h1 : HasDerivAt (fun t : ℝ ↦ t • u₁) u₁ 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).smul_const u₁
        exact h1.prodMk (hasDerivAt_const 0 (0 : Fin (n - (n - 1)) → ℝ))
      have hes' : HasFDerivAt e.symm (fderiv ℝ e.symm 0)
          ((0 : ℝ) • u₁, (0 : Fin (n - (n - 1)) → ℝ)) := by
        rw [zero_smul]
        exact hdiff_es.hasFDerivAt
      have hcomp := (hes'.comp_hasDerivAt 0 hline_deriv).deriv
      change deriv c 0 = fderiv ℝ e.symm 0 (u₁, (0 : Fin (n - (n - 1)) → ℝ)) at hcomp
      rw [hcomp, hu₁_eq]
      exact DFunLike.congr_fun hinv_deriv pStar
    have hpStar_tan : pStar ∈ euclideanTangentSpace X zStar := by
      rw [← hderiv_c, ← hc0]
      exact deriv_mem_euclideanTangentSpace hε hc_maps hc_diff
    have horth := hX_norm zStar ⟨hzStarV, rfl⟩ pStar hpStar_tan
    exact hpStar_ne (inner_self_eq_zero.1 horth)
  have hcod : n - (n - 1) = 1 := by
    have := NeZero.pos n
    omega
  let j₀ : Fin (n - (n - 1)) := ⟨0, by omega⟩
  have hB_ne : (fderiv ℝ e zStar pStar).2 j₀ ≠ 0 := by
    intro h0
    apply hpStar_snd_ne
    ext j
    have hj : j = j₀ := Fin.ext (by omega)
    rw [hj, h0, Pi.zero_apply]
  let affineMap : ℝ × ℝ → EuclideanSpace ℝ (Fin n) :=
    fun p ↦ zStar + p.1 • v + p.2 • pStar
  let F : ℝ × ℝ → ℝ := fun p ↦ (e (affineMap p)).2 j₀
  let G : ℝ × ℝ → ℝ × ℝ := fun p ↦ (p.1, F p)
  have haff_cd : ContDiff ℝ 1 affineMap :=
    (contDiff_const.add (contDiff_fst.smul contDiff_const)).add (contDiff_snd.smul contDiff_const)
  have hΩ_open : IsOpen (affineMap ⁻¹' Z) := hZ.preimage haff_cd.continuous
  have h0_mem_Ω : ((0 : ℝ), (0 : ℝ)) ∈ affineMap ⁻¹' Z := by
    simpa [affineMap] using hzStarZ
  let projCLM : ((Fin (n - 1) → ℝ) × (Fin (n - (n - 1)) → ℝ)) →L[ℝ] ℝ :=
    (ContinuousLinearMap.proj (R := ℝ) j₀).comp
      (ContinuousLinearMap.snd ℝ (Fin (n - 1) → ℝ) (Fin (n - (n - 1)) → ℝ))
  have hF_cd : ContDiffAt ℝ 1 F (0, 0) := by
    have he_at : ContDiffAt ℝ 1 e (affineMap (0, 0)) := by
      rw [show affineMap (0, 0) = zStar by simp [affineMap]]
      exact he_cd.contDiffAt (hZ.mem_nhds hzStarZ)
    exact projCLM.contDiff.contDiffAt.comp (0, 0) (he_at.comp (0, 0) haff_cd.contDiffAt)
  have hG_cd : ContDiffAt ℝ 1 G (0, 0) := contDiffAt_fst.prodMk hF_cd
  have haff_deriv (dp : ℝ × ℝ) : fderiv ℝ affineMap (0, 0) dp = dp.1 • v + dp.2 • pStar := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ zStar + p.1 • v)
        ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight v) (0, 0) := by
      simpa using ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.smul_const v).const_add zStar
    have h2 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.2 • pStar)
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight pStar) (0, 0) :=
      (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.smul_const pStar
    have hsum := (h1.add h2).fderiv
    change fderiv ℝ affineMap (0, 0) = _ at hsum
    rw [hsum]
    simp
  have hF_deriv (dp : ℝ × ℝ) :
      fderiv ℝ F (0, 0) dp =
        dp.1 * (fderiv ℝ e zStar v).2 j₀ + dp.2 * (fderiv ℝ e zStar pStar).2 j₀ := by
    have haff0 : affineMap (0, 0) = zStar := by simp [affineMap]
    have he_fd : HasFDerivAt e (fderiv ℝ e zStar) (affineMap (0, 0)) := by
      rw [haff0]
      exact hdiff_e.hasFDerivAt
    have hcomp1 : HasFDerivAt (e ∘ affineMap)
        (fderiv ℝ e zStar ∘L fderiv ℝ affineMap (0, 0)) (0, 0) :=
      he_fd.comp (0, 0) (haff_cd.differentiable one_ne_zero (0, 0)).hasFDerivAt
    have hcomp2 : HasFDerivAt F
        (projCLM ∘L (fderiv ℝ e zStar ∘L fderiv ℝ affineMap (0, 0))) (0, 0) :=
      projCLM.hasFDerivAt.comp (0, 0) hcomp1
    rw [hcomp2.fderiv]
    simp [projCLM, haff_deriv, smul_eq_mul]
  let A : ℝ := (fderiv ℝ e zStar v).2 j₀
  let B : ℝ := (fderiv ℝ e zStar pStar).2 j₀
  let e_lin : (ℝ × ℝ) ≃L[ℝ] (ℝ × ℝ) :=
    { toFun := fun dp ↦ (dp.1, A * dp.1 + B * dp.2)
      map_add' := fun p q ↦ by ext <;> simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun c p ↦ by
        ext <;> simp only [Prod.smul_fst, Prod.smul_snd, RingHom.id_apply, smul_eq_mul]; ring
      invFun := fun dq ↦ (dq.1, B⁻¹ * (dq.2 - A * dq.1))
      left_inv := fun p ↦ by
        ext
        · rfl
        · dsimp
          rw [show A * p.1 + B * p.2 - A * p.1 = B * p.2 by ring, inv_mul_cancel_left₀ hB_ne]
      right_inv := fun q ↦ by
        ext
        · rfl
        · dsimp
          rw [mul_inv_cancel_left₀ hB_ne]
          ring
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  have hG_fderiv : HasFDerivAt G (e_lin : ℝ × ℝ →L[ℝ] ℝ × ℝ) (0, 0) := by
    have h1 : HasFDerivAt (fun p : ℝ × ℝ ↦ p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (0, 0) :=
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
    have h2 : HasFDerivAt F (fderiv ℝ F (0, 0)) (0, 0) :=
      (hF_cd.differentiableAt one_ne_zero).hasFDerivAt
    convert h1.prodMk h2 using 1
    ext <;> simp [e_lin, hF_deriv, A, B]
  let G_inv : ℝ × ℝ → ℝ × ℝ := hG_cd.localInverse hG_fderiv one_ne_zero
  let α : ℝ → ℝ := fun s ↦ (G_inv (s, 0)).2
  have hG0 : G (0, 0) = (0, 0) := by
    simp [G, F, affineMap, he_zStar]
  have hG_inv0 : G_inv (0, 0) = (0, 0) := by
    simpa [G_inv, hG0] using hG_cd.localInverse_apply_image hG_fderiv one_ne_zero
  have hα0 : α 0 = 0 := by simp [α, hG_inv0]
  have hG_inv_cd : ContDiffAt ℝ 1 G_inv (0, 0) := by
    simpa [G_inv, hG0] using hG_cd.to_localInverse hG_fderiv one_ne_zero
  have hα_cd : ContDiffAt ℝ 1 α 0 := by
    have hs0 : ContDiffAt ℝ 1 (fun s : ℝ ↦ (s, (0 : ℝ))) 0 :=
      contDiffAt_id.prodMk contDiffAt_const
    have hcomp : ContDiffAt ℝ 1 (fun s : ℝ ↦ G_inv (s, 0)) 0 :=
      ContDiffAt.comp (0 : ℝ) hG_inv_cd hs0
    exact contDiffAt_snd.comp (0 : ℝ) hcomp
  have hG_inv_tendsto : Tendsto (fun s : ℝ ↦ G_inv (s, 0)) (𝓝 0) (𝓝 (0, 0)) := by
    have ht1 : Tendsto (fun s : ℝ ↦ (s, (0 : ℝ))) (𝓝 0) (𝓝 (G (0, 0))) := by
      rw [hG0]
      exact (continuous_id.prodMk continuous_const).continuousAt.tendsto
    exact (hG_cd.hasStrictFDerivAt hG_fderiv one_ne_zero).localInverse_tendsto.comp ht1
  have hG_right_inv : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), G (G_inv (s, 0)) = (s, 0) := by
    have ht1 : Tendsto (fun s : ℝ ↦ (s, (0 : ℝ))) (𝓝 0) (𝓝 (G (0, 0))) := by
      rw [hG0]
      exact (continuous_id.prodMk continuous_const).continuousAt.tendsto
    exact ht1.eventually (hG_cd.hasStrictFDerivAt hG_fderiv one_ne_zero).eventually_right_inverse
  obtain ⟨u₁, hu₁_mem, hu₁_cd⟩ := hα_cd.contDiffOn le_rfl (fun h ↦ by cases h)
  have hu₁_ev : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), s ∈ u₁ := hu₁_mem
  have hev_all : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ),
      s ∈ u₁ ∧ G_inv (s, 0) ∈ affineMap ⁻¹' Z ∧ G (G_inv (s, 0)) = (s, 0) :=
    hu₁_ev.and ((hG_inv_tendsto.eventually (hΩ_open.mem_nhds h0_mem_Ω)).and hG_right_inv)
  obtain ⟨δ₁, hδ₁, hδ₁_prop⟩ := Metric.mem_nhds_iff.1 hev_all
  refine ⟨δ₁, α, hδ₁, hα0, hu₁_cd.mono fun s hs ↦
    (hδ₁_prop (by simpa [Real.dist_eq, abs_lt] using hs)).1, fun s hs ↦ ?_⟩
  obtain ⟨-, hΩs, hGs⟩ := hδ₁_prop (by simpa [Real.dist_eq, abs_lt] using hs)
  have hfst : (G_inv (s, 0)).1 = s := congrArg Prod.fst hGs
  have hsnd : F (G_inv (s, 0)) = 0 := congrArg Prod.snd hGs
  have hp_eq : G_inv (s, 0) = (s, α s) := Prod.ext hfst rfl
  have hz_mem_Z : zStar + s • v + α s • pStar ∈ Z := by
    simpa [affineMap, hp_eq] using hΩs
  have hF_eq0 : (e (zStar + s • v + α s • pStar)).2 = 0 := by
    ext j
    have hj : j = j₀ := Fin.ext (by omega)
    rw [hj, Pi.zero_apply]
    simpa [F, affineMap, hp_eq] using hsnd
  exact (hslice _ hz_mem_Z).2 hF_eq0

/-- Signed directional helper for `liminf_deriv_slope_nonpos`: proves both the `𝓝[>] 0`
`liminf ≤ 0` bound and upper boundedness along `s h = t + σ * h` (`σ = ±1`). -/
private lemma liminf_deriv_slope_nonpos_dir {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g)
    (hlimsup : HasNonnegTangentialLimsup U g)
    {zStar v pStar : EuclideanSpace ℝ (Fin n)}
    {tStar δ : ℝ}
    {a : ℝ → ℝ} (ha_cd : ContDiffOn ℝ 1 a (Ioo (tStar - δ) (tStar + δ)))
    (hz_mem_V : ∀ r ∈ Ioo (tStar - δ) (tStar + δ),
      zStar + (r - tStar) • v - a r • pStar ∈ V)
    (hVU : V ⊆ U)
    (hperp : ∀ r ∈ Ioo (tStar - δ) (tStar + δ),
      ⟪v - deriv a r • pStar, g (zStar + (r - tStar) • v - a r • pStar)⟫ = 0)
    (hpStar_pos : ∀ r ∈ Ioo (tStar - δ) (tStar + δ),
      0 < ⟪pStar, g (zStar + (r - tStar) • v - a r • pStar)⟫)
    {t : ℝ} (ht : t ∈ Ioo (tStar - δ) (tStar + δ))
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    liminf (fun h : ℝ ↦ (deriv a t - deriv a (t + σ * h)) / (σ * h)) (𝓝[>] 0) ≤ 0 ∧
      IsBoundedUnder (· ≤ ·) (𝓝[>] 0)
        (fun h : ℝ ↦ (deriv a t - deriv a (t + σ * h)) / (σ * h)) := by
  let z : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ zStar + (r - tStar) • v - a r • pStar
  let b : ℝ → EuclideanSpace ℝ (Fin n) := fun r ↦ v - deriv a r • pStar
  let s : ℝ → ℝ := fun h ↦ t + σ * h
  let w₀ : EuclideanSpace ℝ (Fin n) := σ • b t
  let C : ℝ := ⟪pStar, g (z t)⟫
  have hC_pos : 0 < C := hpStar_pos t ht
  have hσ_ne : σ ≠ 0 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_abs : |σ| = 1 := by rcases hσ with rfl | rfl <;> norm_num
  have hσ_inv : σ⁻¹ = σ := by rcases hσ with rfl | rfl <;> norm_num
  have hzt_U : z t ∈ U := hVU (hz_mem_V t ht)
  have hbt_perp : ⟪g (z t), b t⟫ = 0 := by
    rw [real_inner_comm]
    exact hperp t ht
  have hw₀_perp : ⟪g (z t), w₀⟫ = 0 := by
    simp [w₀, inner_smul_right, hbt_perp]
  have hs_tendsto : Tendsto s (𝓝[>] (0 : ℝ)) (𝓝 t) := by
    have hcont : ContinuousAt s 0 :=
      (continuous_const.add (continuous_const.mul continuous_id)).continuousAt
    simpa [s] using hcont.tendsto.mono_left nhdsWithin_le_nhds
  have hs_mem_Ioo : ∀ᶠ h in 𝓝[>] (0 : ℝ), s h ∈ Ioo (tStar - δ) (tStar + δ) :=
    hs_tendsto.eventually (isOpen_Ioo.mem_nhds ht)
  have hsh_tendsto_zero_ne : Tendsto (fun h : ℝ ↦ σ * h) (𝓝[>] (0 : ℝ)) (𝓝[≠] (0 : ℝ)) := by
    refine tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩
    · have hcont : ContinuousAt (fun h : ℝ ↦ σ * h) 0 :=
        (continuous_const.mul continuous_id).continuousAt
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with h hh
      exact mul_ne_zero hσ_ne (ne_of_gt hh)
  have ha_diff : DifferentiableAt ℝ a t :=
    (ha_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt one_ne_zero
  have ha_deriv_cont : ContinuousAt (deriv a) t :=
    (ha_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).continuousAt (isOpen_Ioo.mem_nhds ht)
  have hb_cont : ContinuousAt b t :=
    continuousAt_const.sub (ha_deriv_cont.smul continuousAt_const)
  have hz_diff : HasDerivAt z (b t) t := by
    have h1 : HasDerivAt (fun r : ℝ ↦ zStar + (r - tStar) • v) v t := by
      simpa using (((hasDerivAt_id t).sub_const tStar).smul_const v).const_add zStar
    exact h1.sub (ha_diff.hasDerivAt.smul_const pStar)
  have hz_cont : ContinuousAt z t := hz_diff.continuousAt
  obtain ⟨L, t₀, ht₀, hLip⟩ := hg_lip hzt_U
  have ht₀_nhds : t₀ ∈ 𝓝 (z t) := by
    rwa [nhdsWithin_eq_nhds.2 (hU.mem_nhds hzt_U)] at ht₀
  have hzt_t₀ : z t ∈ t₀ := mem_of_mem_nhds ht₀_nhds
  have hzs_t₀ : ∀ᶠ h in 𝓝[>] (0 : ℝ), z (s h) ∈ t₀ :=
    (hz_cont.tendsto.comp hs_tendsto).eventually ht₀_nhds
  have hzw_t₀ : ∀ᶠ h in 𝓝[>] (0 : ℝ), z t + h • w₀ ∈ t₀ := by
    have hcont : ContinuousAt (fun h : ℝ ↦ z t + h • w₀) 0 :=
      (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have htend : Tendsto (fun h : ℝ ↦ z t + h • w₀) (𝓝[>] (0 : ℝ)) (𝓝 (z t)) := by
      simpa using hcont.tendsto.mono_left nhdsWithin_le_nhds
    exact htend.eventually ht₀_nhds
  let E₁ : ℝ → ℝ := fun h ↦ h⁻¹ * ⟪σ • (b (s h) - b t), g (z (s h)) - g (z t)⟫
  let E₂ : ℝ → ℝ := fun h ↦ h⁻¹ * ⟪w₀, g (z (s h)) - g (z t + h • w₀)⟫
  let E : ℝ → ℝ := fun h ↦ E₁ h + E₂ h
  let T₃ : ℝ → ℝ := fun h ↦ h⁻¹ * ⟪w₀, g (z t + h • w₀)⟫
  let F : ℝ → ℝ := fun h ↦ h⁻¹ * ⟪σ • b (s h), g (z (s h)) - g (z t)⟫
  let u_slope : ℝ → ℝ := fun h ↦ (deriv a t - deriv a (s h)) / (σ * h)
  have hE₁_tendsto : Tendsto E₁ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let B₁ : ℝ → ℝ := fun h ↦ (L : ℝ) * ‖b (s h) - b t‖ * ‖(σ * h)⁻¹ • (z (t + σ * h) - z t)‖
    have hB₁_tendsto : Tendsto B₁ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have hb_lim : Tendsto (fun h : ℝ ↦ ‖b (s h) - b t‖) (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using ((hb_cont.tendsto.comp hs_tendsto).sub (tendsto_const_nhds (x := b t))).norm
      have hz_lim : Tendsto (fun h : ℝ ↦ ‖(σ * h)⁻¹ • (z (t + σ * h) - z t)‖)
          (𝓝[>] (0 : ℝ)) (𝓝 ‖b t‖) :=
        (hz_diff.tendsto_slope_zero.comp hsh_tendsto_zero_ne).norm
      have hmul := (tendsto_const_nhds (x := (L : ℝ))).mul hb_lim |>.mul hz_lim
      simpa only [B₁, mul_zero, zero_mul] using hmul
    have hE₁_le : ∀ᶠ h in 𝓝[>] (0 : ℝ), |E₁ h| ≤ B₁ h := by
      filter_upwards [hzs_t₀, self_mem_nhdsWithin] with h hzs hh
      have hh_pos : 0 < h := hh
      have hlip_val : ‖g (z (s h)) - g (z t)‖ ≤ (L : ℝ) * ‖z (s h) - z t‖ := by
        simpa only [dist_eq_norm] using hLip.dist_le_mul (z (s h)) hzs (z t) hzt_t₀
      have hnorm_smul : ‖σ • (b (s h) - b t)‖ = ‖b (s h) - b t‖ := by
        rw [norm_smul, Real.norm_eq_abs, hσ_abs, one_mul]
      have hinv_norm : h⁻¹ * ‖z (s h) - z t‖ = ‖(σ * h)⁻¹ • (z (t + σ * h) - z t)‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_mul, hσ_abs, one_mul, abs_of_pos hh_pos]
      calc |E₁ h| = h⁻¹ * |⟪σ • (b (s h) - b t), g (z (s h)) - g (z t)⟫| := by
            simp [E₁, abs_mul, abs_of_pos (inv_pos.2 hh_pos)]
        _ ≤ h⁻¹ * (‖σ • (b (s h) - b t)‖ * ‖g (z (s h)) - g (z t)‖) := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ h⁻¹ * (‖b (s h) - b t‖ * ((L : ℝ) * ‖z (s h) - z t‖)) := by
            rw [hnorm_smul]; gcongr
        _ = (L : ℝ) * ‖b (s h) - b t‖ * (h⁻¹ * ‖z (s h) - z t‖) := by ring
        _ = B₁ h := by rw [hinv_norm]
    exact (tendsto_zero_iff_abs_tendsto_zero _).2
      (squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hE₁_le hB₁_tendsto)
  have hE₂_tendsto : Tendsto E₂ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    let B₂ : ℝ → ℝ :=
      fun h ↦ ‖w₀‖ * (L : ℝ) * ‖pStar‖ * |(σ * h)⁻¹ * (a (t + σ * h) - a t) - deriv a t|
    have hB₂_tendsto : Tendsto B₂ (𝓝[>] (0 : ℝ)) (𝓝 0) := by
      have ha_lim : Tendsto (fun h : ℝ ↦ (σ * h)⁻¹ * (a (t + σ * h) - a t))
          (𝓝[>] (0 : ℝ)) (𝓝 (deriv a t)) := by
        simpa only [Function.comp_def, smul_eq_mul] using
          ha_diff.hasDerivAt.tendsto_slope_zero.comp hsh_tendsto_zero_ne
      have ha_diff_lim : Tendsto (fun h : ℝ ↦ |(σ * h)⁻¹ * (a (t + σ * h) - a t) - deriv a t|)
          (𝓝[>] (0 : ℝ)) (𝓝 0) := by
        simpa using (ha_lim.sub (tendsto_const_nhds (x := deriv a t))).abs
      simpa only [B₂, mul_zero] using (tendsto_const_nhds (x := ‖w₀‖ * (L : ℝ) * ‖pStar‖)).mul
        ha_diff_lim
    have hE₂_le : ∀ᶠ h in 𝓝[>] (0 : ℝ), |E₂ h| ≤ B₂ h := by
      filter_upwards [hzs_t₀, hzw_t₀, self_mem_nhdsWithin] with h hzs hzw hh
      have hh_pos : 0 < h := hh
      have hlip_val : ‖g (z (s h)) - g (z t + h • w₀)‖ ≤
          (L : ℝ) * ‖z (s h) - (z t + h • w₀)‖ := by
        simpa only [dist_eq_norm] using hLip.dist_le_mul (z (s h)) hzs (z t + h • w₀) hzw
      have hrem_eq : z (s h) - (z t + h • w₀) =
          -(a (t + σ * h) - a t - deriv a t * (σ * h)) • pStar := by
        have hhw : h • w₀ = (σ * h) • b t := by
          simp only [w₀, smul_smul, mul_comm]
        rw [hhw]
        simp only [z, b, s, smul_sub, sub_smul, neg_smul]
        module
      have hinv_rem : h⁻¹ * ‖z (s h) - (z t + h • w₀)‖ =
          ‖pStar‖ * |(σ * h)⁻¹ * (a (t + σ * h) - a t) - deriv a t| := by
        rw [hrem_eq, norm_smul, Real.norm_eq_abs, abs_neg]
        have h1 : h⁻¹ = |(σ * h)⁻¹| := by
          rw [abs_inv, abs_mul, hσ_abs, one_mul, abs_of_pos hh_pos]
        have h2 : |(σ * h)⁻¹| * |a (t + σ * h) - a t - deriv a t * (σ * h)| =
            |(σ * h)⁻¹ * (a (t + σ * h) - a t) - deriv a t| := by
          rw [← abs_mul]
          congr 1
          have hne : σ * h ≠ 0 := mul_ne_zero hσ_ne hh_pos.ne'
          field_simp [hne]
        calc h⁻¹ * (|a (t + σ * h) - a t - deriv a t * (σ * h)| * ‖pStar‖)
            = ‖pStar‖ * (|(σ * h)⁻¹| * |a (t + σ * h) - a t - deriv a t * (σ * h)|) := by
              rw [h1]; ring
          _ = ‖pStar‖ * |(σ * h)⁻¹ * (a (t + σ * h) - a t) - deriv a t| := by rw [h2]
      calc |E₂ h| = h⁻¹ * |⟪w₀, g (z (s h)) - g (z t + h • w₀)⟫| := by
            simp [E₂, abs_mul, abs_of_pos (inv_pos.2 hh_pos)]
        _ ≤ h⁻¹ * (‖w₀‖ * ‖g (z (s h)) - g (z t + h • w₀)‖) := by
            gcongr; exact abs_real_inner_le_norm _ _
        _ ≤ h⁻¹ * (‖w₀‖ * ((L : ℝ) * ‖z (s h) - (z t + h • w₀)‖)) := by
            gcongr
        _ = ‖w₀‖ * (L : ℝ) * (h⁻¹ * ‖z (s h) - (z t + h • w₀)‖) := by ring
        _ = B₂ h := by rw [hinv_rem]; ring
    exact (tendsto_zero_iff_abs_tendsto_zero _).2
      (squeeze_zero' (Eventually.of_forall fun _ ↦ abs_nonneg _) hE₂_le hB₂_tendsto)
  have hE_tendsto : Tendsto E (𝓝[>] (0 : ℝ)) (𝓝 0) := by
    simpa [E] using hE₁_tendsto.add hE₂_tendsto
  have hF_eq : ∀ᶠ h in 𝓝[>] (0 : ℝ), F h = E h + T₃ h := by
    filter_upwards with h
    have hsplit_vec : σ • b (s h) = σ • (b (s h) - b t) + w₀ := by
      simp only [w₀, smul_sub, sub_add_cancel]
    have hsplit_g : g (z (s h)) - g (z t) =
        (g (z (s h)) - g (z t + h • w₀)) + (g (z t + h • w₀) - g (z t)) := by
      abel
    have hw₀_perp' : ⟪w₀, g (z t)⟫ = 0 := by rwa [real_inner_comm]
    have hT₃_sub : ⟪w₀, g (z t + h • w₀) - g (z t)⟫ = ⟪w₀, g (z t + h • w₀)⟫ := by
      rw [inner_sub_right, hw₀_perp', sub_zero]
    simp only [F, E, E₁, E₂, T₃]
    rw [hsplit_vec, inner_add_left]
    conv_lhs =>
      arg 2; arg 2
      rw [hsplit_g, inner_add_right, hT₃_sub]
    ring
  have hu_eq : ∀ᶠ h in 𝓝[>] (0 : ℝ), u_slope h = -C⁻¹ * F h := by
    filter_upwards [hs_mem_Ioo, self_mem_nhdsWithin] with h hmem hh
    have hbs_perp : ⟪b (s h), g (z (s h))⟫ = 0 := hperp (s h) hmem
    have hbt_perp' : ⟪b t, g (z t)⟫ = 0 := by
      rw [real_inner_comm]
      exact hbt_perp
    have hdiff_inner : (deriv a t - deriv a (s h)) * C = -⟪b (s h), g (z (s h)) - g (z t)⟫ := by
      have h1 : (deriv a t - deriv a (s h)) • pStar = b (s h) - b t := by
        simp only [b]
        module
      calc (deriv a t - deriv a (s h)) * C
          = ⟪(deriv a t - deriv a (s h)) • pStar, g (z t)⟫ := by
            rw [inner_smul_left, starRingEnd_apply, star_trivial]
        _ = ⟪b (s h) - b t, g (z t)⟫ := by rw [h1]
        _ = ⟪b (s h), g (z t)⟫ - ⟪b t, g (z t)⟫ := inner_sub_left _ _ _
        _ = -⟪b (s h), g (z (s h)) - g (z t)⟫ := by
            rw [hbt_perp', sub_zero, inner_sub_right, hbs_perp, zero_sub, neg_neg]
    have hne_sh : σ * h ≠ 0 := mul_ne_zero hσ_ne hh.ne'
    have hF_alg : (σ * h)⁻¹ * ⟪b (s h), g (z (s h)) - g (z t)⟫ = F h := by
      simp only [F, mul_inv, hσ_inv, mul_assoc, inner_smul_left, starRingEnd_apply, star_trivial]
      ring
    calc u_slope h
        = C⁻¹ * ((deriv a t - deriv a (s h)) * C / (σ * h)) := by
          simp only [u_slope]; field_simp [hC_pos.ne', hne_sh]
      _ = C⁻¹ * (-((σ * h)⁻¹ * ⟪b (s h), g (z (s h)) - g (z t)⟫)) := by rw [hdiff_inner]; ring
      _ = -C⁻¹ * F h := by rw [hF_alg]; ring
  have hT₃_bdd := isBoundedUnder_tangentialSlope_of_locallyLipschitzOn hU hg_lip hzt_U hw₀_perp
  obtain ⟨M, hM⟩ := hT₃_bdd.1.eventually_le
  obtain ⟨m, hm⟩ := hT₃_bdd.2.eventually_ge
  have hE_bdd : ∀ᶠ h in 𝓝[>] (0 : ℝ), -1 ≤ E h ∧ E h ≤ 1 := by
    have hball := hE_tendsto.eventually (Metric.ball_mem_nhds 0 one_pos)
    refine hball.mono fun h hh ↦ ?_
    rw [Real.dist_eq, sub_zero] at hh
    exact abs_le.1 hh.le
  have hF_ub : ∀ᶠ h in 𝓝[>] (0 : ℝ), F h ≤ M + 1 := by
    filter_upwards [hF_eq, hM, hE_bdd] with h hFeq hMh ⟨_, hE1⟩
    linarith
  have hF_lb : ∀ᶠ h in 𝓝[>] (0 : ℝ), m - 1 ≤ F h := by
    filter_upwards [hF_eq, hm, hE_bdd] with h hFeq hmh ⟨hE0, _⟩
    linarith
  have hu_lb : IsBoundedUnder (· ≥ ·) (𝓝[>] 0) u_slope := by
    refine isBoundedUnder_of_eventually_ge (a := -C⁻¹ * (M + 1)) ?_
    filter_upwards [hu_eq, hF_ub] with h hueq hFub
    rw [hueq]
    have hCinv : 0 ≤ C⁻¹ := inv_nonneg.2 hC_pos.le
    nlinarith
  have hu_ub : IsBoundedUnder (· ≤ ·) (𝓝[>] 0) u_slope := by
    refine isBoundedUnder_of_eventually_le (a := -C⁻¹ * (m - 1)) ?_
    filter_upwards [hu_eq, hF_lb] with h hueq hFlb
    rw [hueq]
    have hCinv : 0 ≤ C⁻¹ := inv_nonneg.2 hC_pos.le
    nlinarith
  refine ⟨?_, hu_ub⟩
  by_contra! hpos
  let η : ℝ := liminf u_slope (𝓝[>] 0) / 2
  have hη_pos : 0 < η := half_pos hpos
  have hev_u_gt : ∀ᶠ h in 𝓝[>] (0 : ℝ), η < u_slope h :=
    eventually_lt_of_lt_liminf (half_lt_self hpos) hu_lb
  let ε : ℝ := (C * η) / 2
  have hε_pos : 0 < ε := half_pos (mul_pos hC_pos hη_pos)
  have hev_E_gt : ∀ᶠ h in 𝓝[>] (0 : ℝ), -ε < E h :=
    hE_tendsto.eventually (isOpen_Ioi.mem_nhds (neg_lt_zero.2 hε_pos))
  have hev_T₃_le : ∀ᶠ h in 𝓝[>] (0 : ℝ), T₃ h ≤ -ε := by
    filter_upwards [hev_u_gt, hu_eq, hF_eq, hev_E_gt] with h hu_gt hueq hFeq hE_gt
    have hF_lt : F h < -(C * η) := by
      have h1 : C * η < C * u_slope h := mul_lt_mul_of_pos_left hu_gt hC_pos
      rw [hueq] at h1
      have h2 : C * (-C⁻¹ * F h) = -F h := by
        rw [← mul_assoc, mul_neg, mul_inv_cancel₀ hC_pos.ne', neg_one_mul]
      linarith
    have h2ε : C * η = 2 * ε := by dsimp [ε]; ring
    linarith
  have hlimsup_le : limsup T₃ (𝓝[>] 0) ≤ -ε :=
    limsup_le_of_le hT₃_bdd.2.isCoboundedUnder_le hev_T₃_le
  have hlimsup_ge : 0 ≤ limsup T₃ (𝓝[>] 0) := hlimsup (z t) hzt_U w₀ hw₀_perp
  linarith

/-- Tangential nonnegative `limsup` bound (`LI4.tex` lines 586-607): along the lifted curve
`z(t) = zStar + (t - tStar) • v - a(t) • pStar` in the level set, the one-sided lower Dini
derivatives of `-deriv a` are nonpositive and bounded above at every
`t ∈ Ioo (tStar - δ) (tStar + δ)`. -/
private lemma liminf_deriv_slope_nonpos {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g)
    (hlimsup : HasNonnegTangentialLimsup U g)
    {zStar v pStar : EuclideanSpace ℝ (Fin n)}
    {tStar δ : ℝ}
    {a : ℝ → ℝ} (ha_cd : ContDiffOn ℝ 1 a (Ioo (tStar - δ) (tStar + δ)))
    (hz_mem_V : ∀ r ∈ Ioo (tStar - δ) (tStar + δ),
      zStar + (r - tStar) • v - a r • pStar ∈ V)
    (hVU : V ⊆ U)
    (hperp : ∀ r ∈ Ioo (tStar - δ) (tStar + δ),
      ⟪v - deriv a r • pStar, g (zStar + (r - tStar) • v - a r • pStar)⟫ = 0)
    (hpStar_pos : ∀ r ∈ Ioo (tStar - δ) (tStar + δ),
      0 < ⟪pStar, g (zStar + (r - tStar) • v - a r • pStar)⟫)
    {t : ℝ} (ht : t ∈ Ioo (tStar - δ) (tStar + δ)) :
    (liminf (fun s : ℝ ↦ (deriv a t - deriv a s) / (s - t)) (𝓝[>] t) ≤ 0 ∧
      IsBoundedUnder (· ≤ ·) (𝓝[>] t) (fun s : ℝ ↦ (deriv a t - deriv a s) / (s - t))) ∧
    (liminf (fun s : ℝ ↦ (deriv a t - deriv a s) / (s - t)) (𝓝[<] t) ≤ 0 ∧
      IsBoundedUnder (· ≤ ·) (𝓝[<] t) (fun s : ℝ ↦ (deriv a t - deriv a s) / (s - t))) := by
  let u_slope : ℝ → ℝ := fun s ↦ (deriv a t - deriv a s) / (s - t)
  have hR := liminf_deriv_slope_nonpos_dir hU hg_lip hlimsup ha_cd hz_mem_V hVU hperp
    hpStar_pos ht (σ := 1) (Or.inl rfl)
  have hL := liminf_deriv_slope_nonpos_dir hU hg_lip hlimsup ha_cd hz_mem_V hVU hperp
    hpStar_pos ht (σ := -1) (Or.inr rfl)
  have hmapR : map (fun h : ℝ ↦ t + (1 : ℝ) * h) (𝓝[>] 0) = 𝓝[>] t := by
    have hfun : (fun h : ℝ ↦ t + (1 : ℝ) * h) = (t + ·) := by funext h; ring
    rw [hfun, Filter.map_add_left_nhdsGT, add_zero]
  have hmapL : map (fun h : ℝ ↦ t + (-1 : ℝ) * h) (𝓝[>] 0) = 𝓝[<] t := by
    have hfun : (fun h : ℝ ↦ t + (-1 : ℝ) * h) = (t - ·) := by funext h; ring
    rw [hfun, Filter.map_subLeft_nhdsGT, sub_zero]
  have hfunR : (fun h : ℝ ↦ (deriv a t - deriv a (t + (1 : ℝ) * h)) / ((1 : ℝ) * h)) =
      u_slope ∘ (fun h : ℝ ↦ t + (1 : ℝ) * h) := by
    funext h
    simp [u_slope]
  have hfunL : (fun h : ℝ ↦ (deriv a t - deriv a (t + (-1 : ℝ) * h)) / ((-1 : ℝ) * h)) =
      u_slope ∘ (fun h : ℝ ↦ t + (-1 : ℝ) * h) := by
    funext h
    simp only [u_slope, Function.comp_apply]
    ring_nf
  rw [hfunR, Filter.liminf_comp, Filter.isBoundedUnder_map_iff.symm, hmapR] at hR
  rw [hfunL, Filter.liminf_comp, Filter.isBoundedUnder_map_iff.symm, hmapL] at hL
  exact ⟨hR, hL⟩

/-- Theorem 3, `(ii) → (iii)`: if `g` satisfies the nonnegative tangential
`limsup` condition on an open set `U`, then every regular solution on a convex domain `V ⊆ U` is
quasiconvex. -/
theorem allRegularSolutionsQuasiconvex_of_hasNonnegTangentialLimsup {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hlimsup : HasNonnegTangentialLimsup U g) :
    AllRegularSolutionsQuasiconvex U g := by
  intro V u hV_conv hu_reg
  rw [quasiconvexOn_iff_le_max]
  refine ⟨hV_conv, fun x hx y hy a₀ b₀ ha₀ hb₀ hab₀ ↦ ?_⟩
  by_contra! hviol
  have ha₀_eq : a₀ = 1 - b₀ := by linarith
  rw [ha₀_eq] at hviol
  have hb₀_pos : 0 < b₀ := by
    refine lt_of_le_of_ne hb₀ fun h0 ↦ ?_
    rw [← h0, sub_zero, one_smul, zero_smul, add_zero] at hviol
    exact not_lt_of_ge (le_max_left (u x) (u y)) hviol
  have hb₀_lt_one : b₀ < 1 := by
    refine lt_of_le_of_ne (by linarith) fun h1 ↦ ?_
    rw [h1, sub_self, zero_smul, one_smul, zero_add] at hviol
    exact not_lt_of_ge (le_max_right (u x) (u y)) hviol
  have hu_norm : IsNormalSolution U g V u := hu_reg.1
  obtain ⟨tStar, htStar, hmax, hstrict⟩ := exists_interior_line_argmax hV_conv
    hu_norm.continuousOn hx hy ⟨hb₀_pos.le, hb₀_lt_one.le⟩ hviol
  let xLine : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • x + t • y
  let zStar : EuclideanSpace ℝ (Fin n) := xLine tStar
  let v : EuclideanSpace ℝ (Fin n) := y - x
  let pStar : EuclideanSpace ℝ (Fin n) := g zStar
  have hzStarV : zStar ∈ V :=
    hV_conv hx hy (sub_nonneg.2 htStar.2.le) htStar.1.le (sub_add_cancel 1 tStar)
  have hzStarU : zStar ∈ U := hu_norm.subset hzStarV
  have hpStar_ne : pStar ≠ 0 := hg0 zStar hzStarU
  have hpStar_self_pos : 0 < ⟪pStar, g zStar⟫ := real_inner_self_pos.2 hpStar_ne
  have hv_perp : ⟪g zStar, v⟫ = 0 :=
    inner_field_segment_eq_zero_of_isMax hg_lip hg0 hu_reg htStar hzStarV hmax
  obtain ⟨δ₁, α, hδ₁, hα0, hα_cd, hα_mem⟩ :=
    exists_levelSet_normal_curve hg0 hu_norm hzStarV v
  obtain ⟨δ₀, hδ₀, hmono₀⟩ := (isRegularSolution_iff.1 hu_reg).2.2 zStar hzStarV
  have hcont_line : Continuous (fun τ : ℝ ↦ zStar + τ • pStar) :=
    continuous_const.add (continuous_id.smul continuous_const)
  have hp_nhds : (fun τ : ℝ ↦ zStar + τ • pStar) ⁻¹' V ∈ 𝓝 (0 : ℝ) :=
    hcont_line.continuousAt.tendsto.eventually (hu_norm.isOpen.mem_nhds (by simpa using hzStarV))
  have hg_cont_p : ContinuousAt (fun τ : ℝ ↦ ⟪g (zStar + τ • pStar), pStar⟫) 0 := by
    have hg_at : ContinuousAt g zStar := hg_lip.continuousOn.continuousAt (hU.mem_nhds hzStarU)
    have hline_at : Tendsto (fun τ : ℝ ↦ zStar + τ • pStar) (𝓝 0) (𝓝 zStar) := by
      have h := hcont_line.continuousAt (x := (0 : ℝ))
      rwa [ContinuousAt, zero_smul, add_zero] at h
    rw [ContinuousAt, zero_smul, add_zero]
    exact (hg_at.tendsto.comp hline_at).inner tendsto_const_nhds
  have hp_inner_nhds : (fun τ : ℝ ↦ ⟪g (zStar + τ • pStar), pStar⟫) ⁻¹' Ioi 0 ∈ 𝓝 (0 : ℝ) :=
    hg_cont_p.preimage_mem_nhds
      (isOpen_Ioi.mem_nhds (by simpa [real_inner_comm] using hpStar_self_pos))
  obtain ⟨r₀, hr₀, hr₀_ball⟩ := Metric.mem_nhds_iff.1 (inter_mem hp_nhds hp_inner_nhds)
  let r_p : ℝ := min (r₀ / 2) (δ₀ / 2)
  have hr_p_pos : 0 < r_p := lt_min (half_pos hr₀) (half_pos hδ₀)
  have hr_p_lt_r₀ : r_p < r₀ := (min_le_left _ _).trans_lt (half_lt_self hr₀)
  have hr_p_lt_δ₀ : r_p < δ₀ := (min_le_right _ _).trans_lt (half_lt_self hδ₀)
  have hIcc_r_p : Icc (-r_p) r_p ⊆ Ioo (-δ₀) δ₀ := fun τ hτ ↦
    ⟨by linarith [hτ.1], by linarith [hτ.2]⟩
  have hIcc_ball : ∀ τ ∈ Icc (-r_p) r_p, τ ∈ Metric.ball (0 : ℝ) r₀ := fun τ hτ ↦ by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt]
    exact ⟨by linarith [hτ.1, hr_p_lt_r₀], by linarith [hτ.2, hr_p_lt_r₀]⟩
  have hp_mem_Icc : ∀ τ ∈ Icc (-r_p) r_p, zStar + τ • pStar ∈ V := fun τ hτ ↦
    (hr₀_ball (hIcc_ball τ hτ)).1
  have hp_inner_Icc : ∀ τ ∈ Icc (-r_p) r_p, ⟪g (zStar + τ • pStar), pStar⟫ ≠ 0 := fun τ hτ ↦
    ne_of_gt (hr₀_ball (hIcc_ball τ hτ)).2
  obtain ⟨W, hW_open, hzStarW, _, hW_prop⟩ :=
    exists_nhds_strictMonoOn_line_of_isNormalSolution hg_lip hu_norm
      (by linarith) ⟨by linarith, by linarith⟩ hp_mem_Icc hp_inner_Icc (hmono₀.mono hIcc_r_p)
  let a : ℝ → ℝ := fun t ↦ -α (t - tStar)
  let z : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ zStar + (t - tStar) • v - a t • pStar
  have ha_tStar : a tStar = 0 := by simp [a, hα0]
  have hz_tStar : z tStar = zStar := by simp [z, ha_tStar]
  have ha_cd_δ₁ : ContDiffOn ℝ 1 a (Ioo (tStar - δ₁) (tStar + δ₁)) := by
    have hshift : ContDiffOn ℝ 1 (fun t : ℝ ↦ t - tStar) (Ioo (tStar - δ₁) (tStar + δ₁)) :=
      (contDiff_id.sub contDiff_const).contDiffOn
    have hmaps : MapsTo (fun t : ℝ ↦ t - tStar) (Ioo (tStar - δ₁) (tStar + δ₁)) (Ioo (-δ₁) δ₁) :=
      fun t ht ↦ ⟨by linarith [ht.1], by linarith [ht.2]⟩
    exact (hα_cd.comp hshift hmaps).neg
  have hz_cont_δ₁ : ContinuousOn z (Ioo (tStar - δ₁) (tStar + δ₁)) :=
    ((continuous_const.add ((continuous_id.sub continuous_const).smul
      continuous_const)).continuousOn.sub (ha_cd_δ₁.continuousOn.smul continuousOn_const))
  have hz_at_tStar : ContinuousAt z tStar :=
    hz_cont_δ₁.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  have ha_at_tStar : ContinuousAt a tStar :=
    ha_cd_δ₁.continuousOn.continuousAt (isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩)
  let Z : Set (EuclideanSpace ℝ (Fin n)) := {w ∈ U | 0 < ⟪pStar, g w⟫}
  have hZ_eq : Z = U ∩ (fun w ↦ ⟪pStar, g w⟫) ⁻¹' Ioi (0 : ℝ) := rfl
  have hZ_open : IsOpen Z := by
    rw [hZ_eq]
    exact ((continuousOn_const (c := pStar)).inner hg_lip.continuousOn).isOpen_inter_preimage
      hU isOpen_Ioi
  have hzStarZ : zStar ∈ Z := ⟨hzStarU, hpStar_self_pos⟩
  have hnhds_z : z ⁻¹' (W ∩ Z) ∈ 𝓝 tStar :=
    hz_at_tStar.tendsto.eventually
      ((hW_open.inter hZ_open).mem_nhds (hz_tStar ▸ ⟨hzStarW, hzStarZ⟩))
  have hnhds_a : a ⁻¹' Ioo (-r_p) r_p ∈ 𝓝 tStar :=
    ha_at_tStar.tendsto.eventually
      (isOpen_Ioo.mem_nhds (ha_tStar ▸ ⟨neg_lt_zero.2 hr_p_pos, hr_p_pos⟩))
  have hnhds_Ioo01 : Ioo (0 : ℝ) 1 ∈ 𝓝 tStar := isOpen_Ioo.mem_nhds htStar
  have hnhds_δ₁ : Ioo (tStar - δ₁) (tStar + δ₁) ∈ 𝓝 tStar :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  obtain ⟨δ, hδ_pos, hδ_ball⟩ := Metric.mem_nhds_iff.1
    (inter_mem hnhds_δ₁ (inter_mem hnhds_Ioo01 (inter_mem hnhds_z hnhds_a)))
  have hIoo_ball : ∀ t ∈ Ioo (tStar - δ) (tStar + δ), t ∈ Metric.ball tStar δ := fun t ht ↦ by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have ha_cd : ContDiffOn ℝ 1 a (Ioo (tStar - δ) (tStar + δ)) :=
    ha_cd_δ₁.mono fun t ht ↦ (hδ_ball (hIoo_ball t ht)).1
  have hz_level : ∀ t ∈ Ioo (tStar - δ) (tStar + δ), z t ∈ {w ∈ V | u w = u zStar} := by
    intro t ht
    have ht_δ₁ : t - tStar ∈ Ioo (-δ₁) δ₁ := by
      have h1 := (hδ_ball (hIoo_ball t ht)).1
      exact ⟨by linarith [h1.1], by linarith [h1.2]⟩
    have hmem := hα_mem (t - tStar) ht_δ₁
    have hzeq : z t = zStar + (t - tStar) • v + α (t - tStar) • pStar := by
      simp [z, a, sub_eq_add_neg, neg_smul]
    rwa [hzeq]
  have hz_mem_V : ∀ t ∈ Ioo (tStar - δ) (tStar + δ), z t ∈ V :=
    fun t ht ↦ (hz_level t ht).1
  have hz_mem_W : ∀ t ∈ Ioo (tStar - δ) (tStar + δ), z t ∈ W :=
    fun t ht ↦ (hδ_ball (hIoo_ball t ht)).2.2.1.1
  have hpStar_pos : ∀ t ∈ Ioo (tStar - δ) (tStar + δ), 0 < ⟪pStar, g (z t)⟫ :=
    fun t ht ↦ (hδ_ball (hIoo_ball t ht)).2.2.1.2.2
  have ha_mem_rp : ∀ t ∈ Ioo (tStar - δ) (tStar + δ), a t ∈ Ioo (-r_p) r_p :=
    fun t ht ↦ (hδ_ball (hIoo_ball t ht)).2.2.2
  have hzt_add_a (t : ℝ) : z t + a t • pStar = xLine t := by
    simp only [z, xLine, zStar, v]
    module
  have ha_neg : ∀ t ∈ Ioo tStar (tStar + δ), a t < 0 := by
    intro t ht
    have ht_Ioo : t ∈ Ioo (tStar - δ) (tStar + δ) := ⟨by linarith [ht.1], ht.2⟩
    have hmono := (hW_prop (z t) (hz_mem_W t ht_Ioo)).2
    have h0_mem : (0 : ℝ) ∈ Icc (-r_p) r_p := ⟨(neg_lt_zero.2 hr_p_pos).le, hr_p_pos.le⟩
    have ha_mem : a t ∈ Icc (-r_p) r_p := Ioo_subset_Icc_self (ha_mem_rp t ht_Ioo)
    have ht_Ioc : t ∈ Ioc tStar 1 := ⟨ht.1, (hδ_ball (hIoo_ball t ht_Ioo)).2.1.2.le⟩
    have hlt : u (z t + a t • pStar) < u (z t + (0 : ℝ) • pStar) := by
      rw [hzt_add_a, zero_smul, add_zero, (hz_level t ht_Ioo).2]
      exact hstrict t ht_Ioc
    exact (hmono.lt_iff_lt ha_mem h0_mem).1 hlt
  have hperp : ∀ t ∈ Ioo (tStar - δ) (tStar + δ), ⟪v - deriv a t • pStar, g (z t)⟫ = 0 := by
    intro t ht
    obtain ⟨ε, hε_pos, hε_ball⟩ := Metric.mem_nhds_iff.1 (isOpen_Ioo.mem_nhds ht)
    let c : ℝ → EuclideanSpace ℝ (Fin n) := fun s ↦ z (t + s)
    have hc_maps : MapsTo c (Ioo (-ε) ε) {w ∈ V | u w = u zStar} := by
      intro s hs
      refine hz_level (t + s) (hε_ball ?_)
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_lt]
      exact hs
    have ha_diff_t : DifferentiableAt ℝ a t :=
      (ha_cd.contDiffAt (isOpen_Ioo.mem_nhds ht)).differentiableAt one_ne_zero
    have hc_diff : HasDerivAt c (v - deriv a t • pStar) 0 := by
      have h1 : HasDerivAt (fun s : ℝ ↦ zStar + (t + s - tStar) • v) v 0 := by
        have ht0 : HasDerivAt (fun s : ℝ ↦ t + s - tStar) 1 0 := by
          simpa using ((hasDerivAt_id (0 : ℝ)).const_add t).sub_const tStar
        simpa using (ht0.smul_const v).const_add zStar
      have ha_shift : HasDerivAt (fun s : ℝ ↦ a (t + s)) (deriv a t) 0 := by
        have hs0 : HasDerivAt (fun s : ℝ ↦ t + s) 1 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_add t
        simpa only [Function.comp_def, mul_one] using
          ha_diff_t.hasDerivAt.comp_of_eq 0 hs0 (add_zero t).symm
      exact h1.sub (ha_shift.smul_const pStar)
    have htan : v - deriv a t • pStar ∈ euclideanTangentSpace {w ∈ V | u w = u zStar} (z t) := by
      have hc0 : c 0 = z t := by simp [c]
      rw [← hc0, ← hc_diff.deriv]
      exact deriv_mem_euclideanTangentSpace hε_pos hc_maps hc_diff.differentiableAt
    rw [real_inner_comm]
    exact hu_norm.2.2.2.2.1 (u zStar) (z t) (hz_level t ht) _ htan
  have hda_tStar : deriv a tStar = 0 := by
    have htStar_Ioo : tStar ∈ Ioo (tStar - δ) (tStar + δ) := ⟨by linarith, by linarith⟩
    have h0 := hperp tStar htStar_Ioo
    have hv_perp' : ⟪v, g zStar⟫ = 0 := by rwa [real_inner_comm]
    rw [hz_tStar, inner_sub_left, inner_smul_left, starRingEnd_apply, star_trivial,
      hv_perp', zero_sub, neg_eq_zero, mul_eq_zero] at h0
    exact h0.resolve_right hpStar_self_pos.ne'
  have hda_nonneg : ∀ t₁ ∈ Ioo tStar (tStar + δ), 0 ≤ deriv a t₁ := by
    intro t₁ ht₁
    have hIcc_sub : Icc tStar t₁ ⊆ Ioo (tStar - δ) (tStar + δ) := fun t ht ↦
      ⟨by linarith [ht.1], by linarith [ht.2, ht₁.2]⟩
    have hda_cont : ContinuousOn (deriv a) (Icc tStar t₁) :=
      (ha_cd.continuousOn_deriv_of_isOpen isOpen_Ioo le_rfl).mono hIcc_sub
    let h : ℝ → ℝ := fun t ↦ deriv a t * (t₁ - tStar) - deriv a t₁ * (t - tStar)
    have hh_cont : ContinuousOn h (Icc tStar t₁) :=
      (hda_cont.mul continuousOn_const).sub
        (continuousOn_const.mul (continuous_id.sub continuous_const).continuousOn)
    have hh_tStar : h tStar = 0 := by simp [h, hda_tStar]
    have hh_t₁ : h t₁ = 0 := by simp [h]
    obtain ⟨tmax, htmax, hmax_h⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.2 ht₁.1.le) hh_cont
    obtain ⟨tmin, htmin, hmin_h⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.2 ht₁.1.le) hh_cont
    have hex_extr : ∃ tPlus ∈ Ioo tStar t₁,
        (∀ t ∈ Icc tStar t₁, h t ≤ h tPlus) ∨ (∀ t ∈ Icc tStar t₁, h tPlus ≤ h t) := by
      by_cases hmax_int : tmax ∈ Ioo tStar t₁
      · exact ⟨tmax, hmax_int, Or.inl hmax_h⟩
      · by_cases hmin_int : tmin ∈ Ioo tStar t₁
        · exact ⟨tmin, hmin_int, Or.inr hmin_h⟩
        · have htmax_val : h tmax = 0 := by
            rcases eq_or_lt_of_le htmax.1 with rfl | hgt
            · exact hh_tStar
            · rcases eq_or_lt_of_le htmax.2 with rfl | hlt
              · exact hh_t₁
              · exact (hmax_int ⟨hgt, hlt⟩).elim
          have htmin_val : h tmin = 0 := by
            rcases eq_or_lt_of_le htmin.1 with rfl | hgt
            · exact hh_tStar
            · rcases eq_or_lt_of_le htmin.2 with rfl | hlt
              · exact hh_t₁
              · exact (hmin_int ⟨hgt, hlt⟩).elim
          let mid : ℝ := (tStar + t₁) / 2
          have hmid_mem : mid ∈ Ioo tStar t₁ := by
            dsimp only [mid]
            exact ⟨by linarith [ht₁.1], by linarith [ht₁.1]⟩
          have hmid_zero : h mid = 0 := le_antisymm
            (htmax_val ▸ hmax_h (Ioo_subset_Icc_self hmid_mem))
            (htmin_val ▸ hmin_h (Ioo_subset_Icc_self hmid_mem))
          exact ⟨mid, hmid_mem, Or.inl fun t ht ↦ by rw [hmid_zero, ← htmax_val]; exact hmax_h ht⟩
    obtain ⟨tPlus, htPlus, h_extr⟩ := hex_extr
    have htPlus_Ioo : tPlus ∈ Ioo (tStar - δ) (tStar + δ) :=
      hIcc_sub (Ioo_subset_Icc_self htPlus)
    have hslope_le := liminf_deriv_slope_nonpos hU hg_lip hlimsup ha_cd hz_mem_V
      hu_norm.subset hperp hpStar_pos htPlus_Ioo
    have h_alg (t : ℝ) (hne : t ≠ tPlus) :
        (h tPlus - h t) / (t - tPlus) =
          (t₁ - tStar) * ((deriv a tPlus - deriv a t) / (t - tPlus)) + deriv a t₁ := by
      have hsub_ne : t - tPlus ≠ 0 := sub_ne_zero.2 hne
      simp only [h]
      field_simp [hsub_ne]
      ring
    have ht₁_pos : 0 < t₁ - tStar := sub_pos.2 ht₁.1
    by_contra! hda_neg
    let ε : ℝ := (-deriv a t₁) / (t₁ - tStar)
    have hε_pos : 0 < ε := div_pos (neg_pos.2 hda_neg) ht₁_pos
    rcases h_extr with h_isMax | h_isMin
    · have hev_Ioo : ∀ᶠ t in 𝓝[>] tPlus, t ∈ Ioo tPlus t₁ :=
        Ioo_mem_nhdsGT htPlus.2
      have hev_ge : ∀ᶠ t in 𝓝[>] tPlus, ε ≤ (deriv a tPlus - deriv a t) / (t - tPlus) := by
        filter_upwards [hev_Ioo] with t ht
        have hnum : 0 ≤ h tPlus - h t :=
          sub_nonneg.2 (h_isMax t ⟨htPlus.1.le.trans ht.1.le, ht.2.le⟩)
        have hden : 0 < t - tPlus := sub_pos.2 ht.1
        have hquot : 0 ≤ (h tPlus - h t) / (t - tPlus) := div_nonneg hnum hden.le
        rw [h_alg t (ne_of_gt ht.1)] at hquot
        exact (div_le_iff₀' ht₁_pos).2 (by linarith)
      have hlim_ge : ε ≤ liminf (fun t : ℝ ↦ (deriv a tPlus - deriv a t) / (t - tPlus))
          (𝓝[>] tPlus) :=
        le_liminf_of_le hslope_le.1.2.isCoboundedUnder_ge hev_ge
      linarith [hslope_le.1.1]
    · have hev_Ioo : ∀ᶠ t in 𝓝[<] tPlus, t ∈ Ioo tStar tPlus :=
        Ioo_mem_nhdsLT htPlus.1
      have hev_ge : ∀ᶠ t in 𝓝[<] tPlus, ε ≤ (deriv a tPlus - deriv a t) / (t - tPlus) := by
        filter_upwards [hev_Ioo] with t ht
        have hnum : h tPlus - h t ≤ 0 :=
          sub_nonpos.2 (h_isMin t ⟨ht.1.le, ht.2.le.trans htPlus.2.le⟩)
        have hden : t - tPlus < 0 := sub_neg.2 ht.2
        have hquot : 0 ≤ (h tPlus - h t) / (t - tPlus) := div_nonneg_of_nonpos hnum hden.le
        rw [h_alg t (ne_of_lt ht.2)] at hquot
        exact (div_le_iff₀' ht₁_pos).2 (by linarith)
      have hlim_ge : ε ≤ liminf (fun t : ℝ ↦ (deriv a tPlus - deriv a t) / (t - tPlus))
          (𝓝[<] tPlus) :=
        le_liminf_of_le hslope_le.2.2.isCoboundedUnder_ge hev_ge
      linarith [hslope_le.2.1]
  let t₁ : ℝ := tStar + δ / 2
  have ht₁_mem : t₁ ∈ Ioo tStar (tStar + δ) := by
    dsimp only [t₁]
    exact ⟨by linarith, by linarith⟩
  have hIcc_sub : Icc tStar t₁ ⊆ Ioo (tStar - δ) (tStar + δ) := fun t ht ↦
    ⟨by linarith [ht.1], by linarith [ht.2, ht₁_mem.2]⟩
  have ha_mono : MonotoneOn a (Icc tStar t₁) := by
    refine monotoneOn_of_deriv_nonneg (convex_Icc tStar t₁) (ha_cd.continuousOn.mono hIcc_sub)
      ((ha_cd.differentiableOn one_ne_zero).mono (interior_subset.trans hIcc_sub)) fun t ht ↦ ?_
    rw [interior_Icc] at ht
    exact hda_nonneg t ⟨ht.1, ht.2.trans ht₁_mem.2⟩
  have ha_le : a tStar ≤ a t₁ :=
    ha_mono (left_mem_Icc.2 ht₁_mem.1.le) (right_mem_Icc.2 ht₁_mem.1.le) ht₁_mem.1.le
  have ha_lt : a t₁ < 0 := ha_neg t₁ ht₁_mem
  linarith [ha_tStar]

/-- Theorem 3: under local existence of normal solutions, local semimonotonicity of
`g`, nonnegative tangential `limsup`, and quasiconvexity of every regular solution on a convex
domain are equivalent. -/
theorem tfae_quasiconvex_criteria_of_forall_exists {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hex : ∀ xStar ∈ U, ∃ V u, IsNormalSolutionAround U g xStar V u) :
    [ HasLocalSemimonotoneField U g,
      HasNonnegTangentialLimsup U g,
      AllRegularSolutionsQuasiconvex U g ].TFAE := by
  tfae_have 1 → 2 := hasNonnegTangentialLimsup_of_hasLocalSemimonotoneField hU hg_lip
  tfae_have 2 → 3 := allRegularSolutionsQuasiconvex_of_hasNonnegTangentialLimsup hU hg_lip hg0
  tfae_have 3 → 1 :=
    hasLocalSemimonotoneField_of_forall_exists_isNormalSolutionAround hg_lip hg0 hex
  tfae_finish

/-- Equivalence between local semimonotonicity and quasiconvexity of all regular solutions on
convex domains, assuming local existence of normal solutions. -/
theorem localSemimonotone_iff_quasiconvex_of_forall_exists {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hex : ∀ xStar ∈ U, ∃ V u, IsNormalSolutionAround U g xStar V u) :
    HasLocalSemimonotoneField U g ↔ AllRegularSolutionsQuasiconvex U g :=
  (tfae_quasiconvex_criteria_of_forall_exists hU hg_lip hg0 hex).out 1 3

/-- Equivalence between nonnegative tangential `limsup` and quasiconvexity of all regular
solutions on convex domains, assuming local existence of normal solutions. -/
theorem nonnegTangentialLimsup_iff_quasiconvex_of_forall_exists {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hex : ∀ xStar ∈ U, ∃ V u, IsNormalSolutionAround U g xStar V u) :
    HasNonnegTangentialLimsup U g ↔ AllRegularSolutionsQuasiconvex U g :=
  (tfae_quasiconvex_criteria_of_forall_exists hU hg_lip hg0 hex).out 2 3

/-- Equivalence between local semimonotonicity and nonnegative tangential `limsup`, assuming local
existence of normal solutions. -/
theorem localSemimonotone_iff_nonnegTangentialLimsup_of_forall_exists {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hex : ∀ xStar ∈ U, ∃ V u, IsNormalSolutionAround U g xStar V u) :
    HasLocalSemimonotoneField U g ↔ HasNonnegTangentialLimsup U g :=
  (tfae_quasiconvex_criteria_of_forall_exists hU hg_lip hg0 hex).out 1 2

end QuasiconvexityCriteria

/-! ### 3. Strict Quasiconvexity Criteria (`Proposition 3) -/

section StrictQuasiconvexityCriteria

/-- Helper for Proposition 3: for a quasiconvex regular solution `u` on an open
convex set `V`, `u y ≤ u z` and `⟪g z, z⟫ < ⟪g z, y⟫` yield a contradiction by stepping along
`-g y`. -/
private lemma not_inner_lt_of_quasiconvex_regularSolution {n : ℕ}
    {U V : Set (EuclideanSpace ℝ (Fin n))} (hV : IsOpen V) (hV_conv : Convex ℝ V)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)} (hg0 : ∀ z ∈ U, g z ≠ 0)
    {u : EuclideanSpace ℝ (Fin n) → ℝ} (hu : IsRegularSolution U g V u)
    (hu_qc : QuasiconvexOn ℝ V u)
    {z y : EuclideanSpace ℝ (Fin n)} (hz : z ∈ V) (hy : y ∈ V)
    (huy : u y ≤ u z) (hlt : ⟪g z, z⟫ < ⟪g z, y⟫) : False := by
  have hcont : Continuous (fun s : ℝ ↦ ⟪g z, y - s • g y⟫) :=
    continuous_const.inner (continuous_const.sub (continuous_id.smul continuous_const))
  have hev_inner : ∀ᶠ s : ℝ in 𝓝 (0 : ℝ), ⟪g z, z⟫ < ⟪g z, y - s • g y⟫ :=
    hcont.continuousAt.tendsto.eventually (isOpen_Ioi.mem_nhds (by simpa using hlt))
  have hev_all : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ),
      (y - s • g y ∈ V ∧ u (y - s • g y) < u y) ∧ ⟪g z, z⟫ < ⟪g z, y - s • g y⟫ :=
    (hu.eventually_lt_sub_smul_field hy).and (hev_inner.filter_mono nhdsWithin_le_nhds)
  obtain ⟨s, ⟨hwV, huw⟩, hzw⟩ := hev_all.exists
  have huz_le : u z ≤ u (y - s • g y) :=
    le_of_inner_ge_of_quasiconvex_regularSolution hV hV_conv hg0 hu hu_qc hz hwV hzw.le
  linarith

/-- Local strict semimonotonicity (`(I)`) implies local semimonotonicity (`(i)`). -/
theorem hasLocalSemimonotoneField_of_hasLocalStrictSemimonotoneField {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hstrict : HasLocalStrictSemimonotoneField U g) :
    HasLocalSemimonotoneField U g := by
  intro xStar hxStar
  obtain ⟨V, hV_open, hxStarV, hV⟩ := hstrict xStar hxStar
  refine ⟨V, hV_open, hxStarV, fun x hx y hy hxy ↦ ?_⟩
  rcases eq_or_ne x y with rfl | hne
  · exact le_rfl
  · exact (hV x hx y hy hne hxy).le

/-- Positive tangential `limsup` (`(II)`) implies nonnegative tangential `limsup` (`(ii)`). -/
theorem hasNonnegTangentialLimsup_of_hasPosTangentialLimsup {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hpos : HasPosTangentialLimsup U g) :
    HasNonnegTangentialLimsup U g := by
  intro x hx v hperp
  by_cases hv : v = 0
  · subst hv
    simp [Filter.limsup_const]
  · exact (hpos x hx v hperp hv).le

/-- Proposition 3, `(I) → (III)`: local strict semimonotonicity implies that
every regular solution on a convex domain is strictly quasiconvex. -/
theorem allRegularSolutionsStrictQuasiconvex_of_hasLocalStrictSemimonotoneField {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hstrict : HasLocalStrictSemimonotoneField U g) :
    AllRegularSolutionsStrictQuasiconvex U g := by
  have hu_qc_all : AllRegularSolutionsQuasiconvex U g :=
    allRegularSolutionsQuasiconvex_of_hasNonnegTangentialLimsup hU hg_lip hg0
      (hasNonnegTangentialLimsup_of_hasLocalSemimonotoneField hU hg_lip
        (hasLocalSemimonotoneField_of_hasLocalStrictSemimonotoneField hstrict))
  intro V u hV_conv hu_reg
  have hu_norm : IsNormalSolution U g V u := hu_reg.1
  have hV_open : IsOpen V := hu_norm.isOpen
  have hVU : V ⊆ U := hu_norm.subset
  have hu_qc : QuasiconvexOn ℝ V u := hu_qc_all V u hV_conv hu_reg
  have hlt_of_inner_ge : ∀ ⦃x y : EuclideanSpace ℝ (Fin n)⦄,
      x ∈ V → y ∈ V → x ≠ y → ⟪g x, x⟫ ≤ ⟪g x, y⟫ → u x < u y := by
    intro x y hx hy hne hinner
    have hle : u x ≤ u y :=
      le_of_inner_ge_of_quasiconvex_regularSolution hV_open hV_conv hg0 hu_reg hu_qc hx hy hinner
    refine lt_of_le_of_ne hle fun heq ↦ ?_
    rcases lt_or_eq_of_le hinner with hlt_in | heq_in
    · exact not_inner_lt_of_quasiconvex_regularSolution hV_open hV_conv hg0 hu_reg hu_qc
        hx hy heq.ge hlt_in
    · obtain ⟨W, hW_open, hxW, hW_strict⟩ := hstrict x (hVU hx)
      have hcont_seg : Continuous (fun t : ℝ ↦ (1 - t) • x + t • y) :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      have hevW : ∀ᶠ t : ℝ in 𝓝 (0 : ℝ), (1 - t) • x + t • y ∈ W :=
        hcont_seg.continuousAt.tendsto.eventually (hW_open.mem_nhds (by simpa using hxW))
      obtain ⟨t, htW, ht01⟩ :=
        ((hevW.filter_mono nhdsWithin_le_nhds).and (Ioo_mem_nhdsGT zero_lt_one)).exists
      let z : EuclideanSpace ℝ (Fin n) := (1 - t) • x + t • y
      have hzV : z ∈ V :=
        hV_conv hx hy (sub_nonneg.2 ht01.2.le) ht01.1.le (sub_add_cancel 1 t)
      have hxz : x ≠ z := fun heqz ↦
        (smul_eq_zero.1 (show t • (y - x) = 0 by
          rw [show t • (y - x) = z - x by simp only [z]; module, ← heqz, sub_self])).elim
          ht01.1.ne' (fun h ↦ hne (sub_eq_zero.1 h).symm)
      have hgx_z : ⟪g x, x⟫ ≤ ⟪g x, z⟫ := by
        have hid : ⟪g x, z⟫ = (1 - t) * ⟪g x, x⟫ + t * ⟪g x, y⟫ := by
          simp only [z, inner_add_right, inner_smul_right]
        rw [hid, ← heq_in]
        linarith
      have hux_le_z : u x ≤ u z :=
        le_of_inner_ge_of_quasiconvex_regularSolution hV_open hV_conv hg0 hu_reg hu_qc hx hzV
          hgx_z
      have huz_le_x : u z ≤ u x := by
        have hq := (quasiconvexOn_iff_le_max.1 hu_qc).2 hx hy (sub_nonneg.2 ht01.2.le)
          ht01.1.le (sub_add_cancel 1 t)
        simpa [z, ← heq] using hq
      have huz_eq : u z = u y := (le_antisymm huz_le_x hux_le_z).trans heq
      have hgz_x : ⟪g z, x⟫ < ⟪g z, z⟫ := hW_strict x hxW z htW hxz hgx_z
      have hgz_z_comb : ⟪g z, z⟫ = (1 - t) * ⟪g z, x⟫ + t * ⟪g z, y⟫ := by
        simp only [z, inner_add_right, inner_smul_right]
      have hgz_y : ⟪g z, z⟫ < ⟪g z, y⟫ := by
        have h1 : (1 - t) * ⟪g z, x⟫ < (1 - t) * ⟪g z, z⟫ :=
          mul_lt_mul_of_pos_left hgz_x (sub_pos.2 ht01.2)
        have h2 : t * ⟪g z, z⟫ < t * ⟪g z, y⟫ := by
          linarith [hgz_z_comb]
        exact lt_of_mul_lt_mul_left h2 ht01.1.le
      exact not_inner_lt_of_quasiconvex_regularSolution hV_open hV_conv hg0 hu_reg hu_qc
        hzV hy huz_eq.ge hgz_y
  rw [strictQuasiconvexOn_iff_Ioo]
  refine ⟨hV_conv, fun x hx y hy hne t ht ↦ ?_⟩
  by_contra! hge
  let z : EuclideanSpace ℝ (Fin n) := (1 - t) • x + t • y
  have hzV : z ∈ V := hV_conv hx hy (sub_nonneg.2 ht.2.le) ht.1.le (sub_add_cancel 1 t)
  have hzx : z ≠ x := fun heqz ↦
    (smul_eq_zero.1 (show t • (y - x) = 0 by
      rw [show t • (y - x) = z - x by simp only [z]; module, heqz, sub_self])).elim
      ht.1.ne' (fun h ↦ hne (sub_eq_zero.1 h).symm)
  have hzy : z ≠ y := fun heqz ↦
    (smul_eq_zero.1 (show (1 - t) • (x - y) = 0 by
      rw [show (1 - t) • (x - y) = z - y by simp only [z]; module, heqz, sub_self])).elim
      (sub_pos.2 ht.2).ne' (fun h ↦ hne (sub_eq_zero.1 h))
  have hgz_x : ⟪g z, x⟫ < ⟪g z, z⟫ := by
    by_contra! hle
    exact not_lt_of_ge ((le_max_left (u x) (u y)).trans hge) (hlt_of_inner_ge hzV hx hzx hle)
  have hgz_y : ⟪g z, y⟫ < ⟪g z, z⟫ := by
    by_contra! hle
    exact not_lt_of_ge ((le_max_right (u x) (u y)).trans hge) (hlt_of_inner_ge hzV hy hzy hle)
  have hcomb : ⟪g z, z⟫ = (1 - t) * ⟪g z, x⟫ + t * ⟪g z, y⟫ := by
    simp only [z, inner_add_right, inner_smul_right]
  have hlt1 : (1 - t) * ⟪g z, x⟫ < (1 - t) * ⟪g z, z⟫ :=
    mul_lt_mul_of_pos_left hgz_x (sub_pos.2 ht.2)
  have hlt2 : t * ⟪g z, y⟫ < t * ⟪g z, z⟫ :=
    mul_lt_mul_of_pos_left hgz_y ht.1
  linarith

/-- Proposition 3, `(III) → (I)`: if local normal solutions exist around every
point of `U` and every regular solution on a convex domain is strictly quasiconvex, then `g` is
locally strict semimonotone on `U`. -/
theorem hasLocalStrictSemimonotoneField_of_forall_exists_isNormalSolutionAround {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hex : ∀ xStar ∈ U, ∃ V u, IsNormalSolutionAround U g xStar V u)
    (hsqc : AllRegularSolutionsStrictQuasiconvex U g) :
    HasLocalStrictSemimonotoneField U g := by
  intro xStar hxStar
  obtain ⟨V, u, hV_open, hV_conv, hxStarV, hu⟩ :=
    exists_convex_isRegularSolutionAround hg_lip hg0 hex hxStar
  have hu_sqc : StrictQuasiconvexOn ℝ V u := hsqc V u hV_conv hu
  refine ⟨V, hV_open, hxStarV, fun x hx y hy hne hxy ↦ ?_⟩
  have hux_lt : u x < u y :=
    lt_of_inner_ge_of_strictQuasiconvex_regularSolution hV_open hg0 hu hu_sqc hx hy hne hxy
  by_contra! hge
  have huy_lt : u y < u x :=
    lt_of_inner_ge_of_strictQuasiconvex_regularSolution hV_open hg0 hu hu_sqc hy hx hne.symm hge
  exact lt_asymm hux_lt huy_lt

/-- Proposition 3, `(II) → (III)`: positive tangential `limsup` implies that
every regular solution on a convex domain is strictly quasiconvex. -/
theorem allRegularSolutionsStrictQuasiconvex_of_hasPosTangentialLimsup {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hpos : HasPosTangentialLimsup U g) :
    AllRegularSolutionsStrictQuasiconvex U g := by
  have hu_qc_all : AllRegularSolutionsQuasiconvex U g :=
    allRegularSolutionsQuasiconvex_of_hasNonnegTangentialLimsup hU hg_lip hg0
      (hasNonnegTangentialLimsup_of_hasPosTangentialLimsup hpos)
  intro V u hV_conv hu_reg
  have hu_norm : IsNormalSolution U g V u := hu_reg.1
  have hV_open : IsOpen V := hu_norm.isOpen
  have hu_qc : QuasiconvexOn ℝ V u := hu_qc_all V u hV_conv hu_reg
  rw [strictQuasiconvexOn_iff_Ioo]
  refine ⟨hV_conv, fun x hx y hy hne t₀ ht₀ ↦ ?_⟩
  by_contra! hge
  let xLine : ℝ → EuclideanSpace ℝ (Fin n) := fun t ↦ (1 - t) • x + t • y
  let z : EuclideanSpace ℝ (Fin n) := xLine t₀
  have hzV : z ∈ V := hV_conv hx hy (sub_nonneg.2 ht₀.2.le) ht₀.1.le (sub_add_cancel 1 t₀)
  have hle_qc : u z ≤ max (u x) (u y) :=
    (quasiconvexOn_iff_le_max.1 hu_qc).2 hx hy (sub_nonneg.2 ht₀.2.le) ht₀.1.le
      (sub_add_cancel 1 t₀)
  have huz_eq_max : u z = max (u x) (u y) := le_antisymm hle_qc hge
  have hgz_comb : ⟪g z, z⟫ = (1 - t₀) * ⟪g z, x⟫ + t₀ * ⟪g z, y⟫ := by
    simp only [z, xLine, inner_add_right, inner_smul_right]
  have hgz_x : ⟪g z, z⟫ ≤ ⟪g z, x⟫ := by
    by_contra! hlt_x
    have hlt_y : ⟪g z, z⟫ < ⟪g z, y⟫ := by
      have h1 : (1 - t₀) * ⟪g z, x⟫ < (1 - t₀) * ⟪g z, z⟫ :=
        mul_lt_mul_of_pos_left hlt_x (sub_pos.2 ht₀.2)
      have h2 : t₀ * ⟪g z, z⟫ < t₀ * ⟪g z, y⟫ := by
        linarith [hgz_comb]
      exact lt_of_mul_lt_mul_left h2 ht₀.1.le
    exact not_inner_lt_of_quasiconvex_regularSolution hV_open hV_conv hg0 hu_reg hu_qc
      hzV hy (huz_eq_max ▸ le_max_right (u x) (u y)) hlt_y
  have hgz_y : ⟪g z, z⟫ ≤ ⟪g z, y⟫ := by
    by_contra! hlt_y
    have hlt_x : ⟪g z, z⟫ < ⟪g z, x⟫ := by
      have h1 : t₀ * ⟪g z, y⟫ < t₀ * ⟪g z, z⟫ :=
        mul_lt_mul_of_pos_left hlt_y ht₀.1
      have h2 : (1 - t₀) * ⟪g z, z⟫ < (1 - t₀) * ⟪g z, x⟫ := by
        linarith [hgz_comb]
      exact lt_of_mul_lt_mul_left h2 (sub_pos.2 ht₀.2).le
    exact not_inner_lt_of_quasiconvex_regularSolution hV_open hV_conv hg0 hu_reg hu_qc
      hzV hx (huz_eq_max ▸ le_max_left (u x) (u y)) hlt_x
  have hline_const : ∀ t ∈ Icc (0 : ℝ) 1, xLine t ∈ V ∧ u (xLine t) = u z := by
    intro t ht
    have htV : xLine t ∈ V :=
      hV_conv hx hy (sub_nonneg.2 ht.2) ht.1 (sub_add_cancel 1 t)
    have hge_inner : ⟪g z, z⟫ ≤ ⟪g z, xLine t⟫ := by
      have h1 : ⟪g z, xLine t⟫ = (1 - t) * ⟪g z, x⟫ + t * ⟪g z, y⟫ := by
        simp only [xLine, inner_add_right, inner_smul_right]
      rw [h1]
      have ha : (1 - t) * ⟪g z, z⟫ ≤ (1 - t) * ⟪g z, x⟫ :=
        mul_le_mul_of_nonneg_left hgz_x (sub_nonneg.2 ht.2)
      have hb : t * ⟪g z, z⟫ ≤ t * ⟪g z, y⟫ :=
        mul_le_mul_of_nonneg_left hgz_y ht.1
      linarith
    have hle_u : u z ≤ u (xLine t) :=
      le_of_inner_ge_of_quasiconvex_regularSolution hV_open hV_conv hg0 hu_reg hu_qc hzV htV
        hge_inner
    have hge_u : u (xLine t) ≤ u z := by
      rw [huz_eq_max]
      exact (quasiconvexOn_iff_le_max.1 hu_qc).2 hx hy (sub_nonneg.2 ht.2) ht.1
        (sub_add_cancel 1 t)
    exact ⟨htV, le_antisymm hge_u hle_u⟩
  let v : EuclideanSpace ℝ (Fin n) := y - x
  have hv_ne : v ≠ 0 := sub_ne_zero.2 hne.symm
  let ε : ℝ := min t₀ (1 - t₀)
  have hε_pos : 0 < ε := lt_min ht₀.1 (sub_pos.2 ht₀.2)
  have hshift (s : ℝ) : z + s • v = xLine (t₀ + s) := by
    simp only [z, xLine, v]
    module
  have hperp_seg : ∀ s ∈ Ioo (-ε) ε, ⟪g (z + s • v), v⟫ = 0 := by
    intro s hs
    have hs_Icc : t₀ + s ∈ Icc (0 : ℝ) 1 := by
      have h1 : -t₀ < s := (neg_le_neg (min_le_left t₀ (1 - t₀))).trans_lt hs.1
      have h2 : s < 1 - t₀ := hs.2.trans_le (min_le_right t₀ (1 - t₀))
      constructor <;> linarith
    have hz_s : z + s • v ∈ {w ∈ V | u w = u z} := by
      rw [hshift s]
      exact hline_const (t₀ + s) hs_Icc
    let η : ℝ := (ε - |s|) / 2
    have hη_pos : 0 < η := half_pos (sub_pos.2 (abs_lt.2 hs))
    let c : ℝ → EuclideanSpace ℝ (Fin n) := fun h ↦ z + (s + h) • v
    have hc_maps : MapsTo c (Ioo (-η) η) {w ∈ V | u w = u z} := by
      intro h hh
      have hsum : s + h ∈ Ioo (-ε) ε := by
        have hlt : |s + h| < ε := calc
          |s + h| ≤ |s| + |h| := abs_add_le s h
          _ < |s| + η := by gcongr; exact abs_lt.2 hh
          _ = (ε + |s|) / 2 := by dsimp [η]; ring
          _ < ε := by linarith [abs_lt.2 hs]
        exact abs_lt.1 hlt
      have hsum_Icc : t₀ + (s + h) ∈ Icc (0 : ℝ) 1 := by
        have h1 : -t₀ < s + h := (neg_le_neg (min_le_left t₀ (1 - t₀))).trans_lt hsum.1
        have h2 : s + h < 1 - t₀ := hsum.2.trans_le (min_le_right t₀ (1 - t₀))
        constructor <;> linarith
      rw [show c h = xLine (t₀ + (s + h)) by simpa [c] using hshift (s + h)]
      exact hline_const (t₀ + (s + h)) hsum_Icc
    have hc_deriv : HasDerivAt c v 0 := by
      have h1 : HasDerivAt (fun h : ℝ ↦ s + h) 1 0 := by
        simpa using (hasDerivAt_id (0 : ℝ)).const_add s
      simpa [c] using (h1.smul_const v).const_add z
    have htan : v ∈ euclideanTangentSpace {w ∈ V | u w = u z} (z + s • v) := by
      have hc0 : c 0 = z + s • v := by simp [c]
      rw [← hc0, ← hc_deriv.deriv]
      exact deriv_mem_euclideanTangentSpace hη_pos hc_maps hc_deriv.differentiableAt
    exact hu_norm.2.2.2.2.1 (u z) (z + s • v) hz_s v htan
  have hperp_z : ⟪g z, v⟫ = 0 := by
    simpa using hperp_seg 0 ⟨neg_lt_zero.2 hε_pos, hε_pos⟩
  have hslope_zero : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), s⁻¹ * ⟪v, g (z + s • v)⟫ = 0 := by
    filter_upwards [Ioo_mem_nhdsGT hε_pos] with s hs
    have h0 := hperp_seg s ⟨(neg_lt_zero.2 hε_pos).trans hs.1, hs.2⟩
    rw [real_inner_comm] at h0
    simp [h0]
  have hlimsup_eq : limsup (fun s : ℝ ↦ s⁻¹ * ⟪v, g (z + s • v)⟫) (𝓝[>] 0) = 0 := by
    rw [Filter.limsup_congr hslope_zero, Filter.limsup_const]
  have hlimsup_pos := hpos z (hu_norm.subset hzV) v hperp_z hv_ne
  linarith

/-- Proposition 3, `(II) → (I)`: positive tangential `limsup` implies local
strict semimonotonicity when local normal solutions exist around every point of `U`. -/
theorem hasLocalStrictSemimonotoneField_of_hasPosTangentialLimsup_of_forall_exists {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hex : ∀ xStar ∈ U, ∃ V u, IsNormalSolutionAround U g xStar V u)
    (hpos : HasPosTangentialLimsup U g) :
    HasLocalStrictSemimonotoneField U g :=
  hasLocalStrictSemimonotoneField_of_forall_exists_isNormalSolutionAround hg_lip hg0 hex
    (allRegularSolutionsStrictQuasiconvex_of_hasPosTangentialLimsup hU hg_lip hg0 hpos)

/-- Proposition 3: under local existence of normal solutions, local strict
semimonotonicity of `g` is equivalent to strict quasiconvexity of every regular solution on a
convex domain. -/
theorem tfae_strictQuasiconvex_criteria_of_forall_exists {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hex : ∀ xStar ∈ U, ∃ V u, IsNormalSolutionAround U g xStar V u) :
    [ HasLocalStrictSemimonotoneField U g,
      AllRegularSolutionsStrictQuasiconvex U g ].TFAE := by
  tfae_have 1 → 2 := allRegularSolutionsStrictQuasiconvex_of_hasLocalStrictSemimonotoneField
    hU hg_lip hg0
  tfae_have 2 → 1 := hasLocalStrictSemimonotoneField_of_forall_exists_isNormalSolutionAround
    hg_lip hg0 hex
  tfae_finish

/-- Equivalence between local strict semimonotonicity and strict quasiconvexity of all regular
solutions on convex domains, assuming local existence of normal solutions. -/
theorem localStrictSemimonotone_iff_strictQuasiconvex_of_forall_exists {n : ℕ}
    {U : Set (EuclideanSpace ℝ (Fin n))} (hU : IsOpen U)
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hg_lip : LocallyLipschitzOn U g) (hg0 : ∀ x ∈ U, g x ≠ 0)
    (hex : ∀ xStar ∈ U, ∃ V u, IsNormalSolutionAround U g xStar V u) :
    HasLocalStrictSemimonotoneField U g ↔ AllRegularSolutionsStrictQuasiconvex U g :=
  (tfae_strictQuasiconvex_criteria_of_forall_exists hU hg_lip hg0 hex).out 1 2

end StrictQuasiconvexityCriteria

end TotalDiffEq

end Papers.arxiv_2512_24218
