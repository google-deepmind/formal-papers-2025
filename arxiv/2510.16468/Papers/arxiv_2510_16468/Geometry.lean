module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. A. Vyguzov, F. S. Stonyakin,
   "Frank-Wolfe Algorithms for (L0, L1)-smooth functions", arXiv:2510.16468 (v5),
   https://arxiv.org/abs/2510.16468, DOI: https://doi.org/10.23952/jnva.10.2026.3.05. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.ConditionalGradient
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Function

import TauCeti.Analysis.Convex.Extrema

/-!
# Domain Geometry, Frank–Wolfe Gap Inequalities, and Interior Scaling

Geometric prerequisites for Frank–Wolfe optimization on compact convex sets in real inner product
and Hilbert spaces, formalized from A. A. Vyguzov and F. S. Stonyakin, *Frank-Wolfe Algorithms for
$(L_0, L_1)$-smooth functions* (`arXiv:2510.16468v5`, compiled source
`FW_L0,L1.tex`).

## Main declarations

- `Papers.arxiv_2510_16468.exists_diam_mem_of_isCompact`,
  `Papers.arxiv_2510_16468.norm_sub_le_diam_of_isCompact`: diameter attainment and pairwise norm
  bound `‖x - y‖ ≤ Metric.diam Q` on compact sets.
- `Papers.arxiv_2510_16468.frankWolfeGapGrad`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_def`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_eq_sSup`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_singleton`,
  `Papers.arxiv_2510_16468.bddAbove_frankWolfeGapGrad_of_isBounded`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_nonneg`,
  `Papers.arxiv_2510_16468.le_frankWolfeGapGrad`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_le_iff`,
  `Papers.arxiv_2510_16468.exists_isLMO_of_isCompact`,
  `Papers.arxiv_2510_16468.exists_mem_eq_frankWolfeGapGrad_of_isCompact`,
  `Papers.arxiv_2510_16468.bddAbove_frankWolfeGapGrad_of_isLMO`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_eq_neg_inner_of_isLMO`: gradient-based Frank–Wolfe
  duality gap over `TauCeti.frankWolfeGap` and linear minimization oracle (LMO) representation.
- `Papers.arxiv_2510_16468.frankWolfeGapGrad_ge_inner`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_ge_sub`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_ge_sub_of_convexOn_univ`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_chain_of_isMinOn`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_strict_chain_of_lt`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_pos_of_lt`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_eq_zero_iff_isMinOn`: fundamental gap-suboptimality
  chain `0 ≤ f x - f xStar ≤ ⟪gradient f x, x - xStar⟫_ℝ ≤ frankWolfeGapGrad Q f x` (with
  strict positivity when `f xStar < f x`).
- `Papers.arxiv_2510_16468.mul_norm_gradient_le_neg_inner_of_closedBall_subset`,
  `Papers.arxiv_2510_16468.mul_norm_gradient_le_neg_inner_of_ball_subset`,
  `Papers.arxiv_2510_16468.mul_norm_gradient_le_neg_inner_of_ball_subset_of_isMinOn`,
  `Papers.arxiv_2510_16468.mul_norm_gradient_le_neg_inner_of_closedBall_subset_of_isMinOn`,
  `Papers.arxiv_2510_16468.mul_norm_gradient_le_neg_inner_of_ball_subset_of_convexOn_univ`,
  `Papers.arxiv_2510_16468.mul_norm_gradient_le_frankWolfeGapGrad_of_ball_subset`: scaling
  condition when the minimizer lies in the interior of the feasible set
  (`Metric.ball xStar r ⊆ Q`).

## Source correspondence

Read against `FW_L0,L1.tex` (`arXiv:2510.16468v5`):

- Section 2, Definition 2 and Eq. (8) (`FW_L0,L1.tex`, lines 178–189):
  `Papers.arxiv_2510_16468.frankWolfeGapGrad`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_def`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_eq_sSup`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_singleton`,
  `Papers.arxiv_2510_16468.bddAbove_frankWolfeGapGrad_of_isBounded`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_nonneg`,
  `Papers.arxiv_2510_16468.le_frankWolfeGapGrad`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_le_iff`,
  `Papers.arxiv_2510_16468.exists_isLMO_of_isCompact`,
  `Papers.arxiv_2510_16468.exists_mem_eq_frankWolfeGapGrad_of_isCompact`,
  `Papers.arxiv_2510_16468.bddAbove_frankWolfeGapGrad_of_isLMO`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_eq_neg_inner_of_isLMO`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_ge_inner`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_ge_sub`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_ge_sub_of_convexOn_univ`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_chain_of_isMinOn`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_strict_chain_of_lt`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_pos_of_lt`,
  `Papers.arxiv_2510_16468.frankWolfeGapGrad_eq_zero_iff_isMinOn`,
  `Papers.arxiv_2510_16468.exists_diam_mem_of_isCompact`,
  `Papers.arxiv_2510_16468.norm_sub_le_diam_of_isCompact`.
- Section 3.2, Proposition 2 (`FW_L0,L1.tex`, lines 431–442):
  `Papers.arxiv_2510_16468.mul_norm_gradient_le_neg_inner_of_closedBall_subset`,
  `Papers.arxiv_2510_16468.mul_norm_gradient_le_neg_inner_of_ball_subset`,
  `Papers.arxiv_2510_16468.mul_norm_gradient_le_neg_inner_of_ball_subset_of_isMinOn`,
  `Papers.arxiv_2510_16468.mul_norm_gradient_le_neg_inner_of_closedBall_subset_of_isMinOn`,
  `Papers.arxiv_2510_16468.mul_norm_gradient_le_neg_inner_of_ball_subset_of_convexOn_univ`,
  `Papers.arxiv_2510_16468.mul_norm_gradient_le_frankWolfeGapGrad_of_ball_subset`.

Note: In Eq. (8), strict positivity `0 < f x - f xStar` holds whenever `x` is not a
minimizer (`f xStar < f x`), while `0 ≤ f x - f xStar` holds for all `x ∈ Q`; both forms are
formalized explicitly.
-/

public section

namespace Papers.arxiv_2510_16468

open Filter Metric Set Topology
open scoped InnerProductSpace

/-! ### Compactness and diameter bounds -/

section CompactHelpers

/-- Every nonempty compact set in a seminormed group contains a pair of points attaining its
metric diameter `Metric.diam Q`. -/
theorem exists_diam_mem_of_isCompact {E : Type*} [SeminormedAddCommGroup E]
    {Q : Set E} (hcomp : IsCompact Q) (hne : Q.Nonempty) :
    ∃ x ∈ Q, ∃ y ∈ Q, ‖x - y‖ = Metric.diam Q := by
  have hcont : ContinuousOn (fun p : E × E ↦ ‖p.1 - p.2‖) (Q ×ˢ Q) :=
    (continuous_fst.sub continuous_snd).norm.continuousOn
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hmax⟩ := (hcomp.prod hcomp).exists_isMaxOn (hne.prod hne) hcont
  refine ⟨x, hx, y, hy, le_antisymm ?_ ?_⟩
  · rw [← dist_eq_norm]
    exact Metric.dist_le_diam_of_mem hcomp.isBounded hx hy
  · refine Metric.diam_le_of_forall_dist_le (norm_nonneg _) fun a ha b hb ↦ ?_
    rw [dist_eq_norm]
    exact isMaxOn_iff.1 hmax ⟨a, b⟩ ⟨ha, hb⟩

/-- For any two points `x, y` in a compact set `Q`, `‖x - y‖ ≤ Metric.diam Q`. -/
theorem norm_sub_le_diam_of_isCompact {E : Type*} [SeminormedAddCommGroup E]
    {Q : Set E} (hcomp : IsCompact Q) {x y : E} (hx : x ∈ Q) (hy : y ∈ Q) :
    ‖x - y‖ ≤ Metric.diam Q := by
  rw [← dist_eq_norm]
  exact Metric.dist_le_diam_of_mem hcomp.isBounded hx hy

end CompactHelpers

/-! ### Gradient-based Frank–Wolfe duality gap and suboptimality bounds -/

section FrankWolfeGapGrad

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- On a nonempty compact set in a real inner product space, every linear functional
`z ↦ ⟪ψ, z⟫_ℝ` attains its minimum on `Q`. -/
theorem exists_isLMO_of_isCompact {Q : Set E} (hcomp : IsCompact Q) (hne : Q.Nonempty) (ψ : E) :
    ∃ s ∈ Q, ∀ z ∈ Q, ⟪ψ, s⟫_ℝ ≤ ⟪ψ, z⟫_ℝ := by
  have hcont : ContinuousOn (fun z : E ↦ ⟪ψ, z⟫_ℝ) Q :=
    (continuous_const.inner continuous_id).continuousOn
  obtain ⟨s, hs, hmin⟩ := hcomp.exists_isMinOn hne hcont
  exact ⟨s, hs, fun z hz ↦ isMinOn_iff.1 hmin z hz⟩

end FrankWolfeGapGrad

section FrankWolfeGapHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Gradient-based Frank–Wolfe duality gap `G(x) = sup_{s ∈ Q} -⟪gradient f x, s - x⟫_ℝ` on a
real Hilbert space, wrapping `TauCeti.frankWolfeGap`. -/
noncomputable def frankWolfeGapGrad (Q : Set E) (f : E → ℝ) (x : E) : ℝ :=
  TauCeti.frankWolfeGap Q (fun z ↦ (innerSL ℝ (gradient f z)).toLinearMap) x

/-- Defining formula of `frankWolfeGapGrad` in terms of `TauCeti.frankWolfeGap`. -/
theorem frankWolfeGapGrad_def (Q : Set E) (f : E → ℝ) (x : E) :
    frankWolfeGapGrad Q f x =
      TauCeti.frankWolfeGap Q (fun z ↦ (innerSL ℝ (gradient f z)).toLinearMap) x := by rfl

private lemma frankWolfeGapGrad_image_eq (Q : Set E) (f : E → ℝ) (x : E) :
    ((fun s ↦ (innerSL ℝ (gradient f x)).toLinearMap (x - s)) '' Q) =
      ((fun s ↦ -⟪gradient f x, s - x⟫_ℝ) '' Q) := by
  congr 1
  ext s
  simp [inner_sub_right]

/-- Explicit `sSup` formula for `frankWolfeGapGrad`. -/
theorem frankWolfeGapGrad_eq_sSup (Q : Set E) (f : E → ℝ) (x : E) :
    frankWolfeGapGrad Q f x = sSup ((fun s ↦ -⟪gradient f x, s - x⟫_ℝ) '' Q) := by
  rw [frankWolfeGapGrad_def, TauCeti.frankWolfeGap_def, frankWolfeGapGrad_image_eq]

/-- On a singleton `{x}`, `frankWolfeGapGrad` vanishes at `x`. -/
@[simp, grind =]
theorem frankWolfeGapGrad_singleton (f : E → ℝ) (x : E) :
    frankWolfeGapGrad {x} f x = 0 := by
  rw [frankWolfeGapGrad_def]
  exact TauCeti.frankWolfeGap_singleton _ x

/-- On any metric-bounded set `Q`, the linearization image defining `frankWolfeGapGrad` is bounded
above. -/
theorem bddAbove_frankWolfeGapGrad_of_isBounded {Q : Set E} (hQ : Bornology.IsBounded Q)
    (f : E → ℝ) (x : E) :
    BddAbove ((fun s ↦ -⟪gradient f x, s - x⟫_ℝ) '' Q) := by
  rw [← frankWolfeGapGrad_image_eq]
  exact TauCeti.bddAbove_frankWolfe_image_of_isBounded_clm hQ (innerSL ℝ (gradient f x)) x

/-- Any feasible vertex `s ∈ Q` yields the lower bound `-⟪gradient f x, s - x⟫_ℝ ≤ G(x)` once the
linearization image is bounded above. -/
theorem le_frankWolfeGapGrad {Q : Set E} {f : E → ℝ} {x s : E}
    (hbdd : BddAbove ((fun z ↦ -⟪gradient f x, z - x⟫_ℝ) '' Q)) (hs : s ∈ Q) :
    -⟪gradient f x, s - x⟫_ℝ ≤ frankWolfeGapGrad Q f x := by
  rw [← frankWolfeGapGrad_image_eq] at hbdd
  have hle := TauCeti.le_frankWolfeGap
    (df := fun z ↦ (innerSL ℝ (gradient f z)).toLinearMap) hbdd hs
  rw [frankWolfeGapGrad_def]
  simpa [inner_sub_right] using hle

/-- Upper-bound characterization of `frankWolfeGapGrad` on a nonempty set with bounded-above
linearization image. -/
theorem frankWolfeGapGrad_le_iff {Q : Set E} {f : E → ℝ} {x : E} {c : ℝ}
    (hne : Q.Nonempty) (hbdd : BddAbove ((fun z ↦ -⟪gradient f x, z - x⟫_ℝ) '' Q)) :
    frankWolfeGapGrad Q f x ≤ c ↔ ∀ s ∈ Q, -⟪gradient f x, s - x⟫_ℝ ≤ c := by
  rw [← frankWolfeGapGrad_image_eq] at hbdd
  rw [frankWolfeGapGrad_def, TauCeti.frankWolfeGap_le_iff hne hbdd]
  refine forall₂_congr fun s _ ↦ ?_
  simp [inner_sub_right]

/-- At any feasible point `x ∈ Q` with bounded-above linearization image, `frankWolfeGapGrad` is
nonnegative. -/
theorem frankWolfeGapGrad_nonneg {Q : Set E} {f : E → ℝ} {x : E}
    (hx : x ∈ Q) (hbdd : BddAbove ((fun z ↦ -⟪gradient f x, z - x⟫_ℝ) '' Q)) :
    0 ≤ frankWolfeGapGrad Q f x := by
  rw [← frankWolfeGapGrad_image_eq] at hbdd
  rw [frankWolfeGapGrad_def]
  exact TauCeti.frankWolfeGap_nonneg hx hbdd

/-- On a nonempty compact set `Q`, `frankWolfeGapGrad` is attained at some vertex `s ∈ Q`. -/
theorem exists_mem_eq_frankWolfeGapGrad_of_isCompact {Q : Set E}
    (hcomp : IsCompact Q) (hne : Q.Nonempty) (f : E → ℝ) (x : E) :
    ∃ s ∈ Q, -⟪gradient f x, s - x⟫_ℝ = frankWolfeGapGrad Q f x := by
  obtain ⟨s, hs, heq⟩ := TauCeti.exists_mem_eq_frankWolfeGap_of_isCompact_clm
    hcomp hne (fun z ↦ innerSL ℝ (gradient f z)) x
  refine ⟨s, hs, ?_⟩
  rw [frankWolfeGapGrad_def]
  simpa [inner_sub_right] using heq

/-- If `s` minimizes `⟪gradient f x, z⟫_ℝ` over `z ∈ Q`, then the linearization image defining
`frankWolfeGapGrad` is bounded above. -/
theorem bddAbove_frankWolfeGapGrad_of_isLMO {Q : Set E} {f : E → ℝ} {x s : E}
    (hlmo : ∀ z ∈ Q, ⟪gradient f x, s⟫_ℝ ≤ ⟪gradient f x, z⟫_ℝ) :
    BddAbove ((fun z ↦ -⟪gradient f x, z - x⟫_ℝ) '' Q) := by
  refine ⟨-⟪gradient f x, s - x⟫_ℝ, ?_⟩
  rintro _ ⟨z, hz, rfl⟩
  have hmin := hlmo z hz
  dsimp only
  rw [inner_sub_right, inner_sub_right]
  linarith

/-- If `s ∈ Q` minimizes `⟪gradient f x, z⟫_ℝ` over `z ∈ Q`, then
`frankWolfeGapGrad Q f x = -⟪gradient f x, s - x⟫_ℝ`. -/
theorem frankWolfeGapGrad_eq_neg_inner_of_isLMO {Q : Set E} {f : E → ℝ} {x s : E}
    (hs : s ∈ Q) (hlmo : ∀ z ∈ Q, ⟪gradient f x, s⟫_ℝ ≤ ⟪gradient f x, z⟫_ℝ) :
    frankWolfeGapGrad Q f x = -⟪gradient f x, s - x⟫_ℝ := by
  have hle : ∀ z ∈ Q, -⟪gradient f x, z - x⟫_ℝ ≤ -⟪gradient f x, s - x⟫_ℝ := fun z hz ↦ by
    have hmin := hlmo z hz
    rw [inner_sub_right, inner_sub_right]
    linarith
  have hbdd := bddAbove_frankWolfeGapGrad_of_isLMO hlmo
  exact le_antisymm ((frankWolfeGapGrad_le_iff ⟨s, hs⟩ hbdd).2 hle)
    (le_frankWolfeGapGrad hbdd hs)

/-- For any `xStar ∈ Q` with bounded-above linearization image,
`⟪gradient f x, x - xStar⟫_ℝ ≤ frankWolfeGapGrad Q f x`. -/
theorem frankWolfeGapGrad_ge_inner {Q : Set E} {f : E → ℝ} {x xStar : E}
    (hbdd : BddAbove ((fun z ↦ -⟪gradient f x, z - x⟫_ℝ) '' Q)) (hxStar : xStar ∈ Q) :
    ⟪gradient f x, x - xStar⟫_ℝ ≤ frankWolfeGapGrad Q f x := by
  have h := le_frankWolfeGapGrad hbdd hxStar
  rwa [← inner_neg_right, neg_sub] at h

private lemma sub_le_inner_gradient_of_convexOn {Q : Set E} {f : E → ℝ} {x y : E}
    (hf : ConvexOn ℝ Q f) (hdiff : DifferentiableAt ℝ f x) (hx : x ∈ Q) (hy : y ∈ Q) :
    f x - f y ≤ ⟪gradient f x, x - y⟫_ℝ := by
  have hgrad : HasFDerivWithinAt f (innerSL ℝ (gradient f x)) Q x := by
    have hg := hdiff.hasGradientAt.hasFDerivAt
    have hto : InnerProductSpace.toDual ℝ E (gradient f x) = innerSL ℝ (gradient f x) := by
      ext w
      simp
    rw [hto] at hg
    exact hg.hasFDerivWithinAt
  have hloc : IsLocalMinOn (fun z ↦ f z - f z) Q x :=
    IsMinOn.isLocalMinOn (isMinOn_iff.2 fun _ _ ↦ by simp)
  have hsupp := hf.add_le_of_isLocalMinOn_sub hx hgrad hloc y hy
  simp only [innerSL_apply_apply] at hsupp
  rw [inner_sub_right] at hsupp ⊢
  linarith

/-- For a convex function `f` on `Q` differentiable at `x ∈ Q` and any `xStar ∈ Q`,
`f x - f xStar ≤ frankWolfeGapGrad Q f x`. -/
theorem frankWolfeGapGrad_ge_sub {Q : Set E} {f : E → ℝ} {x xStar : E}
    (hf : ConvexOn ℝ Q f) (hdiff : DifferentiableAt ℝ f x) (hx : x ∈ Q) (hxStar : xStar ∈ Q)
    (hbdd : BddAbove ((fun z ↦ -⟪gradient f x, z - x⟫_ℝ) '' Q)) :
    f x - f xStar ≤ frankWolfeGapGrad Q f x :=
  (sub_le_inner_gradient_of_convexOn hf hdiff hx hxStar).trans
    (frankWolfeGapGrad_ge_inner hbdd hxStar)

/-- Variant of `frankWolfeGapGrad_ge_sub` when `f` is convex on `Set.univ`, requiring no
convexity assumption on `Q`. -/
theorem frankWolfeGapGrad_ge_sub_of_convexOn_univ {Q : Set E} {f : E → ℝ} {x xStar : E}
    (hf : ConvexOn ℝ univ f) (hdiff : DifferentiableAt ℝ f x) (hxStar : xStar ∈ Q)
    (hbdd : BddAbove ((fun z ↦ -⟪gradient f x, z - x⟫_ℝ) '' Q)) :
    f x - f xStar ≤ frankWolfeGapGrad Q f x :=
  (sub_le_inner_gradient_of_convexOn hf hdiff (mem_univ x) (mem_univ xStar)).trans
    (frankWolfeGapGrad_ge_inner hbdd hxStar)

/-- Full Frank–Wolfe gap inequality chain at any minimizer `xStar ∈ Q`:
`0 ≤ f x - f xStar ≤ ⟪gradient f x, x - xStar⟫_ℝ ≤ frankWolfeGapGrad Q f x`. -/
theorem frankWolfeGapGrad_chain_of_isMinOn {Q : Set E} {f : E → ℝ} {x xStar : E}
    (hf : ConvexOn ℝ Q f) (hdiff : DifferentiableAt ℝ f x) (hx : x ∈ Q) (hxStar : xStar ∈ Q)
    (hmin : IsMinOn f Q xStar)
    (hbdd : BddAbove ((fun z ↦ -⟪gradient f x, z - x⟫_ℝ) '' Q)) :
    0 ≤ f x - f xStar ∧
      f x - f xStar ≤ ⟪gradient f x, x - xStar⟫_ℝ ∧
      ⟪gradient f x, x - xStar⟫_ℝ ≤ frankWolfeGapGrad Q f x :=
  ⟨sub_nonneg.2 (hmin hx),
    sub_le_inner_gradient_of_convexOn hf hdiff hx hxStar,
    frankWolfeGapGrad_ge_inner hbdd hxStar⟩

/-- Strict Frank–Wolfe gap inequality chain when `f xStar < f x`:
`0 < f x - f xStar ≤ ⟪gradient f x, x - xStar⟫_ℝ ≤ frankWolfeGapGrad Q f x`. -/
theorem frankWolfeGapGrad_strict_chain_of_lt {Q : Set E} {f : E → ℝ} {x xStar : E}
    (hf : ConvexOn ℝ Q f) (hdiff : DifferentiableAt ℝ f x) (hx : x ∈ Q) (hxStar : xStar ∈ Q)
    (hlt : f xStar < f x)
    (hbdd : BddAbove ((fun z ↦ -⟪gradient f x, z - x⟫_ℝ) '' Q)) :
    0 < f x - f xStar ∧
      f x - f xStar ≤ ⟪gradient f x, x - xStar⟫_ℝ ∧
      ⟪gradient f x, x - xStar⟫_ℝ ≤ frankWolfeGapGrad Q f x :=
  ⟨sub_pos.2 hlt,
    sub_le_inner_gradient_of_convexOn hf hdiff hx hxStar,
    frankWolfeGapGrad_ge_inner hbdd hxStar⟩

/-- Strict positivity of `frankWolfeGapGrad` whenever `f xStar < f x` for convex `f` on `Q`
differentiable at `x ∈ Q`. -/
theorem frankWolfeGapGrad_pos_of_lt {Q : Set E} {f : E → ℝ} {x xStar : E}
    (hf : ConvexOn ℝ Q f) (hdiff : DifferentiableAt ℝ f x) (hx : x ∈ Q) (hxStar : xStar ∈ Q)
    (hlt : f xStar < f x)
    (hbdd : BddAbove ((fun z ↦ -⟪gradient f x, z - x⟫_ℝ) '' Q)) :
    0 < frankWolfeGapGrad Q f x := by
  have hchain := frankWolfeGapGrad_strict_chain_of_lt hf hdiff hx hxStar hlt hbdd
  exact lt_of_lt_of_le hchain.1 (hchain.2.1.trans hchain.2.2)

/-- Optimality characterization via `frankWolfeGapGrad`: for convex `f` differentiable on `Q`,
`frankWolfeGapGrad Q f x = 0` holds iff `x` minimizes `f` on `Q`. -/
theorem frankWolfeGapGrad_eq_zero_iff_isMinOn {Q : Set E} {f : E → ℝ} {x : E}
    (hf : ConvexOn ℝ Q f) (hdiff : ∀ y ∈ Q, DifferentiableAt ℝ f y) (hx : x ∈ Q)
    (hbdd : BddAbove ((fun z ↦ -⟪gradient f x, z - x⟫_ℝ) '' Q)) :
    frankWolfeGapGrad Q f x = 0 ↔ IsMinOn f Q x := by
  rw [← frankWolfeGapGrad_image_eq] at hbdd
  have hdf : ∀ y ∈ Q, HasFDerivWithinAt f (innerSL ℝ (gradient f y)) Q y := fun y hy ↦ by
    have hg := (hdiff y hy).hasGradientAt.hasFDerivAt
    have hto : InnerProductSpace.toDual ℝ E (gradient f y) = innerSL ℝ (gradient f y) := by
      ext w
      simp
    rw [hto] at hg
    exact hg.hasFDerivWithinAt
  rw [frankWolfeGapGrad_def]
  exact TauCeti.frankWolfeGap_eq_zero_iff_isMinOn hf.1 hf hdf hx hbdd

end FrankWolfeGapHilbert

/-! ### Interior scaling conditions -/

section InteriorScalingConditions

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private lemma mul_norm_gradient_le_frankWolfeGapGrad_of_closedBall_core {Q : Set E} {f : E → ℝ}
    {xStar x : E} {r : ℝ} (hr : 0 < r) (hclosedBall : Metric.closedBall xStar r ⊆ Q)
    (hconv : f x + ⟪gradient f x, xStar - x⟫_ℝ ≤ f xStar) (hfx : f xStar ≤ f x)
    (hbdd : BddAbove ((fun z ↦ -⟪gradient f x, z - x⟫_ℝ) '' Q)) :
    r * ‖gradient f x‖ ≤ frankWolfeGapGrad Q f x := by
  by_cases hg : gradient f x = 0
  · have hxStar : xStar ∈ Q := hclosedBall (Metric.mem_closedBall_self hr.le)
    have hle := le_frankWolfeGapGrad hbdd hxStar
    simp only [hg, norm_zero, mul_zero, inner_zero_left, neg_zero] at hle ⊢
    exact hle
  · have hg_pos : 0 < ‖gradient f x‖ := norm_pos_iff.mpr hg
    let z : E := xStar - (r / ‖gradient f x‖) • gradient f x
    have hz_ball : z ∈ Metric.closedBall xStar r := by
      rw [Metric.mem_closedBall, dist_eq_norm]
      have hsub : z - xStar = -((r / ‖gradient f x‖) • gradient f x) := by simp [z]
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
        div_mul_cancel₀ _ hg_pos.ne']
    have hzQ : z ∈ Q := hclosedBall hz_ball
    have hgap := le_frankWolfeGapGrad hbdd hzQ
    have hstar_le_x : 0 ≤ ⟪gradient f x, x - xStar⟫_ℝ := by
      rw [inner_sub_right] at hconv ⊢
      linarith
    have hinner_z : -⟪gradient f x, z - x⟫_ℝ =
        ⟪gradient f x, x - xStar⟫_ℝ + r * ‖gradient f x‖ := by
      have hz_x : z - x = (xStar - x) - (r / ‖gradient f x‖) • gradient f x := by
        simp only [z]
        abel
      rw [hz_x, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq,
        inner_sub_right (gradient f x) xStar x, inner_sub_right (gradient f x) x xStar]
      field_simp [hg_pos.ne']
      ring
    rw [hinner_z] at hgap
    linarith

/-- **Scaling condition for a closed-ball interior point**: if `Metric.closedBall xStar r ⊆ Q`
with `0 < r`, `f` is convex on `Q` and differentiable at `x ∈ Q` with `f xStar ≤ f x`, and
`s ∈ Q` minimizes `⟪gradient f x, y⟫_ℝ` over `Q`, then
`r * ‖gradient f x‖ ≤ -⟪gradient f x, s - x⟫_ℝ`. -/
theorem mul_norm_gradient_le_neg_inner_of_closedBall_subset {Q : Set E} {f : E → ℝ}
    {xStar x s : E} {r : ℝ} (hr : 0 < r) (hclosedBall : Metric.closedBall xStar r ⊆ Q)
    (hf : ConvexOn ℝ Q f) (hdiff : DifferentiableAt ℝ f x) (hx : x ∈ Q) (hfx : f xStar ≤ f x)
    (hs : s ∈ Q) (hlmo : ∀ y ∈ Q, ⟪gradient f x, s⟫_ℝ ≤ ⟪gradient f x, y⟫_ℝ) :
    r * ‖gradient f x‖ ≤ -⟪gradient f x, s - x⟫_ℝ := by
  have hxStar : xStar ∈ Q := hclosedBall (Metric.mem_closedBall_self hr.le)
  have hsub := sub_le_inner_gradient_of_convexOn hf hdiff hx hxStar
  have hconv : f x + ⟪gradient f x, xStar - x⟫_ℝ ≤ f xStar := by
    rw [inner_sub_right] at hsub ⊢
    linarith
  rw [← frankWolfeGapGrad_eq_neg_inner_of_isLMO hs hlmo]
  exact mul_norm_gradient_le_frankWolfeGapGrad_of_closedBall_core hr hclosedBall hconv hfx
    (bddAbove_frankWolfeGapGrad_of_isLMO hlmo)

/-- **Scaling condition for an open-ball interior point**: if `Metric.ball xStar r ⊆ Q` with
`0 < r`, `f` is convex on `Q` and differentiable at `x ∈ Q` with `f xStar ≤ f x`, and `s ∈ Q`
minimizes `⟪gradient f x, y⟫_ℝ` over `Q`, then `r * ‖gradient f x‖ ≤ -⟪gradient f x, s - x⟫_ℝ`. -/
theorem mul_norm_gradient_le_neg_inner_of_ball_subset {Q : Set E} {f : E → ℝ}
    {xStar x s : E} {r : ℝ} (hr : 0 < r) (hball : Metric.ball xStar r ⊆ Q)
    (hf : ConvexOn ℝ Q f) (hdiff : DifferentiableAt ℝ f x) (hx : x ∈ Q) (hfx : f xStar ≤ f x)
    (hs : s ∈ Q) (hlmo : ∀ y ∈ Q, ⟪gradient f x, s⟫_ℝ ≤ ⟪gradient f x, y⟫_ℝ) :
    r * ‖gradient f x‖ ≤ -⟪gradient f x, s - x⟫_ℝ := by
  have hcont : Tendsto (fun t : ℝ ↦ t * ‖gradient f x‖) (𝓝[<] r) (𝓝 (r * ‖gradient f x‖)) :=
    (continuous_id.mul continuous_const).continuousWithinAt
  refine le_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with t ht
  exact mul_norm_gradient_le_neg_inner_of_closedBall_subset ht.1
    ((Metric.closedBall_subset_ball ht.2).trans hball) hf hdiff hx hfx hs hlmo

/-- Variant of `mul_norm_gradient_le_neg_inner_of_ball_subset` when `xStar` is a minimizer
`IsMinOn f Q xStar`. -/
theorem mul_norm_gradient_le_neg_inner_of_ball_subset_of_isMinOn {Q : Set E} {f : E → ℝ}
    {xStar x s : E} {r : ℝ} (hr : 0 < r) (hball : Metric.ball xStar r ⊆ Q)
    (hf : ConvexOn ℝ Q f) (hdiff : DifferentiableAt ℝ f x) (hx : x ∈ Q)
    (hmin : IsMinOn f Q xStar) (hs : s ∈ Q)
    (hlmo : ∀ y ∈ Q, ⟪gradient f x, s⟫_ℝ ≤ ⟪gradient f x, y⟫_ℝ) :
    r * ‖gradient f x‖ ≤ -⟪gradient f x, s - x⟫_ℝ :=
  mul_norm_gradient_le_neg_inner_of_ball_subset hr hball hf hdiff hx (hmin hx) hs hlmo

/-- Variant of `mul_norm_gradient_le_neg_inner_of_closedBall_subset` when `xStar` is a minimizer
`IsMinOn f Q xStar`. -/
theorem mul_norm_gradient_le_neg_inner_of_closedBall_subset_of_isMinOn {Q : Set E} {f : E → ℝ}
    {xStar x s : E} {r : ℝ} (hr : 0 < r) (hclosedBall : Metric.closedBall xStar r ⊆ Q)
    (hf : ConvexOn ℝ Q f) (hdiff : DifferentiableAt ℝ f x) (hx : x ∈ Q)
    (hmin : IsMinOn f Q xStar) (hs : s ∈ Q)
    (hlmo : ∀ y ∈ Q, ⟪gradient f x, s⟫_ℝ ≤ ⟪gradient f x, y⟫_ℝ) :
    r * ‖gradient f x‖ ≤ -⟪gradient f x, s - x⟫_ℝ :=
  mul_norm_gradient_le_neg_inner_of_closedBall_subset hr hclosedBall hf hdiff hx (hmin hx) hs hlmo

/-- Variant of `mul_norm_gradient_le_neg_inner_of_ball_subset` when `f` is convex on `Set.univ`,
requiring no convexity assumption on `Q`. -/
theorem mul_norm_gradient_le_neg_inner_of_ball_subset_of_convexOn_univ {Q : Set E} {f : E → ℝ}
    {xStar x s : E} {r : ℝ} (hr : 0 < r) (hball : Metric.ball xStar r ⊆ Q)
    (hf : ConvexOn ℝ univ f) (hdiff : DifferentiableAt ℝ f x) (hfx : f xStar ≤ f x)
    (hs : s ∈ Q) (hlmo : ∀ y ∈ Q, ⟪gradient f x, s⟫_ℝ ≤ ⟪gradient f x, y⟫_ℝ) :
    r * ‖gradient f x‖ ≤ -⟪gradient f x, s - x⟫_ℝ := by
  have hsub := sub_le_inner_gradient_of_convexOn hf hdiff (mem_univ x) (mem_univ xStar)
  have hconv : f x + ⟪gradient f x, xStar - x⟫_ℝ ≤ f xStar := by
    rw [inner_sub_right] at hsub ⊢
    linarith
  rw [← frankWolfeGapGrad_eq_neg_inner_of_isLMO hs hlmo]
  have hcont : Tendsto (fun t : ℝ ↦ t * ‖gradient f x‖) (𝓝[<] r) (𝓝 (r * ‖gradient f x‖)) :=
    (continuous_id.mul continuous_const).continuousWithinAt
  refine le_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with t ht
  exact mul_norm_gradient_le_frankWolfeGapGrad_of_closedBall_core ht.1
    ((Metric.closedBall_subset_ball ht.2).trans hball) hconv hfx
    (bddAbove_frankWolfeGapGrad_of_isLMO hlmo)

/-- Frank–Wolfe gap form of the interior-ball scaling condition: if `Metric.ball xStar r ⊆ Q` with
`0 < r`, `f` is convex on `Q` and differentiable at `x ∈ Q` with `f xStar ≤ f x`, and the
linearization image is bounded above, then `r * ‖gradient f x‖ ≤ frankWolfeGapGrad Q f x`. -/
theorem mul_norm_gradient_le_frankWolfeGapGrad_of_ball_subset {Q : Set E} {f : E → ℝ}
    {xStar x : E} {r : ℝ} (hr : 0 < r) (hball : Metric.ball xStar r ⊆ Q)
    (hf : ConvexOn ℝ Q f) (hdiff : DifferentiableAt ℝ f x) (hx : x ∈ Q) (hfx : f xStar ≤ f x)
    (hbdd : BddAbove ((fun z ↦ -⟪gradient f x, z - x⟫_ℝ) '' Q)) :
    r * ‖gradient f x‖ ≤ frankWolfeGapGrad Q f x := by
  have hxStar : xStar ∈ Q := hball (Metric.mem_ball_self hr)
  have hsub := sub_le_inner_gradient_of_convexOn hf hdiff hx hxStar
  have hconv : f x + ⟪gradient f x, xStar - x⟫_ℝ ≤ f xStar := by
    rw [inner_sub_right] at hsub ⊢
    linarith
  have hcont : Tendsto (fun t : ℝ ↦ t * ‖gradient f x‖) (𝓝[<] r) (𝓝 (r * ‖gradient f x‖)) :=
    (continuous_id.mul continuous_const).continuousWithinAt
  refine le_of_tendsto hcont ?_
  filter_upwards [Ioo_mem_nhdsLT hr] with t ht
  exact mul_norm_gradient_le_frankWolfeGapGrad_of_closedBall_core ht.1
    ((Metric.closedBall_subset_ball ht.2).trans hball) hconv hfx hbdd

end InteriorScalingConditions

end Papers.arxiv_2510_16468

end
