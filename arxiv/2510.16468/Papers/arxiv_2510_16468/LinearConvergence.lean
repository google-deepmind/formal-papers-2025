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

public import PaperLib.Optimization.FirstOrder.ProximalGradient
public import Papers.arxiv_2510_16468.FixedStepsize
public import Papers.arxiv_2510_16468.Smoothness
public import Papers.arxiv_2510_16468.StronglyConvexSet

import Papers.arxiv_2510_16468.Geometry

/-!
# Linear Convergence Rates for Fixed-Stepsize $(L_0, L_1)$-Frank–Wolfe

Formalization of the regime-split linear convergence theorems for the fixed-parameter
$(L_0, L_1)$-Frank–Wolfe algorithm on strongly convex domains and under the Polyak–Łojasiewicz
condition from A. A. Vyguzov and F. S. Stonyakin, *Frank-Wolfe Algorithms for $(L_0, L_1)$-smooth
functions* (`arXiv:2510.16468v5`, compiled source `FW_L0,L1.tex`), on
general real Hilbert spaces `E`.

## Main declarations

In `Papers.arxiv_2510_16468.IsL0L1FWTraj`:

- **Linear convergence on strongly convex sets**:
  `linear_rate_of_isStronglyConvexSet_of_isLocalL0L1Smooth`,
  `linear_rate_of_isStronglyConvexSet_of_isL0L1Smooth`.
- **Linear convergence under the Polyak–Łojasiewicz condition**:
  `linear_rate_of_isPolyakLojasiewicz_of_isLocalL0L1Smooth`,
  `linear_rate_of_isPolyakLojasiewicz_of_isL0L1Smooth`,
  `linear_rate_of_isPolyakLojasiewicz_diam_of_isLocalL0L1Smooth`,
  `linear_rate_of_isPolyakLojasiewicz_diam_of_isL0L1Smooth`.

## Source correspondence

Read against `FW_L0,L1.tex` (`arXiv:2510.16468v5`, in `Papers.arxiv_2510_16468.IsL0L1FWTraj`):

- Section 3.1, Theorem 1 (`FW_L0,L1.tex`, lines 331–340) and Section 2, Table 1
  (`FW_L0,L1.tex`, lines 120–163):
  `linear_rate_of_isStronglyConvexSet_of_isLocalL0L1Smooth`,
  `linear_rate_of_isStronglyConvexSet_of_isL0L1Smooth`.
- Section 3.2, Theorem 2 (`FW_L0,L1.tex`, lines 444–454) and Section 2, Table 1
  (`FW_L0,L1.tex`, lines 120–163):
  `linear_rate_of_isPolyakLojasiewicz_of_isLocalL0L1Smooth`,
  `linear_rate_of_isPolyakLojasiewicz_of_isL0L1Smooth`,
  `linear_rate_of_isPolyakLojasiewicz_diam_of_isLocalL0L1Smooth`,
  `linear_rate_of_isPolyakLojasiewicz_diam_of_isL0L1Smooth`.
-/

public section

namespace Papers.arxiv_2510_16468

open Optimization Filter Metric Set
open scoped Gradient InnerProductSpace RealInnerProductSpace

/-! ### Linear convergence theorems -/

section LinearRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

private theorem linear_rate_by_step_induction {L₀ L₁ : ℝ} {f : E → ℝ} {x : ℕ → E} {xStar : E}
    (r1 r0 : ℝ) (hr1 : 0 ≤ r1) (hr0 : 0 ≤ r0)
    (hstep : ∀ j : ℕ,
      (L₀ ≤ L₁ * ‖gradient f (x j)‖ → f (x (j + 1)) - f xStar ≤ r1 * (f (x j) - f xStar)) ∧
      (L₁ * ‖gradient f (x j)‖ < L₀ → f (x (j + 1)) - f xStar ≤ r0 * (f (x j) - f xStar)))
    (n : ℕ) :
    f (x n) - f xStar ≤
      (f (x 0) - f xStar) *
        r1 ^ largeGradCount L₀ L₁ (fun i ↦ gradient f (x i)) n *
        r0 ^ smallGradCount L₀ L₁ (fun i ↦ gradient f (x i)) n := by
  induction n with
  | zero => simp
  | succ j ih =>
    rcases le_or_gt L₀ (L₁ * ‖gradient f (x j)‖) with hj | hj
    · rw [largeGradCount_succ_of_le hj, smallGradCount_succ_of_le hj, pow_succ]
      exact ((hstep j).1 hj).trans ((mul_le_mul_of_nonneg_left ih hr1).trans_eq (by ring))
    · rw [largeGradCount_succ_of_lt hj, smallGradCount_succ_of_lt hj, pow_succ]
      exact ((hstep j).2 hj).trans ((mul_le_mul_of_nonneg_left ih hr0).trans_eq (by ring))

private theorem one_step_descent_split {Q : Set E} {f : E → ℝ} {L₀ L₁ : ℝ} {xStar : E}
    {x s : ℕ → E} (htraj : IsL0L1FWTraj Q f L₀ L₁ x s) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    (hdiff : Differentiable ℝ f) (hQ : Convex ℝ Q) (hconv : ConvexOn ℝ Q f)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar)
    (hdesc : ∀ j : ℕ, f (x (j + 1)) - f (x j) ≤
      (⟪gradient f (x j), s j - x j⟫_ℝ / 2) * l0l1FWStepSize f L₀ L₁ (x j) (s j))
    (r1 r0 : ℝ) (hr1 : 1 / 2 ≤ r1) (hr0 : 1 / 2 ≤ r0) (j : ℕ)
    (hinterior : s j ≠ x j →
      let d := s j - x j; let g := gradient f (x j); let a := L₀ + L₁ * ‖g‖
      f (x j) - f xStar ≤ -⟪g, d⟫_ℝ → 0 ≤ f (x j) - f xStar →
      (-⟪g, d⟫_ℝ) ^ 2 / (2 * Real.exp 1 * a * ‖d‖ ^ 2) ≤ f (x j) - f (x (j + 1)) →
      (L₀ ≤ L₁ * ‖g‖ → f (x (j + 1)) - f xStar ≤ r1 * (f (x j) - f xStar)) ∧
      (L₁ * ‖g‖ < L₀ → f (x (j + 1)) - f xStar ≤ r0 * (f (x j) - f xStar))) :
    (L₀ ≤ L₁ * ‖gradient f (x j)‖ →
      f (x (j + 1)) - f xStar ≤ r1 * (f (x j) - f xStar)) ∧
    (L₁ * ‖gradient f (x j)‖ < L₀ →
      f (x (j + 1)) - f xStar ≤ r0 * (f (x j) - f xStar)) := by
  set α : ℝ := l0l1FWStepSize f L₀ L₁ (x j) (s j)
  set d : E := s j - x j; set g : E := gradient f (x j); set a : ℝ := L₀ + L₁ * ‖g‖
  have hxj := htraj.mem hQ hL₀.le hL₁.le j; have hsj := htraj.s_mem j; have hlmo := htraj.lmo j
  have hfgap : f (x j) - f xStar ≤ -⟪g, d⟫_ℝ := by
    rw [← frankWolfeGapGrad_eq_neg_inner_of_isLMO hsj hlmo]
    exact frankWolfeGapGrad_ge_sub hconv (hdiff (x j)) hxj hxStar
      (bddAbove_frankWolfeGapGrad_of_isLMO hlmo)
  have hf_nn : 0 ≤ f (x j) - f xStar := sub_nonneg.2 (hmin hxj)
  rcases (l0l1FWStepSize_le_one f L₀ L₁ (x j) (s j)).eq_or_lt with hα1 | hα_lt
  · have hstep : f (x (j + 1)) - f xStar ≤ (1 / 2 : ℝ) * (f (x j) - f xStar) := by
      have hd := hdesc j; change f (x (j + 1)) - f (x j) ≤ (⟪g, d⟫_ℝ / 2) * α at hd
      rw [show α = 1 from hα1, mul_one] at hd; linarith
    exact ⟨fun _ ↦ hstep.trans (mul_le_mul_of_nonneg_right hr1 hf_nn),
      fun _ ↦ hstep.trans (mul_le_mul_of_nonneg_right hr0 hf_nn)⟩
  · by_cases hsx : s j = x j
    · have hf0 : f (x j) - f xStar = 0 := by linarith [show -⟪g, d⟫_ℝ = 0 by simp [d, hsx]]
      rw [show x (j + 1) = x j by rw [htraj.step_eq j, hsx, l0l1FWStep_self], hf0, mul_zero,
        mul_zero]; exact ⟨fun _ ↦ le_rfl, fun _ ↦ le_rfl⟩
    · have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hsx))
      have ha_pos : 0 < a := by positivity
      have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
      have hα_eq : α = -⟪g, d⟫_ℝ / (a * ‖d‖ ^ 2 * Real.exp 1) :=
        l0l1FWStepSize_eq_of_lt_one hα_lt
      have hdesc_sq : (-⟪g, d⟫_ℝ) ^ 2 / (2 * Real.exp 1 * a * ‖d‖ ^ 2) ≤
          f (x j) - f (x (j + 1)) := by
        have hd := hdesc j; change f (x (j + 1)) - f (x j) ≤ (⟪g, d⟫_ℝ / 2) * α at hd
        rw [hα_eq, show (⟪g, d⟫_ℝ / 2) * (-⟪g, d⟫_ℝ / (a * ‖d‖ ^ 2 * Real.exp 1)) =
            -((-⟪g, d⟫_ℝ) ^ 2 / (2 * Real.exp 1 * a * ‖d‖ ^ 2)) by field_simp] at hd; linarith
      exact hinterior hsx hfgap hf_nn hdesc_sq

private theorem one_step_of_isStronglyConvexSet {Q : Set E} {f : E → ℝ} {L₀ L₁ lam c : ℝ}
    {xStar : E} {x s : ℕ → E} (htraj : IsL0L1FWTraj Q f L₀ L₁ x s)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hdiff : Differentiable ℝ f)
    (hQ_sc : IsStronglyConvexSet Q lam) (hQ : Convex ℝ Q) (hconv : ConvexOn ℝ Q f)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar) (hc : 0 ≤ c)
    (hgrad : ∀ j : ℕ, c ≤ ‖gradient f (x j)‖)
    (hdesc : ∀ j : ℕ, f (x (j + 1)) - f (x j) ≤
      (⟪gradient f (x j), s j - x j⟫_ℝ / 2) * l0l1FWStepSize f L₀ L₁ (x j) (s j)) (j : ℕ) :
    (L₀ ≤ L₁ * ‖gradient f (x j)‖ → f (x (j + 1)) - f xStar ≤
      max (1 / 2) (1 - lam / (2 * Real.exp 1 * L₁)) * (f (x j) - f xStar)) ∧
    (L₁ * ‖gradient f (x j)‖ < L₀ → f (x (j + 1)) - f xStar ≤
      max (1 / 2) (1 - lam * c / (2 * Real.exp 1 * L₀)) * (f (x j) - f xStar)) := by
  refine one_step_descent_split htraj hL₀ hL₁ hdiff hQ hconv hxStar hmin hdesc
    _ _ (le_max_left _ _) (le_max_left _ _) j fun hsx hfgap hf_nn hdesc_sq ↦ ?_
  set d := s j - x j; set g := gradient f (x j); set a := L₀ + L₁ * ‖g‖
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hsx))
  have ha_pos : 0 < a := by positivity
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1; have hlam : 0 < lam := hQ_sc.pos
  have hscale : 2 * lam * ‖g‖ * (-⟪g, d⟫_ℝ) ≤ (-⟪g, d⟫_ℝ) ^ 2 / ‖d‖ ^ 2 :=
    hQ_sc.scaling_ineq (htraj.s_mem j) (htraj.lmo j) (htraj.mem hQ hL₀.le hL₁.le j) hsx
  have hdrop : lam * ‖g‖ / (Real.exp 1 * a) * (f (x j) - f xStar) ≤ f (x j) - f (x (j + 1)) := by
    have h1 : lam * ‖g‖ / (Real.exp 1 * a) * (-⟪g, d⟫_ℝ) ≤
        (-⟪g, d⟫_ℝ) ^ 2 / (2 * Real.exp 1 * a * ‖d‖ ^ 2) := by
      have hdiv := div_le_div_of_nonneg_right hscale (by positivity : 0 ≤ 2 * Real.exp 1 * a)
      refine le_trans (le_of_eq ?_) (hdiv.trans (le_of_eq ?_)) <;> field_simp
    exact (mul_le_mul_of_nonneg_left hfgap (by positivity)).trans (h1.trans hdesc_sq)
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · have hg_pos : 0 < ‖g‖ := pos_of_mul_pos_right (lt_of_lt_of_le hL₀ hj) hL₁.le
    have ha_le : a ≤ 2 * (L₁ * ‖g‖) := by dsimp [a]; linarith
    have hcoef : lam / (2 * Real.exp 1 * L₁) ≤ lam * ‖g‖ / (Real.exp 1 * a) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_le hexp_pos.le)
        hlam.le).trans_eq (by ring)
    exact (by linarith [mul_le_mul_of_nonneg_right hcoef hf_nn] : f (x (j + 1)) - f xStar ≤
        (1 - lam / (2 * Real.exp 1 * L₁)) * (f (x j) - f xStar)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hf_nn)
  · have ha_le : a ≤ 2 * L₀ := by dsimp [a]; linarith
    have hc_le : c ≤ ‖g‖ := hgrad j
    have hcoef : lam * c / (2 * Real.exp 1 * L₀) ≤ lam * ‖g‖ / (Real.exp 1 * a) := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc lam * c * (Real.exp 1 * a)
          ≤ lam * c * (Real.exp 1 * (2 * L₀)) :=
            mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ha_le hexp_pos.le)
              (mul_nonneg hlam.le hc)
        _ ≤ lam * ‖g‖ * (Real.exp 1 * (2 * L₀)) := by gcongr
        _ = lam * ‖g‖ * (2 * Real.exp 1 * L₀) := by ring
    exact (by linarith [mul_le_mul_of_nonneg_right hcoef hf_nn] : f (x (j + 1)) - f xStar ≤
        (1 - lam * c / (2 * Real.exp 1 * L₀)) * (f (x j) - f xStar)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hf_nn)

/-- **Linear convergence rate on strongly convex sets** for locally `(L₀, L₁)`-smooth convex
objectives with `0 < L₀`, `0 < L₁`, and gradient norm bounded below by `c ≥ 0` along the
trajectory. -/
theorem IsL0L1FWTraj.linear_rate_of_isStronglyConvexSet_of_isLocalL0L1Smooth {Q : Set E}
    {f : E → ℝ} {L₀ L₁ lam c : ℝ} {xStar : E} {x s : ℕ → E}
    (htraj : IsL0L1FWTraj Q f L₀ L₁ x s) (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hQ_sc : IsStronglyConvexSet Q lam) (hQ : Convex ℝ Q)
    (hconv : ConvexOn ℝ Q f) (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar)
    (hc : 0 ≤ c) (hgrad : ∀ j : ℕ, c ≤ ‖gradient f (x j)‖) (k : ℕ) :
    f (x (k + 1)) - f xStar ≤
      (f (x 0) - f xStar) *
        (max (1 / 2) (1 - lam / (2 * Real.exp 1 * L₁))) ^
          largeGradCount L₀ L₁ (fun i ↦ gradient f (x i)) (k + 1) *
        (max (1 / 2) (1 - lam * c / (2 * Real.exp 1 * L₀))) ^
          smallGradCount L₀ L₁ (fun i ↦ gradient f (x i)) (k + 1) :=
  linear_rate_by_step_induction _ _ (by positivity) (by positivity)
    (one_step_of_isStronglyConvexSet htraj hL₀ hL₁ hf.differentiable hQ_sc hQ hconv hxStar hmin
      hc hgrad (htraj.descent_le_of_isLocalL0L1Smooth hf hL₁ hQ)) (k + 1)

/-- **Linear convergence rate on strongly convex sets** for convex `(L₀, L₁)`-smooth objectives
(`IsL0L1Smooth`) with `0 < L₀`, `0 < L₁`, and gradient norm bounded below by `c ≥ 0` along the
trajectory. -/
theorem IsL0L1FWTraj.linear_rate_of_isStronglyConvexSet_of_isL0L1Smooth {Q : Set E}
    {f : E → ℝ} {L₀ L₁ lam c : ℝ} {xStar : E} {x s : ℕ → E}
    (htraj : IsL0L1FWTraj Q f L₀ L₁ x s) (hf : IsL0L1Smooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hQ_sc : IsStronglyConvexSet Q lam) (hQ : Convex ℝ Q)
    (hxStar : xStar ∈ Q) (hmin : IsMinOn f Q xStar)
    (hc : 0 ≤ c) (hgrad : ∀ j : ℕ, c ≤ ‖gradient f (x j)‖) (k : ℕ) :
    f (x (k + 1)) - f xStar ≤
      (f (x 0) - f xStar) *
        (max (1 / 2) (1 - lam / (2 * Real.exp 1 * L₁))) ^
          largeGradCount L₀ L₁ (fun i ↦ gradient f (x i)) (k + 1) *
        (max (1 / 2) (1 - lam * c / (2 * Real.exp 1 * L₀))) ^
          smallGradCount L₀ L₁ (fun i ↦ gradient f (x i)) (k + 1) :=
  linear_rate_by_step_induction _ _ (by positivity) (by positivity)
    (one_step_of_isStronglyConvexSet htraj hL₀ hL₁ hf.differentiable hQ_sc hQ
      (hf.convexOn.subset (subset_univ Q) hQ) hxStar hmin hc hgrad
      (htraj.descent_le_of_isL0L1Smooth hf hL₀.le hL₁ hQ)) (k + 1)

private theorem one_step_of_isPolyakLojasiewicz {Q : Set E} {f : E → ℝ} {L₀ L₁ mu r D : ℝ}
    {xStar : E} {x s : ℕ → E} (htraj : IsL0L1FWTraj Q f L₀ L₁ x s)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hdiff : Differentiable ℝ f)
    (hpl : TauCeti.IsPolyakLojasiewicz mu (f xStar) f (gradient f))
    (hr : 0 < r) (hball : Metric.ball xStar r ⊆ Q) (hD : 0 < D)
    (hdiam : ∀ a ∈ Q, ∀ b ∈ Q, ‖a - b‖ ≤ D) (hQ : Convex ℝ Q) (hconv : ConvexOn ℝ Q f)
    (hdesc : ∀ j : ℕ, f (x (j + 1)) - f (x j) ≤
      (⟪gradient f (x j), s j - x j⟫_ℝ / 2) * l0l1FWStepSize f L₀ L₁ (x j) (s j)) (j : ℕ) :
    (L₀ ≤ L₁ * ‖gradient f (x j)‖ → f (x (j + 1)) - f xStar ≤
      max (1 / 2) (1 - r / (4 * Real.exp 1 * L₁ * D ^ 2)) * (f (x j) - f xStar)) ∧
    (L₁ * ‖gradient f (x j)‖ < L₀ → f (x (j + 1)) - f xStar ≤
      max (1 / 2) (1 - r ^ 2 * mu / (2 * Real.exp 1 * L₀ * D ^ 2)) * (f (x j) - f xStar)) := by
  refine one_step_descent_split htraj hL₀ hL₁ hdiff hQ hconv
    (hball (Metric.mem_ball_self hr)) (fun z _ ↦ hpl.le_apply z) hdesc
    _ _ (le_max_left _ _) (le_max_left _ _) j fun hsx hfgap hf_nn hdesc_sq ↦ ?_
  set d := s j - x j; set g := gradient f (x j); set a := L₀ + L₁ * ‖g‖
  have hxj := htraj.mem hQ hL₀.le hL₁.le j; have hsj := htraj.s_mem j
  have hd_pos : 0 < ‖d‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.2 (sub_ne_zero.2 hsx))
  have hd_le : ‖d‖ ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ (norm_nonneg d) (hdiam (s j) hsj (x j) hxj) 2
  have ha_pos : 0 < a := by positivity
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have hscale : r * ‖g‖ ≤ -⟪g, d⟫_ℝ :=
    mul_norm_gradient_le_neg_inner_of_ball_subset hr hball hconv (hdiff (x j)) hxj
      (hpl.le_apply (x j)) hsj (htraj.lmo j)
  have hgap_nn : 0 ≤ -⟪g, d⟫_ℝ := hf_nn.trans hfgap
  refine ⟨fun hj ↦ ?_, fun hj ↦ ?_⟩
  · have hg_pos : 0 < ‖g‖ := pos_of_mul_pos_right (lt_of_lt_of_le hL₀ hj) hL₁.le
    have ha_le : a ≤ 2 * (L₁ * ‖g‖) := by dsimp [a]; linarith
    have hsq_ge : r * ‖g‖ * (f (x j) - f xStar) ≤ (-⟪g, d⟫_ℝ) ^ 2 :=
      (mul_le_mul_of_nonneg_left hfgap (by positivity)).trans
        ((mul_le_mul_of_nonneg_right hscale hgap_nn).trans_eq (sq _).symm)
    have hdiv : r / (4 * Real.exp 1 * L₁ * D ^ 2) * (f (x j) - f xStar) ≤
        (-⟪g, d⟫_ℝ) ^ 2 / (2 * Real.exp 1 * a * ‖d‖ ^ 2) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      calc r * (f (x j) - f xStar) * (2 * Real.exp 1 * a * ‖d‖ ^ 2)
          ≤ r * (f (x j) - f xStar) * (2 * Real.exp 1 * (2 * (L₁ * ‖g‖)) * D ^ 2) := by gcongr
        _ = (r * ‖g‖ * (f (x j) - f xStar)) * (4 * Real.exp 1 * L₁ * D ^ 2) := by ring
        _ ≤ (-⟪g, d⟫_ℝ) ^ 2 * (4 * Real.exp 1 * L₁ * D ^ 2) := by gcongr
    exact (by linarith [hdiv.trans hdesc_sq] : f (x (j + 1)) - f xStar ≤
        (1 - r / (4 * Real.exp 1 * L₁ * D ^ 2)) * (f (x j) - f xStar)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hf_nn)
  · have ha_le : a ≤ 2 * L₀ := by dsimp [a]; linarith
    have hpl_sq : 2 * mu * (f (x j) - f xStar) ≤ ‖g‖ ^ 2 := hpl.two_mul_sub_le_norm_sq (x j)
    have hsq_ge : 2 * r ^ 2 * mu * (f (x j) - f xStar) ≤ (-⟪g, d⟫_ℝ) ^ 2 :=
      (by nlinarith [mul_le_mul_of_nonneg_left hpl_sq (sq_nonneg r)] :
        2 * r ^ 2 * mu * (f (x j) - f xStar) ≤ r ^ 2 * ‖g‖ ^ 2).trans
        (by rw [← mul_pow]; exact pow_le_pow_left₀ (by positivity) hscale 2)
    have hdiv : r ^ 2 * mu / (2 * Real.exp 1 * L₀ * D ^ 2) * (f (x j) - f xStar) ≤
        (-⟪g, d⟫_ℝ) ^ 2 / (2 * Real.exp 1 * a * ‖d‖ ^ 2) := by
      rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by positivity)]
      have hmu : 0 < mu := hpl.pos
      calc r ^ 2 * mu * (f (x j) - f xStar) * (2 * Real.exp 1 * a * ‖d‖ ^ 2)
          ≤ r ^ 2 * mu * (f (x j) - f xStar) * (2 * Real.exp 1 * (2 * L₀) * D ^ 2) := by gcongr
        _ = (2 * r ^ 2 * mu * (f (x j) - f xStar)) * (2 * Real.exp 1 * L₀ * D ^ 2) := by ring
        _ ≤ (-⟪g, d⟫_ℝ) ^ 2 * (2 * Real.exp 1 * L₀ * D ^ 2) := by gcongr
    exact (by linarith [hdiv.trans hdesc_sq] : f (x (j + 1)) - f xStar ≤
        (1 - r ^ 2 * mu / (2 * Real.exp 1 * L₀ * D ^ 2)) * (f (x j) - f xStar)).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) hf_nn)

/-- **Linear convergence rate under the Polyak–Łojasiewicz condition** for locally
`(L₀, L₁)`-smooth convex objectives when `Metric.ball xStar r ⊆ Q` and `∀ a ∈ Q, ∀ b ∈ Q,
‖a - b‖ ≤ D` (`0 < r`, `0 < D`, `0 < L₀`, `0 < L₁`). -/
theorem IsL0L1FWTraj.linear_rate_of_isPolyakLojasiewicz_of_isLocalL0L1Smooth {Q : Set E}
    {f : E → ℝ} {L₀ L₁ mu r D : ℝ} {xStar : E} {x s : ℕ → E}
    (htraj : IsL0L1FWTraj Q f L₀ L₁ x s) (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    (hpl : TauCeti.IsPolyakLojasiewicz mu (f xStar) f (gradient f))
    (hr : 0 < r) (hball : Metric.ball xStar r ⊆ Q) (hD : 0 < D)
    (hdiam : ∀ a ∈ Q, ∀ b ∈ Q, ‖a - b‖ ≤ D) (hQ : Convex ℝ Q) (hconv : ConvexOn ℝ Q f)
    (k : ℕ) :
    f (x (k + 1)) - f xStar ≤
      (f (x 0) - f xStar) *
        (max (1 / 2) (1 - r / (4 * Real.exp 1 * L₁ * D ^ 2))) ^
          largeGradCount L₀ L₁ (fun i ↦ gradient f (x i)) (k + 1) *
        (max (1 / 2) (1 - r ^ 2 * mu / (2 * Real.exp 1 * L₀ * D ^ 2))) ^
          smallGradCount L₀ L₁ (fun i ↦ gradient f (x i)) (k + 1) :=
  linear_rate_by_step_induction _ _ (by positivity) (by positivity)
    (one_step_of_isPolyakLojasiewicz htraj hL₀ hL₁ hf.differentiable hpl hr hball hD hdiam
      hQ hconv (htraj.descent_le_of_isLocalL0L1Smooth hf hL₁ hQ)) (k + 1)

/-- **Linear convergence rate under the Polyak–Łojasiewicz condition** for convex
`(L₀, L₁)`-smooth objectives (`IsL0L1Smooth`) when `Metric.ball xStar r ⊆ Q` and
`∀ a ∈ Q, ∀ b ∈ Q, ‖a - b‖ ≤ D` (`0 < r`, `0 < D`, `0 < L₀`, `0 < L₁`). -/
theorem IsL0L1FWTraj.linear_rate_of_isPolyakLojasiewicz_of_isL0L1Smooth {Q : Set E}
    {f : E → ℝ} {L₀ L₁ mu r D : ℝ} {xStar : E} {x s : ℕ → E}
    (htraj : IsL0L1FWTraj Q f L₀ L₁ x s) (hf : IsL0L1Smooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    (hpl : TauCeti.IsPolyakLojasiewicz mu (f xStar) f (gradient f))
    (hr : 0 < r) (hball : Metric.ball xStar r ⊆ Q) (hD : 0 < D)
    (hdiam : ∀ a ∈ Q, ∀ b ∈ Q, ‖a - b‖ ≤ D) (hQ : Convex ℝ Q) (k : ℕ) :
    f (x (k + 1)) - f xStar ≤
      (f (x 0) - f xStar) *
        (max (1 / 2) (1 - r / (4 * Real.exp 1 * L₁ * D ^ 2))) ^
          largeGradCount L₀ L₁ (fun i ↦ gradient f (x i)) (k + 1) *
        (max (1 / 2) (1 - r ^ 2 * mu / (2 * Real.exp 1 * L₀ * D ^ 2))) ^
          smallGradCount L₀ L₁ (fun i ↦ gradient f (x i)) (k + 1) :=
  linear_rate_by_step_induction _ _ (by positivity) (by positivity)
    (one_step_of_isPolyakLojasiewicz htraj hL₀ hL₁ hf.differentiable hpl hr hball hD hdiam
      hQ (hf.convexOn.subset (subset_univ Q) hQ)
      (htraj.descent_le_of_isL0L1Smooth hf hL₀.le hL₁ hQ)) (k + 1)

private theorem linear_rate_diam_zero_case {Q : Set E} {f : E → ℝ} {L₀ L₁ mu r : ℝ}
    {xStar : E} {x s : ℕ → E} (htraj : IsL0L1FWTraj Q f L₀ L₁ x s) (hL₀ : 0 < L₀) (hL₁ : 0 < L₁)
    (hpl : TauCeti.IsPolyakLojasiewicz mu (f xStar) f (gradient f)) (hr : 0 < r)
    (hball : Metric.ball xStar r ⊆ Q) (hbdd : Bornology.IsBounded Q) (hQ : Convex ℝ Q)
    (hD0 : Metric.diam Q = 0) (k : ℕ) :
    f (x (k + 1)) - f xStar ≤
      (f (x 0) - f xStar) *
        (max (1 / 2) (1 - r / (4 * Real.exp 1 * L₁ * Metric.diam Q ^ 2))) ^
          largeGradCount L₀ L₁ (fun i ↦ gradient f (x i)) (k + 1) *
        (max (1 / 2) (1 - r ^ 2 * mu / (2 * Real.exp 1 * L₀ * Metric.diam Q ^ 2))) ^
          smallGradCount L₀ L₁ (fun i ↦ gradient f (x i)) (k + 1) := by
  have hdist := Metric.dist_le_diam_of_mem hbdd (htraj.mem hQ hL₀.le hL₁.le (k + 1))
    (hball (Metric.mem_ball_self hr))
  rw [dist_le_zero.1 (hdist.trans_eq hD0), sub_self]
  exact mul_nonneg (mul_nonneg (hpl.sub_nonneg (x 0)) (pow_nonneg
    (le_trans (by norm_num) (le_max_left (1 / 2 : ℝ) _)) _))
    (pow_nonneg (le_trans (by norm_num) (le_max_left (1 / 2 : ℝ) _)) _)

/-- Diameter specialization (`D = Metric.diam Q`) of
`IsL0L1FWTraj.linear_rate_of_isPolyakLojasiewicz_of_isLocalL0L1Smooth` for bounded convex `Q`. -/
theorem IsL0L1FWTraj.linear_rate_of_isPolyakLojasiewicz_diam_of_isLocalL0L1Smooth {Q : Set E}
    {f : E → ℝ} {L₀ L₁ mu r : ℝ} {xStar : E} {x s : ℕ → E}
    (htraj : IsL0L1FWTraj Q f L₀ L₁ x s) (hf : IsLocalL0L1Smooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hpl : TauCeti.IsPolyakLojasiewicz mu (f xStar) f (gradient f))
    (hr : 0 < r) (hball : Metric.ball xStar r ⊆ Q) (hbdd : Bornology.IsBounded Q)
    (hQ : Convex ℝ Q) (hconv : ConvexOn ℝ Q f) (k : ℕ) :
    f (x (k + 1)) - f xStar ≤
      (f (x 0) - f xStar) *
        (max (1 / 2) (1 - r / (4 * Real.exp 1 * L₁ * Metric.diam Q ^ 2))) ^
          largeGradCount L₀ L₁ (fun i ↦ gradient f (x i)) (k + 1) *
        (max (1 / 2) (1 - r ^ 2 * mu / (2 * Real.exp 1 * L₀ * Metric.diam Q ^ 2))) ^
          smallGradCount L₀ L₁ (fun i ↦ gradient f (x i)) (k + 1) := by
  rcases (Metric.diam_nonneg (s := Q)).eq_or_lt with hD0 | hD_pos
  · exact linear_rate_diam_zero_case htraj hL₀ hL₁ hpl hr hball hbdd hQ hD0.symm k
  · exact htraj.linear_rate_of_isPolyakLojasiewicz_of_isLocalL0L1Smooth hf hL₀ hL₁ hpl hr hball
      hD_pos (fun a ha b hb ↦ by rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hbdd ha hb)
      hQ hconv k

/-- Diameter specialization (`D = Metric.diam Q`) of
`IsL0L1FWTraj.linear_rate_of_isPolyakLojasiewicz_of_isL0L1Smooth` for bounded convex `Q`. -/
theorem IsL0L1FWTraj.linear_rate_of_isPolyakLojasiewicz_diam_of_isL0L1Smooth {Q : Set E}
    {f : E → ℝ} {L₀ L₁ mu r : ℝ} {xStar : E} {x s : ℕ → E}
    (htraj : IsL0L1FWTraj Q f L₀ L₁ x s) (hf : IsL0L1Smooth L₀ L₁ f)
    (hL₀ : 0 < L₀) (hL₁ : 0 < L₁) (hpl : TauCeti.IsPolyakLojasiewicz mu (f xStar) f (gradient f))
    (hr : 0 < r) (hball : Metric.ball xStar r ⊆ Q) (hbdd : Bornology.IsBounded Q)
    (hQ : Convex ℝ Q) (k : ℕ) :
    f (x (k + 1)) - f xStar ≤
      (f (x 0) - f xStar) *
        (max (1 / 2) (1 - r / (4 * Real.exp 1 * L₁ * Metric.diam Q ^ 2))) ^
          largeGradCount L₀ L₁ (fun i ↦ gradient f (x i)) (k + 1) *
        (max (1 / 2) (1 - r ^ 2 * mu / (2 * Real.exp 1 * L₀ * Metric.diam Q ^ 2))) ^
          smallGradCount L₀ L₁ (fun i ↦ gradient f (x i)) (k + 1) := by
  rcases (Metric.diam_nonneg (s := Q)).eq_or_lt with hD0 | hD_pos
  · exact linear_rate_diam_zero_case htraj hL₀ hL₁ hpl hr hball hbdd hQ hD0.symm k
  · exact htraj.linear_rate_of_isPolyakLojasiewicz_of_isL0L1Smooth hf hL₀ hL₁ hpl hr hball hD_pos
      (fun a ha b hb ↦ by rw [← dist_eq_norm]; exact Metric.dist_le_diam_of_mem hbdd ha hb) hQ k

end LinearRates

end Papers.arxiv_2510_16468

end
