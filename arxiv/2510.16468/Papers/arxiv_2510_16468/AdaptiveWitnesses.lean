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
public import Papers.arxiv_2510_16468.Adaptive
public import Papers.arxiv_2510_16468.AdaptiveConvergence
public import Papers.arxiv_2510_16468.AdaptiveSteps
public import Papers.arxiv_2510_16468.Smoothness
public import Papers.arxiv_2510_16468.StronglyConvexSet

import Papers.arxiv_2510_16468.AdaptiveComplexity
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Calculus.Gradient

/-!
# Adaptive $(L_0, L_1)$-Frank–Wolfe Counterexamples and Joint 2D Witness

Formalization of concrete 2D counterexamples showing that `min {1 / 2, ...}` adaptive linear
convergence bounds fail (confirming the necessity of `max {1 / 2, ...}` as in Section 4
Corollaries 1–2 of `FW_L0,L1.tex`, `arXiv:2510.16468v5`) and a joint concrete witness on
`EuclideanSpace ℝ (Fin 2)` realizing all hypotheses and repaired conclusions of
`Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj`,
`Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.sum_checks_le`,
`Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.descent_le`,
`Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.linear_rate_of_isStronglyConvexSet`, and
`Papers.arxiv_2510_16468.IsAdaptL0L1FWTraj.linear_rate_of_isPolyakLojasiewicz` from
A. A. Vyguzov and F. S. Stonyakin, *Frank-Wolfe Algorithms for $(L_0, L_1)$-smooth functions*
(`arXiv:2510.16468v5`).

## Main declarations

- **Counterexamples to `min {1 / 2, ...}` adaptive linear convergence bounds**:
  `Papers.arxiv_2510_16468.exists_adapt_not_claimed_corollary1`,
  `Papers.arxiv_2510_16468.exists_adapt_not_claimed_corollary2`.
- **Joint 2D non-tautology witness**:
  `Papers.arxiv_2510_16468.exists_adaptive_witness_fin2`.

## Source correspondence

Read against `FW_L0,L1.tex` (`arXiv:2510.16468v5`):

- Section 4, Corollary 1 (`FW_L0,L1.tex`, lines 640–648):
  `Papers.arxiv_2510_16468.exists_adapt_not_claimed_corollary1` (verifies `min {1 / 2, ...}`
  fails at `n = 1` on `EuclideanSpace ℝ (Fin 2)`).
- Section 4, Corollary 2 (`FW_L0,L1.tex`, lines 651–660):
  `Papers.arxiv_2510_16468.exists_adapt_not_claimed_corollary2` (verifies `min {1 / 2, ...}`
  fails at `n = 1` on `EuclideanSpace ℝ (Fin 2)`).
- Section 4, Algorithm 2 (`FW_L0,L1.tex`, lines 537–574) and Corollaries 1–2:
  `Papers.arxiv_2510_16468.exists_adaptive_witness_fin2` (simultaneously realizes all
  hypotheses and repaired conclusions `sum_checks_le`, `descent_le`,
  `linear_rate_of_isStronglyConvexSet`, and `linear_rate_of_isPolyakLojasiewicz` on
  `Q = Metric.closedBall 0 1`, `f x = (1 / 2) * ‖x‖ ^ 2`, `x₀ = (1 / 2) • e₀`, `rho = 3`,
  `L₀₀ = L₁₀ = 10`).
-/

public section

namespace Papers.arxiv_2510_16468

open Optimization Filter Metric Set
open scoped BigOperators InnerProductSpace RealInnerProductSpace

/-! ### Counterexamples to `min` rates and joint 2D non-tautology witness -/

section CounterexamplesAndWitnesses

private lemma quad_closedBall_facts (n : ℕ) [NeZero n] {a L₁ : ℝ} (ha : 0 < a) (hL₁ : 0 ≤ L₁) :
    let E := EuclideanSpace ℝ (Fin n)
    let f : E → ℝ := fun x ↦ (a / 2) * ‖x‖ ^ 2
    let e₀ : E := EuclideanSpace.single (0 : Fin n) (1 : ℝ)
    ‖e₀‖ = 1 ∧ (∀ z : E, HasGradientAt f (a • z) z) ∧ ConvexOn ℝ univ f ∧
      IsLocalL0L1Smooth a L₁ f ∧ IsL0L1Smooth a L₁ f := by
  intro E f e₀
  have he₀ : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀, PiLp.single_apply]
  have hgrad : ∀ z : E, HasGradientAt f (a • z) z := fun z ↦ by
    simpa [f, add_zero] using TauCeti.hasGradientAt_mul_norm_sq_add (E := E) a 0 z
  have hf_conv : ConvexOn ℝ univ f :=
    ((convexOn_univ_norm (E := E)).pow (fun _ _ ↦ norm_nonneg _) 2).smul (by positivity)
  have hlip : ∀ u v : E, ‖gradient f u - gradient f v‖ ≤ a * ‖u - v‖ := fun u v ↦ by
    rw [(hgrad u).gradient, (hgrad v).gradient, ← smul_sub, norm_smul, Real.norm_of_nonneg ha.le]
  exact ⟨he₀, hgrad, hf_conv,
    IsLocalL0L1Smooth.of_lipschitz_grad ha.le hL₁ (fun z ↦ (hgrad z).differentiableAt) hlip,
    isL0L1Smooth_of_lipschitz_grad hf_conv (fun z ↦ (hgrad z).differentiableAt) hlip hL₁⟩

private lemma fin2_quad_witness :
    let E2 := EuclideanSpace ℝ (Fin 2)
    let Q : Set E2 := Metric.closedBall 0 1
    let f : E2 → ℝ := fun x ↦ (1 / 2) * ‖x‖ ^ 2
    let e₀ : E2 := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
    ∃ (x s : ℕ → E2) (L₀In L₁In L₀Out L₁Out : ℕ → ℝ) (nChecks : ℕ → ℕ) (togIn : ℕ → Bool),
      x 0 = (1 / 2 : ℝ) • e₀ ∧ Convex ℝ Q ∧ IsCompact Q ∧ IsStronglyConvexSet Q (8 : ℝ)⁻¹ ∧
      Metric.ball (0 : E2) (1 / 2) ⊆ Q ∧ ConvexOn ℝ Q f ∧ IsLocalL0L1Smooth 1 1 f ∧
      IsL0L1Smooth 1 1 f ∧ (∀ z : E2, DifferentiableAt ℝ f z) ∧
      IsMinOn f Q 0 ∧ TauCeti.IsPolyakLojasiewicz 1 (f 0) f (gradient f) ∧
      IsAdaptL0L1FWTraj Q f 3 10 10 x s L₀In L₁In L₀Out L₁Out nChecks togIn ∧
      (1 / 2 : ℝ) ≤ ‖gradient f (x 0)‖ ∧ f (x 0) - f 0 = 1 / 8 ∧
      (1 / 16 : ℝ) < f (x 1) - f 0 := by
  intro E2 Q f e₀
  obtain ⟨he₀', hgrad, hf_conv, hf_loc, hf_sm⟩ :=
    quad_closedBall_facts 2 (a := 1) (L₁ := 1) one_pos zero_le_one
  have he₀ : ‖e₀‖ = 1 := he₀'; let x₀ : E2 := (1 / 2 : ℝ) • e₀
  obtain ⟨x, s, L₀In, L₁In, L₀Out, L₁Out, nChecks, togIn, hx0, htraj⟩ :=
    exists_isAdaptL0L1FWTraj_of_isCompact (convex_closedBall 0 1) (isCompact_closedBall 0 1)
      (by rw [Metric.mem_closedBall, dist_zero_right, show ‖x₀‖ = 1 / 2 by
            simp [x₀, he₀, norm_smul]]; norm_num)
      hf_loc (by norm_num : (2 : ℝ) < 3) (by norm_num : (0 : ℝ) < 10) (by norm_num : (0 : ℝ) < 10)
  have hsc : IsStronglyConvexSet Q (8 : ℝ)⁻¹ := by
    simpa [Q] using isStronglyConvexSet_closedBall (E := E2) 0 (R := 1) one_pos
  have hgrad0 : gradient f (x 0) = (1 / 2 : ℝ) • e₀ := by rw [hx0, (hgrad x₀).gradient, one_smul]
  have hgn0 : ‖gradient f (x 0)‖ = 1 / 2 := by rw [hgrad0, norm_smul, he₀]; norm_num
  have hs0 : s 0 = -e₀ := hsc.eq_of_isMinOn_inner (norm_pos_iff.1 (by rw [hgn0]; norm_num))
    (htraj.s_mem 0) (htraj.isLMO 0) (by rw [Metric.mem_closedBall, dist_zero_right, norm_neg, he₀])
    (fun y hy ↦ by
      rw [Metric.mem_closedBall, dist_zero_right] at hy
      change ⟪gradient f (x 0), -e₀⟫_ℝ ≤ ⟪gradient f (x 0), y⟫_ℝ
      rw [hgrad0, inner_smul_left, inner_smul_left, RCLike.conj_to_real, inner_neg_right,
        real_inner_self_eq_norm_sq, he₀]
      have hcs : -⟪e₀, y⟫_ℝ ≤ 1 := ((inner_neg_left _ _).symm.trans_le
        (real_inner_le_norm _ _)).trans (by rw [norm_neg, he₀, one_mul]; exact hy)
      linarith)
  have hstep_sub : s 0 - x 0 = -(3 / 2 : ℝ) • e₀ := by rw [hs0, hx0]; simp only [x₀]; module
  have hnorm_d : ‖s 0 - x 0‖ = 3 / 2 := by rw [hstep_sub, norm_smul, he₀]; norm_num
  have hinner0 : ⟪gradient f (x 0), s 0 - x 0⟫_ℝ = -(3 / 4 : ℝ) := by
    rw [hgrad0, hstep_sub, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, he₀]; norm_num
  have hpass0 : adaptCheckPasses f (x 0) (s 0) (adaptDivL₀ 10 10 (1 / 2) 3)
      (adaptDivL₁ 10 10 (1 / 2) 3) :=
    adaptCheckPasses_of_isLocalL0L1Smooth hf_loc (by rw [adaptDivL₀_def]; norm_num)
      (by rw [adaptDivL₁_def]; norm_num) (by rw [adaptDivL₀_def]; norm_num)
      (by rw [adaptDivL₁_def]; norm_num) (by linarith)
  obtain ⟨t, _, _, hfail, hL₀o, hL₁o, _, _, _, hx1⟩ := htraj.step_spec 0
  have ht0 : t = 0 := by
    by_contra hne; exact hfail 0 (Nat.pos_of_ne_zero hne) (by
      change adaptCheckPasses f (x 0) (s 0) _ _
      rwa [adaptInnerTrace_zero, htraj.L₀In_zero, htraj.L₁In_zero, hgn0])
  have ha0 : L₀Out 0 + L₁Out 0 * ‖gradient f (x 0)‖ = 30 / 11 + 3 / 2 := by
    rw [hL₀o, hL₁o, ht0, adaptInnerTrace_zero]; change adaptDivL₀ (L₀In 0) (L₁In 0)
      ‖gradient f (x 0)‖ 3 + adaptDivL₁ (L₀In 0) (L₁In 0) ‖gradient f (x 0)‖ 3 *
        ‖gradient f (x 0)‖ = _
    rw [htraj.L₀In_zero, htraj.L₁In_zero, hgn0, adaptDivL₀_def, adaptDivL₁_def]; norm_num
  have hα_le : adaptStepSize f (L₀Out 0) (L₁Out 0) (x 0) (s 0) ≤ 1 / 12 := by
    rw [adaptStepSize_def, hinner0, hnorm_d, ha0]
    exact (min_le_right _ _).trans ((div_le_div_iff₀ (by positivity [Real.exp_pos 1])
      (by norm_num)).2 (by linarith [Real.exp_one_gt_d9]))
  have hα_nn := adaptStepSize_nonneg_of_isLMO
    (htraj.pos_L₀Out (by norm_num) (by norm_num) (by norm_num) 0).le
    (htraj.pos_L₁Out (by norm_num) (by norm_num) (by norm_num) 0).le htraj.x0_mem (htraj.isLMO 0)
  have hfx1 : (1 / 16 : ℝ) < f (x 1) - f 0 := by
    set α := adaptStepSize f (L₀Out 0) (L₁Out 0) (x 0) (s 0)
    have hn1 : ‖x 1‖ = |(1 / 2 : ℝ) - (3 / 2 : ℝ) * α| := by
      rw [show x 1 = ((1 / 2 : ℝ) - (3 / 2 : ℝ) * α) • e₀ by
        rw [hx1, hstep_sub, hx0]; simp only [x₀]; module, norm_smul, he₀, mul_one, Real.norm_eq_abs]
    rw [show f (x 1) - f 0 = (1 / 2 : ℝ) * ((1 / 2 : ℝ) - (3 / 2 : ℝ) * α) ^ 2 by
      simp only [f, hn1, norm_zero, sq_abs]; ring]; nlinarith
  have h0_le : ∀ z : E2, f 0 ≤ f z := fun z ↦ by
    simp only [f, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
  refine ⟨x, s, L₀In, L₁In, L₀Out, L₁Out, nChecks, togIn, hx0, convex_closedBall 0 1,
    isCompact_closedBall 0 1, hsc, Metric.ball_subset_closedBall.trans
      (Metric.closedBall_subset_closedBall (by norm_num)), hf_conv.subset (subset_univ _)
      (convex_closedBall 0 1), hf_loc, hf_sm, fun z ↦ (hgrad z).differentiableAt, fun z _ ↦ h0_le z,
    ⟨one_pos, fun z ↦ ⟨h0_le z, by rw [(hgrad z).gradient, one_smul]; simp only [f, norm_zero]
                                   ring_nf; exact le_rfl⟩⟩,
    htraj, by rw [hgn0], by simp only [f, hx0, x₀, norm_smul, he₀, norm_zero]; norm_num, hfx1⟩

private lemma min_half_prod_le {a b : ℝ} {f : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : ℕ → EuclideanSpace ℝ (Fin 2)} {L₀Out L₁Out : ℕ → ℝ} :
    min (1 / 2 : ℝ) a ^ adaptLargeGradCount f x L₀Out L₁Out 1 *
      min (1 / 2 : ℝ) b ^ adaptSmallGradCount f x L₀Out L₁Out 1 ≤ 1 / 2 := by
  rw [adaptLargeGradCount_succ, adaptSmallGradCount_succ, adaptLargeGradCount_zero,
    adaptSmallGradCount_zero]
  by_cases h : L₀Out 0 ≤ L₁Out 0 * ‖gradient f (x 0)‖ <;> [simp [h, not_lt.2 h];
    simp [h, lt_of_not_ge h]]

/-- **Counterexample to the adaptive strongly-convex-set rate with `min (1 / 2) (...)`:**
on `EuclideanSpace ℝ (Fin 2)` with `Q = closedBall 0 1` (`lam = 1 / 8`), `f x = (1 / 2) * ‖x‖ ^ 2`,
`x₀ = (1 / 2) • e₀`, `c = 1 / 2`, `rho = 3`, `L₀₀ = L₁₀ = 10`, all hypotheses hold at `n = 1`
yet `f (x 1) - f 0` strictly exceeds the bound with `min (1 / 2) (...)`. -/
theorem exists_adapt_not_claimed_corollary1 :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (L₀ L₁ rho L₀₀ L₁₀ lam c : ℝ) (xStar : EuclideanSpace ℝ (Fin 2))
      (x s : ℕ → EuclideanSpace ℝ (Fin 2)) (L₀In L₁In L₀Out L₁Out : ℕ → ℝ)
      (nChecks : ℕ → ℕ) (togIn : ℕ → Bool),
      Convex ℝ Q ∧ IsCompact Q ∧ IsStronglyConvexSet Q lam ∧ ConvexOn ℝ Q f ∧
        IsLocalL0L1Smooth L₀ L₁ f ∧ IsL0L1Smooth L₀ L₁ f ∧ (∀ z, DifferentiableAt ℝ f z) ∧
        xStar ∈ Q ∧ IsMinOn f Q xStar ∧ 0 < c ∧ (∀ i < 1, c ≤ ‖gradient f (x i)‖) ∧
        2 < rho ∧ 0 < L₀₀ ∧ 0 < L₁₀ ∧
        IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn ∧
        (f (x 0) - f xStar) *
          (min (1 / 2) (1 - lam / (2 * Real.exp 1 * L₁RunMax L₁Out 1))) ^
            adaptLargeGradCount f x L₀Out L₁Out 1 *
          (min (1 / 2) (1 - lam * c / (2 * Real.exp 1 * L₀RunMax L₀Out 1))) ^
            adaptSmallGradCount f x L₀Out L₁Out 1 < f (x 1) - f xStar := by
  obtain ⟨x, s, L₀In, L₁In, L₀Out, L₁Out, nChecks, togIn, _, hQ, hcomp, hsc, _, hf_conv, hf_loc,
    hf_sm, hf_diff, hmin, _, htraj, hgrad_lb, hfx0, hfx1⟩ := fin2_quad_witness
  refine ⟨_, _, 1, 1, 3, 10, 10, (8 : ℝ)⁻¹, 1 / 2, 0, x, s, L₀In, L₁In, L₀Out, L₁Out,
    nChecks, togIn, hQ, hcomp, hsc, hf_conv, hf_loc, hf_sm, hf_diff,
    Metric.mem_closedBall_self zero_le_one, hmin, by norm_num,
    fun i hi ↦ (by omega : i = 0) ▸ hgrad_lb, by norm_num, by norm_num, by norm_num, htraj, ?_⟩
  rw [hfx0, mul_assoc]; linarith [min_half_prod_le (f := fun z : EuclideanSpace ℝ (Fin 2) ↦
    (1 / 2) * ‖z‖ ^ 2) (x := x) (L₀Out := L₀Out) (L₁Out := L₁Out)
    (a := 1 - (8 : ℝ)⁻¹ / (2 * Real.exp 1 * L₁RunMax L₁Out 1))
    (b := 1 - (8 : ℝ)⁻¹ * (1 / 2) / (2 * Real.exp 1 * L₀RunMax L₀Out 1))]

/-- **Counterexample to the adaptive Polyak–Łojasiewicz rate with `min (1 / 2) (...)`:**
on `EuclideanSpace ℝ (Fin 2)` with `Q = closedBall 0 1`, `ball 0 (1 / 2) ⊆ Q`,
`f x = (1 / 2) * ‖x‖ ^ 2` (`μ = 1`), `rho = 3`, `L₀₀ = L₁₀ = 10`, `f (x 1) - f 0`
strictly exceeds the bound with `min (1 / 2) (...)`. -/
theorem exists_adapt_not_claimed_corollary2 :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (L₀ L₁ rho L₀₀ L₁₀ r μ : ℝ) (xStar : EuclideanSpace ℝ (Fin 2))
      (x s : ℕ → EuclideanSpace ℝ (Fin 2)) (L₀In L₁In L₀Out L₁Out : ℕ → ℝ)
      (nChecks : ℕ → ℕ) (togIn : ℕ → Bool),
      Convex ℝ Q ∧ IsCompact Q ∧ 0 < r ∧ Metric.ball xStar r ⊆ Q ∧ ConvexOn ℝ Q f ∧
        IsLocalL0L1Smooth L₀ L₁ f ∧ IsL0L1Smooth L₀ L₁ f ∧ (∀ z, DifferentiableAt ℝ f z) ∧
        TauCeti.IsPolyakLojasiewicz μ (f xStar) f (gradient f) ∧
        2 < rho ∧ 0 < L₀₀ ∧ 0 < L₁₀ ∧
        IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn ∧
        (f (x 0) - f xStar) *
          (min (1 / 2) (1 - r / (4 * Real.exp 1 * L₁RunMax L₁Out 1 * Metric.diam Q ^ 2))) ^
            adaptLargeGradCount f x L₀Out L₁Out 1 *
          (min (1 / 2) (1 - r ^ 2 * μ / (2 * Real.exp 1 * L₀RunMax L₀Out 1 * Metric.diam Q ^ 2))) ^
            adaptSmallGradCount f x L₀Out L₁Out 1 < f (x 1) - f xStar := by
  obtain ⟨x, s, L₀In, L₁In, L₀Out, L₁Out, nChecks, togIn, _, hQ, hcomp, _, hball, hf_conv, hf_loc,
    hf_sm, hf_diff, _, hpl, htraj, _, hfx0, hfx1⟩ := fin2_quad_witness
  refine ⟨_, _, 1, 1, 3, 10, 10, 1 / 2, 1, 0, x, s, L₀In, L₁In, L₀Out, L₁Out, nChecks,
    togIn, hQ, hcomp, by norm_num, hball, hf_conv, hf_loc, hf_sm, hf_diff, hpl, by norm_num,
    by norm_num, by norm_num, htraj, ?_⟩
  rw [hfx0, mul_assoc]; linarith [min_half_prod_le (f := fun z : EuclideanSpace ℝ (Fin 2) ↦
    (1 / 2) * ‖z‖ ^ 2) (x := x) (L₀Out := L₀Out) (L₁Out := L₁Out)
    (a := 1 - (1 / 2 : ℝ) / (4 * Real.exp 1 * L₁RunMax L₁Out 1 *
      Metric.diam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2))
    (b := 1 - (1 / 2 : ℝ) ^ 2 * 1 / (2 * Real.exp 1 * L₀RunMax L₀Out 1 *
      Metric.diam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 1) ^ 2))]

/-- **Joint concrete 2D non-tautology witness** simultaneously realizing all hypotheses and
repaired conclusions of `IsAdaptL0L1FWTraj`, `sum_checks_le`, `descent_le`,
`linear_rate_of_isStronglyConvexSet`, and `linear_rate_of_isPolyakLojasiewicz` on
`EuclideanSpace ℝ (Fin 2)`. -/
theorem exists_adaptive_witness_fin2 :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (L₀ L₁ rho L₀₀ L₁₀ lam c r μ : ℝ) (xStar : EuclideanSpace ℝ (Fin 2))
      (x s : ℕ → EuclideanSpace ℝ (Fin 2)) (L₀In L₁In L₀Out L₁Out : ℕ → ℝ)
      (nChecks : ℕ → ℕ) (togIn : ℕ → Bool),
      Convex ℝ Q ∧ IsCompact Q ∧ IsStronglyConvexSet Q lam ∧ 0 < r ∧ Metric.ball xStar r ⊆ Q ∧
        ConvexOn ℝ Q f ∧ IsLocalL0L1Smooth L₀ L₁ f ∧ IsL0L1Smooth L₀ L₁ f ∧
        xStar ∈ Q ∧ IsMinOn f Q xStar ∧ 0 < c ∧ (∀ i < 1, c ≤ ‖gradient f (x i)‖) ∧
        TauCeti.IsPolyakLojasiewicz μ (f xStar) f (gradient f) ∧
        2 < rho ∧ 0 < L₀₀ ∧ 0 < L₁₀ ∧
        IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn ∧
        (∑ i ∈ Finset.range 1, (nChecks i : ℝ) ≤
          (1 : ℕ) * (1 + 2 * Real.log (rho + 1) / Real.log (rho - 1)) + 1 +
            2 / Real.log (rho - 1) *
              Real.log (max 1 (max (rho * L₀ / L₀₀) (rho * L₁ / L₁₀)))) ∧
        (f (x 1) - f (x 0) ≤
          (⟪gradient f (x 0), s 0 - x 0⟫_ℝ / 2) *
            adaptStepSize f (L₀Out 0) (L₁Out 0) (x 0) (s 0)) ∧
        (f (x 1) - f xStar ≤
          (f (x 0) - f xStar) *
            (max (1 / 2) (1 - lam / (2 * Real.exp 1 * L₁RunMax L₁Out 1))) ^
              adaptLargeGradCount f x L₀Out L₁Out 1 *
            (max (1 / 2) (1 - lam * c / (2 * Real.exp 1 * L₀RunMax L₀Out 1))) ^
              adaptSmallGradCount f x L₀Out L₁Out 1) ∧
        (f (x 1) - f xStar ≤
          (f (x 0) - f xStar) *
            (max (1 / 2) (1 - r / (4 * Real.exp 1 * L₁RunMax L₁Out 1 * Metric.diam Q ^ 2))) ^
              adaptLargeGradCount f x L₀Out L₁Out 1 *
            (max (1 / 2)
              (1 - r ^ 2 * μ / (2 * Real.exp 1 * L₀RunMax L₀Out 1 * Metric.diam Q ^ 2))) ^
              adaptSmallGradCount f x L₀Out L₁Out 1) := by
  obtain ⟨x, s, L₀In, L₁In, L₀Out, L₁Out, nChecks, togIn, _, hQ, hcomp, hsc, hball, hf_conv,
    hf_loc, hf_sm, hf_diff, hmin, hpl, htraj, hgrad_lb, _, _⟩ := fin2_quad_witness
  exact ⟨_, _, 1, 1, 3, 10, 10, (8 : ℝ)⁻¹, 1 / 2, 1 / 2, 1, 0, x, s, L₀In, L₁In, L₀Out,
    L₁Out, nChecks, togIn, hQ, hcomp, hsc, by norm_num, hball, hf_conv, hf_loc, hf_sm,
    Metric.mem_closedBall_self zero_le_one, hmin, by norm_num,
    fun i hi ↦ (by omega : i = 0) ▸ hgrad_lb, hpl, by norm_num, by norm_num, by norm_num, htraj,
    htraj.sum_checks_le hQ hf_loc (by norm_num) (by norm_num) (by norm_num) 1,
    htraj.descent_le hQ (by norm_num) (by norm_num) (by norm_num) 0,
    htraj.linear_rate_of_isStronglyConvexSet hQ hsc hf_conv (fun i _ ↦ hf_diff (x i))
      (Metric.mem_closedBall_self zero_le_one) hmin (by norm_num)
      (fun i hi ↦ (by omega : i = 0) ▸ hgrad_lb) (by norm_num) (by norm_num) (by norm_num),
    htraj.linear_rate_of_isPolyakLojasiewicz hQ hcomp.isBounded (by norm_num) hball hf_conv
      (fun i _ ↦ hf_diff (x i)) hpl (by norm_num) (by norm_num) (by norm_num)⟩

end CounterexamplesAndWitnesses

end Papers.arxiv_2510_16468

end
