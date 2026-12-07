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
public import Papers.arxiv_2510_16468.FixedStepsize
public import Papers.arxiv_2510_16468.Smoothness
public import Papers.arxiv_2510_16468.StronglyConvexSet

import Papers.arxiv_2510_16468.AdaptiveSteps
import Papers.arxiv_2510_16468.Geometry
import Mathlib.Analysis.Complex.ExponentialBounds
import TauCeti.Analysis.Calculus.Gradient

/-!
# Adaptive $(L_0, L_1)$-Frank–Wolfe Corollaries: True-Regime Counterexamples

Refutation witnesses showing that in Section 4 Corollaries 1–2 of A. A. Vyguzov and
F. S. Stonyakin, *Frank-Wolfe Algorithms for $(L_0, L_1)$-smooth functions* (`arXiv:2510.16468v5`,
`FW_L0,L1.tex`), partitioning iterations `T, K` by the unknown true smoothness parameters
`(L₀, L₁)` (`largeGradCount L₀ L₁` / `smallGradCount L₀ L₁`) rather than the active adaptive
parameters `(L₀Out k, L₁Out k)` fails strictly on concrete convex compact domains in
`EuclideanSpace ℝ (Fin 2)`.

## Main declarations

- `Papers.arxiv_2510_16468.exists_adapt_max_true_regime_not_corollary1`: counterexample on the
  closed unit disk `Metric.closedBall 0 1` in `EuclideanSpace ℝ (Fin 2)` with a linear objective
  `x ↦ ⟪e₀, x⟫_ℝ` when `T, K` use the true `(L₀, L₁) = (1 / 100, 1)`.
- `Papers.arxiv_2510_16468.exists_adapt_max_true_regime_not_corollary2`: counterexample on
  `Metric.closedBall 0 2` in `EuclideanSpace ℝ (Fin 2)` with `f x = (1 / 2) * ‖x‖ ^ 2` and
  interior ball `Metric.ball 0 1` when `T, K` use the true `(L₀, L₁) = (1, 1)`.

## Source correspondence

- Section 4, Corollary 1 (`FW_L0,L1.tex`, lines 640–648, `arXiv:2510.16468v5`):
  `Papers.arxiv_2510_16468.exists_adapt_max_true_regime_not_corollary1`.
- Section 4, Corollary 2 (`FW_L0,L1.tex`, lines 651–660, `arXiv:2510.16468v5`):
  `Papers.arxiv_2510_16468.exists_adapt_max_true_regime_not_corollary2`.
  Both corollaries classify iterations `T, K` via the unknown global constants `(L₀, L₁)`
  (`L₀ ≤ L₁ * ‖∇ f(x_k)‖` vs `L₀ > L₁ * ‖∇ f(x_k)‖`) while bounding the contraction rates with
  the running maxima `(L₀RunMax, L₁RunMax)` of the adaptive parameters `(L₀Out, L₁Out)`. When
  `L₀Out 0` significantly exceeds `L₀` and `L₁Out 0` is smaller than `L₁`, a step classified as
  large-gradient under `(L₀, L₁)` actually takes a small step size governed by `L₀Out 0`,
  violating the `max`-form `(T, K)` inequality (`exists_adapt_max_true_regime_not_corollary1`,
  `exists_adapt_max_true_regime_not_corollary2`).
-/

public section

namespace Papers.arxiv_2510_16468

open Optimization Metric Set
open scoped InnerProductSpace RealInnerProductSpace

section AdaptiveErrataHelpers

private lemma norm_single_zero_fin2_err :
    ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ = 1 := by
  have hsq : ‖EuclideanSpace.single (0 : Fin 2) (1 : ℝ)‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp
  nlinarith [norm_nonneg (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))]

private lemma inner_single_zero_self_err :
    ⟪EuclideanSpace.single (0 : Fin 2) (1 : ℝ),
      EuclideanSpace.single (0 : Fin 2) (1 : ℝ)⟫_ℝ = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_single_zero_fin2_err, one_pow]

private lemma L₀RunMax_one (u : ℕ → ℝ) : L₀RunMax u 1 = u 0 := by
  rw [L₀RunMax_def]
  simp only [one_ne_zero, ↓reduceDIte, Finset.range_one, Finset.sup'_singleton]

private lemma L₁RunMax_one (u : ℕ → ℝ) : L₁RunMax u 1 = u 0 := by
  rw [L₁RunMax_def]
  simp only [one_ne_zero, ↓reduceDIte, Finset.range_one, Finset.sup'_singleton]

private lemma gradCount_one_of_le_err {E : Type*} [Norm E] {L₀ L₁ : ℝ} {g : ℕ → E}
    (h : L₀ ≤ L₁ * ‖g 0‖) : largeGradCount L₀ L₁ g 1 = 1 ∧ smallGradCount L₀ L₁ g 1 = 0 := by
  rw [show (1 : ℕ) = 0 + 1 from rfl, largeGradCount_succ_of_le h, largeGradCount_zero,
    smallGradCount_succ_of_le h, smallGradCount_zero]
  exact ⟨rfl, rfl⟩

private lemma max_half_of_lt_half {a : ℝ} (ha : a < 1 / 2) : max (1 / 2) (1 - a) = 1 - a :=
  max_eq_right (by linarith)

private lemma diam_closedBall_two_fin2 :
    Metric.diam (Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2) = 4 := by
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) 1
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_fin2_err
  refine le_antisymm ?_ ?_
  · refine Metric.diam_le_of_forall_dist_le (by norm_num) fun a ha b hb ↦ ?_
    rw [Metric.mem_closedBall, dist_zero_right] at ha hb
    rw [dist_eq_norm]
    exact (norm_sub_le a b).trans (by linarith)
  · have hmem1 : (2 : ℝ) • e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      simp [Metric.mem_closedBall, dist_zero_right, norm_smul, he₀]
    have hmem2 : (-2 : ℝ) • e₀ ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) 2 := by
      simp [Metric.mem_closedBall, dist_zero_right, norm_smul, he₀]
    have hdist : dist ((2 : ℝ) • e₀) ((-2 : ℝ) • e₀) = 4 := by
      rw [dist_eq_norm, show (2 : ℝ) • e₀ - (-2 : ℝ) • e₀ = (4 : ℝ) • e₀ by module,
        norm_smul, Real.norm_of_nonneg (by norm_num), he₀, mul_one]
    exact hdist ▸ Metric.dist_le_diam_of_mem (isCompact_closedBall 0 2).isBounded hmem1 hmem2

end AdaptiveErrataHelpers

/-- **True-regime counterexample to the `max`-repaired strongly-convex-set adaptive rate.**
On `EuclideanSpace ℝ (Fin 2)` with `Q = Metric.closedBall 0 1` (`lam = 1 / 8`), linear objective
`f x = ⟪e₀, x⟫_ℝ`, true smoothness constants `(L₀, L₁) = (1 / 100, 1)`, `c = 1 / 2`, `rho = 3`,
`L₀₀ = 100`, `L₁₀ = 1`, and `x 0 = 0`, all standing and local assumptions hold
(`L₀ ≤ L₁ * ‖gradient f (x 0)‖` gives `largeGradCount = 1`, `smallGradCount = 0`), yet the
`max (1 / 2) ...` bound evaluated with the true-constant step counts strictly underestimates
`f (x 1) - f xStar`. -/
theorem exists_adapt_max_true_regime_not_corollary1 :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (L₀ L₁ rho L₀₀ L₁₀ lam c : ℝ) (xStar : EuclideanSpace ℝ (Fin 2))
      (x s : ℕ → EuclideanSpace ℝ (Fin 2)) (L₀In L₁In L₀Out L₁Out : ℕ → ℝ)
      (nChecks : ℕ → ℕ) (togIn : ℕ → Bool),
      0 < L₀ ∧ 0 < L₁ ∧ Convex ℝ Q ∧ IsCompact Q ∧ IsStronglyConvexSet Q lam ∧
        ConvexOn ℝ Q f ∧ IsLocalL0L1Smooth L₀ L₁ f ∧ IsL0L1Smooth L₀ L₁ f ∧
        (∀ z, DifferentiableAt ℝ f z) ∧ xStar ∈ Q ∧ IsMinOn f Q xStar ∧
        f xStar < f (x 0) ∧ 0 < c ∧ (∀ z, c < ‖gradient f z‖) ∧
        (∀ i < 1, c ≤ ‖gradient f (x i)‖) ∧ 2 < rho ∧ 0 < L₀₀ ∧ 0 < L₁₀ ∧
        IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn ∧
        (f (x 0) - f xStar) *
          (max (1 / 2) (1 - lam / (2 * Real.exp 1 * L₁RunMax L₁Out 1))) ^
            largeGradCount L₀ L₁ (fun i ↦ gradient f (x i)) 1 *
          (max (1 / 2) (1 - lam * c / (2 * Real.exp 1 * L₀RunMax L₀Out 1))) ^
            smallGradCount L₀ L₁ (fun i ↦ gradient f (x i)) 1 < f (x 1) - f xStar := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let e₀ : E2 := EuclideanSpace.single (0 : Fin 2) 1
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_fin2_err
  let Q : Set E2 := Metric.closedBall 0 1
  let f : E2 → ℝ := fun y ↦ ⟪e₀, y⟫_ℝ
  let L₀ : ℝ := 1 / 100; let L₁ : ℝ := 1; let rho : ℝ := 3
  let L₀₀ : ℝ := 100; let L₁₀ : ℝ := 1
  let lam : ℝ := 1 / 8; let c : ℝ := 1 / 2; let xStar : E2 := -e₀
  have hgrad : ∀ y : E2, gradient f y = e₀ := fun y ↦ (hasGradientAt_iff_hasFDerivAt.2
    ((innerSL ℝ e₀).hasFDerivAt.congr_fderiv (by ext v; simp))).gradient
  have hconv_univ : ConvexOn ℝ univ f := ⟨convex_univ, fun u _ v _ a b _ _ _ ↦ by
    simp only [f, smul_eq_mul, inner_add_right, inner_smul_right]; ring_nf; rfl⟩
  have hconv_Q : ConvexOn ℝ Q f := hconv_univ.subset (subset_univ Q) (convex_closedBall 0 1)
  have hf_loc0 : IsLocalL0L1Smooth 0 0 f := IsLocalL0L1Smooth.of_lipschitz_grad le_rfl le_rfl
    (innerSL ℝ e₀).differentiable (fun u v ↦ by simp only [hgrad, sub_self, norm_zero, zero_mul,
      le_rfl])
  have hf_loc : IsLocalL0L1Smooth L₀ L₁ f := hf_loc0.mono (by norm_num [L₀]) (by norm_num [L₁])
  have hf_sm : IsL0L1Smooth L₀ L₁ f := isL0L1Smooth_of_lipschitz_grad hconv_univ
    (innerSL ℝ e₀).differentiable (fun u v ↦ by simp only [hgrad, sub_self, norm_zero]; positivity)
    (by norm_num [L₁])
  have hsc : IsStronglyConvexSet Q lam := by
    simpa [lam, Q] using isStronglyConvexSet_closedBall (0 : E2) one_pos
  have hxStar : xStar ∈ Q := by simp [Q, xStar, he₀]
  have hmin : IsMinOn f Q xStar := fun z hz ↦ by
    have hcs : |⟪e₀, z⟫_ℝ| ≤ 1 :=
      (abs_real_inner_le_norm e₀ z).trans (by rw [he₀, one_mul]; simpa [Q] using hz)
    have hval : f xStar = -1 := by
      simp [f, xStar, inner_neg_right, he₀]
    simpa [f, hval] using (abs_le.1 hcs).1
  obtain ⟨x, s, L₀In, L₁In, L₀Out, L₁Out, nChecks, togIn, hx0, htraj⟩ :=
    exists_isAdaptL0L1FWTraj_of_isCompact (L₀ := L₀) (L₁ := L₁) (rho := rho)
      (L₀₀ := L₀₀) (L₁₀ := L₁₀) (convex_closedBall 0 1)
      (isCompact_closedBall 0 1) (Metric.mem_closedBall_self zero_le_one) hf_loc
      (by norm_num [rho]) (by norm_num [L₀₀]) (by norm_num [L₁₀])
  have hgn0 : ‖gradient f (x 0)‖ = 1 := by rw [hgrad (x 0), he₀]
  obtain ⟨t, _, _, hfail, hL₀o, hL₁o, _, _, _, hx1⟩ := htraj.step_spec 0
  have hs0 : s 0 = -e₀ := hsc.eq_of_isMinOn_inner (norm_pos_iff.1 (by rw [hgn0]; exact one_pos))
    (htraj.s_mem 0) (htraj.isLMO 0) hxStar fun y hy ↦ by
      change ⟪gradient f (x 0), -e₀⟫_ℝ ≤ ⟪gradient f (x 0), y⟫_ℝ
      simpa [hgrad (x 0), f, xStar] using hmin hy
  have hd0 : s 0 - x 0 = -e₀ := by rw [hs0, hx0, sub_zero]
  have hinner0 : ⟪gradient f (x 0), s 0 - x 0⟫_ℝ = -1 := by
    rw [hgrad (x 0), hd0, inner_neg_right, inner_single_zero_self_err]
  have hdivL₀ : adaptDivL₀ L₀₀ L₁₀ 1 rho = 10100 / 403 := by
    rw [adaptDivL₀_def]; norm_num [L₀₀, L₁₀, rho]
  have hdivL₁ : adaptDivL₁ L₀₀ L₁₀ 1 rho = 101 / 304 := by
    rw [adaptDivL₁_def]; norm_num [L₀₀, L₁₀, rho]
  have hpass0 : adaptCheckPasses f (x 0) (s 0) (adaptDivL₀ L₀₀ L₁₀ 1 rho)
      (adaptDivL₁ L₀₀ L₁₀ 1 rho) :=
    adaptCheckPasses_of_isLocalL0L1Smooth hf_loc0 (by rw [hdivL₀]; norm_num)
      (by rw [hdivL₁]; norm_num) (by rw [hdivL₀]; norm_num) (by rw [hdivL₁]; norm_num)
      (by linarith [hinner0])
  have ht0 : t = 0 := by
    by_contra hne
    exact hfail 0 (Nat.pos_of_ne_zero hne) (by
      rwa [adaptInnerTrace_zero, htraj.L₀In_zero, htraj.L₁In_zero, hgn0])
  have hL₀Out0 : L₀Out 0 = 10100 / 403 := by
    rw [hL₀o, ht0, adaptInnerTrace_zero]
    change adaptDivL₀ (L₀In 0) (L₁In 0) ‖gradient f (x 0)‖ rho = _
    rw [htraj.L₀In_zero, htraj.L₁In_zero, hgn0, hdivL₀]
  have hL₁Out0 : L₁Out 0 = 101 / 304 := by
    rw [hL₁o, ht0, adaptInnerTrace_zero]
    change adaptDivL₁ (L₀In 0) (L₁In 0) ‖gradient f (x 0)‖ rho = _
    rw [htraj.L₀In_zero, htraj.L₁In_zero, hgn0, hdivL₁]
  have hexp_gt2 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  have ha0 : L₀Out 0 + L₁Out 0 * ‖gradient f (x 0)‖ = 10100 / 403 + 101 / 304 := by
    rw [hL₀Out0, hL₁Out0, hgn0, mul_one]
  have hα0 : adaptStepSize f (L₀Out 0) (L₁Out 0) (x 0) (s 0) =
      1 / ((10100 / 403 + 101 / 304) * Real.exp 1) := by
    rw [adaptStepSize_def, hinner0, ha0, hd0, norm_neg, he₀, one_pow, mul_one, neg_neg,
      min_eq_right (div_le_one_of_le₀ (by nlinarith) (by positivity))]
  have hx0_val : f (x 0) = 0 := by simp [f, hx0]
  have hxStar_val : f xStar = -1 := by simp [f, xStar, inner_neg_right, he₀]
  have hx1_val : f (x 1) = -1 / ((10100 / 403 + 101 / 304) * Real.exp 1) := by
    rw [hx1, hα0, hd0, hx0, zero_add]
    simp only [f, inner_smul_right, inner_neg_right, real_inner_self_eq_norm_sq, he₀]
    ring
  obtain ⟨hlcnt, hscnt⟩ := gradCount_one_of_le_err (L₀ := L₀) (L₁ := L₁)
    (g := fun i ↦ gradient f (x i)) (by rw [hgn0]; norm_num [L₀, L₁])
  have hmax_eq : max (1 / 2) (1 - lam / (2 * Real.exp 1 * L₁RunMax L₁Out 1)) =
      1 - 19 / (101 * Real.exp 1) := by
    rw [L₁RunMax_one, hL₁Out0, show lam / (2 * Real.exp 1 * (101 / 304)) =
      19 / (101 * Real.exp 1) by simp only [lam]; ring]
    exact max_half_of_lt_half ((div_lt_iff₀ (by positivity)).2 (by linarith))
  refine ⟨Q, f, L₀, L₁, rho, L₀₀, L₁₀, lam, c, xStar, x, s, L₀In, L₁In, L₀Out,
    L₁Out, nChecks, togIn, by norm_num [L₀], by norm_num [L₁], convex_closedBall 0 1,
    isCompact_closedBall 0 1, hsc, hconv_Q, hf_loc, hf_sm, fun z ↦ (innerSL ℝ e₀).differentiableAt,
    hxStar, hmin, by linarith, by norm_num [c], fun z ↦ by rw [hgrad z, he₀]; norm_num [c],
    fun i _ ↦ by rw [hgrad (x i), he₀]; norm_num [c], by norm_num [rho], by norm_num [L₀₀],
    by norm_num [L₁₀], htraj, ?_⟩
  rw [hlcnt, hscnt, pow_one, pow_zero, mul_one, hmax_eq, hx0_val, hxStar_val, hx1_val]
  have hdiv_lt : 1 / ((10100 / 403 + 101 / 304) * Real.exp 1) < 19 / (101 * Real.exp 1) := by
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  rw [sub_neg_eq_add, zero_add, one_mul, sub_neg_eq_add, neg_div]
  linarith

/-- **True-regime counterexample to the `max`-repaired Polyak–Łojasiewicz adaptive rate.**
On `EuclideanSpace ℝ (Fin 2)` with `Q = Metric.closedBall 0 2`, `xStar = 0`, `r = 1`,
`f x = (1 / 2) * ‖x‖ ^ 2` (`mu = 1`), true smoothness constants `(L₀, L₁) = (1, 1)`, `rho = 3`,
`L₀₀ = 1000`, `L₁₀ = 1`, and `x 0 = (2 : ℝ) • e₀`, all standing and local assumptions hold
(`L₀ ≤ L₁ * ‖gradient f (x 0)‖` gives `largeGradCount = 1`, `smallGradCount = 0`), yet the
`max (1 / 2) ...` bound evaluated with the true-constant step counts strictly underestimates
`f (x 1) - f xStar`. -/
theorem exists_adapt_max_true_regime_not_corollary2 :
    ∃ (Q : Set (EuclideanSpace ℝ (Fin 2))) (f : EuclideanSpace ℝ (Fin 2) → ℝ)
      (L₀ L₁ rho L₀₀ L₁₀ r mu : ℝ) (xStar : EuclideanSpace ℝ (Fin 2))
      (x s : ℕ → EuclideanSpace ℝ (Fin 2)) (L₀In L₁In L₀Out L₁Out : ℕ → ℝ)
      (nChecks : ℕ → ℕ) (togIn : ℕ → Bool),
      0 < L₀ ∧ 0 < L₁ ∧ Convex ℝ Q ∧ IsCompact Q ∧ 0 < r ∧ Metric.ball xStar r ⊆ Q ∧
        ConvexOn ℝ Q f ∧ IsLocalL0L1Smooth L₀ L₁ f ∧ IsL0L1Smooth L₀ L₁ f ∧
        (∀ z, DifferentiableAt ℝ f z) ∧ xStar ∈ Q ∧ IsMinOn f Q xStar ∧
        f xStar < f (x 0) ∧ TauCeti.IsPolyakLojasiewicz mu (f xStar) f (gradient f) ∧
        2 < rho ∧ 0 < L₀₀ ∧ 0 < L₁₀ ∧
        IsAdaptL0L1FWTraj Q f rho L₀₀ L₁₀ x s L₀In L₁In L₀Out L₁Out nChecks togIn ∧
        (f (x 0) - f xStar) *
          (max (1 / 2) (1 - r / (4 * Real.exp 1 * L₁RunMax L₁Out 1 * Metric.diam Q ^ 2))) ^
            largeGradCount L₀ L₁ (fun i ↦ gradient f (x i)) 1 *
          (max (1 / 2)
            (1 - r ^ 2 * mu / (2 * Real.exp 1 * L₀RunMax L₀Out 1 * Metric.diam Q ^ 2))) ^
            smallGradCount L₀ L₁ (fun i ↦ gradient f (x i)) 1 < f (x 1) - f xStar := by
  let E2 := EuclideanSpace ℝ (Fin 2)
  let e₀ : E2 := EuclideanSpace.single (0 : Fin 2) 1
  have he₀ : ‖e₀‖ = 1 := norm_single_zero_fin2_err
  let Q : Set E2 := Metric.closedBall 0 2
  let f : E2 → ℝ := fun z ↦ (1 / 2 : ℝ) * ‖z‖ ^ 2
  let L₀ : ℝ := 1; let L₁ : ℝ := 1; let rho : ℝ := 3
  let L₀₀ : ℝ := 1000; let L₁₀ : ℝ := 1
  let r : ℝ := 1; let mu : ℝ := 1; let xStar : E2 := 0; let x₀ : E2 := (2 : ℝ) • e₀
  have hgrad_at : ∀ z : E2, HasGradientAt f z z := fun z ↦ by
    simpa [f, add_zero] using TauCeti.hasGradientAt_mul_norm_sq_add (E := E2) 1 0 z
  have hgrad : ∀ z : E2, gradient f z = z := fun z ↦ (hgrad_at z).gradient
  have hconv_univ : ConvexOn ℝ univ f :=
    ((convexOn_univ_norm (E := E2)).pow (fun _ _ ↦ norm_nonneg _) 2).smul (by positivity)
  have hconv_Q : ConvexOn ℝ Q f := hconv_univ.subset (subset_univ Q) (convex_closedBall 0 2)
  have hf_loc0 : IsLocalL0L1Smooth 1 0 f := IsLocalL0L1Smooth.of_lipschitz_grad zero_le_one le_rfl
    (fun z ↦ (hgrad_at z).differentiableAt) fun u v ↦ by rw [hgrad u, hgrad v, one_mul]
  have hf_loc : IsLocalL0L1Smooth L₀ L₁ f := hf_loc0.mono (by norm_num [L₀]) (by norm_num [L₁])
  have hf_sm : IsL0L1Smooth L₀ L₁ f := isL0L1Smooth_half_mul_norm_sq zero_le_one zero_le_one
  have hpl : TauCeti.IsPolyakLojasiewicz mu (f xStar) f (gradient f) := by
    refine ⟨one_pos, fun y ↦ ⟨by simp [f, xStar], ?_⟩⟩
    rw [hgrad y]
    simp [f, xStar, mu]
  have hball : Metric.ball xStar r ⊆ Q :=
    Metric.ball_subset_closedBall.trans (Metric.closedBall_subset_closedBall (by norm_num [r]))
  have hx₀_mem : x₀ ∈ Q := by simp [Q, x₀, norm_smul, he₀]
  obtain ⟨x, s, L₀In, L₁In, L₀Out, L₁Out, nChecks, togIn, hx0, htraj⟩ :=
    exists_isAdaptL0L1FWTraj_of_isCompact (L₀ := L₀) (L₁ := L₁) (rho := rho)
      (L₀₀ := L₀₀) (L₁₀ := L₁₀) (convex_closedBall 0 2)
      (isCompact_closedBall 0 2) hx₀_mem hf_loc
      (by norm_num [rho]) (by norm_num [L₀₀]) (by norm_num [L₁₀])
  have hx0_norm : ‖x 0‖ = 2 := by rw [hx0]; simp [x₀, norm_smul, he₀]
  have hgn0 : ‖gradient f (x 0)‖ = 2 := by rw [hgrad (x 0), hx0_norm]
  obtain ⟨t, _, _, hfail, hL₀o, hL₁o, _, _, _, hx1⟩ := htraj.step_spec 0
  have hs0 : s 0 = (-2 : ℝ) • e₀ := by
    have hle := htraj.isLMO 0 ((-2 : ℝ) • e₀) (by simp [norm_smul, he₀])
    rw [hgrad (x 0), hx0] at hle
    have hinner : ⟪x₀, s 0⟫_ℝ ≤ -4 := hle.trans_eq (by
      rw [show x₀ = (2 : ℝ) • e₀ from rfl, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, inner_single_zero_self_err]; norm_num)
    have hs_norm : ‖s 0‖ ≤ 2 := by
      simpa [Q, Metric.mem_closedBall, dist_zero_right] using htraj.s_mem 0
    have hs_sq : ‖s 0‖ ^ 2 ≤ 4 := by nlinarith [norm_nonneg (s 0)]
    have hx_sq : ‖x₀‖ ^ 2 = 4 := by rw [show x₀ = (2 : ℝ) • e₀ from rfl, norm_smul, he₀]; norm_num
    have hsq : ‖s 0 + x₀‖ ^ 2 ≤ 0 := by rw [norm_add_sq_real, real_inner_comm x₀ (s 0)]; linarith
    have hzero : s 0 + x₀ = 0 := norm_eq_zero.1 (le_antisymm
      ((sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _))) ▸ le_rfl) (norm_nonneg _))
    rw [eq_neg_of_add_eq_zero_left hzero]; simp [x₀]
  have hd0 : s 0 - x 0 = (-4 : ℝ) • e₀ := by rw [hs0, hx0]; simp only [x₀]; module
  have hnd0 : ‖s 0 - x 0‖ = 4 := by rw [hd0, norm_smul, Real.norm_eq_abs, he₀]; norm_num
  have hinner0 : ⟪gradient f (x 0), s 0 - x 0⟫_ℝ = -8 := by
    rw [hgrad (x 0), hd0, hx0, show x₀ = (2 : ℝ) • e₀ from rfl, inner_smul_left,
      inner_smul_right, RCLike.conj_to_real, inner_single_zero_self_err]; norm_num
  have hdivL₀ : adaptDivL₀ L₀₀ L₁₀ 2 rho = 501000 / 2003 := by
    rw [adaptDivL₀_def]; norm_num [L₀₀, L₁₀, rho]
  have hdivL₁ : adaptDivL₁ L₀₀ L₁₀ 2 rho = 501 / 1504 := by
    rw [adaptDivL₁_def]; norm_num [L₀₀, L₁₀, rho]
  have hpass0 : adaptCheckPasses f (x 0) (s 0) (adaptDivL₀ L₀₀ L₁₀ 2 rho)
      (adaptDivL₁ L₀₀ L₁₀ 2 rho) :=
    adaptCheckPasses_of_isLocalL0L1Smooth hf_loc0 (by rw [hdivL₀]; norm_num)
      (by rw [hdivL₁]; norm_num) (by rw [hdivL₀]; norm_num) (by rw [hdivL₁]; norm_num)
      (by linarith [hinner0])
  have ht0 : t = 0 := by
    by_contra hne
    exact hfail 0 (Nat.pos_of_ne_zero hne) (by
      rwa [adaptInnerTrace_zero, htraj.L₀In_zero, htraj.L₁In_zero, hgn0])
  have hL₀Out0 : L₀Out 0 = 501000 / 2003 := by
    rw [hL₀o, ht0, adaptInnerTrace_zero]
    change adaptDivL₀ (L₀In 0) (L₁In 0) ‖gradient f (x 0)‖ rho = _
    rw [htraj.L₀In_zero, htraj.L₁In_zero, hgn0, hdivL₀]
  have hL₁Out0 : L₁Out 0 = 501 / 1504 := by
    rw [hL₁o, ht0, adaptInnerTrace_zero]
    change adaptDivL₁ (L₀In 0) (L₁In 0) ‖gradient f (x 0)‖ rho = _
    rw [htraj.L₀In_zero, htraj.L₁In_zero, hgn0, hdivL₁]
  have hexp_gt2 : 2 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have hexp_pos : 0 < Real.exp 1 := Real.exp_pos 1
  set a₀ : ℝ := L₀Out 0 + L₁Out 0 * ‖gradient f (x 0)‖
  have ha0_eq : a₀ = 501000 / 2003 + 501 / 752 := by
    simp only [a₀, hL₀Out0, hL₁Out0, hgn0]; norm_num
  have ha0_gt : 250 < a₀ := by rw [ha0_eq]; norm_num
  have hα0 : adaptStepSize f (L₀Out 0) (L₁Out 0) (x 0) (s 0) = 1 / (2 * a₀ * Real.exp 1) := by
    rw [adaptStepSize_def, hinner0, hnd0, show L₀Out 0 + L₁Out 0 * ‖gradient f (x 0)‖ = a₀ from rfl,
      show -(-8 : ℝ) / (a₀ * 4 ^ 2 * Real.exp 1) = 1 / (2 * a₀ * Real.exp 1) by ring_nf,
      min_eq_right (div_le_one_of_le₀ (by nlinarith) (by positivity))]
  set α := adaptStepSize f (L₀Out 0) (L₁Out 0) (x 0) (s 0)
  have hα_pos : 0 < α := by rw [hα0]; positivity
  have hα_lt : α < 1 / (500 * Real.exp 1) := by
    rw [hα0, div_lt_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hx0_val : f (x 0) = 2 := by simp [f, hx0_norm]; norm_num
  have hxStar_val : f xStar = 0 := by simp [f, xStar]
  have hx1_val : f (x 1) = 2 * (1 - 2 * α) ^ 2 := by
    have hx1_eq : x 1 = (2 - 4 * α) • e₀ := by
      rw [hx1, hd0, hx0]; simp only [x₀]; module
    rw [hx1_eq]; simp only [f, norm_smul, Real.norm_eq_abs, he₀, mul_one, sq_abs]; ring
  obtain ⟨hlcnt, hscnt⟩ := gradCount_one_of_le_err (L₀ := L₀) (L₁ := L₁)
    (g := fun i ↦ gradient f (x i)) (by rw [hgn0]; norm_num [L₀, L₁])
  have hmax_eq :
      max (1 / 2) (1 - r / (4 * Real.exp 1 * L₁RunMax L₁Out 1 * Metric.diam Q ^ 2)) =
        1 - 47 / (1002 * Real.exp 1) := by
    rw [L₁RunMax_one, hL₁Out0, diam_closedBall_two_fin2,
      show r / (4 * Real.exp 1 * (501 / 1504) * 4 ^ 2) = 47 / (1002 * Real.exp 1) by
        simp only [r]; ring]
    exact max_half_of_lt_half ((div_lt_iff₀ (by positivity)).2 (by linarith))
  refine ⟨Q, f, L₀, L₁, rho, L₀₀, L₁₀, r, mu, xStar, x, s, L₀In, L₁In, L₀Out,
    L₁Out, nChecks, togIn, by norm_num [L₀], by norm_num [L₁], convex_closedBall 0 2,
    isCompact_closedBall 0 2, by norm_num [r], hball, hconv_Q, hf_loc, hf_sm,
    fun z ↦ (hgrad_at z).differentiableAt, Metric.mem_closedBall_self (by norm_num),
    fun z _ ↦ hpl.le_apply z, by linarith [hx0_val, hxStar_val], hpl, by norm_num [rho],
    by norm_num [L₀₀], by norm_num [L₁₀], htraj, ?_⟩
  rw [hlcnt, hscnt, pow_one, pow_zero, mul_one, hmax_eq, hx0_val, hxStar_val, hx1_val, sub_zero,
    sub_zero]
  have h4α_lt : 4 * α < 47 / (1002 * Real.exp 1) := by
    have h1 : 4 / (500 * Real.exp 1) < 47 / (1002 * Real.exp 1) := by
      rw [div_lt_div_iff₀ (by positivity) (by positivity)]; linarith
    have h2 : 4 * α < 4 / (500 * Real.exp 1) := by
      rw [show (4 : ℝ) / (500 * Real.exp 1) = 4 * (1 / (500 * Real.exp 1)) by ring]
      linarith
    exact h2.trans h1
  nlinarith [sq_nonneg (2 * α)]

end Papers.arxiv_2510_16468

end
