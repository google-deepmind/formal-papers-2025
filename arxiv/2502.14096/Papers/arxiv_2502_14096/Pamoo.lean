module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yonathan Efroni, Ben Kretzu, Daniel Jiang,
   Jalaj Bhandari, Zheqing, Zhu, Karen Ullrich, "Aligned Multi Objective Optimization",
   arXiv:2502.14096 (v2), https://arxiv.org/abs/2502.14096v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14096.Recurrences
public import Papers.arxiv_2502_14096.Structural

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# `PAMOO` Convergence Theorems and Compactness of `𝒞_ε` (`arXiv:2502.14096v2`)

Convergence analysis of `Weighted-GD` with the Polyak-Aligned Multi-Objective Optimization
(`PAMOO`) weight optimizer in exact AMOO and approximate `ε`-AAMOO, together with compactness
of `𝒞_ε` and attainment of `x̂_⋆^ε ∈ 𝒞_ε`, from Yonathan Efroni, Ben Kretzu, Daniel Jiang,
Jalaj Bhandari, Zheqing (Bill) Zhu, and Karen Ullrich, *"Aligned Multi Objective Optimization"*
(`arXiv:2502.14096v2`). All results are proved under standard Lean axioms.

## Main declarations

* One-step `PAMOO` descent: `Papers.arxiv_2502_14096.pamoo_convex_step_bound`,
  `Papers.arxiv_2502_14096.div_two_mul_le_pamooObj`,
  `Papers.arxiv_2502_14096.pamoo_one_step_descent`.
* Exact AMOO convergence: `Papers.arxiv_2502_14096.exact_pamoo_convergence`.
* Compactness of `𝒞_ε` and attainment of `μ_L^ε`:
  `Papers.arxiv_2502_14096.isCompact_epsApproxSolutionSet`,
  `Papers.arxiv_2502_14096.exists_max_curvature_in_epsApproxSolutionSet`.
* Approximate `ε`-AAMOO convergence and corollaries:
  `Papers.arxiv_2502_14096.epsilon_pamoo_convergence`,
  `Papers.arxiv_2502_14096.epsilon_pamoo_convergence_of_half_le`,
  `Papers.arxiv_2502_14096.informal_epsilon_aamoo_pamoo`.

## Source correspondence

Read against `main_paper.tex` and `appendix.tex`
(`arXiv:2502.14096v2`):

* `\label{thm:exact_pamoo_convergence}` (`main_paper.tex:415-425`, `appendix.tex:368-433`):
  `exact_pamoo_convergence`.
* `appendix.tex:497-500` (existence of `x̂_⋆^ε ∈ 𝒞_ε` attaining `μ_L^ε`):
  `isCompact_epsApproxSolutionSet`, `exists_max_curvature_in_epsApproxSolutionSet`.
* `\label{thm:epsilon_pamoo_convergence}` (`appendix.tex:502-576`):
  `epsilon_pamoo_convergence`, `epsilon_pamoo_convergence_of_half_le`.
* `\label{thm:informal_epsilon_AAMOO}` (`main_paper.tex:483-492`, `PAMOO` part):
  `informal_epsilon_aamoo_pamoo`.

## Formalization Notes

In `appendix.tex` lines 508–510 and 553/571–572,
dividing the self-concordant lower bound by `2 * β` at line 553 drops `1 / (2 * β)` on
`√(2 * β * ε)`, yielding `32 * √(2 * β * ε) / (9 * √(μ_L * m) * M_f)` instead of
`16 * √(2 * ε / β) / (9 * √(μ_L^ε * m) * M_f)` (valid as an upper bound when `1 / 2 ≤ β`,
captured by `epsilon_pamoo_convergence_of_half_le`); the `k < k₀` decrement prints `64` instead
of `256` (matching `k₀` and `α₁ / (16 * α₂)`); and `μ_L` is printed for `μ_L^ε` in both
branches. See `README.md#formalization-notes` and `Papers/arxiv_2502_14096/Errata.lean`.
-/

@[expose] public section

open Filter InnerProductSpace ProbabilityTheory Set
open scoped Matrix RealInnerProductSpace Topology

namespace Papers.arxiv_2502_14096

variable {m n : ℕ}

/-! ### Private algebraic and self-concordant curvature helpers -/

private lemma rpow_three_halves_eq {a : ℝ} (ha : 0 ≤ a) :
    a ^ ((3 : ℝ) / 2) = a * Real.sqrt a := by
  rcases ha.eq_or_lt with rfl | ha_pos
  · simp
  · rw [show (3 : ℝ) / 2 = 1 + 1 / 2 by norm_num, Real.rpow_add ha_pos, Real.rpow_one,
      ← Real.sqrt_eq_rpow]

private lemma eps_le_cube_div_2048 {β Mf μ ε : ℝ} [NeZero m]
    (hβ : 0 < β) (hMf : 0 < Mf)
    (hε : ε ≤ (β / 8) * μ ^ 3 / (4 ^ 4 * β ^ 4 * m * Mf ^ 2)) :
    ε ≤ μ ^ 3 / (2048 * β ^ 3 * m * Mf ^ 2) := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  rwa [show (β / 8) * μ ^ 3 / (4 ^ 4 * β ^ 4 * m * Mf ^ 2) =
      μ ^ 3 / (2048 * β ^ 3 * m * Mf ^ 2) by
    field_simp [hβ.ne', hm_pos.ne', hMf.ne']; ring] at hε

private lemma neg_sqrt_mul_norm_le_inner_grad {g : EuclideanSpace ℝ (Fin n) → ℝ} {β fStar ε : ℝ}
    (hg_smooth : TauCeti.HasLipschitzGrad β g (gradient g)) (hβ : 0 < β)
    (hfStar : ∀ z, fStar ≤ g z) {x₀ : EuclideanSpace ℝ (Fin n)} (hgap : g x₀ - fStar ≤ ε)
    (y : EuclideanSpace ℝ (Fin n)) :
    -(Real.sqrt (2 * β * ε) * ‖y - x₀‖) ≤ ⟪gradient g x₀, y - x₀⟫_ℝ := by
  have hsq : ‖gradient g x₀‖ ^ 2 ≤ 2 * β * ε := by
    nlinarith [smooth_gradient_norm_le_of_le hg_smooth hβ hfStar x₀]
  have hgrad : ‖gradient g x₀‖ ≤ Real.sqrt (2 * β * ε) := by
    simpa [Real.sqrt_sq (norm_nonneg _)] using Real.sqrt_le_sqrt hsq
  linarith [(abs_le.mp (abs_real_inner_le_norm (gradient g x₀) (y - x₀))).1,
    mul_le_mul_of_nonneg_right hgrad (norm_nonneg (y - x₀))]

private lemma exists_weight_sc_quad_lower_bound [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β Mf μ lamLow : ℝ}
    (hβ : 0 < β) (hMf : 0 < Mf) (hμ : 0 < μ) (hμ_le : μ ≤ β)
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_sc : ∀ i, Optimization.IsSelfConcordant (f i) Mf)
    {x₀ : EuclideanSpace ℝ (Fin n)} (hlam_le : lamLow + μ / 4 ≤ pointMaxMinEigenvalue f x₀) :
    ∃ wStar : Fin m → ℝ, ProbabilityTheory.IsProbDist wStar ∧
      ∀ y : EuclideanSpace ℝ (Fin n),
        weightedObjective f wStar x₀ + ⟪gradient (weightedObjective f wStar) x₀, y - x₀⟫_ℝ +
            lamLow * ‖y - x₀‖ ^ 2 /
              (2 * (1 + (3 * Real.sqrt m * β * Mf / Real.sqrt μ) * ‖y - x₀‖)) ≤
          weightedObjective f wStar y := by
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hf_c3 : ∀ i, ContDiff ℝ 3 (f i) := fun i ↦ (hf_sc i).contDiff
  have hf_c2 : ∀ i, ContDiff ℝ 2 (f i) := fun i ↦ (hf_c3 i).of_le (by norm_num)
  have hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i) := fun i ↦ (hf_sc i).convexOn
  set wmin : ℝ := μ / (8 * m * β)
  have hwmin_pos : 0 < wmin := by positivity
  have hmw : (m : ℝ) * wmin ≤ 1 := by
    rw [show (m : ℝ) * wmin = μ / (8 * β) by simp only [wmin]; field_simp [hm_pos.ne', hβ.ne'],
      div_le_one (by positivity)]; linarith
  obtain ⟨wOpt, hwOpt, hwOpt_max⟩ := exists_isMaxOn_isProbDist_minEigenvalue hf_c2 x₀
  have hpt_eq := pointMaxMinEigenvalue_eq_minEigenvalue hwOpt hwOpt_max
  let wStar : Fin m → ℝ := fun i ↦ (1 - (m : ℝ) * wmin) * wOpt i + wmin
  have hwStar_mem := (wmin_minimal_eigenvalue_mul hf_c2 hf_conv hwmin_pos.le hmw hwOpt x₀).1
  have hwStar_prob := InMinWeightSimplex.isProbDist hwmin_pos.le hwStar_mem
  have hmin_ge : lamLow ≤
      minEigenvalue (∑ i : Fin m, wStar i • Optimization.hessianMat (f i) x₀) := by
    have hpert := wmin_minimal_eigenvalue hf_smooth hf_c3 hf_conv hwmin_pos.le hwOpt x₀
    have h2m : 2 * (m : ℝ) * wmin * β = μ / 4 := by
      simp only [wmin]; field_simp [hm_pos.ne', hβ.ne']; ring
    dsimp only at hpert; linarith
  have hg_smooth := weightedObjective_hasLipschitzGrad hf_smooth hwStar_prob.1 hwStar_prob.2
  have hg_sc := weightedObjective_isSelfConcordant hf_sc hwmin_pos hwStar_mem
  have hMhat_le : Mf / Real.sqrt wmin ≤ 3 * Real.sqrt (m * β) * Mf / Real.sqrt μ := by
    have hsqrt8 : Real.sqrt (8 * (m : ℝ) * β) ≤ 3 * Real.sqrt ((m : ℝ) * β) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [Real.sq_sqrt (by positivity), mul_pow, Real.sq_sqrt (by positivity)]; nlinarith
    rw [show Real.sqrt wmin = Real.sqrt μ / Real.sqrt (8 * m * β) by
        simp only [wmin, Real.sqrt_div hμ.le], div_div_eq_mul_div, mul_comm Mf]
    exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hsqrt8 hMf.le) (Real.sqrt_nonneg _)
  refine ⟨wStar, hwStar_prob, fun y ↦ ?_⟩
  set d : EuclideanSpace ℝ (Fin n) := y - x₀
  set rLoc : ℝ := Optimization.hessianLocalNorm (weightedObjective f wStar) x₀ d
  have hq_nonneg : 0 ≤
      d.ofLp ⬝ᵥ (Optimization.hessianMat (weightedObjective f wStar) x₀ *ᵥ d.ofLp) := by
    simpa only [star_trivial] using (Optimization.posSemidef_hessianMat
      (hg_sc.contDiff.of_le (by norm_num)) hg_sc.convexOn x₀).dotProduct_mulVec_nonneg d.ofLp
  have hrLoc_sq : rLoc ^ 2 =
      d.ofLp ⬝ᵥ (Optimization.hessianMat (weightedObjective f wStar) x₀ *ᵥ d.ofLp) := by
    rw [show rLoc = Real.sqrt _ from Optimization.hessianLocalNorm_def _ _ _]
    exact Real.sq_sqrt hq_nonneg
  have hnum_le : lamLow * ‖d‖ ^ 2 ≤ rLoc ^ 2 := by
    have hray := minEigenvalue_mul_norm_sq_le
      (isHermitian_hessianMat_weightedObjective hf_c2 wStar x₀) d
    rw [show ⟪d, (∑ i : Fin m, wStar i • Optimization.hessianMat (f i) x₀).toEuclideanLin d⟫_ℝ =
        rLoc ^ 2 by
      simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply,
        EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm,
        ← hessianMat_weightedObjective hf_c2 wStar x₀, hrLoc_sq]] at hray
    exact (mul_le_mul_of_nonneg_right hmin_ge (sq_nonneg ‖d‖)).trans hray
  have hrLoc_le : rLoc ≤ Real.sqrt β * ‖d‖ := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [hrLoc_sq, mul_pow, Real.sq_sqrt hβ.le]
    exact Optimization.dotProduct_hessianMat_le_of_hasLipschitzGrad hg_sc.contDiff hg_smooth x₀ d
  have hMr_le : (Mf / Real.sqrt wmin) * rLoc ≤
      (3 * Real.sqrt m * β * Mf / Real.sqrt μ) * ‖d‖ := by
    refine (mul_le_mul hMhat_le hrLoc_le (Optimization.hessianLocalNorm_nonneg _ _ _)
      (by positivity)).trans_eq ?_
    rw [Real.sqrt_mul hm_pos.le]
    calc (3 * (Real.sqrt m * Real.sqrt β) * Mf / Real.sqrt μ) * (Real.sqrt β * ‖d‖)
        = (3 * Real.sqrt m * (Real.sqrt β * Real.sqrt β) * Mf / Real.sqrt μ) * ‖d‖ := by ring
      _ = (3 * Real.sqrt m * β * Mf / Real.sqrt μ) * ‖d‖ := by rw [Real.mul_self_sqrt hβ.le]
  have hden : 0 < 2 * (1 + (Mf / Real.sqrt wmin) * rLoc) := by
    have := Optimization.hessianLocalNorm_nonneg (weightedObjective f wStar) x₀ d; positivity
  linarith [hg_sc.sq_hessianLocalNorm_div_two_le_apply_sub x₀ y,
    div_le_div₀ (sq_nonneg rLoc) hnum_le hden (by linarith :
      2 * (1 + (Mf / Real.sqrt wmin) * rLoc) ≤
      2 * (1 + (3 * Real.sqrt m * β * Mf / Real.sqrt μ) * ‖d‖))]

private lemma eps_approx_weighted_bounds {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {ε : ℝ}
    {x₀ : EuclideanSpace ℝ (Fin n)} (hx₀ : x₀ ∈ epsApproxSolutionSet f ε)
    {w : Fin m → ℝ} (hw : ProbabilityTheory.IsProbDist w) :
    ∃ fStar : ℝ, (∀ z : EuclideanSpace ℝ (Fin n), fStar ≤ weightedObjective f w z) ∧
      weightedObjective f w x₀ - fStar ≤ ε := by
  classical
  have hex := mem_epsApproxSolutionSet.mp hx₀
  refine ⟨∑ i : Fin m, w i * f i (Classical.choose (hex i)), fun z ↦ ?_, ?_⟩
  · simp only [weightedObjective_apply]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left ((Classical.choose_spec (hex i)).1 (mem_univ z)) (hw.1 i)
  · simp only [weightedObjective_apply, ← Finset.sum_sub_distrib, ← mul_sub]
    calc ∑ i : Fin m, w i * (f i x₀ - f i (Classical.choose (hex i)))
        ≤ ∑ i : Fin m, w i * ε := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left (Classical.choose_spec (hex i)).2 (hw.1 i)
      _ = ε := by rw [← Finset.sum_mul, hw.2, one_mul]

/-! ### 1. One-step `PAMOO` descent lemmas -/

/-- Convexity step expansion for unit-step weighted gradient descent: for convex differentiable
objectives `f i` and nonnegative weights `w`,
`‖weightedGDStep f 1 w x - xRef‖ ^ 2 ≤ ‖x - xRef‖ ^ 2 - pamooObj f xRef x w`. -/
theorem pamoo_convex_step_bound {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf_diff : ∀ i, Differentiable ℝ (f i)) (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    {w : Fin m → ℝ} (hw : ∀ i, 0 ≤ w i) (x xRef : EuclideanSpace ℝ (Fin n)) :
    ‖weightedGDStep f 1 w x - xRef‖ ^ 2 ≤ ‖x - xRef‖ ^ 2 - pamooObj f xRef x w := by
  have hg_diff : DifferentiableAt ℝ (weightedObjective f w) x := by
    rw [show weightedObjective f w = fun y ↦ ∑ i : Fin m, w i * f i y from
      funext fun y ↦ weightedObjective_apply f w y]
    exact DifferentiableAt.fun_sum fun i _ ↦ (hf_diff i x).const_mul (w i)
  have hsub_grad := (weightedObjective_convexOn hf_conv hw).add_inner_le_of_hasFDerivAt
    hg_diff.hasGradientAt.hasFDerivAt xRef
  have hneg : ⟪gradient (weightedObjective f w) x, xRef - x⟫_ℝ =
      -⟪gradient (weightedObjective f w) x, x - xRef⟫_ℝ := by rw [← inner_neg_right, neg_sub]
  rw [show weightedGDStep f 1 w x - xRef = (x - xRef) - gradient (weightedObjective f w) x by
      rw [weightedGDStep_apply, one_smul]; abel,
    norm_sub_sq_real, real_inner_comm (gradient (weightedObjective f w) x), pamooObj_apply]
  linarith

/-- Lower bound on the maximized `PAMOO` quadratic dual objective relative to any comparison
probability weight vector `wStar ∈ Δ_m` and any global lower bound `fStar ≤ f_{wStar}`:
`((f_{wStar}(x) - f_{wStar}(xRef)) - (f_{wStar}(xRef) - fStar)) / (2 * β) ≤
  pamooObj f xRef x w`. -/
theorem div_two_mul_le_pamooObj {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β fStar : ℝ}
    (hβ : 0 < β) (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    {x xRef : EuclideanSpace ℝ (Fin n)} {w wStar : Fin m → ℝ}
    (hw : IsPamooWeight f xRef x w) (hwStar : ProbabilityTheory.IsProbDist wStar)
    (hfStar : ∀ z : EuclideanSpace ℝ (Fin n), fStar ≤ weightedObjective f wStar z) :
    ((weightedObjective f wStar x - weightedObjective f wStar xRef) -
        (weightedObjective f wStar xRef - fStar)) / (2 * β) ≤
      pamooObj f xRef x w := by
  have hdiff : ∀ i, Differentiable ℝ (f i) :=
    fun i z ↦ ((hf_smooth i).hasFDerivAt z).differentiableAt
  have hg_smooth := weightedObjective_hasLipschitzGrad hf_smooth hwStar.1 hwStar.2
  have hg_conv := weightedObjective_convexOn hf_conv hwStar.1
  set a : ℝ := weightedObjective f wStar x - weightedObjective f wStar xRef
  set E : ℝ := weightedObjective f wStar xRef - fStar
  have hE_nonneg : 0 ≤ E := sub_nonneg.mpr (hfStar xRef)
  by_cases ha : a ≤ 0
  · have h0_val : pamooObj f xRef x 0 = 0 := by
      rw [pamooObj_apply, gradient_weightedObjective hdiff 0 x]; simp [weightedObjective_apply]
    exact (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity)).trans
      (h0_val ▸ (isPamooWeight_iff.mp hw).2 fun _ ↦ le_rfl)
  · have ha_pos : 0 < a := not_le.mp ha
    set b : ℝ := ‖gradient (weightedObjective f wStar) x‖ ^ 2
    rcases (sq_nonneg ‖gradient (weightedObjective f wStar) x‖).eq_or_lt with hb0 | hb_pos
    · exfalso
      have hconv_x := hg_conv.add_inner_le_of_hasFDerivAt
        ((hg_smooth.hasFDerivAt x).differentiableAt.hasGradientAt.hasFDerivAt) xRef
      rw [norm_eq_zero.mp (sq_eq_zero_iff.mp hb0.symm), inner_zero_left, add_zero] at hconv_x
      linarith
    · let t : ℝ := a / b
      have ht_pos : 0 < t := div_pos ha_pos hb_pos
      let u : Fin m → ℝ := fun i ↦ t * wStar i
      have hobj_u : ∀ z, weightedObjective f u z = t * weightedObjective f wStar z := fun z ↦ by
        simp only [weightedObjective_apply, u, mul_assoc, ← Finset.mul_sum]
      have hgrad_u : gradient (weightedObjective f u) x =
          t • gradient (weightedObjective f wStar) x := by
        rw [gradient_weightedObjective hdiff u x, gradient_weightedObjective hdiff wStar x,
          Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by simp only [u, mul_smul]
      have hpamoo_u : pamooObj f xRef x u = a ^ 2 / b := by
        rw [pamooObj_apply, hobj_u x, hobj_u xRef, hgrad_u, norm_smul,
          Real.norm_of_nonneg ht_pos.le, mul_pow]
        change 2 * (t * weightedObjective f wStar x - t * weightedObjective f wStar xRef) -
          t ^ 2 * b = a ^ 2 / b
        simp only [t, a]; field_simp [hb_pos.ne']; ring
      set A : ℝ := weightedObjective f wStar x - fStar
      have hA_eq : A = a + E := by simp only [A, a, E]; ring
      have hA_pos : 0 < A := by linarith
      have hdiv_le : a ^ 2 / (2 * β * A) ≤ a ^ 2 / b := div_le_div_of_nonneg_left (sq_nonneg a)
        hb_pos (smooth_gradient_norm_le_of_le hg_smooth hβ hfStar x)
      have hsplit : (a - E) / (2 * β) ≤ a ^ 2 / (2 * β * A) := by
        have hid : a ^ 2 / (2 * β * A) = (a - E) / (2 * β) + E ^ 2 / (2 * β * A) := by
          rw [hA_eq]; field_simp [hβ.ne', (by linarith : a + E ≠ 0)]; ring
        linarith [show 0 ≤ E ^ 2 / (2 * β * A) by positivity]
      exact hsplit.trans (hdiv_le.trans
        (hpamoo_u ▸ (isPamooWeight_iff.mp hw).2 fun i ↦ mul_nonneg ht_pos.le (hwStar.1 i)))

/-- Combined one-step `PAMOO` distance-to-reference inequality relative to any comparison weight
`wStar ∈ Δ_m` and any global lower bound `fStar ≤ f_{wStar}`. -/
theorem pamoo_one_step_descent {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β fStar : ℝ}
    (hβ : 0 < β) (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i))
    {x xRef : EuclideanSpace ℝ (Fin n)} {w wStar : Fin m → ℝ}
    (hw : IsPamooWeight f xRef x w) (hwStar : ProbabilityTheory.IsProbDist wStar)
    (hfStar : ∀ z : EuclideanSpace ℝ (Fin n), fStar ≤ weightedObjective f wStar z) :
    ‖weightedGDStep f 1 w x - xRef‖ ^ 2 ≤
      ‖x - xRef‖ ^ 2 -
        (weightedObjective f wStar x - weightedObjective f wStar xRef) / (2 * β) +
        (weightedObjective f wStar xRef - fStar) / (2 * β) := by
  have hstep := pamoo_convex_step_bound
    (fun i z ↦ ((hf_smooth i).hasFDerivAt z).differentiableAt) hf_conv
    (isPamooWeight_iff.mp hw).1 x xRef
  have hobj := div_two_mul_le_pamooObj hβ hf_smooth hf_conv hw hwStar hfStar
  rw [sub_div] at hobj; linarith

/-! ### 2. Exact AMOO convergence of `PAMOO` -/

/-- Local strong-convexity convergence rate of `Weighted-GD` with the `PAMOO` weight optimizer and
unit step size under exact alignment (`IsCommonMinimizer f xStar` and
`0 < localStrongConvex f xStar`): the distance `‖x k - xStar‖` decreases linearly at rate
`μ_L ^ (3 / 2) / (64 * β ^ 2 * √m * Mf)` for `k < k₀` and contracts geometrically with factor
`(1 - 3 * μ_L / (32 * β)) ^ ((k - k₀) / 2)` for `k ≥ k₀`. -/
theorem exact_pamoo_convergence [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β Mf : ℝ}
    (hβ : 0 < β) (hMf : 0 < Mf)
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_sc : ∀ i, Optimization.IsSelfConcordant (f i) Mf)
    {xStar : EuclideanSpace ℝ (Fin n)} (hxStar : IsCommonMinimizer f xStar)
    (hμL : 0 < localStrongConvex f xStar)
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {w : ℕ → Fin m → ℝ}
    (hw : ∀ k, IsPamooWeight f xStar (x k) (w k))
    (hx : ∀ k, x (k + 1) = weightedGDStep f 1 (w k) (x k)) (k : ℕ) :
    let μL : ℝ := localStrongConvex f xStar
    let k₀ : ℕ := Int.toNat ⌈64 * β *
      (‖x 0 - xStar‖ * (3 * Real.sqrt m * β * Mf) - Real.sqrt μL) /
      (3 * μL ^ ((3 : ℝ) / 2))⌉
    if k₀ ≤ k then
      ‖x k - xStar‖ ≤ ‖x k₀ - xStar‖ * (1 - 3 * μL / (32 * β)) ^ (((k - k₀ : ℕ) : ℝ) / 2)
    else
      ‖x k - xStar‖ ≤
        ‖x 0 - xStar‖ - k * (μL ^ ((3 : ℝ) / 2) / (64 * β ^ 2 * Real.sqrt m * Mf)) := by
  intro μL k₀
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i) := fun i ↦ (hf_sc i).convexOn
  have hμL_le : μL ≤ β := by
    rw [show μL = pointMaxMinEigenvalue f xStar from
      localStrongConvex_eq_pointMaxMinEigenvalue f xStar]
    exact pointMaxMinEigenvalue_le hf_smooth (fun i ↦ (hf_sc i).contDiff) xStar
  obtain ⟨wStar, hwStar, hsc_lb⟩ := exists_weight_sc_quad_lower_bound hβ hMf hμL hμL_le
    hf_smooth hf_sc (x₀ := xStar) (lamLow := (3 / 4) * μL)
    (by rw [← localStrongConvex_eq_pointMaxMinEigenvalue]; linarith)
  have hg_smooth := weightedObjective_hasLipschitzGrad hf_smooth hwStar.1 hwStar.2
  have hgrad0 : gradient (weightedObjective f wStar) xStar = 0 := by
    have hsq := smooth_gradient_norm_le hg_smooth
      (fun y _ ↦ optimality_of_x_star hxStar hwStar.1 y) xStar
    rw [sub_self, mul_zero] at hsq
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq (sq_nonneg _)))
  set α₁ : ℝ := 3 * μL / (16 * β)
  set α₂ : ℝ := 3 * Real.sqrt m * β * Mf / Real.sqrt μL
  have hα₁_lt : α₁ < 2 := by
    rw [show α₁ = 3 * μL / (16 * β) from rfl, div_lt_iff₀ (by positivity)]; linarith
  have h_rec : ∀ j : ℕ, ‖x (j + 1) - xStar‖ ^ 2 ≤
      ‖x j - xStar‖ ^ 2 - α₁ * (‖x j - xStar‖ ^ 2 / (1 + α₂ * ‖x j - xStar‖)) := fun j ↦ by
    have hdesc := pamoo_one_step_descent hβ hf_smooth hf_conv (hw j) hwStar
      (fStar := weightedObjective f wStar xStar) (optimality_of_x_star hxStar hwStar.1)
    rw [← hx j, sub_self, zero_div, add_zero] at hdesc
    have hlb := hsc_lb (x j); rw [hgrad0, inner_zero_left, add_zero] at hlb
    have hdiv_lb : α₁ * (‖x j - xStar‖ ^ 2 / (1 + α₂ * ‖x j - xStar‖)) ≤
        (weightedObjective f wStar (x j) - weightedObjective f wStar xStar) / (2 * β) := by
      rw [show α₁ * (‖x j - xStar‖ ^ 2 / (1 + α₂ * ‖x j - xStar‖)) =
          ((3 / 4) * μL * ‖x j - xStar‖ ^ 2 / (2 * (1 + α₂ * ‖x j - xStar‖))) / (2 * β) by
        simp only [α₁]; field_simp [hβ.ne', (by positivity : 1 + α₂ * ‖x j - xStar‖ ≠ 0)]; ring]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
    linarith
  have h_bound := exact_iteration_bound (r := fun j ↦ ‖x j - xStar‖)
    (fun _ ↦ norm_nonneg _) (by positivity) hα₁_lt (by positivity) h_rec k
  have hμL' : 0 < μL := hμL
  have hsqμ : Real.sqrt μL ≠ 0 := (Real.sqrt_pos.mpr hμL').ne'
  have hsqm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  have hk₀_eq : Int.toNat ⌈4 * (‖x 0 - xStar‖ * α₂ - 1) / α₁⌉ = k₀ := by
    congr 2; rw [rpow_three_halves_eq hμL'.le]; simp only [α₁, α₂]
    field_simp [hβ.ne', hμL'.ne', hsqμ]; ring
  have hrate_eq : 1 - α₁ / 2 = 1 - 3 * μL / (32 * β) := by simp only [α₁]; ring
  have hdec_eq : (α₁ / (4 * α₂)) * (k : ℝ) =
      (k : ℝ) * (μL ^ ((3 : ℝ) / 2) / (64 * β ^ 2 * Real.sqrt m * Mf)) := by
    rw [rpow_three_halves_eq hμL'.le, mul_comm]; congr 1; simp only [α₁, α₂]
    field_simp [hβ.ne', hμL'.ne', hsqμ, hsqm, hMf.ne']; ring
  simpa only [hk₀_eq, hrate_eq, hdec_eq] using h_bound

/-! ### 3. Compactness of `𝒞_ε` and existence of a maximum-curvature point -/

/-- Compactness of the `ε`-approximate solution set `𝒞_ε` for `β`-smooth, `Mf`-self-concordant
objectives whenever `𝒞_ε` is nonempty, `0 < μ_L^ε`, and
`ε ≤ (β / 8) * (μ_L^ε) ^ 3 / (4 ^ 4 * β ^ 4 * m * Mf ^ 2)`. -/
theorem isCompact_epsApproxSolutionSet [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β Mf ε : ℝ}
    (hβ : 0 < β) (hMf : 0 < Mf)
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_sc : ∀ i, Optimization.IsSelfConcordant (f i) Mf)
    (hne : (epsApproxSolutionSet f ε).Nonempty)
    (hμ : 0 < epsLocalStrongConvex f ε)
    (hε_le : ε ≤ (β / 8) * epsLocalStrongConvex f ε ^ 3 / (4 ^ 4 * β ^ 4 * m * Mf ^ 2)) :
    IsCompact (epsApproxSolutionSet f ε) := by
  classical
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  obtain ⟨z₀, hz₀⟩ := hne
  have hex_min : ∀ i : Fin m, ∃ xStarI, IsMinOn (f i) Set.univ xStarI := fun i ↦ by
    obtain ⟨xStarI, hmin, _⟩ := mem_epsApproxSolutionSet.mp hz₀ i; exact ⟨xStarI, hmin⟩
  let xStarI : Fin m → EuclideanSpace ℝ (Fin n) := fun i ↦ Classical.choose (hex_min i)
  have hxStarI_min : ∀ i : Fin m, IsMinOn (f i) Set.univ (xStarI i) :=
    fun i ↦ Classical.choose_spec (hex_min i)
  have hmem_iff : ∀ y, y ∈ epsApproxSolutionSet f ε ↔ ∀ i, f i y - f i (xStarI i) ≤ ε := fun y ↦ by
    rw [mem_epsApproxSolutionSet]
    refine ⟨fun h i ↦ ?_, fun h i ↦ ⟨xStarI i, hxStarI_min i, h i⟩⟩
    obtain ⟨yStar, hyMin, hyGap⟩ := h i
    rwa [← le_antisymm (hyMin (mem_univ (xStarI i))) (hxStarI_min i (mem_univ yStar))]
  have hε_nonneg : 0 ≤ ε := by
    let i₀ : Fin m := ⟨0, NeZero.pos m⟩
    have hmin : f i₀ (xStarI i₀) ≤ f i₀ z₀ := hxStarI_min i₀ (mem_univ z₀)
    linarith [(hmem_iff z₀).mp hz₀ i₀]
  have hclosed : IsClosed (epsApproxSolutionSet f ε) := by
    rw [show epsApproxSolutionSet f ε = ⋂ i : Fin m, { y | f i y - f i (xStarI i) ≤ ε } by
      ext y; simp [hmem_iff]]
    exact isClosed_iInter fun i ↦
      isClosed_le ((hf_sc i).contDiff.continuous.sub continuous_const) continuous_const
  set μ : ℝ := epsLocalStrongConvex f ε
  have hμ_le : μ ≤ β := epsLocalStrongConvex_le hf_smooth (fun i ↦ (hf_sc i).contDiff) ⟨z₀, hz₀⟩
  have hbdd : BddAbove (pointMaxMinEigenvalue f '' epsApproxSolutionSet f ε) :=
    ⟨β, fun _ ⟨y, _, h⟩ ↦ h ▸ pointMaxMinEigenvalue_le hf_smooth (fun i ↦ (hf_sc i).contDiff) y⟩
  have hlt_sSup : (3 / 4) * μ < sSup (pointMaxMinEigenvalue f '' epsApproxSolutionSet f ε) := by
    rw [← epsLocalStrongConvex_def]; linarith
  obtain ⟨_, ⟨x₀, hx₀, rfl⟩, hx₀_curv⟩ :=
    (lt_csSup_iff hbdd ⟨pointMaxMinEigenvalue f z₀, z₀, hz₀, rfl⟩).mp hlt_sSup
  obtain ⟨wStar, hwStar, hsc_lb⟩ := exists_weight_sc_quad_lower_bound hβ hMf hμ hμ_le
    hf_smooth hf_sc (x₀ := x₀) (lamLow := (1 / 2) * μ) (by linarith)
  have hg_smooth := weightedObjective_hasLipschitzGrad hf_smooth hwStar.1 hwStar.2
  set fStar : ℝ := ∑ i : Fin m, wStar i * f i (xStarI i)
  have hfStar_le : ∀ z, fStar ≤ weightedObjective f wStar z := fun z ↦ by
    simp only [fStar, weightedObjective_apply]
    exact Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (hxStarI_min i (mem_univ z)) (hwStar.1 i)
  have hgap_mem : ∀ z ∈ epsApproxSolutionSet f ε, weightedObjective f wStar z - fStar ≤ ε := by
    intro z hz; simp only [fStar, weightedObjective_apply, ← Finset.sum_sub_distrib, ← mul_sub]
    calc ∑ i : Fin m, wStar i * (f i z - f i (xStarI i))
        ≤ ∑ i : Fin m, wStar i * ε := Finset.sum_le_sum fun i _ ↦
          mul_le_mul_of_nonneg_left ((hmem_iff z).mp hz i) (hwStar.1 i)
      _ = ε := by rw [← Finset.sum_mul, hwStar.2, one_mul]
  have hsqrt_eps_le : Real.sqrt (2 * β * ε) ≤ μ * Real.sqrt μ / (32 * β * Real.sqrt m * Mf) := by
    refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
    rw [Real.sq_sqrt (by positivity), div_pow, mul_pow, mul_pow, mul_pow, mul_pow,
      Real.sq_sqrt hμ.le, Real.sq_sqrt hm_pos.le]
    have h1 := mul_le_mul_of_nonneg_left (eps_le_cube_div_2048 hβ hMf hε_le)
      (by positivity : 0 ≤ 2 * β)
    rwa [show 2 * β * (μ ^ 3 / (2048 * β ^ 3 * m * Mf ^ 2)) =
        μ ^ 2 * μ / (32 ^ 2 * β ^ 2 * (m : ℝ) * Mf ^ 2) by
      field_simp [hβ.ne', hm_pos.ne', hMf.ne']; ring] at h1
  set α₂ : ℝ := 3 * Real.sqrt m * β * Mf / Real.sqrt μ
  have hα₂_pos : 0 < α₂ := by positivity
  set R : ℝ := max (1 / α₂) (96 * ε * β * Real.sqrt m * Mf / (μ * Real.sqrt μ))
  have hsub : epsApproxSolutionSet f ε ⊆ Metric.closedBall x₀ R := by
    intro y hy; rw [Metric.mem_closedBall, dist_eq_norm]; set r : ℝ := ‖y - x₀‖
    by_cases hr : r ≤ 1 / α₂
    · exact hr.trans (le_max_left _ _)
    · have h1lt : 1 < α₂ * r := (div_lt_iff₀' hα₂_pos).mp (not_le.mp hr)
      have hcs := neg_sqrt_mul_norm_le_inner_grad hg_smooth hβ hfStar_le (hgap_mem x₀ hx₀) y
      have hfy_diff : weightedObjective f wStar y - weightedObjective f wStar x₀ ≤ ε := by
        linarith [hgap_mem y hy, hfStar_le x₀]
      have hsqμ : Real.sqrt μ ≠ 0 := (Real.sqrt_pos.mpr hμ).ne'
      have hsqm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
      have hfrac_ge : (μ * Real.sqrt μ / (24 * β * Real.sqrt m * Mf)) * r ≤
          ((1 / 2) * μ) * r ^ 2 / (2 * (1 + α₂ * r)) := by
        have h1 : ((1 / 2) * μ) * r ^ 2 / (4 * (α₂ * r)) ≤
            ((1 / 2) * μ) * r ^ 2 / (2 * (1 + α₂ * r)) :=
          div_le_div_of_nonneg_left (by positivity) (by linarith) (by linarith)
        have hr_ne : r ≠ 0 := by linarith [one_div_pos.mpr hα₂_pos, not_le.mp hr]
        rwa [show ((1 / 2) * μ) * r ^ 2 / (4 * (α₂ * r)) =
            (μ * Real.sqrt μ / (24 * β * Real.sqrt m * Mf)) * r by
          simp only [α₂]; field_simp [hβ.ne', hsqμ, hsqm, hMf.ne', hr_ne]; ring] at h1
      have hdiff_rate : (μ * Real.sqrt μ / (96 * β * Real.sqrt m * Mf)) * r ≤ ε := by
        have hsub_id : μ * Real.sqrt μ / (24 * β * Real.sqrt m * Mf) -
            μ * Real.sqrt μ / (32 * β * Real.sqrt m * Mf) =
            μ * Real.sqrt μ / (96 * β * Real.sqrt m * Mf) := by
          field_simp [hβ.ne', hsqm, hMf.ne']; ring
        have : (μ * Real.sqrt μ / (24 * β * Real.sqrt m * Mf) - Real.sqrt (2 * β * ε)) * r ≤ ε :=
          by nlinarith [hsc_lb y]
        exact (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)).trans this
      have hle' := (le_div_iff₀' (by positivity :
        0 < μ * Real.sqrt μ / (96 * β * Real.sqrt m * Mf))).mpr hdiff_rate
      rw [show ε / (μ * Real.sqrt μ / (96 * β * Real.sqrt m * Mf)) =
          96 * ε * β * Real.sqrt m * Mf / (μ * Real.sqrt μ) by
        field_simp [hβ.ne', hμ.ne', hsqμ, hsqm, hMf.ne']] at hle'
      exact hle'.trans (le_max_right _ _)
  exact (isCompact_closedBall x₀ R).of_isClosed_subset hclosed hsub

/-- Existence of a maximum-curvature point `xHat ∈ 𝒞_ε` attaining `epsLocalStrongConvex f ε`
under the compactness hypotheses for `𝒞_ε`. -/
theorem exists_max_curvature_in_epsApproxSolutionSet [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β Mf ε : ℝ}
    (hβ : 0 < β) (hMf : 0 < Mf)
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_sc : ∀ i, Optimization.IsSelfConcordant (f i) Mf)
    (hne : (epsApproxSolutionSet f ε).Nonempty)
    (hμ : 0 < epsLocalStrongConvex f ε)
    (hε_le : ε ≤ (β / 8) * epsLocalStrongConvex f ε ^ 3 / (4 ^ 4 * β ^ 4 * m * Mf ^ 2)) :
    ∃ xHat ∈ epsApproxSolutionSet f ε,
      IsMaxOn (pointMaxMinEigenvalue f) (epsApproxSolutionSet f ε) xHat ∧
        pointMaxMinEigenvalue f xHat = epsLocalStrongConvex f ε := by
  have hcomp := isCompact_epsApproxSolutionSet hβ hMf hf_smooth hf_sc hne hμ hε_le
  have hcont := continuous_pointMaxMinEigenvalue (f := f)
    fun i ↦ (hf_sc i).contDiff.of_le (by norm_num)
  obtain ⟨xHat, hxHat_mem, hxHat_max⟩ := hcomp.exists_isMaxOn hne hcont.continuousOn
  refine ⟨xHat, hxHat_mem, hxHat_max, ?_⟩
  rw [epsLocalStrongConvex_def]
  refine le_antisymm ?_ (csSup_le ⟨pointMaxMinEigenvalue f xHat, xHat, hxHat_mem, rfl⟩
    fun _ ⟨_, hy, h⟩ ↦ h ▸ hxHat_max hy)
  exact le_csSup ⟨β, fun _ ⟨y, _, h⟩ ↦ h ▸ pointMaxMinEigenvalue_le hf_smooth
    (fun i ↦ (hf_sc i).contDiff) y⟩ ⟨xHat, hxHat_mem, rfl⟩

/-! ### 4. Approximate `ε`-AAMOO convergence of `PAMOO` and corollaries -/

private lemma pamoo_eps_step_invariants {r : ℕ → ℝ} {α₁ α₂ α₃ α₄ : ℝ}
    (h_nonneg : ∀ k, 0 ≤ r k) (hα₁_pos : 0 < α₁) (hα₁_le : α₁ ≤ 3 / 16) (hα₂_pos : 0 < α₂)
    (hα₃_le : α₃ ≤ (3 / 256) * (α₁ / α₂ ^ 2)) (hα₄_nonneg : 0 ≤ α₄) (hα₄_le : α₄ ≤ α₁ / (4 * α₂))
    (h_rec :
      ∀ j, r (j + 1) ^ 2 ≤ r j ^ 2 - α₁ * (r j ^ 2 / (1 + α₂ * r j)) + α₃ + α₄ * r j) :
    (∀ j, 1 / α₂ < r j → r (j + 1) ≤ r j - α₁ / (16 * α₂)) ∧
      (∀ j, r j ≤ 1 / α₂ → r (j + 1) ≤ 1 / α₂ ∧
        r (j + 1) ^ 2 ≤ (1 - α₁ / 2) * r j ^ 2 + (α₃ + α₄ / α₂)) := by
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩
  · have h1lt : 1 < α₂ * r j := (div_lt_iff₀' hα₂_pos).mp hj
    have hfrac : (1 / 2) * (α₁ / α₂) * r j ≤ α₁ * (r j ^ 2 / (1 + α₂ * r j)) := by
      have h1 : α₁ * (r j ^ 2 / (2 * (α₂ * r j))) ≤ α₁ * (r j ^ 2 / (1 + α₂ * r j)) := by
        gcongr; linarith
      rwa [show α₁ * (r j ^ 2 / (2 * (α₂ * r j))) = (1 / 2) * (α₁ / α₂) * r j by
        field_simp [hα₂_pos.ne']] at h1
    have h4 : α₄ * r j ≤ (1 / 4) * (α₁ / α₂) * r j := by
      simpa [show α₁ / (4 * α₂) * r j = (1 / 4) * (α₁ / α₂) * r j by ring] using
        mul_le_mul_of_nonneg_right hα₄_le (h_nonneg j)
    have h3 : α₃ ≤ (3 / 256) * (α₁ / α₂) * r j := by
      have h3' := hα₃_le
      rw [show (3 / 256) * (α₁ / α₂ ^ 2) = (3 / 256) * (α₁ / α₂) * (1 / α₂) by ring] at h3'
      exact h3'.trans (mul_le_mul_of_nonneg_left hj.le (by positivity))
    have hsq : r (j + 1) ^ 2 ≤ (r j - α₁ / (16 * α₂)) ^ 2 := by
      have hexp : (r j - α₁ / (16 * α₂)) ^ 2 =
          r j ^ 2 - (32 / 256) * (α₁ / α₂) * r j + (α₁ / (16 * α₂)) ^ 2 := by ring
      have : 0 ≤ (α₁ / α₂) * r j := mul_nonneg (by positivity) (h_nonneg j)
      linarith [h_rec j, sq_nonneg (α₁ / (16 * α₂))]
    have hr_ge : α₁ / (16 * α₂) ≤ r j := by
      have : α₁ / (16 * α₂) < 1 / α₂ := by rw [div_lt_div_iff₀ (by positivity) hα₂_pos]; nlinarith
      linarith
    exact le_of_pow_le_pow_left₀ two_ne_zero (sub_nonneg.mpr hr_ge) hsq
  · have hle1 : α₂ * r j ≤ 1 := (le_div_iff₀' hα₂_pos).mp hj
    have hden_pos : 0 < 1 + α₂ * r j := by nlinarith [h_nonneg j]
    have hfrac : α₁ * (r j ^ 2 / 2) ≤ α₁ * (r j ^ 2 / (1 + α₂ * r j)) := by gcongr; linarith
    have hα4r : α₄ * r j ≤ α₄ / α₂ := by
      simpa [div_eq_mul_inv] using mul_le_mul_of_nonneg_left hj hα₄_nonneg
    have hquad : r (j + 1) ^ 2 ≤ (1 - α₁ / 2) * r j ^ 2 + (α₃ + α₄ / α₂) := by linarith [h_rec j]
    have hc_le : α₃ + α₄ / α₂ ≤ (1 / 2) * (α₁ / α₂ ^ 2) := by
      have hα4_div : α₄ / α₂ ≤ (1 / 4) * (α₁ / α₂ ^ 2) := by
        simpa [show (α₁ / (4 * α₂)) / α₂ = (1 / 4) * (α₁ / α₂ ^ 2) by ring] using
          div_le_div_of_nonneg_right hα₄_le hα₂_pos.le
      have : 0 ≤ α₁ / α₂ ^ 2 := by positivity
      linarith
    have hstay_sq : r (j + 1) ^ 2 ≤ (1 / α₂) ^ 2 := by
      have : r j ^ 2 ≤ (1 / α₂) ^ 2 := pow_le_pow_left₀ (h_nonneg j) hj 2
      have : 0 ≤ 1 - α₁ / 2 := by linarith
      calc r (j + 1) ^ 2 ≤ (1 - α₁ / 2) * r j ^ 2 + (α₃ + α₄ / α₂) := hquad
        _ ≤ (1 - α₁ / 2) * (1 / α₂) ^ 2 + (1 / 2) * (α₁ / α₂ ^ 2) := by gcongr
        _ = (1 / α₂) ^ 2 := by field_simp [hα₂_pos.ne']; ring
    exact ⟨le_of_pow_le_pow_left₀ two_ne_zero (one_div_nonneg.mpr hα₂_pos.le) hstay_sq, hquad⟩

/-- Approximate `ε`-local strong-convexity convergence rate of `Weighted-GD` with the `PAMOO`
weight optimizer and unit step size relative to a maximum-curvature point `xHat ∈ 𝒞_ε`: for
`k < k₀`, `‖x k - xHat‖` decreases linearly at rate
`μ_L^ε ^ (3 / 2) / (256 * β ^ 2 * √m * Mf)`, and for `k ≥ k₀`, it contracts geometrically with
factor `(1 - 3 * μ_L^ε / (32 * β)) ^ ((k - k₀) / 2)` up to the dimensionally consistent residual
`√(16 * ε / (3 * μ_L^ε) + 16 * √(2 * ε / β) / (9 * √(μ_L^ε * m) * Mf))`. -/
theorem epsilon_pamoo_convergence [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β Mf ε : ℝ}
    (hβ : 0 < β) (hMf : 0 < Mf)
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_sc : ∀ i, Optimization.IsSelfConcordant (f i) Mf)
    (hε_pos : 0 < ε)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat_mem : xHat ∈ epsApproxSolutionSet f ε)
    (hxHat_max : pointMaxMinEigenvalue f xHat = epsLocalStrongConvex f ε)
    (hμL : 0 < epsLocalStrongConvex f ε)
    (hε_le : ε ≤ min (β / 8) (1 / (2 * β)) * epsLocalStrongConvex f ε ^ 3 /
      (4 ^ 4 * β ^ 4 * m * Mf ^ 2))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {w : ℕ → Fin m → ℝ}
    (hw : ∀ k, IsPamooWeight f xHat (x k) (w k))
    (hx : ∀ k, x (k + 1) = weightedGDStep f 1 (w k) (x k)) (k : ℕ) :
    let μL : ℝ := epsLocalStrongConvex f ε
    let k₀ : ℕ := Int.toNat ⌈4 ^ 4 * β *
      (‖x 0 - xHat‖ * (3 * Real.sqrt m * β * Mf / Real.sqrt μL) - 1) / (3 * μL)⌉
    if k₀ ≤ k then
      ‖x k - xHat‖ ≤ ‖x k₀ - xHat‖ * (1 - 3 * μL / (32 * β)) ^ (((k - k₀ : ℕ) : ℝ) / 2) +
        Real.sqrt (16 * ε / (3 * μL) +
          16 * Real.sqrt (2 * ε / β) / (9 * Real.sqrt (μL * m) * Mf))
    else
      ‖x k - xHat‖ ≤
        ‖x 0 - xHat‖ - k * (μL ^ ((3 : ℝ) / 2) / (256 * β ^ 2 * Real.sqrt m * Mf)) := by
  intro μL k₀
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
  have hf_conv : ∀ i, ConvexOn ℝ Set.univ (f i) := fun i ↦ (hf_sc i).convexOn
  have hμL_le : μL ≤ β :=
    epsLocalStrongConvex_le hf_smooth (fun i ↦ (hf_sc i).contDiff) ⟨xHat, hxHat_mem⟩
  obtain ⟨wStar, hwStar, hsc_lb⟩ := exists_weight_sc_quad_lower_bound hβ hMf hμL hμL_le
    hf_smooth hf_sc (x₀ := xHat) (lamLow := (3 / 4) * μL) (by linarith)
  have hg_smooth := weightedObjective_hasLipschitzGrad hf_smooth hwStar.1 hwStar.2
  obtain ⟨fStar, hfStar_le, hgap_xHat⟩ := eps_approx_weighted_bounds hxHat_mem hwStar
  set α₁ : ℝ := 3 * μL / (16 * β)
  set α₂ : ℝ := 3 * Real.sqrt m * β * Mf / Real.sqrt μL
  set α₃ : ℝ := ε / (2 * β)
  set α₄ : ℝ := Real.sqrt (ε / (2 * β))
  have hα₁_pos : 0 < α₁ := by positivity
  have hα₁_le : α₁ ≤ 3 / 16 := by
    rw [show α₁ = 3 * μL / (16 * β) from rfl, div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have hα₂_pos : 0 < α₂ := by positivity
  have hsqμ : Real.sqrt μL ≠ 0 := (Real.sqrt_pos.mpr hμL).ne'
  have hsqm : Real.sqrt m ≠ 0 := (Real.sqrt_pos.mpr hm_pos).ne'
  have hα₃_le_sq : α₃ ≤ (α₁ / (4 * α₂)) ^ 2 := by
    have hε_main := eps_le_cube_div_2048 hβ hMf (hε_le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity)))
    have hsqμ_sq : Real.sqrt μL ^ 2 = μL := Real.sq_sqrt hμL.le
    rw [show (α₁ / (4 * α₂)) ^ 2 = μL ^ 3 / (4096 * β ^ 4 * m * Mf ^ 2) by
      simp only [α₁, α₂, div_pow, mul_pow, hsqμ_sq, Real.sq_sqrt hm_pos.le]
      field_simp [hβ.ne', hμL.ne', hm_pos.ne', hMf.ne']; ring]
    have h1 := div_le_div_of_nonneg_right hε_main (by positivity : 0 ≤ 2 * β)
    rwa [show (μL ^ 3 / (2048 * β ^ 3 * m * Mf ^ 2)) / (2 * β) =
        μL ^ 3 / (4096 * β ^ 4 * m * Mf ^ 2) by
      field_simp [hβ.ne', hm_pos.ne', hMf.ne']; ring] at h1
  have hα₄_le : α₄ ≤ α₁ / (4 * α₂) := by
    simpa [Real.sqrt_sq (by positivity : 0 ≤ α₁ / (4 * α₂))] using Real.sqrt_le_sqrt hα₃_le_sq
  have hα₃_le : α₃ ≤ (3 / 256) * (α₁ / α₂ ^ 2) := by
    rw [show (α₁ / (4 * α₂)) ^ 2 = (α₁ / 16) * (α₁ / α₂ ^ 2) by ring] at hα₃_le_sq
    exact hα₃_le_sq.trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
  have h_rec : ∀ j : ℕ, ‖x (j + 1) - xHat‖ ^ 2 ≤
      ‖x j - xHat‖ ^ 2 - α₁ * (‖x j - xHat‖ ^ 2 / (1 + α₂ * ‖x j - xHat‖)) +
        α₃ + α₄ * ‖x j - xHat‖ := fun j ↦ by
    have hdesc := pamoo_one_step_descent hβ hf_smooth hf_conv (hw j) hwStar hfStar_le
    rw [← hx j] at hdesc
    have hgap_div : (weightedObjective f wStar xHat - fStar) / (2 * β) ≤ α₃ :=
      div_le_div_of_nonneg_right hgap_xHat (by positivity)
    have hcs := neg_sqrt_mul_norm_le_inner_grad hg_smooth hβ hfStar_le hgap_xHat (x j)
    have hgrad_div : Real.sqrt (2 * β * ε) / (2 * β) = α₄ := by
      refine ((Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_).symm
      rw [div_pow, Real.sq_sqrt (by positivity)]; field_simp [hβ.ne']
    have hnum := div_le_div_of_nonneg_right
      (by linarith [hsc_lb (x j)] : (3 / 4) * μL * ‖x j - xHat‖ ^ 2 /
          (2 * (1 + α₂ * ‖x j - xHat‖)) - Real.sqrt (2 * β * ε) * ‖x j - xHat‖ ≤
        weightedObjective f wStar (x j) - weightedObjective f wStar xHat)
      (by positivity : 0 ≤ 2 * β)
    rw [sub_div, mul_div_right_comm (Real.sqrt (2 * β * ε)), hgrad_div,
      show (3 / 4) * μL * ‖x j - xHat‖ ^ 2 / (2 * (1 + α₂ * ‖x j - xHat‖)) / (2 * β) =
          α₁ * (‖x j - xHat‖ ^ 2 / (1 + α₂ * ‖x j - xHat‖)) by
        simp only [α₁]; field_simp [hβ.ne', (by positivity : 1 + α₂ * ‖x j - xHat‖ ≠ 0)]; ring]
      at hnum
    linarith
  obtain ⟨h_inc, h_lin⟩ := pamoo_eps_step_invariants (r := fun j ↦ ‖x j - xHat‖)
    (fun _ ↦ norm_nonneg _) hα₁_pos hα₁_le hα₂_pos hα₃_le (Real.sqrt_nonneg _) hα₄_le h_rec
  have h_bound := two_regime_sq_iteration_bound (r := fun j ↦ ‖x j - xHat‖)
    (fun _ ↦ norm_nonneg _) (by positivity : 0 < α₁ / (16 * α₂))
    (by linarith : 0 < 1 - α₁ / 2) (by linarith : 1 - α₁ / 2 < 1) (by positivity) h_inc h_lin k
  have hk₀_eq : Int.toNat ⌈(‖x 0 - xHat‖ - 1 / α₂) / (α₁ / (16 * α₂))⌉ = k₀ := by
    congr 2; simp only [α₁, α₂]; field_simp [hβ.ne', hμL.ne', hsqμ, hsqm, hMf.ne']; ring
  have hrate_eq : 1 - α₁ / 2 = 1 - 3 * μL / (32 * β) := by simp only [α₁]; ring
  have hres_eq : (α₃ + α₄ / α₂) / (1 - (1 - α₁ / 2)) =
      16 * ε / (3 * μL) + 16 * Real.sqrt (2 * ε / β) / (9 * Real.sqrt (μL * m) * Mf) := by
    have h2α4 : 2 * α₄ = Real.sqrt (2 * ε / β) := by
      refine ((Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity)).mpr ?_).symm
      rw [mul_pow, Real.sq_sqrt (by positivity)]; field_simp [hβ.ne']
    have hsqμm : Real.sqrt (μL * m) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hterm1 : 2 * α₃ / α₁ = 16 * ε / (3 * μL) := by
      simp only [α₁, α₃]; field_simp [hβ.ne', hμL.ne']
    have hterm2 : 2 * α₄ / (α₁ * α₂) =
        16 * Real.sqrt (2 * ε / β) / (9 * Real.sqrt (μL * m) * Mf) := by
      rw [h2α4]; simp only [α₁, α₂]
      rw [show 3 * μL / (16 * β) * (3 * Real.sqrt m * β * Mf / Real.sqrt μL) =
          9 * Real.sqrt (μL * m) * Mf / 16 by
        rw [Real.sqrt_mul hμL.le m]; field_simp [hβ.ne', hsqμ]
        nlinarith [Real.mul_self_sqrt hμL.le]]
      field_simp [hsqμm, hMf.ne']
    rw [show (α₃ + α₄ / α₂) / (1 - (1 - α₁ / 2)) = 2 * α₃ / α₁ + 2 * α₄ / (α₁ * α₂) by
      field_simp [hα₁_pos.ne', hα₂_pos.ne']; ring, hterm1, hterm2]
  have hdec_eq : (α₁ / (16 * α₂)) * (k : ℝ) =
      (k : ℝ) * (μL ^ ((3 : ℝ) / 2) / (256 * β ^ 2 * Real.sqrt m * Mf)) := by
    rw [rpow_three_halves_eq hμL.le, mul_comm]; congr 1; simp only [α₁, α₂]
    field_simp [hβ.ne', hμL.ne', hsqμ, hsqm, hMf.ne']; ring
  dsimp only at h_bound; rw [hk₀_eq, hres_eq, hrate_eq, hdec_eq] at h_bound; exact h_bound

/-- Printed-residual specialization of `epsilon_pamoo_convergence` under `1 / 2 ≤ β`, where
`16 * √(2 * ε / β) ≤ 32 * √(2 * β * ε)` yields the residual
`√(16 * ε / (3 * μ_L^ε) + 32 * √(2 * β * ε) / (9 * √(μ_L^ε * m) * Mf))` for `k ≥ k₀`. -/
theorem epsilon_pamoo_convergence_of_half_le [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β Mf ε : ℝ}
    (hβ : 0 < β) (hβ_half : 1 / 2 ≤ β) (hMf : 0 < Mf)
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_sc : ∀ i, Optimization.IsSelfConcordant (f i) Mf)
    (hε_pos : 0 < ε)
    {xHat : EuclideanSpace ℝ (Fin n)} (hxHat_mem : xHat ∈ epsApproxSolutionSet f ε)
    (hxHat_max : pointMaxMinEigenvalue f xHat = epsLocalStrongConvex f ε)
    (hμL : 0 < epsLocalStrongConvex f ε)
    (hε_le : ε ≤ min (β / 8) (1 / (2 * β)) * epsLocalStrongConvex f ε ^ 3 /
      (4 ^ 4 * β ^ 4 * m * Mf ^ 2))
    {x : ℕ → EuclideanSpace ℝ (Fin n)} {w : ℕ → Fin m → ℝ}
    (hw : ∀ k, IsPamooWeight f xHat (x k) (w k))
    (hx : ∀ k, x (k + 1) = weightedGDStep f 1 (w k) (x k)) (k : ℕ) :
    let μL : ℝ := epsLocalStrongConvex f ε
    let k₀ : ℕ := Int.toNat ⌈4 ^ 4 * β *
      (‖x 0 - xHat‖ * (3 * Real.sqrt m * β * Mf / Real.sqrt μL) - 1) / (3 * μL)⌉
    if k₀ ≤ k then
      ‖x k - xHat‖ ≤ ‖x k₀ - xHat‖ * (1 - 3 * μL / (32 * β)) ^ (((k - k₀ : ℕ) : ℝ) / 2) +
        Real.sqrt (16 * ε / (3 * μL) +
          32 * Real.sqrt (2 * β * ε) / (9 * Real.sqrt (μL * m) * Mf))
    else
      ‖x k - xHat‖ ≤
        ‖x 0 - xHat‖ - k * (μL ^ ((3 : ℝ) / 2) / (256 * β ^ 2 * Real.sqrt m * Mf)) := by
  have hmain := epsilon_pamoo_convergence hβ hMf hf_smooth hf_sc hε_pos hxHat_mem hxHat_max
    hμL hε_le hw hx k
  dsimp only at hmain ⊢
  split_ifs at hmain ⊢ with hk
  · have hnum : 16 * Real.sqrt (2 * ε / β) ≤ 32 * Real.sqrt (2 * β * ε) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        show 16 ^ 2 * (2 * ε / β) = 512 * ε / β by ring, div_le_iff₀ hβ]
      nlinarith [sq_nonneg (β - 1 / 2)]
    exact hmain.trans (by gcongr)
  · exact hmain

/-- Approximate convergence in `ε`-AAMOO for `PAMOO` in `f₂ * ε ^ (1 / 4)` residual form:
whenever `𝒞_ε` is nonempty with `0 < μ_L^ε` and `ε` satisfies the smallness threshold, there
exists a maximum-curvature point `xHat ∈ 𝒞_ε` towards which `PAMOO` iterates decrease linearly
for `k < k₀` and converge geometrically up to `f₂ * ε ^ (1 / 4)` for `k ≥ k₀`, where `f₂`
depends only on `β`, `μ_L^ε`, `m`, and `Mf`. -/
theorem informal_epsilon_aamoo_pamoo [NeZero n] [NeZero m]
    {f : Fin m → EuclideanSpace ℝ (Fin n) → ℝ} {β Mf ε : ℝ}
    (hβ : 0 < β) (hMf : 0 < Mf)
    (hf_smooth : ∀ i, TauCeti.HasLipschitzGrad β (f i) (gradient (f i)))
    (hf_sc : ∀ i, Optimization.IsSelfConcordant (f i) Mf)
    (hne : (epsApproxSolutionSet f ε).Nonempty)
    (hε_pos : 0 < ε) (hμL : 0 < epsLocalStrongConvex f ε)
    (hε_le : ε ≤ min (β / 8) (1 / (2 * β)) * epsLocalStrongConvex f ε ^ 3 /
      (4 ^ 4 * β ^ 4 * m * Mf ^ 2)) :
    let μL : ℝ := epsLocalStrongConvex f ε
    let f₂ : ℝ := Real.sqrt (32 * Real.sqrt (2 / β) / (9 * Real.sqrt (μL * m) * Mf))
    let f₃ : ℝ := μL ^ ((3 : ℝ) / 2) / (256 * β ^ 2 * Real.sqrt m * Mf)
    ∃ xHat ∈ epsApproxSolutionSet f ε,
      pointMaxMinEigenvalue f xHat = μL ∧
      ∀ {x : ℕ → EuclideanSpace ℝ (Fin n)} {w : ℕ → Fin m → ℝ},
        (∀ k, IsPamooWeight f xHat (x k) (w k)) →
        (∀ k, x (k + 1) = weightedGDStep f 1 (w k) (x k)) →
        let k₀ : ℕ := Int.toNat ⌈4 ^ 4 * β *
          (‖x 0 - xHat‖ * (3 * Real.sqrt m * β * Mf / Real.sqrt μL) - 1) / (3 * μL)⌉
        ∀ k : ℕ,
          if k₀ ≤ k then
            ‖x k - xHat‖ ≤
              ‖x k₀ - xHat‖ * (1 - (3 / 32 : ℝ) * (μL / β)) ^ (((k - k₀ : ℕ) : ℝ) / 2) +
                f₂ * ε ^ ((1 : ℝ) / 4)
          else
            ‖x k - xHat‖ ≤ ‖x 0 - xHat‖ - f₃ * k := by
  intro μL f₂ f₃
  have hε_le_comp : ε ≤ (β / 8) * μL ^ 3 / (4 ^ 4 * β ^ 4 * m * Mf ^ 2) :=
    hε_le.trans (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (min_le_left _ _) (by positivity)) (by positivity))
  obtain ⟨xHat, hxHat_mem, _, hxHat_max⟩ :=
    exists_max_curvature_in_epsApproxSolutionSet hβ hMf hf_smooth hf_sc hne hμL hε_le_comp
  refine ⟨xHat, hxHat_mem, hxHat_max, fun {x w} hw hx ↦ ?_⟩
  intro k₀ k
  have hmain := epsilon_pamoo_convergence hβ hMf hf_smooth hf_sc hε_pos hxHat_mem hxHat_max
    hμL hε_le hw hx k
  dsimp only [k₀] at hmain ⊢
  split_ifs at hmain ⊢ with hk
  · have hμL_le : μL ≤ β := epsLocalStrongConvex_le hf_smooth (fun i ↦ (hf_sc i).contDiff) hne
    have hterm_le : 16 * ε / (3 * μL) ≤
        16 * Real.sqrt (2 * ε / β) / (9 * Real.sqrt (μL * m) * Mf) := by
      refine le_of_pow_le_pow_left₀ two_ne_zero (by positivity) ?_
      have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr (NeZero.pos m)
      rw [div_pow, div_pow, mul_pow, mul_pow, mul_pow, mul_pow, mul_pow,
        Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
        div_le_div_iff₀ (by positivity) (by positivity)]
      have hε_simple : 2048 * β * m * Mf ^ 2 * ε ≤ μL := by
        have hεb := eps_le_cube_div_2048 hβ hMf hε_le_comp
        have hmul : 2048 * β ^ 3 * m * Mf ^ 2 * ε ≤ μL ^ 3 := by
          rwa [le_div_iff₀ (by positivity), mul_comm] at hεb
        have hμ3 : μL ^ 3 ≤ β ^ 2 * μL := by nlinarith [pow_le_pow_left₀ hμL.le hμL_le 2]
        nlinarith [sq_pos_of_pos hβ]
      rw [show 16 ^ 2 * (2 * ε / β) * (3 ^ 2 * μL ^ 2) =
          16 ^ 2 * (2 * ε) * (3 ^ 2 * μL ^ 2) / β by ring, le_div_iff₀ hβ]
      have h9 : 9 ^ 2 * (m : ℝ) * Mf ^ 2 * β * ε ≤ 18 * μL := by nlinarith
      nlinarith [mul_pos hμL hε_pos]
    have hsum : 16 * ε / (3 * μL) + 16 * Real.sqrt (2 * ε / β) / (9 * Real.sqrt (μL * m) * Mf) ≤
        (32 * Real.sqrt (2 / β) / (9 * Real.sqrt (μL * m) * Mf)) * Real.sqrt ε := by
      rw [show Real.sqrt (2 * ε / β) = Real.sqrt (2 / β) * Real.sqrt ε by
        rw [show 2 * ε / β = (2 / β) * ε by ring, Real.sqrt_mul (by positivity)]] at hterm_le ⊢
      have : 16 * (Real.sqrt (2 / β) * Real.sqrt ε) / (9 * Real.sqrt (μL * m) * Mf) +
          16 * (Real.sqrt (2 / β) * Real.sqrt ε) / (9 * Real.sqrt (μL * m) * Mf) =
          (32 * Real.sqrt (2 / β) / (9 * Real.sqrt (μL * m) * Mf)) * Real.sqrt ε := by ring
      linarith
    have hsqrt_le : Real.sqrt (16 * ε / (3 * μL) +
        16 * Real.sqrt (2 * ε / β) / (9 * Real.sqrt (μL * m) * Mf)) ≤ f₂ * ε ^ ((1 : ℝ) / 4) := by
      refine (Real.sqrt_le_sqrt hsum).trans_eq ?_
      rw [Real.sqrt_mul (by positivity)]
      congr 1; rw [Real.sqrt_eq_rpow, Real.sqrt_eq_rpow, ← Real.rpow_mul hε_pos.le]; norm_num
    rw [show (3 / 32 : ℝ) * (μL / β) = 3 * μL / (32 * β) by ring]; linarith
  · rw [mul_comm f₃ (k : ℝ)]; exact hmain

end Papers.arxiv_2502_14096
