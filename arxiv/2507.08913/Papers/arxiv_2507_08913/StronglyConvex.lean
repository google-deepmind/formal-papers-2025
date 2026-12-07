module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Qi He, Peiran Yu, Ziyi Chen, Heng Huang,
   "Revisiting Convergence: Shuffling Complexity Beyond Lipschitz Smoothness", arXiv:2507.08913
   (v1), https://arxiv.org/abs/2507.08913. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_08913.Algorithm
public import Papers.arxiv_2507_08913.Nonconvex
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Strongly Convex Convergence Analysis for Shuffling Gradient Methods

Strongly convex convergence guarantees for shuffling-type gradient methods under subquadratic
generalized $\ell$-smoothness (`icml_2025.tex`,
`arXiv:2507.08913v1`), formalized under standard Lean axioms.

## Main declarations

- **Strong-convexity preliminaries**:
  `Papers.arxiv_2507_08913.polyak_lojasiewicz_of_strongConvex`,
  `Papers.arxiv_2507_08913.exists_isMinOn_of_strongConvex`,
  `Papers.arxiv_2507_08913.strongConvex_le_ballLSmooth`.
- **Stopping-time lower bound & counterexample**:
  `Papers.arxiv_2507_08913.escapeTime_gt_of_lt`,
  `Papers.arxiv_2507_08913.lemma_valueofH_counterexample`.
- **Random reshuffling theorem**:
  `Papers.arxiv_2507_08913.strongly_convex_random_reshuffling`.
- **Sublevel gradient bound & arbitrary shuffling theorem**:
  `Papers.arxiv_2507_08913.sublevelSet`,
  `Papers.arxiv_2507_08913.sublevelMaxGradNorm`,
  `Papers.arxiv_2507_08913.strongly_convex_arbitrary_shuffling`.
- **Intended-domain non-vacuity witness**:
  `Papers.arxiv_2507_08913.strongly_convex_hypotheses_nonempty`.

## Source correspondence

From `icml_2025.tex` (`arXiv:2507.08913v1`):
- Assumption 4.7 (`icml_2025.tex:346-349`):
  `polyak_lojasiewicz_of_strongConvex`, `exists_isMinOn_of_strongConvex`,
  `strongConvex_le_ballLSmooth`.
- Lemma A.8 (`icml_2025.tex:929-944`):
  `escapeTime_gt_of_lt` (repaired with `escapeTime < T`) and `lemma_valueofH_counterexample`.
- Theorem 4.8 (`icml_2025.tex:351-358`, proof `946-989`):
  `strongly_convex_random_reshuffling`.
- Theorem 4.9 (`icml_2025.tex:367-374`, proof `991-1005`):
  `sublevelSet`, `sublevelMaxGradNorm`, `strongly_convex_arbitrary_shuffling`.
-/

public section

open Filter MeasureTheory Set
open scoped BigOperators RealInnerProductSpace Topology

namespace Papers.arxiv_2507_08913

/-! ### Strong-convexity preliminaries -/

section StronglyConvexPreliminaries

private lemma hasFDerivAt_innerSL_gradient {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {F : E → ℝ} {w : E}
    (hF : DifferentiableAt ℝ F w) :
    HasFDerivAt F (innerSL ℝ (gradient F w)) w := by
  convert hF.hasGradientAt.hasFDerivAt using 1; ext v; simp

private lemma strongConvexOn_half_norm_sq {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] :
    StrongConvexOn Set.univ 1 (fun w : E ↦ ‖w‖ ^ 2 / 2) := by
  rw [strongConvexOn_iff_convex]
  have h0 : (fun x : E ↦ ‖x‖ ^ 2 / 2 - 1 / 2 * ‖x‖ ^ 2) = fun _ ↦ 0 := by ext x; ring
  rw [h0]; exact convexOn_const 0 convex_univ

/-- Polyak-Lojasiewicz inequality for differentiable `μ`-strongly convex functions (`0 < μ`):
for any `w, wStar : E`, `2 * μ * (F w - F wStar) ≤ ‖∇ F w‖^2`. -/
theorem polyak_lojasiewicz_of_strongConvex {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [CompleteSpace E] {μ : ℝ} {F : E → ℝ} {wStar : E}
    (hstrong : StrongConvexOn Set.univ μ F) (hdiff : Differentiable ℝ F) (hμ : 0 < μ) (w : E) :
    2 * μ * (F w - F wStar) ≤ ‖gradient F w‖ ^ 2 := by
  have hquad := hstrong.add_inner_add_half_le_of_hasFDerivAt
    (hasFDerivAt_innerSL_gradient (hdiff w)) wStar
  have hsq : 0 ≤ ‖gradient F w - μ • (w - wStar)‖ ^ 2 := sq_nonneg _
  rw [norm_sub_sq_real, norm_smul, Real.norm_of_nonneg hμ.le, mul_pow,
    real_inner_smul_right] at hsq
  have hcomm : ⟪gradient F w, wStar - w⟫ = -⟪gradient F w, w - wStar⟫ := by
    rw [show wStar - w = -(w - wStar) by abel, inner_neg_right]
  rw [hcomm, norm_sub_rev wStar w] at hquad
  linarith [show 2 * μ * (F w - F wStar) ≤
    2 * μ * ⟪gradient F w, w - wStar⟫ - μ ^ 2 * ‖w - wStar‖ ^ 2 by nlinarith [hquad, hμ]]

/-- Every differentiable `μ`-strongly convex function (`0 < μ`) on `EuclideanSpace ℝ (Fin d)`
attains its global minimum. -/
theorem exists_isMinOn_of_strongConvex {d : ℕ} {μ : ℝ} {F : EuclideanSpace ℝ (Fin d) → ℝ}
    (hstrong : StrongConvexOn Set.univ μ F) (hdiff : Differentiable ℝ F) (hμ : 0 < μ) :
    ∃ wStar : EuclideanSpace ℝ (Fin d), IsMinOn F Set.univ wStar := by
  set R : ℝ := 2 * ‖gradient F 0‖ / μ + 1
  have hR_pos : 0 < R := by positivity
  obtain ⟨wStar, _, hwStar_min⟩ :=
    (isCompact_closedBall (0 : EuclideanSpace ℝ (Fin d)) R).exists_isMinOn
      ⟨0, Metric.mem_closedBall_self hR_pos.le⟩ hdiff.continuous.continuousOn
  refine ⟨wStar, fun y _ ↦ ?_⟩
  by_cases hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R
  · exact hwStar_min hy
  · have hy_gt : R < ‖y‖ := by simpa [Metric.mem_closedBall, dist_eq_norm] using hy
    have hquad := hstrong.add_inner_add_half_le_of_hasFDerivAt
      (hasFDerivAt_innerSL_gradient (hdiff 0)) y
    simp only [sub_zero] at hquad
    have hcs : -(‖gradient F 0‖ * ‖y‖) ≤ ⟪gradient F 0, y⟫ :=
      (abs_le.1 (abs_real_inner_le_norm (gradient F 0) y)).1
    have h2 : 2 * ‖gradient F 0‖ < μ * ‖y‖ := by
      simpa [mul_comm] using (div_lt_iff₀ hμ).1 (by linarith : 2 * ‖gradient F 0‖ / μ < ‖y‖)
    have hgrow : 0 < -(‖gradient F 0‖ * ‖y‖) + μ / 2 * ‖y‖ ^ 2 := by
      nlinarith [hR_pos.trans hy_gt]
    have hlt : F wStar < F y :=
      calc F wStar ≤ F 0 := hwStar_min (Metric.mem_closedBall_self hR_pos.le)
        _ < F 0 + (-(‖gradient F 0‖ * ‖y‖) + μ / 2 * ‖y‖ ^ 2) := lt_add_of_pos_right _ hgrow
        _ ≤ F 0 + ⟪gradient F 0, y⟫ + μ / 2 * ‖y‖ ^ 2 := by linarith [hcs]
        _ ≤ F y := hquad
    exact hlt.le

/-- On a nontrivial Euclidean space (`1 ≤ d`), the strong convexity constant `μ ≥ 0` cannot exceed
`ℓ 0` for any `IsBallLSmooth ℓ F`. -/
theorem strongConvex_le_ballLSmooth {d : ℕ} {μ : ℝ} {ℓ : ℝ → ℝ}
    {F : EuclideanSpace ℝ (Fin d) → ℝ} (hd : 1 ≤ d)
    (hstrong : StrongConvexOn Set.univ μ F) (hsmooth : Optimization.IsBallLSmooth ℓ F)
    (hμ : 0 ≤ μ) :
    μ ≤ ℓ 0 := by
  rcases hμ.eq_or_lt with rfl | hμ_pos
  · exact (hsmooth.pos le_rfl).le
  · obtain ⟨wStar, hwStar⟩ := exists_isMinOn_of_strongConvex hstrong hsmooth.differentiable hμ_pos
    have hgrad0 : gradient F wStar = 0 := by
      have h0 : innerSL ℝ (gradient F wStar) = 0 :=
        (hwStar.isLocalMin Filter.univ_mem).hasFDerivAt_eq_zero
          (hasFDerivAt_innerSL_gradient (hsmooth.differentiable wStar))
      have hsq : ‖gradient F wStar‖ ^ 2 = 0 := by
        simpa [real_inner_self_eq_norm_sq] using DFunLike.congr_fun h0 (gradient F wStar)
      exact norm_eq_zero.1 (sq_eq_zero_iff.1 hsq)
    let e : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 (fun i : Fin d ↦ if i.1 = 0 then 1 else 0)
    have he_norm : ‖e‖ = 1 := by
      rw [EuclideanSpace.norm_eq]
      have hsum : ∑ i : Fin d, ‖e i‖ ^ 2 = 1 := by
        rw [Finset.sum_eq_single ⟨0, hd⟩]
        · simp [e]
        · intro b _ hb
          have hb0 : b.1 ≠ 0 := fun h ↦ hb (Fin.ext h)
          simp [e, hb0]
        · intro h; exact (h (Finset.mem_univ _)).elim
      rw [hsum, Real.sqrt_one]
    have hμ_le_C : ∀ C : ℝ, 0 < C → μ ≤ ℓ C := fun C hC ↦ by
      have hℓC : 0 < ℓ C := hsmooth.pos hC.le
      set r : ℝ := C / ℓ C
      have hr : 0 < r := div_pos hC hℓC
      let v : EuclideanSpace ℝ (Fin d) := wStar + r • e
      have hv_norm : ‖v - wStar‖ = r := by
        simp [v, norm_smul, Real.norm_of_nonneg hr.le, he_norm]
      have hv_ball : v ∈ Metric.closedBall wStar (C / ℓ (‖gradient F wStar‖ + C)) := by
        rw [Metric.mem_closedBall, dist_eq_norm, hgrad0, norm_zero, zero_add, hv_norm]
      have hw_ball : wStar ∈ Metric.closedBall wStar (C / ℓ (‖gradient F wStar‖ + C)) :=
        Metric.mem_closedBall_self (by rw [hgrad0, norm_zero, zero_add]; exact hr.le)
      have hlip := hsmooth.lipschitz_closedBall wStar hC hv_ball hw_ball
      rw [hgrad0, norm_zero, zero_add, sub_zero] at hlip
      have hlow1 := hstrong.add_inner_add_half_le_of_hasFDerivAt
        (hasFDerivAt_innerSL_gradient (hsmooth.differentiable wStar)) v
      have hlow2 := hstrong.add_inner_add_half_le_of_hasFDerivAt
        (hasFDerivAt_innerSL_gradient (hsmooth.differentiable v)) wStar
      rw [norm_sub_rev wStar v, show wStar - v = -(v - wStar) by abel, inner_neg_right] at hlow2
      rw [hgrad0, inner_zero_left, add_zero] at hlow1
      have hadd : μ * ‖v - wStar‖ ^ 2 ≤ ⟪gradient F v, v - wStar⟫ := by linarith
      have hcs := hadd.trans (real_inner_le_norm (gradient F v) (v - wStar))
      have hmul : μ * ‖v - wStar‖ ^ 2 ≤ ℓ C * ‖v - wStar‖ ^ 2 := by
        nlinarith [hlip, norm_nonneg (v - wStar)]
      exact le_of_mul_le_mul_right hmul (by rw [hv_norm]; positivity)
    have htend : Tendsto ℓ (𝓝[>] 0) (𝓝 (ℓ 0)) :=
      (hsmooth.continuousOn 0 (Set.mem_Ici.2 le_rfl)).tendsto.mono_left
        (nhdsWithin_mono 0 fun _ hx ↦ Set.mem_Ici.2 (le_of_lt hx))
    exact ge_of_tendsto htend
      (by filter_upwards [self_mem_nhdsWithin] with C hC; exact hμ_le_C C hC)

end StronglyConvexPreliminaries

/-! ### Stopping-time lower bound (Lemma A.8) and counterexample -/

section EscapeTimeAndErratum

/-- Sharp repair of Lemma A.8 (`icml_2025.tex:929-944`): for any real scalar `c`
(in particular `c = Real.log (4 / ε)` for `ε > 0`), if `(3 * σ ^ 2 / (4 * μ)) * c + Δ₁ ≤ H` and
the algorithm escapes before `T` (`escapeTime ... < T`), then
`(2 / (μ * η)) * c < (escapeTime ... : ℝ)`. -/
theorem escapeTime_gt_of_lt {d n T : ℕ} {ℓ : ℝ → ℝ} {A σ μ c η : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} (hn : 1 ≤ n)
    (hlow : BddBelow (Set.range (finiteSumObj f)))
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hvar : HasBoundedGradientVariance A σ f)
    (hμ : 0 < μ) (hη_pos : 0 < η)
    {πSeq : ℕ → Equiv.Perm (Fin n)} {w₀ : EuclideanSpace ℝ (Fin d)} {H : ℝ}
    (hη_ub : η ≤ 1 / (ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
        Optimization.gradSublevelSup ℓ H + Real.sqrt (2 * (n : ℝ)) * σ)) *
      Real.sqrt (2 * (3 * A + 2))))
    (hH_lb : (3 * σ ^ 2 / (4 * μ)) * c +
        (finiteSumObj f w₀ - objInf (finiteSumObj f)) ≤ H)
    (hlt : escapeTime f (fun _ ↦ η) πSeq w₀ T H < T) :
    (2 / (μ * η)) * c <
      (escapeTime f (fun _ ↦ η) πSeq w₀ T H : ℝ) := by
  set τ := escapeTime f (fun _ ↦ η) πSeq w₀ T H
  set G := Optimization.gradSublevelSup ℓ H
  set G' := Real.sqrt (2 * (1 + (n : ℝ) * A)) * G + Real.sqrt (2 * (n : ℝ)) * σ
  set L := ℓ (2 * G')
  have hG0 : 0 ≤ G := Optimization.gradSublevelSup_nonneg ℓ H
  have hA : 0 < A := hvar.pos_A
  have hσ : 0 < σ := hvar.pos_sigma
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hL_pos : 0 < L := hsmooth.subquadratic.pos (by positivity)
  have hη_half : η ≤ 1 / (2 * L) := by
    have hsq : 2 ≤ Real.sqrt (2 * (3 * A + 2)) :=
      calc (2 : ℝ) = Real.sqrt (2 ^ 2) := (Real.sqrt_sq (by norm_num)).symm
        _ ≤ Real.sqrt (2 * (3 * A + 2)) := Real.sqrt_le_sqrt (by linarith)
    exact hη_ub.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hη2L : η ^ 2 * L ^ 2 * (3 * A + 2) / 2 ≤ 1 / 4 := by
    have hmul : η * (L * Real.sqrt (2 * (3 * A + 2))) ≤ 1 := (le_div_iff₀ (by positivity)).1 hη_ub
    have hsq : (η * (L * Real.sqrt (2 * (3 * A + 2)))) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq; linarith
  have hLη_sq : L ^ 2 * η ^ 2 ≤ 1 / 4 := by
    have hmul : η * (2 * L) ≤ 1 := (le_div_iff₀ (by positivity)).1 hη_half
    have hsq : (η * (2 * L)) ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (by positivity) hmul 2
    linarith [show (η * (2 * L)) ^ 2 = 4 * (L ^ 2 * η ^ 2) by ring]
  have hstep : ∀ t < τ, finiteSumObj f (shufflingIterate f (fun _ ↦ η) πSeq w₀ (t + 1)) -
      finiteSumObj f (shufflingIterate f (fun _ ↦ η) πSeq w₀ t) ≤ (3 / 8 : ℝ) * η * σ ^ 2 := by
    intro t ht
    have hed := epoch_descent_le hn hlow hsmooth hvar ht hη_pos.le hη_half
    have hη_sqrt3 : η ≤ 1 / (L * Real.sqrt 3) :=
      hη_half.trans (one_div_le_one_div_of_le (by positivity)
        (by nlinarith [show Real.sqrt 3 ≤ 2 by rw [Real.sqrt_le_left (by norm_num)]; norm_num]))
    have hdrift := sum_epoch_drift_sq_le hn hsmooth.comp_smooth hvar
      (norm_component_grad_le_of_lt_escapeTime hn hlow hsmooth hvar ht) hη_pos.le hη_sqrt3 (πSeq t)
    have h1 : finiteSumObj f (shufflingIterate f (fun _ ↦ η) πSeq w₀ (t + 1)) -
        finiteSumObj f (shufflingIterate f (fun _ ↦ η) πSeq w₀ t) ≤
        -(η / 2) * ‖gradient (finiteSumObj f) (shufflingIterate f (fun _ ↦ η) πSeq w₀ t)‖ ^ 2 +
          (η * L ^ 2 / (2 * (n : ℝ))) * ((n : ℝ) * η ^ 2 *
            ((3 * A + 2) * ‖gradient (finiteSumObj f)
              (shufflingIterate f (fun _ ↦ η) πSeq w₀ t)‖ ^ 2 + 3 * σ ^ 2)) := by
      refine hed.trans ?_; gcongr; simpa only [epochIter_def] using hdrift
    have hfac : -(η / 2) * ‖gradient (finiteSumObj f)
          (shufflingIterate f (fun _ ↦ η) πSeq w₀ t)‖ ^ 2 +
        (η * L ^ 2 / (2 * (n : ℝ))) * ((n : ℝ) * η ^ 2 *
          ((3 * A + 2) * ‖gradient (finiteSumObj f)
            (shufflingIterate f (fun _ ↦ η) πSeq w₀ t)‖ ^ 2 + 3 * σ ^ 2)) =
        η * (η ^ 2 * L ^ 2 * (3 * A + 2) / 2 - 1 / 2) *
          ‖gradient (finiteSumObj f) (shufflingIterate f (fun _ ↦ η) πSeq w₀ t)‖ ^ 2 +
        (3 / 2) * η * (L ^ 2 * η ^ 2) * σ ^ 2 := by field_simp [hn_pos.ne']; ring
    have hgrad_neg : η * (η ^ 2 * L ^ 2 * (3 * A + 2) / 2 - 1 / 2) *
        ‖gradient (finiteSumObj f) (shufflingIterate f (fun _ ↦ η) πSeq w₀ t)‖ ^ 2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hη_pos.le (by linarith))
        (sq_nonneg _)
    have hnoise_le : (3 / 2 : ℝ) * η * (L ^ 2 * η ^ 2) * σ ^ 2 ≤ (3 / 8 : ℝ) * η * σ ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hLη_sq (by positivity : 0 ≤ (3 / 2 : ℝ) * η)) (sq_nonneg σ)
      linarith
    linarith
  have htel : finiteSumObj f (shufflingIterate f (fun _ ↦ η) πSeq w₀ τ) - finiteSumObj f w₀ ≤
      (τ : ℝ) * ((3 / 8 : ℝ) * η * σ ^ 2) := by
    have hsum := Finset.sum_range_sub
      (fun t ↦ finiteSumObj f (shufflingIterate f (fun _ ↦ η) πSeq w₀ t)) τ
    rw [shufflingIterate_zero] at hsum
    calc finiteSumObj f (shufflingIterate f (fun _ ↦ η) πSeq w₀ τ) - finiteSumObj f w₀
        = ∑ t ∈ Finset.range τ, (finiteSumObj f (shufflingIterate f (fun _ ↦ η) πSeq w₀ (t + 1)) -
            finiteSumObj f (shufflingIterate f (fun _ ↦ η) πSeq w₀ t)) := hsum.symm
      _ ≤ ∑ _t ∈ Finset.range τ, ((3 / 8 : ℝ) * η * σ ^ 2) :=
          Finset.sum_le_sum fun t ht ↦ hstep t (Finset.mem_range.1 ht)
      _ = (τ : ℝ) * ((3 / 8 : ℝ) * η * σ ^ 2) := by simp
  have hdiff_lt : (3 * σ ^ 2 / (4 * μ)) * c <
      (τ : ℝ) * ((3 / 8 : ℝ) * η * σ ^ 2) := by linarith [lt_sub_objInf_of_escapeTime_lt hlt]
  rw [← div_lt_iff₀ (by positivity)] at hdiff_lt
  refine lt_of_eq_of_lt ?_ hdiff_lt
  have hμ0 : μ ≠ 0 := hμ.ne'; have hη0 : η ≠ 0 := hη_pos.ne'; have hσ0 : σ ≠ 0 := hσ.ne'
  field_simp; ring

/-- Genuine counterexample refuting the unconditioned statement of Lemma A.8
(`icml_2025.tex:931`) on `d = 1, n = 1, f _ w = ‖w‖^2 / 2, T = 1, ε = 1 / 100`:
all standing assumptions and stepsize conditions hold, yet
`(escapeTime ... + 1 : ℝ) ≤ 2 < (2 / (μ * η)) * Real.log (4 / ε)`. -/
theorem lemma_valueofH_counterexample :
    ∃ (f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ) (ℓ : ℝ → ℝ) (A σ μ ε η : ℝ)
      (πSeq : ℕ → Equiv.Perm (Fin 1)) (w₀ : EuclideanSpace ℝ (Fin 1)) (T : ℕ) (H : ℝ),
      BddBelow (Set.range (finiteSumObj f)) ∧
      HasSubquadraticComponentSmoothness ℓ f ∧
      HasBoundedGradientVariance A σ f ∧
      StrongConvexOn Set.univ μ (finiteSumObj f) ∧
      0 < μ ∧ 0 < ε ∧ 0 < η ∧ 0 < T ∧
      let Δ₁ := finiteSumObj f w₀ - objInf (finiteSumObj f)
      let G := Optimization.gradSublevelSup ℓ H
      let G' := Real.sqrt (2 * (1 + (1 : ℝ) * A)) * G + Real.sqrt (2 * (1 : ℝ)) * σ
      let L := ℓ (2 * G')
      η ≤ 1 / (L * Real.sqrt (2 * (3 * A + 2))) ∧
      (3 * σ ^ 2 / (4 * μ)) * Real.log (4 / ε) + Δ₁ ≤ H ∧
      ((escapeTime f (fun _ ↦ η) πSeq w₀ T H + 1 : ℕ) : ℝ) <
        (2 / (μ * η)) * Real.log (4 / ε) := by
  let f : Fin 1 → EuclideanSpace ℝ (Fin 1) → ℝ := fun _ w ↦ ‖w‖ ^ 2 / 2
  let ℓ : ℝ → ℝ := fun _ ↦ 1
  let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let πSeq : ℕ → Equiv.Perm (Fin 1) := fun _ ↦ 1
  let H : ℝ := (3 / 4 : ℝ) * Real.log 400 + 1 / 2
  have hobj_eq : finiteSumObj f = fun w ↦ ‖w‖ ^ 2 / 2 := by
    ext w; simp [finiteSumObj_apply, f]
  have hgrad_half : ∀ w : EuclideanSpace ℝ (Fin 1),
      gradient (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2) w = w := fun w ↦
    (hasGradientAt_iff_hasFDerivAt.2
      ((TauCeti.hasLipschitzGrad_half_norm_sq
        (E := EuclideanSpace ℝ (Fin 1))).hasFDerivAt w)).gradient
  have hlow : BddBelow (Set.range (finiteSumObj f)) :=
    ⟨0, fun y ⟨x, hx⟩ ↦ hx ▸ hobj_eq ▸ by positivity⟩
  have hinf : objInf (finiteSumObj f) = 0 := by
    rw [objInf_def]
    refine le_antisymm (csInf_le hlow ⟨0, by rw [hobj_eq]; simp⟩)
      (le_csInf (Set.range_nonempty _) fun y ⟨x, hx⟩ ↦ hx ▸ hobj_eq ▸ by positivity)
  have hsmooth : HasSubquadraticComponentSmoothness ℓ f := by
    rw [hasSubquadraticComponentSmoothness_iff]
    refine ⟨Optimization.isSubquadraticModulus_const zero_lt_one, ?_, fun _ ↦ ?_⟩
    · rw [hobj_eq]; exact Optimization.isBallLSmooth_half_norm_sq
    · exact Optimization.isBallLSmooth_half_norm_sq
  have hvar : HasBoundedGradientVariance 1 1 f := by
    rw [hasBoundedGradientVariance_iff]
    refine ⟨zero_lt_one, zero_lt_one, fun w ↦ ?_⟩
    simp only [hobj_eq, f, hgrad_half, Nat.cast_one, inv_one, one_mul, Finset.univ_unique,
      Fin.default_eq_zero, Finset.sum_singleton, sub_self, norm_zero, zero_pow two_ne_zero,
      mul_zero]
    positivity
  have hstrong : StrongConvexOn Set.univ 1 (finiteSumObj f) := by
    rw [hobj_eq]; exact strongConvexOn_half_norm_sq
  have hw₀_norm : ‖w₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [w₀]
  have hΔ₁ : finiteSumObj f w₀ - objInf (finiteSumObj f) = 1 / 2 := by
    rw [hinf, hobj_eq, sub_zero]; change ‖w₀‖ ^ 2 / 2 = 1 / 2; rw [hw₀_norm]; norm_num
  have hlog2 : 2 < Real.log 400 := by
    have hhalf : (1 / 2 : ℝ) ≤ Real.exp (-(1 / 2 : ℝ)) := by
      linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]
    have he_half : Real.exp (1 / 2 : ℝ) ≤ 2 := by
      rw [show (1 / 2 : ℝ) = -(-(1 / 2 : ℝ)) by ring, Real.exp_neg]
      exact (inv_le_iff_one_le_mul₀ (Real.exp_pos _)).2 (by linarith)
    have he2 : Real.exp 2 ≤ 16 := by
      calc Real.exp 2 = Real.exp (1 / 2 : ℝ) ^ 4 := by rw [← Real.exp_nat_mul]; norm_num
        _ ≤ 2 ^ 4 := pow_le_pow_left₀ (Real.exp_pos _).le he_half 4
        _ = 16 := by norm_num
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos 2) (by linarith : Real.exp 2 < 400)
  refine ⟨f, ℓ, 1, 1, 1, 1 / 100, 1 / 4, πSeq, w₀, 1, H,
    hlow, hsmooth, hvar, hstrong, zero_lt_one, by norm_num, by norm_num, zero_lt_one, ?_⟩
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · simp only [ℓ, one_mul]
    have hsq : Real.sqrt (2 * (3 * (1 : ℝ) + 2)) < 4 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    rw [div_le_div_iff₀ (by norm_num) (by positivity)]; nlinarith
  · rw [hΔ₁, show (4 : ℝ) / (1 / 100) = 400 by norm_num]; dsimp only [H]; norm_num
  · have hτ_le : ((escapeTime f (fun _ ↦ (1 / 4 : ℝ)) πSeq w₀ 1 H + 1 : ℕ) : ℝ) ≤ 2 := by
      exact_mod_cast Nat.add_le_add_right (escapeTime_le f _ πSeq w₀ 1 H) 1
    rw [show (4 : ℝ) / (1 / 100) = 400 by norm_num]
    linarith [show 16 < (2 / ((1 : ℝ) * (1 / 4))) * Real.log 400 by nlinarith]

end EscapeTimeAndErratum

/-! ### Shared contraction telescoping helpers -/

section ContractionHelpers

private lemma killed_telescope {D B : ℕ → ℝ} {q : ℝ} (hq : 0 ≤ q) (k : ℕ)
    (hstep : ∀ t < k, D (t + 1) ≤ q * D t + B t) :
    D k ≤ q ^ k * D 0 + ∑ t ∈ Finset.range k, q ^ (k - 1 - t) * B t := by
  induction k with
  | zero => simp
  | succ k ih =>
    have ihk := ih fun t ht ↦ hstep t (Nat.lt_succ_of_lt ht)
    have hmul : q * D k + B k ≤ q ^ (k + 1) * D 0 +
        ((∑ t ∈ Finset.range k, q ^ (k - t) * B t) + B k) := by
      have h := add_le_add (mul_le_mul_of_nonneg_left ihk hq) (le_rfl : B k ≤ B k)
      have hsum : ∑ t ∈ Finset.range k, q * (q ^ (k - 1 - t) * B t) =
          ∑ t ∈ Finset.range k, q ^ (k - t) * B t :=
        Finset.sum_congr rfl fun t ht ↦ by
          have htk : t < k := Finset.mem_range.1 ht
          rw [← mul_assoc, ← pow_succ', show k - 1 - t + 1 = k - t by omega]
      rw [mul_add, ← mul_assoc, ← pow_succ', Finset.mul_sum, hsum] at h
      exact h.trans_eq (add_assoc _ _ _)
    refine (hstep k (Nat.lt_succ_self k)).trans (hmul.trans_eq ?_)
    rw [Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self, pow_zero, one_mul]

private lemma pow_one_sub_half_mul_le_exp {μ η : ℝ} (T : ℕ) (hq : 0 ≤ 1 - μ * η / 2) :
    (1 - μ * η / 2) ^ T ≤ Real.exp (-((T : ℝ) * (μ * η / 2))) := by
  have h1 : 1 - μ * η / 2 ≤ Real.exp (-(μ * η / 2)) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-(μ * η / 2))
  calc (1 - μ * η / 2) ^ T ≤ (Real.exp (-(μ * η / 2))) ^ T := pow_le_pow_left₀ hq h1 T
    _ = Real.exp (-((T : ℝ) * (μ * η / 2))) := by rw [← Real.exp_nat_mul]; ring_nf

private lemma sum_reflect_pow_one_sub_le {μ η : ℝ} (T : ℕ) (hμ : 0 < μ) (hη : 0 < η)
    (hq0 : 0 ≤ 1 - μ * η / 2) :
    ∑ t ∈ Finset.range T, (1 - μ * η / 2) ^ (T - 1 - t) ≤ 2 / (μ * η) := by
  set q := 1 - μ * η / 2
  rw [Finset.sum_range_reflect (fun k ↦ q ^ k) T]
  have h1q : 0 < 1 - q := by dsimp only [q]; linarith [mul_pos hμ hη]
  have hle1 : (∑ k ∈ Finset.range T, q ^ k) * (1 - q) ≤ 1 := by
    have hmul : (∑ k ∈ Finset.range T, q ^ k) * (1 - q) = 1 - q ^ T := by
      calc (∑ k ∈ Finset.range T, q ^ k) * (1 - q)
          = -((∑ k ∈ Finset.range T, q ^ k) * (q - 1)) := by ring
        _ = -(q ^ T - 1) := by rw [geom_sum_mul]
        _ = 1 - q ^ T := by ring
    linarith [pow_nonneg hq0 T]
  refine ((le_div_iff₀ h1q).2 hle1).trans_eq ?_
  dsimp only [q]; have h0 : μ * η ≠ 0 := (mul_pos hμ hη).ne'; field_simp; ring

end ContractionHelpers

/-! ### Strongly convex random reshuffling convergence theorem -/

section StronglyConvexRandomReshuffling

private lemma measurableSet_rr {T n : ℕ} [MeasurableSpace (Equiv.Perm (Fin n))]
    [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (s : Set (Fin T → Equiv.Perm (Fin n))) : MeasurableSet s := by
  classical
  have _ : MeasurableSingletonClass (Fin T → Equiv.Perm (Fin n)) := ⟨fun x ↦ by
    have hx : ({x} : Set (Fin T → Equiv.Perm (Fin n))) = Set.univ.pi fun i ↦ {x i} := by
      ext y; simp [funext_iff]
    rw [hx]; exact MeasurableSet.univ_pi fun i ↦ measurableSet_singleton (x i)⟩
  exact s.toFinite.measurableSet

private lemma rr_expected_Aterm_nonpos {d n T : ℕ} {ℓ : ℝ → ℝ} {A σ η H L : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {w₀ : EuclideanSpace ℝ (Fin d)}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hn : 1 ≤ n) (hlow : BddBelow (Set.range (finiteSumObj f)))
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hvar : HasBoundedGradientVariance A σ f) (hη0 : 0 ≤ η)
    (hL_eq : L = ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) * Optimization.gradSublevelSup ℓ H +
      Real.sqrt (2 * (n : ℝ)) * σ)))
    (hη_rr : η ≤ 1 / (2 * L * Real.sqrt (A / (n : ℝ) + 1)))
    (hη_half : η ≤ 1 / (2 * L)) (t : Fin T) :
    ∫ πSeq : Fin T → Equiv.Perm (Fin n),
      (let π := fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1
       if (t : ℕ) < escapeTime f (fun _ ↦ η) π w₀ T H then
         (η * L ^ 2 / (2 * (n : ℝ))) *
           (∑ j : Fin n, ‖epochIter f (fun _ ↦ η) π w₀ t j -
             shufflingIterate f (fun _ ↦ η) π w₀ t‖ ^ 2) -
           (η / 4) * ‖gradient (finiteSumObj f) (shufflingIterate f (fun _ ↦ η) π w₀ t)‖ ^ 2 -
           L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ)
       else 0) ∂(rrMeasure T n) ≤ 0 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hA : 0 < A := hvar.pos_A
  have hG0 : 0 ≤ Optimization.gradSublevelSup ℓ H := Optimization.gradSublevelSup_nonneg ℓ H
  have hσ : 0 < σ := hvar.pos_sigma
  have hL_pos : 0 < L := by rw [hL_eq]; exact hsmooth.subquadratic.pos (by positivity)
  have hη_half' : η ≤ 1 / (2 * ℓ (2 * (Real.sqrt (2 * (1 + (n : ℝ) * A)) *
      Optimization.gradSublevelSup ℓ H + Real.sqrt (2 * (n : ℝ)) * σ))) := hL_eq ▸ hη_half
  have hed := expected_epoch_drift_sq_le (ηSeq := fun _ ↦ η) (w₀ := w₀) hn hlow hsmooth hvar
    t hη0 hη_half'
  have hdrift_mul := mul_le_mul_of_nonneg_left hed (by positivity : 0 ≤ η * L ^ 2 / (2 * (n : ℝ)))
  rw [← integral_const_mul, ← integral_const_mul] at hdrift_mul
  have h4 : 4 * (L ^ 2 * η ^ 2 * (A / (n : ℝ) + 1)) ≤ 1 := by
    have hmul : η * (2 * L * Real.sqrt (A / (n : ℝ) + 1)) ≤ 1 :=
      (le_div_iff₀ (by positivity)).1 hη_rr
    have hsq : (η * (2 * L * Real.sqrt (A / (n : ℝ) + 1))) ^ 2 ≤ 1 := by
      simpa using pow_le_pow_left₀ (by positivity) hmul 2
    rw [mul_pow, mul_pow, Real.sq_sqrt (by positivity)] at hsq; linarith
  have hcoef : η * (L ^ 2 * η ^ 2 * (A / (n : ℝ) + 1)) ≤ η / 4 := by nlinarith
  let P := fun (πSeq : Fin T → Equiv.Perm (Fin n)) k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1
  let τ := fun πSeq ↦ escapeTime f (fun _ ↦ η) (P πSeq) w₀ T H
  let W := fun πSeq ↦ shufflingIterate f (fun _ ↦ η) (P πSeq) w₀ t
  let S := fun πSeq ↦ ∑ j : Fin n, ‖epochIter f (fun _ ↦ η) (P πSeq) w₀ t j - W πSeq‖ ^ 2
  have hint1 : ∫ πSeq, (if (t : ℕ) < τ πSeq then
        (η * L ^ 2 / (2 * (n : ℝ))) * S πSeq -
          (η / 4) * ‖gradient (finiteSumObj f) (W πSeq)‖ ^ 2 - L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ)
        else 0) ∂(rrMeasure T n) ≤
      (∫ πSeq, (η * L ^ 2 / (2 * (n : ℝ))) *
        (if (t : ℕ) < τ πSeq then S πSeq else 0) ∂(rrMeasure T n)) -
      ∫ πSeq, (if (t : ℕ) < τ πSeq then (η / 4) * ‖gradient (finiteSumObj f) (W πSeq)‖ ^ 2 +
        L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ) else 0) ∂(rrMeasure T n) := by
    rw [← integral_sub (integrable_rrMeasure _) (integrable_rrMeasure _)]
    refine integral_mono (integrable_rrMeasure _) (integrable_rrMeasure _) fun πSeq ↦ ?_
    by_cases ht : (t : ℕ) < τ πSeq <;> simp [ht]; linarith
  have hint2 : (∫ πSeq, (η * L ^ 2 / (2 * (n : ℝ))) *
        (if (t : ℕ) < τ πSeq then 2 * η ^ 2 * σ ^ 2 +
          2 * (n : ℝ) * η ^ 2 * (A / (n : ℝ) + 1) * ‖gradient (finiteSumObj f) (W πSeq)‖ ^ 2
          else 0) ∂(rrMeasure T n)) ≤
      ∫ πSeq, (if (t : ℕ) < τ πSeq then (η / 4) * ‖gradient (finiteSumObj f) (W πSeq)‖ ^ 2 +
        L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ) else 0) ∂(rrMeasure T n) := by
    refine integral_mono (integrable_rrMeasure _) (integrable_rrMeasure _) fun πSeq ↦ ?_
    by_cases ht : (t : ℕ) < τ πSeq
    · simp only [ht, ↓reduceIte]
      have halg : (η * L ^ 2 / (2 * (n : ℝ))) * (2 * η ^ 2 * σ ^ 2 +
            2 * (n : ℝ) * η ^ 2 * (A / (n : ℝ) + 1) * ‖gradient (finiteSumObj f) (W πSeq)‖ ^ 2) =
          L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ) +
            η * (L ^ 2 * η ^ 2 * (A / (n : ℝ) + 1)) *
              ‖gradient (finiteSumObj f) (W πSeq)‖ ^ 2 := by field_simp [hn_pos.ne']
      rw [halg, add_comm (L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ))]
      exact add_le_add (mul_le_mul_of_nonneg_right hcoef (sq_nonneg _))
        (le_rfl : L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ) ≤ _)
    · simp [ht]
  linarith [hint1, hdrift_mul, hint2]

/-- Strongly convex random reshuffling convergence theorem
(Theorem 4.8, `icml_2025.tex:351-358`): with probability at least `1 - δ`, the final iterate
achieves `F(w_T) - F^* ≤ ε`. -/
theorem strongly_convex_random_reshuffling {d n T : ℕ} {ℓ : ℝ → ℝ} {A σ μ δ ε : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {w₀ : EuclideanSpace ℝ (Fin d)}
    [MeasurableSpace (Equiv.Perm (Fin n))] [MeasurableSingletonClass (Equiv.Perm (Fin n))]
    (hn : 1 ≤ n) (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hvar : HasBoundedGradientVariance A σ f)
    (hstrong : StrongConvexOn Set.univ μ (finiteSumObj f))
    (hμ : 0 < μ) (hδ : 0 < δ ∧ δ < 1) (hε : 0 < ε)
    (hΔ₁ : 0 < finiteSumObj f w₀ - objInf (finiteSumObj f)) :
    let Δ₁ := finiteSumObj f w₀ - objInf (finiteSumObj f)
    let H := max ((3 * σ ^ 2 / (4 * μ)) * Real.log (4 / ε) + Δ₁) (4 * Δ₁ / δ)
    let G := Optimization.gradSublevelSup ℓ H
    let G' := Real.sqrt (2 * (1 + (n : ℝ) * A)) * G + Real.sqrt (2 * (n : ℝ)) * σ
    let L := ℓ (2 * G')
    let η := 4 * Real.log (Real.sqrt (n : ℝ) * (T : ℝ)) / (μ * (T : ℝ))
    4 * Real.sqrt (Δ₁ / ((n : ℝ) * δ * ε)) ≤ (T : ℝ) →
    (4 / μ) * max 2 (max (L * Real.sqrt (2 * (3 * A + 2)))
      (max (L * σ * Real.sqrt (8 / ((n : ℝ) * μ * δ * ε)))
        (((T : ℝ) * σ ^ 2 * L ^ 2 / ((n : ℝ) * Δ₁)) ^ ((1 : ℝ) / 3)))) ≤
      (T : ℝ) / Real.log (Real.sqrt (n : ℝ) * (T : ℝ)) →
    1 - δ ≤ (rrMeasure T n).real {πSeq |
      let π := fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1
      finiteSumObj f (shufflingIterate f (fun _ ↦ η) π w₀ T) - objInf (finiteSumObj f) ≤ ε} := by
  intro Δ₁ H G G' L η hT_lb hT_log
  obtain ⟨wStar, hwStar⟩ :=
    exists_isMinOn_of_strongConvex hstrong hsmooth.obj_smooth.differentiable hμ
  have hlow : BddBelow (Set.range (finiteSumObj f)) :=
    ⟨finiteSumObj f wStar, by rintro _ ⟨x, rfl⟩; exact hwStar (Set.mem_univ x)⟩
  have hinf_eq : objInf (finiteSumObj f) = finiteSumObj f wStar := by
    rw [objInf_def]
    exact le_antisymm (csInf_le hlow ⟨wStar, rfl⟩)
      (le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ hwStar (Set.mem_univ x))
  have hd : 1 ≤ d := by
    by_contra! hd0
    obtain rfl : d = 0 := Nat.lt_one_iff.1 hd0
    have hzero : Δ₁ = 0 := by dsimp only [Δ₁]; rw [hinf_eq, Subsingleton.elim wStar w₀, sub_self]
    linarith
  have hG0 : 0 ≤ G := Optimization.gradSublevelSup_nonneg ℓ H
  have hA : 0 < A := hvar.pos_A; have hσ : 0 < σ := hvar.pos_sigma
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hL_pos : 0 < L := hsmooth.subquadratic.pos (by positivity)
  have hμ_le_L : μ ≤ L := (strongConvex_le_ballLSmooth hd hstrong hsmooth.obj_smooth hμ.le).trans
    (hsmooth.subquadratic.monotoneOn (Set.mem_Ici.2 le_rfl) (Set.mem_Ici.2 (by positivity))
      (by positivity))
  have hT_pos_real : (0 : ℝ) < T :=
    lt_of_lt_of_le (by have := hδ.1; positivity) hT_lb
  have hlog_pos : 0 < Real.log (Real.sqrt (n : ℝ) * (T : ℝ)) := by
    have hm2 : (2 : ℝ) ≤ max 2 (max (L * Real.sqrt (2 * (3 * A + 2)))
        (max (L * σ * Real.sqrt (8 / ((n : ℝ) * μ * δ * ε)))
          (((T : ℝ) * σ ^ 2 * L ^ 2 / ((n : ℝ) * Δ₁)) ^ ((1 : ℝ) / 3)))) := le_max_left _ _
    have hdiv : 0 < (T : ℝ) / Real.log (Real.sqrt (n : ℝ) * (T : ℝ)) :=
      lt_of_lt_of_le (by positivity) hT_log
    exact (div_pos_iff.1 hdiv).elim And.right fun h ↦ (not_lt.2 hT_pos_real.le h.1).elim
  have hη_pos : 0 < η := by positivity
  set M : ℝ := max 2 (max (L * Real.sqrt (2 * (3 * A + 2)))
    (max (L * σ * Real.sqrt (8 / ((n : ℝ) * μ * δ * ε)))
      (((T : ℝ) * σ ^ 2 * L ^ 2 / ((n : ℝ) * Δ₁)) ^ ((1 : ℝ) / 3))))
  have hM_eta : M * η ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hT_log (div_nonneg hlog_pos.le hT_pos_real.le)
    rw [show (4 / μ) * M * (Real.log (Real.sqrt (n : ℝ) * (T : ℝ)) / (T : ℝ)) = M * η by
      dsimp only [η]; ring, div_mul_div_cancel₀ hlog_pos.ne', div_self hT_pos_real.ne'] at hmul
    exact hmul
  have hη_ub_alg : η ≤ 1 / (L * Real.sqrt (2 * (3 * A + 2))) := by
    have hm : L * Real.sqrt (2 * (3 * A + 2)) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
    have h1 : L * Real.sqrt (2 * (3 * A + 2)) * η ≤ 1 :=
      (mul_le_mul_of_nonneg_right hm hη_pos.le).trans hM_eta
    exact (le_div_iff₀ (by positivity)).2 (by linarith)
  have hη_ub_rr : η ≤ 1 / (2 * L * Real.sqrt (A / (n : ℝ) + 1)) := by
    have hAn : A / (n : ℝ) ≤ A := div_le_self hA.le (by exact_mod_cast hn)
    have hsq : 2 * Real.sqrt (A / (n : ℝ) + 1) ≤ Real.sqrt (2 * (3 * A + 2)) := by
      calc 2 * Real.sqrt (A / (n : ℝ) + 1)
          = Real.sqrt (2 ^ 2) * Real.sqrt (A / (n : ℝ) + 1) := by rw [Real.sqrt_sq (by norm_num)]
        _ = Real.sqrt (4 * (A / (n : ℝ) + 1)) := by rw [← Real.sqrt_mul (by norm_num)]; ring_nf
        _ ≤ Real.sqrt (2 * (3 * A + 2)) := Real.sqrt_le_sqrt (by linarith)
    exact hη_ub_alg.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hη_half : η ≤ 1 / (2 * L) := by
    have hsq : 1 ≤ Real.sqrt (A / (n : ℝ) + 1) :=
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (A / (n : ℝ) + 1) :=
            Real.sqrt_le_sqrt (by linarith [div_nonneg hA.le hn_pos.le])
    exact hη_ub_rr.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hμη_le : μ * η ≤ 1 / 2 := by
    have h1 : μ * η ≤ L * η := mul_le_mul_of_nonneg_right hμ_le_L hη_pos.le
    have h2 : L * η ≤ L * (1 / (2 * L)) := mul_le_mul_of_nonneg_left hη_half hL_pos.le
    rw [mul_one_div, show L / (2 * L) = 1 / 2 by field_simp [hL_pos.ne']] at h2
    linarith
  have hη_cub : ∑ _t : Fin T, η ^ 3 ≤ (n : ℝ) * Δ₁ / (L ^ 2 * σ ^ 2) := by
    have hm : ((T : ℝ) * σ ^ 2 * L ^ 2 / ((n : ℝ) * Δ₁)) ^ ((1 : ℝ) / 3) ≤ M :=
      (le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
    have hpow := pow_le_pow_left₀ (by positivity)
      ((mul_le_mul_of_nonneg_right hm hη_pos.le).trans hM_eta) 3
    rw [mul_pow, one_pow, ← Real.rpow_natCast _ 3, ← Real.rpow_mul (by positivity)] at hpow
    norm_num at hpow
    have hdiv : (T : ℝ) * σ ^ 2 * L ^ 2 * η ^ 3 / ((n : ℝ) * Δ₁) ≤ 1 := by
      simpa [div_mul_eq_mul_div] using hpow
    have hmul := (div_le_one (by positivity : 0 < (n : ℝ) * Δ₁)).1 hdiv
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      le_div_iff₀ (by positivity)]
    linarith
  have hH_pos : 0 < H := lt_of_lt_of_le (by have := hδ.1; positivity) (le_max_right _ _)
  have hprob_esc : (rrMeasure T n).real {πSeq | escapeTime f (fun _ ↦ η)
      (fun k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1) w₀ T H < T} ≤ δ / 2 :=
    prob_escape_le hn hlow hsmooth hvar hδ.1 hH_pos (le_max_right _ _)
      (fun _ _ ↦ ⟨hη_pos.le, hη_ub_rr⟩) hη_cub
  set q : ℝ := 1 - μ * η / 2
  have hq_nonneg : 0 ≤ q := by dsimp only [q]; linarith
  let P : (Fin T → Equiv.Perm (Fin n)) → ℕ → Equiv.Perm (Fin n) :=
    fun πSeq k ↦ if hk : k < T then πSeq ⟨k, hk⟩ else 1
  let τ := fun πSeq ↦ escapeTime f (fun _ ↦ η) (P πSeq) w₀ T H
  let W := fun πSeq s ↦ shufflingIterate f (fun _ ↦ η) (P πSeq) w₀ s
  let Dtilde := fun πSeq s ↦
    if s ≤ τ πSeq then finiteSumObj f (W πSeq s) - objInf (finiteSumObj f) else 0
  have hD_nonneg : ∀ πSeq s, 0 ≤ Dtilde πSeq s := fun πSeq s ↦ by
    dsimp only [Dtilde]; split_ifs; exacts [sub_nonneg.2 (objInf_le hlow _), le_rfl]
  let Aterm := fun (πSeq : Fin T → Equiv.Perm (Fin n)) (t : ℕ) ↦
    (η * L ^ 2 / (2 * (n : ℝ))) *
      (∑ j : Fin n, ‖epochIter f (fun _ ↦ η) (P πSeq) w₀ t j - W πSeq t‖ ^ 2) -
      (η / 4) * ‖gradient (finiteSumObj f) (W πSeq t)‖ ^ 2 - L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ)
  have hD_step : ∀ (πSeq : Fin T → Equiv.Perm (Fin n)) (t : ℕ), t < T →
      Dtilde πSeq (t + 1) ≤ q * Dtilde πSeq t +
        (if t < τ πSeq then L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ) + Aterm πSeq t else 0) :=
    fun πSeq t _ ↦ by
      by_cases ht : t < τ πSeq
      · have ht1 : t + 1 ≤ τ πSeq := ht; have ht0 : t ≤ τ πSeq := ht.le
        simp only [Dtilde, ht, ht1, ht0, ↓reduceIte]
        have hed := epoch_descent_le hn hlow hsmooth hvar ht hη_pos.le hη_half
        have hpl := polyak_lojasiewicz_of_strongConvex (wStar := wStar) hstrong
          hsmooth.obj_smooth.differentiable hμ (W πSeq t)
        rw [← hinf_eq] at hpl
        have hpl' : -(η / 4) * ‖gradient (finiteSumObj f) (W πSeq t)‖ ^ 2 ≤
            -(μ * η / 2) * (finiteSumObj f (W πSeq t) - objInf (finiteSumObj f)) := by
          have hmul := mul_le_mul_of_nonneg_left hpl (by positivity : 0 ≤ η / 4); linarith
        dsimp only [q, Aterm, W] at *; linarith
      · have hnle : ¬ (t + 1 ≤ τ πSeq) := fun h ↦ ht h
        simp only [Dtilde, ht, hnle, ↓reduceIte, add_zero]
        exact mul_nonneg hq_nonneg (hD_nonneg πSeq t)
  have hD_tel : ∀ πSeq : Fin T → Equiv.Perm (Fin n),
      Dtilde πSeq T ≤ q ^ T * Δ₁ +
        (∑ t ∈ Finset.range T, q ^ (T - 1 - t)) * (L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ)) +
        ∑ t : Fin T, q ^ (T - 1 - (t : ℕ)) *
          (if (t : ℕ) < τ πSeq then Aterm πSeq t else 0) := fun πSeq ↦ by
    have hkt := killed_telescope hq_nonneg T (hD_step πSeq)
    simp only [Dtilde, Nat.zero_le, ↓reduceIte, W, shufflingIterate_zero] at hkt
    have hsum_fin : (∑ t ∈ Finset.range T, q ^ (T - 1 - t) *
          (if t < τ πSeq then L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ) + Aterm πSeq t else 0)) =
        (∑ t ∈ Finset.range T, q ^ (T - 1 - t) *
          (if t < τ πSeq then L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ) else 0)) +
        ∑ t : Fin T, q ^ (T - 1 - (t : ℕ)) *
          (if (t : ℕ) < τ πSeq then Aterm πSeq t else 0) := by
      rw [Fin.sum_univ_eq_sum_range (fun t : ℕ ↦ q ^ (T - 1 - t) *
        (if (t : ℕ) < τ πSeq then Aterm πSeq t else 0)) T, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_; split_ifs <;> ring
    have hnoise_bd : (∑ t ∈ Finset.range T, q ^ (T - 1 - t) *
          (if t < τ πSeq then L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ) else 0)) ≤
        (∑ t ∈ Finset.range T, q ^ (T - 1 - t)) * (L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ)) := by
      rw [Finset.sum_mul]; refine Finset.sum_le_sum fun t _ ↦ ?_
      refine mul_le_mul_of_nonneg_left ?_ (pow_nonneg hq_nonneg _)
      split_ifs
      · exact le_rfl
      · positivity
    linarith [hkt, hsum_fin, hnoise_bd]
  have hint_D : ∫ πSeq, Dtilde πSeq T ∂(rrMeasure T n) ≤ q ^ T * Δ₁ +
      (∑ t ∈ Finset.range T, q ^ (T - 1 - t)) * (L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ)) := by
    have hm1 := integral_mono (integrable_rrMeasure _) (integrable_rrMeasure _) hD_tel
    have hconst : (∫ _πSeq : Fin T → Equiv.Perm (Fin n), (q ^ T * Δ₁ +
          (∑ t ∈ Finset.range T, q ^ (T - 1 - t)) * (L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ)))
          ∂(rrMeasure T n)) =
        q ^ T * Δ₁ + (∑ t ∈ Finset.range T, q ^ (T - 1 - t)) *
          (L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ)) := by
      rw [integral_const, smul_eq_mul, probReal_univ, one_mul]
    have hsplit : (∫ πSeq : Fin T → Equiv.Perm (Fin n),
          (q ^ T * Δ₁ + (∑ t ∈ Finset.range T, q ^ (T - 1 - t)) *
            (L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ)) +
            ∑ t : Fin T, q ^ (T - 1 - (t : ℕ)) *
              (if (t : ℕ) < τ πSeq then Aterm πSeq t else 0)) ∂(rrMeasure T n)) =
        (∫ _πSeq : Fin T → Equiv.Perm (Fin n), (q ^ T * Δ₁ +
          (∑ t ∈ Finset.range T, q ^ (T - 1 - t)) * (L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ)))
          ∂(rrMeasure T n)) +
        ∑ t : Fin T, q ^ (T - 1 - (t : ℕ)) *
          ∫ πSeq, (if (t : ℕ) < τ πSeq then Aterm πSeq t else 0) ∂(rrMeasure T n) := by
      rw [integral_add (integrable_const _) (integrable_rrMeasure _),
        integral_finsetSum _ fun _ _ ↦ integrable_rrMeasure _]
      congr 1; exact Finset.sum_congr rfl fun t _ ↦ integral_const_mul _ _
    have hsum_nonpos : ∑ t : Fin T, q ^ (T - 1 - (t : ℕ)) *
          ∫ πSeq, (if (t : ℕ) < τ πSeq then Aterm πSeq t else 0) ∂(rrMeasure T n) ≤ 0 :=
      Finset.sum_nonpos fun t _ ↦ mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hq_nonneg _)
        (rr_expected_Aterm_nonpos hn hlow hsmooth hvar hη_pos.le rfl hη_ub_rr hη_half t)
    linarith [hm1, hconst, hsplit, hsum_nonpos]
  have hqT_le : q ^ T * Δ₁ ≤ (δ * ε) / 16 := by
    have hexp_eq : Real.exp (-((T : ℝ) * (μ * η / 2))) = 1 / ((n : ℝ) * (T : ℝ) ^ 2) := by
      have harg : (T : ℝ) * (μ * η / 2) = Real.log ((Real.sqrt (n : ℝ) * (T : ℝ)) ^ 2) := by
        rw [Real.log_pow, Nat.cast_ofNat]; dsimp only [η]
        have hμ0 : μ ≠ 0 := hμ.ne'; have hT0 : (T : ℝ) ≠ 0 := hT_pos_real.ne'; field_simp; ring
      rw [harg, Real.exp_neg, Real.exp_log (by positivity), mul_pow,
        Real.sq_sqrt hn_pos.le, one_div]
    have hT_sq : 16 * Δ₁ / ((n : ℝ) * δ * ε) ≤ (T : ℝ) ^ 2 := by
      have hsq := pow_le_pow_left₀ (by positivity) hT_lb 2
      rw [mul_pow, Real.sq_sqrt (by have := hδ.1; positivity)] at hsq
      norm_num at hsq; rw [mul_div_assoc'] at hsq; exact hsq
    have hΔ_div : Δ₁ / ((n : ℝ) * (T : ℝ) ^ 2) ≤ (δ * ε) / 16 := by
      have h1 : 16 * Δ₁ ≤ (T : ℝ) ^ 2 * ((n : ℝ) * δ * ε) :=
        (div_le_iff₀ (by have := hδ.1; positivity)).1 hT_sq
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    calc q ^ T * Δ₁ ≤ (1 / ((n : ℝ) * (T : ℝ) ^ 2)) * Δ₁ :=
          mul_le_mul_of_nonneg_right
            ((pow_one_sub_half_mul_le_exp T hq_nonneg).trans_eq hexp_eq) hΔ₁.le
      _ = Δ₁ / ((n : ℝ) * (T : ℝ) ^ 2) := by ring
      _ ≤ (δ * ε) / 16 := hΔ_div
  have hnoise_sum_le :
      (∑ t ∈ Finset.range T, q ^ (T - 1 - t)) * (L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ)) ≤
      (δ * ε) / 4 := by
    have hgeom := sum_reflect_pow_one_sub_le T hμ hη_pos hq_nonneg
    have hcoef_le : (2 / (μ * η)) * (L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ)) ≤ (δ * ε) / 4 := by
      have hm : L * σ * Real.sqrt (8 / ((n : ℝ) * μ * δ * ε)) ≤ M :=
        (le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))
      have hsq := pow_le_pow_left₀ (by have := hδ.1; positivity)
        ((mul_le_mul_of_nonneg_right hm hη_pos.le).trans hM_eta) 2
      rw [mul_pow, mul_pow, mul_pow, Real.sq_sqrt (by have := hδ.1; positivity), one_pow] at hsq
      have hdiv : 8 * (L ^ 2 * σ ^ 2 * η ^ 2) / ((n : ℝ) * μ * δ * ε) ≤ 1 := by
        linarith [show L ^ 2 * σ ^ 2 * (8 / ((n : ℝ) * μ * δ * ε)) * η ^ 2 =
          8 * (L ^ 2 * σ ^ 2 * η ^ 2) / ((n : ℝ) * μ * δ * ε) by ring]
      have hmul := (div_le_one (by have := hδ.1; positivity)).1 hdiv
      have hid : (2 / (μ * η)) * (L ^ 2 * σ ^ 2 * η ^ 3 / (n : ℝ)) =
          2 * (L ^ 2 * σ ^ 2 * η ^ 2) / ((n : ℝ) * μ) := by
        have hμ0 : μ ≠ 0 := hμ.ne'; have hη0 : η ≠ 0 := hη_pos.ne'
        have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'; field_simp
      rw [hid, div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
    exact (mul_le_mul_of_nonneg_right hgeom (by positivity)).trans hcoef_le
  have hint_total : ∫ πSeq, Dtilde πSeq T ∂(rrMeasure T n) ≤ (5 / 16 : ℝ) * (δ * ε) := by
    linarith [hint_D, hqT_le, hnoise_sum_le]
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (Eventually.of_forall fun πSeq ↦ hD_nonneg πSeq T) (integrable_rrMeasure _) ε
  have hbad2_sub : {πSeq : Fin T → Equiv.Perm (Fin n) |
      τ πSeq = T ∧ ε < finiteSumObj f (W πSeq T) - objInf (finiteSumObj f)} ⊆
      {πSeq | ε ≤ Dtilde πSeq T} := fun πSeq ⟨hτ, hgt⟩ ↦ by
    change ε ≤ Dtilde πSeq T; simp only [Dtilde, hτ, le_rfl, ↓reduceIte]; exact hgt.le
  have hprob_bad2 : (rrMeasure T n).real {πSeq | τ πSeq = T ∧
      ε < finiteSumObj f (W πSeq T) - objInf (finiteSumObj f)} ≤ δ / 2 := by
    have hm1 := measureReal_mono hbad2_sub (measure_ne_top (rrMeasure T n) _)
    have hm2 : (rrMeasure T n).real {πSeq | ε ≤ Dtilde πSeq T} ≤
        (∫ πSeq, Dtilde πSeq T ∂(rrMeasure T n)) / ε := (le_div_iff₀' hε).2 hmarkov
    have hm3 : (∫ πSeq, Dtilde πSeq T ∂(rrMeasure T n)) / ε ≤ (5 / 16 : ℝ) * δ := by
      rw [div_le_iff₀ hε]; linarith
    exact hm1.trans (hm2.trans (hm3.trans (by linarith [hδ.1])))
  let Egood : Set (Fin T → Equiv.Perm (Fin n)) :=
    {πSeq | finiteSumObj f (W πSeq T) - objInf (finiteSumObj f) ≤ ε}
  have hcompl_sub : Egoodᶜ ⊆ {πSeq | τ πSeq < T} ∪
      {πSeq | τ πSeq = T ∧ ε < finiteSumObj f (W πSeq T) - objInf (finiteSumObj f)} := by
    intro πSeq hnot
    by_cases hlt : τ πSeq < T
    · exact Or.inl hlt
    · right; refine ⟨le_antisymm (escapeTime_le f (fun _ ↦ η) (P πSeq) w₀ T H) (not_lt.1 hlt), ?_⟩
      by_contra! hle; exact hnot hle
  have hcompl_le : (rrMeasure T n).real Egoodᶜ ≤ δ := by
    have h1 := measureReal_mono hcompl_sub (measure_ne_top (rrMeasure T n) _)
    have h2 := measureReal_union_le {πSeq | τ πSeq < T}
      {πSeq | τ πSeq = T ∧ ε < finiteSumObj f (W πSeq T) - objInf (finiteSumObj f)}
      (μ := rrMeasure T n)
    linarith [h1, h2, hprob_esc, hprob_bad2]
  have hcompl_eq : (rrMeasure T n).real Egoodᶜ = 1 - (rrMeasure T n).real Egood := by
    rw [measureReal_compl (measurableSet_rr Egood), probReal_univ]
  change 1 - δ ≤ (rrMeasure T n).real Egood
  linarith [hcompl_le, hcompl_eq]

end StronglyConvexRandomReshuffling

/-! ### Sublevel gradient bound and strongly convex arbitrary shuffling theorem -/

section StronglyConvexArbitraryShuffling

/-- Sublevel set `{w | F(w) ≤ F(w₀)}` for `F = finiteSumObj f`. -/
def sublevelSet {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) : Set (EuclideanSpace ℝ (Fin d)) :=
  {w | finiteSumObj f w ≤ finiteSumObj f w₀}

/-- Definitional unfolding of `sublevelSet`. -/
theorem sublevelSet_def {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    sublevelSet f w₀ = {w | finiteSumObj f w ≤ finiteSumObj f w₀} := by rfl

@[simp, grind =]
theorem mem_sublevelSet_iff {d n : ℕ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {w₀ w : EuclideanSpace ℝ (Fin d)} :
    w ∈ sublevelSet f w₀ ↔ finiteSumObj f w ≤ finiteSumObj f w₀ := Iff.rfl

/-- `w₀` always belongs to `sublevelSet f w₀`. -/
theorem mem_sublevelSet_self {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    w₀ ∈ sublevelSet f w₀ :=
  mem_sublevelSet_iff.2 le_rfl

/-- Under strong convexity (`0 < μ`) and differentiability, `sublevelSet f w₀` is compact. -/
theorem isCompact_sublevelSet {d n : ℕ} {μ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {w₀ : EuclideanSpace ℝ (Fin d)} (hstrong : StrongConvexOn Set.univ μ (finiteSumObj f))
    (hdiff : Differentiable ℝ (finiteSumObj f)) (hμ : 0 < μ) :
    IsCompact (sublevelSet f w₀) := by
  obtain ⟨wStar, hwStar⟩ := exists_isMinOn_of_strongConvex hstrong hdiff hμ
  set R : ℝ := Real.sqrt (2 * (finiteSumObj f w₀ - finiteSumObj f wStar) / μ)
  have hsub : sublevelSet f w₀ ⊆ Metric.closedBall wStar R := fun w hw ↦ by
    have hquad := hstrong.half_mul_norm_sub_sq_le_of_isMin hwStar w
    have hle : finiteSumObj f w - finiteSumObj f wStar ≤
        finiteSumObj f w₀ - finiteSumObj f wStar := sub_le_sub_right (mem_sublevelSet_iff.1 hw) _
    rw [Metric.mem_closedBall, dist_eq_norm]
    exact Real.le_sqrt_of_sq_le ((le_div_iff₀ hμ).2 (by linarith))
  exact (isCompact_closedBall wStar R).of_isClosed_subset
    (isClosed_le hdiff.continuous continuous_const) hsub

/-- Under strong convexity (`0 ≤ μ`), `sublevelSet f w₀` is convex. -/
theorem convex_sublevelSet {d n : ℕ} {μ : ℝ} {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ}
    {w₀ : EuclideanSpace ℝ (Fin d)} (hstrong : StrongConvexOn Set.univ μ (finiteSumObj f))
    (hμ : 0 ≤ μ) :
    Convex ℝ (sublevelSet f w₀) := by
  intro x hx y hy a b ha hb hab
  have hconv := (hstrong.convexOn (fun _ ↦ by positivity)).2
    (Set.mem_univ x) (Set.mem_univ y) ha hb hab
  simp only [smul_eq_mul] at hconv
  have hbound : a * finiteSumObj f x + b * finiteSumObj f y ≤ finiteSumObj f w₀ :=
    calc a * finiteSumObj f x + b * finiteSumObj f y
        ≤ a * finiteSumObj f w₀ + b * finiteSumObj f w₀ := by
          gcongr <;> [exact mem_sublevelSet_iff.1 hx; exact mem_sublevelSet_iff.1 hy]
      _ = (a + b) * finiteSumObj f w₀ := by ring
      _ = finiteSumObj f w₀ := by rw [hab, one_mul]
  exact mem_sublevelSet_iff.2 (hconv.trans hbound)

/-- Maximum component gradient norm over the sublevel set `sublevelSet f w₀`:
`G' := sup {‖∇ f_i(w)‖ | F(w) ≤ F(w₀), i : Fin n}`. -/
noncomputable def sublevelMaxGradNorm {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) : ℝ :=
  sSup {r : ℝ | ∃ w, finiteSumObj f w ≤ finiteSumObj f w₀ ∧ ∃ i : Fin n, r = ‖gradient (f i) w‖}

/-- Definitional unfolding of `sublevelMaxGradNorm`. -/
theorem sublevelMaxGradNorm_def {d n : ℕ} (f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ)
    (w₀ : EuclideanSpace ℝ (Fin d)) :
    sublevelMaxGradNorm f w₀ =
      sSup {r : ℝ | ∃ w, finiteSumObj f w ≤ finiteSumObj f w₀ ∧
        ∃ i : Fin n, r = ‖gradient (f i) w‖} := by rfl

private lemma bddAbove_sublevelGradNorm {d n : ℕ} {ℓ : ℝ → ℝ} {μ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hstrong : StrongConvexOn Set.univ μ (finiteSumObj f)) (hμ : 0 < μ)
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f) :
    BddAbove {r : ℝ | ∃ w, finiteSumObj f w ≤ finiteSumObj f w₀ ∧
      ∃ i : Fin n, r = ‖gradient (f i) w‖} := by
  have hcomp := isCompact_sublevelSet (w₀ := w₀) hstrong hsmooth.obj_smooth.differentiable hμ
  choose M hM using fun i : Fin n ↦
    (hcomp.image (hsmooth.comp_smooth i).continuous_gradient.norm).bddAbove
  refine ⟨∑ i : Fin n, max (M i) 0, fun r ⟨w, hw, i, hr⟩ ↦ hr ▸ ?_⟩
  exact ((hM i ⟨w, mem_sublevelSet_iff.2 hw, rfl⟩).trans (le_max_left _ _)).trans
    (Finset.single_le_sum (fun j _ ↦ le_max_right (M j) 0) (Finset.mem_univ i))

/-- Every point `w ∈ sublevelSet f w₀` and component `i : Fin n` satisfies
`‖∇ f_i(w)‖ ≤ sublevelMaxGradNorm f w₀`. -/
theorem le_sublevelMaxGradNorm {d n : ℕ} {ℓ : ℝ → ℝ} {μ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {w₀ w : EuclideanSpace ℝ (Fin d)}
    (hstrong : StrongConvexOn Set.univ μ (finiteSumObj f)) (hμ : 0 < μ)
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f) (hw : w ∈ sublevelSet f w₀) (i : Fin n) :
    ‖gradient (f i) w‖ ≤ sublevelMaxGradNorm f w₀ :=
  le_csSup (bddAbove_sublevelGradNorm hstrong hμ hsmooth) ⟨w, mem_sublevelSet_iff.1 hw, i, rfl⟩

/-- Nonnegativity of `sublevelMaxGradNorm` when `1 ≤ n`. -/
theorem sublevelMaxGradNorm_nonneg {d n : ℕ} {ℓ : ℝ → ℝ} {μ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hn : 1 ≤ n) (hstrong : StrongConvexOn Set.univ μ (finiteSumObj f)) (hμ : 0 < μ)
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f) :
    0 ≤ sublevelMaxGradNorm f w₀ :=
  (norm_nonneg _).trans (le_sublevelMaxGradNorm hstrong hμ hsmooth
    (mem_sublevelSet_self f w₀) ⟨0, hn⟩)

/-- Every point `w ∈ sublevelSet f w₀` satisfies `‖∇ F(w)‖ ≤ sublevelMaxGradNorm f w₀`. -/
theorem norm_gradient_finiteSumObj_le_sublevelMaxGradNorm {d n : ℕ} {ℓ : ℝ → ℝ} {μ : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {w₀ w : EuclideanSpace ℝ (Fin d)}
    (hn : 1 ≤ n) (hstrong : StrongConvexOn Set.univ μ (finiteSumObj f)) (hμ : 0 < μ)
    (hsmooth : HasSubquadraticComponentSmoothness ℓ f) (hw : w ∈ sublevelSet f w₀) :
    ‖gradient (finiteSumObj f) w‖ ≤ sublevelMaxGradNorm f w₀ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  rw [gradient_finiteSumObj f w (fun i ↦ (hsmooth.comp_smooth i).differentiable w),
    norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)]
  calc (n : ℝ)⁻¹ * ‖∑ i : Fin n, gradient (f i) w‖
      ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) w‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (inv_nonneg.2 hn_pos.le)
    _ ≤ (n : ℝ)⁻¹ * ∑ _i : Fin n, sublevelMaxGradNorm f w₀ :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
          le_sublevelMaxGradNorm hstrong hμ hsmooth hw i) (inv_nonneg.2 hn_pos.le)
    _ = sublevelMaxGradNorm f w₀ := by simp [hn_pos.ne']

private lemma norm_add_three_sq_le' {E : Type*} [SeminormedAddCommGroup E] (a b c : E) :
    ‖a + b + c‖ ^ 2 ≤ 3 * ‖a‖ ^ 2 + 3 * ‖b‖ ^ 2 + 3 * ‖c‖ ^ 2 := by
  have h1 := (norm_add_le (a + b) c).trans (add_le_add (norm_add_le a b) le_rfl)
  have h2 := pow_le_pow_left₀ (norm_nonneg (a + b + c)) h1 2
  nlinarith [sq_nonneg (‖a‖ - ‖b‖), sq_nonneg (‖b‖ - ‖c‖), sq_nonneg (‖c‖ - ‖a‖)]

private lemma sq_norm_sum_le_card_mul {E : Type*} [SeminormedAddCommGroup E] {m : ℕ}
    (v : Fin m → E) :
    ‖∑ j : Fin m, v j‖ ^ 2 ≤ (m : ℝ) * ∑ j : Fin m, ‖v j‖ ^ 2 := by
  have htri := pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le Finset.univ v) 2
  have hcs := sq_sum_le_card_mul_sum_sq (s := (Finset.univ : Finset (Fin m)))
    (f := fun j ↦ ‖v j‖)
  simpa only [Finset.card_univ, Fintype.card_fin] using htri.trans hcs

private lemma sum_fin_cast_le_sq_div_two' (n : ℕ) :
    ∑ k : Fin n, (k : ℝ) ≤ (n : ℝ) ^ 2 / 2 := by
  have hrec : ∀ m : ℕ, ∑ k ∈ Finset.range m, (k : ℝ) = (m : ℝ) * ((m : ℝ) - 1) / 2 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m hm => rw [Finset.sum_range_succ, hm, Nat.cast_add, Nat.cast_one]; ring
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ)) n, hrec]
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma sum_fin_cast_sq_le_cube_div_three' (n : ℕ) :
    ∑ k : Fin n, (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 3 / 3 := by
  have hrec : ∀ m : ℕ, ∑ k ∈ Finset.range m, (k : ℝ) ^ 2 =
      (m : ℝ) * ((m : ℝ) - 1) * (2 * (m : ℝ) - 1) / 6 := fun m ↦ by
    induction m with
    | zero => simp
    | succ m hm => rw [Finset.sum_range_succ, hm, Nat.cast_add, Nat.cast_one]; ring
  rw [Fin.sum_univ_eq_sum_range (fun k : ℕ ↦ (k : ℝ) ^ 2) n, hrec]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have : (1 : ℝ) ≤ n := Nat.one_le_cast.2 hn; nlinarith [sq_nonneg (n : ℝ)]

private lemma arbitrary_shuffling_epoch_contraction {d n : ℕ} {ℓ : ℝ → ℝ} {μ η : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {w₀ wStar w : EuclideanSpace ℝ (Fin d)}
    (hn : 1 ≤ n) (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hstrong : StrongConvexOn Set.univ μ (finiteSumObj f)) (hμ : 0 < μ)
    (hwStar : IsMinOn (finiteSumObj f) Set.univ wStar) (hw : w ∈ sublevelSet f w₀)
    (hη0 : 0 ≤ η) (hη_half : η ≤ 1 / (2 * ℓ (2 * sublevelMaxGradNorm f w₀)))
    (hη_L2 : η ≤ μ / (2 * ℓ (2 * sublevelMaxGradNorm f w₀) ^ 2)) (π : Equiv.Perm (Fin n)) :
    finiteSumObj f (shufflingEpoch f η π w n) - finiteSumObj f wStar ≤
      (1 - μ * η / 2) * (finiteSumObj f w - finiteSumObj f wStar) +
        (3 / 2 : ℝ) * ℓ (2 * sublevelMaxGradNorm f w₀) ^ 2 *
          ((n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) wStar‖ ^ 2) * η ^ 3 := by
  set G' := sublevelMaxGradNorm f w₀; set L := ℓ (2 * G')
  set σStarSq := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) wStar‖ ^ 2
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn; have hn0 : (n : ℝ) ≠ 0 := hn_pos.ne'
  have hG'0 : 0 ≤ G' := sublevelMaxGradNorm_nonneg hn hstrong hμ hsmooth
  have hL_pos : 0 < L := hsmooth.subquadratic.pos (by positivity)
  have hw_grad : ∀ i : Fin n, ‖gradient (f i) w‖ ≤ G' :=
    le_sublevelMaxGradNorm hstrong hμ hsmooth hw
  have hwStar_mem : wStar ∈ sublevelSet f w₀ := mem_sublevelSet_iff.2 (hwStar (Set.mem_univ w₀))
  have hcomp_lip : ∀ i : Fin n, ‖gradient (f i) w - gradient (f i) wStar‖ ≤ L * ‖w - wStar‖ :=
    fun i ↦ (hsmooth.comp_smooth i).lipschitz_on_convex (convex_sublevelSet hstrong hμ.le)
      (fun u hu ↦ le_sublevelMaxGradNorm hstrong hμ hsmooth hu i) hw hwStar_mem
  have hinner_lip : ∀ j : Fin n,
      ‖gradient (f (π j)) (shufflingEpoch f η π w j) - gradient (f (π j)) w‖ ≤
        L * ‖shufflingEpoch f η π w j - w‖ := fun j ↦
    norm_gradient_shufflingEpoch_sub_le hn hsmooth.comp_smooth hw_grad hη0 hη_half
      π j.isLt.le (π j)
  set S := ∑ k : Fin n, ‖shufflingEpoch f η π w k - w‖ ^ 2
  have hS0 : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hS_term : ∀ k : Fin n, ‖shufflingEpoch f η π w k - w‖ ^ 2 ≤
      (3 * η ^ 2 / (n : ℝ) ^ 2) * (k : ℝ) *
        (L ^ 2 * S + (k : ℝ) * L ^ 2 * ‖w - wStar‖ ^ 2 + (n : ℝ) * σStarSq) := fun k ↦ by
    rw [shufflingEpoch_sub_init_eq f η π w k.isLt.le, norm_neg, norm_smul,
      Real.norm_of_nonneg (div_nonneg hη0 hn_pos.le), mul_pow]
    let d₁ : Fin (k : ℕ) → EuclideanSpace ℝ (Fin d) := fun j ↦
      gradient (f (π (Fin.castLE k.isLt.le j))) (shufflingEpoch f η π w j) -
        gradient (f (π (Fin.castLE k.isLt.le j))) w
    let d₂ : Fin (k : ℕ) → EuclideanSpace ℝ (Fin d) := fun j ↦
      gradient (f (π (Fin.castLE k.isLt.le j))) w -
        gradient (f (π (Fin.castLE k.isLt.le j))) wStar
    let d₃ : Fin (k : ℕ) → EuclideanSpace ℝ (Fin d) := fun j ↦
      gradient (f (π (Fin.castLE k.isLt.le j))) wStar
    have hsplit : (∑ j : Fin (k : ℕ), gradient (f (π (Fin.castLE k.isLt.le j)))
        (shufflingEpoch f η π w j)) = (∑ j, d₁ j) + (∑ j, d₂ j) + (∑ j, d₃ j) := by
      simp only [d₁, d₂, d₃, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by abel
    have hs₁ : ‖∑ j : Fin (k : ℕ), d₁ j‖ ^ 2 ≤ (k : ℝ) * (L ^ 2 * S) := by
      refine (sq_norm_sum_le_card_mul d₁).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      have hsub : ∑ j : Fin (k : ℕ),
          ‖shufflingEpoch f η π w (Fin.castLE k.isLt.le j : ℕ) - w‖ ^ 2 ≤ S := by
        calc ∑ j : Fin (k : ℕ), ‖shufflingEpoch f η π w (Fin.castLE k.isLt.le j : ℕ) - w‖ ^ 2
            = ∑ j ∈ Finset.univ.map (Fin.castLEEmb k.isLt.le),
                ‖shufflingEpoch f η π w (j : ℕ) - w‖ ^ 2 := by rw [Finset.sum_map]; rfl
          _ ≤ S := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
              (fun _ _ _ ↦ sq_nonneg _)
      have h1 : ∑ j : Fin (k : ℕ), ‖d₁ j‖ ^ 2 ≤ ∑ j : Fin (k : ℕ),
          L ^ 2 * ‖shufflingEpoch f η π w (Fin.castLE k.isLt.le j : ℕ) - w‖ ^ 2 :=
        Finset.sum_le_sum fun j _ ↦ by
          simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _)
            (hinner_lip (Fin.castLE k.isLt.le j)) 2
      rw [← Finset.mul_sum] at h1
      exact h1.trans (mul_le_mul_of_nonneg_left hsub (sq_nonneg L))
    have hs₂ : ‖∑ j : Fin (k : ℕ), d₂ j‖ ^ 2 ≤ (k : ℝ) * ((k : ℝ) * L ^ 2 * ‖w - wStar‖ ^ 2) := by
      refine (sq_norm_sum_le_card_mul d₂).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      calc ∑ j : Fin (k : ℕ), ‖d₂ j‖ ^ 2
          ≤ ∑ _j : Fin (k : ℕ), (L * ‖w - wStar‖) ^ 2 :=
            Finset.sum_le_sum fun j _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hcomp_lip _) 2
        _ = (k : ℝ) * L ^ 2 * ‖w - wStar‖ ^ 2 := by simp [mul_pow]; ring
    have hs₃ : ‖∑ j : Fin (k : ℕ), d₃ j‖ ^ 2 ≤ (k : ℝ) * ((n : ℝ) * σStarSq) := by
      refine (sq_norm_sum_le_card_mul d₃).trans (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _))
      calc ∑ j : Fin (k : ℕ), ‖d₃ j‖ ^ 2
          = ∑ j ∈ Finset.univ.map (Fin.castLEEmb k.isLt.le),
              ‖gradient (f (π j)) wStar‖ ^ 2 := by rw [Finset.sum_map]; rfl
        _ ≤ ∑ j : Fin n, ‖gradient (f (π j)) wStar‖ ^ 2 :=
            Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
        _ = ∑ i : Fin n, ‖gradient (f i) wStar‖ ^ 2 :=
            Equiv.sum_comp π (fun i ↦ ‖gradient (f i) wStar‖ ^ 2)
        _ = (n : ℝ) * σStarSq := by dsimp only [σStarSq]; field_simp [hn0]
    rw [hsplit]
    have hadd := mul_le_mul_of_nonneg_left
      (norm_add_three_sq_le' (∑ j, d₁ j) (∑ j, d₂ j) (∑ j, d₃ j)) (sq_nonneg (η / n))
    have h1 : (η / (n : ℝ)) ^ 2 * (3 * ‖∑ j, d₁ j‖ ^ 2 + 3 * ‖∑ j, d₂ j‖ ^ 2 +
          3 * ‖∑ j, d₃ j‖ ^ 2) ≤
        (η / (n : ℝ)) ^ 2 * (3 * ((k : ℝ) * (L ^ 2 * S)) +
          3 * ((k : ℝ) * ((k : ℝ) * L ^ 2 * ‖w - wStar‖ ^ 2)) +
          3 * ((k : ℝ) * ((n : ℝ) * σStarSq))) := by gcongr
    exact hadd.trans (h1.trans_eq (by ring))
  have hS_sum : S ≤ (3 / 2 : ℝ) * η ^ 2 * L ^ 2 * S +
      (n : ℝ) * η ^ 2 * L ^ 2 * ‖w - wStar‖ ^ 2 + (3 / 2 : ℝ) * (n : ℝ) * η ^ 2 * σStarSq := by
    have hsum := Finset.sum_le_sum fun k (_ : k ∈ Finset.univ) ↦ hS_term k
    have hexpand : (∑ k : Fin n, (3 * η ^ 2 / (n : ℝ) ^ 2) * (k : ℝ) *
          (L ^ 2 * S + (k : ℝ) * L ^ 2 * ‖w - wStar‖ ^ 2 + (n : ℝ) * σStarSq)) =
        (3 * η ^ 2 * L ^ 2 / (n : ℝ) ^ 2) * (∑ k : Fin n, (k : ℝ)) * S +
        (3 * η ^ 2 * L ^ 2 / (n : ℝ) ^ 2) * (∑ k : Fin n, (k : ℝ) ^ 2) * ‖w - wStar‖ ^ 2 +
        (3 * η ^ 2 * (n : ℝ) * σStarSq / (n : ℝ) ^ 2) * ∑ k : Fin n, (k : ℝ) := by
      simp only [Finset.sum_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun k _ ↦ by ring
    have h1 : (3 * η ^ 2 * L ^ 2 / (n : ℝ) ^ 2) * (∑ k : Fin n, (k : ℝ)) * S ≤
        (3 / 2 : ℝ) * η ^ 2 * L ^ 2 * S := by
      calc (3 * η ^ 2 * L ^ 2 / (n : ℝ) ^ 2) * (∑ k : Fin n, (k : ℝ)) * S
          ≤ (3 * η ^ 2 * L ^ 2 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 / 2) * S := by
            gcongr; exact sum_fin_cast_le_sq_div_two' n
        _ = (3 / 2 : ℝ) * η ^ 2 * L ^ 2 * S := by field_simp [hn0]
    have h2 : (3 * η ^ 2 * L ^ 2 / (n : ℝ) ^ 2) * (∑ k : Fin n, (k : ℝ) ^ 2) * ‖w - wStar‖ ^ 2 ≤
        (n : ℝ) * η ^ 2 * L ^ 2 * ‖w - wStar‖ ^ 2 := by
      calc (3 * η ^ 2 * L ^ 2 / (n : ℝ) ^ 2) * (∑ k : Fin n, (k : ℝ) ^ 2) * ‖w - wStar‖ ^ 2
          ≤ (3 * η ^ 2 * L ^ 2 / (n : ℝ) ^ 2) * ((n : ℝ) ^ 3 / 3) * ‖w - wStar‖ ^ 2 := by
            gcongr; exact sum_fin_cast_sq_le_cube_div_three' n
        _ = (n : ℝ) * η ^ 2 * L ^ 2 * ‖w - wStar‖ ^ 2 := by field_simp [hn0]
    have h3 : (3 * η ^ 2 * (n : ℝ) * σStarSq / (n : ℝ) ^ 2) * (∑ k : Fin n, (k : ℝ)) ≤
        (3 / 2 : ℝ) * (n : ℝ) * η ^ 2 * σStarSq := by
      have hσ0 : 0 ≤ σStarSq := by positivity
      calc (3 * η ^ 2 * (n : ℝ) * σStarSq / (n : ℝ) ^ 2) * (∑ k : Fin n, (k : ℝ))
          ≤ (3 * η ^ 2 * (n : ℝ) * σStarSq / (n : ℝ) ^ 2) * ((n : ℝ) ^ 2 / 2) := by
            gcongr; exact sum_fin_cast_le_sq_div_two' n
        _ = (3 / 2 : ℝ) * (n : ℝ) * η ^ 2 * σStarSq := by field_simp [hn0]
    change S ≤ _ at hsum; rw [hexpand] at hsum; linarith
  have h4ηL : 4 * η ^ 2 * L ^ 2 ≤ 1 := by
    have hsq := pow_le_pow_left₀ (by positivity) ((le_div_iff₀ (by positivity)).1 hη_half) 2
    linarith [show (η * (2 * L)) ^ 2 = 4 * η ^ 2 * L ^ 2 by ring]
  have hS_bd : S ≤ 2 * (n : ℝ) * η ^ 2 * L ^ 2 * ‖w - wStar‖ ^ 2 +
      3 * (n : ℝ) * η ^ 2 * σStarSq := by
    have h1 : (3 / 2 : ℝ) * η ^ 2 * L ^ 2 * S ≤ (1 / 2 : ℝ) * S := by nlinarith
    linarith
  have hed := epoch_descent_le_of_norm_grad_le hn hsmooth.obj_smooth hsmooth.comp_smooth
    hw_grad hη0 hη_half π
  have hpl := polyak_lojasiewicz_of_strongConvex (wStar := wStar) hstrong
    hsmooth.obj_smooth.differentiable hμ w
  have hquad_dist : ‖w - wStar‖ ^ 2 ≤ (2 / μ) * (finiteSumObj f w - finiteSumObj f wStar) := by
    have hq := hstrong.half_mul_norm_sub_sq_le_of_isMin hwStar w
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith
  have hη2L4 : 2 * η ^ 2 * L ^ 4 / μ ≤ μ / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hη_L2 (by positivity : 0 ≤ 2 * L ^ 2)
    rw [div_mul_cancel₀ _ (by positivity : 2 * L ^ 2 ≠ 0)] at hmul
    have h1 : η * L ^ 2 ≤ μ / 2 := by linarith
    have hsq := pow_le_pow_left₀ (by positivity) h1 2
    rw [mul_pow, show (L ^ 2) ^ 2 = L ^ 4 by ring, div_pow] at hsq
    rw [div_le_div_iff₀ hμ (by norm_num)]; linarith
  have hed' : finiteSumObj f (shufflingEpoch f η π w n) - finiteSumObj f w ≤
      -(η / 2) * ‖gradient (finiteSumObj f) w‖ ^ 2 +
        (η ^ 3 * L ^ 4 * ‖w - wStar‖ ^ 2 + (3 / 2 : ℝ) * L ^ 2 * σStarSq * η ^ 3) := by
    have halg : (η * L ^ 2 / (2 * (n : ℝ))) *
        (2 * (n : ℝ) * η ^ 2 * L ^ 2 * ‖w - wStar‖ ^ 2 + 3 * (n : ℝ) * η ^ 2 * σStarSq) =
        η ^ 3 * L ^ 4 * ‖w - wStar‖ ^ 2 + (3 / 2 : ℝ) * L ^ 2 * σStarSq * η ^ 3 := by
      field_simp [hn0]
    exact hed.trans ((add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hS_bd (by positivity))).trans_eq (congrArg _ halg))
  have hpl_term : -(η / 2) * ‖gradient (finiteSumObj f) w‖ ^ 2 ≤
      -(μ * η) * (finiteSumObj f w - finiteSumObj f wStar) := by
    have hmul := mul_le_mul_of_nonneg_left hpl (by positivity : 0 ≤ η / 2); linarith
  have hdist_term : η ^ 3 * L ^ 4 * ‖w - wStar‖ ^ 2 ≤
      (μ * η / 2) * (finiteSumObj f w - finiteSumObj f wStar) := by
    have hgap0 : 0 ≤ finiteSumObj f w - finiteSumObj f wStar :=
      sub_nonneg.2 (hwStar (Set.mem_univ w))
    calc η ^ 3 * L ^ 4 * ‖w - wStar‖ ^ 2
        ≤ η ^ 3 * L ^ 4 * ((2 / μ) * (finiteSumObj f w - finiteSumObj f wStar)) :=
          mul_le_mul_of_nonneg_left hquad_dist (by positivity)
      _ = η * (2 * η ^ 2 * L ^ 4 / μ) * (finiteSumObj f w - finiteSumObj f wStar) := by ring
      _ ≤ η * (μ / 2) * (finiteSumObj f w - finiteSumObj f wStar) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hη2L4 hη0) hgap0
      _ = (μ * η / 2) * (finiteSumObj f w - finiteSumObj f wStar) := by ring
  linarith [hed', hpl_term, hdist_term]

/-- Strongly convex arbitrary shuffling convergence theorem
(Theorem 4.9, `icml_2025.tex:367-374`): for ANY permutation sequence `πSeq`, all iterates stay in
the sublevel set `sublevelSet f w₀` with `‖∇ F(w_t)‖ ≤ G'` (`t ≤ T`) and `F(w_T) - F^* ≤ ε`. -/
theorem strongly_convex_arbitrary_shuffling {d n T : ℕ} {ℓ : ℝ → ℝ} {μ ε : ℝ}
    {f : Fin n → EuclideanSpace ℝ (Fin d) → ℝ} {w₀ : EuclideanSpace ℝ (Fin d)}
    (hn : 1 ≤ n) (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
    (hstrong : StrongConvexOn Set.univ μ (finiteSumObj f))
    (hμ : 0 < μ) (hε : 0 < ε) :
    let wStar := Classical.choose
      (exists_isMinOn_of_strongConvex hstrong hsmooth.obj_smooth.differentiable hμ)
    let Δ₁ := finiteSumObj f w₀ - objInf (finiteSumObj f)
    let G' := sublevelMaxGradNorm f w₀
    let L := ℓ (2 * G')
    let σStarSq := (n : ℝ)⁻¹ * ∑ i : Fin n, ‖gradient (f i) wStar‖ ^ 2
    let η := 6 * Real.log (T : ℝ) / (μ * (T : ℝ))
    9 * (μ ^ 2 + L ^ 2) * σStarSq * η ≤ Δ₁ * μ ^ 2 →
    (12 * L ^ 2 * Real.log (T : ℝ)) / μ ^ 2 ≤ (T : ℝ) →
    2 * Δ₁ ≤ (T : ℝ) ^ 2 * ε →
    288 * L ^ 2 * σStarSq * (Real.log (T : ℝ)) ^ 2 ≤ μ ^ 3 * ε * (T : ℝ) ^ 2 →
    ∀ πSeq : ℕ → Equiv.Perm (Fin n),
      (∀ t ≤ T,
        ‖gradient (finiteSumObj f) (shufflingIterate f (fun _ ↦ η) πSeq w₀ t)‖ ≤ G') ∧
      finiteSumObj f (shufflingIterate f (fun _ ↦ η) πSeq w₀ T) -
        objInf (finiteSumObj f) ≤ ε := by
  intro wStar Δ₁ G' L σStarSq η hη_ub hT_log hT_eps1 hT_eps2 πSeq
  have hwStar : IsMinOn (finiteSumObj f) Set.univ wStar := Classical.choose_spec
    (exists_isMinOn_of_strongConvex hstrong hsmooth.obj_smooth.differentiable hμ)
  have hlow : BddBelow (Set.range (finiteSumObj f)) :=
    ⟨finiteSumObj f wStar, by rintro _ ⟨x, rfl⟩; exact hwStar (Set.mem_univ x)⟩
  have hinf_eq : objInf (finiteSumObj f) = finiteSumObj f wStar := by
    rw [objInf_def]
    exact le_antisymm (csInf_le hlow ⟨wStar, rfl⟩)
      (le_csInf (Set.range_nonempty _) fun _ ⟨x, hx⟩ ↦ hx ▸ hwStar (Set.mem_univ x))
  have hΔ₁_nonneg : 0 ≤ Δ₁ := sub_nonneg.2 (objInf_le hlow w₀)
  rcases Nat.lt_or_ge T 2 with hT_lt2 | hT2
  · have hη0 : η = 0 := by rcases (by omega : T = 0 ∨ T = 1) with rfl | rfl <;> simp [η]
    have hiter0 : ∀ t, shufflingIterate f (fun _ ↦ η) πSeq w₀ t = w₀ := fun t ↦ by
      rw [hη0]; induction t with
      | zero => rw [shufflingIterate_zero]
      | succ t ih =>
        rw [shufflingIterate_succ, ih]
        have hsub := shufflingEpoch_sub_init_eq f 0 (πSeq t) w₀ le_rfl
        simp only [zero_div, neg_zero, zero_smul, sub_eq_zero] at hsub
        exact hsub
    have hΔ_le : Δ₁ ≤ ε := by
      rcases (by omega : T = 0 ∨ T = 1) with rfl | rfl
      · simp only [Nat.cast_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
          zero_mul] at hT_eps1
        linarith
      · simp only [Nat.cast_one, one_pow, one_mul] at hT_eps1; linarith
    refine ⟨fun t _ ↦ ?_, ?_⟩
    · rw [hiter0 t]
      exact norm_gradient_finiteSumObj_le_sublevelMaxGradNorm hn hstrong hμ hsmooth
        (mem_sublevelSet_self f w₀)
    · rw [hiter0 T]; exact hΔ_le
  · have hT_pos_real : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
    have hlog_pos : 0 < Real.log (T : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < T))
    have hη_pos : 0 < η := by positivity
    by_cases hd0 : d = 0
    · subst hd0
      have hiter : ∀ t, shufflingIterate f (fun _ ↦ η) πSeq w₀ t = w₀ :=
        fun _ ↦ Subsingleton.elim _ _
      refine ⟨fun t _ ↦ ?_, ?_⟩
      · rw [hiter t]
        exact norm_gradient_finiteSumObj_le_sublevelMaxGradNorm hn hstrong hμ hsmooth
          (mem_sublevelSet_self f w₀)
      · rw [hiter T, hinf_eq, Subsingleton.elim wStar w₀, sub_self]; exact hε.le
    · have hd : 1 ≤ d := Nat.pos_of_ne_zero hd0
      have hG'0 : 0 ≤ G' := sublevelMaxGradNorm_nonneg hn hstrong hμ hsmooth
      have hL_pos : 0 < L := hsmooth.subquadratic.pos (by positivity)
      have hμ_le_L : μ ≤ L :=
        (strongConvex_le_ballLSmooth hd hstrong hsmooth.obj_smooth hμ.le).trans
          (hsmooth.subquadratic.monotoneOn (Set.mem_Ici.2 le_rfl)
            (Set.mem_Ici.2 (by positivity)) (by positivity))
      have hη_L2 : η ≤ μ / (2 * L ^ 2) := by
        have h1 : 12 * L ^ 2 * Real.log (T : ℝ) ≤ (T : ℝ) * μ ^ 2 :=
          (div_le_iff₀ (sq_pos_of_pos hμ)).1 hT_log
        dsimp only [η]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
      have hη_half : η ≤ 1 / (2 * L) := by
        refine hη_L2.trans ?_
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        calc μ * (2 * L) ≤ L * (2 * L) := by gcongr
          _ = 1 * (2 * L ^ 2) := by ring
      have hμη_le : μ * η ≤ 1 / 2 := by
        have h1 : μ * η ≤ L * η := mul_le_mul_of_nonneg_right hμ_le_L hη_pos.le
        have h2 : L * η ≤ L * (1 / (2 * L)) := mul_le_mul_of_nonneg_left hη_half hL_pos.le
        have h3 : L * (1 / (2 * L)) = 1 / 2 := by field_simp [hL_pos.ne']
        linarith
      have hnoise_sub : (3 / 2 : ℝ) * L ^ 2 * σStarSq * η ^ 3 ≤ (μ * η / 2) * Δ₁ := by
        have hσ0 : 0 ≤ σStarSq := by positivity
        have h1 : 9 * L ^ 2 * σStarSq * η ≤ Δ₁ * μ ^ 2 :=
          le_trans (by gcongr; exact le_add_of_nonneg_left (sq_nonneg μ)) hη_ub
        have hmul := mul_le_mul_of_nonneg_right h1 hη_pos.le
        have h4 : Δ₁ * μ ^ 2 * η ≤ Δ₁ * μ * (1 / 2) := by
          have := mul_le_mul_of_nonneg_left hμη_le (mul_nonneg hΔ₁_nonneg hμ.le)
          linarith
        have hμΔ : 0 ≤ μ * Δ₁ := mul_nonneg hμ.le hΔ₁_nonneg
        have h2 : 3 * L ^ 2 * σStarSq * η ^ 2 ≤ μ * Δ₁ := by
          linarith [show 9 * L ^ 2 * σStarSq * η * η = 3 * (3 * L ^ 2 * σStarSq * η ^ 2) by ring]
        linarith [mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ η / 2)]
      have hmem_all : ∀ t ≤ T, shufflingIterate f (fun _ ↦ η) πSeq w₀ t ∈ sublevelSet f w₀ := by
        intro t ht
        induction t with
        | zero => rw [shufflingIterate_zero]; exact mem_sublevelSet_self f w₀
        | succ t ih =>
          have hwt := ih (Nat.le_of_succ_le ht)
          rw [shufflingIterate_succ]
          have hstep := arbitrary_shuffling_epoch_contraction hn hsmooth hstrong hμ hwStar hwt
            hη_pos.le hη_half hη_L2 (πSeq t)
          have hgap_le : finiteSumObj f (shufflingIterate f (fun _ ↦ η) πSeq w₀ t) -
              finiteSumObj f wStar ≤ Δ₁ := by
            dsimp only [Δ₁]; rw [hinf_eq]; exact sub_le_sub_right (mem_sublevelSet_iff.1 hwt) _
          have hq0 : 0 ≤ 1 - μ * η / 2 := by linarith
          have hbound : finiteSumObj f (shufflingEpoch f η (πSeq t)
              (shufflingIterate f (fun _ ↦ η) πSeq w₀ t) n) - finiteSumObj f wStar ≤ Δ₁ := by
            calc finiteSumObj f (shufflingEpoch f η (πSeq t)
                  (shufflingIterate f (fun _ ↦ η) πSeq w₀ t) n) - finiteSumObj f wStar
                ≤ (1 - μ * η / 2) * (finiteSumObj f
                    (shufflingIterate f (fun _ ↦ η) πSeq w₀ t) - finiteSumObj f wStar) +
                    (3 / 2 : ℝ) * L ^ 2 * σStarSq * η ^ 3 := hstep
              _ ≤ (1 - μ * η / 2) * Δ₁ + (μ * η / 2) * Δ₁ := by gcongr
              _ = Δ₁ := by ring
          rw [mem_sublevelSet_iff]
          have : Δ₁ = finiteSumObj f w₀ - finiteSumObj f wStar := by rw [← hinf_eq]
          linarith
      refine ⟨fun t ht ↦ norm_gradient_finiteSumObj_le_sublevelMaxGradNorm hn hstrong hμ hsmooth
        (hmem_all t ht), ?_⟩
      set q : ℝ := 1 - μ * η / 2
      have hq_nonneg : 0 ≤ q := by dsimp only [q]; linarith
      let D : ℕ → ℝ := fun t ↦
        finiteSumObj f (shufflingIterate f (fun _ ↦ η) πSeq w₀ t) - finiteSumObj f wStar
      have hD_step : ∀ t < T, D (t + 1) ≤ q * D t + (3 / 2 : ℝ) * L ^ 2 * σStarSq * η ^ 3 :=
        fun t ht ↦ by
          simpa only [D, shufflingIterate_succ] using
            arbitrary_shuffling_epoch_contraction hn hsmooth hstrong hμ hwStar
              (hmem_all t ht.le) hη_pos.le hη_half hη_L2 (πSeq t)
      have hD_tel := killed_telescope hq_nonneg T hD_step
      have hD0 : D 0 = Δ₁ := by simp only [D, shufflingIterate_zero, ← hinf_eq, Δ₁]
      rw [hD0] at hD_tel
      have hqT_le : q ^ T * Δ₁ ≤ ε / 4 := by
        have hexp_eq : Real.exp (-((T : ℝ) * (μ * η / 2))) = 1 / (T : ℝ) ^ 3 := by
          have harg : (T : ℝ) * (μ * η / 2) = Real.log ((T : ℝ) ^ 3) := by
            rw [Real.log_pow, Nat.cast_ofNat]; dsimp only [η]
            have hμ0 : μ ≠ 0 := hμ.ne'; have hT0 : (T : ℝ) ≠ 0 := hT_pos_real.ne'
            field_simp; ring
          rw [harg, Real.exp_neg, Real.exp_log (by positivity), one_div]
        have h2T : 2 * (T : ℝ) ^ 2 ≤ (T : ℝ) ^ 3 := by
          have hT2_real : (2 : ℝ) ≤ T := by exact_mod_cast hT2
          nlinarith [sq_nonneg (T : ℝ)]
        have hΔ_div : Δ₁ / (T : ℝ) ^ 3 ≤ ε / 4 :=
          calc Δ₁ / (T : ℝ) ^ 3 ≤ ((T : ℝ) ^ 2 * ε / 2) / (T : ℝ) ^ 3 :=
                div_le_div_of_nonneg_right (by linarith) (by positivity)
            _ ≤ ((T : ℝ) ^ 2 * ε / 2) / (2 * (T : ℝ) ^ 2) :=
                div_le_div_of_nonneg_left (by positivity) (by positivity) h2T
            _ = ε / 4 := by field_simp [hT_pos_real.ne']; ring
        calc q ^ T * Δ₁ ≤ (1 / (T : ℝ) ^ 3) * Δ₁ :=
              mul_le_mul_of_nonneg_right
                ((pow_one_sub_half_mul_le_exp T hq_nonneg).trans_eq hexp_eq) hΔ₁_nonneg
          _ = Δ₁ / (T : ℝ) ^ 3 := by ring
          _ ≤ ε / 4 := hΔ_div
      have hnoise_le : (∑ t ∈ Finset.range T, q ^ (T - 1 - t) *
            ((3 / 2 : ℝ) * L ^ 2 * σStarSq * η ^ 3)) ≤ (3 / 8 : ℝ) * ε := by
        rw [← Finset.sum_mul]
        have hgeom := sum_reflect_pow_one_sub_le T hμ hη_pos hq_nonneg
        have hprod : (2 / (μ * η)) * ((3 / 2 : ℝ) * L ^ 2 * σStarSq * η ^ 3) =
            108 * L ^ 2 * σStarSq * (Real.log (T : ℝ)) ^ 2 / (μ ^ 3 * (T : ℝ) ^ 2) := by
          dsimp only [η]; have hμ0 : μ ≠ 0 := hμ.ne'; have hT0 : (T : ℝ) ≠ 0 := hT_pos_real.ne'
          field_simp; ring
        have hbd : 108 * L ^ 2 * σStarSq * (Real.log (T : ℝ)) ^ 2 / (μ ^ 3 * (T : ℝ) ^ 2) ≤
            (3 / 8 : ℝ) * ε := by rw [div_le_iff₀ (by positivity)]; linarith
        exact (mul_le_mul_of_nonneg_right hgeom (by positivity)).trans (hprod ▸ hbd)
      rw [hinf_eq]; change D T ≤ ε; linarith [hD_tel, hqT_le, hnoise_le]

end StronglyConvexArbitraryShuffling

/-! ### Joint non-vacuity witness -/

section NonVacuity

/-- Concrete intended-domain (`n = 2`, `d = 1`) witness proving joint satisfiability of all
hypotheses of `strongly_convex_random_reshuffling` and `strongly_convex_arbitrary_shuffling`. -/
theorem strongly_convex_hypotheses_nonempty :
    ∃ (f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ) (ℓ : ℝ → ℝ) (A σ μ δ ε : ℝ)
      (w₀ : EuclideanSpace ℝ (Fin 1)) (T : ℕ)
      (hsmooth : HasSubquadraticComponentSmoothness ℓ f)
      (hstrong : StrongConvexOn Set.univ μ (finiteSumObj f))
      (hμ : 0 < μ),
      HasBoundedGradientVariance A σ f ∧
      (∃ (m : MeasurableSpace (Equiv.Perm (Fin 2))),
        @MeasurableSingletonClass (Equiv.Perm (Fin 2)) m) ∧
      0 < δ ∧ δ < 1 ∧ 0 < ε ∧
      0 < finiteSumObj f w₀ - objInf (finiteSumObj f) ∧
      let Δ₁ := finiteSumObj f w₀ - objInf (finiteSumObj f)
      let H := max ((3 * σ ^ 2 / (4 * μ)) * Real.log (4 / ε) + Δ₁) (4 * Δ₁ / δ)
      let G := Optimization.gradSublevelSup ℓ H
      let G' := Real.sqrt (2 * (1 + (2 : ℝ) * A)) * G + Real.sqrt (2 * (2 : ℝ)) * σ
      let L := ℓ (2 * G')
      let wStar := Classical.choose
        (exists_isMinOn_of_strongConvex hstrong hsmooth.obj_smooth.differentiable hμ)
      let G'_any := sublevelMaxGradNorm f w₀
      let L_any := ℓ (2 * G'_any)
      let σStarSq := (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖gradient (f i) wStar‖ ^ 2
      let η_any := 6 * Real.log (T : ℝ) / (μ * (T : ℝ))
      (4 * Real.sqrt (Δ₁ / ((2 : ℝ) * δ * ε)) ≤ (T : ℝ)) ∧
      ((4 / μ) * max 2 (max (L * Real.sqrt (2 * (3 * A + 2)))
        (max (L * σ * Real.sqrt (8 / ((2 : ℝ) * μ * δ * ε)))
          (((T : ℝ) * σ ^ 2 * L ^ 2 / ((2 : ℝ) * Δ₁)) ^ ((1 : ℝ) / 3)))) ≤
        (T : ℝ) / Real.log (Real.sqrt (2 : ℝ) * (T : ℝ))) ∧
      (9 * (μ ^ 2 + L_any ^ 2) * σStarSq * η_any ≤ Δ₁ * μ ^ 2) ∧
      ((12 * L_any ^ 2 * Real.log (T : ℝ)) / μ ^ 2 ≤ (T : ℝ)) ∧
      (2 * Δ₁ ≤ (T : ℝ) ^ 2 * ε) ∧
      (288 * L_any ^ 2 * σStarSq * (Real.log (T : ℝ)) ^ 2 ≤ μ ^ 3 * ε * (T : ℝ) ^ 2) := by
  let c : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![1]
  let f : Fin 2 → EuclideanSpace ℝ (Fin 1) → ℝ :=
    ![fun w ↦ ‖w‖ ^ 2 / 2 + w 0, fun w ↦ ‖w‖ ^ 2 / 2 - w 0]
  let ℓ : ℝ → ℝ := fun _ ↦ 1
  let w₀ : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 ![2]
  have hc_inner : ∀ w : EuclideanSpace ℝ (Fin 1), ⟪c, w⟫ = w 0 := fun w ↦ by
    simp [c, PiLp.inner_apply]
  have hc_norm : ‖c‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [c]
  have hobj_eq : finiteSumObj f = fun w ↦ ‖w‖ ^ 2 / 2 := by
    ext w; simp [finiteSumObj_apply, f, Fin.sum_univ_two]; ring
  have hgrad_half : ∀ w : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ ‖x‖ ^ 2 / 2) (innerSL ℝ w) w :=
    (TauCeti.hasLipschitzGrad_half_norm_sq (E := EuclideanSpace ℝ (Fin 1))).hasFDerivAt
  have hlin_fd : ∀ w : EuclideanSpace ℝ (Fin 1),
      HasFDerivAt (fun x : EuclideanSpace ℝ (Fin 1) ↦ x 0) (innerSL ℝ c) w := fun w ↦
    ((innerSL ℝ c).hasFDerivAt (x := w)).congr_of_eventuallyEq
      (Eventually.of_forall fun x ↦ by rw [innerSL_apply_apply, hc_inner])
  have hf0_fd : ∀ w : EuclideanSpace ℝ (Fin 1), HasFDerivAt (f 0) (innerSL ℝ (w + c)) w :=
    fun w ↦ ((hgrad_half w).add (hlin_fd w)).congr_fderiv (by ext v; simp)
  have hf1_fd : ∀ w : EuclideanSpace ℝ (Fin 1), HasFDerivAt (f 1) (innerSL ℝ (w - c)) w :=
    fun w ↦ ((hgrad_half w).sub (hlin_fd w)).congr_fderiv (by ext v; simp)
  have hf0_grad : ∀ w : EuclideanSpace ℝ (Fin 1), gradient (f 0) w = w + c := fun w ↦
    (hasGradientAt_iff_hasFDerivAt.2 (hf0_fd w)).gradient
  have hf1_grad : ∀ w : EuclideanSpace ℝ (Fin 1), gradient (f 1) w = w - c := fun w ↦
    (hasGradientAt_iff_hasFDerivAt.2 (hf1_fd w)).gradient
  have hobj_grad : ∀ w : EuclideanSpace ℝ (Fin 1), gradient (finiteSumObj f) w = w := fun w ↦ by
    rw [hobj_eq]; exact (hasGradientAt_iff_hasFDerivAt.2 (hgrad_half w)).gradient
  have hlow : BddBelow (Set.range (finiteSumObj f)) :=
    ⟨0, fun y ⟨x, hx⟩ ↦ hx ▸ hobj_eq ▸ by positivity⟩
  have hinf : objInf (finiteSumObj f) = 0 := by
    rw [objInf_def]
    refine le_antisymm (csInf_le hlow ⟨0, by rw [hobj_eq]; simp⟩)
      (le_csInf (Set.range_nonempty _) fun y ⟨x, hx⟩ ↦ hx ▸ hobj_eq ▸ by positivity)
  have hsmooth : HasSubquadraticComponentSmoothness ℓ f := by
    rw [hasSubquadraticComponentSmoothness_iff]
    refine ⟨Optimization.isSubquadraticModulus_const zero_lt_one, ?_, fun i ↦ ?_⟩
    · rw [hobj_eq]; exact Optimization.isBallLSmooth_half_norm_sq
    · fin_cases i
      · exact Optimization.isBallLSmooth_const_of_hasLipschitzGrad zero_lt_one
          ⟨zero_le_one, hf0_fd, fun x y ↦ by simp⟩
      · exact Optimization.isBallLSmooth_const_of_hasLipschitzGrad zero_lt_one
          ⟨zero_le_one, hf1_fd, fun x y ↦ by simp⟩
  have hvar : HasBoundedGradientVariance 1 1 f := by
    rw [hasBoundedGradientVariance_iff]
    refine ⟨zero_lt_one, zero_lt_one, fun w ↦ ?_⟩
    rw [Fin.sum_univ_two]
    simp only [Fin.isValue, hf0_grad, hf1_grad, hobj_grad, add_sub_cancel_left,
      sub_sub_cancel_left, norm_neg, hc_norm, one_pow]
    norm_num
  have hstrong : StrongConvexOn Set.univ 1 (finiteSumObj f) := by
    rw [hobj_eq]; exact strongConvexOn_half_norm_sq
  have hΔ₁ : finiteSumObj f w₀ - objInf (finiteSumObj f) = 2 := by
    rw [hinf, hobj_eq, sub_zero]
    have hw₀ : ‖w₀‖ = 2 := by rw [EuclideanSpace.norm_eq]; simp [w₀]
    change ‖w₀‖ ^ 2 / 2 = 2; rw [hw₀]; norm_num
  have hlog2_lt : Real.log 2 < 1 := by
    have hexp : (2 : ℝ) < Real.exp 1 := by
      linarith [Real.add_one_lt_exp (one_ne_zero : (1 : ℝ) ≠ 0)]
    simpa [Real.log_exp] using Real.log_lt_log zero_lt_two hexp
  let m : MeasurableSpace (Equiv.Perm (Fin 2)) := ⊤
  have hms : @MeasurableSingletonClass (Equiv.Perm (Fin 2)) m := ⟨fun _ ↦ trivial⟩
  refine ⟨f, ℓ, 1, 1, 1, 1 / 2, 1, w₀, 2 ^ 20, hsmooth, hstrong, zero_lt_one,
    hvar, ⟨m, hms⟩, by norm_num, by norm_num, zero_lt_one, by linarith, ?_⟩
  dsimp only
  set wStar := Classical.choose
    (exists_isMinOn_of_strongConvex hstrong hsmooth.obj_smooth.differentiable zero_lt_one)
  have hwStar0 : wStar = 0 := by
    have hmin : finiteSumObj f wStar ≤ finiteSumObj f 0 := (Classical.choose_spec
      (exists_isMinOn_of_strongConvex hstrong hsmooth.obj_smooth.differentiable zero_lt_one))
      (Set.mem_univ 0)
    rw [hobj_eq] at hmin
    have hsq : ‖wStar‖ ^ 2 ≤ 0 := by
      simp only [norm_zero, zero_pow two_ne_zero, zero_div] at hmin; linarith
    exact norm_eq_zero.1 (sq_eq_zero_iff.1 (le_antisymm hsq (sq_nonneg _)))
  have hσStar : (2 : ℝ)⁻¹ * ∑ i : Fin 2, ‖gradient (f i) wStar‖ ^ 2 = 1 := by
    rw [Fin.sum_univ_two, hwStar0, hf0_grad, hf1_grad, zero_add, zero_sub, norm_neg, hc_norm]
    norm_num
  have hlogT_lt : Real.log ((2 ^ 20 : ℕ) : ℝ) < 20 := by
    rw [show ((2 ^ 20 : ℕ) : ℝ) = (2 : ℝ) ^ 20 by norm_num, Real.log_pow]
    norm_num; nlinarith
  have hlogT_pos : 0 < Real.log ((2 ^ 20 : ℕ) : ℝ) := by
    rw [show ((2 ^ 20 : ℕ) : ℝ) = (2 : ℝ) ^ 20 by norm_num]; exact Real.log_pos (by norm_num)
  have hlog_rr_pos : 0 < Real.log (Real.sqrt 2 * ((2 ^ 20 : ℕ) : ℝ)) := by
    apply Real.log_pos
    have h1 : 1 < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    nlinarith [show (1 : ℝ) ≤ ((2 ^ 20 : ℕ) : ℝ) by norm_num]
  have hlog_rr_lt : Real.log (Real.sqrt 2 * ((2 ^ 20 : ℕ) : ℝ)) < 21 := by
    rw [show ((2 ^ 20 : ℕ) : ℝ) = 1048576 by norm_num]
    have hsq : Real.sqrt 2 < 2 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hlt : Real.sqrt 2 * 1048576 < (2 : ℝ) ^ 21 := by norm_num; nlinarith
    have hle := Real.log_lt_log (by positivity) hlt
    rw [Real.log_pow] at hle; norm_num at hle; nlinarith
  norm_num at hlogT_lt hlogT_pos hlog_rr_pos hlog_rr_lt
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hΔ₁]
    have hsq : Real.sqrt (2 / ((2 : ℝ) * (1 / 2) * 1)) < 2 := by
      rw [Real.sqrt_lt' (by norm_num)]; norm_num
    norm_num; linarith
  · simp only [ℓ, hΔ₁]; norm_num
    have hsq1 : Real.sqrt 10 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hsq2 : Real.sqrt 8 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    have hmax : max (Real.sqrt 10) (max (Real.sqrt 8) 64) ≤ 64 :=
      max_le (by linarith) (max_le (by linarith) le_rfl)
    rw [le_div_iff₀ hlog_rr_pos]
    calc 4 * max (Real.sqrt 10) (max (Real.sqrt 8) 64) * Real.log (Real.sqrt 2 * 1048576)
        ≤ 4 * 64 * 21 := by gcongr
      _ ≤ 1048576 := by norm_num
  · simp only [ℓ, hΔ₁, hσStar]; norm_num
    rw [mul_div_assoc', div_le_iff₀ (by norm_num)]; nlinarith
  · simp only [ℓ]; norm_num; nlinarith
  · rw [hΔ₁]; norm_num
  · simp only [ℓ, hσStar]; norm_num; nlinarith

end NonVacuity

end Papers.arxiv_2507_08913
