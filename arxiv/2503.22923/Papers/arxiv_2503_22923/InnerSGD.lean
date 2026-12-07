module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Yang, Yi Zhou, Zhaosong Lu, "Nested
   Stochastic Algorithm for Generalized Sinkhorn distance-Regularized Distributionally Robust
   Optimization", arXiv:2503.22923v2, https://arxiv.org/abs/2503.22923v2. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2503_22923.InnerVariance

import PaperLib.Optimization.Minimax.InexactDescent
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Inner Stochastic Gradient Descent Convergence and Large-Batch Analysis

Trajectory model, one-step expected smooth descent, telescoping stationarity guarantees, and
large-batch iteration bounds for the inner SGD sub-solver (Algorithm `\ref{alg1}`, Corollary
`\ref{thm: innersgd}`, and Remark `\ref{remark: large batch size for inner problem}` in
`arXiv:2503.22923v2`) under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_22923.innerBatchMeasure`,
  `Papers.arxiv_2503_22923.innerTrajMeasure`: canonical product probability measures on
  mini-batches `Fin B' → Ω` and infinite inner sample trajectories `ℕ → Fin B' → Ω`.
* `Papers.arxiv_2503_22923.innerSgdIterate`: deterministic-given-sample trajectory of
  Algorithm `\ref{alg1}` starting from `η₀` with step size `α`.
* `Papers.arxiv_2503_22923.innerSgd_step_descent_le`: one-step expected descent for the
  `K'`-smooth inner objective `dualInnerObj`.
* `Papers.arxiv_2503_22923.innerSgd_avg_grad_sq_le`: telescoping average squared inner gradient
  bound over `d ∈ {0, ..., D - 1}`.
* `Papers.arxiv_2503_22923.innerSgd_convergence_repaired`,
  `Papers.arxiv_2503_22923.innerSgd_convergence_of_le_R2`: convergence of Algorithm `\ref{alg1}`
  with `B' = 1` (repaired for arbitrary `ε̃ > 0` and specialized to `ε̃^2 ≤ R_2`).
* `Papers.arxiv_2503_22923.innerSgd_large_batch`: reduced `O(ε^{-2})` iteration complexity under
  large inner batch size `B' ≥ G^(-2) * ε̃^(-2)`.

## Source correspondence

From `main.tex` (`arXiv:2503.22923v2`):

* Algorithm `\ref{alg1}`: `innerBatchMeasure`, `innerTrajMeasure`, `innerSgdIterate`.
* Corollary `\ref{thm: innersgd}`: `innerSgd_convergence_repaired`,
  `innerSgd_convergence_of_le_R2`.
* Remark `\ref{remark: large batch size for inner problem}`: `innerSgd_large_batch`.

## Formalization Notes

In Corollary `\ref{thm: innersgd}`, setting $\alpha_d = \min\{1/K', \tilde{\varepsilon}^2 /
(R_2 K')\}$ and $D \ge 8 \widehat{\Delta} K' R_2 \tilde{\varepsilon}^{-4}$ requires the additional
step-size bound $D \ge 4 \widehat{\Delta} K' \tilde{\varepsilon}^{-2}$ (automatically satisfied
when $\tilde{\varepsilon}^2 \le R_2$, since $8 R_2 \tilde{\varepsilon}^{-4} \ge 4
\tilde{\varepsilon}^{-2}$, whereas when $\tilde{\varepsilon}^2 > R_2$ the step size saturates at
$\alpha_d = 1/K'$). `innerSgd_convergence_repaired` proves the general bound for all
$\tilde{\varepsilon} > 0$, while `innerSgd_convergence_of_le_R2` records the exact bound under
$\tilde{\varepsilon}^2 \le R_2$ (see `Papers/arxiv_2503_22923/Counterexamples.lean` for a
counterexample when $\tilde{\varepsilon}^2 > R_2$).
-/

public section

noncomputable section

open Finset Filter MeasureTheory Optimization ProbabilityTheory Set TauCeti
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2503_22923

section InnerTraj

variable {E Ω : Type*}

/-- Deterministic-given-sample inner SGD iterate sequence starting at `η₀` with constant step size
`α` and mini-batch size `B'`. -/
def innerSgdIterate (lam beta : ℝ) (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ)
    (fStarDeriv : ℝ → ℝ) (x : E) (ζ : Ω) (η₀ α : ℝ) {B' : ℕ}
    (ξs : ℕ → Fin B' → Ω) : ℕ → ℝ
  | 0 => η₀
  | d + 1 =>
    innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d -
      α * innerMiniBatchGrad lam beta ell c fStarDeriv x ζ
        (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) (ξs d)

/-- Base case of `innerSgdIterate`. -/
@[simp]
theorem innerSgdIterate_zero (lam beta : ℝ) (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ)
    (fStarDeriv : ℝ → ℝ) (x : E) (ζ : Ω) (η₀ α : ℝ) {B' : ℕ} (ξs : ℕ → Fin B' → Ω) :
    innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs 0 = η₀ := by
  simp [innerSgdIterate]

/-- Recursive step of `innerSgdIterate`. -/
@[simp]
theorem innerSgdIterate_succ (lam beta : ℝ) (ell : E → Ω → ℝ) (c : Ω → Ω → ℝ)
    (fStarDeriv : ℝ → ℝ) (x : E) (ζ : Ω) (η₀ α : ℝ) {B' : ℕ} (ξs : ℕ → Fin B' → Ω) (d : ℕ) :
    innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs (d + 1) =
      innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d -
        α * innerMiniBatchGrad lam beta ell c fStarDeriv x ζ
          (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) (ξs d) := by
  simp [innerSgdIterate]

variable [MeasurableSpace Ω]

/-- Product probability measure on `B'` i.i.d. inner samples `Fin B' → Ω`. -/
def innerBatchMeasure (ν : Measure Ω) (B' : ℕ) : Measure (Fin B' → Ω) :=
  Measure.pi (fun _ : Fin B' ↦ ν)

/-- Definitional unfolding of `innerBatchMeasure`. -/
theorem innerBatchMeasure_def (ν : Measure Ω) (B' : ℕ) :
    innerBatchMeasure ν B' = Measure.pi (fun _ : Fin B' ↦ ν) := by rfl

/-- `innerBatchMeasure ν B'` is a probability measure whenever `ν` is a probability measure. -/
instance instIsProbabilityMeasure_innerBatchMeasure (ν : Measure Ω) [IsProbabilityMeasure ν]
    (B' : ℕ) : IsProbabilityMeasure (innerBatchMeasure ν B') := by
  rw [innerBatchMeasure_def]
  infer_instance

/-- Infinite product probability measure on sequences of inner mini-batches `ℕ → Fin B' → Ω`. -/
def innerTrajMeasure (ν : Measure Ω) (B' : ℕ) : Measure (ℕ → Fin B' → Ω) :=
  Measure.infinitePi (fun _ : ℕ ↦ innerBatchMeasure ν B')

/-- Definitional unfolding of `innerTrajMeasure`. -/
theorem innerTrajMeasure_def (ν : Measure Ω) (B' : ℕ) :
    innerTrajMeasure ν B' = Measure.infinitePi (fun _ : ℕ ↦ innerBatchMeasure ν B') := by rfl

/-- `innerTrajMeasure ν B'` is a probability measure whenever `ν` is a probability measure. -/
instance instIsProbabilityMeasure_innerTrajMeasure (ν : Measure Ω) [IsProbabilityMeasure ν]
    (B' : ℕ) : IsProbabilityMeasure (innerTrajMeasure ν B') := by
  rw [innerTrajMeasure_def]
  infer_instance

end InnerTraj

section InnerConvergence

variable {E Ω : Type*} [MeasurableSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {P ν : Measure Ω} {lam beta G L M sigma delta : ℝ} {ell : E → Ω → ℝ}
  {gradEll : E → Ω → E} {c : Ω → Ω → ℝ} {fStar fStarDeriv : ℝ → ℝ}

private lemma measurable_fStarDeriv_inner
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) :
    Measurable fStarDeriv := by
  have hf := (hasSmoothMonotoneConj_iff.1 (assumption1_iff.1 hA1).2.2.2.1)
  exact (LipschitzWith.of_dist_le_mul (K := ⟨M, hf.1.le⟩) fun u v ↦ by
    rw [Real.dist_eq]
    exact hf.2.2.2.1 u v).continuous.measurable

private lemma measurable_innerMiniBatchGrad_uncurry
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {x : E} {ζ : Ω} (hell : Measurable (ell x)) (hc : Measurable (c ζ)) (B' : ℕ) :
    Measurable (fun p : ℝ × (Fin B' → Ω) ↦
      innerMiniBatchGrad lam beta ell c fStarDeriv x ζ p.1 p.2) := by
  have hfm := measurable_fStarDeriv_inner hA1
  simp_rw [innerMiniBatchGrad_def]
  refine measurable_const.sub
    (measurable_const.mul (Finset.measurable_sum Finset.univ fun i _ ↦ ?_))
  have h1 : Measurable (fun p : ℝ × (Fin B' → Ω) ↦ ell x (p.2 i)) :=
    hell.comp ((measurable_pi_apply i).comp measurable_snd)
  have h2 : Measurable (fun p : ℝ × (Fin B' → Ω) ↦ lam * c ζ (p.2 i)) :=
    (hc.comp ((measurable_pi_apply i).comp measurable_snd)).const_mul lam
  exact hfm.comp (((h1.sub h2).sub measurable_fst).div_const (lam * beta))

private lemma innerSgdIterate_prefix_measurable
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {x : E} {ζ : Ω} (hell : Measurable (ell x)) (hc : Measurable (c ζ))
    (η₀ α : ℝ) (B' d : ℕ) :
    ∃ F : (Fin d → Fin B' → Ω) → ℝ, Measurable F ∧ ∀ ξs : ℕ → Fin B' → Ω,
      innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d = F (fun i : Fin d ↦ ξs i.1) := by
  have hmb := measurable_innerMiniBatchGrad_uncurry hA1 hell hc B'
  induction d with
  | zero => exact ⟨fun _ ↦ η₀, measurable_const, fun _ ↦ rfl⟩
  | succ d ih =>
    obtain ⟨F, hmF, hF⟩ := ih
    have hm_prev : Measurable (fun w : Fin (d + 1) → Fin B' → Ω ↦
        F (fun i : Fin d ↦ w i.castSucc)) :=
      hmF.comp (Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc)
    refine ⟨fun w ↦ F (fun i : Fin d ↦ w i.castSucc) -
      α * innerMiniBatchGrad lam beta ell c fStarDeriv x ζ
        (F (fun i : Fin d ↦ w i.castSucc)) (w (Fin.last d)),
      hm_prev.sub (measurable_const.mul (hmb.comp (hm_prev.prodMk (measurable_pi_apply _)))),
      fun ξs ↦ ?_⟩
    rw [innerSgdIterate_succ, hF ξs]
    rfl

private lemma measurable_innerSgdIterate
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {x : E} {ζ : Ω} (hell : Measurable (ell x)) (hc : Measurable (c ζ))
    (η₀ α : ℝ) (B' d : ℕ) :
    Measurable (fun ξs : ℕ → Fin B' → Ω ↦
      innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) := by
  obtain ⟨F, hmF, hF⟩ := innerSgdIterate_prefix_measurable hA1 hell hc η₀ α B' d
  rw [show (fun ξs : ℕ → Fin B' → Ω ↦
      innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) =
      fun ξs ↦ F (fun i : Fin d ↦ ξs i.1) from funext hF]
  exact hmF.comp (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)

private lemma abs_innerMiniBatchGrad_le
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (x : E) (ζ : Ω) (η : ℝ) {B' : ℕ} (ξs : Fin B' → Ω) :
    |innerMiniBatchGrad lam beta ell c fStarDeriv x ζ η ξs| ≤
      |innerMiniBatchGrad lam beta ell c fStarDeriv x ζ 0 ξs| +
        M * (lam * beta)⁻¹ * |η| := by
  obtain ⟨hl, hb, _, hf, _⟩ := assumption1_iff.1 hA1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1
  have hp := mul_pos hl hb
  have hdiff : |innerMiniBatchGrad lam beta ell c fStarDeriv x ζ η ξs -
      innerMiniBatchGrad lam beta ell c fStarDeriv x ζ 0 ξs| ≤
      M * (lam * beta)⁻¹ * |η| := by
    rw [innerMiniBatchGrad_def, innerMiniBatchGrad_def]
    have hsub : (1 - (B' : ℝ)⁻¹ * ∑ i : Fin B',
          fStarDeriv ((ell x (ξs i) - lam * c ζ (ξs i) - η) / (lam * beta))) -
        (1 - (B' : ℝ)⁻¹ * ∑ i : Fin B',
          fStarDeriv ((ell x (ξs i) - lam * c ζ (ξs i) - 0) / (lam * beta))) =
        (B' : ℝ)⁻¹ * ∑ i : Fin B',
          (fStarDeriv ((ell x (ξs i) - lam * c ζ (ξs i) - 0) / (lam * beta)) -
           fStarDeriv ((ell x (ξs i) - lam * c ζ (ξs i) - η) / (lam * beta))) := by
      have h1 : (1 - (B' : ℝ)⁻¹ * ∑ i : Fin B',
            fStarDeriv ((ell x (ξs i) - lam * c ζ (ξs i) - η) / (lam * beta))) -
          (1 - (B' : ℝ)⁻¹ * ∑ i : Fin B',
            fStarDeriv ((ell x (ξs i) - lam * c ζ (ξs i) - 0) / (lam * beta))) =
          (B' : ℝ)⁻¹ * (∑ i : Fin B',
            fStarDeriv ((ell x (ξs i) - lam * c ζ (ξs i) - 0) / (lam * beta)) -
          ∑ i : Fin B',
            fStarDeriv ((ell x (ξs i) - lam * c ζ (ξs i) - η) / (lam * beta))) := by ring
      rw [h1, ← Finset.sum_sub_distrib]
    rw [hsub, abs_mul, abs_of_nonneg (inv_nonneg.2 (Nat.cast_nonneg B'))]
    rcases Nat.eq_zero_or_pos B' with rfl | hB'
    · simp only [Nat.cast_zero, inv_zero, zero_mul]
      exact mul_nonneg (by positivity) (abs_nonneg η)
    · refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)).trans ?_
      have hsum_le : ∑ i : Fin B',
          |fStarDeriv ((ell x (ξs i) - lam * c ζ (ξs i) - 0) / (lam * beta)) -
            fStarDeriv ((ell x (ξs i) - lam * c ζ (ξs i) - η) / (lam * beta))| ≤
          ∑ _ : Fin B', M * (lam * beta)⁻¹ * |η| := by
        refine Finset.sum_le_sum fun i _ ↦ ?_
        simpa only [zero_sub, abs_neg] using
          abs_fStarDeriv_sub_eta_le hp hf (ell x (ξs i) - lam * c ζ (ξs i)) 0 η
      refine (mul_le_mul_of_nonneg_left hsum_le (by positivity)).trans ?_
      simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
      have hne : (B' : ℝ) ≠ 0 := Nat.cast_ne_zero.2 hB'.ne'
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  linarith [abs_sub_abs_le_abs_sub (innerMiniBatchGrad lam beta ell c fStarDeriv x ζ η ξs)
    (innerMiniBatchGrad lam beta ell c fStarDeriv x ζ 0 ξs)]

private lemma memLp_innerMiniBatchGrad_zero [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (x : E) (ζ : Ω) (B' : ℕ) :
    MemLp (fun ξs : Fin B' → Ω ↦ innerMiniBatchGrad lam beta ell c fStarDeriv x ζ 0 ξs) 2
      (innerBatchMeasure ν B') := by
  rw [innerBatchMeasure_def]
  rcases Nat.eq_zero_or_pos B' with rfl | hB'
  · simp [innerMiniBatchGrad_def]
  · have hms := memLp_innerGradSample hA1 hA2 x ζ 0
    have hsum := (memLp_finsetSum' Finset.univ fun i _ ↦
      hms.comp_measurePreserving (measurePreserving_eval (fun _ : Fin B' ↦ ν) i)).const_smul
        (B' : ℝ)⁻¹
    refine hsum.ae_eq (Eventually.of_forall fun ξs ↦ ?_)
    simp [innerMiniBatchGrad_eq_average _ _ _ _ _ _ _ _ hB', smul_eq_mul]

private lemma memLp_innerSgdIterate [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    {x : E} {ζ : Ω} (hell : Measurable (ell x)) (hc : Measurable (c ζ))
    (η₀ α : ℝ) (B' d : ℕ) :
    MemLp (fun ξs : ℕ → Fin B' → Ω ↦
      innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) 2 (innerTrajMeasure ν B') := by
  obtain ⟨hl, hb, _, hf, _⟩ := assumption1_iff.1 hA1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1
  induction d with
  | zero => exact memLp_const η₀
  | succ d ih =>
    have h0 : MemLp (fun ξs : ℕ → Fin B' → Ω ↦
        innerMiniBatchGrad lam beta ell c fStarDeriv x ζ 0 (ξs d)) 2 (innerTrajMeasure ν B') :=
      (memLp_innerMiniBatchGrad_zero hA1 hA2 x ζ B').comp_measurePreserving
        (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ innerBatchMeasure ν B') d)
    have hdom : MemLp (fun ξs : ℕ → Fin B' → Ω ↦
        |innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d| +
          |α| * (|innerMiniBatchGrad lam beta ell c fStarDeriv x ζ 0 (ξs d)| +
            M * (lam * beta)⁻¹ *
              |innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d|)) 2
        (innerTrajMeasure ν B') :=
      ih.norm.add ((h0.norm.add (ih.norm.const_mul _)).const_mul |α|)
    refine hdom.mono' (measurable_innerSgdIterate hA1 hell hc η₀ α B' (d + 1)).aestronglyMeasurable
      (Eventually.of_forall fun ξs ↦ ?_)
    rw [innerSgdIterate_succ, Real.norm_eq_abs]
    have hstep := mul_le_mul_of_nonneg_left
      (abs_innerMiniBatchGrad_le hA1 x ζ
        (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) (ξs d))
      (abs_nonneg α)
    rw [← abs_mul] at hstep
    exact (abs_sub _ _).trans (add_le_add_right hstep _)

private lemma memLp_innerMiniBatchGrad_iterate [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    {x : E} {ζ : Ω} (hell : Measurable (ell x)) (hc : Measurable (c ζ))
    (η₀ α : ℝ) (B' d : ℕ) :
    MemLp (fun ξs : ℕ → Fin B' → Ω ↦
      innerMiniBatchGrad lam beta ell c fStarDeriv x ζ
        (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) (ξs d)) 2
      (innerTrajMeasure ν B') := by
  obtain ⟨hl, hb, _, hf, _⟩ := assumption1_iff.1 hA1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1
  have h0 : MemLp (fun ξs : ℕ → Fin B' → Ω ↦
      innerMiniBatchGrad lam beta ell c fStarDeriv x ζ 0 (ξs d)) 2 (innerTrajMeasure ν B') :=
    (memLp_innerMiniBatchGrad_zero hA1 hA2 x ζ B').comp_measurePreserving
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ innerBatchMeasure ν B') d)
  have hη := memLp_innerSgdIterate hA1 hA2 hell hc η₀ α B' d
  have hmb := measurable_innerMiniBatchGrad_uncurry hA1 hell hc B'
  refine (h0.norm.add (hη.norm.const_mul (M * (lam * beta)⁻¹))).mono'
    (hmb.comp ((measurable_innerSgdIterate hA1 hell hc η₀ α B' d).prodMk
      (measurable_pi_apply d))).aestronglyMeasurable
    (Eventually.of_forall fun ξs ↦ ?_)
  rw [Real.norm_eq_abs]
  exact abs_innerMiniBatchGrad_le hA1 x ζ _ (ξs d)

private lemma memLp_innerGradExact_iterate [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    {x : E} {ζ : Ω} (hell : Measurable (ell x)) (hc : Measurable (c ζ))
    (η₀ α : ℝ) (B' d : ℕ) :
    MemLp (fun ξs : ℕ → Fin B' → Ω ↦
      innerGradExact ν lam beta ell c fStarDeriv x ζ
        (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d)) 2
      (innerTrajMeasure ν B') := by
  obtain ⟨hl, hb, _, hf, _⟩ := assumption1_iff.1 hA1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1
  have hlip := hasLipschitzGrad_dualInnerObj (P := P) hA1 ζ x
  have hη := memLp_innerSgdIterate hA1 hA2 hell hc η₀ α B' d
  let g0 := |innerGradExact ν lam beta ell c fStarDeriv x ζ 0|
  refine ((memLp_const g0).add (hη.norm.const_mul (M * (lam * beta)⁻¹))).mono'
    ((hlip.continuous_grad.measurable.comp
      (measurable_innerSgdIterate hA1 hell hc η₀ α B' d)).aestronglyMeasurable)
    (Eventually.of_forall fun ξs ↦ ?_)
  dsimp only [Pi.add_apply, Real.norm_eq_abs]
  have h1 := hlip.lipschitz (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) 0
  rw [sub_zero, Real.norm_eq_abs, Real.norm_eq_abs] at h1
  linarith [abs_sub_abs_le_abs_sub
    (innerGradExact ν lam beta ell c fStarDeriv x ζ
      (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d))
    (innerGradExact ν lam beta ell c fStarDeriv x ζ 0)]

private lemma integrable_dualInnerObj_iterate [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    {x : E} {ζ : Ω} (hell : Measurable (ell x)) (hc : Measurable (c ζ))
    (η₀ α : ℝ) (B' d : ℕ) :
    Integrable (fun ξs : ℕ → Fin B' → Ω ↦
      dualInnerObj ν lam beta ell c fStar ζ x
        (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d))
      (innerTrajMeasure ν B') := by
  obtain ⟨hl, hb, _, hf, _⟩ := assumption1_iff.1 hA1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1
  have hsm := hasLipschitzGrad_dualInnerObj (P := P) hA1 ζ x
  have hη := memLp_innerSgdIterate hA1 hA2 hell hc η₀ α B' d
  let L0 := |dualInnerObj ν lam beta ell c fStar ζ x 0|
  let g0 := |innerGradExact ν lam beta ell c fStarDeriv x ζ 0|
  let K' := M * (lam * beta)⁻¹
  refine (((integrable_const L0).add ((hη.integrable one_le_two).norm.const_mul g0)).add
    (hη.integrable_sq.const_mul (K' / 2))).mono'
    ((hsm.continuous.measurable.comp
      (measurable_innerSgdIterate hA1 hell hc η₀ α B' d)).aestronglyMeasurable)
    (Eventually.of_forall fun ξs ↦ ?_)
  rw [Real.norm_eq_abs]
  set η := innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d
  have hquad := hsm.abs_sub_sub_inner_le 0 η
  rw [sub_zero] at hquad
  have habs := abs_sub_abs_le_abs_sub (dualInnerObj ν lam beta ell c fStar ζ x η)
    (dualInnerObj ν lam beta ell c fStar ζ x 0)
  have hsub : |dualInnerObj ν lam beta ell c fStar ζ x η -
      dualInnerObj ν lam beta ell c fStar ζ x 0| ≤ g0 * |η| + K' / 2 * |η| ^ 2 := by
    have htri := abs_add_le
      (dualInnerObj ν lam beta ell c fStar ζ x η - dualInnerObj ν lam beta ell c fStar ζ x 0 -
        ⟪innerGradExact ν lam beta ell c fStarDeriv x ζ 0, η⟫)
      ⟪innerGradExact ν lam beta ell c fStarDeriv x ζ 0, η⟫
    simp only [sub_add_cancel] at htri
    rw [real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real] at htri hquad
    rw [Real.norm_eq_abs] at hquad
    rw [abs_mul] at htri
    dsimp only [g0, K']
    linarith
  rw [sq_abs] at hsub
  simp only [Pi.add_apply, Real.norm_eq_abs]
  dsimp only [L0, g0, K', η] at habs hsub ⊢
  linarith

private lemma innerSgd_cond_identities [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    {x : E} {ζ : Ω} (hell : Measurable (ell x)) (hc : Measurable (c ζ))
    (η₀ α : ℝ) {B' : ℕ} (hB' : 0 < B') (d : ℕ) :
    let μ := innerTrajMeasure ν B'
    let ηd := fun ξs : ℕ → Fin B' → Ω ↦
      innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d
    let vd := fun ξs : ℕ → Fin B' → Ω ↦
      innerMiniBatchGrad lam beta ell c fStarDeriv x ζ (ηd ξs) (ξs d)
    let gd := fun ξs : ℕ → Fin B' → Ω ↦
      innerGradExact ν lam beta ell c fStarDeriv x ζ (ηd ξs)
    ∫ ξs, gd ξs * vd ξs ∂μ = ∫ ξs, gd ξs ^ 2 ∂μ ∧
      ∫ ξs, vd ξs ^ 2 ∂μ ≤
        2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2) / B' +
          ∫ ξs, gd ξs ^ 2 ∂μ := by
  intro μ ηd vd gd
  obtain ⟨F, hmF, hF⟩ := innerSgdIterate_prefix_measurable hA1 hell hc η₀ α B' d
  let μb := innerBatchMeasure ν B'
  let μfin : Measure (Fin (d + 1) → Fin B' → Ω) := Measure.pi (fun _ : Fin (d + 1) ↦ μb)
  have hmp_restr : MeasurePreserving
      (fun ξs : ℕ → Fin B' → Ω ↦ fun j : Fin (d + 1) ↦ ξs j.1) μ μfin := by
    rw [show μ = innerTrajMeasure ν B' from rfl, innerTrajMeasure_def]
    refine ⟨Measurable.of_eval fun j ↦ measurable_pi_apply j.1, ?_⟩
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply (Measurable.of_eval fun j ↦ measurable_pi_apply j.1)
      (MeasurableSet.univ_pi hs)]
    have hpre : (fun ξs : ℕ → Fin B' → Ω ↦ fun j : Fin (d + 1) ↦ ξs j.1) ⁻¹'
        Set.univ.pi s =
        (((Finset.univ : Finset (Fin (d + 1))).image Fin.val : Set ℕ)).pi
          (fun n ↦ if h : n < d + 1 then s ⟨n, h⟩ else Set.univ) := by
      ext ξs
      simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      refine ⟨fun h n ⟨j, hj⟩ ↦ ?_, fun h j ↦ ?_⟩
      · subst hj
        rw [dite_eq_left j.2]
        exact h j
      · have hj' := h j.1 ⟨j, rfl⟩
        rwa [dite_eq_left j.2] at hj'
    rw [hpre, Measure.infinitePi_pi _ fun n _ ↦ by
      split_ifs with h
      · exact hs ⟨n, h⟩
      · exact MeasurableSet.univ]
    rw [Finset.prod_image (fun a _ b _ hab ↦ Fin.ext hab)]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [dite_eq_left j.2]
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (d + 1) ↦ Fin B' → Ω) (Fin.last d)
  have hmp_split : MeasurePreserving e μfin (μb.prod (Measure.pi (fun _ : Fin d ↦ μb))) :=
    measurePreserving_piFinSuccAbove (fun _ : Fin (d + 1) ↦ μb) (Fin.last d)
  have hmp_tot : MeasurePreserving
      (fun ξs : ℕ → Fin B' → Ω ↦ e (fun j : Fin (d + 1) ↦ ξs j.1))
      μ (μb.prod (Measure.pi (fun _ : Fin d ↦ μb))) := hmp_split.comp hmp_restr
  have hsm_g : StronglyMeasurable (innerGradExact ν lam beta ell c fStarDeriv x ζ) :=
    (hasLipschitzGrad_dualInnerObj (P := P) hA1 ζ x).continuous_grad.stronglyMeasurable
  have hm_mb := measurable_innerMiniBatchGrad_uncurry hA1 hell hc B'
  let ψ1 (p : (Fin B' → Ω) × (Fin d → Fin B' → Ω)) : ℝ :=
    innerGradExact ν lam beta ell c fStarDeriv x ζ (F p.2) *
      innerMiniBatchGrad lam beta ell c fStarDeriv x ζ (F p.2) p.1
  let ψ2 (p : (Fin B' → Ω) × (Fin d → Fin B' → Ω)) : ℝ :=
    innerMiniBatchGrad lam beta ell c fStarDeriv x ζ (F p.2) p.1 ^ 2
  let ψg (p : (Fin B' → Ω) × (Fin d → Fin B' → Ω)) : ℝ :=
    innerGradExact ν lam beta ell c fStarDeriv x ζ (F p.2) ^ 2
  have hm_ψ1 : Measurable ψ1 :=
    (hsm_g.measurable.comp (hmF.comp measurable_snd)).mul
      (hm_mb.comp ((hmF.comp measurable_snd).prodMk measurable_fst))
  have hm_ψ2 : Measurable ψ2 :=
    (hm_mb.comp ((hmF.comp measurable_snd).prodMk measurable_fst)).pow_const 2
  have hm_ψg : Measurable ψg :=
    (hsm_g.measurable.comp (hmF.comp measurable_snd)).pow_const 2
  have hcomp_eq : ∀ (ψ : (Fin B' → Ω) × (Fin d → Fin B' → Ω) → ℝ),
      (fun ξs : ℕ → Fin B' → Ω ↦ ψ (e (fun j : Fin (d + 1) ↦ ξs j.1))) =
        fun ξs ↦ ψ (ξs d, fun i : Fin d ↦ ξs i.1) := fun ψ ↦ funext fun ξs ↦ by
    have he1 : e (fun j : Fin (d + 1) ↦ ξs j.1) = (ξs d, fun i : Fin d ↦ ξs i.1) := by
      ext i <;> simp [e, MeasurableEquiv.piFinSuccAbove, Fin.init_def]
    rw [he1]
  have h1_int : Integrable (fun ξs ↦ gd ξs * vd ξs) μ :=
    (memLp_innerGradExact_iterate hA1 hA2 hell hc η₀ α B' d).integrable_mul
      (memLp_innerMiniBatchGrad_iterate hA1 hA2 hell hc η₀ α B' d)
  have h2_int : Integrable (fun ξs ↦ vd ξs ^ 2) μ :=
    (memLp_innerMiniBatchGrad_iterate hA1 hA2 hell hc η₀ α B' d).integrable_sq
  have hg_int : Integrable (fun ξs ↦ gd ξs ^ 2) μ :=
    (memLp_innerGradExact_iterate hA1 hA2 hell hc η₀ α B' d).integrable_sq
  have h1_eq : (fun ξs : ℕ → Fin B' → Ω ↦ gd ξs * vd ξs) =
      fun ξs ↦ ψ1 (e (fun j : Fin (d + 1) ↦ ξs j.1)) := by
    rw [hcomp_eq ψ1]
    ext ξs
    simp only [ψ1, gd, vd, ηd, hF]
  have h2_eq : (fun ξs : ℕ → Fin B' → Ω ↦ vd ξs ^ 2) =
      fun ξs ↦ ψ2 (e (fun j : Fin (d + 1) ↦ ξs j.1)) := by
    rw [hcomp_eq ψ2]
    ext ξs
    simp only [ψ2, vd, ηd, hF]
  have hg_eq : (fun ξs : ℕ → Fin B' → Ω ↦ gd ξs ^ 2) =
      fun ξs ↦ ψg (e (fun j : Fin (d + 1) ↦ ξs j.1)) := by
    rw [hcomp_eq ψg]
    ext ξs
    simp only [ψg, gd, ηd, hF]
  have hψ1_int : Integrable ψ1 (μb.prod (Measure.pi (fun _ : Fin d ↦ μb))) := by
    rw [← hmp_tot.map_eq]
    refine (integrable_map_measure hm_ψ1.aestronglyMeasurable
      hmp_tot.measurable.aemeasurable).mpr ?_
    change Integrable (fun ξs ↦ ψ1 (e fun j ↦ ξs j.1)) μ
    rwa [← h1_eq]
  have hψ2_int : Integrable ψ2 (μb.prod (Measure.pi (fun _ : Fin d ↦ μb))) := by
    rw [← hmp_tot.map_eq]
    refine (integrable_map_measure hm_ψ2.aestronglyMeasurable
      hmp_tot.measurable.aemeasurable).mpr ?_
    change Integrable (fun ξs ↦ ψ2 (e fun j ↦ ξs j.1)) μ
    rwa [← h2_eq]
  have hψg_int : Integrable ψg (μb.prod (Measure.pi (fun _ : Fin d ↦ μb))) := by
    rw [← hmp_tot.map_eq]
    refine (integrable_map_measure hm_ψg.aestronglyMeasurable
      hmp_tot.measurable.aemeasurable).mpr ?_
    change Integrable (fun ξs ↦ ψg (e fun j ↦ ξs j.1)) μ
    rwa [← hg_eq]
  have hψg_snd : Integrable
      (fun w : Fin d → Fin B' → Ω ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (F w) ^ 2)
      (Measure.pi (fun _ : Fin d ↦ μb)) := by
    simpa [ψg] using hψg_int.integral_prod_right
  have hint_eq : ∀ ψ : (Fin B' → Ω) × (Fin d → Fin B' → Ω) → ℝ, Measurable ψ →
      (∫ ξs, ψ (e (fun j : Fin (d + 1) ↦ ξs j.1)) ∂μ) =
        ∫ y, ψ y ∂(μb.prod (Measure.pi (fun _ : Fin d ↦ μb))) := fun ψ hmψ ↦ by
    rw [← hmp_tot.map_eq, integral_map hmp_tot.measurable.aemeasurable
      hmψ.aestronglyMeasurable]
  have heq1 : ∫ ξs, gd ξs * vd ξs ∂μ = ∫ ξs, gd ξs ^ 2 ∂μ := by
    rw [h1_eq, hg_eq, hint_eq ψ1 hm_ψ1, hint_eq ψg hm_ψg,
      integral_prod_symm _ hψ1_int, integral_prod_symm _ hψg_int]
    refine integral_congr_ae (Eventually.of_forall fun w ↦ ?_)
    dsimp only [ψ1, μb]
    rw [innerBatchMeasure_def, integral_const_mul,
      innerMiniBatchGrad_unbiased hA1 x ζ (F w) hB', ← sq]
    simp [ψg, probReal_univ]
  let R2 := 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)
  have hle2 : ∫ ξs, vd ξs ^ 2 ∂μ ≤ R2 / B' + ∫ ξs, gd ξs ^ 2 ∂μ := by
    rw [h2_eq, hg_eq, hint_eq ψ2 hm_ψ2, hint_eq ψg hm_ψg,
      integral_prod_symm _ hψ2_int, integral_prod_symm _ hψg_int]
    have hpt : ∀ w : Fin d → Fin B' → Ω,
        (∫ b : Fin B' → Ω, ψ2 (b, w) ∂μb) ≤
          ((fun _ ↦ R2 / B') +
            (fun w ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (F w) ^ 2) :
              (Fin d → Fin B' → Ω) → ℝ) w := fun w ↦ by
      dsimp only [Pi.add_apply, ψ2, μb, R2]
      exact innerMiniBatchGrad_second_moment_le hA1 hA2 x ζ (F w) hB'
    have hmon := integral_mono (hψ2_int.integral_prod_right)
      ((integrable_const (R2 / B')).add hψg_snd) hpt
    dsimp only [Pi.add_apply] at hmon
    rw [integral_add (integrable_const _) hψg_snd, integral_const, probReal_univ, one_smul] at hmon
    simpa [ψg] using hmon
  exact ⟨heq1, hle2⟩

/-- One-step expected smooth descent for inner mini-batch SGD on the `K'`-smooth inner dual
objective `dualInnerObj`. -/
theorem innerSgd_step_descent_le [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    {x : E} {ζ : Ω} (hell : Measurable (ell x)) (hc : Measurable (c ζ))
    (η₀ α : ℝ) {B' : ℕ} (hB' : 0 < B') (d : ℕ) :
    let μ := innerTrajMeasure ν B'
    let K' := M * (lam * beta)⁻¹
    let R2 := 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)
    let η (k : ℕ) (ξs : ℕ → Fin B' → Ω) :=
      innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs k
    ∫ ξs, dualInnerObj ν lam beta ell c fStar ζ x (η (d + 1) ξs) ∂μ ≤
      (∫ ξs, dualInnerObj ν lam beta ell c fStar ζ x (η d ξs) ∂μ) -
        α * (1 - K' * α / 2) *
          (∫ ξs, innerGradExact ν lam beta ell c fStarDeriv x ζ (η d ξs) ^ 2 ∂μ) +
        K' * α ^ 2 * R2 / (2 * B') := by
  intro μ K' R2 η
  have hsm := hasLipschitzGrad_dualInnerObj (P := P) hA1 ζ x
  obtain ⟨_, hb, _, hf, _⟩ := assumption1_iff.1 hA1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1
  have hK' : 0 ≤ K' := by positivity
  let gd := fun ξs : ℕ → Fin B' → Ω ↦
    innerGradExact ν lam beta ell c fStarDeriv x ζ (η d ξs)
  let vd := fun ξs : ℕ → Fin B' → Ω ↦
    innerMiniBatchGrad lam beta ell c fStarDeriv x ζ (η d ξs) (ξs d)
  have hL0 : Integrable (fun ξs ↦ dualInnerObj ν lam beta ell c fStar ζ x (η d ξs)) μ :=
    integrable_dualInnerObj_iterate hA1 hA2 hell hc η₀ α B' d
  have hL1 : Integrable (fun ξs ↦ dualInnerObj ν lam beta ell c fStar ζ x (η (d + 1) ξs)) μ :=
    integrable_dualInnerObj_iterate hA1 hA2 hell hc η₀ α B' (d + 1)
  have hg_sq : Integrable (fun ξs ↦ gd ξs ^ 2) μ :=
    (memLp_innerGradExact_iterate hA1 hA2 hell hc η₀ α B' d).integrable_sq
  have hv_sq : Integrable (fun ξs ↦ vd ξs ^ 2) μ :=
    (memLp_innerMiniBatchGrad_iterate hA1 hA2 hell hc η₀ α B' d).integrable_sq
  have hgv : Integrable (fun ξs ↦ gd ξs * vd ξs) μ :=
    (memLp_innerGradExact_iterate hA1 hA2 hell hc η₀ α B' d).integrable_mul
      (memLp_innerMiniBatchGrad_iterate hA1 hA2 hell hc η₀ α B' d)
  have hgv' : Integrable (fun ξs ↦ α * (gd ξs * vd ξs)) μ := hgv.const_mul α
  have hv_sq' : Integrable (fun ξs ↦ K' / 2 * α ^ 2 * vd ξs ^ 2) μ :=
    hv_sq.const_mul (K' / 2 * α ^ 2)
  have hpt : ∀ ξs : ℕ → Fin B' → Ω,
      dualInnerObj ν lam beta ell c fStar ζ x (η (d + 1) ξs) ≤
        dualInnerObj ν lam beta ell c fStar ζ x (η d ξs) -
          α * (gd ξs * vd ξs) + K' / 2 * α ^ 2 * vd ξs ^ 2 := fun ξs ↦ by
    have hstep := inexact_descent_step_le hsm α (η d ξs) (vd ξs)
    rw [smul_eq_mul, real_inner_eq_re_inner, RCLike.inner_apply, conj_trivial, RCLike.re_to_real,
      Real.norm_eq_abs, sq_abs, mul_comm (vd ξs)] at hstep
    simpa [η, innerSgdIterate_succ, K', gd, vd] using hstep
  have hsub_int : Integrable (fun ξs ↦
      dualInnerObj ν lam beta ell c fStar ζ x (η d ξs) - α * (gd ξs * vd ξs)) μ :=
    hL0.sub hgv'
  have hint := integral_mono hL1 (hsub_int.add hv_sq') hpt
  dsimp only [Pi.add_apply] at hint
  rw [integral_add hsub_int hv_sq', integral_sub hL0 hgv',
    integral_const_mul, integral_const_mul] at hint
  dsimp only [gd, vd, η, μ] at hint
  obtain ⟨heq1, hle2⟩ := innerSgd_cond_identities hA1 hA2 hell hc η₀ α hB' d
  dsimp only at heq1 hle2
  have hquad_mul := mul_le_mul_of_nonneg_left hle2 (by positivity : 0 ≤ K' / 2 * α ^ 2)
  dsimp only [R2, gd, η, μ] at hint ⊢
  calc ∫ ξs, dualInnerObj ν lam beta ell c fStar ζ x
          (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs (d + 1))
          ∂innerTrajMeasure ν B'
      ≤ (∫ ξs, dualInnerObj ν lam beta ell c fStar ζ x
            (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d)
            ∂innerTrajMeasure ν B') -
          α * (∫ ξs, innerGradExact ν lam beta ell c fStarDeriv x ζ
            (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) *
            innerMiniBatchGrad lam beta ell c fStarDeriv x ζ
              (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) (ξs d)
            ∂innerTrajMeasure ν B') +
          K' / 2 * α ^ 2 * (∫ ξs, innerMiniBatchGrad lam beta ell c fStarDeriv x ζ
            (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) (ξs d) ^ 2
            ∂innerTrajMeasure ν B') := hint
    _ ≤ (∫ ξs, dualInnerObj ν lam beta ell c fStar ζ x
            (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d)
            ∂innerTrajMeasure ν B') -
          α * (∫ ξs, innerGradExact ν lam beta ell c fStarDeriv x ζ
            (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) ^ 2
            ∂innerTrajMeasure ν B') +
          K' / 2 * α ^ 2 *
            (2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2) / B' +
              ∫ ξs, innerGradExact ν lam beta ell c fStarDeriv x ζ
                (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) ^ 2
                ∂innerTrajMeasure ν B') := by
        rw [heq1]
        exact add_le_add_right hquad_mul _
    _ = (∫ ξs, dualInnerObj ν lam beta ell c fStar ζ x
            (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d)
            ∂innerTrajMeasure ν B') -
          α * (1 - K' * α / 2) *
            (∫ ξs, innerGradExact ν lam beta ell c fStarDeriv x ζ
              (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) ^ 2
              ∂innerTrajMeasure ν B') +
          K' * α ^ 2 *
            (2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)) /
            (2 * B') := by
        ring

/-- Telescoping average squared inner gradient norm over `D` steps (`1 ≤ D`) of inner mini-batch
SGD whenever `0 < α` and `α ≤ K'⁻¹`. -/
theorem innerSgd_avg_grad_sq_le [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    {x : E} {ζ : Ω} (hell : Measurable (ell x)) (hc : Measurable (c ζ))
    (η₀ α : ℝ) (hα0 : 0 < α)
    (hαK : α ≤ (M * (lam * beta)⁻¹)⁻¹) {B' : ℕ} (hB' : 0 < B') {D : ℕ} (hD : 1 ≤ D)
    {deltaHat : ℝ}
    (hΔ : dualInnerObj ν lam beta ell c fStar ζ x η₀ -
      dualPsi ν lam beta ell c fStar ζ x ≤ deltaHat) :
    let μ := innerTrajMeasure ν B'
    let K' := M * (lam * beta)⁻¹
    let R2 := 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)
    (D : ℝ)⁻¹ * ∑ d ∈ Finset.range D,
        ∫ ξs, innerGradExact ν lam beta ell c fStarDeriv x ζ
          (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) ^ 2 ∂μ ≤
      2 * deltaHat / (α * D) + K' * α * R2 / B' := by
  intro μ K' R2
  obtain ⟨hl, hb, _, hf, _, _, _, hex, _⟩ := assumption1_iff.1 hA1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1
  have hK_pos : 0 < K' := by positivity
  have hhalf : (1 : ℝ) / 2 ≤ 1 - K' * α / 2 := by
    have hmul : K' * α ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hαK hK_pos.le
      rwa [mul_inv_cancel₀ hK_pos.ne'] at h1
    linarith
  let L_exp (d : ℕ) : ℝ :=
    ∫ ξs, dualInnerObj ν lam beta ell c fStar ζ x
      (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) ∂μ
  let G_exp (d : ℕ) : ℝ :=
    ∫ ξs, innerGradExact ν lam beta ell c fStarDeriv x ζ
      (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) ^ 2 ∂μ
  have hG_nn : ∀ d, 0 ≤ G_exp d := fun d ↦ integral_nonneg fun _ ↦ sq_nonneg _
  have hstep : ∀ d, α / 2 * G_exp d ≤
      (L_exp d - L_exp (d + 1)) + K' * α ^ 2 * R2 / (2 * B') := fun d ↦ by
    have hd := innerSgd_step_descent_le (P := P) hA1 hA2 hell hc η₀ α hB' d
    have h1 : α / 2 * G_exp d ≤ α * (1 - K' * α / 2) * G_exp d :=
      calc α / 2 * G_exp d = α * (1 / 2) * G_exp d := by ring
        _ ≤ α * (1 - K' * α / 2) * G_exp d :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hhalf hα0.le) (hG_nn d)
    dsimp only [L_exp, G_exp] at hd ⊢
    linarith
  have hsum : α / 2 * ∑ d ∈ Finset.range D, G_exp d ≤
      (L_exp 0 - L_exp D) + (D : ℝ) * (K' * α ^ 2 * R2 / (2 * B')) := by
    rw [Finset.mul_sum]
    calc ∑ d ∈ Finset.range D, α / 2 * G_exp d
        ≤ ∑ d ∈ Finset.range D,
            ((L_exp d - L_exp (d + 1)) + K' * α ^ 2 * R2 / (2 * B')) :=
          Finset.sum_le_sum fun d _ ↦ hstep d
      _ = (L_exp 0 - L_exp D) + (D : ℝ) * (K' * α ^ 2 * R2 / (2 * B')) := by
          rw [Finset.sum_add_distrib, Finset.sum_range_sub' L_exp D, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
  obtain ⟨ηStar, hmin⟩ := hex x ζ
  have hL0 : L_exp 0 = dualInnerObj ν lam beta ell c fStar ζ x η₀ := by
    simp [L_exp, probReal_univ]
  have hLD : dualPsi ν lam beta ell c fStar ζ x ≤ L_exp D := by
    rw [dualPsi_eq_of_isMinOn hmin]
    have hintD := integrable_dualInnerObj_iterate hA1 hA2 hell hc η₀ α B' D
    simpa [L_exp, probReal_univ] using
      integral_mono (integrable_const _) hintD fun ξs ↦ hmin (mem_univ _)
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.2 (by omega)
  have hmul_div : (2 / (α * D)) * (α / 2 * ∑ d ∈ Finset.range D, G_exp d) ≤
      (2 / (α * D)) * (deltaHat + (D : ℝ) * (K' * α ^ 2 * R2 / (2 * B'))) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hlhs_eq : (2 / (α * D)) * (α / 2 * ∑ d ∈ Finset.range D, G_exp d) =
      (D : ℝ)⁻¹ * ∑ d ∈ Finset.range D, G_exp d := by
    have hαne : α ≠ 0 := hα0.ne'
    have hDne : (D : ℝ) ≠ 0 := hD_pos.ne'
    field_simp
  have hrhs_eq : (2 / (α * D)) * (deltaHat + (D : ℝ) * (K' * α ^ 2 * R2 / (2 * B'))) =
      2 * deltaHat / (α * D) + K' * α * R2 / B' := by
    have hαne : α ≠ 0 := hα0.ne'
    have hDne : (D : ℝ) ≠ 0 := hD_pos.ne'
    have hBne : (B' : ℝ) ≠ 0 := (Nat.cast_pos.2 hB').ne'
    field_simp
  rw [hlhs_eq, hrhs_eq] at hmul_div
  exact hmul_div

private lemma inner_constants_pos
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) :
    0 < M * (lam * beta)⁻¹ ∧
      0 < 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2) := by
  obtain ⟨hl, hb, _, hf, _⟩ := assumption1_iff.1 hA1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1
  obtain ⟨hsig, hdel, _⟩ := assumption2_iff.1 hA2
  exact ⟨by positivity, by positivity⟩

/-- Repaired convergence guarantee of inner SGD with batch size `B' = 1` and step size
`α = min(K'⁻¹, epsTilde^2 / (2 * R_2 * K'))`, valid for all `epsTilde > 0` once
`D ≥ max (4 * deltaHat * K' / epsTilde^2) (8 * deltaHat * K' * R_2 / epsTilde^4)` and `1 ≤ D`. -/
theorem innerSgd_convergence_repaired [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    {x : E} {ζ : Ω} (hell : Measurable (ell x)) (hc : Measurable (c ζ))
    (η₀ : ℝ) {epsTilde deltaHat : ℝ} (heps : 0 < epsTilde)
    (hΔ : dualInnerObj ν lam beta ell c fStar ζ x η₀ -
      dualPsi ν lam beta ell c fStar ζ x ≤ deltaHat)
    {D : ℕ} (hD1 : 1 ≤ D)
    (hD_small : 4 * deltaHat * (M * (lam * beta)⁻¹) / epsTilde ^ 2 ≤ D)
    (hD_large : 8 * deltaHat * (M * (lam * beta)⁻¹) *
      (2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)) /
      epsTilde ^ 4 ≤ D) :
    let K' := M * (lam * beta)⁻¹
    let R2 := 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)
    let α := min K'⁻¹ (epsTilde ^ 2 / (2 * R2 * K'))
    (D : ℝ)⁻¹ * ∑ d ∈ Finset.range D,
        ∫ ξs, innerGradExact ν lam beta ell c fStarDeriv x ζ
          (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) ^ 2
          ∂innerTrajMeasure ν 1 ≤ epsTilde ^ 2 := by
  intro K' R2 α
  obtain ⟨hK_pos, hR2_pos⟩ := inner_constants_pos hA1 hA2
  have hα0 : 0 < α := lt_min (inv_pos.2 hK_pos) (by positivity)
  have hbase := innerSgd_avg_grad_sq_le (P := P) hA1 hA2 hell hc η₀ α hα0 (min_le_left _ _)
    zero_lt_one hD1 hΔ
  simp only [Nat.cast_one, div_one] at hbase
  have hterm2 : K' * α * R2 ≤ epsTilde ^ 2 / 2 := by
    have h1 : α ≤ epsTilde ^ 2 / (2 * R2 * K') := min_le_right _ _
    have h2 : K' * α * R2 ≤ K' * (epsTilde ^ 2 / (2 * R2 * K')) * R2 := by gcongr
    have hKne : K' ≠ 0 := hK_pos.ne'
    have hRne : R2 ≠ 0 := hR2_pos.ne'
    have heq : K' * (epsTilde ^ 2 / (2 * R2 * K')) * R2 = epsTilde ^ 2 / 2 := by field_simp
    rw [heq] at h2
    dsimp only [K', R2] at h2 ⊢
    exact h2
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.2 (by omega)
  have hterm1 : 2 * deltaHat / (α * D) ≤ epsTilde ^ 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rcases le_total K'⁻¹ (epsTilde ^ 2 / (2 * R2 * K')) with hmin | hmin
    · have hα_eq : α = K'⁻¹ := min_eq_left hmin
      rw [hα_eq]
      have h1 : 4 * deltaHat * K' ≤ (D : ℝ) * epsTilde ^ 2 :=
        (div_le_iff₀ (by positivity)).1 hD_small
      have hmul := mul_le_mul_of_nonneg_left h1 (inv_nonneg.2 hK_pos.le)
      have hKne : K' ≠ 0 := hK_pos.ne'
      have heq1 : K'⁻¹ * (4 * deltaHat * K') = 4 * deltaHat := by field_simp
      have heq2 : K'⁻¹ * ((D : ℝ) * epsTilde ^ 2) = 2 * (epsTilde ^ 2 / 2 * (K'⁻¹ * D)) := by ring
      linarith
    · have hα_eq : α = epsTilde ^ 2 / (2 * R2 * K') := min_eq_right hmin
      rw [hα_eq]
      have h1 : 8 * deltaHat * K' * R2 ≤ (D : ℝ) * epsTilde ^ 4 :=
        (div_le_iff₀ (by positivity)).1 hD_large
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 1 / (4 * R2 * K'))
      have hKne : K' ≠ 0 := hK_pos.ne'
      have hRne : R2 ≠ 0 := hR2_pos.ne'
      have heq1 : 1 / (4 * R2 * K') * (8 * deltaHat * K' * R2) = 2 * deltaHat := by field_simp; ring
      have heq2 : 1 / (4 * R2 * K') * ((D : ℝ) * epsTilde ^ 4) =
          epsTilde ^ 2 / 2 * (epsTilde ^ 2 / (2 * R2 * K') * D) := by field_simp; ring
      linarith
  linarith

/-- Inner SGD iteration complexity bound `D ≥ 8 * deltaHat * K' * R_2 / epsTilde^4` in the
small-tolerance regime `epsTilde^2 ≤ 2 * R_2` (in particular `epsTilde^2 ≤ R_2`). -/
theorem innerSgd_convergence_of_le_R2 [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    {x : E} {ζ : Ω} (hell : Measurable (ell x)) (hc : Measurable (c ζ))
    (η₀ : ℝ) {epsTilde deltaHat : ℝ} (heps : 0 < epsTilde)
    (heps_R2 : epsTilde ^ 2 ≤
      2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2))
    (hΔ : dualInnerObj ν lam beta ell c fStar ζ x η₀ -
      dualPsi ν lam beta ell c fStar ζ x ≤ deltaHat)
    {D : ℕ} (hD1 : 1 ≤ D)
    (hD : 8 * deltaHat * (M * (lam * beta)⁻¹) *
      (2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)) /
      epsTilde ^ 4 ≤ D) :
    let K' := M * (lam * beta)⁻¹
    let R2 := 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)
    let α := min K'⁻¹ (epsTilde ^ 2 / (2 * R2 * K'))
    (D : ℝ)⁻¹ * ∑ d ∈ Finset.range D,
        ∫ ξs, innerGradExact ν lam beta ell c fStarDeriv x ζ
          (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) ^ 2
          ∂innerTrajMeasure ν 1 ≤ epsTilde ^ 2 := by
  intro K' R2 α
  obtain ⟨hK_pos, hR2_pos⟩ := inner_constants_pos hA1 hA2
  have hΔ_nn : 0 ≤ deltaHat := by
    obtain ⟨ηStar, hmin⟩ := (assumption1_iff.1 hA1).2.2.2.2.2.2.2.1 x ζ
    rw [dualPsi_eq_of_isMinOn hmin] at hΔ
    have hle0 := hmin (mem_univ η₀)
    dsimp only [Set.mem_ofPred_eq] at hle0
    linarith
  have hpos3 : 0 ≤ 4 * deltaHat * K' * R2 := by positivity
  have hD_small : 4 * deltaHat * K' / epsTilde ^ 2 ≤ D := by
    have h1 : 4 * deltaHat * K' / epsTilde ^ 2 ≤ 8 * deltaHat * K' * R2 / epsTilde ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hsq : epsTilde ^ 4 = epsTilde ^ 2 * epsTilde ^ 2 := by ring
      have hc_nn : 0 ≤ 4 * deltaHat * K' := by positivity
      have hmul : (4 * deltaHat * K') * epsTilde ^ 2 ≤ (8 * deltaHat * K') * R2 := by
        nlinarith [heps_R2, hR2_pos.le]
      calc 4 * deltaHat * K' * epsTilde ^ 4
          = ((4 * deltaHat * K') * epsTilde ^ 2) * epsTilde ^ 2 := by rw [hsq]; ring
        _ ≤ ((8 * deltaHat * K') * R2) * epsTilde ^ 2 :=
            mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
        _ = 8 * deltaHat * K' * R2 * epsTilde ^ 2 := by ring
    exact h1.trans hD
  exact innerSgd_convergence_repaired hA1 hA2 hell hc η₀ heps hΔ hD1 hD_small hD

/-- Large-batch inner SGD guarantee: with batch size `B' ≥ G^(-2) * (ε / G)^(-2)` and constant step
size `α = min(K'⁻¹, (2 * K' * R_2 * G^2)⁻¹)`, inner SGD attains the `(ε / G)^2` stationarity
threshold in `O(ε^{-2})` inner iterations. -/
theorem innerSgd_large_batch [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    {x : E} {ζ : Ω} (hell : Measurable (ell x)) (hc : Measurable (c ζ))
    (η₀ : ℝ) {ε deltaHat : ℝ} (hε : 0 < ε)
    (hΔ : dualInnerObj ν lam beta ell c fStar ζ x η₀ -
      dualPsi ν lam beta ell c fStar ζ x ≤ deltaHat)
    {B' D : ℕ} (hB'_pos : 0 < B')
    (hB'_large : G ^ (-2 : ℤ) * (ε / G) ^ (-2 : ℤ) ≤ B')
    (hD1 : 1 ≤ D)
    (hD_small : 4 * deltaHat * (M * (lam * beta)⁻¹) * G ^ 2 / ε ^ 2 ≤ D)
    (hD_large : 8 * deltaHat * (M * (lam * beta)⁻¹) *
      (2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)) *
      G ^ 4 / ε ^ 2 ≤ D) :
    let K' := M * (lam * beta)⁻¹
    let R2 := 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)
    let α := min K'⁻¹ (2 * K' * R2 * G ^ 2)⁻¹
    (D : ℝ)⁻¹ * ∑ d ∈ Finset.range D,
        ∫ ξs, innerGradExact ν lam beta ell c fStarDeriv x ζ
          (innerSgdIterate lam beta ell c fStarDeriv x ζ η₀ α ξs d) ^ 2
          ∂innerTrajMeasure ν B' ≤ (ε / G) ^ 2 := by
  intro K' R2 α
  obtain ⟨hK_pos, hR2_pos⟩ := inner_constants_pos hA1 hA2
  have hG := (hasLipschitzSmoothLoss_iff.1 (assumption1_iff.1 hA1).2.2.1).1
  have hα0 : 0 < α := lt_min (inv_pos.2 hK_pos) (by positivity)
  have hbase := innerSgd_avg_grad_sq_le (P := P) hA1 hA2 hell hc η₀ α hα0 (min_le_left _ _)
    hB'_pos hD1 hΔ
  have hGne : G ≠ 0 := hG.ne'
  have hB'_inv : (B' : ℝ)⁻¹ ≤ ε ^ 2 := by
    have h1 : G ^ (-2 : ℤ) * (ε / G) ^ (-2 : ℤ) = (ε ^ 2)⁻¹ := by
      rw [show (-2 : ℤ) = -(2 : ℕ) by rfl, zpow_neg, zpow_natCast, zpow_neg, zpow_natCast,
        div_pow, inv_div]
      field_simp
    rw [h1] at hB'_large
    exact inv_le_of_inv_le₀ (by positivity) hB'_large
  have hterm2 : K' * α * R2 / B' ≤ (ε / G) ^ 2 / 2 := by
    have hα_le : α ≤ (2 * K' * R2 * G ^ 2)⁻¹ := min_le_right _ _
    have h1 : K' * α * R2 ≤ (2 * G ^ 2)⁻¹ := by
      have hm := mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right hα_le hR2_pos.le) hK_pos.le
      have hKne : K' ≠ 0 := hK_pos.ne'
      have hRne : R2 ≠ 0 := hR2_pos.ne'
      have heq : K' * ((2 * K' * R2 * G ^ 2)⁻¹ * R2) = (2 * G ^ 2)⁻¹ := by field_simp
      linarith
    calc K' * α * R2 / B' = (K' * α * R2) * (B' : ℝ)⁻¹ := div_eq_mul_inv _ _
      _ ≤ (2 * G ^ 2)⁻¹ * ε ^ 2 :=
          mul_le_mul h1 hB'_inv (inv_nonneg.2 (Nat.cast_nonneg B')) (by positivity)
      _ = (ε / G) ^ 2 / 2 := by field_simp
  have hD_pos : (0 : ℝ) < D := Nat.cast_pos.2 (by omega)
  have hterm1 : 2 * deltaHat / (α * D) ≤ (ε / G) ^ 2 / 2 := by
    rw [div_le_iff₀ (by positivity)]
    rcases le_total K'⁻¹ (2 * K' * R2 * G ^ 2)⁻¹ with hmin | hmin
    · have hα_eq : α = K'⁻¹ := min_eq_left hmin
      rw [hα_eq]
      have h1 : 4 * deltaHat * K' * G ^ 2 ≤ (D : ℝ) * ε ^ 2 :=
        (div_le_iff₀ (by positivity)).1 hD_small
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (K' * G ^ 2)⁻¹)
      have hKne : K' ≠ 0 := hK_pos.ne'
      have heq1 : (K' * G ^ 2)⁻¹ * (4 * deltaHat * K' * G ^ 2) = 4 * deltaHat := by field_simp
      have heq2 : (K' * G ^ 2)⁻¹ * ((D : ℝ) * ε ^ 2) =
          2 * ((ε / G) ^ 2 / 2 * (K'⁻¹ * D)) := by field_simp
      linarith
    · have hα_eq : α = (2 * K' * R2 * G ^ 2)⁻¹ := min_eq_right hmin
      rw [hα_eq]
      have h1 : 8 * deltaHat * K' * R2 * G ^ 4 ≤ (D : ℝ) * ε ^ 2 :=
        (div_le_iff₀ (by positivity)).1 hD_large
      have hmul := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (4 * K' * R2 * G ^ 4)⁻¹)
      have hKne : K' ≠ 0 := hK_pos.ne'
      have hRne : R2 ≠ 0 := hR2_pos.ne'
      have heq1 : (4 * K' * R2 * G ^ 4)⁻¹ * (8 * deltaHat * K' * R2 * G ^ 4) =
          2 * deltaHat := by field_simp; ring
      have heq2 : (4 * K' * R2 * G ^ 4)⁻¹ * ((D : ℝ) * ε ^ 2) =
          (ε / G) ^ 2 / 2 * ((2 * K' * R2 * G ^ 2)⁻¹ * D) := by field_simp; ring
      linarith
  linarith

end InnerConvergence

end Papers.arxiv_2503_22923

