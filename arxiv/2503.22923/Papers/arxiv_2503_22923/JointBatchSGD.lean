module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yufeng Yang, Yi Zhou, Zhaosong Lu, "Nested
   Stochastic Algorithm for Generalized Sinkhorn distance-Regularized Distributionally Robust
   Optimization", arXiv:2503.22923v2, https://arxiv.org/abs/2503.22923v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_22923.NestedComplexity

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Independence.Integration
import TauCeti.Analysis.Convex.FiniteMean
import TauCeti.Probability.Moments.SampleMean

/-!
# Repaired Joint `(ζ, ξ)`-Minibatch Nested SGD and `O(ε⁻⁴)` Iteration Complexity

Repaired joint `(ζ, ξ)`-minibatch outer stochastic gradient estimator, independent-triple
trajectory probability space, `O(B⁻¹)` outer variance reduction, end-to-end `7 ε^2 + 5 ε^4`
stationarity guarantee, and `T * D = O(ε^{-4})` total iteration complexity for
`arXiv:2503.22923v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_22923.jointOuterMiniBatchGrad`,
  `Papers.arxiv_2503_22923.jointNestedSgdIterate`,
  `Papers.arxiv_2503_22923.jointNestedSgdStepMeasure`,
  `Papers.arxiv_2503_22923.jointNestedSgdTrajMeasure`: canonical joint `(ζ, ξ)`-minibatch outer
  estimator and stochastic trajectory over `B` independent triples `(ζ_j, ω_{η,j}, ξ_j)`.
* `Papers.arxiv_2503_22923.jointOuterMiniBatchGrad_second_moment_le`: repaired second-moment
  bound dividing all of `R_1 + 10 ε^2` by `B`.
* `Papers.arxiv_2503_22923.jointNestedSgd_one_step_descent`,
  `Papers.arxiv_2503_22923.jointNestedSgd_convergence`,
  `Papers.arxiv_2503_22923.jointNestedSgd_end_to_end`,
  `Papers.arxiv_2503_22923.jointNestedSgd_total_iteration_complexity`: one-step descent-variance
  inequality, `7 ε^2 + 5 ε^4` stationarity guarantee with explicit Algorithm `\ref{alg1}` inner
  estimator, and `T * D = O(ε^{-4})` total iteration complexity.

## Source correspondence

From `main.tex` (`arXiv:2503.22923v2`):

* Algorithm `\ref{alg2}`, Lemma `\ref{thm: boundedmoment3}`, Corollary
  `\ref{thm: total complexity bound}` (`O(\varepsilon^{-4})` total iteration complexity claim and
  Appendix proof Eq. `(1749)`–`(1757)`): `jointNestedSgdStepMeasure`, `jointNestedSgdTrajMeasure`,
  `jointOuterMiniBatchGrad`, `jointNestedSgdIterate`, `jointOuterMiniBatchGrad_second_moment_le`,
  `jointNestedSgd_one_step_descent`, `jointNestedSgd_convergence`, `jointNestedSgd_end_to_end`,
  `jointNestedSgd_total_iteration_complexity`.

## Formalization Notes

In Lemma `\ref{thm: boundedmoment3}` and Corollary `\ref{thm: total complexity bound}`, the paper
uses single-$\zeta$ outer mini-batching (`outerMiniBatchGrad`) and claims the full outer variance
$R_1 + 10\varepsilon^2$ scales as $B^{-1}$, yielding $\mathcal{O}(\varepsilon^{-4})$ total
iterations $T \times D$ when $B, \tilde{B} \sim \Theta(\varepsilon^{-2})$. Because $\zeta$ is
not mini-batched in `outerMiniBatchGrad`, the $(\zeta, \hat{\eta})$ variance stays unreduced;
mini-batching $B$ independent $(\zeta_j, \hat{\eta}_j, \xi_j)$ triples recovers both the
$B^{-1}(R_1 + 10\varepsilon^2)$ bound (`jointOuterMiniBatchGrad_second_moment_le`) and the
$7\varepsilon^2 + 5\varepsilon^4$ stationarity guarantee in
$T \cdot D = \mathcal{O}(\varepsilon^{-4})$ total iterations (`jointNestedSgd_end_to_end`,
`jointNestedSgd_total_iteration_complexity`).
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2503_22923

/-! ### Repaired joint `(ζ, ξ)`-minibatch estimator and trajectory space -/

section JointDefs

variable {E Ω Ω' : Type*}

/-- Joint `(ζ, ξ)`-minibatch outer stochastic gradient estimator over `B` independent triples. -/
def jointOuterMiniBatchGrad [AddCommMonoid E] [Module ℝ E]
    (lam beta : ℝ) (ell : E → Ω → ℝ) (gradEll : E → Ω → E) (c : Ω → Ω → ℝ)
    (fStarDeriv : ℝ → ℝ) (etaHat : E → Ω → Ω' → ℝ)
    (x : E) {B : ℕ} (ws : Fin B → (Ω × Ω') × (Fin 1 → Ω)) : E :=
  (B : ℝ)⁻¹ • ∑ j : Fin B, outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x
    (ws j).1.1 (etaHat x (ws j).1.1 (ws j).1.2) (ws j).2

/-- Definitional unfolding of `jointOuterMiniBatchGrad`. -/
theorem jointOuterMiniBatchGrad_def [AddCommMonoid E] [Module ℝ E]
    (lam beta : ℝ) (ell : E → Ω → ℝ) (gradEll : E → Ω → E) (c : Ω → Ω → ℝ)
    (fStarDeriv : ℝ → ℝ) (etaHat : E → Ω → Ω' → ℝ)
    (x : E) {B : ℕ} (ws : Fin B → (Ω × Ω') × (Fin 1 → Ω)) :
    jointOuterMiniBatchGrad lam beta ell gradEll c fStarDeriv etaHat x ws =
      (B : ℝ)⁻¹ • ∑ j : Fin B, outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x
        (ws j).1.1 (etaHat x (ws j).1.1 (ws j).1.2) (ws j).2 := by rfl

/-- Deterministic-given-sample outer trajectory of joint `(ζ, ξ)`-minibatch nested SGD. -/
def jointNestedSgdIterate [Sub E] [AddCommMonoid E] [Module ℝ E]
    (lam beta : ℝ) (ell : E → Ω → ℝ) (gradEll : E → Ω → E) (c : Ω → Ω → ℝ)
    (fStarDeriv : ℝ → ℝ) (etaHat : E → Ω → Ω' → ℝ)
    (x₀ : E) (γ : ℝ) {B : ℕ} (traj_ws : ℕ → Fin B → (Ω × Ω') × (Fin 1 → Ω)) : ℕ → E
  | 0 => x₀
  | t + 1 =>
    jointNestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ traj_ws t -
      γ • jointOuterMiniBatchGrad lam beta ell gradEll c fStarDeriv etaHat
        (jointNestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ traj_ws t)
        (traj_ws t)

/-- Base case of `jointNestedSgdIterate`. -/
@[simp]
theorem jointNestedSgdIterate_zero [Sub E] [AddCommMonoid E] [Module ℝ E]
    (lam beta : ℝ) (ell : E → Ω → ℝ) (gradEll : E → Ω → E) (c : Ω → Ω → ℝ)
    (fStarDeriv : ℝ → ℝ) (etaHat : E → Ω → Ω' → ℝ)
    (x₀ : E) (γ : ℝ) {B : ℕ} (traj_ws : ℕ → Fin B → (Ω × Ω') × (Fin 1 → Ω)) :
    jointNestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ traj_ws 0 = x₀ := by
  simp [jointNestedSgdIterate]

/-- Recursive step of `jointNestedSgdIterate`. -/
@[simp]
theorem jointNestedSgdIterate_succ [Sub E] [AddCommMonoid E] [Module ℝ E]
    (lam beta : ℝ) (ell : E → Ω → ℝ) (gradEll : E → Ω → E) (c : Ω → Ω → ℝ)
    (fStarDeriv : ℝ → ℝ) (etaHat : E → Ω → Ω' → ℝ)
    (x₀ : E) (γ : ℝ) {B : ℕ} (traj_ws : ℕ → Fin B → (Ω × Ω') × (Fin 1 → Ω)) (t : ℕ) :
    jointNestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ traj_ws (t + 1) =
      jointNestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ traj_ws t -
        γ • jointOuterMiniBatchGrad lam beta ell gradEll c fStarDeriv etaHat
          (jointNestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ traj_ws t)
          (traj_ws t) := by
  simp [jointNestedSgdIterate]

variable [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Single-step product probability measure on `B` independent `(ζ, ω_η, ξ)` triples. -/
def jointNestedSgdStepMeasure (P ν : Measure Ω) (μ_eta : Measure Ω') (B : ℕ) :
    Measure (Fin B → (Ω × Ω') × (Fin 1 → Ω)) :=
  Measure.pi (fun _ : Fin B ↦ nestedSgdStepMeasure P ν μ_eta 1)

/-- Definitional unfolding of `jointNestedSgdStepMeasure`. -/
theorem jointNestedSgdStepMeasure_def (P ν : Measure Ω) (μ_eta : Measure Ω') (B : ℕ) :
    jointNestedSgdStepMeasure P ν μ_eta B =
      Measure.pi (fun _ : Fin B ↦ nestedSgdStepMeasure P ν μ_eta 1) := by rfl

/-- `jointNestedSgdStepMeasure P ν μ_eta B` is a probability measure whenever `P`, `ν`, and `μ_eta`
are probability measures. -/
instance instIsProbabilityMeasure_jointNestedSgdStepMeasure (P ν : Measure Ω) (μ_eta : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ_eta] (B : ℕ) :
    IsProbabilityMeasure (jointNestedSgdStepMeasure P ν μ_eta B) := by
  rw [jointNestedSgdStepMeasure_def]; infer_instance

/-- Infinite product probability measure on outer trajectories of joint minibatch nested SGD. -/
def jointNestedSgdTrajMeasure (P ν : Measure Ω) (μ_eta : Measure Ω') (B : ℕ) :
    Measure (ℕ → Fin B → (Ω × Ω') × (Fin 1 → Ω)) :=
  Measure.infinitePi (fun _ : ℕ ↦ jointNestedSgdStepMeasure P ν μ_eta B)

/-- Definitional unfolding of `jointNestedSgdTrajMeasure`. -/
theorem jointNestedSgdTrajMeasure_def (P ν : Measure Ω) (μ_eta : Measure Ω') (B : ℕ) :
    jointNestedSgdTrajMeasure P ν μ_eta B =
      Measure.infinitePi (fun _ : ℕ ↦ jointNestedSgdStepMeasure P ν μ_eta B) := by rfl

/-- `jointNestedSgdTrajMeasure P ν μ_eta B` is a probability measure whenever `P`, `ν`, and `μ_eta`
are probability measures. -/
instance instIsProbabilityMeasure_jointNestedSgdTrajMeasure (P ν : Measure Ω) (μ_eta : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ_eta] (B : ℕ) :
    IsProbabilityMeasure (jointNestedSgdTrajMeasure P ν μ_eta B) := by
  rw [jointNestedSgdTrajMeasure_def]; infer_instance

end JointDefs

/-! ### Second-moment bound, stationarity convergence, and `O(ε⁻⁴)` complexity -/

section JointConvergence

variable {E Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {P ν : Measure Ω} {μ_eta : Measure Ω'}
  {lam beta G L M sigma delta : ℝ} {ell : E → Ω → ℝ} {gradEll : E → Ω → E}
  {c : Ω → Ω → ℝ} {fStar fStarDeriv : ℝ → ℝ}

omit [MeasurableSpace Ω'] in
private lemma continuous_fStarDeriv_joint
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) :
    Continuous fStarDeriv := by
  have hf := hasSmoothMonotoneConj_iff.1 (assumption1_iff.1 hA1).2.2.2.1
  exact (LipschitzWith.of_dist_le_mul (K := ⟨M, hf.1.le⟩) fun u v ↦ by
    rw [Real.dist_eq]; exact hf.2.2.2.1 u v).continuous

omit [MeasurableSpace Ω'] in
private lemma abs_fStarDeriv_div_le_joint
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) (a b η : ℝ) :
    |fStarDeriv ((a - lam * b - η) / (lam * beta))| ≤
      |fStarDeriv 0| + M * (lam * beta)⁻¹ * (|a| + lam * |b| + |η|) := by
  obtain ⟨hl, hb, _, hf, _⟩ := assumption1_iff.1 hA1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1; have hp := mul_pos hl hb
  have hLip := (hasSmoothMonotoneConj_iff.1 hf).2.2.2.1 ((a - lam * b - η) / (lam * beta)) 0
  rw [sub_zero, abs_div, abs_of_pos hp] at hLip
  have h2 := abs_sub a (lam * b); rw [abs_mul, abs_of_pos hl] at h2
  have htri : |a - lam * b - η| ≤ |a| + lam * |b| + |η| := by linarith [abs_sub (a - lam * b) η]
  linarith [mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right htri hp.le) hM.le,
    abs_sub_abs_le_abs_sub (fStarDeriv ((a - lam * b - η) / (lam * beta))) (fStarDeriv 0),
    show M * ((|a| + lam * |b| + |η|) / (lam * beta)) =
      M * (lam * beta)⁻¹ * (|a| + lam * |b| + |η|) by ring]

omit [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma nat_ceil_max_div_le_joint {a b ε : ℝ} {p q : ℕ} (ha : 0 ≤ a) (hb : 0 < b)
    (hε : 0 < ε) (hε1 : ε ≤ 1) (hpq : p ≤ q) :
    (Nat.ceil (max (a / ε ^ p) (b / ε ^ q)) : ℝ) ≤ (max a b + 1) / ε ^ q := by
  have hεq1 : ε ^ q ≤ 1 := pow_le_one₀ hε.le hε1
  have hεqp : ε ^ q ≤ ε ^ p := pow_le_pow_of_le_one hε.le hε1 hpq
  have hbq : 0 < b / ε ^ q := by positivity
  have hceil : (Nat.ceil (max (a / ε ^ p) (b / ε ^ q)) : ℝ) ≤ max (a / ε ^ p) (b / ε ^ q) + 1 :=
    (Nat.ceil_lt_add_one (hbq.le.trans (le_max_right _ _))).le
  have hm1 : a / ε ^ p ≤ max a b / ε ^ q := by
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    exact (mul_le_mul_of_nonneg_right (le_max_left a b) (by positivity)).trans
      (mul_le_mul_of_nonneg_left hεqp (ha.trans (le_max_left a b)))
  have hm2 : b / ε ^ q ≤ max a b / ε ^ q :=
    div_le_div_of_nonneg_right (le_max_right a b) (by positivity)
  linarith [max_le hm1 hm2, (one_le_div (by positivity)).2 hεq1,
    show (max a b + 1) / ε ^ q = max a b / ε ^ q + 1 / ε ^ q by ring]

omit [InnerProductSpace ℝ E] in
private lemma stronglyMeasurable_caratheodory_joint {α Z F' : Type*} [MeasurableSpace α]
    [MeasurableSpace Z] [NormedAddCommGroup F'] {g : E → Z → F'}
    (hg_cont : ∀ z, Continuous (fun x ↦ g x z)) (hg_meas : ∀ x, StronglyMeasurable (g x))
    {F : α → E} (hF : StronglyMeasurable F) {z : α → Z} (hz : Measurable z) :
    StronglyMeasurable (fun a ↦ g (F a) (z a)) := by
  classical
  refine stronglyMeasurable_of_tendsto atTop (f := fun n a ↦ g (hF.approx n a) (z a))
    (fun n ↦ ?_) (tendsto_pi_nhds.mpr fun a ↦
      (hg_cont (z a)).continuousAt.tendsto.comp (hF.tendsto_approx a))
  rw [show (fun a ↦ g (hF.approx n a) (z a)) = ∑ e ∈ (hF.approx n).range,
      ((hF.approx n) ⁻¹' {e}).indicator (fun a' ↦ g e (z a')) by
    ext a; rw [Finset.sum_apply, Finset.sum_indicator_eq_sum_filter,
      show Finset.filter (fun e ↦ a ∈ (hF.approx n) ⁻¹' {e}) (hF.approx n).range =
        {hF.approx n a} by
        ext e; simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff,
          Finset.mem_singleton]
        exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ SimpleFunc.mem_range_self _ a, h.symm⟩⟩,
      Finset.sum_singleton]]
  exact Finset.stronglyMeasurable_sum _ fun e _ ↦
    ((hg_meas e).comp_measurable hz).indicator ((hF.approx n).measurableSet_fiber e)

private lemma stronglyMeasurable_singleOuterGrad_comp {α : Type*} [MeasurableSpace α]
    [MeasurableSpace E] [BorelSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hell : ∀ x, Measurable (ell x)) (hgradEll : ∀ x, StronglyMeasurable (gradEll x))
    (hc : Measurable (Function.uncurry c)) {etaHat : E → Ω → Ω' → ℝ}
    (heta_meas : Measurable (fun q : E × Ω × Ω' ↦ etaHat q.1 q.2.1 q.2.2))
    {F : α → E} (hF : StronglyMeasurable F) {w : α → (Ω × Ω') × (Fin 1 → Ω)} (hw : Measurable w) :
    StronglyMeasurable (fun a ↦ outerMiniBatchGrad lam beta ell gradEll c fStarDeriv (F a)
      (w a).1.1 (etaHat (F a) (w a).1.1 (w a).1.2) (w a).2) := by
  have hfm := (continuous_fStarDeriv_joint hA1).measurable
  have hL := hasLipschitzSmoothLoss_iff.1 (assumption1_iff.1 hA1).2.2.1
  have hell_cont : ∀ ξ, Continuous (fun x ↦ ell x ξ) := fun ξ ↦
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal G) fun x y ↦ by
      simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal G hL.1.le] using
        hL.2.2.1 ξ x y).continuous
  rw [show (fun a ↦ outerMiniBatchGrad lam beta ell gradEll c fStarDeriv (F a) (w a).1.1
        (etaHat (F a) (w a).1.1 (w a).1.2) (w a).2) =
      fun a ↦ fStarDeriv ((ell (F a) ((w a).2 0) - lam * c (w a).1.1 ((w a).2 0) -
        etaHat (F a) (w a).1.1 (w a).1.2) / (lam * beta)) • gradEll (F a) ((w a).2 0) by
    ext a; simp [outerMiniBatchGrad_def, outerGradSample_def]]
  have hξ0 : Measurable (fun a ↦ (w a).2 0) :=
    (measurable_pi_apply 0).comp (measurable_snd.comp hw)
  have h1 := (stronglyMeasurable_caratheodory_joint hell_cont
    (fun x ↦ (hell x).stronglyMeasurable) hF hξ0).measurable
  have h2 := (hc.comp ((measurable_fst.comp (measurable_fst.comp hw)).prodMk hξ0)).const_mul lam
  have h3 := heta_meas.comp (hF.measurable.prodMk (measurable_fst.comp hw))
  exact (hfm.comp (((h1.sub h2).sub h3).div_const (lam * beta))).stronglyMeasurable.smul
    (stronglyMeasurable_caratheodory_joint (fun ξ ↦ (hL.2.2.2 ξ).continuous_grad) hgradEll hF hξ0)

private lemma stronglyMeasurable_jointStepGrad_comp {α : Type*} [MeasurableSpace α]
    [MeasurableSpace E] [BorelSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hell : ∀ x, Measurable (ell x)) (hgradEll : ∀ x, StronglyMeasurable (gradEll x))
    (hc : Measurable (Function.uncurry c)) {etaHat : E → Ω → Ω' → ℝ}
    (heta_meas : Measurable (fun q : E × Ω × Ω' ↦ etaHat q.1 q.2.1 q.2.2))
    {B : ℕ} {F : α → E} (hF : StronglyMeasurable F)
    {ws : α → Fin B → (Ω × Ω') × (Fin 1 → Ω)} (hws : Measurable ws) :
    StronglyMeasurable (fun a ↦
      jointOuterMiniBatchGrad lam beta ell gradEll c fStarDeriv etaHat (F a) (ws a)) := by
  rw [show (fun a ↦
        jointOuterMiniBatchGrad lam beta ell gradEll c fStarDeriv etaHat (F a) (ws a)) =
      (B : ℝ)⁻¹ • ∑ j : Fin B, fun a ↦ outerMiniBatchGrad lam beta ell gradEll c fStarDeriv (F a)
        (ws a j).1.1 (etaHat (F a) (ws a j).1.1 (ws a j).1.2) (ws a j).2 by
    ext a; simp [jointOuterMiniBatchGrad_def]]
  exact (Finset.stronglyMeasurable_sum Finset.univ fun j (_ : j ∈ Finset.univ) ↦
    stronglyMeasurable_singleOuterGrad_comp hA1 hell hgradEll hc heta_meas hF
      ((measurable_pi_apply j).comp hws)).const_smul (B : ℝ)⁻¹

private lemma integral_norm_sub_sq_of_mean {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [IsProbabilityMeasure μ] [CompleteSpace E] {Z : α → E} {m : E}
    (hZ : MemLp Z 2 μ) (hm : ∫ a, Z a ∂μ = m) :
    ∫ a, ‖Z a - m‖ ^ 2 ∂μ = (∫ a, ‖Z a‖ ^ 2 ∂μ) - ‖m‖ ^ 2 := by
  have hsq := (memLp_two_iff_integrable_sq_norm hZ.aestronglyMeasurable).1 hZ
  have hin : Integrable (fun a ↦ 2 * ⟪Z a, m⟫) μ :=
    (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).flip m).integrable_comp
      (hZ.integrable one_le_two)).const_mul 2
  rw [show (fun a ↦ ‖Z a - m‖ ^ 2) = fun a ↦ (‖Z a‖ ^ 2 - 2 * ⟪Z a, m⟫) + ‖m‖ ^ 2 by
        ext a; rw [norm_sub_sq_real],
    integral_add (f := fun a ↦ ‖Z a‖ ^ 2 - 2 * ⟪Z a, m⟫) (g := fun _ ↦ ‖m‖ ^ 2)
      (hsq.sub hin) (integrable_const _),
    integral_sub (f := fun a ↦ ‖Z a‖ ^ 2) (g := fun a ↦ 2 * ⟪Z a, m⟫) hsq hin,
    integral_const_mul,
    show (fun a ↦ ⟪Z a, m⟫) = fun a ↦ ⟪m, Z a⟫ by ext a; exact real_inner_comm _ _,
    integral_inner (hZ.integrable one_le_two), hm, real_inner_self_eq_norm_sq,
    integral_const, probReal_univ, one_smul]
  ring

private lemma jointOuterMiniBatchGrad_moments [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ_eta] [CompleteSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x)) (hc : Measurable (Function.uncurry c))
    {etaHat : E → Ω → Ω' → ℝ}
    (heta_meas : ∀ x, Measurable (Function.uncurry (etaHat x)))
    (hinner_int : ∀ x ζ, Integrable
      (fun ω ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2) μ_eta)
    {ε : ℝ} (herr : ∀ x ζ, ∫ ω,
      innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2 ∂μ_eta ≤ (ε / G) ^ 2)
    (x : E) {B : ℕ} (hB : 0 < B) :
    let stepB := jointNestedSgdStepMeasure P ν μ_eta B
    let jMBG := jointOuterMiniBatchGrad lam beta ell gradEll c fStarDeriv etaHat x (B := B)
    let gHat : E := ∫ p : Ω × Ω',
      outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2) ∂(P.prod μ_eta)
    MemLp jMBG 2 stepB ∧
      Integrable (fun p : Ω × Ω' ↦
        outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2))
        (P.prod μ_eta) ∧
      ∫ ws, jMBG ws ∂stepB = gHat ∧
      ∫ ws, ‖jMBG ws‖ ^ 2 ∂stepB ≤
        (outerNoiseConst G M lam beta sigma delta + 10 * ε ^ 2) / B + ‖gHat‖ ^ 2 := by
  intro stepB jMBG gHat
  obtain ⟨hl, hb, hL, hf, _, hintF', _⟩ := assumption1_iff.1 hA1
  have hG := (hasLipschitzSmoothLoss_iff.1 hL).1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1
  have hnonneg := (hasSmoothMonotoneConj_iff.1 hf).2.2.2.2
  have hfm := (continuous_fStarDeriv_joint hA1).measurable
  let step1 := nestedSgdStepMeasure P ν μ_eta 1
  let ρ := P.prod μ_eta
  let g1 : (Ω × Ω') × (Fin 1 → Ω) → E := fun w ↦
    outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1 (etaHat x w.1.1 w.1.2) w.2
  have hm_g1 : StronglyMeasurable g1 := by
    rw [show g1 = fun w ↦ fStarDeriv ((ell x (w.2 0) - lam * c w.1.1 (w.2 0) -
          etaHat x w.1.1 w.1.2) / (lam * beta)) • gradEll x (w.2 0) by
      ext w; simp [g1, outerMiniBatchGrad_def, outerGradSample_def]]
    have hξ0 : Measurable (fun w : (Ω × Ω') × (Fin 1 → Ω) ↦ w.2 0) :=
      (measurable_pi_apply 0).comp measurable_snd
    have h1 := (hell x).comp hξ0
    have h2 := (hc.comp ((measurable_fst.comp measurable_fst).prodMk hξ0)).const_mul lam
    have h3 : Measurable (fun w : (Ω × Ω') × (Fin 1 → Ω) ↦ etaHat x w.1.1 w.1.2) :=
      (heta_meas x).comp measurable_fst
    exact (hfm.comp (((h1.sub h2).sub h3).div_const (lam * beta))).stronglyMeasurable.smul
      ((hgradEll x).comp_measurable hξ0)
  have hm_outer_joint : StronglyMeasurable (Function.uncurry fun (p : Ω × Ω') (ξ : Ω) ↦
      outerGradSample lam beta ell gradEll c fStarDeriv x p.1 ξ (etaHat x p.1 p.2)) := by
    change StronglyMeasurable (fun q : (Ω × Ω') × Ω ↦
      outerGradSample lam beta ell gradEll c fStarDeriv x q.1.1 q.2 (etaHat x q.1.1 q.1.2))
    simp_rw [outerGradSample_def]
    have h1 : Measurable (fun q : (Ω × Ω') × Ω ↦ ell x q.2) := (hell x).comp measurable_snd
    have h2 : Measurable (fun q : (Ω × Ω') × Ω ↦ lam * c q.1.1 q.2) :=
      (hc.comp (measurable_fst.fst.prodMk measurable_snd)).const_mul lam
    have h3 : Measurable (fun q : (Ω × Ω') × Ω ↦ etaHat x q.1.1 q.1.2) :=
      (heta_meas x).comp measurable_fst
    exact (hfm.comp (((h1.sub h2).sub h3).div_const (lam * beta))).stronglyMeasurable.smul
      ((hgradEll x).comp_measurable measurable_snd)
  have houter_meas : AEStronglyMeasurable
      (fun p : Ω × Ω' ↦ outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2))
      ρ :=
    (hm_outer_joint.integral_prod_right (ν := ν)).aestronglyMeasurable.congr
      (Eventually.of_forall fun p ↦ (outerGradExact_def ν lam beta ell gradEll c fStarDeriv x
        p.1 (etaHat x p.1 p.2)).symm)
  have hm_joint : Measurable (Function.uncurry fun (p : Ω × Ω') (ξ : Ω) ↦
      innerGradSample lam beta ell c fStarDeriv x p.1 ξ (etaHat x p.1 p.2)) := by
    change Measurable (fun q : (Ω × Ω') × Ω ↦
      innerGradSample lam beta ell c fStarDeriv x q.1.1 q.2 (etaHat x q.1.1 q.1.2))
    simp_rw [innerGradSample_def]
    exact measurable_const.sub (hfm.comp (((((hell x).comp measurable_snd).sub
      ((hc.comp (measurable_fst.fst.prodMk measurable_snd)).const_mul lam)).sub
      ((heta_meas x).comp measurable_fst)).div_const (lam * beta)))
  have hinner_meas : AEStronglyMeasurable
      (fun p : Ω × Ω' ↦ innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat x p.1 p.2))
      ρ := (hm_joint.stronglyMeasurable.integral_prod_right
    (ν := ν)).aestronglyMeasurable.congr (Eventually.of_forall fun p ↦
      (innerGradExact_eq_integral lam beta ell c fStarDeriv x p.1 (etaHat x p.1 p.2)
        (hintF' x p.1 (etaHat x p.1 p.2))).symm)
  have hin_prod : Integrable (fun p : Ω × Ω' ↦
      innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat x p.1 p.2) ^ 2) ρ := by
    have hm_sq : AEStronglyMeasurable (fun p : Ω × Ω' ↦
        innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat x p.1 p.2) ^ 2) ρ :=
      hinner_meas.pow 2
    have hm_enn : AEMeasurable (fun p : Ω × Ω' ↦
        ENNReal.ofReal (innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat x p.1 p.2) ^ 2))
        ρ := ENNReal.measurable_ofReal.comp_aemeasurable hm_sq.aemeasurable
    have hlin : ∫⁻ p : Ω × Ω', ENNReal.ofReal
        (innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat x p.1 p.2) ^ 2) ∂ρ ≤
        ENNReal.ofReal ((ε / G) ^ 2) := by
      dsimp only [ρ]; rw [lintegral_prod _ hm_enn]
      calc ∫⁻ ζ, ∫⁻ ω, ENNReal.ofReal
              (innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2) ∂μ_eta ∂P
          ≤ ∫⁻ _ : Ω, ENNReal.ofReal ((ε / G) ^ 2) ∂P := lintegral_mono fun ζ ↦ by
            rw [← ofReal_integral_eq_lintegral_ofReal (hinner_int x ζ)
              (Eventually.of_forall fun _ ↦ sq_nonneg _)]
            exact ENNReal.ofReal_le_ofReal (herr x ζ)
        _ = ENNReal.ofReal ((ε / G) ^ 2) := by simp
    exact ⟨hm_sq, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).2
      (lt_of_le_of_lt hlin ENNReal.ofReal_lt_top)⟩
  have houter_mem : MemLp (fun p : Ω × Ω' ↦
      outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2)) 2 ρ := by
    refine (memLp_two_iff_integrable_sq_norm houter_meas).2 ?_
    refine (((integrable_const (1 : ℝ)).add hin_prod).const_mul (2 * G ^ 2)).mono'
      (houter_meas.norm.pow 2) (Eventually.of_forall fun p ↦ ?_)
    dsimp only [Pi.add_apply]; rw [Real.norm_of_nonneg (sq_nonneg _)]
    have hpt_le : ‖outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2)‖ ≤
        G * (1 + |innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat x p.1 p.2)|) := by
      rw [outerGradExact_def]
      refine (norm_integral_le_integral_norm _).trans ?_
      have hpt : ∀ ξ, ‖outerGradSample lam beta ell gradEll c fStarDeriv x p.1 ξ
          (etaHat x p.1 p.2)‖ ≤
          G * fStarDeriv ((ell x ξ - lam * c p.1 ξ - etaHat x p.1 p.2) / (lam * beta)) := fun ξ ↦ by
        rw [outerGradSample_def, norm_smul, Real.norm_of_nonneg (hnonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_right (norm_gradEll_le hL x ξ) (hnonneg _)
      have hint_s := integrable_outerGradSample hA1 x p.1 (etaHat x p.1 p.2)
      have hmono := integral_mono hint_s.norm ((hintF' x p.1 (etaHat x p.1 p.2)).const_mul G) hpt
      rw [integral_const_mul] at hmono
      have h1 : ∫ ξ, fStarDeriv ((ell x ξ - lam * c p.1 ξ - etaHat x p.1 p.2) / (lam * beta)) ∂ν ≤
          1 + |innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat x p.1 p.2)| := by
        rw [innerGradExact_def]
        linarith [neg_le_abs (1 - ∫ ξ,
          fStarDeriv ((ell x ξ - lam * c p.1 ξ - etaHat x p.1 p.2) / (lam * beta)) ∂ν)]
      nlinarith
    have h1 := pow_le_pow_left₀ (norm_nonneg _) hpt_le 2
    nlinarith [sq_nonneg (1 - |innerGradExact ν lam beta ell c fStarDeriv x p.1
        (etaHat x p.1 p.2)|),
      sq_abs (innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat x p.1 p.2))]
  have houter_int : Integrable (fun p : Ω × Ω' ↦
      outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2)) ρ :=
    houter_mem.integrable one_le_two
  have houter_sq_int : Integrable (fun p : Ω × Ω' ↦
      ‖outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2)‖ ^ 2) ρ :=
    (memLp_two_iff_integrable_sq_norm houter_meas).1 houter_mem
  have hmem_s : ∀ (ζ : Ω) (η : ℝ),
      MemLp (fun ξ ↦ outerGradSample lam beta ell gradEll c fStarDeriv x ζ ξ η) 2 ν := by
    intro ζ η
    have hms := memLp_innerGradSample hA1 hA2 x ζ η
    have hints := integrable_outerGradSample hA1 x ζ η
    refine (((memLp_const (1 : ℝ)).add hms.norm).const_mul G).mono' hints.aestronglyMeasurable
      (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Real.norm_eq_abs]
    rw [outerGradSample_def]
    have h1 : ‖fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) • gradEll x ξ‖ ≤
        fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) * G := by
      rw [norm_smul, Real.norm_of_nonneg (hnonneg _)]
      exact mul_le_mul_of_nonneg_left (norm_gradEll_le hL x ξ) (hnonneg _)
    have h2 : fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)) ≤
        1 + |innerGradSample lam beta ell c fStarDeriv x ζ ξ η| := by
      rw [innerGradSample_def]
      linarith [neg_le_abs (1 - fStarDeriv ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)))]
    nlinarith [hnonneg ((ell x ξ - lam * c ζ ξ - η) / (lam * beta)), hG.le]
  have hg1_mem : MemLp g1 2 step1 := by
    refine (memLp_two_iff_integrable_sq_norm hm_g1.aestronglyMeasurable).2 ?_
    have hm_sq : AEStronglyMeasurable (fun w : (Ω × Ω') × (Fin 1 → Ω) ↦ ‖g1 w‖ ^ 2) step1 :=
      hm_g1.aestronglyMeasurable.norm.pow 2
    have hcond_int : ∀ p : Ω × Ω', Integrable (fun ξs : Fin 1 → Ω ↦
        ‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x p.1
          (etaHat x p.1 p.2) ξs‖ ^ 2) (innerBatchMeasure ν 1) := fun p ↦ by
      rw [innerBatchMeasure_def]
      have hX_mem : MemLp (fun ξs : Fin 1 → Ω ↦
          outerGradSample lam beta ell gradEll c fStarDeriv x p.1 (ξs 0) (etaHat x p.1 p.2)) 2
          (Measure.pi (fun _ : Fin 1 ↦ ν)) :=
        (hmem_s p.1 (etaHat x p.1 p.2)).comp_measurePreserving
          (measurePreserving_eval (fun _ : Fin 1 ↦ ν) 0)
      have hmb_mem : MemLp (fun ξs : Fin 1 → Ω ↦
          outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2) ξs) 2
          (Measure.pi (fun _ : Fin 1 ↦ ν)) :=
        hX_mem.ae_eq (Eventually.of_forall fun ξs ↦ by simp [outerMiniBatchGrad_def])
      exact (memLp_two_iff_integrable_sq_norm hmb_mem.aestronglyMeasurable).1 hmb_mem
    have hcond_le : ∀ p : Ω × Ω', ∫ ξs : Fin 1 → Ω,
        ‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x p.1
          (etaHat x p.1 p.2) ξs‖ ^ 2 ∂innerBatchMeasure ν 1 ≤
        (outerNoiseXi G M lam beta sigma delta +
          8 * G ^ 2 * innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat x p.1 p.2) ^ 2) +
          ‖outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2)‖ ^ 2 := by
      intro p
      have hpt : (fun ξs : Fin 1 → Ω ↦
          ‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x p.1
            (etaHat x p.1 p.2) ξs‖ ^ 2) =
          fun ξs ↦ ‖outerGradSample lam beta ell gradEll c fStarDeriv x p.1 (ξs 0)
            (etaHat x p.1 p.2)‖ ^ 2 := by
        ext ξs; simp [outerMiniBatchGrad_def]
      have hmp0 := measurePreserving_eval (fun _ : Fin 1 ↦ ν) 0
      have hms := hmem_s p.1 (etaHat x p.1 p.2)
      have hsq_s := (memLp_two_iff_integrable_sq_norm hms.aestronglyMeasurable).1 hms
      have hint_eval : ∫ ξs : Fin 1 → Ω,
          ‖outerGradSample lam beta ell gradEll c fStarDeriv x p.1 (ξs 0)
            (etaHat x p.1 p.2)‖ ^ 2 ∂(Measure.pi fun _ : Fin 1 ↦ ν) =
          ∫ ξ, ‖outerGradSample lam beta ell gradEll c fStarDeriv x p.1 ξ
            (etaHat x p.1 p.2)‖ ^ 2 ∂ν := by
        calc ∫ ξs : Fin 1 → Ω, ‖outerGradSample lam beta ell gradEll c fStarDeriv x p.1 (ξs 0)
              (etaHat x p.1 p.2)‖ ^ 2 ∂(Measure.pi fun _ : Fin 1 ↦ ν)
            = ∫ ξ, ‖outerGradSample lam beta ell gradEll c fStarDeriv x p.1 ξ
                (etaHat x p.1 p.2)‖ ^ 2 ∂((Measure.pi fun _ : Fin 1 ↦ ν).map (Function.eval 0)) :=
              (integral_map hmp0.measurable.aemeasurable
                (by rw [hmp0.map_eq]; exact hsq_s.aestronglyMeasurable)).symm
          _ = ∫ ξ, ‖outerGradSample lam beta ell gradEll c fStarDeriv x p.1 ξ
                (etaHat x p.1 p.2)‖ ^ 2 ∂ν := by rw [hmp0.map_eq]
      rw [hpt, innerBatchMeasure_def, hint_eval]
      have hint_s := integrable_outerGradSample hA1 x p.1 (etaHat x p.1 p.2)
      let oGE := outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2)
      have hin_s : Integrable (fun ξ ↦ 2 * ⟪outerGradSample lam beta ell gradEll c fStarDeriv x p.1
          ξ (etaHat x p.1 p.2), oGE⟫) ν :=
        (((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ).flip oGE).integrable_comp hint_s).const_mul 2
      have hexp : ∫ ξ, ‖outerGradSample lam beta ell gradEll c fStarDeriv x p.1 ξ
            (etaHat x p.1 p.2) - oGE‖ ^ 2 ∂ν =
          (∫ ξ, ‖outerGradSample lam beta ell gradEll c fStarDeriv x p.1 ξ
            (etaHat x p.1 p.2)‖ ^ 2 ∂ν) - ‖oGE‖ ^ 2 := by
        rw [show (fun ξ ↦ ‖outerGradSample lam beta ell gradEll c fStarDeriv x p.1 ξ
              (etaHat x p.1 p.2) - oGE‖ ^ 2) = fun ξ ↦
            (‖outerGradSample lam beta ell gradEll c fStarDeriv x p.1 ξ
              (etaHat x p.1 p.2)‖ ^ 2 - 2 * ⟪outerGradSample lam beta ell gradEll c fStarDeriv x
              p.1 ξ (etaHat x p.1 p.2), oGE⟫) + ‖oGE‖ ^ 2 by
          ext ξ; exact norm_sub_sq_real _ _,
          integral_add (f := fun ξ ↦ ‖outerGradSample lam beta ell gradEll c fStarDeriv x p.1 ξ
            (etaHat x p.1 p.2)‖ ^ 2 - 2 * ⟪outerGradSample lam beta ell gradEll c fStarDeriv x
            p.1 ξ (etaHat x p.1 p.2), oGE⟫) (g := fun _ ↦ ‖oGE‖ ^ 2)
            (hsq_s.sub hin_s) (integrable_const _),
          integral_sub (f := fun ξ ↦ ‖outerGradSample lam beta ell gradEll c fStarDeriv x p.1 ξ
            (etaHat x p.1 p.2)‖ ^ 2) (g := fun ξ ↦ 2 * ⟪outerGradSample lam beta ell gradEll c
            fStarDeriv x p.1 ξ (etaHat x p.1 p.2), oGE⟫) hsq_s hin_s,
          integral_const_mul, show (fun ξ ↦ ⟪outerGradSample lam beta ell gradEll c fStarDeriv x
            p.1 ξ (etaHat x p.1 p.2), oGE⟫) = fun ξ ↦ ⟪oGE, outerGradSample lam beta ell gradEll
            c fStarDeriv x p.1 ξ (etaHat x p.1 p.2)⟫ by ext ξ; exact real_inner_comm _ _,
          integral_inner hint_s, ← outerGradExact_def, real_inner_self_eq_norm_sq,
          integral_const, probReal_univ, one_smul]
        ring
      have hvar_xi := outerGradSample_var_xi_le hA1 hA2 x p.1 (etaHat x p.1 p.2)
      dsimp only [oGE] at hexp; linarith
    have hdom_p : Integrable (fun p : Ω × Ω' ↦
        (outerNoiseXi G M lam beta sigma delta +
          8 * G ^ 2 * innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat x p.1 p.2) ^ 2) +
          ‖outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2)‖ ^ 2) ρ :=
      ((integrable_const _).add (hin_prod.const_mul (8 * G ^ 2))).add houter_sq_int
    have hm_enn : AEMeasurable (fun w : (Ω × Ω') × (Fin 1 → Ω) ↦
        ENNReal.ofReal (‖g1 w‖ ^ 2)) ((P.prod μ_eta).prod (innerBatchMeasure ν 1)) := by
      dsimp only [step1] at hm_sq
      rw [nestedSgdStepMeasure_def] at hm_sq
      exact ENNReal.measurable_ofReal.comp_aemeasurable hm_sq.aemeasurable
    have hlin : ∫⁻ w : (Ω × Ω') × (Fin 1 → Ω), ENNReal.ofReal (‖g1 w‖ ^ 2) ∂step1 < ⊤ := by
      dsimp only [step1]; rw [nestedSgdStepMeasure_def, lintegral_prod _ hm_enn]
      have hle_p : ∀ p : Ω × Ω', ∫⁻ ξs : Fin 1 → Ω,
          ENNReal.ofReal (‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x p.1
            (etaHat x p.1 p.2) ξs‖ ^ 2) ∂innerBatchMeasure ν 1 ≤
          ENNReal.ofReal ((outerNoiseXi G M lam beta sigma delta +
            8 * G ^ 2 * innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat x p.1 p.2) ^ 2) +
            ‖outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2)‖ ^ 2) :=
        fun p ↦ by
          rw [← ofReal_integral_eq_lintegral_ofReal (hcond_int p)
            (Eventually.of_forall fun _ ↦ sq_nonneg _)]
          exact ENNReal.ofReal_le_ofReal (hcond_le p)
      have hdom_enn : ∫⁻ p : Ω × Ω', ENNReal.ofReal ((outerNoiseXi G M lam beta sigma delta +
            8 * G ^ 2 * innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat x p.1 p.2) ^ 2) +
            ‖outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1
              (etaHat x p.1 p.2)‖ ^ 2) ∂ρ < ⊤ := by
        obtain ⟨hsig, hdel, _⟩ := assumption2_iff.1 hA2
        exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p ↦ by
          rw [outerNoiseXi_def]; positivity)).1 hdom_p.hasFiniteIntegral
      exact lt_of_le_of_lt (lintegral_mono hle_p) hdom_enn
    exact ⟨hm_sq, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).2 hlin⟩
  have hg1_int := hg1_mem.integrable one_le_two
  have hinner_eval : ∀ p : Ω × Ω', ∫ ξs : Fin 1 → Ω,
      outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x p.1
        (etaHat x p.1 p.2) ξs ∂innerBatchMeasure ν 1 =
      outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2) := fun p ↦ by
    rw [innerBatchMeasure_def, show (fun ξs : Fin 1 → Ω ↦
        outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2) ξs) =
      fun ξs ↦
        outerGradSample lam beta ell gradEll c fStarDeriv x p.1 (ξs 0) (etaHat x p.1 p.2) by
          ext ξs; simp [outerMiniBatchGrad_def],
      integral_comp_eval (μ := fun _ : Fin 1 ↦ ν)
        (integrable_outerGradSample hA1 x p.1 (etaHat x p.1 p.2)).aestronglyMeasurable,
      ← outerGradExact_def]
  have hg1_int' : Integrable g1 ((P.prod μ_eta).prod (innerBatchMeasure ν 1)) := by
    simpa only [step1, nestedSgdStepMeasure_def] using hg1_int
  have hunb : ∫ w, g1 w ∂step1 = gHat := by
    dsimp only [step1, gHat]; rw [nestedSgdStepMeasure_def, integral_prod _ hg1_int']
    simp_rw [g1, hinner_eval]
  have h2nd : ∫ w, ‖g1 w‖ ^ 2 ∂step1 ≤
      outerNoiseConst G M lam beta sigma delta + 10 * ε ^ 2 + ‖gHat‖ ^ 2 := by
    simpa only [step1, nestedSgdStepMeasure_def, g1, gHat] using
      outerGradSample_second_moment_le hA1 hA2 x
        (by simpa only [step1, nestedSgdStepMeasure_def] using hg1_mem.aestronglyMeasurable)
        houter_meas hinner_meas (hinner_int x) (herr x)
  have hvar1 : ∫ w, ‖g1 w - gHat‖ ^ 2 ∂step1 ≤
      outerNoiseConst G M lam beta sigma delta + 10 * ε ^ 2 := by
    linarith [integral_norm_sub_sq_of_mean hg1_mem hunb]
  let : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  let μ := Measure.pi (fun _ : Fin B ↦ step1)
  have : Nonempty (Fin B) := Fin.pos_iff_nonempty.1 hB
  let X : Fin B → (Fin B → (Ω × Ω') × (Fin 1 → Ω)) → E := fun j ws ↦ g1 (ws j)
  have hX_mem : ∀ j : Fin B, MemLp (X j) 2 μ := fun j ↦
    hg1_mem.comp_measurePreserving (measurePreserving_eval (fun _ : Fin B ↦ step1) j)
  have hX_mean : ∀ j : Fin B, μ[X j] = gHat := fun j ↦ by
    change ∫ ws, g1 (ws j) ∂μ = gHat
    rw [integral_comp_eval (μ := fun _ : Fin B ↦ step1) hg1_int.aestronglyMeasurable]; exact hunb
  have hfm_var := TauCeti.integral_norm_finiteMean_sub_sq_le_of_forall_le hX_mem hX_mean
    (fun _ _ hij ↦ (iIndepFun_pi fun _ ↦ hg1_int.aestronglyMeasurable.aemeasurable).indepFun hij)
    (γ := outerNoiseConst G M lam beta sigma delta + 10 * ε ^ 2) fun j ↦ by
      have hmsq : Integrable (fun w ↦ ‖g1 w - gHat‖ ^ 2) step1 :=
        (hg1_mem.sub (memLp_const gHat)).norm.integrable_sq
      dsimp only [X]
      rw [integral_comp_eval (μ := fun _ : Fin B ↦ step1) hmsq.aestronglyMeasurable]
      exact hvar1
  rw [Fintype.card_fin] at hfm_var
  have hmb_pt : ∀ ws : Fin B → (Ω × Ω') × (Fin 1 → Ω), jMBG ws = finiteMean ℝ (X · ws) :=
    fun ws ↦ by
      dsimp only [jMBG, X, g1]
      rw [jointOuterMiniBatchGrad_def, finiteMean_eq_inv_smul_sum, Fintype.card_fin]
  have hmb_mem : MemLp jMBG 2 μ :=
    ((memLp_finsetSum' Finset.univ fun j _ ↦ hX_mem j).const_smul
      (Fintype.card (Fin B) : ℝ)⁻¹).ae_eq
      (Eventually.of_forall fun ws ↦ by simp [hmb_pt ws, finiteMean_eq_inv_smul_sum])
  have hmb_mean : ∫ ws, jMBG ws ∂μ = gHat := by
    simp_rw [hmb_pt, finiteMean_eq_inv_smul_sum]
    rw [integral_smul, integral_finsetSum Finset.univ fun j _ ↦ (hX_mem j).integrable one_le_two]
    simp only [hX_mean, Finset.sum_const, Finset.card_fin, Fintype.card_fin,
      ← Nat.cast_smul_eq_nsmul ℝ]
    rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.2 hB.ne'), one_smul]
  simp_rw [← hmb_pt] at hfm_var; dsimp only [stepB]; rw [jointNestedSgdStepMeasure_def]
  exact ⟨hmb_mem, houter_int, hmb_mean,
    by linarith [integral_norm_sub_sq_of_mean hmb_mem hmb_mean]⟩

/-- Repaired second-moment bound for the joint `(ζ, ξ)`-minibatch outer gradient estimator. -/
theorem jointOuterMiniBatchGrad_second_moment_le [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ_eta] [CompleteSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x)) (hc : Measurable (Function.uncurry c))
    {etaHat : E → Ω → Ω' → ℝ}
    (heta_meas : ∀ x, Measurable (Function.uncurry (etaHat x)))
    (hinner_int : ∀ x ζ, Integrable
      (fun ω ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2) μ_eta)
    {ε : ℝ} (herr : ∀ x ζ, ∫ ω,
      innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2 ∂μ_eta ≤ (ε / G) ^ 2)
    (x : E) {B : ℕ} (hB : 0 < B) :
    ∫ ws, ‖jointOuterMiniBatchGrad lam beta ell gradEll c fStarDeriv etaHat x ws‖ ^ 2
        ∂jointNestedSgdStepMeasure P ν μ_eta B ≤
      (outerNoiseConst G M lam beta sigma delta + 10 * ε ^ 2) / B +
        ‖∫ p : Ω × Ω', outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1
          (etaHat x p.1 p.2) ∂(P.prod μ_eta)‖ ^ 2 :=
  (jointOuterMiniBatchGrad_moments hA1 hA2 hell hgradEll hc heta_meas hinner_int herr x
    hB).2.2.2

private lemma jointNestedSgdIterate_prefix_stronglyMeasurable
    [MeasurableSpace E] [BorelSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hell : ∀ x, Measurable (ell x)) (hgradEll : ∀ x, StronglyMeasurable (gradEll x))
    (hc : Measurable (Function.uncurry c)) {etaHat : E → Ω → Ω' → ℝ}
    (heta_meas : Measurable (fun q : E × Ω × Ω' ↦ etaHat q.1 q.2.1 q.2.2))
    (x₀ : E) (γ : ℝ) (B t : ℕ) :
    ∃ F : (Fin t → Fin B → (Ω × Ω') × (Fin 1 → Ω)) → E, StronglyMeasurable F ∧
      ∀ traj_ws : ℕ → Fin B → (Ω × Ω') × (Fin 1 → Ω),
        jointNestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ traj_ws t =
          F (fun i : Fin t ↦ traj_ws i.1) := by
  induction t with
  | zero => exact ⟨fun _ ↦ x₀, stronglyMeasurable_const, fun _ ↦ rfl⟩
  | succ t ih =>
    obtain ⟨F, hmF, hF⟩ := ih
    have hm_prev : StronglyMeasurable (fun u : Fin (t + 1) → Fin B → (Ω × Ω') × (Fin 1 → Ω) ↦
        F (fun i : Fin t ↦ u i.castSucc)) :=
      hmF.comp_measurable (Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc)
    exact ⟨fun u ↦ F (fun i : Fin t ↦ u i.castSucc) -
      γ • jointOuterMiniBatchGrad lam beta ell gradEll c fStarDeriv etaHat
        (F (fun i : Fin t ↦ u i.castSucc)) (u (Fin.last t)),
      hm_prev.sub ((stronglyMeasurable_jointStepGrad_comp hA1 hell hgradEll hc heta_meas
        hm_prev (measurable_pi_apply (Fin.last t))).const_smul γ),
      fun traj_ws ↦ by rw [jointNestedSgdIterate_succ, hF traj_ws]; rfl⟩

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] in
private lemma infinitePi_split_last_joint {α : Type*} [MeasurableSpace α]
    (μ0 : Measure α) [IsProbabilityMeasure μ0] (t : ℕ) :
    MeasurePreserving (fun ws : ℕ → α ↦ (ws t, fun i : Fin t ↦ ws i.1))
      (Measure.infinitePi (fun _ : ℕ ↦ μ0)) (μ0.prod (Measure.pi (fun _ : Fin t ↦ μ0))) := by
  let μfin : Measure (Fin (t + 1) → α) := Measure.pi (fun _ : Fin (t + 1) ↦ μ0)
  have hmp_restr : MeasurePreserving (fun ws : ℕ → α ↦ fun j : Fin (t + 1) ↦ ws j.1)
      (Measure.infinitePi (fun _ : ℕ ↦ μ0)) μfin := by
    refine ⟨Measurable.of_eval fun j ↦ measurable_pi_apply j.1,
      (Measure.pi_eq fun s hs ↦ ?_).symm⟩
    rw [Measure.map_apply (Measurable.of_eval fun j ↦ measurable_pi_apply j.1)
      (MeasurableSet.univ_pi hs)]
    have hpre : (fun ws : ℕ → α ↦ fun j : Fin (t + 1) ↦ ws j.1) ⁻¹' Set.univ.pi s =
        (((Finset.univ : Finset (Fin (t + 1))).image Fin.val : Set ℕ)).pi
          (fun n ↦ if h : n < t + 1 then s ⟨n, h⟩ else Set.univ) := by
      ext ws; simp only [Set.mem_preimage, Set.mem_pi, Set.mem_univ, forall_true_left,
        Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range]
      exact ⟨fun h n ⟨j, hj⟩ ↦ by subst hj; rw [dite_eq_left j.2]; exact h j,
        fun h j ↦ by have hj' := h j.1 ⟨j, rfl⟩; rwa [dite_eq_left j.2] at hj'⟩
    rw [hpre, Measure.infinitePi_pi _ fun n _ ↦ by
      split_ifs with h
      · exact hs ⟨n, h⟩
      · exact MeasurableSet.univ]
    rw [Finset.prod_image (fun a _ b _ hab ↦ Fin.ext hab)]
    exact Finset.prod_congr rfl fun j _ ↦ by rw [dite_eq_left j.2]
  rw [show (fun ws : ℕ → α ↦ (ws t, fun i : Fin t ↦ ws i.1)) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ α) (Fin.last t)) ∘
        (fun ws j ↦ ws j.1) from
    funext fun ws ↦ Prod.ext rfl (funext fun i ↦ by
      simp [MeasurableEquiv.piFinSuccAbove, Fin.init_def])]
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ μ0) (Fin.last t)).comp hmp_restr

private lemma norm_integral_gradPsi_le_joint [FiniteDimensional ℝ E] [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) (x : E) :
    ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x ∂P‖ ≤ G :=
  (norm_integral_le_integral_norm _).trans ((integral_mono (integrable_gradPsi hA1 x).norm
    (integrable_const G) fun ζ ↦ norm_gradPsi_le hA1 ζ x).trans_eq (by simp [probReal_univ]))

private lemma integrable_dualOuterObj_comp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    [FiniteDimensional ℝ E] [IsProbabilityMeasure P] [IsProbabilityMeasure ν] [IsFiniteMeasure μ]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    {Y : α → E} (hmY : StronglyMeasurable Y) (hY : MemLp Y 2 μ) :
    Integrable (fun a ↦ dualOuterObj P ν lam beta ell c fStar (Y a)) μ := by
  have hF_cont := (hasLipschitzGrad_dualOuterObj hA1).continuous
  let K := G ^ 2 * (lam * beta)⁻¹ * M + L; let f0 := |dualOuterObj P ν lam beta ell c fStar 0|
  have hY_sq := (memLp_two_iff_integrable_sq_norm hY.aestronglyMeasurable).1 hY
  refine (((integrable_const f0).add ((hY.integrable one_le_two).norm.const_mul G)).add
    (hY_sq.const_mul (K / 2))).mono' (hF_cont.comp_stronglyMeasurable hmY).aestronglyMeasurable
    (Eventually.of_forall fun a ↦ ?_)
  rw [Real.norm_eq_abs]
  have hd1 := dualOuterObj_descent_le hA1 0 (Y a); rw [sub_zero] at hd1
  have hd2 := dualOuterObj_descent_le hA1 (Y a) 0; rw [zero_sub, norm_neg] at hd2
  have hin1 := (abs_real_inner_le_norm
    (∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ 0 ∂P) (Y a)).trans
    (mul_le_mul_of_nonneg_right (norm_integral_gradPsi_le_joint hA1 0) (norm_nonneg _))
  have hin2 := (abs_real_inner_le_norm
    (∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (Y a) ∂P) (-(Y a))).trans
    (mul_le_mul_of_nonneg_right (norm_integral_gradPsi_le_joint hA1 (Y a)) (norm_nonneg _))
  rw [norm_neg] at hin2
  have habs : |dualOuterObj P ν lam beta ell c fStar (Y a) -
      dualOuterObj P ν lam beta ell c fStar 0| ≤ G * ‖Y a‖ + K / 2 * ‖Y a‖ ^ 2 :=
    abs_le.mpr ⟨by linarith [(abs_le.mp hin2).2], by linarith [(abs_le.mp hin1).2]⟩
  simp only [Pi.add_apply]; dsimp only [f0, K] at habs ⊢
  linarith [abs_sub_abs_le_abs_sub (dualOuterObj P ν lam beta ell c fStar (Y a))
    (dualOuterObj P ν lam beta ell c fStar 0)]

private lemma jointStep_memLp_and_descent [FiniteDimensional ℝ E] [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ_eta]
    [MeasurableSpace E] [BorelSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x)) (hc : Measurable (Function.uncurry c))
    {etaHat : E → Ω → Ω' → ℝ}
    (heta_meas : Measurable (fun q : E × Ω × Ω' ↦ etaHat q.1 q.2.1 q.2.2))
    (hinner_int : ∀ x ζ, Integrable
      (fun ω ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2) μ_eta)
    {ε : ℝ} (hε : 0 ≤ ε) (herr : ∀ x ζ, ∫ ω,
      innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2 ∂μ_eta ≤ (ε / G) ^ 2)
    {B : ℕ} (hB : 0 < B) {γ : ℝ} (hγ0 : 0 < γ)
    (hγK : γ ≤ (2 * (G ^ 2 * (lam * beta)⁻¹ * M + L))⁻¹) (x : E) :
    let stepB := jointNestedSgdStepMeasure P ν μ_eta B
    let gB : (Fin B → (Ω × Ω') × (Fin 1 → Ω)) → E :=
      jointOuterMiniBatchGrad lam beta ell gradEll c fStarDeriv etaHat x
    let K := G ^ 2 * (lam * beta)⁻¹ * M + L; let R1 := outerNoiseConst G M lam beta sigma delta
    MemLp gB 2 stepB ∧
      (∫ ws, ‖gB ws‖ ^ 2 ∂stepB ≤ (R1 + 10 * ε ^ 2) / B + (G + ε) ^ 2) ∧
      Integrable (fun ws ↦ dualOuterObj P ν lam beta ell c fStar (x - γ • gB ws)) stepB ∧
      γ / 4 * ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x ∂P‖ ^ 2 ≤
        (dualOuterObj P ν lam beta ell c fStar x -
          ∫ ws, dualOuterObj P ν lam beta ell c fStar (x - γ • gB ws) ∂stepB) +
        K * (R1 + 10 * ε ^ 2) * γ ^ 2 / (2 * B) + K * ε ^ 2 * γ ^ 2 + ε ^ 2 * γ := by
  intro stepB gB K R1
  obtain ⟨hl, hb, hL, hf, _⟩ := assumption1_iff.1 hA1
  have hG := (hasLipschitzSmoothLoss_iff.1 hL).1
  have hL_nn := (hasLipschitzSmoothLoss_iff.1 hL).2.1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1; have hK_pos : 0 < K := by positivity
  have heta_x : ∀ z, Measurable (Function.uncurry (etaHat z)) := fun z ↦
    heta_meas.comp (measurable_const.prodMk measurable_id)
  obtain ⟨hgB_mem, houter_int, hgB_mean, h2nd⟩ := jointOuterMiniBatchGrad_moments hA1 hA2 hell
    hgradEll hc heta_x hinner_int herr x hB
  have hgB_int := hgB_mem.integrable one_le_two
  have hgB_sq := (memLp_two_iff_integrable_sq_norm hgB_mem.aestronglyMeasurable).1 hgB_mem
  let gHat : E := ∫ p : Ω × Ω',
    outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2) ∂(P.prod μ_eta)
  let gradF := ∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x ∂P
  have herr_sq : ‖gradF - gHat‖ ^ 2 ≤ ε ^ 2 := by
    dsimp only [gradF, gHat]; rw [integral_prod _ houter_int]
    refine outer_grad_error_bound hA1 hε (aestronglyMeasurable_gradPsi hA1 x)
      houter_int.integral_prod_left.aestronglyMeasurable
      (Eventually.of_forall fun ζ ↦
        ((heta_x x).comp ((measurable_const (a := ζ)).prodMk measurable_id)).aemeasurable)
      (Eventually.of_forall fun ζ ↦ ?_) (Eventually.of_forall fun ζ ↦ herr x ζ)
    have hm_z : AEStronglyMeasurable
        (fun ω : Ω' ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω)) μ_eta :=
      ((hasLipschitzGrad_dualInnerObj (P := P) hA1 ζ x).continuous_grad.measurable.comp
        ((heta_x x).comp
          ((measurable_const (a := ζ)).prodMk measurable_id))).aestronglyMeasurable
    exact (memLp_two_iff_integrable_sq_norm hm_z).2
      (by simpa only [Real.norm_eq_abs, sq_abs] using hinner_int x ζ)
  have herr_lin : ‖gradF - gHat‖ ≤ ε := by nlinarith [herr_sq, norm_nonneg (gradF - gHat)]
  have hgPsi_le := norm_integral_gradPsi_le_joint hA1 x
  have hgHat_norm : ‖gHat‖ ≤ G + ε := by
    have htri := norm_le_norm_sub_add gHat gradF; rw [norm_sub_rev] at htri; linarith
  have hunif_2nd : ∫ ws, ‖gB ws‖ ^ 2 ∂stepB ≤ (R1 + 10 * ε ^ 2) / B + (G + ε) ^ 2 := by
    have hu := pow_le_pow_left₀ (norm_nonneg _) hgHat_norm 2
    dsimp only [stepB, gB, R1, gHat] at h2nd hu ⊢; linarith
  have hm_gB := stronglyMeasurable_jointStepGrad_comp hA1 hell hgradEll hc heta_meas
    (stronglyMeasurable_const (b := x)) (measurable_id (α := Fin B → (Ω × Ω') × (Fin 1 → Ω)))
  have hF_int : Integrable (fun ws ↦ dualOuterObj P ν lam beta ell c fStar (x - γ • gB ws))
      stepB := integrable_dualOuterObj_comp hA1
    (stronglyMeasurable_const.sub (hm_gB.const_smul γ))
    ((memLp_const x).sub (hgB_mem.const_smul γ))
  refine ⟨hgB_mem, hunif_2nd, hF_int, ?_⟩
  have hinner_g : Integrable (fun ws ↦ ⟪gradF, gB ws⟫) stepB :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) gradF).integrable_comp hgB_int
  have hlin : Integrable
      (fun ws ↦ dualOuterObj P ν lam beta ell c fStar x - γ * ⟪gradF, gB ws⟫) stepB :=
    (integrable_const _).sub (hinner_g.const_mul γ)
  have hmono := integral_mono hF_int (hlin.add (hgB_sq.const_mul (K / 2 * γ ^ 2))) fun ws ↦ by
    have hd := dualOuterObj_descent_le hA1 x (x - γ • gB ws)
    rw [sub_sub_cancel_left, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hγ0.le] at hd
    dsimp only [Pi.add_apply, K, gradF] at hd ⊢
    linarith [show (γ * ‖gB ws‖) ^ 2 = γ ^ 2 * ‖gB ws‖ ^ 2 by ring]
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add hlin (hgB_sq.const_mul (K / 2 * γ ^ 2)),
    integral_sub (integrable_const _) (hinner_g.const_mul γ),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_inner hgB_int] at hmono
  dsimp only [gB, stepB] at hmono; rw [hgB_mean] at hmono
  have hgHat_sq : ‖gHat‖ ^ 2 ≤ 2 * ε ^ 2 + 2 * ‖gradF‖ ^ 2 := by
    have htri := norm_le_norm_sub_add gHat gradF; rw [norm_sub_rev] at htri
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖gradF - gHat‖ - ‖gradF‖)]
  have hinner_lb : ‖gradF‖ ^ 2 - ε * ‖gradF‖ ≤ ⟪gradF, gHat⟫ := by
    have hsplit : ⟪gradF, gHat⟫ = ‖gradF‖ ^ 2 - ⟪gradF, gradF - gHat⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]; ring
    linarith [(real_inner_le_norm gradF (gradF - gHat)).trans
      (mul_le_mul_of_nonneg_left herr_lin (norm_nonneg _))]
  have hKγ : K * γ ^ 2 ≤ γ / 2 := by
    have h := mul_le_mul_of_nonneg_left hγK (by positivity : 0 ≤ 2 * K)
    rw [mul_inv_cancel₀ (by positivity)] at h; nlinarith [hγ0.le]
  have hquad_step : K / 2 * γ ^ 2 * ∫ ws, ‖gB ws‖ ^ 2 ∂stepB ≤
      K * (R1 + 10 * ε ^ 2) * γ ^ 2 / (2 * B) + K * ε ^ 2 * γ ^ 2 + K * γ ^ 2 * ‖gradF‖ ^ 2 :=
    calc K / 2 * γ ^ 2 * ∫ ws, ‖gB ws‖ ^ 2 ∂stepB
        ≤ K / 2 * γ ^ 2 * ((R1 + 10 * ε ^ 2) / B + ‖gHat‖ ^ 2) :=
          mul_le_mul_of_nonneg_left h2nd (by positivity)
      _ ≤ K / 2 * γ ^ 2 * ((R1 + 10 * ε ^ 2) / B + (2 * ε ^ 2 + 2 * ‖gradF‖ ^ 2)) := by gcongr
      _ = K * (R1 + 10 * ε ^ 2) * γ ^ 2 / (2 * B) + K * ε ^ 2 * γ ^ 2 +
            K * γ ^ 2 * ‖gradF‖ ^ 2 := by ring
  dsimp only [gB, stepB] at hquad_step
  linarith [show -(γ * ⟪gradF, gHat⟫) ≤ -γ * ‖gradF‖ ^ 2 + γ * ε * ‖gradF‖ by nlinarith [hγ0.le],
    show γ / 4 * ‖gradF‖ ^ 2 ≤ γ / 2 * ‖gradF‖ ^ 2 - γ * ε * ‖gradF‖ + ε ^ 2 * γ by
      nlinarith [sq_nonneg (‖gradF‖ - 2 * ε), hγ0.le],
    show (K * γ ^ 2 - γ) * ‖gradF‖ ^ 2 ≤ -(γ / 2 * ‖gradF‖ ^ 2) by nlinarith [sq_nonneg ‖gradF‖]]

private lemma jointIterate_memLp_and_descent [FiniteDimensional ℝ E] [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ_eta]
    [MeasurableSpace E] [BorelSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x)) (hc : Measurable (Function.uncurry c))
    {etaHat : E → Ω → Ω' → ℝ}
    (heta_meas : Measurable (fun q : E × Ω × Ω' ↦ etaHat q.1 q.2.1 q.2.2))
    (hinner_int : ∀ x ζ, Integrable
      (fun ω ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2) μ_eta)
    {ε : ℝ} (hε : 0 ≤ ε) (herr : ∀ x ζ, ∫ ω,
      innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2 ∂μ_eta ≤ (ε / G) ^ 2)
    (x₀ : E) {B : ℕ} (hB : 0 < B) {γ : ℝ} (hγ0 : 0 < γ)
    (hγK : γ ≤ (2 * (G ^ 2 * (lam * beta)⁻¹ * M + L))⁻¹) (t : ℕ) :
    let traj := jointNestedSgdTrajMeasure P ν μ_eta B
    let X := jointNestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ
    let K := G ^ 2 * (lam * beta)⁻¹ * M + L; let R1 := outerNoiseConst G M lam beta sigma delta
    Integrable (fun traj_ws ↦ dualOuterObj P ν lam beta ell c fStar (X traj_ws t)) traj ∧
      γ / 4 * ∫ traj_ws,
          ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X traj_ws t) ∂P‖ ^ 2 ∂traj ≤
        (∫ traj_ws, dualOuterObj P ν lam beta ell c fStar (X traj_ws t) ∂traj -
          ∫ traj_ws, dualOuterObj P ν lam beta ell c fStar (X traj_ws (t + 1)) ∂traj) +
        K * (R1 + 10 * ε ^ 2) * γ ^ 2 / (2 * B) + K * ε ^ 2 * γ ^ 2 + ε ^ 2 * γ := by
  intro traj X K R1
  let stepB := jointNestedSgdStepMeasure P ν μ_eta B
  have hjs := jointStep_memLp_and_descent hA1 hA2 hell hgradEll hc heta_meas
    hinner_int hε herr hB hγ0 hγK
  have hF_cont := (hasLipschitzGrad_dualOuterObj hA1).continuous
  have hgrad_cont := (hasLipschitzGrad_dualOuterObj hA1).continuous_grad
  have hmem_all : ∀ k : ℕ, MemLp (fun traj_ws ↦ X traj_ws k) 2 traj := fun k ↦ by
    induction k with
    | zero => simpa [X] using memLp_const x₀
    | succ k ih =>
      obtain ⟨F, hmF, hF⟩ := jointNestedSgdIterate_prefix_stronglyMeasurable hA1 hell hgradEll hc
        heta_meas x₀ γ B k
      have hmp := infinitePi_split_last_joint stepB k
      let Gstep : (Fin B → (Ω × Ω') × (Fin 1 → Ω)) ×
          (Fin k → Fin B → (Ω × Ω') × (Fin 1 → Ω)) → E :=
        fun q ↦ jointOuterMiniBatchGrad lam beta ell gradEll c fStarDeriv etaHat (F q.2) q.1
      have hmG : StronglyMeasurable Gstep :=
        stronglyMeasurable_jointStepGrad_comp hA1 hell hgradEll hc heta_meas
          (hmF.comp_measurable measurable_snd) measurable_fst
      have hG_sq : Integrable (fun q ↦ ‖Gstep q‖ ^ 2)
          (stepB.prod (Measure.pi (fun _ : Fin k ↦ stepB))) := by
        rw [integrable_prod_iff' (hmG.norm.measurable.pow_const 2).aestronglyMeasurable]
        refine ⟨Eventually.of_forall fun u ↦ (memLp_two_iff_integrable_sq_norm
            (hjs (F u)).1.aestronglyMeasurable).1 (hjs (F u)).1,
          (integrable_const ((R1 + 10 * ε ^ 2) / B + (G + ε) ^ 2)).mono'
            ((hmG.norm.measurable.pow_const 2).norm.stronglyMeasurable.integral_prod_left
              |>.aestronglyMeasurable) (Eventually.of_forall fun u ↦ ?_)⟩
        simp only [Real.norm_of_nonneg (sq_nonneg _),
          Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
        exact (hjs (F u)).2.1
      have hcomp := ((memLp_two_iff_integrable_sq_norm hmG.aestronglyMeasurable).2
        hG_sq).comp_measurePreserving hmp
      have hfg : (Gstep ∘ fun traj_ws ↦ (traj_ws k, fun i : Fin k ↦ traj_ws i.1)) =
          fun traj_ws ↦ jointOuterMiniBatchGrad lam beta ell gradEll c fStarDeriv etaHat
            (X traj_ws k) (traj_ws k) :=
        funext fun traj_ws ↦ by dsimp only [Function.comp_apply, Gstep, X]; rw [hF traj_ws]
      have hG_mem : MemLp (fun traj_ws ↦ jointOuterMiniBatchGrad lam beta ell gradEll c fStarDeriv
          etaHat (X traj_ws k) (traj_ws k)) 2 traj := by
        dsimp only [traj]; rw [jointNestedSgdTrajMeasure_def]; rwa [hfg] at hcomp
      exact (ih.sub (hG_mem.const_smul γ)).ae_eq (Eventually.of_forall fun ws ↦
        (jointNestedSgdIterate_succ lam beta ell gradEll c fStarDeriv etaHat x₀ γ ws k).symm)
  have hint_F : ∀ k : ℕ, Integrable
      (fun traj_ws ↦ dualOuterObj P ν lam beta ell c fStar (X traj_ws k)) traj := fun k ↦ by
    obtain ⟨F, hmF, hF⟩ := jointNestedSgdIterate_prefix_stronglyMeasurable hA1 hell hgradEll hc
      heta_meas x₀ γ B k
    have hmX : StronglyMeasurable (fun traj_ws ↦ X traj_ws k) := by
      rw [show (fun traj_ws ↦ X traj_ws k) = fun traj_ws ↦ F (fun i : Fin k ↦ traj_ws i.1) from
        funext hF]
      exact hmF.comp_measurable (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)
    exact integrable_dualOuterObj_comp hA1 hmX (hmem_all k)
  refine ⟨hint_F t, ?_⟩
  obtain ⟨F, hmF, hF⟩ := jointNestedSgdIterate_prefix_stronglyMeasurable hA1 hell hgradEll hc
    heta_meas x₀ γ B t
  have hmp := infinitePi_split_last_joint stepB t
  let μfin := Measure.pi (fun _ : Fin t ↦ stepB)
  have hmp_init : MeasurePreserving
      (fun traj_ws : ℕ → Fin B → (Ω × Ω') × (Fin 1 → Ω) ↦ fun i : Fin t ↦ traj_ws i.1)
      traj μfin := by
    dsimp only [traj]; rw [jointNestedSgdTrajMeasure_def]
    exact (measurePreserving_snd (μ := stepB) (ν := μfin)).comp hmp
  have h_pref : ∀ (ψ : (Fin t → Fin B → (Ω × Ω') × (Fin 1 → Ω)) → ℝ), Measurable ψ →
      (∫ traj_ws, ψ (fun i : Fin t ↦ traj_ws i.1) ∂traj) = ∫ u, ψ u ∂μfin := fun ψ hmψ ↦ by
    rw [← hmp_init.map_eq, integral_map hmp_init.measurable.aemeasurable hmψ.aestronglyMeasurable]
  have hgrad_int : Integrable (fun u ↦
      ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (F u) ∂P‖ ^ 2) μfin :=
    (integrable_const (G ^ 2)).mono'
      ((hgrad_cont.comp_stronglyMeasurable hmF).norm.measurable.pow_const
        2).aestronglyMeasurable
      (Eventually.of_forall fun u ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (norm_nonneg _) (norm_integral_gradPsi_le_joint hA1 (F u)) 2)
  have hFt_int : Integrable (fun u ↦ dualOuterObj P ν lam beta ell c fStar (F u)) μfin := by
    rw [← hmp_init.map_eq]
    exact (integrable_map_measure (hF_cont.comp_stronglyMeasurable hmF).aestronglyMeasurable
      hmp_init.measurable.aemeasurable).mpr ((hint_F t).congr (Eventually.of_forall fun ws ↦ by
        dsimp only [Function.comp_apply, X]; rw [hF ws]))
  let Φ : (Fin B → (Ω × Ω') × (Fin 1 → Ω)) ×
      (Fin t → Fin B → (Ω × Ω') × (Fin 1 → Ω)) → ℝ := fun q ↦
    dualOuterObj P ν lam beta ell c fStar
      (F q.2 - γ • jointOuterMiniBatchGrad lam beta ell gradEll c fStarDeriv etaHat (F q.2) q.1)
  have hmΦ : Measurable Φ := (hF_cont.comp_stronglyMeasurable ((hmF.comp_measurable
    measurable_snd).sub ((stronglyMeasurable_jointStepGrad_comp hA1 hell hgradEll hc heta_meas
      (hmF.comp_measurable measurable_snd) measurable_fst).const_smul γ))).measurable
  have hΦ_int : Integrable Φ (stepB.prod μfin) := by
    rw [← hmp.map_eq]
    refine (integrable_map_measure hmΦ.aestronglyMeasurable hmp.measurable.aemeasurable).mpr ?_
    have hint1 := hint_F (t + 1); dsimp only [traj] at hint1
    rw [jointNestedSgdTrajMeasure_def] at hint1
    exact hint1.congr (Eventually.of_forall fun ws ↦ by
      dsimp only [Function.comp_apply, Φ, X]; rw [jointNestedSgdIterate_succ, hF ws])
  have h_eq1 : ∫ traj_ws,
      ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X traj_ws t) ∂P‖ ^ 2 ∂traj =
      ∫ u, ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (F u) ∂P‖ ^ 2 ∂μfin :=
    (integral_congr_ae (Eventually.of_forall fun ws ↦ by dsimp [X]; rw [hF ws])).trans
      (h_pref _ ((hgrad_cont.comp_stronglyMeasurable hmF).norm.measurable.pow_const 2))
  have h_eq2 : ∫ traj_ws, dualOuterObj P ν lam beta ell c fStar (X traj_ws t) ∂traj =
      ∫ u, dualOuterObj P ν lam beta ell c fStar (F u) ∂μfin :=
    (integral_congr_ae (Eventually.of_forall fun ws ↦ by dsimp [X]; rw [hF ws])).trans
      (h_pref _ (hF_cont.comp_stronglyMeasurable hmF).measurable)
  have h_eq3 : ∫ traj_ws, dualOuterObj P ν lam beta ell c fStar (X traj_ws (t + 1)) ∂traj =
      ∫ u, ∫ ws, Φ (ws, u) ∂stepB ∂μfin := by
    have h1 : ∫ traj_ws, Φ (traj_ws t, fun i : Fin t ↦ traj_ws i.1) ∂traj =
        ∫ q, Φ q ∂(stepB.prod μfin) := by
      dsimp only [traj]; rw [jointNestedSgdTrajMeasure_def, ← hmp.map_eq,
        integral_map hmp.measurable.aemeasurable hmΦ.aestronglyMeasurable]
    rw [integral_prod_symm _ hΦ_int] at h1
    exact (integral_congr_ae (Eventually.of_forall fun ws ↦ by
      dsimp only [Φ, X]; rw [jointNestedSgdIterate_succ, hF ws])).trans h1
  rw [h_eq1, h_eq2, h_eq3]
  let c_err := K * (R1 + 10 * ε ^ 2) * γ ^ 2 / (2 * B) + K * ε ^ 2 * γ ^ 2 + ε ^ 2 * γ
  have hmono := integral_mono (hgrad_int.const_mul (γ / 4))
    ((hFt_int.sub hΦ_int.integral_prod_right).add (integrable_const c_err)) fun u ↦ by
      have hd := (hjs (F u)).2.2.2
      dsimp only [Pi.add_apply, Pi.sub_apply, Φ, stepB, c_err, K, R1] at hd ⊢; linarith
  dsimp only [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add (hFt_int.sub hΦ_int.integral_prod_right)
    (integrable_const c_err)] at hmono
  simp_rw [Pi.sub_apply] at hmono
  rw [integral_sub hFt_int hΦ_int.integral_prod_right, integral_const, probReal_univ, one_smul]
    at hmono
  dsimp only [c_err] at hmono; linarith

/-- One-step expected descent-variance inequality for joint `(ζ, ξ)`-minibatch nested SGD. -/
theorem jointNestedSgd_one_step_descent [FiniteDimensional ℝ E] [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ_eta]
    [MeasurableSpace E] [BorelSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x)) (hc : Measurable (Function.uncurry c))
    {etaHat : E → Ω → Ω' → ℝ}
    (heta_meas : Measurable (fun q : E × Ω × Ω' ↦ etaHat q.1 q.2.1 q.2.2))
    (hinner_int : ∀ x ζ, Integrable
      (fun ω ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2) μ_eta)
    {ε : ℝ} (hε : 0 ≤ ε) (herr : ∀ x ζ, ∫ ω,
      innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2 ∂μ_eta ≤ (ε / G) ^ 2)
    (x₀ : E) {B : ℕ} (hB : 0 < B) {γ : ℝ} (hγ0 : 0 < γ)
    (hγK : γ ≤ (2 * (G ^ 2 * (lam * beta)⁻¹ * M + L))⁻¹) (t : ℕ) :
    let traj := jointNestedSgdTrajMeasure P ν μ_eta B
    let X := jointNestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ
    let K := G ^ 2 * (lam * beta)⁻¹ * M + L; let R1 := outerNoiseConst G M lam beta sigma delta
    γ / 4 * ∫ traj_ws,
        ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X traj_ws t) ∂P‖ ^ 2 ∂traj ≤
      (∫ traj_ws, dualOuterObj P ν lam beta ell c fStar (X traj_ws t) ∂traj -
        ∫ traj_ws, dualOuterObj P ν lam beta ell c fStar (X traj_ws (t + 1)) ∂traj) +
      K * (R1 + 10 * ε ^ 2) * γ ^ 2 / (2 * B) + K * ε ^ 2 * γ ^ 2 + ε ^ 2 * γ :=
  (jointIterate_memLp_and_descent hA1 hA2 hell hgradEll hc heta_meas
    hinner_int hε herr x₀ hB hγ0 hγK t).2

/-- Stationarity convergence `7 * ε^2 + 5 * ε^4` for joint `(ζ, ξ)`-minibatch nested SGD. -/
theorem jointNestedSgd_convergence [FiniteDimensional ℝ E] [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν] [IsProbabilityMeasure μ_eta]
    [MeasurableSpace E] [BorelSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x)) (hc : Measurable (Function.uncurry c))
    {etaHat : E → Ω → Ω' → ℝ}
    (heta_meas : Measurable (fun q : E × Ω × Ω' ↦ etaHat q.1 q.2.1 q.2.2))
    (hinner_int : ∀ x ζ, Integrable
      (fun ω ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2) μ_eta)
    {ε Δ : ℝ} (hε : 0 < ε) (herr : ∀ x ζ, ∫ ω,
      innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2 ∂μ_eta ≤ (ε / G) ^ 2)
    (x₀ : E) (hΔ : ∀ y : E, dualOuterObj P ν lam beta ell c fStar x₀ -
      dualOuterObj P ν lam beta ell c fStar y ≤ Δ)
    {B : ℕ} (hB_large : (ε ^ 2)⁻¹ ≤ B) {T : ℕ} (hT1 : 1 ≤ T)
    (hT_R1 : 8 * Δ * (G ^ 2 * (lam * beta)⁻¹ * M + L) *
      outerNoiseConst G M lam beta sigma delta / ε ^ 2 ≤ T)
    (hT_K : 16 * Δ * (G ^ 2 * (lam * beta)⁻¹ * M + L) / ε ^ 2 ≤ T) :
    let K := G ^ 2 * (lam * beta)⁻¹ * M + L; let R1 := outerNoiseConst G M lam beta sigma delta
    let γ := min (2 * K * R1)⁻¹ (4 * K)⁻¹
    let traj := jointNestedSgdTrajMeasure P ν μ_eta B
    let X := jointNestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ traj_ws, ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X traj_ws t) ∂P‖ ^ 2
          ∂traj ≤ 7 * ε ^ 2 + 5 * ε ^ 4 := by
  intro K R1 γ traj X
  obtain ⟨hl, hb, hL, hf, _⟩ := assumption1_iff.1 hA1
  have hG := (hasLipschitzSmoothLoss_iff.1 hL).1
  have hL_nn := (hasLipschitzSmoothLoss_iff.1 hL).2.1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1; obtain ⟨hsig, hdel, _⟩ := assumption2_iff.1 hA2
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hR1_pos : 0 < R1 := by dsimp only [R1]; rw [outerNoiseConst_def]; positivity
  have hB : 0 < B := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hB_large)
  have hB_inv : (B : ℝ)⁻¹ ≤ ε ^ 2 := inv_le_of_inv_le₀ (by positivity) hB_large
  have hγ0 : 0 < γ := lt_min (by positivity) (by positivity)
  have hγK : γ ≤ (2 * K)⁻¹ := (min_le_right _ _).trans (inv_anti₀ (by positivity) (by linarith))
  let G_exp : ℕ → ℝ := fun t ↦ ∫ traj_ws,
    ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X traj_ws t) ∂P‖ ^ 2 ∂traj
  let F_exp : ℕ → ℝ := fun t ↦
    ∫ traj_ws, dualOuterObj P ν lam beta ell c fStar (X traj_ws t) ∂traj
  let c_step := K * R1 * ε ^ 2 * γ ^ 2 / 2 + K * ε ^ 2 * γ ^ 2 + 5 * K * ε ^ 4 * γ ^ 2 + ε ^ 2 * γ
  have hc_step_ge : K * (R1 + 10 * ε ^ 2) * γ ^ 2 / (2 * B) + K * ε ^ 2 * γ ^ 2 + ε ^ 2 * γ ≤
      c_step := by
    have h2 := mul_le_mul_of_nonneg_left hB_inv
      (by positivity : 0 ≤ K * (R1 + 10 * ε ^ 2) * γ ^ 2 / 2)
    dsimp only [c_step]; linarith [show K * (R1 + 10 * ε ^ 2) * γ ^ 2 / (2 * B) =
      (K * (R1 + 10 * ε ^ 2) * γ ^ 2 / 2) * (B : ℝ)⁻¹ by ring]
  have hsum : γ / 4 * ∑ t ∈ Finset.range T, G_exp t ≤ (F_exp 0 - F_exp T) + (T : ℝ) * c_step := by
    rw [Finset.mul_sum]
    calc ∑ t ∈ Finset.range T, γ / 4 * G_exp t
        ≤ ∑ t ∈ Finset.range T, ((F_exp t - F_exp (t + 1)) + c_step) :=
          Finset.sum_le_sum fun t _ ↦ by
            have hd := jointNestedSgd_one_step_descent hA1 hA2 hell hgradEll hc heta_meas
              hinner_int hε.le herr x₀ hB hγ0 hγK t
            dsimp only [G_exp, F_exp, traj, X, K, R1] at hd ⊢; linarith
      _ = (F_exp 0 - F_exp T) + (T : ℝ) * c_step := by
          rw [Finset.sum_add_distrib, Finset.sum_range_sub' F_exp T, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
  have hF0 : F_exp 0 = dualOuterObj P ν lam beta ell c fStar x₀ := by
    simp [F_exp, X, probReal_univ]
  have hFT : dualOuterObj P ν lam beta ell c fStar x₀ - F_exp T ≤ Δ := by
    have hintT := (jointIterate_memLp_and_descent hA1 hA2 hell hgradEll hc heta_meas
      hinner_int hε.le herr x₀ hB hγ0 hγK T).1
    have hm := integral_mono (integrable_const (dualOuterObj P ν lam beta ell c fStar x₀ - Δ))
      hintT fun traj_ws ↦ by linarith [hΔ (X traj_ws T)]
    simp only [F_exp, integral_const, probReal_univ, one_smul] at hm ⊢; linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hmul : (4 / (γ * T)) * (γ / 4 * ∑ t ∈ Finset.range T, G_exp t) ≤
      (4 / (γ * T)) * (Δ + (T : ℝ) * c_step) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hγne := hγ0.ne'; have hTne := hT_pos.ne'; have hKne := hK_pos.ne'; have hRne := hR1_pos.ne'
  rw [show (4 / (γ * T)) * (γ / 4 * ∑ t ∈ Finset.range T, G_exp t) =
        (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, G_exp t by field_simp,
      show (4 / (γ * T)) * (Δ + (T : ℝ) * c_step) =
        4 * Δ / (γ * T) + 2 * K * R1 * ε ^ 2 * γ + 4 * K * ε ^ 2 * γ +
          20 * K * ε ^ 4 * γ + 4 * ε ^ 2 by dsimp only [c_step]; field_simp; ring] at hmul
  have hterm2 : 2 * K * R1 * ε ^ 2 * γ ≤ ε ^ 2 :=
    (mul_le_mul_of_nonneg_left (min_le_left _ _) (by positivity)).trans_eq (by field_simp)
  have hterm3 : 4 * K * ε ^ 2 * γ ≤ ε ^ 2 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp)
  have hterm4 : 20 * K * ε ^ 4 * γ ≤ 5 * ε ^ 4 :=
    (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)).trans_eq (by field_simp; ring)
  have hterm1 : 4 * Δ / (γ * T) ≤ ε ^ 2 := by
    rw [div_le_iff₀ (by positivity), show ε ^ 2 * (γ * (T : ℝ)) = ((T : ℝ) * ε ^ 2) * γ by ring]
    dsimp only [γ]; rw [mul_min_of_nonneg _ _ (by positivity), le_min_iff]
    refine ⟨?_, ?_⟩
    · have hm1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).1 hT_R1)
        (by positivity : 0 ≤ (2 * K * R1)⁻¹)
      linarith [show (2 * K * R1)⁻¹ * (8 * Δ * K * R1) = 4 * Δ by field_simp; ring,
        show (2 * K * R1)⁻¹ * ((T : ℝ) * ε ^ 2) = (T : ℝ) * ε ^ 2 * (2 * K * R1)⁻¹ by ring]
    · have hm1 := mul_le_mul_of_nonneg_left ((div_le_iff₀ (by positivity)).1 hT_K)
        (by positivity : 0 ≤ (4 * K)⁻¹)
      linarith [show (4 * K)⁻¹ * (16 * Δ * K) = 4 * Δ by field_simp; ring,
        show (4 * K)⁻¹ * ((T : ℝ) * ε ^ 2) = (T : ℝ) * ε ^ 2 * (4 * K)⁻¹ by ring]
  dsimp only [G_exp] at hmul; linarith

/-- End-to-end `7 * ε^2 + 5 * ε^4` stationarity guarantee in `O(ε^(-4))` total iterations. -/
theorem jointNestedSgd_end_to_end [FiniteDimensional ℝ E] [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x)) (hc : Measurable (Function.uncurry c))
    (η₀ : ℝ) {ε Δ deltaHat : ℝ} (hε : 0 < ε)
    (hΔ_in : ∀ x ζ, dualInnerObj ν lam beta ell c fStar ζ x η₀ -
      dualPsi ν lam beta ell c fStar ζ x ≤ deltaHat)
    (x₀ : E) (hΔ_out : ∀ y : E, dualOuterObj P ν lam beta ell c fStar x₀ -
      dualOuterObj P ν lam beta ell c fStar y ≤ Δ)
    {B B' D T : ℕ} (hB_large : (ε ^ 2)⁻¹ ≤ B)
    (hB'_large : G ^ (-2 : ℤ) * (ε / G) ^ (-2 : ℤ) ≤ B') (hD1 : 1 ≤ D)
    (hD_small : 4 * deltaHat * (M * (lam * beta)⁻¹) * G ^ 2 / ε ^ 2 ≤ D)
    (hD_large : 8 * deltaHat * (M * (lam * beta)⁻¹) *
      (2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)) *
      G ^ 4 / ε ^ 2 ≤ D) (hT1 : 1 ≤ T)
    (hT_R1 : 8 * Δ * (G ^ 2 * (lam * beta)⁻¹ * M + L) *
      outerNoiseConst G M lam beta sigma delta / ε ^ 2 ≤ T)
    (hT_K : 16 * Δ * (G ^ 2 * (lam * beta)⁻¹ * M + L) / ε ^ 2 ≤ T) :
    let K' := M * (lam * beta)⁻¹; let K := G ^ 2 * (lam * beta)⁻¹ * M + L
    let R2 := 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)
    let R1 := outerNoiseConst G M lam beta sigma delta
    let α := min K'⁻¹ (2 * K' * R2 * G ^ 2)⁻¹; let γ := min (2 * K * R1)⁻¹ (4 * K)⁻¹
    let μ_eta := alg1OutputMeasure ν D B'
    let etaHat := alg1Estimator lam beta ell c fStarDeriv (fun _ _ ↦ η₀) α (B' := B')
    let traj := jointNestedSgdTrajMeasure P ν μ_eta B
    let X := jointNestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ traj_ws, ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X traj_ws t) ∂P‖ ^ 2
          ∂traj ≤ 7 * ε ^ 2 + 5 * ε ^ 4 := by
  intro K' K R2 R1 α γ μ_eta etaHat traj X
  have : NeZero D := ⟨by omega⟩
  have hG : 0 < G := (hasLipschitzSmoothLoss_iff.1 (assumption1_iff.1 hA1).2.2.1).1
  have hB'_pos : 0 < B' := Nat.cast_pos.1 (lt_of_lt_of_le (by positivity) hB'_large)
  let : MeasurableSpace E := borel E; have : BorelSpace E := ⟨rfl⟩
  exact jointNestedSgd_convergence hA1 hA2 hell hgradEll hc
    (measurable_alg1Estimator_joint hA1 hell hc (fun _ ↦ continuous_const)
      (fun _ ↦ measurable_const) α)
    (integrable_innerGradExact_alg1Estimator_sq hA1 hA2 hell hc (fun _ _ ↦ η₀) α D B')
    hε (innerGradExact_alg1Estimator_sq_le_of_large_batch hA1 hA2 hell hc η₀ hε hΔ_in hB'_pos
      hB'_large hD1 hD_small hD_large)
    x₀ hΔ_out hB_large hT1 hT_R1 hT_K

/-- End-to-end repaired total iteration complexity bound `T * D = O(ε^(-4))` for `0 < ε ≤ 1`:
setting `B = ⌈ε⁻²⌉`, `B' = ⌈G⁻² (ε / G)⁻²⌉`, `T = max 1 ⌈max(8 Δ K R_1 ε⁻², 16 Δ K ε⁻²)⌉`, and
`D = max 1 ⌈max(4 Δ̂ K' G² ε⁻², 8 Δ̂ K' R_2 G⁴ ε⁻²)⌉` achieves `7 * ε^2 + 5 * ε^4` stationarity
in at most `(max(8 Δ K R_1, 16 Δ K) + 1) * (max(4 Δ̂ K' G², 8 Δ̂ K' R_2 G⁴) + 1) * ε^(-4)` total
outer-times-inner iterations. -/
theorem jointNestedSgd_total_iteration_complexity [FiniteDimensional ℝ E] [IsProbabilityMeasure P]
    [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c) (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x)) (hc : Measurable (Function.uncurry c))
    (η₀ : ℝ) {ε Δ deltaHat : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (hΔ_in : ∀ x ζ, dualInnerObj ν lam beta ell c fStar ζ x η₀ -
      dualPsi ν lam beta ell c fStar ζ x ≤ deltaHat)
    (x₀ : E) (hΔ_out : ∀ y : E, dualOuterObj P ν lam beta ell c fStar x₀ -
      dualOuterObj P ν lam beta ell c fStar y ≤ Δ) :
    let K' := M * (lam * beta)⁻¹; let K := G ^ 2 * (lam * beta)⁻¹ * M + L
    let R2 := 2 * M ^ 2 * (lam * beta) ^ (-2 : ℤ) * (sigma ^ 2 + lam ^ 2 * delta ^ 2)
    let R1 := outerNoiseConst G M lam beta sigma delta
    let B : ℕ := Nat.ceil ((ε ^ 2)⁻¹)
    let B' : ℕ := Nat.ceil (G ^ (-2 : ℤ) * (ε / G) ^ (-2 : ℤ))
    let T : ℕ := max 1 (Nat.ceil (max (8 * Δ * K * R1 / ε ^ 2) (16 * Δ * K / ε ^ 2)))
    let D : ℕ := max 1 (Nat.ceil
      (max (4 * deltaHat * K' * G ^ 2 / ε ^ 2) (8 * deltaHat * K' * R2 * G ^ 4 / ε ^ 2)))
    let α := min K'⁻¹ (2 * K' * R2 * G ^ 2)⁻¹; let γ := min (2 * K * R1)⁻¹ (4 * K)⁻¹
    let μ_eta := alg1OutputMeasure ν D B'
    let etaHat := alg1Estimator lam beta ell c fStarDeriv (fun _ _ ↦ η₀) α (B' := B')
    let traj := jointNestedSgdTrajMeasure P ν μ_eta B
    let X := jointNestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ traj_ws, ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X traj_ws t) ∂P‖ ^ 2
          ∂traj ≤ 7 * ε ^ 2 + 5 * ε ^ 4) ∧
    (((T * D : ℕ) : ℝ) ≤ (max (8 * Δ * K * R1) (16 * Δ * K) + 1) *
      (max (4 * deltaHat * K' * G ^ 2) (8 * deltaHat * K' * R2 * G ^ 4) + 1) * ε ^ (-4 : ℤ)) := by
  intro K' K R2 R1 B B' T D α γ μ_eta etaHat traj X
  obtain ⟨hl, hb, hL, hf, _⟩ := assumption1_iff.1 hA1
  have hG := (hasLipschitzSmoothLoss_iff.1 hL).1
  have hL_nn := (hasLipschitzSmoothLoss_iff.1 hL).2.1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1
  obtain ⟨hsig, hdel, _⟩ := assumption2_iff.1 hA2
  have hΔ0 : 0 ≤ Δ := by simpa only [sub_self] using hΔ_out x₀
  have hΔhat0 : 0 ≤ deltaHat := by
    have ⟨ζ₀⟩ : Nonempty Ω := by_contra fun h ↦ by
      rw [not_nonempty_iff] at h
      have h1 : (1 : ℝ≥0∞) = 0 := by
        calc (1 : ℝ≥0∞) = P univ := measure_univ.symm
          _ = P ∅ := by rw [Set.univ_eq_empty_iff.mpr h]
          _ = 0 := measure_empty
      exact one_ne_zero h1
    obtain ⟨ηStar, hmin⟩ := (assumption1_iff.1 hA1).2.2.2.2.2.2.2.1 x₀ ζ₀
    have hΔ_hat := hΔ_in x₀ ζ₀
    rw [dualPsi_eq_of_isMinOn hmin] at hΔ_hat
    have hle0 := hmin (mem_univ η₀)
    dsimp only [Set.mem_ofPred_eq] at hle0
    linarith
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hK'_pos : 0 < K' := by dsimp only [K']; positivity
  have hR2_pos : 0 < R2 := by dsimp only [R2]; positivity
  have hR1_pos : 0 < R1 := by dsimp only [R1]; rw [outerNoiseConst_def]; positivity
  have hD_ge : max (4 * deltaHat * K' * G ^ 2 / ε ^ 2)
      (8 * deltaHat * K' * R2 * G ^ 4 / ε ^ 2) ≤ (D : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  have hT_ge : max (8 * Δ * K * R1 / ε ^ 2) (16 * Δ * K / ε ^ 2) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  refine ⟨jointNestedSgd_end_to_end hA1 hA2 hell hgradEll hc η₀ hε hΔ_in x₀ hΔ_out
      (Nat.le_ceil _) (Nat.le_ceil _) (le_max_left 1 _)
      ((le_max_left _ _).trans hD_ge) ((le_max_right _ _).trans hD_ge)
      (le_max_left 1 _) ((le_max_left _ _).trans hT_ge) ((le_max_right _ _).trans hT_ge), ?_⟩
  have hceil_le : ∀ {a b : ℝ}, 0 ≤ a → 0 ≤ b →
      ((max 1 (Nat.ceil (max (a / ε ^ 2) (b / ε ^ 2))) : ℕ) : ℝ) ≤ (max a b + 1) / ε ^ 2 := by
    intro a b ha hb
    have hε2_le1 : ε ^ 2 ≤ 1 := pow_le_one₀ hε.le hε1
    have h0 : 0 ≤ max (a / ε ^ 2) (b / ε ^ 2) := le_trans (by positivity) (le_max_left _ _)
    have hceil : ((max 1 (Nat.ceil (max (a / ε ^ 2) (b / ε ^ 2))) : ℕ) : ℝ) ≤
        max (a / ε ^ 2) (b / ε ^ 2) + 1 := by
      rcases le_or_gt (Nat.ceil (max (a / ε ^ 2) (b / ε ^ 2))) 1 with hc1 | hc1
      · rw [max_eq_left hc1, Nat.cast_one]; linarith
      · rw [max_eq_right hc1.le]; exact (Nat.ceil_lt_add_one h0).le
    have hm1 : a / ε ^ 2 ≤ max a b / ε ^ 2 := div_le_div_of_nonneg_right (le_max_left _ _)
      (by positivity)
    have hm2 : b / ε ^ 2 ≤ max a b / ε ^ 2 := div_le_div_of_nonneg_right (le_max_right _ _)
      (by positivity)
    linarith [max_le hm1 hm2, (one_le_div (by positivity : 0 < ε ^ 2)).2 hε2_le1,
      show (max a b + 1) / ε ^ 2 = max a b / ε ^ 2 + 1 / ε ^ 2 by ring]
  have hT_le := hceil_le (a := 8 * Δ * K * R1) (b := 16 * Δ * K) (by positivity) (by positivity)
  have hD_le := hceil_le (a := 4 * deltaHat * K' * G ^ 2) (b := 8 * deltaHat * K' * R2 * G ^ 4)
    (by positivity) (by positivity)
  calc ((T * D : ℕ) : ℝ) = (T : ℝ) * (D : ℝ) := by push_cast; rfl
    _ ≤ ((max (8 * Δ * K * R1) (16 * Δ * K) + 1) / ε ^ 2) *
          ((max (4 * deltaHat * K' * G ^ 2) (8 * deltaHat * K' * R2 * G ^ 4) + 1) / ε ^ 2) :=
        mul_le_mul hT_le hD_le (by positivity) (by positivity)
    _ = _ := by
        rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg, zpow_natCast, div_mul_div_comm, ← pow_add,
          show (2 + 2 : ℕ) = 4 by rfl, div_eq_mul_inv]

end JointConvergence

end Papers.arxiv_2503_22923

end
