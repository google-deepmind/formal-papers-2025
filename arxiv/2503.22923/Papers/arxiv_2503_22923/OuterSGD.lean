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

public import Mathlib.Probability.ProductMeasure
public import Papers.arxiv_2503_22923.OuterVariance

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Nested SGD Trajectory, Stationarity Convergence, and Outer Iteration Bound

Stochastic trajectory model (Algorithm `\ref{alg2}`), one-step descent-variance inequality,
$\mathcal{O}(\varepsilon^{-4})$ stationarity guarantee (Theorem `\ref{thm: convergenestsgd}`),
and $\mathcal{O}(\varepsilon^{-4})$ outer iteration complexity (see
`Papers.arxiv_2503_22923.NestedComplexity` for the end-to-end $\mathcal{O}(\varepsilon^{-8})$
sample complexity bound `nestedSgd_total_complexity` in Corollary
`\ref{thm: total complexity bound}`) for `arXiv:2503.22923v2` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2503_22923.nestedSgdStepMeasure`,
  `Papers.arxiv_2503_22923.nestedSgdTrajMeasure`,
  `Papers.arxiv_2503_22923.nestedSgdIterate`: canonical stochastic trajectory of Algorithm
  `\ref{alg2}`.
* `Papers.arxiv_2503_22923.nestedSgd_one_step_descent`,
  `Papers.arxiv_2503_22923.nestedSgd_convergence`,
  `Papers.arxiv_2503_22923.nestedSgd_outer_complexity`: one-step expected descent inequality and
  $\mathcal{O}(\varepsilon^{-4})$ stationarity rate and outer iteration bound (Theorem
  `\ref{thm: convergenestsgd}`).

## Source correspondence

From `main.tex` (`arXiv:2503.22923v2`):

* Algorithm `\ref{alg2}`: `nestedSgdStepMeasure`, `nestedSgdTrajMeasure`, `nestedSgdIterate`.
* Theorem `\ref{thm: convergenestsgd}`: `nestedSgd_one_step_descent`, `nestedSgd_convergence`,
  `nestedSgd_outer_complexity`.

## Formalization Notes

Corollary `\ref{thm: total complexity bound}` establishes $\mathcal{O}(\varepsilon^{-8})$ total
sample complexity without outer mini-batching over $\zeta$ (`nestedSgd_total_complexity` in
`NestedComplexity.lean`), whereas achieving $\mathcal{O}(\varepsilon^{-4})$ total iteration
complexity requires mini-batching $\zeta$ as well
(see `Papers/arxiv_2503_22923/Counterexamples.lean`).
-/

public section

noncomputable section

open Finset Filter MeasureTheory ProbabilityTheory Set TauCeti
open scoped ENNReal RealInnerProductSpace

namespace Papers.arxiv_2503_22923

/-! ### Stochastic trajectory model for Nested SGD (Algorithm 2) -/

section NestedSgdTraj

variable {E Ω Ω' : Type*}

/-- Deterministic-given-sample trajectory of outer nested SGD starting at `x₀` with constant step
size `γ`, batch size `B`, and inner solver `etaHat`. -/
def nestedSgdIterate [Sub E] [AddCommMonoid E] [Module ℝ E]
    (lam beta : ℝ) (ell : E → Ω → ℝ) (gradEll : E → Ω → E)
    (c : Ω → Ω → ℝ) (fStarDeriv : ℝ → ℝ) (etaHat : E → Ω → Ω' → ℝ)
    (x₀ : E) (γ : ℝ) {B : ℕ} (ws : ℕ → (Ω × Ω') × (Fin B → Ω)) : ℕ → E
  | 0 => x₀
  | t + 1 =>
    nestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ ws t -
      γ • outerMiniBatchGrad lam beta ell gradEll c fStarDeriv
        (nestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ ws t)
        (ws t).1.1
        (etaHat (nestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ ws t)
          (ws t).1.1 (ws t).1.2)
        (ws t).2

/-- Base case of `nestedSgdIterate`. -/
@[simp]
theorem nestedSgdIterate_zero [Sub E] [AddCommMonoid E] [Module ℝ E]
    (lam beta : ℝ) (ell : E → Ω → ℝ) (gradEll : E → Ω → E)
    (c : Ω → Ω → ℝ) (fStarDeriv : ℝ → ℝ) (etaHat : E → Ω → Ω' → ℝ)
    (x₀ : E) (γ : ℝ) {B : ℕ} (ws : ℕ → (Ω × Ω') × (Fin B → Ω)) :
    nestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ ws 0 = x₀ := by
  simp [nestedSgdIterate]

/-- Recursive step of `nestedSgdIterate`. -/
@[simp]
theorem nestedSgdIterate_succ [Sub E] [AddCommMonoid E] [Module ℝ E]
    (lam beta : ℝ) (ell : E → Ω → ℝ) (gradEll : E → Ω → E)
    (c : Ω → Ω → ℝ) (fStarDeriv : ℝ → ℝ) (etaHat : E → Ω → Ω' → ℝ)
    (x₀ : E) (γ : ℝ) {B : ℕ} (ws : ℕ → (Ω × Ω') × (Fin B → Ω)) (t : ℕ) :
    nestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ ws (t + 1) =
      nestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ ws t -
        γ • outerMiniBatchGrad lam beta ell gradEll c fStarDeriv
          (nestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ ws t)
          (ws t).1.1
          (etaHat (nestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ ws t)
            (ws t).1.1 (ws t).1.2)
          (ws t).2 := by
  simp [nestedSgdIterate]

variable [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- Single-step product probability measure on `(ζ, ω_η, ξ_{1:B})` for outer nested SGD. -/
def nestedSgdStepMeasure (P ν : Measure Ω) (μ_eta : Measure Ω') (B : ℕ) :
    Measure ((Ω × Ω') × (Fin B → Ω)) :=
  (P.prod μ_eta).prod (innerBatchMeasure ν B)

/-- Definitional unfolding of `nestedSgdStepMeasure`. -/
theorem nestedSgdStepMeasure_def (P ν : Measure Ω) (μ_eta : Measure Ω') (B : ℕ) :
    nestedSgdStepMeasure P ν μ_eta B = (P.prod μ_eta).prod (innerBatchMeasure ν B) := by rfl

/-- `nestedSgdStepMeasure P ν μ_eta B` is a probability measure whenever `P`, `ν`, and `μ_eta`
are probability measures. -/
instance instIsProbabilityMeasure_nestedSgdStepMeasure (P ν : Measure Ω) (μ_eta : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ_eta] (B : ℕ) :
    IsProbabilityMeasure (nestedSgdStepMeasure P ν μ_eta B) := by
  rw [nestedSgdStepMeasure_def]
  infer_instance

/-- Infinite product probability measure on outer trajectories of nested SGD. -/
def nestedSgdTrajMeasure (P ν : Measure Ω) (μ_eta : Measure Ω') (B : ℕ) :
    Measure (ℕ → (Ω × Ω') × (Fin B → Ω)) :=
  Measure.infinitePi (fun _ : ℕ ↦ nestedSgdStepMeasure P ν μ_eta B)

/-- Definitional unfolding of `nestedSgdTrajMeasure`. -/
theorem nestedSgdTrajMeasure_def (P ν : Measure Ω) (μ_eta : Measure Ω') (B : ℕ) :
    nestedSgdTrajMeasure P ν μ_eta B =
      Measure.infinitePi (fun _ : ℕ ↦ nestedSgdStepMeasure P ν μ_eta B) := by rfl

/-- `nestedSgdTrajMeasure P ν μ_eta B` is a probability measure whenever `P`, `ν`, and `μ_eta`
are probability measures. -/
instance instIsProbabilityMeasure_nestedSgdTrajMeasure (P ν : Measure Ω) (μ_eta : Measure Ω')
    [IsProbabilityMeasure P] [IsProbabilityMeasure ν] [IsProbabilityMeasure μ_eta] (B : ℕ) :
    IsProbabilityMeasure (nestedSgdTrajMeasure P ν μ_eta B) := by
  rw [nestedSgdTrajMeasure_def]
  infer_instance

end NestedSgdTraj

/-! ### Stationarity convergence and complexity bounds for Nested SGD -/

section NestedSgdConvergence

variable {E Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {P ν : Measure Ω} {μ_eta : Measure Ω'} {lam beta G L M sigma delta : ℝ}
  {ell : E → Ω → ℝ} {gradEll : E → Ω → E} {c : Ω → Ω → ℝ} {fStar fStarDeriv : ℝ → ℝ}

omit [FiniteDimensional ℝ E] in
private lemma measurable_fStarDeriv_outer
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) :
    Measurable fStarDeriv := by
  have hf := hasSmoothMonotoneConj_iff.1 (assumption1_iff.1 hA1).2.2.2.1
  exact (LipschitzWith.of_dist_le_mul (K := ⟨M, hf.1.le⟩) fun u v ↦ by
    rw [Real.dist_eq]
    exact hf.2.2.2.1 u v).continuous.measurable

private lemma norm_integral_gradPsi_le [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv) (x : E) :
    ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x ∂P‖ ≤ G := by
  refine (norm_integral_le_integral_norm _).trans ?_
  refine (integral_mono (integrable_gradPsi hA1 x).norm (integrable_const G)
    fun ζ ↦ norm_gradPsi_le hA1 ζ x).trans_eq ?_
  simp [probReal_univ]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma measurable_caratheodory {α Z : Type*} [MeasurableSpace α] [MeasurableSpace Z]
    {g : E → Z → ℝ} (hg_cont : ∀ z, Continuous (fun x ↦ g x z))
    (hg_meas : ∀ x, Measurable (g x)) {F : α → E} (hF : StronglyMeasurable F)
    {z : α → Z} (hz : Measurable z) :
    Measurable (fun a ↦ g (F a) (z a)) := by
  classical
  refine measurable_of_tendsto_metrizable (f := fun n a ↦ g (hF.approx n a) (z a))
    (fun n ↦ ?_) (tendsto_pi_nhds.mpr fun a ↦
      (hg_cont (z a)).continuousAt.tendsto.comp (hF.tendsto_approx a))
  have hsum : (fun a ↦ g (hF.approx n a) (z a)) =
      fun a ↦ ∑ e ∈ (hF.approx n).range,
        ((hF.approx n) ⁻¹' {e}).indicator (fun a' ↦ g e (z a')) a := by
    ext a
    rw [Finset.sum_indicator_eq_sum_filter]
    have hmem : hF.approx n a ∈ (hF.approx n).range := SimpleFunc.mem_range_self _ a
    have hflt : Finset.filter (fun e ↦ a ∈ (hF.approx n) ⁻¹' {e}) (hF.approx n).range =
        {hF.approx n a} := by
      ext e
      simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ hmem, h.symm⟩⟩
    rw [hflt, Finset.sum_singleton]
  rw [hsum]
  exact Finset.measurable_sum _ fun e _ ↦
    ((hg_meas e).comp hz).indicator ((hF.approx n).measurableSet_fiber e)

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] in
private lemma stronglyMeasurable_caratheodory {α : Type*} [MeasurableSpace α]
    {g : E → Ω → E} (hg_cont : ∀ ξ, Continuous (fun x ↦ g x ξ))
    (hg_meas : ∀ x, StronglyMeasurable (g x)) {F : α → E} (hF : StronglyMeasurable F)
    {ξ : α → Ω} (hξ : Measurable ξ) :
    StronglyMeasurable (fun a ↦ g (F a) (ξ a)) := by
  classical
  refine stronglyMeasurable_of_tendsto atTop (f := fun n a ↦ g (hF.approx n a) (ξ a))
    (fun n ↦ ?_) (tendsto_pi_nhds.mpr fun a ↦
      (hg_cont (ξ a)).continuousAt.tendsto.comp (hF.tendsto_approx a))
  have hsum : (fun a ↦ g (hF.approx n a) (ξ a)) =
      fun a ↦ ∑ e ∈ (hF.approx n).range,
        ((hF.approx n) ⁻¹' {e}).indicator (fun a' ↦ g e (ξ a')) a := by
    ext a
    rw [Finset.sum_indicator_eq_sum_filter]
    have hmem : hF.approx n a ∈ (hF.approx n).range := SimpleFunc.mem_range_self _ a
    have hflt : Finset.filter (fun e ↦ a ∈ (hF.approx n) ⁻¹' {e}) (hF.approx n).range =
        {hF.approx n a} := by
      ext e
      simp only [Finset.mem_filter, Set.mem_preimage, Set.mem_singleton_iff,
        Finset.mem_singleton]
      exact ⟨fun h ↦ h.2.symm, fun h ↦ ⟨h ▸ hmem, h.symm⟩⟩
    rw [hflt, Finset.sum_singleton]
  rw [hsum, show (fun a ↦ ∑ e ∈ (hF.approx n).range,
        ((hF.approx n) ⁻¹' {e}).indicator (fun a' ↦ g e (ξ a')) a) =
      ∑ e ∈ (hF.approx n).range,
        ((hF.approx n) ⁻¹' {e}).indicator (fun a' ↦ g e (ξ a')) by ext a; rw [Finset.sum_apply]]
  exact Finset.stronglyMeasurable_sum _ fun e _ ↦
    ((hg_meas e).comp_measurable hξ).indicator ((hF.approx n).measurableSet_fiber e)

omit [FiniteDimensional ℝ E] in
private lemma stronglyMeasurable_outerStepGrad_comp {α : Type*} [MeasurableSpace α]
    [MeasurableSpace E] [BorelSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x))
    (hc : Measurable (Function.uncurry c))
    {etaHat : E → Ω → Ω' → ℝ}
    (heta_meas : Measurable (fun q : E × Ω × Ω' ↦ etaHat q.1 q.2.1 q.2.2))
    {B : ℕ} {F : α → E} (hF : StronglyMeasurable F)
    {w : α → (Ω × Ω') × (Fin B → Ω)} (hw : Measurable w) :
    StronglyMeasurable (fun a ↦
      outerMiniBatchGrad lam beta ell gradEll c fStarDeriv (F a) (w a).1.1
        (etaHat (F a) (w a).1.1 (w a).1.2) (w a).2) := by
  have hfm := measurable_fStarDeriv_outer hA1
  have hL := hasLipschitzSmoothLoss_iff.1 (assumption1_iff.1 hA1).2.2.1
  have hell_cont : ∀ ξ, Continuous (fun x ↦ ell x ξ) := fun ξ ↦
    (LipschitzWith.of_dist_le_mul (K := Real.toNNReal G) fun x y ↦ by
      simpa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal G hL.1.le] using
        hL.2.2.1 ξ x y).continuous
  have hg_cont : ∀ ξ, Continuous (fun x ↦ gradEll x ξ) :=
    fun ξ ↦ (hL.2.2.2 ξ).continuous_grad
  simp_rw [outerMiniBatchGrad_def, outerGradSample_def]
  have hsum : StronglyMeasurable (∑ i : Fin B, fun a ↦
      fStarDeriv ((ell (F a) ((w a).2 i) - lam * c (w a).1.1 ((w a).2 i) -
        etaHat (F a) (w a).1.1 (w a).1.2) / (lam * beta)) • gradEll (F a) ((w a).2 i)) := by
    refine Finset.stronglyMeasurable_sum Finset.univ fun i _ ↦ ?_
    have hξi : Measurable (fun a ↦ (w a).2 i) :=
      (measurable_pi_apply i).comp (measurable_snd.comp hw)
    have h1 : Measurable (fun a ↦ ell (F a) ((w a).2 i)) :=
      measurable_caratheodory hell_cont hell hF hξi
    have h2 : Measurable (fun a ↦ lam * c (w a).1.1 ((w a).2 i)) :=
      (hc.comp ((measurable_fst.comp (measurable_fst.comp hw)).prodMk hξi)).const_mul lam
    have h3 : Measurable (fun a ↦ etaHat (F a) (w a).1.1 (w a).1.2) :=
      heta_meas.comp (hF.measurable.prodMk (measurable_fst.comp hw))
    have hg : StronglyMeasurable (fun a ↦ gradEll (F a) ((w a).2 i)) :=
      stronglyMeasurable_caratheodory hg_cont hgradEll hF hξi
    exact (hfm.comp (((h1.sub h2).sub h3).div_const (lam * beta))).stronglyMeasurable.smul hg
  rw [show (fun a ↦ (B : ℝ)⁻¹ • ∑ x : Fin B,
        fStarDeriv ((ell (F a) ((w a).2 x) - lam * c (w a).1.1 ((w a).2 x) -
          etaHat (F a) (w a).1.1 (w a).1.2) / (lam * beta)) • gradEll (F a) ((w a).2 x)) =
      (B : ℝ)⁻¹ • ∑ i : Fin B, fun a ↦
        fStarDeriv ((ell (F a) ((w a).2 i) - lam * c (w a).1.1 ((w a).2 i) -
          etaHat (F a) (w a).1.1 (w a).1.2) / (lam * beta)) • gradEll (F a) ((w a).2 i) by
    ext a; simp]
  exact hsum.const_smul ((B : ℝ)⁻¹)

omit [FiniteDimensional ℝ E] in
private lemma nestedSgdIterate_prefix_stronglyMeasurable
    [MeasurableSpace E] [BorelSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x))
    (hc : Measurable (Function.uncurry c))
    {etaHat : E → Ω → Ω' → ℝ}
    (heta_meas : Measurable (fun q : E × Ω × Ω' ↦ etaHat q.1 q.2.1 q.2.2))
    (x₀ : E) (γ : ℝ) (B t : ℕ) :
    ∃ F : (Fin t → (Ω × Ω') × (Fin B → Ω)) → E, StronglyMeasurable F ∧
      ∀ ws : ℕ → (Ω × Ω') × (Fin B → Ω),
        nestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ ws t =
          F (fun i : Fin t ↦ ws i.1) := by
  induction t with
  | zero => exact ⟨fun _ ↦ x₀, stronglyMeasurable_const, fun _ ↦ rfl⟩
  | succ t ih =>
    obtain ⟨F, hmF, hF⟩ := ih
    have hm_prev : StronglyMeasurable (fun u : Fin (t + 1) → (Ω × Ω') × (Fin B → Ω) ↦
        F (fun i : Fin t ↦ u i.castSucc)) :=
      hmF.comp_measurable (Measurable.of_eval fun i ↦ measurable_pi_apply i.castSucc)
    refine ⟨fun u ↦ F (fun i : Fin t ↦ u i.castSucc) -
      γ • outerMiniBatchGrad lam beta ell gradEll c fStarDeriv
        (F (fun i : Fin t ↦ u i.castSucc)) (u (Fin.last t)).1.1
        (etaHat (F (fun i : Fin t ↦ u i.castSucc)) (u (Fin.last t)).1.1 (u (Fin.last t)).1.2)
        (u (Fin.last t)).2,
      hm_prev.sub ((stronglyMeasurable_outerStepGrad_comp hA1 hell hgradEll hc heta_meas hm_prev
        (measurable_pi_apply (Fin.last t))).const_smul γ),
      fun ws ↦ ?_⟩
    rw [nestedSgdIterate_succ, hF ws]
    rfl

private lemma infinitePi_split_last {α : Type*} [MeasurableSpace α]
    (μ0 : Measure α) [IsProbabilityMeasure μ0] (t : ℕ) :
    MeasurePreserving (fun ws : ℕ → α ↦ (ws t, fun i : Fin t ↦ ws i.1))
      (Measure.infinitePi (fun _ : ℕ ↦ μ0))
      (μ0.prod (Measure.pi (fun _ : Fin t ↦ μ0))) := by
  let μfin : Measure (Fin (t + 1) → α) := Measure.pi (fun _ : Fin (t + 1) ↦ μ0)
  have hmp_restr : MeasurePreserving
      (fun ws : ℕ → α ↦ fun j : Fin (t + 1) ↦ ws j.1)
      (Measure.infinitePi (fun _ : ℕ ↦ μ0)) μfin := by
    refine ⟨Measurable.of_eval fun j ↦ measurable_pi_apply j.1, ?_⟩
    refine (Measure.pi_eq fun s hs ↦ ?_).symm
    rw [Measure.map_apply (Measurable.of_eval fun j ↦ measurable_pi_apply j.1)
      (MeasurableSet.univ_pi hs)]
    have hpre : (fun ws : ℕ → α ↦ fun j : Fin (t + 1) ↦ ws j.1) ⁻¹' Set.univ.pi s =
        (((Finset.univ : Finset (Fin (t + 1))).image Fin.val : Set ℕ)).pi
          (fun n ↦ if h : n < t + 1 then s ⟨n, h⟩ else Set.univ) := by
      ext ws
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
  have hfn : (fun ws : ℕ → α ↦ (ws t, fun i : Fin t ↦ ws i.1)) =
      (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (t + 1) ↦ α) (Fin.last t)) ∘
        (fun ws j ↦ ws j.1) :=
    funext fun ws ↦ Prod.ext rfl (funext fun i ↦ by
      simp [MeasurableEquiv.piFinSuccAbove, Fin.init_def])
  rw [hfn]
  exact (measurePreserving_piFinSuccAbove (fun _ : Fin (t + 1) ↦ μ0) (Fin.last t)).comp
    hmp_restr

private lemma outerStep_uniform_second_moment [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ_eta]
    [MeasurableSpace E] [BorelSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x))
    (hc : Measurable (Function.uncurry c))
    {etaHat : E → Ω → Ω' → ℝ}
    (heta_meas : Measurable (fun q : E × Ω × Ω' ↦ etaHat q.1 q.2.1 q.2.2))
    (hinner_int : ∀ x ζ, Integrable
      (fun ω ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2) μ_eta)
    {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ x ζ, ∫ ω,
      innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2 ∂μ_eta ≤ (ε / G) ^ 2) :
    ∀ x : E,
      MemLp (fun w : (Ω × Ω') × (Fin 1 → Ω) ↦
        outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1
          (etaHat x w.1.1 w.1.2) w.2) 2 (nestedSgdStepMeasure P ν μ_eta 1) ∧
      (∫ w : (Ω × Ω') × (Fin 1 → Ω),
          outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1
            (etaHat x w.1.1 w.1.2) w.2 ∂nestedSgdStepMeasure P ν μ_eta 1 =
        ∫ p : Ω × Ω', outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1
          (etaHat x p.1 p.2) ∂(P.prod μ_eta)) ∧
      (∫ w : (Ω × Ω') × (Fin 1 → Ω),
          ‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1
            (etaHat x w.1.1 w.1.2) w.2‖ ^ 2 ∂nestedSgdStepMeasure P ν μ_eta 1 ≤
        outerNoiseConst G M lam beta sigma delta + 10 * ε ^ 2 +
          ‖∫ p : Ω × Ω', outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1
            (etaHat x p.1 p.2) ∂(P.prod μ_eta)‖ ^ 2) ∧
      (∫ w : (Ω × Ω') × (Fin 1 → Ω),
          ‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1
            (etaHat x w.1.1 w.1.2) w.2‖ ^ 2 ∂nestedSgdStepMeasure P ν μ_eta 1 ≤
        outerNoiseConst G M lam beta sigma delta + 10 * ε ^ 2 + (G + ε) ^ 2) ∧
      (‖(∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x ∂P) -
          ∫ p : Ω × Ω', outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1
            (etaHat x p.1 p.2) ∂(P.prod μ_eta)‖ ^ 2 ≤ ε ^ 2) := by
  intro x
  obtain ⟨_, _, hL, hf, _, hintF', _⟩ := assumption1_iff.1 hA1
  have hG := (hasLipschitzSmoothLoss_iff.1 hL).1
  have hnonneg := (hasSmoothMonotoneConj_iff.1 hf).2.2.2.2
  have hfm := measurable_fStarDeriv_outer hA1
  have heta_x : Measurable (Function.uncurry (etaHat x)) :=
    heta_meas.comp (measurable_const.prodMk measurable_id)
  have hm_mb : StronglyMeasurable (fun w : (Ω × Ω') × (Fin 1 → Ω) ↦
      outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1
        (etaHat x w.1.1 w.1.2) w.2) :=
    stronglyMeasurable_outerStepGrad_comp hA1 hell hgradEll hc heta_meas
      (stronglyMeasurable_const (b := x)) (measurable_id (α := (Ω × Ω') × (Fin 1 → Ω)))
  let ρ := P.prod μ_eta
  have hm_outer_joint : StronglyMeasurable (Function.uncurry fun (p : Ω × Ω') (ξ : Ω) ↦
      outerGradSample lam beta ell gradEll c fStarDeriv x p.1 ξ (etaHat x p.1 p.2)) := by
    change StronglyMeasurable (fun q : (Ω × Ω') × Ω ↦
      outerGradSample lam beta ell gradEll c fStarDeriv x q.1.1 q.2 (etaHat x q.1.1 q.1.2))
    simp_rw [outerGradSample_def]
    have h1 : Measurable (fun q : (Ω × Ω') × Ω ↦ ell x q.2) := (hell x).comp measurable_snd
    have h2 : Measurable (fun q : (Ω × Ω') × Ω ↦ lam * c q.1.1 q.2) :=
      (hc.comp (measurable_fst.fst.prodMk measurable_snd)).const_mul lam
    have h3 : Measurable (fun q : (Ω × Ω') × Ω ↦ etaHat x q.1.1 q.1.2) :=
      heta_x.comp measurable_fst
    exact (hfm.comp (((h1.sub h2).sub h3).div_const (lam * beta))).stronglyMeasurable.smul
      ((hgradEll x).comp_measurable measurable_snd)
  have houter_meas : AEStronglyMeasurable
      (fun p : Ω × Ω' ↦ outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2))
      ρ :=
    (hm_outer_joint.integral_prod_right (ν := ν)).aestronglyMeasurable.congr
      (Eventually.of_forall fun p ↦ (outerGradExact_def ν lam beta ell gradEll c fStarDeriv x
        p.1 (etaHat x p.1 p.2)).symm)
  have hinner_meas : AEStronglyMeasurable
      (fun p : Ω × Ω' ↦ innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat x p.1 p.2))
      ρ := by
    have hm_joint : Measurable (Function.uncurry fun (p : Ω × Ω') (ξ : Ω) ↦
        innerGradSample lam beta ell c fStarDeriv x p.1 ξ (etaHat x p.1 p.2)) := by
      change Measurable (fun q : (Ω × Ω') × Ω ↦
        innerGradSample lam beta ell c fStarDeriv x q.1.1 q.2 (etaHat x q.1.1 q.1.2))
      simp_rw [innerGradSample_def]
      have h1 : Measurable (fun q : (Ω × Ω') × Ω ↦ ell x q.2) := (hell x).comp measurable_snd
      have h2 : Measurable (fun q : (Ω × Ω') × Ω ↦ lam * c q.1.1 q.2) :=
        (hc.comp (measurable_fst.fst.prodMk measurable_snd)).const_mul lam
      have h3 : Measurable (fun q : (Ω × Ω') × Ω ↦ etaHat x q.1.1 q.1.2) :=
        heta_x.comp measurable_fst
      exact measurable_const.sub (hfm.comp (((h1.sub h2).sub h3).div_const (lam * beta)))
    refine (hm_joint.stronglyMeasurable.integral_prod_right (ν := ν)).aestronglyMeasurable.congr
      (Eventually.of_forall fun p ↦ ?_)
    exact (innerGradExact_eq_integral lam beta ell c fStarDeriv x p.1 (etaHat x p.1 p.2)
      (hintF' x p.1 (etaHat x p.1 p.2))).symm
  have h2nd := outerGradSample_second_moment_le hA1 hA2 x
    (by simpa only [nestedSgdStepMeasure_def] using hm_mb.aestronglyMeasurable)
    houter_meas hinner_meas (hinner_int x) (herr x)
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
      dsimp only [ρ]
      rw [lintegral_prod _ hm_enn]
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
    dsimp only [Pi.add_apply]
    rw [Real.norm_of_nonneg (sq_nonneg _)]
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
  have hstep_mem : MemLp (fun w : (Ω × Ω') × (Fin 1 → Ω) ↦
      outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1
        (etaHat x w.1.1 w.1.2) w.2) 2 (nestedSgdStepMeasure P ν μ_eta 1) := by
    refine (memLp_two_iff_integrable_sq_norm hm_mb.aestronglyMeasurable).2 ?_
    have hm_sq : AEStronglyMeasurable (fun w : (Ω × Ω') × (Fin 1 → Ω) ↦
        ‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1
          (etaHat x w.1.1 w.1.2) w.2‖ ^ 2) (nestedSgdStepMeasure P ν μ_eta 1) :=
      hm_mb.aestronglyMeasurable.norm.pow 2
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
      dsimp only [oGE] at hexp
      linarith
    have hdom_p : Integrable (fun p : Ω × Ω' ↦
        (outerNoiseXi G M lam beta sigma delta +
          8 * G ^ 2 * innerGradExact ν lam beta ell c fStarDeriv x p.1 (etaHat x p.1 p.2) ^ 2) +
          ‖outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2)‖ ^ 2) ρ :=
      ((integrable_const _).add (hin_prod.const_mul (8 * G ^ 2))).add houter_sq_int
    have hm_enn : AEMeasurable (fun w : (Ω × Ω') × (Fin 1 → Ω) ↦
        ENNReal.ofReal (‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1
          (etaHat x w.1.1 w.1.2) w.2‖ ^ 2)) (nestedSgdStepMeasure P ν μ_eta 1) :=
      ENNReal.measurable_ofReal.comp_aemeasurable hm_sq.aemeasurable
    have hlin : ∫⁻ w : (Ω × Ω') × (Fin 1 → Ω),
        ENNReal.ofReal (‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1
          (etaHat x w.1.1 w.1.2) w.2‖ ^ 2) ∂(nestedSgdStepMeasure P ν μ_eta 1) < ⊤ := by
      rw [nestedSgdStepMeasure_def, lintegral_prod _ hm_enn]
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
        obtain ⟨hl, hb, _, _, _⟩ := assumption1_iff.1 hA1
        have hM := (hasSmoothMonotoneConj_iff.1 hf).1
        obtain ⟨hsig, hdel, _⟩ := assumption2_iff.1 hA2
        exact (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun p ↦ by
          rw [outerNoiseXi_def]; positivity)).1 hdom_p.hasFiniteIntegral
      exact lt_of_le_of_lt (lintegral_mono hle_p) hdom_enn
    exact ⟨hm_sq, (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ ↦ sq_nonneg _)).2 hlin⟩
  have hstep_int := hstep_mem.integrable one_le_two
  have hinner_eval : ∀ p : Ω × Ω', ∫ ξs : Fin 1 → Ω,
      outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x p.1
        (etaHat x p.1 p.2) ξs ∂innerBatchMeasure ν 1 =
      outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2) := fun p ↦ by
    rw [innerBatchMeasure_def]
    have hpt : (fun ξs : Fin 1 → Ω ↦ outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x p.1
        (etaHat x p.1 p.2) ξs) =
        fun ξs ↦ outerGradSample lam beta ell gradEll c fStarDeriv x p.1 (ξs 0)
          (etaHat x p.1 p.2) := by
      ext ξs
      simp [outerMiniBatchGrad_def]
    have hmp0 := measurePreserving_eval (fun _ : Fin 1 ↦ ν) 0
    rw [hpt, outerGradExact_def]
    symm
    calc ∫ ξ, outerGradSample lam beta ell gradEll c fStarDeriv x p.1 ξ (etaHat x p.1 p.2) ∂ν
        = ∫ ξ, outerGradSample lam beta ell gradEll c fStarDeriv x p.1 ξ (etaHat x p.1 p.2)
            ∂((Measure.pi fun _ : Fin 1 ↦ ν).map (Function.eval 0)) := by rw [hmp0.map_eq]
      _ = ∫ ξs : Fin 1 → Ω, outerGradSample lam beta ell gradEll c fStarDeriv x p.1 (ξs 0)
            (etaHat x p.1 p.2) ∂Measure.pi fun _ : Fin 1 ↦ ν :=
          integral_map hmp0.measurable.aemeasurable (by
            rw [hmp0.map_eq]
            exact (integrable_outerGradSample hA1 x p.1 (etaHat x p.1 p.2)).aestronglyMeasurable)
  have hunbiased : ∫ w : (Ω × Ω') × (Fin 1 → Ω),
      outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1
        (etaHat x w.1.1 w.1.2) w.2 ∂nestedSgdStepMeasure P ν μ_eta 1 =
      ∫ p : Ω × Ω', outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1
        (etaHat x p.1 p.2) ∂ρ := by
    rw [nestedSgdStepMeasure_def, integral_prod _ (by simpa [nestedSgdStepMeasure_def] using
      hstep_int)]
    simp_rw [hinner_eval]
    rfl
  have herr_out : ‖(∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x ∂P) -
      ∫ ζ, ∫ ω, outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ (etaHat x ζ ω) ∂μ_eta
        ∂P‖ ^ 2 ≤ ε ^ 2 := by
    refine outer_grad_error_bound hA1 hε (aestronglyMeasurable_gradPsi hA1 x)
      houter_int.integral_prod_left.aestronglyMeasurable
      (Eventually.of_forall fun ζ ↦
        (heta_x.comp ((measurable_const (a := ζ)).prodMk measurable_id)).aemeasurable)
      (Eventually.of_forall fun ζ ↦ ?_) (Eventually.of_forall fun ζ ↦ herr x ζ)
    have hm_z : Measurable (Function.uncurry fun (ω : Ω') (ξ : Ω) ↦
        innerGradSample lam beta ell c fStarDeriv x ζ ξ (etaHat x ζ ω)) := by
      change Measurable (fun q : Ω' × Ω ↦
        innerGradSample lam beta ell c fStarDeriv x ζ q.2 (etaHat x ζ q.1))
      simp_rw [innerGradSample_def]
      have h1 : Measurable (fun q : Ω' × Ω ↦ ell x q.2) := (hell x).comp measurable_snd
      have h2 : Measurable (fun q : Ω' × Ω ↦ lam * c ζ q.2) :=
        (hc.comp ((measurable_const (a := ζ)).prodMk measurable_snd)).const_mul lam
      have h3 : Measurable (fun q : Ω' × Ω ↦ etaHat x ζ q.1) :=
        (heta_x.comp ((measurable_const (a := ζ)).prodMk measurable_id)).comp measurable_fst
      exact measurable_const.sub (hfm.comp (((h1.sub h2).sub h3).div_const (lam * beta)))
    have haesm_z : AEStronglyMeasurable
        (fun ω : Ω' ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω)) μ_eta :=
      (hm_z.stronglyMeasurable.integral_prod_right (ν := ν)).aestronglyMeasurable.congr
        (Eventually.of_forall fun ω ↦
          (innerGradExact_eq_integral lam beta ell c fStarDeriv x ζ (etaHat x ζ ω)
            (hintF' x ζ (etaHat x ζ ω))).symm)
    refine (memLp_two_iff_integrable_sq_norm haesm_z).2 ?_
    simpa only [Real.norm_eq_abs, sq_abs] using hinner_int x ζ
  have hgPsi_le : ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x ∂P‖ ≤ G :=
    norm_integral_gradPsi_le hA1 x
  have hhat_eq : ∫ p : Ω × Ω',
      outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2) ∂ρ =
      ∫ ζ, ∫ ω, outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ (etaHat x ζ ω) ∂μ_eta ∂P :=
    integral_prod _ houter_int
  have hhat_norm : ‖∫ p : Ω × Ω',
      outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2) ∂ρ‖ ≤ G + ε := by
    rw [hhat_eq]
    have hd : ‖(∫ ζ, ∫ ω, outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ (etaHat x ζ ω)
          ∂μ_eta ∂P) -
        ∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x ∂P‖ ≤ ε := by
      rw [norm_sub_rev]
      nlinarith [herr_out, norm_nonneg ((∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x
        ∂P) - ∫ ζ, ∫ ω, outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ (etaHat x ζ ω)
        ∂μ_eta ∂P)]
    linarith [norm_le_norm_sub_add
      (∫ ζ, ∫ ω, outerGradExact ν lam beta ell gradEll c fStarDeriv x ζ (etaHat x ζ ω) ∂μ_eta ∂P)
      (∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x ∂P)]
  have hhat_sq : ‖∫ p : Ω × Ω',
      outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2) ∂ρ‖ ^ 2 ≤
      (G + ε) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hhat_norm 2
  refine ⟨hstep_mem, hunbiased, ?_, ?_, ?_⟩
  · simpa only [nestedSgdStepMeasure_def] using h2nd
  · have h2nd' : ∫ w : (Ω × Ω') × (Fin 1 → Ω),
        ‖outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1
          (etaHat x w.1.1 w.1.2) w.2‖ ^ 2 ∂nestedSgdStepMeasure P ν μ_eta 1 ≤
        outerNoiseConst G M lam beta sigma delta + 10 * ε ^ 2 +
          ‖∫ p : Ω × Ω', outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1
            (etaHat x p.1 p.2) ∂ρ‖ ^ 2 := by
      simpa only [nestedSgdStepMeasure_def] using h2nd
    linarith
  · rwa [hhat_eq]

private lemma outerStep_pointwise_descent [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ_eta]
    [MeasurableSpace E] [BorelSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x))
    (hc : Measurable (Function.uncurry c))
    {etaHat : E → Ω → Ω' → ℝ}
    (heta_meas : Measurable (fun q : E × Ω × Ω' ↦ etaHat q.1 q.2.1 q.2.2))
    (hinner_int : ∀ x ζ, Integrable
      (fun ω ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2) μ_eta)
    {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ x ζ, ∫ ω,
      innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2 ∂μ_eta ≤ (ε / G) ^ 2)
    {γ : ℝ} (hγ0 : 0 < γ)
    (hγK : γ ≤ (2 * (G ^ 2 * (lam * beta)⁻¹ * M + L))⁻¹) (x : E) :
    let step := nestedSgdStepMeasure P ν μ_eta 1
    let g : (Ω × Ω') × (Fin 1 → Ω) → E := fun w ↦
      outerMiniBatchGrad lam beta ell gradEll c fStarDeriv x w.1.1 (etaHat x w.1.1 w.1.2) w.2
    let K := G ^ 2 * (lam * beta)⁻¹ * M + L
    let R1 := outerNoiseConst G M lam beta sigma delta
    Integrable (fun w ↦ dualOuterObj P ν lam beta ell c fStar (x - γ • g w)) step ∧
      γ / 4 * ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x ∂P‖ ^ 2 ≤
        (dualOuterObj P ν lam beta ell c fStar x -
          ∫ w, dualOuterObj P ν lam beta ell c fStar (x - γ • g w) ∂step) +
        K * R1 * γ ^ 2 / 2 + 6 * K * ε ^ 2 * γ ^ 2 + ε ^ 2 * γ := by
  intro step g K R1
  obtain ⟨hl, hb, hL, hf, _⟩ := assumption1_iff.1 hA1
  have hG := (hasLipschitzSmoothLoss_iff.1 hL).1
  have hL_nn := (hasLipschitzSmoothLoss_iff.1 hL).2.1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1
  have hK_pos : 0 < K := by positivity
  obtain ⟨hstep_mem, hunb, h2nd, _, herr_sq⟩ := outerStep_uniform_second_moment hA1 hA2 hell
    hgradEll hc heta_meas hinner_int hε herr x
  have hstep_int := hstep_mem.integrable one_le_two
  have hstep_sq := (memLp_two_iff_integrable_sq_norm hstep_mem.aestronglyMeasurable).1 hstep_mem
  have hm_g : StronglyMeasurable g :=
    stronglyMeasurable_outerStepGrad_comp hA1 hell hgradEll hc heta_meas
      (stronglyMeasurable_const (b := x)) (measurable_id (α := (Ω × Ω') × (Fin 1 → Ω)))
  have hF_cont : Continuous (dualOuterObj P ν lam beta ell c fStar) :=
    (hasLipschitzGrad_dualOuterObj hA1).continuous
  let c0 := |dualOuterObj P ν lam beta ell c fStar x|
  have hF_int : Integrable (fun w ↦ dualOuterObj P ν lam beta ell c fStar (x - γ • g w)) step := by
    refine (((integrable_const c0).add (hstep_int.norm.const_mul (G * γ))).add
      (hstep_sq.const_mul (K / 2 * γ ^ 2))).mono'
      ((hF_cont.comp_stronglyMeasurable (stronglyMeasurable_const.sub
        (hm_g.const_smul γ))).aestronglyMeasurable)
      (Eventually.of_forall fun w ↦ ?_)
    rw [Real.norm_eq_abs]
    have hd1 := dualOuterObj_descent_le hA1 x (x - γ • g w)
    have hd2 := dualOuterObj_descent_le hA1 (x - γ • g w) x
    have hsub1 : (x - γ • g w) - x = -(γ • g w) := sub_sub_cancel_left x _
    have hsub2 : x - (x - γ • g w) = γ • g w := sub_sub_cancel x _
    rw [hsub1, norm_neg, norm_smul, Real.norm_of_nonneg hγ0.le] at hd1
    rw [hsub2, norm_smul, Real.norm_of_nonneg hγ0.le] at hd2
    have hg1 : ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x ∂P‖ ≤ G :=
      norm_integral_gradPsi_le hA1 x
    have hg2 : ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (x - γ • g w) ∂P‖ ≤ G :=
      norm_integral_gradPsi_le hA1 (x - γ • g w)
    have hin1 : |⟪∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x ∂P, -(γ • g w)⟫| ≤
        G * (γ * ‖g w‖) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_neg, norm_smul, Real.norm_of_nonneg hγ0.le]
      exact mul_le_mul_of_nonneg_right hg1 (by positivity)
    have hin2 : |⟪∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (x - γ • g w) ∂P,
        γ • g w⟫| ≤ G * (γ * ‖g w‖) := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_smul, Real.norm_of_nonneg hγ0.le]
      exact mul_le_mul_of_nonneg_right hg2 (by positivity)
    have hsq_g : (γ * ‖g w‖) ^ 2 = γ ^ 2 * ‖g w‖ ^ 2 := by ring
    have habs : |dualOuterObj P ν lam beta ell c fStar (x - γ • g w) -
        dualOuterObj P ν lam beta ell c fStar x| ≤
        G * γ * ‖g w‖ + K / 2 * γ ^ 2 * ‖g w‖ ^ 2 := by
      rw [abs_le]
      refine ⟨?_, ?_⟩
      · have hlo := (abs_le.mp hin2).2
        nlinarith [hsq_g]
      · have hhi := (abs_le.mp hin1).2
        nlinarith [hsq_g]
    have habs2 := abs_sub_abs_le_abs_sub
      (dualOuterObj P ν lam beta ell c fStar (x - γ • g w))
      (dualOuterObj P ν lam beta ell c fStar x)
    simp only [Pi.add_apply]
    dsimp only [c0, K] at habs habs2 ⊢
    linarith
  refine ⟨hF_int, ?_⟩
  let gradF := ∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x ∂P
  let gHat := ∫ p : Ω × Ω',
    outerGradExact ν lam beta ell gradEll c fStarDeriv x p.1 (etaHat x p.1 p.2) ∂(P.prod μ_eta)
  have hinner_g : Integrable (fun w ↦ ⟪gradF, g w⟫) step :=
    ((innerSL ℝ : E →L[ℝ] E →L[ℝ] ℝ) gradF).integrable_comp hstep_int
  have hlin :
      Integrable (fun w ↦ dualOuterObj P ν lam beta ell c fStar x - γ * ⟪gradF, g w⟫) step :=
    (integrable_const _).sub (hinner_g.const_mul γ)
  have hmono := integral_mono hF_int (hlin.add (hstep_sq.const_mul (K / 2 * γ ^ 2))) fun w ↦ by
    have hd := dualOuterObj_descent_le hA1 x (x - γ • g w)
    have hsub : (x - γ • g w) - x = -(γ • g w) := sub_sub_cancel_left x _
    rw [hsub, inner_neg_right, inner_smul_right, norm_neg, norm_smul,
      Real.norm_of_nonneg hγ0.le] at hd
    have hsq_g : (γ * ‖g w‖) ^ 2 = γ ^ 2 * ‖g w‖ ^ 2 := by ring
    dsimp only [Pi.add_apply, K, gradF] at hd ⊢
    linarith
  dsimp only [Pi.add_apply] at hmono
  rw [integral_add hlin (hstep_sq.const_mul (K / 2 * γ ^ 2)),
    integral_sub (integrable_const _) (hinner_g.const_mul γ),
    integral_const, probReal_univ, one_smul, integral_const_mul, integral_const_mul,
    integral_inner hstep_int] at hmono
  dsimp only [g, step] at hmono
  rw [hunb] at hmono
  have herr_lin : ‖gradF - gHat‖ ≤ ε := by
    dsimp only [gradF, gHat] at herr_sq ⊢
    nlinarith [herr_sq, norm_nonneg (gradF - gHat)]
  have hgHat_sq : ‖gHat‖ ^ 2 ≤ 2 * ε ^ 2 + 2 * ‖gradF‖ ^ 2 := by
    have htri : ‖gHat‖ ≤ ‖gHat - gradF‖ + ‖gradF‖ := norm_le_norm_sub_add gHat gradF
    rw [norm_sub_rev] at htri
    have h1 := pow_le_pow_left₀ (norm_nonneg _) htri 2
    nlinarith [sq_nonneg (‖gradF - gHat‖ - ‖gradF‖)]
  have hinner_lb : ‖gradF‖ ^ 2 - ε * ‖gradF‖ ≤ ⟪gradF, gHat⟫ := by
    have hsplit : ⟪gradF, gHat⟫ = ‖gradF‖ ^ 2 - ⟪gradF, gradF - gHat⟫ := by
      rw [inner_sub_right, real_inner_self_eq_norm_sq]
      ring
    have hcs : ⟪gradF, gradF - gHat⟫ ≤ ‖gradF‖ * ε :=
      (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left herr_lin (norm_nonneg _))
    linarith
  have hKγ : K * γ ^ 2 ≤ γ / 2 := by
    have h1 : γ ≤ (2 * K)⁻¹ := hγK
    have h2 : 2 * K * γ ≤ 1 := by
      have h := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ 2 * K)
      rwa [mul_inv_cancel₀ (by positivity)] at h
    nlinarith [hγ0.le]
  have hquad_step : K / 2 * γ ^ 2 * ∫ w, ‖g w‖ ^ 2 ∂step ≤
      K * R1 * γ ^ 2 / 2 + 6 * K * ε ^ 2 * γ ^ 2 + K * γ ^ 2 * ‖gradF‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left h2nd (by positivity : 0 ≤ K / 2 * γ ^ 2)
    have h2 : K / 2 * γ ^ 2 * (R1 + 10 * ε ^ 2 + ‖gHat‖ ^ 2) ≤
        K / 2 * γ ^ 2 * (R1 + 10 * ε ^ 2 + (2 * ε ^ 2 + 2 * ‖gradF‖ ^ 2)) := by
      gcongr
    have h3 : K / 2 * γ ^ 2 * (R1 + 10 * ε ^ 2 + (2 * ε ^ 2 + 2 * ‖gradF‖ ^ 2)) =
        K * R1 * γ ^ 2 / 2 + 6 * K * ε ^ 2 * γ ^ 2 + K * γ ^ 2 * ‖gradF‖ ^ 2 := by ring
    dsimp only [g, R1, gHat] at h1 ⊢
    linarith
  have hlin_step : -(γ * ⟪gradF, gHat⟫) ≤ -γ * ‖gradF‖ ^ 2 + γ * ε * ‖gradF‖ := by
    nlinarith [hγ0.le]
  have hgrad_sq : γ / 4 * ‖gradF‖ ^ 2 ≤ γ / 2 * ‖gradF‖ ^ 2 - γ * ε * ‖gradF‖ + ε ^ 2 * γ := by
    nlinarith [sq_nonneg (‖gradF‖ - 2 * ε), hγ0.le]
  have hdrop : (K * γ ^ 2 - γ) * ‖gradF‖ ^ 2 ≤ -(γ / 2 * ‖gradF‖ ^ 2) := by
    have hle : K * γ ^ 2 - γ ≤ -(γ / 2) := by linarith
    calc (K * γ ^ 2 - γ) * ‖gradF‖ ^ 2
        ≤ (-(γ / 2)) * ‖gradF‖ ^ 2 := mul_le_mul_of_nonneg_right hle (sq_nonneg _)
      _ = -(γ / 2 * ‖gradF‖ ^ 2) := by ring
  have hstep_comb :
      ∫ w, dualOuterObj P ν lam beta ell c fStar (x - γ • g w) ∂step ≤
        dualOuterObj P ν lam beta ell c fStar x +
          (K * γ ^ 2 - γ) * ‖gradF‖ ^ 2 + γ * ε * ‖gradF‖ +
          K * R1 * γ ^ 2 / 2 + 6 * K * ε ^ 2 * γ ^ 2 := by
    have h0 : dualOuterObj P ν lam beta ell c fStar x - γ * ⟪gradF, gHat⟫ +
          K / 2 * γ ^ 2 * ∫ w, ‖g w‖ ^ 2 ∂step ≤
        dualOuterObj P ν lam beta ell c fStar x +
          (K * γ ^ 2 - γ) * ‖gradF‖ ^ 2 + γ * ε * ‖gradF‖ +
          K * R1 * γ ^ 2 / 2 + 6 * K * ε ^ 2 * γ ^ 2 := by
      linarith
    dsimp only [gradF, step, K, R1, g] at hmono h0 ⊢
    linarith
  dsimp only [gradF, step, K, R1, g] at hmono hquad_step hlin_step hgrad_sq hdrop hstep_comb ⊢
  linarith

private lemma outerIterate_memLp_and_descent [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ_eta]
    [MeasurableSpace E] [BorelSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x))
    (hc : Measurable (Function.uncurry c))
    {etaHat : E → Ω → Ω' → ℝ}
    (heta_meas : Measurable (fun q : E × Ω × Ω' ↦ etaHat q.1 q.2.1 q.2.2))
    (hinner_int : ∀ x ζ, Integrable
      (fun ω ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2) μ_eta)
    {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ x ζ, ∫ ω,
      innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2 ∂μ_eta ≤ (ε / G) ^ 2)
    (x₀ : E) {γ : ℝ} (hγ0 : 0 < γ)
    (hγK : γ ≤ (2 * (G ^ 2 * (lam * beta)⁻¹ * M + L))⁻¹) (t : ℕ) :
    let traj := nestedSgdTrajMeasure P ν μ_eta 1
    let X := nestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ
    let K := G ^ 2 * (lam * beta)⁻¹ * M + L
    let R1 := outerNoiseConst G M lam beta sigma delta
    MemLp (fun ws ↦ X ws t) 2 traj ∧
      Integrable (fun ws ↦ dualOuterObj P ν lam beta ell c fStar (X ws t)) traj ∧
      γ / 4 * ∫ ws, ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X ws t) ∂P‖ ^ 2
        ∂traj ≤
        (∫ ws, dualOuterObj P ν lam beta ell c fStar (X ws t) ∂traj -
          ∫ ws, dualOuterObj P ν lam beta ell c fStar (X ws (t + 1)) ∂traj) +
        K * R1 * γ ^ 2 / 2 + 6 * K * ε ^ 2 * γ ^ 2 + ε ^ 2 * γ := by
  intro traj X K R1
  let step := nestedSgdStepMeasure P ν μ_eta 1
  have husm := outerStep_uniform_second_moment hA1 hA2 hell hgradEll hc heta_meas hinner_int
    hε herr
  have hF_cont : Continuous (dualOuterObj P ν lam beta ell c fStar) :=
    (hasLipschitzGrad_dualOuterObj hA1).continuous
  have hgrad_cont : Continuous
      (fun x ↦ ∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ x ∂P) :=
    (hasLipschitzGrad_dualOuterObj hA1).continuous_grad
  have hmem_all : ∀ k : ℕ, MemLp (fun ws ↦ X ws k) 2 traj := by
    intro k
    induction k with
    | zero =>
      simpa [X] using memLp_const x₀
    | succ k ih =>
      obtain ⟨F, hmF, hF⟩ := nestedSgdIterate_prefix_stronglyMeasurable hA1 hell hgradEll hc
        heta_meas x₀ γ 1 k
      have hmp := infinitePi_split_last step k
      let Gstep : ((Ω × Ω') × (Fin 1 → Ω)) × (Fin k → (Ω × Ω') × (Fin 1 → Ω)) → E :=
        fun q ↦ outerMiniBatchGrad lam beta ell gradEll c fStarDeriv (F q.2) q.1.1.1
          (etaHat (F q.2) q.1.1.1 q.1.1.2) q.1.2
      have hmG : StronglyMeasurable Gstep :=
        stronglyMeasurable_outerStepGrad_comp hA1 hell hgradEll hc heta_meas
          (hmF.comp_measurable measurable_snd) measurable_fst
      let C2 := R1 + 10 * ε ^ 2 + (G + ε) ^ 2
      have hC2_nn : 0 ≤ C2 := by
        obtain ⟨hl, hb, hL, hf, _⟩ := assumption1_iff.1 hA1
        have hG := (hasLipschitzSmoothLoss_iff.1 hL).1
        have hM := (hasSmoothMonotoneConj_iff.1 hf).1
        obtain ⟨hsig, hdel, _⟩ := assumption2_iff.1 hA2
        dsimp only [C2, R1]
        rw [outerNoiseConst_def]
        positivity
      have hG_sq : Integrable (fun q ↦ ‖Gstep q‖ ^ 2)
          (step.prod (Measure.pi (fun _ : Fin k ↦ step))) := by
        rw [integrable_prod_iff' (hmG.norm.measurable.pow_const 2).aestronglyMeasurable]
        refine ⟨Eventually.of_forall fun u ↦ ?_, ?_⟩
        · have hm1 := (husm (F u)).1
          exact (memLp_two_iff_integrable_sq_norm hm1.aestronglyMeasurable).1 hm1
        · refine (integrable_const C2).mono'
            ((hmG.norm.measurable.pow_const 2).norm.stronglyMeasurable.integral_prod_left
              |>.aestronglyMeasurable)
            (Eventually.of_forall fun u ↦ ?_)
          simp only [Real.norm_of_nonneg (sq_nonneg _),
            Real.norm_of_nonneg (integral_nonneg fun _ ↦ sq_nonneg _)]
          exact (husm (F u)).2.2.2.1
      have hG_mem : MemLp (fun ws ↦ outerMiniBatchGrad lam beta ell gradEll c fStarDeriv
          (X ws k) (ws k).1.1 (etaHat (X ws k) (ws k).1.1 (ws k).1.2) (ws k).2) 2 traj := by
        have hcomp := ((memLp_two_iff_integrable_sq_norm hmG.aestronglyMeasurable).2
          hG_sq).comp_measurePreserving hmp
        have hfg : (Gstep ∘ fun ws ↦ (ws k, fun i : Fin k ↦ ws i.1)) =
            fun ws ↦ outerMiniBatchGrad lam beta ell gradEll c fStarDeriv
              (X ws k) (ws k).1.1 (etaHat (X ws k) (ws k).1.1 (ws k).1.2) (ws k).2 :=
          funext fun ws ↦ by dsimp only [Function.comp_apply, Gstep, X]; rw [hF ws]
        rwa [hfg] at hcomp
      have heq : (fun ws ↦ X ws (k + 1)) = fun ws ↦ X ws k -
          γ • outerMiniBatchGrad lam beta ell gradEll c fStarDeriv
            (X ws k) (ws k).1.1 (etaHat (X ws k) (ws k).1.1 (ws k).1.2) (ws k).2 := by
        ext ws
        exact nestedSgdIterate_succ lam beta ell gradEll c fStarDeriv etaHat x₀ γ ws k
      rw [heq]
      exact ih.sub (hG_mem.const_smul γ)
  have hint_F : ∀ k : ℕ,
      Integrable (fun ws ↦ dualOuterObj P ν lam beta ell c fStar (X ws k)) traj := by
    intro k
    obtain ⟨F, hmF, hF⟩ := nestedSgdIterate_prefix_stronglyMeasurable hA1 hell hgradEll hc
      heta_meas x₀ γ 1 k
    have hmX : StronglyMeasurable (fun ws ↦ X ws k) := by
      rw [show (fun ws ↦ X ws k) = fun ws ↦ F (fun i : Fin k ↦ ws i.1) from funext hF]
      exact hmF.comp_measurable (Measurable.of_eval fun i ↦ measurable_pi_apply i.1)
    have hG := (hasLipschitzSmoothLoss_iff.1 (assumption1_iff.1 hA1).2.2.1).1
    have hK_nn : 0 ≤ K := by
      obtain ⟨hl, hb, _, hf, _⟩ := assumption1_iff.1 hA1
      have hL_nn := (hasLipschitzSmoothLoss_iff.1 (assumption1_iff.1 hA1).2.2.1).2.1
      have hM := (hasSmoothMonotoneConj_iff.1 hf).1
      dsimp only [K]; positivity
    let f0 := |dualOuterObj P ν lam beta ell c fStar 0|
    have hX_sq : Integrable (fun ws ↦ ‖X ws k‖ ^ 2) traj :=
      (memLp_two_iff_integrable_sq_norm (hmem_all k).aestronglyMeasurable).1 (hmem_all k)
    refine (((integrable_const f0).add ((hmem_all k).integrable one_le_two |>.norm.const_mul G)).add
      (hX_sq.const_mul (K / 2))).mono'
      ((hF_cont.comp_stronglyMeasurable hmX).aestronglyMeasurable)
      (Eventually.of_forall fun ws ↦ ?_)
    rw [Real.norm_eq_abs]
    have hd1 := dualOuterObj_descent_le hA1 0 (X ws k)
    have hd2 := dualOuterObj_descent_le hA1 (X ws k) 0
    rw [sub_zero] at hd1
    rw [zero_sub, norm_neg] at hd2
    have hg0 : ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ 0 ∂P‖ ≤ G :=
      norm_integral_gradPsi_le hA1 0
    have hgk : ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X ws k) ∂P‖ ≤ G :=
      norm_integral_gradPsi_le hA1 (X ws k)
    have hin1 : |⟪∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ 0 ∂P, X ws k⟫| ≤
        G * ‖X ws k‖ :=
      (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hg0 (norm_nonneg _))
    have hin2 : |⟪∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X ws k) ∂P,
        -(X ws k)⟫| ≤ G * ‖X ws k‖ := by
      refine (abs_real_inner_le_norm _ _).trans ?_
      rw [norm_neg]
      exact mul_le_mul_of_nonneg_right hgk (norm_nonneg _)
    have habs : |dualOuterObj P ν lam beta ell c fStar (X ws k) -
        dualOuterObj P ν lam beta ell c fStar 0| ≤
        G * ‖X ws k‖ + K / 2 * ‖X ws k‖ ^ 2 := by
      rw [abs_le]
      exact ⟨by linarith [(abs_le.mp hin2).2], by linarith [(abs_le.mp hin1).2]⟩
    have habs2 := abs_sub_abs_le_abs_sub
      (dualOuterObj P ν lam beta ell c fStar (X ws k))
      (dualOuterObj P ν lam beta ell c fStar 0)
    simp only [Pi.add_apply]
    dsimp only [f0, K] at habs habs2 ⊢
    linarith
  refine ⟨hmem_all t, hint_F t, ?_⟩
  obtain ⟨F, hmF, hF⟩ := nestedSgdIterate_prefix_stronglyMeasurable hA1 hell hgradEll hc heta_meas
    x₀ γ 1 t
  have hmp := infinitePi_split_last step t
  let μfin := Measure.pi (fun _ : Fin t ↦ step)
  have hG := (hasLipschitzSmoothLoss_iff.1 (assumption1_iff.1 hA1).2.2.1).1
  have hgrad_int : Integrable (fun u : Fin t → (Ω × Ω') × (Fin 1 → Ω) ↦
      ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (F u) ∂P‖ ^ 2) μfin := by
    refine (integrable_const (G ^ 2)).mono'
      (((hgrad_cont.comp_stronglyMeasurable hmF).norm.measurable.pow_const 2).aestronglyMeasurable)
      (Eventually.of_forall fun u ↦ ?_)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_pow_left₀ (norm_nonneg _) (norm_integral_gradPsi_le hA1 (F u)) 2
  have hFt_int : Integrable (fun u : Fin t → (Ω × Ω') × (Fin 1 → Ω) ↦
      dualOuterObj P ν lam beta ell c fStar (F u)) μfin := by
    have hcomp : Integrable
        (fun q : ((Ω × Ω') × (Fin 1 → Ω)) × (Fin t → (Ω × Ω') × (Fin 1 → Ω)) ↦
          dualOuterObj P ν lam beta ell c fStar (F q.2)) (step.prod μfin) := by
      rw [← hmp.map_eq]
      refine (integrable_map_measure
        ((hF_cont.comp_stronglyMeasurable
          (hmF.comp_measurable measurable_snd)).aestronglyMeasurable)
        hmp.measurable.aemeasurable).mpr ?_
      refine (hint_F t).congr (Eventually.of_forall fun ws ↦ ?_)
      dsimp only [Function.comp_apply, X]
      rw [hF ws]
    simpa only [integral_const, probReal_univ, one_smul] using hcomp.integral_prod_right
  let Φ : ((Ω × Ω') × (Fin 1 → Ω)) × (Fin t → (Ω × Ω') × (Fin 1 → Ω)) → ℝ := fun q ↦
    dualOuterObj P ν lam beta ell c fStar
      (F q.2 - γ • outerMiniBatchGrad lam beta ell gradEll c fStarDeriv (F q.2) q.1.1.1
        (etaHat (F q.2) q.1.1.1 q.1.1.2) q.1.2)
  have hmΦ : Measurable Φ := (hF_cont.comp_stronglyMeasurable
    ((hmF.comp_measurable measurable_snd).sub
      ((stronglyMeasurable_outerStepGrad_comp hA1 hell hgradEll hc heta_meas
        (hmF.comp_measurable measurable_snd) measurable_fst).const_smul γ))).measurable
  have hΦ_int : Integrable Φ (step.prod μfin) := by
    rw [← hmp.map_eq]
    refine (integrable_map_measure hmΦ.aestronglyMeasurable hmp.measurable.aemeasurable).mpr ?_
    refine (hint_F (t + 1)).congr (Eventually.of_forall fun ws ↦ ?_)
    dsimp only [Function.comp_apply, Φ, X]
    rw [nestedSgdIterate_succ, hF ws]
  have hmp_init : MeasurePreserving
      (fun ws : ℕ → (Ω × Ω') × (Fin 1 → Ω) ↦ fun i : Fin t ↦ ws i.1) traj μfin := by
    dsimp only [traj]
    rw [nestedSgdTrajMeasure_def]
    exact (measurePreserving_snd (μ := step) (ν := μfin)).comp hmp
  have h_eq1 : ∫ ws, ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X ws t) ∂P‖ ^ 2
      ∂traj = ∫ u, ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (F u) ∂P‖ ^ 2
        ∂μfin := by
    have hpt : (fun ws ↦
        ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X ws t) ∂P‖ ^ 2) =
        fun ws ↦ ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ
          (F (fun i : Fin t ↦ ws i.1)) ∂P‖ ^ 2 := funext fun ws ↦ by dsimp only [X]; rw [hF ws]
    rw [hpt]
    symm
    calc ∫ u, ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (F u) ∂P‖ ^ 2 ∂μfin
        = ∫ u, ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (F u) ∂P‖ ^ 2
            ∂(traj.map (fun ws i ↦ ws i.1)) := by rw [hmp_init.map_eq]
      _ = ∫ ws, ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ
            (F (fun i : Fin t ↦ ws i.1)) ∂P‖ ^ 2 ∂traj :=
          integral_map hmp_init.measurable.aemeasurable
            (((hgrad_cont.comp_stronglyMeasurable hmF).norm.measurable.pow_const 2)
              |>.aestronglyMeasurable)
  have h_eq2 : ∫ ws, dualOuterObj P ν lam beta ell c fStar (X ws t) ∂traj =
      ∫ u, dualOuterObj P ν lam beta ell c fStar (F u) ∂μfin := by
    have hpt : (fun ws ↦ dualOuterObj P ν lam beta ell c fStar (X ws t)) =
        fun ws ↦ dualOuterObj P ν lam beta ell c fStar (F (fun i : Fin t ↦ ws i.1)) :=
      funext fun ws ↦ by dsimp only [X]; rw [hF ws]
    rw [hpt]
    symm
    calc ∫ u, dualOuterObj P ν lam beta ell c fStar (F u) ∂μfin
        = ∫ u, dualOuterObj P ν lam beta ell c fStar (F u) ∂(traj.map (fun ws i ↦ ws i.1)) := by
            rw [hmp_init.map_eq]
      _ = ∫ ws, dualOuterObj P ν lam beta ell c fStar (F (fun i : Fin t ↦ ws i.1)) ∂traj :=
          integral_map hmp_init.measurable.aemeasurable
            ((hF_cont.comp_stronglyMeasurable hmF).aestronglyMeasurable)
  have h_eq3 : ∫ ws, dualOuterObj P ν lam beta ell c fStar (X ws (t + 1)) ∂traj =
      ∫ u, ∫ w, Φ (w, u) ∂step ∂μfin := by
    have h1 : ∫ ws, Φ (ws t, fun i : Fin t ↦ ws i.1) ∂traj = ∫ q, Φ q ∂(step.prod μfin) := by
      dsimp only [traj]
      rw [nestedSgdTrajMeasure_def, ← hmp.map_eq, integral_map hmp.measurable.aemeasurable
        hmΦ.aestronglyMeasurable]
    rw [integral_prod_symm _ hΦ_int] at h1
    refine (integral_congr_ae (Eventually.of_forall fun ws ↦ ?_)).trans h1
    dsimp only [Φ, X]
    rw [nestedSgdIterate_succ, hF ws]
  rw [h_eq1, h_eq2, h_eq3]
  let c_err := K * R1 * γ ^ 2 / 2 + 6 * K * ε ^ 2 * γ ^ 2 + ε ^ 2 * γ
  have hpt_u : ∀ u : Fin t → (Ω × Ω') × (Fin 1 → Ω),
      γ / 4 * ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (F u) ∂P‖ ^ 2 ≤
        ((fun u ↦ dualOuterObj P ν lam beta ell c fStar (F u)) -
          fun u ↦ ∫ w, Φ (w, u) ∂step) u + c_err := fun u ↦ by
    have hd := (outerStep_pointwise_descent hA1 hA2 hell hgradEll hc heta_meas hinner_int hε
      herr hγ0 hγK (F u)).2
    dsimp only [Pi.sub_apply, Φ, step, c_err, K, R1] at hd ⊢
    linarith
  have hmono := integral_mono (hgrad_int.const_mul (γ / 4))
    ((hFt_int.sub hΦ_int.integral_prod_right).add (integrable_const c_err)) hpt_u
  dsimp only [Pi.add_apply] at hmono
  rw [integral_const_mul, integral_add (hFt_int.sub hΦ_int.integral_prod_right)
    (integrable_const c_err)] at hmono
  simp_rw [Pi.sub_apply] at hmono
  rw [integral_sub hFt_int hΦ_int.integral_prod_right,
    integral_const, probReal_univ, one_smul] at hmono
  dsimp only [c_err] at hmono
  linarith

/-- One-step expected descent-variance inequality for single-`ζ` nested SGD (`B = 1`). -/
theorem nestedSgd_one_step_descent [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ_eta]
    [MeasurableSpace E] [BorelSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x))
    (hc : Measurable (Function.uncurry c))
    {etaHat : E → Ω → Ω' → ℝ}
    (heta_meas : Measurable (fun q : E × Ω × Ω' ↦ etaHat q.1 q.2.1 q.2.2))
    (hinner_int : ∀ x ζ, Integrable
      (fun ω ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2) μ_eta)
    {ε : ℝ} (hε : 0 ≤ ε)
    (herr : ∀ x ζ, ∫ ω,
      innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2 ∂μ_eta ≤ (ε / G) ^ 2)
    (x₀ : E) {γ : ℝ} (hγ0 : 0 < γ)
    (hγK : γ ≤ (2 * (G ^ 2 * (lam * beta)⁻¹ * M + L))⁻¹) (t : ℕ) :
    let traj := nestedSgdTrajMeasure P ν μ_eta 1
    let X := nestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ
    let K := G ^ 2 * (lam * beta)⁻¹ * M + L
    let R1 := outerNoiseConst G M lam beta sigma delta
    γ / 4 * ∫ ws, ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X ws t) ∂P‖ ^ 2
        ∂traj ≤
      (∫ ws, dualOuterObj P ν lam beta ell c fStar (X ws t) ∂traj -
        ∫ ws, dualOuterObj P ν lam beta ell c fStar (X ws (t + 1)) ∂traj) +
      K * R1 * γ ^ 2 / 2 + 6 * K * ε ^ 2 * γ ^ 2 + ε ^ 2 * γ :=
  (outerIterate_memLp_and_descent hA1 hA2 hell hgradEll hc heta_meas
    hinner_int hε herr x₀ hγ0 hγK t).2.2

/-- Stationarity convergence of single-`ζ` nested SGD: with batch size `B = 1`, step size
`γ = min((24 * K)⁻¹, ε^2 / (2 * K * R_1))`, and
`T ≥ max(96 * Δ * K / ε^2, 8 * Δ * K * R_1 / ε^4)`, the uniform-iterate average expected squared
gradient norm satisfies `T⁻¹ ∑_{t=0}^{T-1} E[‖∇ E_{ζ ~ P}[Ψ_ζ(x_t)]‖^2] ≤ 7 ε^2`. -/
theorem nestedSgd_convergence [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ_eta]
    [MeasurableSpace E] [BorelSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x))
    (hc : Measurable (Function.uncurry c))
    {etaHat : E → Ω → Ω' → ℝ}
    (heta_meas : Measurable (fun q : E × Ω × Ω' ↦ etaHat q.1 q.2.1 q.2.2))
    (hinner_int : ∀ x ζ, Integrable
      (fun ω ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2) μ_eta)
    {ε Δ : ℝ} (hε : 0 < ε)
    (herr : ∀ x ζ, ∫ ω,
      innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2 ∂μ_eta ≤ (ε / G) ^ 2)
    (x₀ : E)
    (hΔ : ∀ y : E, dualOuterObj P ν lam beta ell c fStar x₀ -
      dualOuterObj P ν lam beta ell c fStar y ≤ Δ)
    {T : ℕ} (hT1 : 1 ≤ T)
    (hT_small : 96 * Δ * (G ^ 2 * (lam * beta)⁻¹ * M + L) / ε ^ 2 ≤ T)
    (hT_large : 8 * Δ * (G ^ 2 * (lam * beta)⁻¹ * M + L) *
      outerNoiseConst G M lam beta sigma delta / ε ^ 4 ≤ T) :
    let K := G ^ 2 * (lam * beta)⁻¹ * M + L
    let R1 := outerNoiseConst G M lam beta sigma delta
    let γ := min (24 * K)⁻¹ (ε ^ 2 / (2 * K * R1))
    let traj := nestedSgdTrajMeasure P ν μ_eta 1
    let X := nestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ
    (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ws, ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X ws t) ∂P‖ ^ 2
          ∂traj ≤
      7 * ε ^ 2 := by
  intro K R1 γ traj X
  obtain ⟨hl, hb, hL, hf, _⟩ := assumption1_iff.1 hA1
  have hG := (hasLipschitzSmoothLoss_iff.1 hL).1
  have hL_nn := (hasLipschitzSmoothLoss_iff.1 hL).2.1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1
  obtain ⟨hsig, hdel, _⟩ := assumption2_iff.1 hA2
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hR1_pos : 0 < R1 := by
    dsimp only [R1]
    rw [outerNoiseConst_def]
    positivity
  have hγ0 : 0 < γ := lt_min (by positivity) (by positivity)
  have hγK : γ ≤ (2 * K)⁻¹ := (min_le_left _ _).trans
    (inv_anti₀ (by positivity) (by linarith))
  let G_exp : ℕ → ℝ := fun t ↦
    ∫ ws, ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X ws t) ∂P‖ ^ 2 ∂traj
  let F_exp : ℕ → ℝ := fun t ↦ ∫ ws, dualOuterObj P ν lam beta ell c fStar (X ws t) ∂traj
  let c_step := K * R1 * γ ^ 2 / 2 + 6 * K * ε ^ 2 * γ ^ 2 + ε ^ 2 * γ
  have hsum : γ / 4 * ∑ t ∈ Finset.range T, G_exp t ≤
      (F_exp 0 - F_exp T) + (T : ℝ) * c_step := by
    rw [Finset.mul_sum]
    calc ∑ t ∈ Finset.range T, γ / 4 * G_exp t
        ≤ ∑ t ∈ Finset.range T, ((F_exp t - F_exp (t + 1)) + c_step) :=
          Finset.sum_le_sum fun t _ ↦ by
            have hd := nestedSgd_one_step_descent hA1 hA2 hell hgradEll hc heta_meas
              hinner_int hε.le herr x₀ hγ0 hγK t
            dsimp only [G_exp, F_exp, c_step, traj, X, K, R1] at hd ⊢
            linarith
      _ = (F_exp 0 - F_exp T) + (T : ℝ) * c_step := by
          rw [Finset.sum_add_distrib, Finset.sum_range_sub' F_exp T, Finset.sum_const,
            Finset.card_range, nsmul_eq_mul]
  have hF0 : F_exp 0 = dualOuterObj P ν lam beta ell c fStar x₀ := by
    simp [F_exp, X, probReal_univ]
  have hFT : dualOuterObj P ν lam beta ell c fStar x₀ - F_exp T ≤ Δ := by
    have hintT : Integrable (fun ws ↦ dualOuterObj P ν lam beta ell c fStar (X ws T)) traj :=
      (outerIterate_memLp_and_descent hA1 hA2 hell hgradEll hc heta_meas
        hinner_int hε.le herr x₀ hγ0 hγK T).2.1
    have h1 : dualOuterObj P ν lam beta ell c fStar x₀ - Δ ≤ F_exp T := by
      have hm := integral_mono (integrable_const
        (dualOuterObj P ν lam beta ell c fStar x₀ - Δ)) hintT
        fun ws ↦ by linarith [hΔ (X ws T)]
      simpa only [F_exp, integral_const, probReal_univ, one_smul] using hm
    linarith
  have hT_pos : (0 : ℝ) < T := Nat.cast_pos.2 (by omega)
  have hmul : (4 / (γ * T)) * (γ / 4 * ∑ t ∈ Finset.range T, G_exp t) ≤
      (4 / (γ * T)) * (Δ + (T : ℝ) * c_step) :=
    mul_le_mul_of_nonneg_left (by linarith) (by positivity)
  have hlhs_eq : (4 / (γ * T)) * (γ / 4 * ∑ t ∈ Finset.range T, G_exp t) =
      (T : ℝ)⁻¹ * ∑ t ∈ Finset.range T, G_exp t := by
    have hγne : γ ≠ 0 := hγ0.ne'
    have hTne : (T : ℝ) ≠ 0 := hT_pos.ne'
    field_simp
  have hrhs_eq : (4 / (γ * T)) * (Δ + (T : ℝ) * c_step) =
      4 * Δ / (γ * T) + 2 * K * R1 * γ + 24 * K * ε ^ 2 * γ + 4 * ε ^ 2 := by
    have hγne : γ ≠ 0 := hγ0.ne'
    have hTne : (T : ℝ) ≠ 0 := hT_pos.ne'
    dsimp only [c_step]
    field_simp
    ring
  rw [hlhs_eq, hrhs_eq] at hmul
  have hterm2 : 2 * K * R1 * γ ≤ ε ^ 2 := by
    have h1 : γ ≤ ε ^ 2 / (2 * K * R1) := min_le_right _ _
    have h2 : 2 * K * R1 * γ ≤ 2 * K * R1 * (ε ^ 2 / (2 * K * R1)) := by gcongr
    have hKne : K ≠ 0 := hK_pos.ne'
    have hRne : R1 ≠ 0 := hR1_pos.ne'
    have heq : 2 * K * R1 * (ε ^ 2 / (2 * K * R1)) = ε ^ 2 := by field_simp
    linarith
  have hterm3 : 24 * K * ε ^ 2 * γ ≤ ε ^ 2 := by
    have h1 : γ ≤ (24 * K)⁻¹ := min_le_left _ _
    have h2 : 24 * K * ε ^ 2 * γ ≤ 24 * K * ε ^ 2 * (24 * K)⁻¹ := by gcongr
    have hKne : K ≠ 0 := hK_pos.ne'
    have heq : 24 * K * ε ^ 2 * (24 * K)⁻¹ = ε ^ 2 := by field_simp
    linarith
  have hterm1 : 4 * Δ / (γ * T) ≤ ε ^ 2 := by
    rw [div_le_iff₀ (by positivity)]
    rcases le_total (24 * K)⁻¹ (ε ^ 2 / (2 * K * R1)) with hmin | hmin
    · have hγ_eq : γ = (24 * K)⁻¹ := min_eq_left hmin
      rw [hγ_eq]
      have h1 : 96 * Δ * K ≤ (T : ℝ) * ε ^ 2 := (div_le_iff₀ (by positivity)).1 hT_small
      have hmul1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (24 * K)⁻¹)
      have hKne : K ≠ 0 := hK_pos.ne'
      have heq1 : (24 * K)⁻¹ * (96 * Δ * K) = 4 * Δ := by field_simp; ring
      have heq2 : (24 * K)⁻¹ * ((T : ℝ) * ε ^ 2) = ε ^ 2 * ((24 * K)⁻¹ * T) := by ring
      linarith
    · have hγ_eq : γ = ε ^ 2 / (2 * K * R1) := min_eq_right hmin
      rw [hγ_eq]
      have h1 : 8 * Δ * K * R1 ≤ (T : ℝ) * ε ^ 4 := (div_le_iff₀ (by positivity)).1 hT_large
      have hmul1 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (2 * K * R1)⁻¹)
      have hKne : K ≠ 0 := hK_pos.ne'
      have hRne : R1 ≠ 0 := hR1_pos.ne'
      have heq1 : (2 * K * R1)⁻¹ * (8 * Δ * K * R1) = 4 * Δ := by field_simp; ring
      have heq2 : (2 * K * R1)⁻¹ * ((T : ℝ) * ε ^ 4) =
          ε ^ 2 * (ε ^ 2 / (2 * K * R1) * T) := by field_simp
      linarith
  dsimp only [G_exp] at hmul
  linarith

/-- Outer iteration complexity `O(ε⁻⁴)` for single-`ζ` nested SGD with `B = 1` (`0 < ε ≤ 1`):
setting `T = max 1 ⌈max(96 Δ K ε⁻², 8 Δ K R_1 ε⁻⁴)⌉` outer iterations achieves `7 ε^2`
stationarity with `T ≤ (max(96 Δ K, 8 Δ K R_1) + 1) * ε⁻⁴`. -/
theorem nestedSgd_outer_complexity [IsProbabilityMeasure P] [IsProbabilityMeasure ν]
    [IsProbabilityMeasure μ_eta]
    [MeasurableSpace E] [BorelSpace E]
    (hA1 : Assumption1 P ν lam beta G L M ell gradEll c fStar fStarDeriv)
    (hA2 : Assumption2 P ν sigma delta ell c)
    (hell : ∀ x, Measurable (ell x))
    (hgradEll : ∀ x, StronglyMeasurable (gradEll x))
    (hc : Measurable (Function.uncurry c))
    {etaHat : E → Ω → Ω' → ℝ}
    (heta_meas : Measurable (fun q : E × Ω × Ω' ↦ etaHat q.1 q.2.1 q.2.2))
    (hinner_int : ∀ x ζ, Integrable
      (fun ω ↦ innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2) μ_eta)
    {ε Δ : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1)
    (herr : ∀ x ζ, ∫ ω,
      innerGradExact ν lam beta ell c fStarDeriv x ζ (etaHat x ζ ω) ^ 2 ∂μ_eta ≤ (ε / G) ^ 2)
    (x₀ : E) (hΔ : ∀ y : E, dualOuterObj P ν lam beta ell c fStar x₀ -
      dualOuterObj P ν lam beta ell c fStar y ≤ Δ) :
    let K : ℝ := G ^ 2 * (lam * beta)⁻¹ * M + L
    let R1 : ℝ := outerNoiseConst G M lam beta sigma delta
    let T : ℕ := max 1 (Nat.ceil (max (96 * Δ * K / ε ^ 2) (8 * Δ * K * R1 / ε ^ 4)))
    let γ : ℝ := min (24 * K)⁻¹ (ε ^ 2 / (2 * K * R1))
    let traj := nestedSgdTrajMeasure P ν μ_eta 1
    let X := nestedSgdIterate lam beta ell gradEll c fStarDeriv etaHat x₀ γ
    ((T : ℝ)⁻¹ * ∑ t ∈ Finset.range T,
        ∫ ws, ‖∫ ζ, gradPsi ν lam beta ell gradEll c fStar fStarDeriv ζ (X ws t) ∂P‖ ^ 2
          ∂traj ≤ 7 * ε ^ 2) ∧
    ((T : ℝ) ≤ (max (96 * Δ * K) (8 * Δ * K * R1) + 1) * ε ^ (-4 : ℤ)) := by
  intro K R1 T γ traj X
  obtain ⟨hl, hb, hL, hf, _⟩ := assumption1_iff.1 hA1
  have hG := (hasLipschitzSmoothLoss_iff.1 hL).1
  have hL_nn := (hasLipschitzSmoothLoss_iff.1 hL).2.1
  have hM := (hasSmoothMonotoneConj_iff.1 hf).1
  obtain ⟨hsig, hdel, _⟩ := assumption2_iff.1 hA2
  have hΔ0 : 0 ≤ Δ := by simpa only [sub_self] using hΔ x₀
  have hR1_pos : 0 < R1 := by dsimp only [R1]; rw [outerNoiseConst_def]; positivity
  have hK_pos : 0 < K := by dsimp only [K]; positivity
  have hε4_le1 : ε ^ 4 ≤ 1 := pow_le_one₀ hε.le hε1
  have hε4_le_ε2 : ε ^ 4 ≤ ε ^ 2 := pow_le_pow_of_le_one hε.le hε1 (by omega)
  have hA1_nn : 0 ≤ 96 * Δ * K := by positivity
  have hT_ge : max (96 * Δ * K / ε ^ 2) (8 * Δ * K * R1 / ε ^ 4) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast le_max_right 1 _)
  refine ⟨nestedSgd_convergence hA1 hA2 hell hgradEll hc heta_meas hinner_int hε herr x₀ hΔ
      (le_max_left 1 _) ((le_max_left _ _).trans hT_ge) ((le_max_right _ _).trans hT_ge), ?_⟩
  let A := max (96 * Δ * K) (8 * Δ * K * R1)
  have hT_le : (T : ℝ) ≤ (A + 1) / ε ^ 4 := by
    have hceil : (T : ℝ) ≤ max (max (96 * Δ * K / ε ^ 2) (8 * Δ * K * R1 / ε ^ 4)) 0 + 1 := by
      dsimp only [T]
      rcases le_or_gt (Nat.ceil (max (96 * Δ * K / ε ^ 2) (8 * Δ * K * R1 / ε ^ 4))) 1 with
        hc1 | hc1
      · rw [max_eq_left hc1, Nat.cast_one]
        linarith [le_max_right (max (96 * Δ * K / ε ^ 2) (8 * Δ * K * R1 / ε ^ 4)) (0 : ℝ)]
      · rw [max_eq_right hc1.le]
        exact (Nat.ceil_lt_add_one (by positivity)).le.trans
          (by linarith [le_max_left (max (96 * Δ * K / ε ^ 2) (8 * Δ * K * R1 / ε ^ 4)) (0 : ℝ)])
    have hm1 : 96 * Δ * K / ε ^ 2 ≤ A / ε ^ 4 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      calc 96 * Δ * K * ε ^ 4 ≤ A * ε ^ 4 :=
            mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
        _ ≤ A * ε ^ 2 := mul_le_mul_of_nonneg_left hε4_le_ε2 (le_trans hA1_nn (le_max_left _ _))
    have hm2 : 8 * Δ * K * R1 / ε ^ 4 ≤ A / ε ^ 4 :=
      div_le_div_of_nonneg_right (le_max_right _ _) (by positivity)
    have h0 : (0 : ℝ) ≤ A / ε ^ 4 := div_nonneg (le_trans hA1_nn (le_max_left _ _)) (by positivity)
    have h1 : (1 : ℝ) ≤ 1 / ε ^ 4 := (one_le_div (by positivity)).2 hε4_le1
    linarith [max_le (max_le hm1 hm2) h0, show (A + 1) / ε ^ 4 = A / ε ^ 4 + 1 / ε ^ 4 by ring]
  exact hT_le.trans_eq (by
    rw [show (-4 : ℤ) = -(4 : ℕ) by rfl, zpow_neg, zpow_natCast, div_eq_mul_inv])

end NestedSgdConvergence

end Papers.arxiv_2503_22923

end
