module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hassaan Hashmi, Spyridon Pougkakiotis,
   Dionysis Kalogerias, "Data-Driven Two-Stage IRS-Aided Sumrate Maximization with Inexact
   Precoding", arXiv:2509.16776 (v1), https://arxiv.org/abs/2509.16776v1. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_16776.Convergence
public import Papers.arxiv_2509_16776.Defs
public import Papers.arxiv_2509_16776.MoreauDescent
public import Papers.arxiv_2509_16776.SimulationModel
public import Papers.arxiv_2509_16776.SumrateRegularity

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod
import Papers.arxiv_2509_16776.WeakConvexityAndSelection
import TauCeti.MeasureTheory.Integral.Pi

/-!
# Main Non-Asymptotic Convergence Theorems for iZoSGA (Theorem 1 and Corollary)

Finite-horizon trajectory telescoping bound, non-asymptotic convergence rate of Algorithm 1
(`iZoSGA-WMMSE`, Theorem 1), Łojasiewicz oracle suboptimality convergence rate corollary, and a
non-degenerate intended-domain witness over `stochasticDiagChannel` for `arXiv:2509.16776v1`.

All main convergence results derive continuity, weak convexity of
$\phi = -f + \delta_\Theta$, smoothness constants, and a jointly measurable exact second-stage
maximizer selector directly from full Assumption A (`SatisfiesAssumptionA`) with
$\xi \ge 1/2$, compact convex $\Theta$, and `IsInexactOracle` / `HasSuboptimalityBound`.

## Main declarations

- `izosga_finite_horizon_bound`: explicit finite-horizon bound on the iterate-averaged squared
  gradient norm of the composite Moreau envelope $\phi^{1/(2\rho)}$.
- `thm_convergence_analysis`: Theorem 1 establishing weak convexity of $-f$ on $\Theta$ for all
  $\rho \ge \rho_0 > 0$ and $\mathcal{O}(\mathrm{tol}^2 + \bar{\varepsilon})$ non-asymptotic
  convergence for a positive stepsize schedule $\eta(T) > 0$,
  $T + 1 \ge c_T \sqrt{S}\,\mathrm{tol}^{-4}$, and $0 < \mu \le c_\mu / \sqrt{(M K)(T + 1)}$.
- `izosga_lojasiewicz_convergence_rate`: Łojasiewicz suboptimality corollary yielding
  $\mathcal{O}(\mathrm{tol}^2 + \frac{1}{T+1}\sum_{t=0}^T
  \mathbb{E}[\widetilde{\varepsilon}_t(\boldsymbol{\theta}_t, \omega_t)^\xi])$.
- `exists_nonvacuous_convergence_setup`: joint non-degenerate instantiation of
  `thm_convergence_analysis` on `stochasticDiagChannel` with strictly non-constant $f$, non-zero
  initial Moreau gradient, and strictly suboptimal oracle.

## Source correspondence

- `izosga_icassp.tex` (`sec:conv_anal`, `thm: convergence analysis`, lines 286–293, eq. (7)):
  `izosga_finite_horizon_bound` and `thm_convergence_analysis`.
- `izosga_icassp.tex` (`sec:conv_anal`, lines 328–330): `izosga_lojasiewicz_convergence_rate`.

## Formalization notes

- `izosga_icassp.tex` (line 266, `arXiv:2509.16776v1`): weak convexity of
  $\phi = -f + \delta_\Theta$ requires coupling `HasLojasiewiczPropertyOn` with
  $1/2 \le \xi$ (counterexample under channel regularity alone and derivation under full
  Assumption A with $\xi \ge 1/2$ are proved in `WeakConvexityAndSelection.lean`).
-/

public section

open Filter MeasureTheory Set Topology
open scoped ENNReal NNReal RealInnerProductSpace Gradient

namespace Papers.arxiv_2509_16776

private lemma isProbabilityMeasure_izosgaStepMeasure {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (S : ℕ) :
    IsProbabilityMeasure (izosgaStepMeasure (Ω := Ω) S) := by
  refine ⟨?_⟩
  rw [izosgaStepMeasure_def, ← Set.univ_prod_univ, Measure.prod_prod,
    measure_univ, measure_univ, mul_one]

private lemma isProbabilityMeasure_izosgaTrajMeasure {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)] (S T : ℕ) :
    IsProbabilityMeasure (izosgaTrajMeasure (Ω := Ω) S T) := by
  have := isProbabilityMeasure_izosgaStepMeasure (Ω := Ω) S
  refine ⟨?_⟩
  rw [izosgaTrajMeasure_def, Measure.pi_univ]
  simp [IsProbabilityMeasure.measure_univ]

private lemma integrable_traj_eps {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (alpha sigmaSq : Fin K → ℝ) (hσ : ∀ k, 0 < sigmaSq k)
    (H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (Theta : Set (EuclideanSpace ℝ (Fin S)))
    (hclosed : IsClosed Theta) (hconv : Convex ℝ Theta)
    (hH_uncurry : Measurable (Function.uncurry H))
    (eta mu : ℝ)
    (Wtilde : ℕ → EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K)
    (hWtilde_meas : ∀ t, Measurable (Function.uncurry (Wtilde t)))
    {eps : ℕ → EuclideanSpace ℝ (Fin S) → Ω → ℝ}
    (heps_meas : ∀ t, Measurable (Function.uncurry (eps t)))
    (heps_nn : ∀ t, ∀ theta ∈ Theta, ∀ᵐ omega, 0 ≤ eps t theta omega)
    {B_eps : ℝ}
    (hint_eps_unif : ∀ t, ∀ theta ∈ Theta,
      Integrable (fun omega ↦ eps t theta omega) ∧ (∫ omega, eps t theta omega) ≤ B_eps)
    {theta0 : EuclideanSpace ℝ (Fin S)} (htheta0 : theta0 ∈ Theta)
    (T t : ℕ) (ht : t < T + 1) :
    Integrable (fun xi ↦ eps t
      (izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T xi t)
      (xi ⟨t, ht⟩).1) (izosgaTrajMeasure S T) := by
  let μ_traj := izosgaTrajMeasure (Ω := Ω) S T
  let θ_seq := izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T
  let i : Fin (T + 1) := ⟨t, ht⟩
  let epsFn : (Fin (T + 1) → Ω × EuclideanSpace ℝ (Fin S)) → ℝ :=
    fun xi ↦ eps t (θ_seq xi t) (xi i).1
  have := isProbabilityMeasure_izosgaStepMeasure (Ω := Ω) S
  have := isProbabilityMeasure_izosgaTrajMeasure (Ω := Ω) S T
  have hθ_meas : Measurable (fun xi ↦ θ_seq xi t) :=
    measurable_izosgaTrajIterate alpha hσ hH_uncurry Theta eta mu hWtilde_meas theta0 T t
  have hθ_mem : ∀ xi, θ_seq xi t ∈ Theta := fun xi ↦
    izosgaTrajIterate_mem alpha sigmaSq H hclosed hconv eta mu Wtilde htheta0 T xi t
  have hepsFn_meas : Measurable epsFn :=
    (heps_meas t).comp (hθ_meas.prodMk (measurable_fst.comp (measurable_pi_apply i)))
  refine ⟨hepsFn_meas.aestronglyMeasurable, ?_⟩
  have h_enorm : ∀ xi,
      (∫⁻ y, ‖epsFn (Function.update xi i y)‖ₑ ∂(izosgaStepMeasure S)) ≤
        ENNReal.ofReal B_eps := by
    intro xi
    have h_upd : ∀ y : Ω × EuclideanSpace ℝ (Fin S),
        epsFn (Function.update xi i y) = eps t (θ_seq xi t) y.1 := fun y ↦ by
      dsimp only [epsFn]
      rw [Function.update_self]
      congr 1
      exact izosgaTrajIterate_update_of_le
        alpha sigmaSq H Theta eta mu Wtilde theta0 T xi i y le_rfl
    simp_rw [h_upd]
    have h_ae_y : ∀ᵐ y ∂(izosgaStepMeasure S),
        ‖eps t (θ_seq xi t) y.1‖ₑ = ENNReal.ofReal (eps t (θ_seq xi t) y.1) := by
      rw [izosgaStepMeasure_def]
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (heps_nn t (θ_seq xi t) (hθ_mem xi))] with y hy
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg hy]
    rw [lintegral_congr_ae h_ae_y]
    have hmeas_y : Measurable (fun y : Ω × EuclideanSpace ℝ (Fin S) ↦
        ENNReal.ofReal (eps t (θ_seq xi t) y.1)) :=
      ENNReal.measurable_ofReal.comp
        (((heps_meas t).comp
          (measurable_const.prodMk measurable_id)).comp measurable_fst)
    have hprod_l : (∫⁻ y : Ω × EuclideanSpace ℝ (Fin S),
        ENNReal.ofReal (eps t (θ_seq xi t) y.1) ∂(izosgaStepMeasure S)) =
        ∫⁻ omega, ENNReal.ofReal (eps t (θ_seq xi t) omega) := by
      rw [izosgaStepMeasure_def, MeasureTheory.lintegral_prod _ hmeas_y.aemeasurable]
      simp [lintegral_const]
    rw [hprod_l, ← ofReal_integral_eq_lintegral_ofReal
      (hint_eps_unif t (θ_seq xi t) (hθ_mem xi)).1
      (heps_nn t (θ_seq xi t) (hθ_mem xi))]
    exact ENNReal.ofReal_le_ofReal (hint_eps_unif t (θ_seq xi t) (hθ_mem xi)).2
  have hpi_eq := TauCeti.lintegral_pi_update
    (fun _ : Fin (T + 1) ↦ izosgaStepMeasure S) hepsFn_meas.eNorm i
  have hle_lint : (∫⁻ xi, ‖epsFn xi‖ₑ ∂μ_traj) ≤ ENNReal.ofReal B_eps := by
    dsimp only [μ_traj]
    rw [izosgaTrajMeasure_def, ← hpi_eq]
    calc (∫⁻ xi, ∫⁻ y, ‖epsFn (Function.update xi i y)‖ₑ ∂(izosgaStepMeasure S)
            ∂(Measure.pi fun _ : Fin (T + 1) ↦ izosgaStepMeasure S))
        ≤ ∫⁻ _xi, ENNReal.ofReal B_eps
            ∂(Measure.pi fun _ : Fin (T + 1) ↦ izosgaStepMeasure S) :=
          lintegral_mono h_enorm
      _ = ENNReal.ofReal B_eps := by simp
  exact hle_lint.trans_lt ENNReal.ofReal_lt_top

private lemma expected_moreauObj_step_le {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {alpha sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    {P rho eta mu MF BH LH LgradH L1 GFH LFW DTheta B_eps : ℝ}
    {C : PrecoderSpace M K → ℝ} {xiExp CH : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    (hclosed : IsClosed Theta) (hconv : Convex ℝ Theta)
    (hcont : Continuous (firstStageObj alpha sigmaSq P H))
    (hwc : NonsmoothOptimization.IsWeaklyConvexOn rho Theta
      (fun z ↦ -firstStageObj alpha sigmaSq P H z))
    (hP : 0 ≤ P) (hrho : 0 < rho) (heta : 0 < eta) (hmu : 0 < mu)
    (hLH : 0 < LH) (hLgradH : 0 < LgradH) (hGFH : 0 < GFH) (hLFW : 0 < LFW)
    (hloj : HasLojasiewiczPropertyOn alpha sigmaSq P H Theta C xiExp)
    (hxi : 1 / 2 ≤ xiExp)
    (hC_bd : ∀ z ∈ Theta, ∀ᵐ omega, C (H z omega) ≤ CH)
    (hDTheta : ∀ x ∈ Theta, ∀ y ∈ Theta, ‖x - y‖ ≤ DTheta)
    (hint_val : ∀ z ∈ Theta, Integrable (fun omega ↦ secondStageVal alpha sigmaSq P (H z omega)))
    (hval_bd : ∀ᵐ omega, ∀ z, |secondStageVal alpha sigmaSq P (H z omega)| ≤ MF)
    (hH_uncurry : Measurable (Function.uncurry H))
    (hH_ae : ∀ᵐ omega,
      ContDiff ℝ 2 (fun theta ↦ H theta omega) ∧
      (∀ theta, ‖H theta omega‖ ≤ BH) ∧
      LipschitzWith (Real.toNNReal LH) (fun theta ↦ H theta omega) ∧
      (∀ theta₁ theta₂,
        ‖fderiv ℝ (fun theta ↦ H theta omega) theta₁ -
          fderiv ℝ (fun theta ↦ H theta omega) theta₂‖ ≤ LgradH * ‖theta₁ - theta₂‖))
    (hF_grad_bd : ∀ W ∈ feasiblePrecoders M K P, ∀ W' ∈ feasiblePrecoders M K P,
      ∀ H' ∈ Metric.closedBall (0 : PrecoderSpace M K) BH,
        ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) H'‖ ≤ GFH ∧
        ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) H' -
          fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W' z) H'‖ ≤ LFW * ‖W - W'‖)
    (hF_comp_lip : ∀ᵐ omega, ∀ W ∈ feasiblePrecoders M K P, ∀ theta₁ theta₂,
      ‖fderiv ℝ (fun theta ↦ weightedSumrate alpha sigmaSq W (H theta omega)) theta₁ -
        fderiv ℝ (fun theta ↦ weightedSumrate alpha sigmaSq W (H theta omega)) theta₂‖ ≤
        L1 * ‖theta₁ - theta₂‖)
    {Wtilde Wstar : ℕ → EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {eps : ℕ → EuclideanSpace ℝ (Fin S) → Ω → ℝ}
    (hWtilde_meas : ∀ t, Measurable (Function.uncurry (Wtilde t)))
    (hWstar_meas : ∀ t, Measurable (Function.uncurry (Wstar t)))
    (heps_meas : ∀ t, Measurable (Function.uncurry (eps t)))
    (hWtilde_mem : ∀ t, ∀ theta ∈ Theta, ∀ᵐ omega, Wtilde t theta omega ∈ feasiblePrecoders M K P)
    (hWstar_arg : ∀ t, ∀ theta ∈ Theta, ∀ᵐ omega,
      Wstar t theta omega ∈ secondStageArgmax alpha sigmaSq P (H theta omega))
    (heps_bound : ∀ t, ∀ theta ∈ Theta, ∀ᵐ omega,
      0 ≤ eps t theta omega ∧ ‖Wtilde t theta omega - Wstar t theta omega‖ ≤ eps t theta omega)
    (hint_eps_unif : ∀ t, ∀ theta ∈ Theta,
      Integrable (fun omega ↦ eps t theta omega) ∧ (∫ omega, eps t theta omega) ≤ B_eps)
    {theta0 : EuclideanSpace ℝ (Fin S)} (htheta0 : theta0 ∈ Theta)
    (T t : ℕ) (ht : t < T + 1) :
    let μ_traj := izosgaTrajMeasure S T
    let θ_seq := izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T
    (∫ xi, moreauObj alpha sigmaSq P H Theta (2 * rho) (θ_seq xi (t + 1)) ∂μ_traj) -
      (∫ xi, moreauObj alpha sigmaSq P H Theta (2 * rho) (θ_seq xi t) ∂μ_traj) ≤
      -(eta / 8) *
          (∫ xi, ‖gradient (moreauObj alpha sigmaSq P H Theta (2 * rho)) (θ_seq xi t)‖ ^ 2
            ∂μ_traj) +
        2 * rho * eta * LFW * LH * (S : ℝ) * DTheta *
          (∫ xi, eps t (θ_seq xi t) (xi ⟨t, ht⟩).1 ∂μ_traj) +
        2 * rho * eta * GFH * LgradH * mu * Real.sqrt S * DTheta +
        3 * rho * eta ^ 2 * (GFH * LH) ^ 2 * (S : ℝ) ^ 2 := by
  intro μ_traj θ_seq
  have hstep_prob := isProbabilityMeasure_izosgaStepMeasure (Ω := Ω) S
  have htraj_prob := isProbabilityMeasure_izosgaTrajMeasure (Ω := Ω) S T
  have : IsFiniteMeasure (izosgaStepMeasure (Ω := Ω) S) :=
    ⟨by rw [hstep_prob.measure_univ]; exact ENNReal.one_lt_top⟩
  have : IsFiniteMeasure μ_traj :=
    ⟨by rw [htraj_prob.measure_univ]; exact ENNReal.one_lt_top⟩
  have hne : Theta.Nonempty := ⟨theta0, htheta0⟩
  have hmoreau_cont : Continuous (moreauObj alpha sigmaSq P H Theta (2 * rho)) :=
    continuous_iff_continuousAt.mpr fun u ↦
      (hasGradientAt_moreauObj hne hclosed hconv hcont hwc hrho u).continuousAt
  have hgrad_meas : Measurable (gradient (moreauObj alpha sigmaSq P H Theta (2 * rho))) :=
    measurable_gradient_moreauObj hne hclosed hconv hcont hwc hrho
  obtain ⟨hmoreau_lo, hmoreau_hi⟩ := moreauObj_bounds_of_secondStageVal_le
    hne hclosed hconv hcont hwc hrho hint_val hval_bd
  have hθ_meas : ∀ k, Measurable (fun xi ↦ θ_seq xi k) := fun k ↦
    measurable_izosgaTrajIterate alpha hσ hH_uncurry Theta eta mu hWtilde_meas theta0 T k
  have hθ_mem : ∀ xi k, θ_seq xi k ∈ Theta := fun xi k ↦
    izosgaTrajIterate_mem alpha sigmaSq H hclosed hconv eta mu Wtilde htheta0 T xi k
  have hmoreau_int : ∀ k,
      Integrable (fun xi ↦ moreauObj alpha sigmaSq P H Theta (2 * rho) (θ_seq xi k)) μ_traj := by
    intro k
    refine Integrable.of_bound (hmoreau_cont.measurable.comp (hθ_meas k)).aestronglyMeasurable MF ?_
    refine Filter.Eventually.of_forall fun xi ↦ ?_
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨hmoreau_lo _, hmoreau_hi _ (hθ_mem xi k)⟩
  have hgrad_int :
      Integrable (fun xi ↦
        ‖gradient (moreauObj alpha sigmaSq P H Theta (2 * rho)) (θ_seq xi t)‖ ^ 2) μ_traj := by
    refine Integrable.of_bound
      ((hgrad_meas.comp (hθ_meas t)).norm.pow_const 2).aestronglyMeasurable
      (4 * rho ^ 2 * DTheta ^ 2) ?_
    refine Filter.Eventually.of_forall fun xi ↦ ?_
    obtain ⟨_, _, _, hhat_mem, _, _⟩ :=
      existsUnique_proximal_compositeObj hne hclosed hconv hcont hwc hrho (θ_seq xi t)
    have hsq := norm_gradient_moreauObj_sq hne hclosed hconv hcont hwc hrho (θ_seq xi t)
    have hdiff := hDTheta (θ_seq xi t) (hθ_mem xi t) _ hhat_mem
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hsq]
    gcongr
  let i : Fin (T + 1) := ⟨t, ht⟩
  let epsFn : (Fin (T + 1) → Ω × EuclideanSpace ℝ (Fin S)) → ℝ :=
    fun xi ↦ eps t (θ_seq xi t) (xi i).1
  have hepsFn_int : Integrable epsFn μ_traj :=
    integrable_traj_eps alpha sigmaSq hσ H Theta hclosed hconv hH_uncurry eta mu Wtilde
      hWtilde_meas heps_meas (fun k theta htheta ↦ (heps_bound k theta htheta).mono fun _ h ↦ h.1)
      hint_eps_unif htheta0 T t ht
  have hepsFn_int' :
      Integrable epsFn (Measure.pi fun _ : Fin (T + 1) ↦ izosgaStepMeasure S) := by
    have h := hepsFn_int
    dsimp only [μ_traj] at h
    rwa [izosgaTrajMeasure_def] at h
  have heps_disint :
      (∫ xi, (∫ omega, eps t (θ_seq xi t) omega) ∂μ_traj) = ∫ xi, epsFn xi ∂μ_traj := by
    have hpi := TauCeti.integral_integral_update_pi
      (fun _ : Fin (T + 1) ↦ izosgaStepMeasure S) i hepsFn_int'
    dsimp only [μ_traj]
    rw [izosgaTrajMeasure_def, ← hpi]
    refine integral_congr_ae (Filter.Eventually.of_forall fun xi ↦ ?_)
    have h_upd : ∀ y : Ω × EuclideanSpace ℝ (Fin S),
        epsFn (Function.update xi i y) = eps t (θ_seq xi t) y.1 := fun y ↦ by
      dsimp only [epsFn]
      rw [Function.update_self]
      congr 1
      exact izosgaTrajIterate_update_of_le
        alpha sigmaSq H Theta eta mu Wtilde theta0 T xi i y le_rfl
    simp_rw [h_upd]
    rw [izosgaStepMeasure_def]
    have hint_y : Integrable (fun y : Ω × EuclideanSpace ℝ (Fin S) ↦ eps t (θ_seq xi t) y.1)
        (volume.prod (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)))) :=
      (hint_eps_unif t (θ_seq xi t) (hθ_mem xi t)).1.comp_fst
        (ProbabilityTheory.stdGaussian (EuclideanSpace ℝ (Fin S)))
    rw [MeasureTheory.integral_prod _ hint_y]
    simp [integral_const, probReal_univ]
  let diffFn : (Fin (T + 1) → Ω × EuclideanSpace ℝ (Fin S)) → ℝ :=
    fun xi ↦ moreauObj alpha sigmaSq P H Theta (2 * rho) (θ_seq xi (t + 1)) -
      moreauObj alpha sigmaSq P H Theta (2 * rho) (θ_seq xi t)
  have hdiffFn_int : Integrable diffFn μ_traj :=
    (hmoreau_int (t + 1)).sub (hmoreau_int t)
  let rhsOuter : (Fin (T + 1) → Ω × EuclideanSpace ℝ (Fin S)) → ℝ := fun xi ↦
    -(eta / 8) *
        ‖gradient (moreauObj alpha sigmaSq P H Theta (2 * rho)) (θ_seq xi t)‖ ^ 2 +
      2 * rho * eta * LFW * LH * (S : ℝ) * DTheta * (∫ omega, eps t (θ_seq xi t) omega) +
      2 * rho * eta * GFH * LgradH * mu * Real.sqrt S * DTheta +
      3 * rho * eta ^ 2 * (GFH * LH) ^ 2 * (S : ℝ) ^ 2
  have h_inner_int : Integrable (fun xi ↦
      ∫ y : Ω × EuclideanSpace ℝ (Fin S), diffFn (Function.update xi i y)
        ∂(izosgaStepMeasure S)) μ_traj := by
    have hmeas_in : Measurable (fun xi ↦
        ∫ y : Ω × EuclideanSpace ℝ (Fin S), diffFn (Function.update xi i y)
          ∂(izosgaStepMeasure S)) := by
      have hmeas_pair : Measurable (fun p :
          (Fin (T + 1) → Ω × EuclideanSpace ℝ (Fin S)) × (Ω × EuclideanSpace ℝ (Fin S)) ↦
          diffFn (Function.update p.1 i p.2)) := by
        have hupd_meas : Measurable (fun p :
            (Fin (T + 1) → Ω × EuclideanSpace ℝ (Fin S)) × (Ω × EuclideanSpace ℝ (Fin S)) ↦
            Function.update p.1 i p.2) :=
          Measurable.of_eval fun j ↦ by
            by_cases hj : j = i
            · subst hj
              have heq : (fun p :
                  (Fin (T + 1) → Ω × EuclideanSpace ℝ (Fin S)) × (Ω × EuclideanSpace ℝ (Fin S)) ↦
                  Function.update p.1 i p.2 i) = Prod.snd :=
                funext fun p ↦ Function.update_self i p.2 p.1
              rw [heq]
              exact measurable_snd
            · have heq : (fun p :
                  (Fin (T + 1) → Ω × EuclideanSpace ℝ (Fin S)) × (Ω × EuclideanSpace ℝ (Fin S)) ↦
                  Function.update p.1 i p.2 j) = (fun f ↦ f j) ∘ Prod.fst :=
                funext fun p ↦ Function.update_of_ne hj p.2 p.1
              rw [heq]
              exact (measurable_pi_apply j).comp measurable_fst
        exact ((hmoreau_cont.measurable.comp (hθ_meas (t + 1))).sub
          (hmoreau_cont.measurable.comp (hθ_meas t))).comp hupd_meas
      exact hmeas_pair.stronglyMeasurable.integral_prod_right'.measurable
    refine Integrable.of_bound hmeas_in.aestronglyMeasurable (2 * MF) ?_
    refine Filter.Eventually.of_forall fun xi ↦ ?_
    calc ‖∫ y : Ω × EuclideanSpace ℝ (Fin S), diffFn (Function.update xi i y)
            ∂(izosgaStepMeasure S)‖
        ≤ ∫ _y : Ω × EuclideanSpace ℝ (Fin S), 2 * MF ∂(izosgaStepMeasure S) := by
          refine norm_integral_le_of_norm_le (integrable_const _)
            (Filter.Eventually.of_forall fun y ↦ ?_)
          have h1 := hmoreau_lo (θ_seq (Function.update xi i y) (t + 1))
          have h2 := hmoreau_hi _ (hθ_mem (Function.update xi i y) (t + 1))
          have h3 := hmoreau_lo (θ_seq (Function.update xi i y) t)
          have h4 := hmoreau_hi _ (hθ_mem (Function.update xi i y) t)
          rw [Real.norm_eq_abs, abs_le]
          dsimp only [diffFn]
          constructor <;> linarith
      _ = 2 * MF := by simp [integral_const, probReal_univ]
  have h_eps_outer_int : Integrable (fun xi ↦ ∫ omega, eps t (θ_seq xi t) omega) μ_traj := by
    have hmeas_e : Measurable (fun xi ↦ ∫ omega, eps t (θ_seq xi t) omega) := by
      have hmeas_pair : Measurable (fun p :
          (Fin (T + 1) → Ω × EuclideanSpace ℝ (Fin S)) × Ω ↦ eps t (θ_seq p.1 t) p.2) :=
        (heps_meas t).comp ((hθ_meas t).comp measurable_fst |>.prodMk measurable_snd)
      exact hmeas_pair.stronglyMeasurable.integral_prod_right'.measurable
    refine Integrable.of_bound hmeas_e.aestronglyMeasurable B_eps ?_
    refine Filter.Eventually.of_forall fun xi ↦ ?_
    have hnn : 0 ≤ ∫ omega, eps t (θ_seq xi t) omega :=
      integral_nonneg_of_ae ((heps_bound t (θ_seq xi t) (hθ_mem xi t)).mono fun _ h ↦ h.1)
    rw [Real.norm_eq_abs, abs_of_nonneg hnn]
    exact (hint_eps_unif t (θ_seq xi t) (hθ_mem xi t)).2
  have hrhsOuter_int : Integrable rhsOuter μ_traj := by
    dsimp only [rhsOuter]
    exact (((hgrad_int.const_mul _).add (h_eps_outer_int.const_mul _)).add
      (integrable_const _)).add (integrable_const _)
  have hpoint_xi : ∀ xi,
      (∫ y : Ω × EuclideanSpace ℝ (Fin S), diffFn (Function.update xi i y)
        ∂(izosgaStepMeasure S)) ≤ rhsOuter xi := by
    intro xi
    have h_upd_eq : ∀ y : Ω × EuclideanSpace ℝ (Fin S),
        diffFn (Function.update xi i y) =
          moreauObj alpha sigmaSq P H Theta (2 * rho)
              (izosgaStep alpha sigmaSq H Theta eta mu (Wtilde t) (θ_seq xi t) y.1 y.2) -
            moreauObj alpha sigmaSq P H Theta (2 * rho) (θ_seq xi t) := fun y ↦ by
      have h0 : θ_seq (Function.update xi i y) t = θ_seq xi t :=
        izosgaTrajIterate_update_of_le alpha sigmaSq H Theta eta mu Wtilde theta0 T xi i y le_rfl
      have h1 : θ_seq (Function.update xi i y) (t + 1) =
          izosgaStep alpha sigmaSq H Theta eta mu (Wtilde t) (θ_seq xi t) y.1 y.2 := by
        dsimp only [θ_seq] at h0 ⊢
        rw [izosgaTrajIterate_succ_of_lt alpha sigmaSq H Theta eta mu Wtilde theta0 T
          (Function.update xi i y) ht, Function.update_self, h0]
      dsimp only [diffFn]
      rw [h0, h1]
    simp_rw [h_upd_eq]
    exact one_point_expected_moreauObj_step_le hσ hclosed hconv hcont hwc hP hrho heta hmu
      hLH hLgradH hGFH hLFW hloj hxi hC_bd hDTheta hint_val hval_bd hH_uncurry hH_ae
      hF_grad_bd hF_comp_lip (hθ_mem xi t)
      ((hWtilde_meas t).comp (measurable_const.prodMk measurable_id))
      ((hWstar_meas t).comp (measurable_const.prodMk measurable_id))
      (hWtilde_mem t _ (hθ_mem xi t)) (hWstar_arg t _ (hθ_mem xi t))
      (heps_bound t _ (hθ_mem xi t))
      (hint_eps_unif t _ (hθ_mem xi t)).1
      (measurable_izosgaStep_uncurry alpha hσ hH_uncurry Theta eta mu (hWtilde_meas t))
  have hdiffFn_int' :
      Integrable diffFn (Measure.pi fun _ : Fin (T + 1) ↦ izosgaStepMeasure S) := by
    have h := hdiffFn_int
    dsimp only [μ_traj] at h
    rwa [izosgaTrajMeasure_def] at h
  have hpi_diff := TauCeti.integral_integral_update_pi
    (fun _ : Fin (T + 1) ↦ izosgaStepMeasure S) i hdiffFn_int'
  have h_lhs : (∫ xi, moreauObj alpha sigmaSq P H Theta (2 * rho) (θ_seq xi (t + 1)) ∂μ_traj) -
      (∫ xi, moreauObj alpha sigmaSq P H Theta (2 * rho) (θ_seq xi t) ∂μ_traj) =
      ∫ xi, diffFn xi ∂μ_traj :=
    (integral_sub (hmoreau_int (t + 1)) (hmoreau_int t)).symm
  rw [h_lhs]
  have h_pi_rew : (∫ xi, diffFn xi ∂μ_traj) =
      ∫ xi, (∫ y : Ω × EuclideanSpace ℝ (Fin S), diffFn (Function.update xi i y)
        ∂(izosgaStepMeasure S)) ∂μ_traj := by
    change (∫ xi, diffFn xi ∂(Measure.pi fun _ : Fin (T + 1) ↦ izosgaStepMeasure S)) =
      ∫ xi, (∫ y : Ω × EuclideanSpace ℝ (Fin S), diffFn (Function.update xi i y)
        ∂(izosgaStepMeasure S)) ∂(Measure.pi fun _ : Fin (T + 1) ↦ izosgaStepMeasure S)
    exact hpi_diff.symm
  rw [h_pi_rew]
  calc ∫ xi, (∫ y : Ω × EuclideanSpace ℝ (Fin S), diffFn (Function.update xi i y)
          ∂(izosgaStepMeasure S)) ∂μ_traj
      ≤ ∫ xi, rhsOuter xi ∂μ_traj := integral_mono h_inner_int hrhsOuter_int hpoint_xi
    _ = -(eta / 8) *
          (∫ xi, ‖gradient (moreauObj alpha sigmaSq P H Theta (2 * rho)) (θ_seq xi t)‖ ^ 2
            ∂μ_traj) +
        2 * rho * eta * LFW * LH * (S : ℝ) * DTheta *
          (∫ xi, epsFn xi ∂μ_traj) +
        2 * rho * eta * GFH * LgradH * mu * Real.sqrt S * DTheta +
        3 * rho * eta ^ 2 * (GFH * LH) ^ 2 * (S : ℝ) ^ 2 := by
        have h12 : Integrable (fun xi ↦
            -(eta / 8) *
              ‖gradient (moreauObj alpha sigmaSq P H Theta (2 * rho)) (θ_seq xi t)‖ ^ 2 +
            2 * rho * eta * LFW * LH * (S : ℝ) * DTheta *
              (∫ omega, eps t (θ_seq xi t) omega)) μ_traj :=
          (hgrad_int.const_mul _).add (h_eps_outer_int.const_mul _)
        set c₃ : ℝ := 2 * rho * eta * GFH * LgradH * mu * Real.sqrt S * DTheta +
          3 * rho * eta ^ 2 * (GFH * LH) ^ 2 * (S : ℝ) ^ 2
        have heq_r : rhsOuter = fun xi ↦
            (-(eta / 8) *
              ‖gradient (moreauObj alpha sigmaSq P H Theta (2 * rho)) (θ_seq xi t)‖ ^ 2 +
            2 * rho * eta * LFW * LH * (S : ℝ) * DTheta *
              (∫ omega, eps t (θ_seq xi t) omega)) + c₃ :=
          funext fun xi ↦ by dsimp only [rhsOuter, c₃]; ring
        rw [heq_r, integral_add h12 (integrable_const c₃),
          integral_add (hgrad_int.const_mul _) (h_eps_outer_int.const_mul _),
          integral_const_mul, integral_const_mul, heps_disint,
          integral_const, Measure.real, htraj_prob.measure_univ]
        simp only [ENNReal.toReal_one, one_smul, c₃]
        ring

/-- Explicit finite-horizon non-asymptotic convergence bound for Algorithm 1 (`iZoSGA`):
under Assumption A with $\xi \ge 1/2$, weak convexity of $-f$ on $\Theta$, and an inexact
precoding oracle sequence whose trajectory error is integrable, the iterate-averaged squared
gradient norm of the Moreau envelope $\phi^{1/(2\rho)}$ is bounded by
$\mathcal{O}(1/(\eta(T+1)) + \bar{\varepsilon} + \mu\sqrt{S} + \eta S^2)$. -/
theorem izosga_finite_horizon_bound {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    {alpha sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    {P rho eta mu MF CH BH LH LgradH GFH LFW DTheta : ℝ}
    {C : PrecoderSpace M K → ℝ} {xiExp : ℝ}
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    (hconv : Convex ℝ Theta) (hcomp : IsCompact Theta)
    (hwc : NonsmoothOptimization.IsWeaklyConvexOn rho Theta
      (fun z ↦ -firstStageObj alpha sigmaSq P H z))
    (hP : 0 ≤ P) (hrho : 0 < rho) (heta : 0 < eta) (hmu : 0 < mu)
    (hGFH : 0 < GFH) (hLFW : 0 < LFW)
    (hDTheta : ∀ x ∈ Theta, ∀ y ∈ Theta, ‖x - y‖ ≤ DTheta)
    (hDTheta_nn : 0 ≤ DTheta)
    (hA : SatisfiesAssumptionA alpha sigmaSq P H Theta C xiExp CH BH LH LgradH)
    (hxi : 1 / 2 ≤ xiExp)
    (hint_val : ∀ z ∈ Theta, Integrable (fun omega ↦ secondStageVal alpha sigmaSq P (H z omega)))
    (hval_bd : ∀ᵐ omega, ∀ z, |secondStageVal alpha sigmaSq P (H z omega)| ≤ MF)
    (hH_uncurry : Measurable (Function.uncurry H))
    (hF_grad_bd : ∀ W ∈ feasiblePrecoders M K P, ∀ W' ∈ feasiblePrecoders M K P,
      ∀ H' ∈ Metric.closedBall (0 : PrecoderSpace M K) BH,
        ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) H'‖ ≤ GFH ∧
        ‖fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W z) H' -
          fderiv ℝ (fun z ↦ weightedSumrate alpha sigmaSq W' z) H'‖ ≤ LFW * ‖W - W'‖)
    {Wtilde : ℕ → EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {eps : ℕ → EuclideanSpace ℝ (Fin S) → Ω → ℝ}
    (hWtilde_meas : ∀ t, Measurable (Function.uncurry (Wtilde t)))
    (horacle : ∀ t, IsInexactOracle volume alpha sigmaSq P H Theta (Wtilde t) (eps t))
    {theta0 : EuclideanSpace ℝ (Fin S)} (htheta0 : theta0 ∈ Theta)
    (T : ℕ)
    (hint_eps : ∀ (t : ℕ) (ht : t < T + 1),
      Integrable (fun xi ↦ eps t
        (izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T xi t)
        (xi ⟨t, ht⟩).1) (izosgaTrajMeasure S T)) :
    let μ_traj := izosgaTrajMeasure S T
    let θ_seq := izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T
    (1 / (T + 1 : ℝ)) * ∑ t ∈ (Finset.range (T + 1)).attach,
        (∫ xi, ‖gradient (moreauObj alpha sigmaSq P H Theta (2 * rho)) (θ_seq xi t.1)‖ ^ 2
          ∂μ_traj) ≤
      (16 * MF) / (eta * (T + 1 : ℝ)) +
        16 * rho * LFW * LH * (S : ℝ) * DTheta *
          ((1 / (T + 1 : ℝ)) * ∑ t ∈ (Finset.range (T + 1)).attach,
            (∫ xi, eps t.1 (θ_seq xi t.1)
              (xi ⟨t.1, Finset.mem_range.mp t.2⟩).1 ∂μ_traj)) +
        16 * rho * GFH * LgradH * mu * Real.sqrt S * DTheta +
        24 * rho * eta * (GFH * LH) ^ 2 * (S : ℝ) ^ 2 := by
  intro μ_traj θ_seq
  have hclosed : IsClosed Theta := hcomp.isClosed
  have hne : Theta.Nonempty := ⟨theta0, htheta0⟩
  have hLH : 0 < LH := hA.2.2.2.1
  have hLgradH : 0 < LgradH := hA.2.2.2.2.1
  have hC_bd := hA.2.2.2.2.2.1
  have hH_ae := hA.2.2.2.2.2.2.2
  have hcont : Continuous (firstStageObj alpha sigmaSq P H) :=
    continuous_firstStageObj hσ hP hA.2
  obtain ⟨_, _, _, _, L1, _, _, _, hF_comp_lip, _, _⟩ :=
    exists_composed_weightedSumrate_smooth_bounds alpha hσ hP hA.2
  have hWstar_ex : ∀ t, ∃ Wstar : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K,
      Measurable (Function.uncurry Wstar) ∧
      (∀ theta omega, Wstar theta omega ∈ secondStageArgmax alpha sigmaSq P (H theta omega)) ∧
      (∀ theta ∈ Theta, ∀ᵐ omega,
        ‖Wtilde t theta omega - Wstar theta omega‖ ≤ eps t theta omega) :=
    fun t ↦ exists_measurable_argmax_selector_of_isInexactOracle hσ hP hH_uncurry
      (hWtilde_meas t) (horacle t)
  choose Wstar hWstar_meas hWstar_arg hWstar_dist using hWstar_ex
  let eps_eff : ℕ → EuclideanSpace ℝ (Fin S) → Ω → ℝ :=
    fun t theta omega ↦ min (eps t theta omega) (2 * Real.sqrt P)
  have heps_eff_meas : ∀ t, Measurable (Function.uncurry (eps_eff t)) := fun t ↦
    (horacle t).1.min measurable_const
  have heps_eff_bound : ∀ t, ∀ theta ∈ Theta, ∀ᵐ omega,
      0 ≤ eps_eff t theta omega ∧
      ‖Wtilde t theta omega - Wstar t theta omega‖ ≤ eps_eff t theta omega := by
    intro t theta htheta
    filter_upwards [(horacle t).2 theta htheta, hWstar_dist t theta htheta] with
      omega ⟨hWt_mem, heps0, _⟩ hdist
    have hWs_mem : Wstar t theta omega ∈ feasiblePrecoders M K P :=
      (mem_secondStageArgmax_iff.mp (hWstar_arg t theta omega)).1
    have hWt_norm : ‖Wtilde t theta omega‖ ≤ Real.sqrt P :=
      Real.le_sqrt_of_sq_le (mem_feasiblePrecoders_iff.mp hWt_mem)
    have hWs_norm : ‖Wstar t theta omega‖ ≤ Real.sqrt P :=
      Real.le_sqrt_of_sq_le (mem_feasiblePrecoders_iff.mp hWs_mem)
    have hnorm_le : ‖Wtilde t theta omega - Wstar t theta omega‖ ≤ 2 * Real.sqrt P := by
      calc ‖Wtilde t theta omega - Wstar t theta omega‖
          ≤ ‖Wtilde t theta omega‖ + ‖Wstar t theta omega‖ := norm_sub_le _ _
        _ ≤ Real.sqrt P + Real.sqrt P := add_le_add hWt_norm hWs_norm
        _ = 2 * Real.sqrt P := by ring
    exact ⟨le_min heps0 (by positivity), le_min hdist hnorm_le⟩
  have hint_eps_eff_unif : ∀ t, ∀ theta ∈ Theta,
      Integrable (fun omega ↦ eps_eff t theta omega) ∧
      (∫ omega, eps_eff t theta omega) ≤ 2 * Real.sqrt P := by
    intro t theta htheta
    have hmeas_t : Measurable (fun omega ↦ eps_eff t theta omega) :=
      (heps_eff_meas t).comp (measurable_const.prodMk measurable_id)
    have hae_bd : ∀ᵐ omega, ‖eps_eff t theta omega‖ ≤ 2 * Real.sqrt P := by
      filter_upwards [heps_eff_bound t theta htheta] with omega ⟨h0, _⟩
      rw [Real.norm_eq_abs, abs_of_nonneg h0]
      exact min_le_right _ _
    have hint_t : Integrable (fun omega ↦ eps_eff t theta omega) :=
      Integrable.of_bound hmeas_t.aestronglyMeasurable (2 * Real.sqrt P) hae_bd
    refine ⟨hint_t, ?_⟩
    calc (∫ omega, eps_eff t theta omega)
        ≤ ∫ _omega, (2 * Real.sqrt P) :=
          integral_mono_ae hint_t (integrable_const _)
            (Filter.Eventually.of_forall fun _ ↦ min_le_right _ _)
      _ = 2 * Real.sqrt P := by simp [integral_const, probReal_univ]
  obtain ⟨hmoreau_lo, hmoreau_hi⟩ := moreauObj_bounds_of_secondStageVal_le
    hne hclosed hconv hcont hwc hrho hint_val hval_bd
  let Φ : ℕ → ℝ := fun k ↦
    ∫ xi, moreauObj alpha sigmaSq P H Theta (2 * rho) (θ_seq xi k) ∂μ_traj
  let G : ℕ → ℝ := fun k ↦
    ∫ xi, ‖gradient (moreauObj alpha sigmaSq P H Theta (2 * rho)) (θ_seq xi k)‖ ^ 2 ∂μ_traj
  have hstep_sum :
      ∑ t ∈ (Finset.range (T + 1)).attach, (Φ (t.1 + 1) - Φ t.1) ≤
        ∑ t ∈ (Finset.range (T + 1)).attach,
          (-(eta / 8) * G t.1 +
            2 * rho * eta * LFW * LH * (S : ℝ) * DTheta *
              (∫ xi, eps t.1 (θ_seq xi t.1)
                (xi ⟨t.1, Finset.mem_range.mp t.2⟩).1 ∂μ_traj) +
            2 * rho * eta * GFH * LgradH * mu * Real.sqrt S * DTheta +
            3 * rho * eta ^ 2 * (GFH * LH) ^ 2 * (S : ℝ) ^ 2) := by
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have ht : t.1 < T + 1 := Finset.mem_range.mp t.2
    have hstep_eff := expected_moreauObj_step_le hσ hclosed hconv hcont hwc hP hrho heta hmu
      hLH hLgradH hGFH hLFW hA.1 hxi hC_bd hDTheta hint_val hval_bd
      hH_uncurry hH_ae hF_grad_bd hF_comp_lip hWtilde_meas hWstar_meas heps_eff_meas
      (fun k theta htheta ↦ (horacle k).2 theta htheta |>.mono fun _ h ↦ h.1)
      (fun k _ _ ↦ Filter.Eventually.of_forall fun _ ↦ hWstar_arg k _ _)
      heps_eff_bound hint_eps_eff_unif htheta0 T t.1 ht
    have hint_eff_traj := integrable_traj_eps alpha sigmaSq hσ H Theta hclosed hconv hH_uncurry
      eta mu Wtilde hWtilde_meas heps_eff_meas
      (fun k theta htheta ↦ (heps_eff_bound k theta htheta).mono fun _ h ↦ h.1)
      hint_eps_eff_unif htheta0 T t.1 ht
    have heps_int_le :
        (∫ xi, eps_eff t.1 (θ_seq xi t.1) (xi ⟨t.1, ht⟩).1 ∂μ_traj) ≤
          ∫ xi, eps t.1 (θ_seq xi t.1) (xi ⟨t.1, ht⟩).1 ∂μ_traj :=
      integral_mono hint_eff_traj (hint_eps t.1 ht) (fun xi ↦ min_le_left _ _)
    have hcoef_nn : 0 ≤ 2 * rho * eta * LFW * LH * (S : ℝ) * DTheta := by positivity
    have hmul_le := mul_le_mul_of_nonneg_left heps_int_le hcoef_nn
    linarith
  have htele : ∑ t ∈ (Finset.range (T + 1)).attach, (Φ (t.1 + 1) - Φ t.1) = Φ (T + 1) - Φ 0 := by
    rw [Finset.sum_attach (Finset.range (T + 1)) (fun k ↦ Φ (k + 1) - Φ k),
      Finset.sum_range_sub Φ (T + 1)]
  have hΦ_diff : -2 * MF ≤ Φ (T + 1) - Φ 0 := by
    have hstep_prob := isProbabilityMeasure_izosgaStepMeasure (Ω := Ω) S
    have hprob_traj := isProbabilityMeasure_izosgaTrajMeasure (Ω := Ω) S T
    have : IsFiniteMeasure (izosgaStepMeasure (Ω := Ω) S) :=
      ⟨by rw [hstep_prob.measure_univ]; exact ENNReal.one_lt_top⟩
    have : IsFiniteMeasure μ_traj :=
      ⟨by rw [hprob_traj.measure_univ]; exact ENNReal.one_lt_top⟩
    have h0 : Φ 0 ≤ MF := by
      have h0_eq : Φ 0 = moreauObj alpha sigmaSq P H Theta (2 * rho) theta0 := by
        dsimp only [Φ, θ_seq]
        simp [izosgaTrajIterate_zero, integral_const, probReal_univ]
      rw [h0_eq]
      exact hmoreau_hi theta0 htheta0
    have hT1 : -MF ≤ Φ (T + 1) := by
      have hmoreau_cont : Continuous (moreauObj alpha sigmaSq P H Theta (2 * rho)) :=
        continuous_iff_continuousAt.mpr fun u ↦
          (hasGradientAt_moreauObj hne hclosed hconv hcont hwc hrho u).continuousAt
      have hint_T1 :
          Integrable (fun xi ↦ moreauObj alpha sigmaSq P H Theta (2 * rho) (θ_seq xi (T + 1)))
            μ_traj := by
        refine Integrable.of_bound
          (hmoreau_cont.measurable.comp
            (measurable_izosgaTrajIterate alpha hσ hH_uncurry Theta eta mu hWtilde_meas
              theta0 T (T + 1))).aestronglyMeasurable MF ?_
        refine Filter.Eventually.of_forall fun xi ↦ ?_
        rw [Real.norm_eq_abs, abs_le]
        exact ⟨hmoreau_lo _, hmoreau_hi _
          (izosgaTrajIterate_mem alpha sigmaSq H hclosed hconv eta mu Wtilde htheta0 T xi _)⟩
      calc -MF = ∫ _xi, (-MF) ∂μ_traj := by simp [integral_const, probReal_univ]
        _ ≤ Φ (T + 1) :=
            integral_mono (integrable_const (-MF)) hint_T1
              (fun xi ↦ hmoreau_lo (θ_seq xi (T + 1)))
    linarith
  have h_rhs_expand :
      (∑ t ∈ (Finset.range (T + 1)).attach,
        (-(eta / 8) * G t.1 +
          2 * rho * eta * LFW * LH * (S : ℝ) * DTheta *
            (∫ xi, eps t.1 (θ_seq xi t.1)
              (xi ⟨t.1, Finset.mem_range.mp t.2⟩).1 ∂μ_traj) +
          2 * rho * eta * GFH * LgradH * mu * Real.sqrt S * DTheta +
          3 * rho * eta ^ 2 * (GFH * LH) ^ 2 * (S : ℝ) ^ 2)) =
      -(eta / 8) * ∑ t ∈ (Finset.range (T + 1)).attach, G t.1 +
        2 * rho * eta * LFW * LH * (S : ℝ) * DTheta *
          ∑ t ∈ (Finset.range (T + 1)).attach,
            (∫ xi, eps t.1 (θ_seq xi t.1)
              (xi ⟨t.1, Finset.mem_range.mp t.2⟩).1 ∂μ_traj) +
        (T + 1 : ℝ) * (2 * rho * eta * GFH * LgradH * mu * Real.sqrt S * DTheta +
          3 * rho * eta ^ 2 * (GFH * LH) ^ 2 * (S : ℝ) ^ 2) := by
    simp only [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
      Finset.card_attach, Finset.card_range, Nat.cast_add, Nat.cast_one, nsmul_eq_mul]
    ring
  rw [htele, h_rhs_expand] at hstep_sum
  have hT1_pos : (0 : ℝ) < (T + 1 : ℝ) := by positivity
  have hdiv_pos : 0 < (eta / 8) * (T + 1 : ℝ) := mul_pos (by positivity) hT1_pos
  have h_isolated : (eta / 8) * (T + 1 : ℝ) *
      ((1 / (T + 1 : ℝ)) * ∑ t ∈ (Finset.range (T + 1)).attach, G t.1) ≤
      (eta / 8) * (T + 1 : ℝ) *
        ((16 * MF) / (eta * (T + 1 : ℝ)) +
          16 * rho * LFW * LH * (S : ℝ) * DTheta *
            ((1 / (T + 1 : ℝ)) * ∑ t ∈ (Finset.range (T + 1)).attach,
              (∫ xi, eps t.1 (θ_seq xi t.1)
                (xi ⟨t.1, Finset.mem_range.mp t.2⟩).1 ∂μ_traj)) +
          16 * rho * GFH * LgradH * mu * Real.sqrt S * DTheta +
          24 * rho * eta * (GFH * LH) ^ 2 * (S : ℝ) ^ 2) := by
    have hlhs_eq : (eta / 8) * (T + 1 : ℝ) *
        ((1 / (T + 1 : ℝ)) * ∑ t ∈ (Finset.range (T + 1)).attach, G t.1) =
        (eta / 8) * ∑ t ∈ (Finset.range (T + 1)).attach, G t.1 := by
      field_simp
    have hrhs_eq : (eta / 8) * (T + 1 : ℝ) *
        ((16 * MF) / (eta * (T + 1 : ℝ)) +
          16 * rho * LFW * LH * (S : ℝ) * DTheta *
            ((1 / (T + 1 : ℝ)) * ∑ t ∈ (Finset.range (T + 1)).attach,
              (∫ xi, eps t.1 (θ_seq xi t.1)
                (xi ⟨t.1, Finset.mem_range.mp t.2⟩).1 ∂μ_traj)) +
          16 * rho * GFH * LgradH * mu * Real.sqrt S * DTheta +
          24 * rho * eta * (GFH * LH) ^ 2 * (S : ℝ) ^ 2) =
        2 * MF +
          2 * rho * eta * LFW * LH * (S : ℝ) * DTheta *
            ∑ t ∈ (Finset.range (T + 1)).attach,
              (∫ xi, eps t.1 (θ_seq xi t.1)
                (xi ⟨t.1, Finset.mem_range.mp t.2⟩).1 ∂μ_traj) +
          (T + 1 : ℝ) * (2 * rho * eta * GFH * LgradH * mu * Real.sqrt S * DTheta +
            3 * rho * eta ^ 2 * (GFH * LH) ^ 2 * (S : ℝ) ^ 2) := by
      field_simp
      ring
    rw [hlhs_eq, hrhs_eq]
    linarith
  exact le_of_mul_le_mul_left h_isolated hdiv_pos

private lemma thm_convergence_analysis_schedule {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hS : 1 ≤ S)
    {alpha sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    {P : ℝ} (hP : 0 ≤ P)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    (hne : Theta.Nonempty) (hconv : Convex ℝ Theta) (hcomp : IsCompact Theta)
    {C : PrecoderSpace M K → ℝ} {xiExp CH BH LH LgradH : ℝ}
    (hA : SatisfiesAssumptionA alpha sigmaSq P H Theta C xiExp CH BH LH LgradH)
    (hxi : 1 / 2 ≤ xiExp)
    (hH_uncurry : Measurable (Function.uncurry H))
    {Wtilde : ℕ → EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {eps : ℕ → EuclideanSpace ℝ (Fin S) → Ω → ℝ}
    (hWtilde_meas : ∀ t, Measurable (Function.uncurry (Wtilde t)))
    (horacle : ∀ t, IsInexactOracle volume alpha sigmaSq P H Theta (Wtilde t) (eps t))
    {theta0 : EuclideanSpace ℝ (Fin S)} (htheta0 : theta0 ∈ Theta)
    {cT cEta cMu : ℝ} (hcT : 0 < cT) (hcEta : 0 < cEta) (hcMu : 0 < cMu) :
    ∃ rho₀ > 0, ∀ rho ≥ rho₀,
      NonsmoothOptimization.IsWeaklyConvexOn rho Theta
        (fun z ↦ -firstStageObj alpha sigmaSq P H z) ∧
      ∃ C₁ > 0, ∃ C₂ > 0, ∀ (tol mu : ℝ) (T : ℕ),
        0 < tol →
        cT * Real.sqrt S * tol⁻¹ ^ 4 ≤ (T + 1 : ℝ) →
        0 < mu →
        mu ≤ cMu / Real.sqrt ((M * K : ℝ) * (T + 1 : ℝ)) →
        let eta := cEta / (Real.sqrt S * Real.sqrt (T + 1 : ℝ))
        let μ_traj := izosgaTrajMeasure S T
        let θ_seq := izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T
        (∀ (t : ℕ) (ht : t < T + 1),
          Integrable (fun xi ↦ eps t (θ_seq xi t) (xi ⟨t, ht⟩).1) μ_traj) →
        (1 / (T + 1 : ℝ)) * ∑ t ∈ (Finset.range (T + 1)).attach,
            (∫ xi, ‖gradient (moreauObj alpha sigmaSq P H Theta (2 * rho)) (θ_seq xi t.1)‖ ^ 2
              ∂μ_traj) ≤
          C₁ * tol ^ 2 +
            C₂ * ((1 / (T + 1 : ℝ)) * ∑ t ∈ (Finset.range (T + 1)).attach,
              (∫ xi, eps t.1 (θ_seq xi t.1)
                (xi ⟨t.1, Finset.mem_range.mp t.2⟩).1 ∂μ_traj)) := by
  have hBH : 0 < BH := hA.2.2.1
  have hLH : 0 < LH := hA.2.2.2.1
  have hLgradH : 0 < LgradH := hA.2.2.2.2.1
  obtain ⟨rho₀, hrho₀, _, _, hwc_all, _⟩ :=
    exists_isWeaklyConvexOn_neg_firstStageObj_of_assumptionA hσ hP hne hconv hcomp hA hxi
  obtain ⟨GFH, hGFH, LFW, hLFW, hF_grad_bd⟩ :=
    exists_weightedSumrate_channel_grad_bounds alpha hσ hP hBH
  obtain ⟨MF, hMF, _, _, _, _, _, _, _, hae_val, hprob_val⟩ :=
    exists_composed_weightedSumrate_smooth_bounds alpha hσ hP hA.2
  obtain ⟨DTheta, hDTheta_pos, hDTheta⟩ := exists_compact_diameter_bound hne hcomp
  have hS_pos : (0 : ℝ) < S := by positivity
  have hMK_pos : (0 : ℝ) < (M * K : ℝ) := by positivity
  have hsqrtS_ge_one : 1 ≤ Real.sqrt S := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hS
  have hsqrtMK_pos : 0 < Real.sqrt (M * K : ℝ) := Real.sqrt_pos.2 hMK_pos
  have hsqrtcT_pos : 0 < Real.sqrt cT := Real.sqrt_pos.2 hcT
  refine ⟨rho₀, hrho₀, fun rho hrho_ge ↦ ?_⟩
  have hrho : 0 < rho := hrho₀.trans_le hrho_ge
  have hwc := (hwc_all rho hrho_ge).2
  let C₁ : ℝ :=
    (16 * MF * Real.sqrt S) / (cEta * Real.sqrt cT) +
    (16 * rho * GFH * LgradH * cMu * Real.sqrt S * DTheta) /
      (Real.sqrt (M * K : ℝ) * Real.sqrt cT) +
    (24 * rho * cEta * (GFH * LH) ^ 2 * (S : ℝ) ^ 2) / Real.sqrt cT
  let C₂ : ℝ := 16 * rho * LFW * LH * (S : ℝ) * DTheta
  refine ⟨hwc, C₁, by positivity, C₂, by positivity,
    fun tol mu T htol hT hmu hmu_ub hint_eps ↦ ?_⟩
  let eta := cEta / (Real.sqrt S * Real.sqrt (T + 1 : ℝ))
  let μ_traj := izosgaTrajMeasure (Ω := Ω) S T
  let θ_seq := izosgaTrajIterate alpha sigmaSq H Theta eta mu Wtilde theta0 T
  have hT1_pos : (0 : ℝ) < (T + 1 : ℝ) := by positivity
  have hsqrtT1_pos : 0 < Real.sqrt (T + 1 : ℝ) := Real.sqrt_pos.2 hT1_pos
  have heta : 0 < eta := by
    dsimp only [eta]
    positivity
  have h_fh := izosga_finite_horizon_bound hσ hconv hcomp hwc hP hrho heta hmu
    hGFH hLFW hDTheta hDTheta_pos.le hA hxi (fun z _ ↦ hprob_val.1 z)
    (hae_val.mono fun _ h ↦ h.1) hH_uncurry hF_grad_bd hWtilde_meas horacle htheta0 T hint_eps
  have hsqrt_T_ge : Real.sqrt cT * tol⁻¹ ^ 2 ≤ Real.sqrt (T + 1 : ℝ) := by
    have h1 : cT * (tol⁻¹ ^ 2) ^ 2 ≤ (T + 1 : ℝ) := by
      have hS1 : cT * tol⁻¹ ^ 4 ≤ cT * Real.sqrt S * tol⁻¹ ^ 4 := by
        have := mul_le_mul_of_nonneg_left hsqrtS_ge_one (by positivity : 0 ≤ cT)
        nlinarith [show (0 : ℝ) ≤ tol⁻¹ ^ 4 by positivity]
      linarith [show (tol⁻¹ ^ 2) ^ 2 = tol⁻¹ ^ 4 by ring]
    calc Real.sqrt cT * tol⁻¹ ^ 2
        = Real.sqrt (cT * (tol⁻¹ ^ 2) ^ 2) := by
            rw [Real.sqrt_mul hcT.le, Real.sqrt_sq (by positivity)]
      _ ≤ Real.sqrt (T + 1 : ℝ) := Real.sqrt_le_sqrt h1
  have h_inv_sqrt : 1 / Real.sqrt (T + 1 : ℝ) ≤ tol ^ 2 / Real.sqrt cT := by
    rw [div_le_div_iff₀ hsqrtT1_pos hsqrtcT_pos, one_mul]
    calc Real.sqrt cT
        = Real.sqrt cT * tol⁻¹ ^ 2 * tol ^ 2 := by field_simp
      _ ≤ Real.sqrt (T + 1 : ℝ) * tol ^ 2 :=
          mul_le_mul_of_nonneg_right hsqrt_T_ge (sq_nonneg tol)
      _ = tol ^ 2 * Real.sqrt (T + 1 : ℝ) := by ring
  have hterm1 : (16 * MF) / (eta * (T + 1 : ℝ)) ≤
      ((16 * MF * Real.sqrt S) / (cEta * Real.sqrt cT)) * tol ^ 2 := by
    have heq1 : (16 * MF) / (eta * (T + 1 : ℝ)) =
        ((16 * MF * Real.sqrt S) / cEta) * (1 / Real.sqrt (T + 1 : ℝ)) := by
      dsimp only [eta]
      have hsq : Real.sqrt (T + 1 : ℝ) * Real.sqrt (T + 1 : ℝ) = (T + 1 : ℝ) :=
        Real.mul_self_sqrt hT1_pos.le
      rw [div_mul_eq_mul_div, div_div_eq_mul_div, ← hsq]
      have hne1 : Real.sqrt (T + 1 : ℝ) ≠ 0 := ne_of_gt hsqrtT1_pos
      have hne2 : cEta ≠ 0 := ne_of_gt hcEta
      field_simp [hne1, hne2]
      rw [Real.sqrt_sq (by positivity)]
    rw [heq1]
    calc ((16 * MF * Real.sqrt S) / cEta) * (1 / Real.sqrt (T + 1 : ℝ))
        ≤ ((16 * MF * Real.sqrt S) / cEta) * (tol ^ 2 / Real.sqrt cT) :=
          mul_le_mul_of_nonneg_left h_inv_sqrt (by positivity)
      _ = ((16 * MF * Real.sqrt S) / (cEta * Real.sqrt cT)) * tol ^ 2 := by ring
  have hterm3 : 16 * rho * GFH * LgradH * mu * Real.sqrt S * DTheta ≤
      ((16 * rho * GFH * LgradH * cMu * Real.sqrt S * DTheta) /
        (Real.sqrt (M * K : ℝ) * Real.sqrt cT)) * tol ^ 2 := by
    have hmu_le : mu ≤ (cMu / Real.sqrt (M * K : ℝ)) * (1 / Real.sqrt (T + 1 : ℝ)) := by
      refine hmu_ub.trans_eq ?_
      rw [Real.sqrt_mul hMK_pos.le]
      field_simp
    calc 16 * rho * GFH * LgradH * mu * Real.sqrt S * DTheta
        ≤ 16 * rho * GFH * LgradH *
            ((cMu / Real.sqrt (M * K : ℝ)) * (1 / Real.sqrt (T + 1 : ℝ))) *
            Real.sqrt S * DTheta := by gcongr
      _ ≤ 16 * rho * GFH * LgradH *
            ((cMu / Real.sqrt (M * K : ℝ)) * (tol ^ 2 / Real.sqrt cT)) *
            Real.sqrt S * DTheta := by gcongr
      _ = ((16 * rho * GFH * LgradH * cMu * Real.sqrt S * DTheta) /
            (Real.sqrt (M * K : ℝ) * Real.sqrt cT)) * tol ^ 2 := by ring
  have hterm4 : 24 * rho * eta * (GFH * LH) ^ 2 * (S : ℝ) ^ 2 ≤
      ((24 * rho * cEta * (GFH * LH) ^ 2 * (S : ℝ) ^ 2) / Real.sqrt cT) * tol ^ 2 := by
    have heta_le : eta ≤ cEta * (1 / Real.sqrt (T + 1 : ℝ)) := by
      dsimp only [eta]
      calc cEta / (Real.sqrt S * Real.sqrt (T + 1 : ℝ))
          ≤ cEta / (1 * Real.sqrt (T + 1 : ℝ)) := by gcongr
        _ = cEta * (1 / Real.sqrt (T + 1 : ℝ)) := by ring
    calc 24 * rho * eta * (GFH * LH) ^ 2 * (S : ℝ) ^ 2
        ≤ 24 * rho * (cEta * (1 / Real.sqrt (T + 1 : ℝ))) * (GFH * LH) ^ 2 * (S : ℝ) ^ 2 := by
          gcongr
      _ ≤ 24 * rho * (cEta * (tol ^ 2 / Real.sqrt cT)) * (GFH * LH) ^ 2 * (S : ℝ) ^ 2 := by
          gcongr
      _ = ((24 * rho * cEta * (GFH * LH) ^ 2 * (S : ℝ) ^ 2) / Real.sqrt cT) * tol ^ 2 := by
          ring
  dsimp only [C₁, C₂]
  linarith

/-- **Theorem 1** (`thm: convergence analysis`): Under full Assumption A (`SatisfiesAssumptionA`)
with Łojasiewicz exponent $\xi \ge 1/2$, compact convex $\Theta$, and an inexact precoding oracle
sequence, there exist $\rho_0 > 0$ and a positive stepsize schedule $\eta(T) > 0$ such that for
all $\rho \ge \rho_0$, $-f$ is $\rho$-weakly convex on $\Theta$, and there exist constants
$C_1, C_2 > 0$ such that for any target tolerance $\mathrm{tol} > 0$, horizon
$T + 1 \ge c_T \sqrt{S}\,\mathrm{tol}^{-4}$, and smoothing radius
$0 < \mu \le c_\mu / \sqrt{(M K)(T + 1)}$, the uniformly sampled iterate
$\boldsymbol{\theta}_{t^*}$ satisfies
$\mathbb{E}[\|\nabla \phi^{1/(2\rho)}(\boldsymbol{\theta}_{t^*})\|^2] \le
C_1\,\mathrm{tol}^2 + C_2\,\bar{\varepsilon}$. -/
theorem thm_convergence_analysis {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hS : 1 ≤ S)
    {alpha sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    {P : ℝ} (hP : 0 ≤ P)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    (hne : Theta.Nonempty) (hconv : Convex ℝ Theta) (hcomp : IsCompact Theta)
    {C : PrecoderSpace M K → ℝ} {xiExp CH BH LH LgradH : ℝ}
    (hA : SatisfiesAssumptionA alpha sigmaSq P H Theta C xiExp CH BH LH LgradH)
    (hxi : 1 / 2 ≤ xiExp)
    (hH_uncurry : Measurable (Function.uncurry H))
    {Wtilde : ℕ → EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {eps : ℕ → EuclideanSpace ℝ (Fin S) → Ω → ℝ}
    (hWtilde_meas : ∀ t, Measurable (Function.uncurry (Wtilde t)))
    (horacle : ∀ t, IsInexactOracle volume alpha sigmaSq P H Theta (Wtilde t) (eps t))
    {theta0 : EuclideanSpace ℝ (Fin S)} (htheta0 : theta0 ∈ Theta)
    {cT cMu : ℝ} (hcT : 0 < cT) (hcMu : 0 < cMu) :
    ∃ rho₀ > 0, ∃ eta : ℕ → ℝ, (∀ T, 0 < eta T) ∧ ∀ rho ≥ rho₀,
      NonsmoothOptimization.IsWeaklyConvexOn rho Theta
        (fun z ↦ -firstStageObj alpha sigmaSq P H z) ∧
      ∃ C₁ > 0, ∃ C₂ > 0,
        ∀ (tol mu : ℝ) (T : ℕ),
          0 < tol →
          cT * Real.sqrt S * tol⁻¹ ^ 4 ≤ (T + 1 : ℝ) →
          0 < mu →
          mu ≤ cMu / Real.sqrt ((M * K : ℝ) * (T + 1 : ℝ)) →
          let μ_traj := izosgaTrajMeasure S T
          let θ_seq := izosgaTrajIterate alpha sigmaSq H Theta (eta T) mu Wtilde theta0 T
          (∀ (t : ℕ) (ht : t < T + 1),
            Integrable (fun xi ↦ eps t (θ_seq xi t) (xi ⟨t, ht⟩).1) μ_traj) →
          (1 / (T + 1 : ℝ)) * ∑ t ∈ (Finset.range (T + 1)).attach,
              (∫ xi, ‖gradient (moreauObj alpha sigmaSq P H Theta (2 * rho)) (θ_seq xi t.1)‖ ^ 2
                ∂μ_traj) ≤
            C₁ * tol ^ 2 +
              C₂ * ((1 / (T + 1 : ℝ)) * ∑ t ∈ (Finset.range (T + 1)).attach,
                (∫ xi, eps t.1 (θ_seq xi t.1)
                  (xi ⟨t.1, Finset.mem_range.mp t.2⟩).1 ∂μ_traj)) := by
  obtain ⟨rho₀, hrho₀, hsched⟩ := thm_convergence_analysis_schedule hM hK hS hσ hP
    hne hconv hcomp hA hxi hH_uncurry hWtilde_meas horacle htheta0 hcT zero_lt_one hcMu
  have hS_pos : (0 : ℝ) < S := by positivity
  refine ⟨rho₀, hrho₀,
    fun T ↦ 1 / (Real.sqrt S * Real.sqrt (T + 1 : ℝ)),
    fun T ↦ by positivity,
    fun rho hrho_ge ↦ ?_⟩
  obtain ⟨hwc, C₁, hC₁, C₂, hC₂, hbound⟩ := hsched rho hrho_ge
  exact ⟨hwc, C₁, hC₁, C₂, hC₂, hbound⟩

/-- **Łojasiewicz Suboptimality Convergence Rate** (`sec:conv_anal`, `izosga_icassp.tex:328–330`):
combining full Assumption A (`SatisfiesAssumptionA` with $\xi \ge 1/2$) and the natural second-stage
suboptimality criterion (`HasSuboptimalityBound`) with Theorem 1 derives weak convexity of $-f$
on $\Theta$ and bounds the expected Moreau envelope gradient norm by
$\mathcal{O}(\mathrm{tol}^2 + \frac{1}{T+1}\sum_{t=0}^T
\mathbb{E}[\widetilde{\varepsilon}_t(\boldsymbol{\theta}_t, \omega_t)^\xi])$. -/
theorem izosga_lojasiewicz_convergence_rate {M K S : ℕ} {Ω : Type*} [MeasureSpace Ω]
    [IsProbabilityMeasure (volume : Measure Ω)]
    (hM : 1 ≤ M) (hK : 1 ≤ K) (hS : 1 ≤ S)
    {alpha sigmaSq : Fin K → ℝ} (hσ : ∀ k, 0 < sigmaSq k)
    {P : ℝ} (hP : 0 ≤ P)
    {H : EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {Theta : Set (EuclideanSpace ℝ (Fin S))}
    (hne : Theta.Nonempty) (hconv : Convex ℝ Theta) (hcomp : IsCompact Theta)
    {C : PrecoderSpace M K → ℝ} {xiExp CH BH LH LgradH : ℝ}
    (hA : SatisfiesAssumptionA alpha sigmaSq P H Theta C xiExp CH BH LH LgradH)
    (hxi : 1 / 2 ≤ xiExp)
    (hH_uncurry : Measurable (Function.uncurry H))
    {Wtilde : ℕ → EuclideanSpace ℝ (Fin S) → Ω → PrecoderSpace M K}
    {epsTilde : ℕ → EuclideanSpace ℝ (Fin S) → Ω → ℝ}
    (hWtilde_meas : ∀ t, Measurable (Function.uncurry (Wtilde t)))
    (hepsTilde_meas : ∀ t, Measurable (Function.uncurry (epsTilde t)))
    (hsubopt : ∀ t, HasSuboptimalityBound volume alpha sigmaSq P H Theta (Wtilde t) (epsTilde t))
    {theta0 : EuclideanSpace ℝ (Fin S)} (htheta0 : theta0 ∈ Theta)
    {cT cMu : ℝ} (hcT : 0 < cT) (hcMu : 0 < cMu) :
    ∃ rho₀ > 0, ∃ eta : ℕ → ℝ, (∀ T, 0 < eta T) ∧ ∀ rho ≥ rho₀,
      NonsmoothOptimization.IsWeaklyConvexOn rho Theta
        (fun z ↦ -firstStageObj alpha sigmaSq P H z) ∧
      ∃ C₁ > 0, ∃ C₃ > 0,
        ∀ (tol mu : ℝ) (T : ℕ),
          0 < tol →
          cT * Real.sqrt S * tol⁻¹ ^ 4 ≤ (T + 1 : ℝ) →
          0 < mu →
          mu ≤ cMu / Real.sqrt ((M * K : ℝ) * (T + 1 : ℝ)) →
          let μ_traj := izosgaTrajMeasure S T
          let θ_seq := izosgaTrajIterate alpha sigmaSq H Theta (eta T) mu Wtilde theta0 T
          (∀ (t : ℕ) (ht : t < T + 1),
            Integrable (fun xi ↦ epsTilde t (θ_seq xi t) (xi ⟨t, ht⟩).1 ^ xiExp) μ_traj) →
          (1 / (T + 1 : ℝ)) * ∑ t ∈ (Finset.range (T + 1)).attach,
              (∫ xi, ‖gradient (moreauObj alpha sigmaSq P H Theta (2 * rho)) (θ_seq xi t.1)‖ ^ 2
                ∂μ_traj) ≤
            C₁ * tol ^ 2 +
              C₃ * ((1 / (T + 1 : ℝ)) * ∑ t ∈ (Finset.range (T + 1)).attach,
                (∫ xi, epsTilde t.1 (θ_seq xi t.1)
                  (xi ⟨t.1, Finset.mem_range.mp t.2⟩).1 ^ xiExp ∂μ_traj)) := by
  have hCH : 0 < CH := hA.2.1
  let eps : ℕ → EuclideanSpace ℝ (Fin S) → Ω → ℝ :=
    fun t theta omega ↦ CH * epsTilde t theta omega ^ xiExp
  have horacle : ∀ t, IsInexactOracle volume alpha sigmaSq P H Theta (Wtilde t) (eps t) := fun t ↦
    (oracle_error_bound_of_lojasiewiczOn hσ hP hA.1 (hsubopt t) (hepsTilde_meas t)
      hCH hA.2.2.2.2.2.1).1
  obtain ⟨rho₀, hrho₀, eta, heta_pos, hthm⟩ := thm_convergence_analysis hM hK hS hσ hP
    hne hconv hcomp hA hxi hH_uncurry hWtilde_meas horacle htheta0 hcT hcMu
  refine ⟨rho₀, hrho₀, eta, heta_pos, fun rho hrho_ge ↦ ?_⟩
  obtain ⟨hwc, C₁, hC₁, C₂, hC₂, hbound⟩ := hthm rho hrho_ge
  refine ⟨hwc, C₁, hC₁, C₂ * CH, mul_pos hC₂ hCH,
    fun tol mu T htol hT hmu hmu_ub hint_epsTilde ↦ ?_⟩
  have hres := hbound tol mu T htol hT hmu hmu_ub
    (fun t ht ↦ (hint_epsTilde t ht).const_mul CH)
  dsimp only [eps] at hres
  refine hres.trans_eq ?_
  congr 1
  simp only [integral_const_mul, ← Finset.mul_sum]
  ring

/-- Joint non-degenerate intended-domain witness for `thm_convergence_analysis`: on the $(2, 2, 2)$
stochastic diagonal IRS channel `stochasticDiagChannel` over the standard Gaussian space
$\Omega = \mathbb{R}^2$ with $\Theta = \overline{B}(0, 1/2)$, Łojasiewicz constant
$C(\mathbf{H}) = 16 > 0$, exponent $\xi = 1/2$, initial point
$\boldsymbol{\theta}_0 = (1/2, 0)$, and strictly suboptimal oracle $\widetilde{\mathbf{W}} = 0$
with error $\varepsilon = 1 > 0$, all hypotheses of `thm_convergence_analysis` hold simultaneously,
yielding a positive stepsize schedule $\eta(T) > 0$, $\rho > 0$, and $C_1, C_2 > 0$ with
$f(\boldsymbol{\theta}_0) < f(0)$, $\nabla \phi^{1/(2\rho)}(\boldsymbol{\theta}_0) \ne 0$,
nontrivial $(\boldsymbol{\theta}, \omega)$ dependence, and strict second-stage suboptimality of
$\widetilde{\mathbf{W}}$. -/
theorem exists_nonvacuous_convergence_setup :
    ∃ (Ω : Type) (instMS : MeasureSpace Ω)
      (alpha sigmaSq : Fin 2 → ℝ) (P : ℝ)
      (H : EuclideanSpace ℝ (Fin 2) → Ω → PrecoderSpace 2 2)
      (Theta : Set (EuclideanSpace ℝ (Fin 2)))
      (C : PrecoderSpace 2 2 → ℝ) (xiExp CH BH LH LgradH : ℝ)
      (Wtilde : ℕ → EuclideanSpace ℝ (Fin 2) → Ω → PrecoderSpace 2 2)
      (eps : ℕ → EuclideanSpace ℝ (Fin 2) → Ω → ℝ)
      (theta0 : EuclideanSpace ℝ (Fin 2))
      (eta : ℕ → ℝ) (rho C₁ C₂ : ℝ),
      @IsProbabilityMeasure Ω (@MeasureSpace.toMeasurableSpace Ω instMS) (@volume Ω instMS) ∧
      (∀ k, 0 < sigmaSq k) ∧
      0 ≤ P ∧ (∀ T, 0 < eta T) ∧ 0 < rho ∧ 0 < C₁ ∧ 0 < C₂ ∧ (1 : ℝ) / 2 ≤ xiExp ∧
      theta0 ∈ Theta ∧ Theta.Nonempty ∧ Convex ℝ Theta ∧ IsCompact Theta ∧
      @SatisfiesAssumptionA 2 2 2 Ω instMS alpha sigmaSq P H Theta C xiExp CH BH LH LgradH ∧
      @Measurable (EuclideanSpace ℝ (Fin 2) × Ω) _
        (@Prod.instMeasurableSpace _ Ω _ (@MeasureSpace.toMeasurableSpace Ω instMS)) _
        (Function.uncurry H) ∧
      (∀ t, @Measurable (EuclideanSpace ℝ (Fin 2) × Ω) _
        (@Prod.instMeasurableSpace _ Ω _ (@MeasureSpace.toMeasurableSpace Ω instMS)) _
        (Function.uncurry (Wtilde t))) ∧
      (∀ t, @IsInexactOracle 2 2 2 Ω
        (@MeasureSpace.toMeasurableSpace Ω instMS) (@volume Ω instMS)
        alpha sigmaSq P H Theta (Wtilde t) (eps t)) ∧
      NonsmoothOptimization.IsWeaklyConvexOn rho Theta
        (fun z ↦ -@firstStageObj 2 2 2 Ω instMS alpha sigmaSq P H z) ∧
      (∀ (tol mu : ℝ) (T : ℕ),
        0 < tol →
        1 * Real.sqrt 2 * tol⁻¹ ^ 4 ≤ (T + 1 : ℝ) →
        0 < mu →
        mu ≤ 1 / Real.sqrt (((2 : ℝ) * (2 : ℝ)) * (T + 1 : ℝ)) →
        let μ_traj := @izosgaTrajMeasure 2 Ω instMS T
        let θ_seq := izosgaTrajIterate alpha sigmaSq H Theta (eta T) mu Wtilde theta0 T
        (1 / (T + 1 : ℝ)) * ∑ t ∈ (Finset.range (T + 1)).attach,
            (∫ xi, ‖gradient (@moreauObj 2 2 2 Ω instMS alpha sigmaSq P H Theta (2 * rho))
              (θ_seq xi t.1)‖ ^ 2 ∂μ_traj) ≤
          C₁ * tol ^ 2 +
            C₂ * ((1 / (T + 1 : ℝ)) * ∑ t ∈ (Finset.range (T + 1)).attach,
              (∫ xi, eps t.1 (θ_seq xi t.1)
                (xi ⟨t.1, Finset.mem_range.mp t.2⟩).1 ∂μ_traj))) ∧
      @firstStageObj 2 2 2 Ω instMS alpha sigmaSq P H theta0 <
        @firstStageObj 2 2 2 Ω instMS alpha sigmaSq P H 0 ∧
      gradient (@moreauObj 2 2 2 Ω instMS alpha sigmaSq P H Theta (2 * rho)) theta0 ≠ 0 ∧
      (∃ theta₁ ∈ Theta, ∃ theta₂ ∈ Theta, ∃ omega : Ω,
        H theta₁ omega ≠ H theta₂ omega) ∧
      (∃ theta ∈ Theta, ∃ omega₁ omega₂ : Ω,
        H theta omega₁ ≠ H theta omega₂) ∧
      (∀ theta ∈ Theta, ∀ omega : Ω,
        weightedSumrate alpha sigmaSq (Wtilde 0 theta omega) (H theta omega) <
          secondStageVal alpha sigmaSq P (H theta omega)) := by
  let Ω := EuclideanSpace ℝ (Fin 2)
  let instMS : MeasureSpace Ω := ⟨ProbabilityTheory.stdGaussian Ω⟩
  have hprob : @IsProbabilityMeasure Ω (@MeasureSpace.toMeasurableSpace Ω instMS)
      (@volume Ω instMS) :=
    ProbabilityTheory.isProbabilityMeasure_stdGaussian
  let alpha : Fin 2 → ℝ := fun _ ↦ 1
  let sigmaSq : Fin 2 → ℝ := fun _ ↦ 1
  have hσ : ∀ k, 0 < sigmaSq k := fun _ ↦ zero_lt_one
  let Theta : Set (EuclideanSpace ℝ (Fin 2)) :=
    Metric.closedBall (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) / 2)
  let theta0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 ((1 : ℝ) / 2)
  have htheta0 : theta0 ∈ Theta := by
    simp [Theta, theta0, Metric.mem_closedBall, dist_zero_right]
  have hne : Theta.Nonempty := ⟨theta0, htheta0⟩
  have hconv : Convex ℝ Theta := convex_closedBall 0 ((1 : ℝ) / 2)
  have hcomp : IsCompact Theta := isCompact_closedBall 0 ((1 : ℝ) / 2)
  obtain ⟨BH, LH, LgradH, hA⟩ :=
    satisfiesAssumptionA_stochasticDiagChannel (ProbabilityTheory.stdGaussian Ω)
  have hH_uncurry : @Measurable (EuclideanSpace ℝ (Fin 2) × Ω) _
      (@Prod.instMeasurableSpace _ Ω _ (@MeasureSpace.toMeasurableSpace Ω instMS)) _
      (Function.uncurry stochasticDiagChannel) := by
    refine ((EuclideanSpace.equiv (𝕜 := ℂ) (ι := Fin 2 × Fin 2)).symm.continuous.measurable).comp ?_
    rw [measurable_pi_iff]
    intro p
    rcases p with ⟨i, j⟩
    fin_cases i <;> fin_cases j
    · have hcont00 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × Ω ↦
          stochasticDiagChannel q.1 q.2 (0, 0)) := by
        simp_rw [stochasticDiagChannel_zero_zero]
        have h_om0 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × Ω ↦ q.2 0) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_snd
        have h_th0 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × Ω ↦ q.1 0) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).continuous.comp continuous_fst
        have h_amp : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × Ω ↦
            ((2 + (1 / 2 : ℝ) * Real.cos (q.2 0) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            (continuous_const.add (continuous_const.mul (Real.continuous_cos.comp h_om0)))
        have h_exp : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × Ω ↦
            Complex.exp (Complex.I * (q.1 0 : ℂ))) :=
          Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp h_th0))
        exact (h_amp.mul h_exp).add continuous_const
      exact hcont00.measurable
    · simp
    · simp
    · have hcont11 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × Ω ↦
          stochasticDiagChannel q.1 q.2 (1, 1)) := by
        simp_rw [stochasticDiagChannel_one_one]
        have h_om1 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × Ω ↦ q.2 1) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_snd
        have h_th1 : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × Ω ↦ q.1 1) :=
          (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).continuous.comp continuous_fst
        have h_amp : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × Ω ↦
            ((2 + (1 / 2 : ℝ) * Real.sin (q.2 1) : ℝ) : ℂ)) :=
          Complex.continuous_ofReal.comp
            (continuous_const.add (continuous_const.mul (Real.continuous_sin.comp h_om1)))
        have h_exp : Continuous (fun q : EuclideanSpace ℝ (Fin 2) × Ω ↦
            Complex.exp (Complex.I * (q.1 1 : ℂ))) :=
          Complex.continuous_exp.comp
            (continuous_const.mul (Complex.continuous_ofReal.comp h_th1))
        exact (h_amp.mul h_exp).add continuous_const
      exact hcont11.measurable
  let Wtilde : ℕ → EuclideanSpace ℝ (Fin 2) → Ω → PrecoderSpace 2 2 := fun _ _ _ ↦ 0
  let eps : ℕ → EuclideanSpace ℝ (Fin 2) → Ω → ℝ := fun _ _ _ ↦ 1
  have horacle : ∀ t, @IsInexactOracle 2 2 2 Ω
      (@MeasureSpace.toMeasurableSpace Ω instMS) (@volume Ω instMS)
      alpha sigmaSq 1 stochasticDiagChannel Theta (Wtilde t) (eps t) := fun _ ↦ by
    refine ⟨measurable_const, fun theta htheta ↦ Filter.Eventually.of_forall fun omega ↦ ?_⟩
    refine ⟨by simp [Wtilde], zero_le_one, ?_⟩
    obtain ⟨h01, h10, h0_lo, h0_hi, h1_lo, h1_hi⟩ := stochasticDiagChannel_bounds htheta omega
    let Wstar := diag2OptPrecoder (stochasticDiagChannel theta omega)
    have hWstar_mem : Wstar ∈ feasiblePrecoders 2 2 1 :=
      diag2OptPrecoder_mem_feasiblePrecoders h0_lo h0_hi h1_lo h1_hi
    have hWstar_arg : Wstar ∈ secondStageArgmax alpha sigmaSq 1
        (stochasticDiagChannel theta omega) :=
      diag2OptPrecoder_mem_secondStageArgmax h01 h10 h0_lo h0_hi h1_lo h1_hi
    refine (Metric.infDist_le_dist_of_mem hWstar_arg).trans ?_
    dsimp only [Wtilde, eps]
    rw [dist_zero_left]
    have hsq : ‖Wstar‖ ^ 2 ≤ 1 := mem_feasiblePrecoders_iff.mp hWstar_mem
    nlinarith [norm_nonneg Wstar]
  obtain ⟨rho, hrho, eta, heta_pos, hres⟩ := @thm_convergence_analysis 2 2 2 Ω instMS hprob
    (by decide) (by decide) (by decide) alpha sigmaSq hσ 1 zero_le_one
    stochasticDiagChannel Theta hne hconv hcomp (fun _ ↦ 16) ((1 : ℝ) / 2) 16 BH LH LgradH
    hA le_rfl hH_uncurry Wtilde eps (fun _ ↦ measurable_const) horacle theta0 htheta0
    1 1 zero_lt_one zero_lt_one
  obtain ⟨hwc, C₁, hC₁, C₂, hC₂, hbound⟩ := hres rho le_rfl
  have hf_lt : @firstStageObj 2 2 2 Ω instMS alpha sigmaSq 1 stochasticDiagChannel theta0 <
      @firstStageObj 2 2 2 Ω instMS alpha sigmaSq 1 stochasticDiagChannel 0 :=
    firstStageObj_stochasticDiagChannel_lt (ProbabilityTheory.stdGaussian Ω)
  have hgrad_ne : gradient (@moreauObj 2 2 2 Ω instMS alpha sigmaSq 1 stochasticDiagChannel
      Theta (2 * rho)) theta0 ≠ 0 :=
    gradient_moreauObj_stochasticDiagChannel_ne_zero (ProbabilityTheory.stdGaussian Ω) hrho hwc
  have h_theta_dep : ∃ theta₁ ∈ Theta, ∃ theta₂ ∈ Theta, ∃ omega : Ω,
      stochasticDiagChannel theta₁ omega ≠ stochasticDiagChannel theta₂ omega := by
    refine ⟨0, Metric.mem_closedBall_self (by norm_num), theta0, htheta0, 0, ?_⟩
    intro heq
    have h00 := congr_arg (fun Z : PrecoderSpace 2 2 ↦ (Z (0, 0)).im) heq
    simp only [stochasticDiagChannel_zero_zero, WithLp.ofLp_zero, Pi.zero_apply, Real.cos_zero,
      mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.add_im, Complex.ofReal_im,
      Complex.one_im, add_zero, theta0, PiLp.single_apply, ↓reduceIte] at h00
    have him : (((2 + (1 / 2 : ℝ) : ℝ) : ℂ) *
        Complex.exp (Complex.I * ((1 / 2 : ℝ) : ℂ))).im =
        (5 / 2 : ℝ) * Real.sin ((1 : ℝ) / 2) := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
        mul_comm Complex.I, Complex.exp_ofReal_mul_I_im]
      norm_num
    rw [him] at h00
    have h_sin : 0 < Real.sin ((1 : ℝ) / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (by norm_num) (by linarith [Real.two_le_pi])
    linarith
  have h_omega_dep : ∃ theta ∈ Theta, ∃ omega₁ omega₂ : Ω,
      stochasticDiagChannel theta omega₁ ≠ stochasticDiagChannel theta omega₂ := by
    refine ⟨0, Metric.mem_closedBall_self (by norm_num), 0, EuclideanSpace.single 0 Real.pi, ?_⟩
    intro heq
    have h00 := congr_arg (fun Z : PrecoderSpace 2 2 ↦ (Z (0, 0)).re) heq
    simp only [stochasticDiagChannel_zero_zero, WithLp.ofLp_zero, Pi.zero_apply, Real.cos_zero,
      mul_one, Complex.ofReal_zero, mul_zero, Complex.exp_zero, Complex.add_re, Complex.ofReal_re,
      Complex.one_re, PiLp.single_apply, ↓reduceIte, Real.cos_pi] at h00
    norm_num at h00
  have h_subopt : ∀ theta ∈ Theta, ∀ omega : Ω,
      weightedSumrate alpha sigmaSq (Wtilde 0 theta omega) (stochasticDiagChannel theta omega) <
        secondStageVal alpha sigmaSq 1 (stochasticDiagChannel theta omega) := by
    intro theta htheta omega
    have h_zero : weightedSumrate alpha sigmaSq (Wtilde 0 theta omega)
        (stochasticDiagChannel theta omega) = 0 := by
      simp [Wtilde, weightedSumrate_def, sinr_def, PiLp.inner_apply]
    rw [h_zero]
    obtain ⟨h01, h10, h0_lo, h0_hi, h1_lo, h1_hi⟩ := stochasticDiagChannel_bounds htheta omega
    exact secondStageVal_diag2_pos h01 h10 h0_lo h0_hi h1_lo h1_hi
  refine ⟨Ω, instMS, alpha, sigmaSq, 1, stochasticDiagChannel, Theta, (fun _ ↦ 16),
    ((1 : ℝ) / 2), 16, BH, LH, LgradH, Wtilde, eps, theta0, eta, rho, C₁, C₂, ?_⟩
  refine ⟨hprob, hσ, zero_le_one, heta_pos, hrho, hC₁, hC₂, le_rfl, htheta0, hne, hconv, hcomp, hA,
    hH_uncurry, (fun _ ↦ measurable_const), horacle, hwc, ?_, hf_lt, hgrad_ne,
    h_theta_dep, h_omega_dep, h_subopt⟩
  intro tol mu T htol hT hmu hmu_ub
  have := @isProbabilityMeasure_izosgaTrajMeasure Ω instMS hprob 2 T
  exact hbound tol mu T htol hT hmu hmu_ub (fun _ _ ↦ integrable_const 1)

end Papers.arxiv_2509_16776
