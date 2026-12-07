module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eugenio Pozzoli, Alessandro Scagliotti,
   "Approximation of diffeomorphisms for quantum state transfers", arXiv:2503.14450,
   https://arxiv.org/abs/2503.14450. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.Dirac.Basic
public import Papers.arxiv_2503_14450.ControlAffineContinuity
public import TauCeti.Topology.Semicontinuity.GammaConvergence

import PaperLib.Analysis.Variational.DirectMethod
import TauCeti.Analysis.Normed.Module.DoubleDual
import TauCeti.Analysis.Normed.Module.WeakSpace.Bounded
import TauCeti.Analysis.Normed.Module.WeakSpace.SeqCompact
import TauCeti.Topology.Algebra.Module.WeakSpace

/-!
# Spatial Discretization and $\Gamma$-Convergence for Ensemble Quantum State Transfer

This module formalizes under standard Lean axioms the equispaced spatial lattice empirical
measures $\mu_N$, the continuous and spatially discretized ensemble control functionals
$\mathcal{J}^\alpha$ and $\mathcal{J}_N^\alpha$, existence of discrete minimizers via Tonelli's
direct method, and Theorem 3.2 ($\Gamma$-convergence of $\mathcal{J}_N^\alpha$ to
$\mathcal{J}^\alpha$ in the weak-$L^2$ topology, strong-$L^2$ pre-compactness of minimizers,
cluster-point optimality, and convergence of minimum values) in Eugenio Pozzoli and Alessandro
Scagliotti, *Approximation of diffeomorphisms for quantum state transfers* (`arXiv:2503.14450v3`).

## Main declarations

* `Papers.«arxiv-2503.14450».latticePoint`,
  `Papers.«arxiv-2503.14450».empiricalLatticeMeasure`,
  `Papers.«arxiv-2503.14450».integral_empiricalLatticeMeasure`,
  `Papers.«arxiv-2503.14450».tendsto_integral_empiricalLatticeMeasure`: the equispaced lattice
  $\{2\pi j / N\}_{j=0}^{N-1} \subset \mathbb{T}$, empirical probability measure $\mu_N$, finite
  sum integration formula, and Riemann-sum weak-star convergence to normalized Haar measure.
* `Papers.«arxiv-2503.14450».transferErrMeasure`,
  `Papers.«arxiv-2503.14450».contTransferErr`,
  `Papers.«arxiv-2503.14450».discreteTransferErr`,
  `Papers.«arxiv-2503.14450».tendsto_discreteTransferErr_of_weak`: phase-minimized $L^2(\mu)$ and
  $L^2(\mu_N)$ quantum state transfer errors and joint weak-$L^2$ plus spatial-discretization
  convergence.
* `Papers.«arxiv-2503.14450».contEnsembleFunctional`,
  `Papers.«arxiv-2503.14450».discreteEnsembleFunctional`,
  `Papers.«arxiv-2503.14450».exists_isMinOn_contEnsembleFunctional`,
  `Papers.«arxiv-2503.14450».exists_isMinOn_discreteEnsembleFunctional`: the $L^2$-regularized
  continuous and discretized ensemble optimal control functionals $\mathcal{J}^\alpha$ and
  $\mathcal{J}_N^\alpha$ on a closed subspace $\mathcal{U} \subseteq L^2([0, 1], \mathbb{R}^3)$ and
  attainment of their global infima.
* `Papers.«arxiv-2503.14450».contEnsembleEReal`,
  `Papers.«arxiv-2503.14450».discreteEnsembleEReal`,
  `Papers.«arxiv-2503.14450».tendstoGamma_discreteEnsembleEReal`,
  `Papers.«arxiv-2503.14450».isCompact_closure_of_isMinOn_discreteEnsembleFunctional`,
  `Papers.«arxiv-2503.14450».strictMono_strong_subseq_of_isMinOn_discreteEnsembleFunctional`,
  `Papers.«arxiv-2503.14450».exists_strong_subseq_of_isMinOn_discreteEnsembleFunctional`,
  `Papers.«arxiv-2503.14450».isMinOn_contEnsembleFunctional_of_tendsto_strong`,
  `Papers.«arxiv-2503.14450».tendsto_discreteEnsembleFunctional_min`: $\Gamma$-convergence of
  $(\mathcal{J}_N^\alpha)_{N \ge 1}$ to $\mathcal{J}^\alpha$ on `WeakSpace ℝ U`, strong $L^2$
  pre-compactness of discrete minimizers, optimality of strong cluster points, and convergence
  of optimal values.

## Source correspondence

* `main.tex`, Section 3 (Eq. (3.2), Eq. (3.4), Theorem 3.2, lines 309–318 and 382–428).
-/

public section

noncomputable section

open Filter Function MeasureTheory Set Topology
open scoped ContDiff ENNReal InnerProductSpace NNReal

namespace Papers.arxiv_2503_14450

/-! ### 1. Equispaced Spatial Lattice and Empirical Measure $\mu_N$ -/

/-- The $j$-th equispaced lattice point $2\pi j / N \in \mathbb{T} = \mathbb{R}/2\pi\mathbb{Z}$
for `j : Fin N`. -/
@[expose] def latticePoint (N : ℕ) (j : Fin N) : Torus1 :=
  ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : Torus1)

/-- Defining formula for `latticePoint`. -/
theorem latticePoint_def (N : ℕ) (j : Fin N) :
    latticePoint N j = ((2 * Real.pi * (j : ℝ) / (N : ℝ) : ℝ) : Torus1) := rfl

/-- The empirical probability measure $\mu_N = \frac{1}{N} \sum_{j=0}^{N-1} \delta_{x_j}$
supported on the $N$-point equispaced lattice in $\mathbb{T}$. -/
@[expose] def empiricalLatticeMeasure (N : ℕ) : Measure Torus1 :=
  (N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, Measure.dirac (latticePoint N j)

/-- Defining formula for `empiricalLatticeMeasure`. -/
theorem empiricalLatticeMeasure_def (N : ℕ) :
    empiricalLatticeMeasure N = (N : ℝ≥0∞)⁻¹ • ∑ j : Fin N, Measure.dirac (latticePoint N j) :=
  rfl

private lemma finset_sum_dirac_univ {ι : Type*} (s : Finset ι)
    (p : ι → Torus1) :
    (∑ j ∈ s, Measure.dirac (p j)) univ = s.card := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha, add_apply, Measure.dirac_apply' _ MeasurableSet.univ,
        indicator_of_mem (mem_univ _), Pi.one_apply, ih, Finset.card_insert_of_notMem ha,
        Nat.cast_add, Nat.cast_one, add_comm]

/-- For every $N \ge 1$, `empiricalLatticeMeasure (N + 1)` is a probability measure on
$\mathbb{T}$. -/
instance instIsProbabilityMeasureEmpiricalLatticeMeasure (N : ℕ) :
    IsProbabilityMeasure (empiricalLatticeMeasure (N + 1)) where
  measure_univ := by
    classical
    rw [empiricalLatticeMeasure_def, smul_apply, finset_sum_dirac_univ, Finset.card_univ,
      Fintype.card_fin, smul_eq_mul]
    exact ENNReal.inv_mul_cancel (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero N))
      (ENNReal.natCast_ne_top (N + 1))

private lemma integrable_finset_sum_dirac {ι : Type*} (s : Finset ι)
    (p : ι → Torus1) (f : Torus1 → ℝ) :
    Integrable f (∑ j ∈ s, Measure.dirac (p j)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha]
      exact (integrable_dirac (by simp)).add_measure ih

private lemma integral_finset_sum_dirac {ι : Type*} (s : Finset ι)
    (p : ι → Torus1) (f : Torus1 → ℝ) :
    ∫ x, f x ∂(∑ j ∈ s, Measure.dirac (p j)) = ∑ j ∈ s, f (p j) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
      rw [Finset.sum_insert ha,
        integral_add_measure (integrable_dirac (by simp)) (integrable_finset_sum_dirac t p f),
        integral_dirac, ih, Finset.sum_insert ha]

/-- Integration against `empiricalLatticeMeasure (N + 1)` evaluates as the finite lattice average
$\frac{1}{N+1} \sum_{j=0}^N f(x_j)$. -/
theorem integral_empiricalLatticeMeasure (N : ℕ) (f : Torus1 → ℝ) :
    ∫ x, f x ∂empiricalLatticeMeasure (N + 1) =
      ((N + 1 : ℝ)⁻¹) * ∑ j : Fin (N + 1), f (latticePoint (N + 1) j) := by
  classical
  rw [empiricalLatticeMeasure_def, integral_smul_measure,
    integral_finset_sum_dirac Finset.univ (latticePoint (N + 1)) f]
  simp only [smul_eq_mul, ENNReal.toReal_inv, Nat.cast_add, Nat.cast_one,
    ENNReal.toReal_add (ENNReal.natCast_ne_top N) ENNReal.one_ne_top, ENNReal.toReal_natCast,
    ENNReal.toReal_one]

/-- Riemann-sum weak-star convergence: for every continuous real-valued function
$f \in C(\mathbb{T}, \mathbb{R})$, the lattice averages $\int_{\mathbb{T}} f\,d\mu_{N+1}$
converge to the normalized Haar integral $\int_{\mathbb{T}} f\,d\mu$ as $N \to \infty$. -/
theorem tendsto_integral_empiricalLatticeMeasure (f : C(Torus1, ℝ)) :
    Tendsto (fun N ↦ ∫ x, f x ∂empiricalLatticeMeasure (N + 1)) atTop
      (𝓝 (∫ x, f x ∂(AddCircle.haarAddCircle : Measure Torus1))) := by
  let g : ℝ → ℝ := fun x ↦ f (x : Torus1)
  have hg_cont : Continuous g := f.continuous.comp (AddCircle.continuous_mk' (2 * Real.pi))
  have hhaar_eq : ∫ x, f x ∂(AddCircle.haarAddCircle : Measure Torus1) =
      (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), g x := by
    rw [AddCircle.integral_haarAddCircle, smul_eq_mul,
      ← AddCircle.integral_preimage (2 * Real.pi) (0 : ℝ) (f : Torus1 → ℝ),
      zero_add, intervalIntegral.integral_of_le Real.two_pi_pos.le]
  rw [Metric.tendsto_nhds]
  intro ε hε
  have huc : UniformContinuousOn g (Icc (0 : ℝ) (2 * Real.pi)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at huc
  obtain ⟨δ, hδ, huc_est⟩ := huc (ε / 2) (half_pos hε)
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt (2 * Real.pi / δ)
  filter_upwards [eventually_ge_atTop N₀] with N hN
  rw [integral_empiricalLatticeMeasure, hhaar_eq, Real.dist_eq]
  set M : ℝ := (N : ℝ) + 1
  have hM_pos : 0 < M := by positivity
  set h : ℝ := 2 * Real.pi / M
  have hh_pos : 0 < h := div_pos Real.two_pi_pos hM_pos
  have hh_lt : h < δ := by
    rw [div_lt_iff₀ hM_pos]
    have hN' : (N₀ : ℝ) ≤ (N : ℝ) := Nat.cast_le.mpr hN
    have h1 : 2 * Real.pi < (N₀ : ℝ) * δ := (div_lt_iff₀ hδ).mp hN₀
    nlinarith
  let a : ℕ → ℝ := fun k ↦ (k : ℝ) * h
  have ha0 : a 0 = 0 := by simp [a]
  have ha_top : a (N + 1) = 2 * Real.pi := by
    dsimp [a, h, M]
    push_cast
    field_simp [hM_pos.ne']
  have hint_split : ∫ x in (0 : ℝ)..(2 * Real.pi), g x =
      ∑ k ∈ Finset.range (N + 1), ∫ x in (a k)..(a (k + 1)), g x := by
    rw [← ha0, ← ha_top]
    exact (intervalIntegral.sum_integral_adjacent_intervals
      (fun k _ ↦ hg_cont.intervalIntegrable _ _)).symm
  have hsum_fin : ∑ j : Fin (N + 1), f (latticePoint (N + 1) j) =
      ∑ k ∈ Finset.range (N + 1), g (a k) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    dsimp [g, a, h, M]
    rw [latticePoint_def]
    congr 2
    push_cast
    ring
  have hterm_eq : ∀ k ∈ Finset.range (N + 1),
      h * g (a k) - ∫ x in (a k)..(a (k + 1)), g x =
        ∫ x in (a k)..(a (k + 1)), (g (a k) - g x) := fun k _ ↦ by
    have ha_step : a (k + 1) - a k = h := by dsimp [a]; push_cast; ring
    have hconst : ∫ _x in (a k)..(a (k + 1)), g (a k) = h * g (a k) := by
      rw [intervalIntegral.integral_const, ha_step, smul_eq_mul]
    rw [← hconst, intervalIntegral.integral_sub intervalIntegrable_const
      (hg_cont.intervalIntegrable _ _)]
  have hterm_le : ∀ k ∈ Finset.range (N + 1),
      |h * g (a k) - ∫ x in (a k)..(a (k + 1)), g x| ≤ (ε / 2) * h := fun k hk ↦ by
    rw [hterm_eq k hk]
    have ha_le : a k ≤ a (k + 1) := by dsimp [a]; push_cast; nlinarith
    have hk_lt : k < N + 1 := Finset.mem_range.mp hk
    have ha_k_mem : a k ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      refine ⟨by dsimp [a]; positivity, ?_⟩
      rw [← ha_top]
      dsimp [a]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.le_of_lt hk_lt)) hh_pos.le
    have ha_k1_mem : a (k + 1) ∈ Icc (0 : ℝ) (2 * Real.pi) := by
      refine ⟨by dsimp [a]; positivity, ?_⟩
      rw [← ha_top]
      dsimp [a]
      exact mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.succ_le_of_lt hk_lt)) hh_pos.le
    have hnorm := intervalIntegral.norm_integral_le_of_norm_le_const (C := ε / 2)
      fun x hx ↦ by
        rw [uIoc_of_le ha_le] at hx
        have hx_mem : x ∈ Icc (0 : ℝ) (2 * Real.pi) :=
          ⟨ha_k_mem.1.trans hx.1.le, hx.2.trans ha_k1_mem.2⟩
        have hdist : dist (g (a k)) (g x) < ε / 2 := by
          refine huc_est (a k) ha_k_mem x hx_mem ?_
          rw [Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hx.1.le), neg_sub]
          have ha_step : a (k + 1) - a k = h := by dsimp [a]; push_cast; ring
          linarith [hx.2]
        rw [Real.dist_eq, ← Real.norm_eq_abs] at hdist
        exact hdist.le
    have ha_step : |a (k + 1) - a k| = h := by
      rw [abs_of_nonneg (sub_nonneg.mpr ha_le)]; dsimp [a]; push_cast; ring
    simpa only [Real.norm_eq_abs, ha_step] using hnorm
  have hdiff_rew : M⁻¹ * ∑ j : Fin (N + 1), f (latticePoint (N + 1) j) -
      (2 * Real.pi)⁻¹ * ∫ x in (0 : ℝ)..(2 * Real.pi), g x =
      (2 * Real.pi)⁻¹ * ∑ k ∈ Finset.range (N + 1),
        (h * g (a k) - ∫ x in (a k)..(a (k + 1)), g x) := by
    rw [hsum_fin, hint_split, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    dsimp [h]
    have h2pi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
    field_simp [h2pi, hM_pos.ne']
  rw [hdiff_rew, abs_mul, abs_of_pos (inv_pos.mpr Real.two_pi_pos)]
  calc (2 * Real.pi)⁻¹ * |∑ k ∈ Finset.range (N + 1),
        (h * g (a k) - ∫ x in (a k)..(a (k + 1)), g x)|
    _ ≤ (2 * Real.pi)⁻¹ * ∑ k ∈ Finset.range (N + 1),
          |h * g (a k) - ∫ x in (a k)..(a (k + 1)), g x| :=
        mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) (by positivity)
    _ ≤ (2 * Real.pi)⁻¹ * ∑ _k ∈ Finset.range (N + 1), ((ε / 2) * h) :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_le) (by positivity)
    _ = ε / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        dsimp [h, M]
        push_cast
        have h2pi : (2 * Real.pi) ≠ 0 := Real.two_pi_pos.ne'
        field_simp [h2pi, hM_pos.ne']
    _ < ε := half_lt_self hε

/-! ### 2. Continuous and Discretized Ensemble Transfer Errors and Functionals -/

private def phaseLoss (μ : Measure Torus1) (ψ₀ ψ₁ : C(Torus1, ℂ)) (u : ControlSpace)
    (θ : ℝ) : ℝ :=
  ∫ x, ‖halfDensityCMap (ctrlFlowDiffZero u) ψ₀ x -
    Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖ ^ 2 ∂μ

private lemma phaseLoss_nonneg (μ : Measure Torus1) (ψ₀ ψ₁ : C(Torus1, ℂ)) (u : ControlSpace)
    (θ : ℝ) : 0 ≤ phaseLoss μ ψ₀ ψ₁ u θ :=
  integral_nonneg fun _ ↦ sq_nonneg _

private lemma continuous_phaseLoss (μ : Measure Torus1) [IsFiniteMeasure μ]
    (ψ₀ ψ₁ : C(Torus1, ℂ)) (u : ControlSpace) :
    Continuous (phaseLoss μ ψ₀ ψ₁ u) := by
  rw [continuous_iff_continuousAt]
  intro θ₀
  let M : ℝ := (‖halfDensityCMap (ctrlFlowDiffZero u) ψ₀‖ + ‖ψ₁‖) ^ 2
  refine MeasureTheory.continuousAt_of_dominated (bound := fun _ ↦ M)
    (Eventually.of_forall fun θ ↦ ?_) (Eventually.of_forall fun θ ↦ ?_)
    (integrable_const M) (Eventually.of_forall fun x ↦ ?_)
  · exact ((Continuous.norm ((halfDensityCMap (ctrlFlowDiffZero u) ψ₀).continuous.sub
      (continuous_const.mul ψ₁.continuous))).pow 2).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have htri : ‖halfDensityCMap (ctrlFlowDiffZero u) ψ₀ x -
        Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖ ≤
        ‖halfDensityCMap (ctrlFlowDiffZero u) ψ₀‖ + ‖ψ₁‖ := by
      calc ‖halfDensityCMap (ctrlFlowDiffZero u) ψ₀ x -
            Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖
        _ ≤ ‖halfDensityCMap (ctrlFlowDiffZero u) ψ₀ x‖ +
              ‖Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖ := norm_sub_le _ _
        _ = ‖halfDensityCMap (ctrlFlowDiffZero u) ψ₀ x‖ + ‖ψ₁ x‖ := by
            rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
        _ ≤ ‖halfDensityCMap (ctrlFlowDiffZero u) ψ₀‖ + ‖ψ₁‖ :=
            add_le_add (ContinuousMap.norm_coe_le_norm _ x) (ContinuousMap.norm_coe_le_norm ψ₁ x)
    exact pow_le_pow_left₀ (norm_nonneg _) htri 2
  · exact (((continuous_const.sub ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const)).norm).pow
      2).continuousAt

/-- Phase-minimized $L^2(\mathbb{T}, \mu)$ quantum state transfer error
$\min_{\theta \in [0, 2\pi)} \int_{\mathbb{T}} \big\||D\Phi_u^1|^{1/2}(\psi_0 \circ \Phi_u^1) -
e^{i\theta}\psi_1\big\|^2\,d\mu$ for a Borel measure $\mu$ on $\mathbb{T}$. -/
@[expose] def transferErrMeasure (μ : Measure Torus1) (ψ₀ ψ₁ : C(Torus1, ℂ))
    (u : ControlSpace) : ℝ :=
  sInf ((fun θ : ℝ ↦
    ∫ x, ‖halfDensityCMap (ctrlFlowDiffZero u) ψ₀ x -
      Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖ ^ 2 ∂μ) '' Icc (0 : ℝ) (2 * Real.pi))

/-- Continuous-ensemble phase-minimized transfer error with respect to normalized Haar measure
`AddCircle.haarAddCircle` on $\mathbb{T}$. -/
@[expose] def contTransferErr (ψ₀ ψ₁ : C(Torus1, ℂ)) (u : ControlSpace) : ℝ :=
  transferErrMeasure (AddCircle.haarAddCircle : Measure Torus1) ψ₀ ψ₁ u

/-- Spatially discretized phase-minimized transfer error with respect to the $N$-point lattice
empirical measure `empiricalLatticeMeasure N`. -/
@[expose] def discreteTransferErr (N : ℕ) (ψ₀ ψ₁ : C(Torus1, ℂ)) (u : ControlSpace) : ℝ :=
  transferErrMeasure (empiricalLatticeMeasure N) ψ₀ ψ₁ u

/-- Explicit definition of `transferErrMeasure`. -/
theorem transferErrMeasure_def (μ : Measure Torus1) (ψ₀ ψ₁ : C(Torus1, ℂ)) (u : ControlSpace) :
    transferErrMeasure μ ψ₀ ψ₁ u =
      sInf ((fun θ : ℝ ↦
        ∫ x, ‖halfDensityCMap (ctrlFlowDiffZero u) ψ₀ x -
          Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖ ^ 2 ∂μ) '' Icc (0 : ℝ) (2 * Real.pi)) :=
  rfl

/-- Explicit definition of `contTransferErr`. -/
theorem contTransferErr_def (ψ₀ ψ₁ : C(Torus1, ℂ)) (u : ControlSpace) :
    contTransferErr ψ₀ ψ₁ u =
      transferErrMeasure (AddCircle.haarAddCircle : Measure Torus1) ψ₀ ψ₁ u := rfl

/-- Explicit definition of `discreteTransferErr`. -/
theorem discreteTransferErr_def (N : ℕ) (ψ₀ ψ₁ : C(Torus1, ℂ)) (u : ControlSpace) :
    discreteTransferErr N ψ₀ ψ₁ u =
      transferErrMeasure (empiricalLatticeMeasure N) ψ₀ ψ₁ u := rfl

private lemma exists_isMinOn_phaseLoss (μ : Measure Torus1) [IsFiniteMeasure μ]
    (ψ₀ ψ₁ : C(Torus1, ℂ)) (u : ControlSpace) :
    ∃ θ₀ ∈ Icc (0 : ℝ) (2 * Real.pi),
      transferErrMeasure μ ψ₀ ψ₁ u = phaseLoss μ ψ₀ ψ₁ u θ₀ ∧
      ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi), transferErrMeasure μ ψ₀ ψ₁ u ≤ phaseLoss μ ψ₀ ψ₁ u θ := by
  have hne : (Icc (0 : ℝ) (2 * Real.pi)).Nonempty := nonempty_Icc.mpr Real.two_pi_pos.le
  obtain ⟨θ₀, hθ₀, hmin⟩ :=
    isCompact_Icc.exists_isMinOn hne (continuous_phaseLoss μ ψ₀ ψ₁ u).continuousOn
  have hbdd : BddBelow (phaseLoss μ ψ₀ ψ₁ u '' Icc (0 : ℝ) (2 * Real.pi)) :=
    ⟨0, by rintro _ ⟨θ, _, rfl⟩; exact phaseLoss_nonneg μ ψ₀ ψ₁ u θ⟩
  have heq : transferErrMeasure μ ψ₀ ψ₁ u = phaseLoss μ ψ₀ ψ₁ u θ₀ :=
    le_antisymm (csInf_le hbdd ⟨θ₀, hθ₀, rfl⟩)
      (le_csInf (hne.image _) (by rintro _ ⟨θ, hθ, rfl⟩; exact hmin hθ))
  exact ⟨θ₀, hθ₀, heq, fun θ hθ ↦ heq ▸ hmin hθ⟩

private lemma transferErrMeasure_nonneg (μ : Measure Torus1) [IsFiniteMeasure μ]
    (ψ₀ ψ₁ : C(Torus1, ℂ)) (u : ControlSpace) :
    0 ≤ transferErrMeasure μ ψ₀ ψ₁ u := by
  obtain ⟨θ₀, _, heq, _⟩ := exists_isMinOn_phaseLoss μ ψ₀ ψ₁ u
  rw [heq]
  exact phaseLoss_nonneg μ ψ₀ ψ₁ u θ₀

private lemma phaseLoss_haar_eq_norm_sq (ψ₀ ψ₁ : C(Torus1, ℂ)) (u : ControlSpace) (θ : ℝ) :
    ∫ x, ‖halfDensityCMap (ctrlFlowDiffZero u) ψ₀ x -
      Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖ ^ 2
      ∂(AddCircle.haarAddCircle : Measure Torus1) =
    ‖halfDensityHaarEquiv (ctrlFlowDiffZero u)
        (ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ ψ₀) -
      Complex.exp (Complex.I * (θ : ℂ)) •
        (ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ ψ₁)‖ ^ 2 := by
  let gLp := halfDensityHaarEquiv (ctrlFlowDiffZero u)
      (ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ ψ₀) -
    Complex.exp (Complex.I * (θ : ℂ)) •
      (ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ ψ₁)
  have hnorm : ‖gLp‖ ^ 2 = ∫ x, ‖gLp x‖ ^ 2 ∂(AddCircle.haarAddCircle : Measure Torus1) := by
    have h := congrArg RCLike.re (inner_self_eq_norm_sq_to_K (𝕜 := ℂ) (x := gLp))
    rw [L2.inner_def, ← integral_re (L2.integrable_inner gLp gLp)] at h
    have hre : RCLike.re ((RCLike.ofReal ‖gLp‖ : ℂ) ^ 2) = ‖gLp‖ ^ 2 := by
      rw [← map_pow, RCLike.ofReal_re]
    refine hre.symm.trans (h.symm.trans (integral_congr_ae (Eventually.of_forall fun x ↦ ?_)))
    change RCLike.re ⟪gLp x, gLp x⟫_ℂ = ‖gLp x‖ ^ 2
    rw [inner_self_eq_norm_sq_to_K, ← map_pow, RCLike.ofReal_re]
  rw [hnorm]
  refine integral_congr_ae ?_
  filter_upwards [Lp.coeFn_sub
      (halfDensityHaarEquiv (ctrlFlowDiffZero u)
        (ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ ψ₀))
      (Complex.exp (Complex.I * (θ : ℂ)) •
        (ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ ψ₁)),
    Lp.coeFn_smul (Complex.exp (Complex.I * (θ : ℂ)))
      (ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ ψ₁),
    ContinuousMap.coeFn_toLp (p := 2) (μ := (AddCircle.haarAddCircle : Measure Torus1))
      (𝕜 := ℂ) (halfDensityCMap (ctrlFlowDiffZero u) ψ₀),
    ContinuousMap.coeFn_toLp (p := 2) (μ := (AddCircle.haarAddCircle : Measure Torus1))
      (𝕜 := ℂ) ψ₁] with x hsub hsmul h0 h1
  have hsub' : gLp x =
      (halfDensityHaarEquiv (ctrlFlowDiffZero u)
        (ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ ψ₀)) x -
      (Complex.exp (Complex.I * (θ : ℂ)) •
        (ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ ψ₁)) x := hsub
  rw [halfDensityHaarEquiv_toLp] at hsub'
  rw [hsub', hsmul, Pi.smul_apply, smul_eq_mul, h0, h1]

/-- Equivalence between `contTransferErr` and the infimum of squared $L^2(\mathbb{T},
\mathrm{haar})$ distances $\|U_{\Phi_u^1}\psi_0 - e^{i\theta}\psi_1\|_{L^2}^2$ over
$\theta \in [0, 2\pi]$. -/
theorem contTransferErr_eq_sInf_norm_sq (ψ₀ ψ₁ : C(Torus1, ℂ)) (u : ControlSpace) :
    contTransferErr ψ₀ ψ₁ u =
      sInf ((fun θ : ℝ ↦
        ‖halfDensityHaarEquiv (ctrlFlowDiffZero u)
            (ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ ψ₀) -
          Complex.exp (Complex.I * (θ : ℂ)) •
            (ContinuousMap.toLp 2 (AddCircle.haarAddCircle : Measure Torus1) ℂ ψ₁)‖ ^ 2) ''
        Icc (0 : ℝ) (2 * Real.pi)) := by
  rw [contTransferErr_def, transferErrMeasure_def]
  congr 1
  ext y
  simp only [mem_image]
  constructor <;> rintro ⟨θ, hθ, rfl⟩ <;>
    exact ⟨θ, hθ, (phaseLoss_haar_eq_norm_sq ψ₀ ψ₁ u θ).symm ▸ rfl⟩

private lemma tendsto_halfDensityCMap_ctrlFlowDiffZero_of_weak
    {u_seq : ℕ → ControlSpace} {u : ControlSpace}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ ControlSpace (u_seq n)) atTop
      (𝓝 (toWeakSpace ℝ ControlSpace u))) (g : C(Torus1, ℂ)) :
    Tendsto (fun n ↦ halfDensityCMap (ctrlFlowDiffZero (u_seq n)) g) atTop
      (𝓝 (halfDensityCMap (ctrlFlowDiffZero u) g)) := by
  have hC0 := tendstoUniformlyOn_ctrlFlowLift_of_weak hweak
  have hC1 := tendstoUniformlyOn_deriv_ctrlFlowLift_of_weak hweak
  rw [Metric.tendsto_nhds]
  intro ε hε
  obtain ⟨_, M, -, -, hMJ⟩ := exists_pos_le_jacobianDiffZero_le (ctrlFlowDiffZero u)
  have hsqrt_uc : UniformContinuousOn Real.sqrt (Icc 0 (M + 1)) :=
    isCompact_Icc.uniformContinuousOn_of_continuous Real.continuous_sqrt.continuousOn
  have hg_uc : UniformContinuous g := CompactSpace.uniformContinuous_of_continuous g.continuous
  have hMg_pos : 0 < ‖g‖ + 1 := by positivity
  have hMs_pos : 0 < Real.sqrt (M + 1) + 1 := by positivity
  rw [Metric.uniformContinuousOn_iff] at hsqrt_uc
  obtain ⟨δ₁, hδ₁, hsqrt_est⟩ := hsqrt_uc (ε / (2 * (‖g‖ + 1))) (by positivity)
  rw [Metric.uniformContinuous_iff] at hg_uc
  obtain ⟨δ₂, hδ₂, hg_est⟩ := hg_uc (ε / (2 * (Real.sqrt (M + 1) + 1))) (by positivity)
  rw [Metric.tendstoUniformlyOn_iff] at hC0 hC1
  filter_upwards [hC0 δ₂ hδ₂, hC1 (min δ₁ 1) (lt_min hδ₁ one_pos)] with n hn0 hn1
  rw [ContinuousMap.dist_lt_iff hε]
  intro θ
  have hrep : ∃ x ∈ Icc (0 : ℝ) (2 * Real.pi), (x : Torus1) = θ := by
    refine ⟨(AddCircle.equivIco (2 * Real.pi) 0 θ : ℝ), ?_, AddCircle.coe_equivIco⟩
    have hmem := (AddCircle.equivIco (2 * Real.pi) 0 θ).2
    exact ⟨hmem.1, by linarith [hmem.2]⟩
  obtain ⟨x, hx, rfl⟩ := hrep
  have h1x : dist (deriv (ctrlFlowLift u 1) x) (deriv (ctrlFlowLift (u_seq n) 1) x) <
      min δ₁ 1 := hn1 x hx
  have h0x : dist (ctrlFlowLift u 1 x) (ctrlFlowLift (u_seq n) 1 x) < δ₂ := hn0 x hx
  have hJM_M : deriv (ctrlFlowLift u 1) x ≤ M := by
    rw [← jacobianDiffZero_ctrlFlowDiffZero_coe]
    exact hMJ _
  have hJM : deriv (ctrlFlowLift u 1) x ∈ Icc 0 (M + 1) := by
    rw [← jacobianDiffZero_ctrlFlowDiffZero_coe]
    exact ⟨jacobianDiffZero_nonneg _ _, (hMJ _).trans (by linarith)⟩
  have hJnM : deriv (ctrlFlowLift (u_seq n) 1) x ∈ Icc 0 (M + 1) := by
    rw [← jacobianDiffZero_ctrlFlowDiffZero_coe]
    refine ⟨jacobianDiffZero_nonneg _ _, ?_⟩
    rw [jacobianDiffZero_ctrlFlowDiffZero_coe]
    have hd1 : |deriv (ctrlFlowLift u 1) x - deriv (ctrlFlowLift (u_seq n) 1) x| < 1 :=
      (Real.dist_eq _ _ ▸ h1x).trans_le (min_le_right _ _)
    rcases abs_lt.mp hd1 with ⟨hlo, _⟩
    linarith
  have hsqrt_lt : dist (Real.sqrt (deriv (ctrlFlowLift u 1) x))
      (Real.sqrt (deriv (ctrlFlowLift (u_seq n) 1) x)) < ε / (2 * (‖g‖ + 1)) :=
    hsqrt_est _ hJM _ hJnM (h1x.trans_le (min_le_left _ _))
  have hg_lt : dist (g (ctrlFlowLift u 1 x : Torus1))
      (g (ctrlFlowLift (u_seq n) 1 x : Torus1)) < ε / (2 * (Real.sqrt (M + 1) + 1)) := by
    refine hg_est ?_
    rw [dist_eq_norm, ← AddCircle.coe_sub]
    refine QuotientAddGroup.norm_mk_le_norm.trans_lt ?_
    simpa only [Real.dist_eq, Real.norm_eq_abs] using h0x
  rw [dist_comm, dist_eq_norm]
  change ‖halfDensityCMap (ctrlFlowDiffZero u) g (x : Torus1) -
      halfDensityCMap (ctrlFlowDiffZero (u_seq n)) g (x : Torus1)‖ < ε
  simp only [halfDensityCMap_apply, halfDensityFun_apply, jacobianDiffZero_ctrlFlowDiffZero_coe,
    ctrlFlowDiffZero_coe]
  set s := Real.sqrt (deriv (ctrlFlowLift u 1) x)
  set sn := Real.sqrt (deriv (ctrlFlowLift (u_seq n) 1) x)
  set a := g (ctrlFlowLift u 1 x : Torus1)
  set an := g (ctrlFlowLift (u_seq n) 1 x : Torus1)
  have hsplit : (s : ℂ) * a - (sn : ℂ) * an =
      ((s - sn : ℝ) : ℂ) * a + (sn : ℂ) * (a - an) := by push_cast; ring
  rw [hsplit]
  have hsn_le : |sn| ≤ Real.sqrt (M + 1) := by
    rw [abs_of_nonneg (Real.sqrt_nonneg _)]
    exact Real.sqrt_le_sqrt hJnM.2
  have ha_le : ‖a‖ ≤ ‖g‖ := ContinuousMap.norm_coe_le_norm g _
  have h1_est : ‖((s - sn : ℝ) : ℂ) * a‖ ≤ (ε / (2 * (‖g‖ + 1))) * ‖g‖ := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    exact mul_le_mul (Real.dist_eq s sn ▸ hsqrt_lt.le) ha_le (norm_nonneg _) (by positivity)
  have h2_est : ‖(sn : ℂ) * (a - an)‖ ≤
      Real.sqrt (M + 1) * (ε / (2 * (Real.sqrt (M + 1) + 1))) := by
    rw [norm_mul, Complex.norm_real]
    exact mul_le_mul hsn_le (dist_eq_norm a an ▸ hg_lt.le) (norm_nonneg _) (Real.sqrt_nonneg _)
  have h1_lt : (ε / (2 * (‖g‖ + 1))) * ‖g‖ < ε / 2 := by
    rw [div_mul_eq_mul_div, div_lt_div_iff₀ (by positivity) zero_lt_two]
    nlinarith
  have h2_lt : Real.sqrt (M + 1) * (ε / (2 * (Real.sqrt (M + 1) + 1))) < ε / 2 := by
    rw [mul_div_assoc', div_lt_div_iff₀ (by positivity) zero_lt_two]
    nlinarith
  exact (norm_add_le _ _).trans_lt (by linarith)

private lemma tendsto_transferErrMeasure_of_weak_measures
    {μ_seq : ℕ → Measure Torus1} [∀ n, IsProbabilityMeasure (μ_seq n)]
    {μ : Measure Torus1} [IsProbabilityMeasure μ]
    (hμ : ∀ h : C(Torus1, ℝ), Tendsto (fun n ↦ ∫ x, h x ∂μ_seq n) atTop (𝓝 (∫ x, h x ∂μ)))
    (ψ₀ ψ₁ : C(Torus1, ℂ)) {u_seq : ℕ → ControlSpace} {u : ControlSpace}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ ControlSpace (u_seq n)) atTop
      (𝓝 (toWeakSpace ℝ ControlSpace u))) :
    Tendsto (fun n ↦ transferErrMeasure (μ_seq n) ψ₀ ψ₁ (u_seq n)) atTop
      (𝓝 (transferErrMeasure μ ψ₀ ψ₁ u)) := by
  let g_seq : ℕ → C(Torus1, ℂ) := fun n ↦ halfDensityCMap (ctrlFlowDiffZero (u_seq n)) ψ₀
  let g : C(Torus1, ℂ) := halfDensityCMap (ctrlFlowDiffZero u) ψ₀
  have hg_tend : Tendsto g_seq atTop (𝓝 g) :=
    tendsto_halfDensityCMap_ctrlFlowDiffZero_of_weak hweak ψ₀
  let H : ℝ × Torus1 → ℝ := fun p ↦
    ‖g p.2 - Complex.exp (Complex.I * (p.1 : ℂ)) * ψ₁ p.2‖ ^ 2
  have hH_cont : Continuous H :=
    ((Continuous.norm ((g.continuous.comp continuous_snd).sub
      ((Complex.continuous_exp.comp
        (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).mul
        (ψ₁.continuous.comp continuous_snd)))).pow 2)
  rw [Metric.tendsto_nhds]
  intro ε hε
  have hg_norm_tend : Tendsto (fun n ↦ ‖g_seq n - g‖) atTop (𝓝 0) :=
    tendsto_iff_norm_sub_tendsto_zero.mp hg_tend
  have hg_bdd : ∃ B : ℝ, 0 < B ∧ ∀ n : ℕ, ‖g_seq n‖ + ‖g‖ + 2 * ‖ψ₁‖ ≤ B := by
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.mp hg_tend.cauchySeq.isBounded_range
    have hC_nn : 0 ≤ C := (norm_nonneg (g_seq 0)).trans (hC _ (mem_range_self 0))
    refine ⟨C + ‖g‖ + 2 * ‖ψ₁‖ + 1, by positivity, fun n ↦ ?_⟩
    have hn_le : ‖g_seq n‖ ≤ C := hC _ (mem_range_self n)
    linarith [norm_nonneg g, norm_nonneg ψ₁]
  obtain ⟨B, hB_pos, hB⟩ := hg_bdd
  have hev1 : ∀ᶠ n in atTop, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |phaseLoss (μ_seq n) ψ₀ ψ₁ (u_seq n) θ - phaseLoss (μ_seq n) ψ₀ ψ₁ u θ| < ε / 2 := by
    filter_upwards [Metric.tendsto_nhds.mp hg_norm_tend (ε / (2 * B)) (by positivity)] with n hn θ _
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (norm_nonneg _)] at hn
    dsimp [phaseLoss]
    change |∫ x, ‖g_seq n x - Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖ ^ 2 ∂μ_seq n -
      ∫ x, ‖g x - Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖ ^ 2 ∂μ_seq n| < ε / 2
    have hint1 : Integrable (fun x ↦
        ‖g_seq n x - Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖ ^ 2) (μ_seq n) :=
      ((Continuous.norm ((g_seq n).continuous.sub (continuous_const.mul ψ₁.continuous))).pow
        2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    have hint2 : Integrable (fun x ↦
        ‖g x - Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖ ^ 2) (μ_seq n) :=
      ((Continuous.norm (g.continuous.sub (continuous_const.mul ψ₁.continuous))).pow
        2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    rw [← integral_sub hint1 hint2]
    have habs_int : |∫ x, (‖g_seq n x - Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖ ^ 2 -
          ‖g x - Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖ ^ 2) ∂μ_seq n| =
        ‖∫ x, (‖g_seq n x - Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖ ^ 2 -
          ‖g x - Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖ ^ 2) ∂μ_seq n‖ :=
      (Real.norm_eq_abs _).symm
    refine habs_int.trans_lt ((norm_integral_le_integral_norm _).trans_lt ?_)
    calc ∫ x, ‖‖g_seq n x - Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖ ^ 2 -
          ‖g x - Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖ ^ 2‖ ∂μ_seq n
      _ ≤ ∫ _x, (B * ‖g_seq n - g‖) ∂μ_seq n := by
          refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
          set an := g_seq n x - Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x
          set a := g x - Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x
          change |‖an‖ ^ 2 - ‖a‖ ^ 2| ≤ B * ‖g_seq n - g‖
          have hdiff : |‖an‖ ^ 2 - ‖a‖ ^ 2| = |‖an‖ - ‖a‖| * (‖an‖ + ‖a‖) := by
            rw [sq_sub_sq, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg an) (norm_nonneg a)),
              mul_comm]
          have hsub_le : |‖an‖ - ‖a‖| ≤ ‖g_seq n - g‖ := by
            have h1 : |‖an‖ - ‖a‖| ≤ ‖an - a‖ := abs_norm_sub_norm_le an a
            have h2 : an - a = (g_seq n - g) x := by dsimp [an, a]; simp
            rw [h2] at h1
            exact h1.trans (ContinuousMap.norm_coe_le_norm (g_seq n - g) x)
          have hsum_le : ‖an‖ + ‖a‖ ≤ B := by
            have han_le : ‖an‖ ≤ ‖g_seq n‖ + ‖ψ₁‖ := by
              calc ‖g_seq n x - Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖
                _ ≤ ‖g_seq n x‖ + ‖Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖ :=
                    norm_sub_le (g_seq n x) _
                _ = ‖g_seq n x‖ + ‖ψ₁ x‖ := by
                    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
                _ ≤ ‖g_seq n‖ + ‖ψ₁‖ :=
                    add_le_add (ContinuousMap.norm_coe_le_norm _ x)
                      (ContinuousMap.norm_coe_le_norm ψ₁ x)
            have ha_le : ‖a‖ ≤ ‖g‖ + ‖ψ₁‖ := by
              calc ‖g x - Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖
                _ ≤ ‖g x‖ + ‖Complex.exp (Complex.I * (θ : ℂ)) * ψ₁ x‖ :=
                    norm_sub_le (g x) _
                _ = ‖g x‖ + ‖ψ₁ x‖ := by
                    rw [norm_mul, Complex.norm_exp_I_mul_ofReal, one_mul]
                _ ≤ ‖g‖ + ‖ψ₁‖ :=
                    add_le_add (ContinuousMap.norm_coe_le_norm g x)
                      (ContinuousMap.norm_coe_le_norm ψ₁ x)
            linarith [hB n]
          rw [hdiff, mul_comm B]
          exact mul_le_mul hsub_le hsum_le
            (add_nonneg (norm_nonneg _) (norm_nonneg _)) (norm_nonneg _)
      _ = B * ‖g_seq n - g‖ := by simp
      _ < B * (ε / (2 * B)) := mul_lt_mul_of_pos_left hn hB_pos
      _ = ε / 2 := by have hne : B ≠ 0 := hB_pos.ne'; field_simp [hne]
  have hH_uc : UniformContinuousOn H (Icc (0 : ℝ) (2 * Real.pi) ×ˢ univ) :=
    (isCompact_Icc.prod isCompact_univ).uniformContinuousOn_of_continuous hH_cont.continuousOn
  rw [Metric.uniformContinuousOn_iff] at hH_uc
  obtain ⟨δ, hδ, hH_est⟩ := hH_uc (ε / 6) (by positivity)
  obtain ⟨S, hS_cov⟩ := isCompact_Icc.elim_finite_subcover
    (fun z : Icc (0 : ℝ) (2 * Real.pi) ↦ Metric.ball z.1 δ) (fun _ ↦ Metric.isOpen_ball)
    (fun θ hθ ↦ mem_iUnion.mpr ⟨⟨θ, hθ⟩, Metric.mem_ball_self hδ⟩)
  let hSlice (z : Icc (0 : ℝ) (2 * Real.pi)) : C(Torus1, ℝ) :=
    ⟨fun x ↦ H (z.1, x), hH_cont.comp (continuous_const.prodMk continuous_id)⟩
  have hev2_net : ∀ᶠ n in atTop, ∀ z ∈ S,
      |phaseLoss (μ_seq n) ψ₀ ψ₁ u z.1 - phaseLoss μ ψ₀ ψ₁ u z.1| < ε / 6 :=
    (Filter.eventually_all_finset S).mpr fun z _ ↦ by
      dsimp [phaseLoss]
      exact Metric.tendsto_nhds.mp (hμ (hSlice z)) (ε / 6) (by positivity)
  have hev2 : ∀ᶠ n in atTop, ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |phaseLoss (μ_seq n) ψ₀ ψ₁ u θ - phaseLoss μ ψ₀ ψ₁ u θ| < ε / 2 := by
    filter_upwards [hev2_net] with n hn θ hθ
    obtain ⟨z, hzS, hθz⟩ := mem_iUnion₂.mp (hS_cov hθ)
    rw [Metric.mem_ball] at hθz
    have h1 : |phaseLoss (μ_seq n) ψ₀ ψ₁ u θ - phaseLoss (μ_seq n) ψ₀ ψ₁ u z.1| ≤ ε / 6 := by
      dsimp [phaseLoss]
      have hint_a : Integrable (fun x ↦ H (θ, x)) (μ_seq n) :=
        (hH_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_b : Integrable (fun x ↦ H (z.1, x)) (μ_seq n) :=
        (hH_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      change |∫ x, H (θ, x) ∂μ_seq n - ∫ x, H (z.1, x) ∂μ_seq n| ≤ ε / 6
      rw [← integral_sub hint_a hint_b]
      have habs_int : |∫ x, (H (θ, x) - H (z.1, x)) ∂μ_seq n| =
          ‖∫ x, (H (θ, x) - H (z.1, x)) ∂μ_seq n‖ := (Real.norm_eq_abs _).symm
      refine habs_int.trans_le ((norm_integral_le_integral_norm _).trans ?_)
      calc ∫ x, ‖H (θ, x) - H (z.1, x)‖ ∂μ_seq n
        _ ≤ ∫ _x, (ε / 6) ∂μ_seq n := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
            have hd := hH_est (θ, x) ⟨hθ, mem_univ x⟩ (z.1, x) ⟨z.2, mem_univ x⟩
              (by simpa [Prod.dist_eq] using hθz)
            exact hd.le
        _ = ε / 6 := by simp
    have h2 : |phaseLoss (μ_seq n) ψ₀ ψ₁ u z.1 - phaseLoss μ ψ₀ ψ₁ u z.1| < ε / 6 := hn z hzS
    have h3 : |phaseLoss μ ψ₀ ψ₁ u z.1 - phaseLoss μ ψ₀ ψ₁ u θ| ≤ ε / 6 := by
      dsimp [phaseLoss]
      have hint_a : Integrable (fun x ↦ H (z.1, x)) μ :=
        (hH_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      have hint_b : Integrable (fun x ↦ H (θ, x)) μ :=
        (hH_cont.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
          (HasCompactSupport.of_compactSpace _)
      change |∫ x, H (z.1, x) ∂μ - ∫ x, H (θ, x) ∂μ| ≤ ε / 6
      rw [← integral_sub hint_a hint_b]
      have habs_int : |∫ x, (H (z.1, x) - H (θ, x)) ∂μ| =
          ‖∫ x, (H (z.1, x) - H (θ, x)) ∂μ‖ := (Real.norm_eq_abs _).symm
      refine habs_int.trans_le ((norm_integral_le_integral_norm _).trans ?_)
      calc ∫ x, ‖H (z.1, x) - H (θ, x)‖ ∂μ
        _ ≤ ∫ _x, (ε / 6) ∂μ := by
            refine integral_mono_of_nonneg (Eventually.of_forall fun _ ↦ norm_nonneg _)
              (integrable_const _) (Eventually.of_forall fun x ↦ ?_)
            have hθz' : dist z.1 θ < δ := dist_comm θ z.1 ▸ hθz
            have hd := hH_est (z.1, x) ⟨z.2, mem_univ x⟩ (θ, x) ⟨hθ, mem_univ x⟩
              (by simpa [Prod.dist_eq] using hθz')
            exact hd.le
        _ = ε / 6 := by simp
    calc |phaseLoss (μ_seq n) ψ₀ ψ₁ u θ - phaseLoss μ ψ₀ ψ₁ u θ|
      _ = |(phaseLoss (μ_seq n) ψ₀ ψ₁ u θ - phaseLoss (μ_seq n) ψ₀ ψ₁ u z.1) +
            ((phaseLoss (μ_seq n) ψ₀ ψ₁ u z.1 - phaseLoss μ ψ₀ ψ₁ u z.1) +
             (phaseLoss μ ψ₀ ψ₁ u z.1 - phaseLoss μ ψ₀ ψ₁ u θ))| := by congr 1; ring
      _ ≤ |phaseLoss (μ_seq n) ψ₀ ψ₁ u θ - phaseLoss (μ_seq n) ψ₀ ψ₁ u z.1| +
            |(phaseLoss (μ_seq n) ψ₀ ψ₁ u z.1 - phaseLoss μ ψ₀ ψ₁ u z.1) +
             (phaseLoss μ ψ₀ ψ₁ u z.1 - phaseLoss μ ψ₀ ψ₁ u θ)| := abs_add_le _ _
      _ ≤ |phaseLoss (μ_seq n) ψ₀ ψ₁ u θ - phaseLoss (μ_seq n) ψ₀ ψ₁ u z.1| +
            (|phaseLoss (μ_seq n) ψ₀ ψ₁ u z.1 - phaseLoss μ ψ₀ ψ₁ u z.1| +
             |phaseLoss μ ψ₀ ψ₁ u z.1 - phaseLoss μ ψ₀ ψ₁ u θ|) :=
          add_le_add le_rfl (abs_add_le _ _)
      _ < ε / 6 + (ε / 6 + ε / 6) := by linarith
      _ = ε / 2 := by ring
  filter_upwards [hev1, hev2] with n hn1 hn2
  have hunif : ∀ θ ∈ Icc (0 : ℝ) (2 * Real.pi),
      |phaseLoss (μ_seq n) ψ₀ ψ₁ (u_seq n) θ - phaseLoss μ ψ₀ ψ₁ u θ| < ε := fun θ hθ ↦ by
    have htri := abs_add_le
      (phaseLoss (μ_seq n) ψ₀ ψ₁ (u_seq n) θ - phaseLoss (μ_seq n) ψ₀ ψ₁ u θ)
      (phaseLoss (μ_seq n) ψ₀ ψ₁ u θ - phaseLoss μ ψ₀ ψ₁ u θ)
    have hrew : phaseLoss (μ_seq n) ψ₀ ψ₁ (u_seq n) θ - phaseLoss μ ψ₀ ψ₁ u θ =
        (phaseLoss (μ_seq n) ψ₀ ψ₁ (u_seq n) θ - phaseLoss (μ_seq n) ψ₀ ψ₁ u θ) +
        (phaseLoss (μ_seq n) ψ₀ ψ₁ u θ - phaseLoss μ ψ₀ ψ₁ u θ) := by ring
    rw [hrew]
    linarith [hn1 θ hθ, hn2 θ hθ]
  obtain ⟨θ_lim, hθ_lim, heq_lim, _⟩ := exists_isMinOn_phaseLoss μ ψ₀ ψ₁ u
  obtain ⟨θ_n, hθ_n, heq_n, _⟩ := exists_isMinOn_phaseLoss (μ_seq n) ψ₀ ψ₁ (u_seq n)
  have h_upper : transferErrMeasure (μ_seq n) ψ₀ ψ₁ (u_seq n) <
      transferErrMeasure μ ψ₀ ψ₁ u + ε := by
    calc transferErrMeasure (μ_seq n) ψ₀ ψ₁ (u_seq n)
      _ ≤ phaseLoss (μ_seq n) ψ₀ ψ₁ (u_seq n) θ_lim :=
          (exists_isMinOn_phaseLoss (μ_seq n) ψ₀ ψ₁ (u_seq n)).choose_spec.2.2 θ_lim hθ_lim
      _ < phaseLoss μ ψ₀ ψ₁ u θ_lim + ε := by linarith [(abs_lt.mp (hunif θ_lim hθ_lim)).2]
      _ = transferErrMeasure μ ψ₀ ψ₁ u + ε := by rw [heq_lim]
  have h_lower : transferErrMeasure μ ψ₀ ψ₁ u <
      transferErrMeasure (μ_seq n) ψ₀ ψ₁ (u_seq n) + ε := by
    calc transferErrMeasure μ ψ₀ ψ₁ u
      _ ≤ phaseLoss μ ψ₀ ψ₁ u θ_n :=
          (exists_isMinOn_phaseLoss μ ψ₀ ψ₁ u).choose_spec.2.2 θ_n hθ_n
      _ < phaseLoss (μ_seq n) ψ₀ ψ₁ (u_seq n) θ_n + ε := by
          linarith [(abs_lt.mp (hunif θ_n hθ_n)).1]
      _ = transferErrMeasure (μ_seq n) ψ₀ ψ₁ (u_seq n) + ε := by rw [heq_n]
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- Joint weak-$L^2$ and spatial-lattice convergence of transfer errors: if `u_seq` converges weakly
to `u` in `ControlSpace`, then `discreteTransferErr (n + 1) ψ₀ ψ₁ (u_seq n)` converges to
`contTransferErr ψ₀ ψ₁ u`. -/
theorem tendsto_discreteTransferErr_of_weak (ψ₀ ψ₁ : C(Torus1, ℂ))
    {u_seq : ℕ → ControlSpace} {u : ControlSpace}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ ControlSpace (u_seq n)) atTop
      (𝓝 (toWeakSpace ℝ ControlSpace u))) :
    Tendsto (fun n ↦ discreteTransferErr (n + 1) ψ₀ ψ₁ (u_seq n)) atTop
      (𝓝 (contTransferErr ψ₀ ψ₁ u)) :=
  tendsto_transferErrMeasure_of_weak_measures
    (μ_seq := fun n ↦ empiricalLatticeMeasure (n + 1))
    (μ := (AddCircle.haarAddCircle : Measure Torus1))
    tendsto_integral_empiricalLatticeMeasure ψ₀ ψ₁ hweak

private lemma tendsto_contTransferErr_of_weak (ψ₀ ψ₁ : C(Torus1, ℂ))
    {u_seq : ℕ → ControlSpace} {u : ControlSpace}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ ControlSpace (u_seq n)) atTop
      (𝓝 (toWeakSpace ℝ ControlSpace u))) :
    Tendsto (fun n ↦ contTransferErr ψ₀ ψ₁ (u_seq n)) atTop
      (𝓝 (contTransferErr ψ₀ ψ₁ u)) :=
  tendsto_transferErrMeasure_of_weak_measures
    (μ_seq := fun _ ↦ (AddCircle.haarAddCircle : Measure Torus1))
    (μ := (AddCircle.haarAddCircle : Measure Torus1))
    (fun _ ↦ tendsto_const_nhds) ψ₀ ψ₁ hweak

private lemma tendsto_discreteTransferErr_constN_of_weak (N : ℕ) (ψ₀ ψ₁ : C(Torus1, ℂ))
    {u_seq : ℕ → ControlSpace} {u : ControlSpace}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ ControlSpace (u_seq n)) atTop
      (𝓝 (toWeakSpace ℝ ControlSpace u))) :
    Tendsto (fun n ↦ discreteTransferErr (N + 1) ψ₀ ψ₁ (u_seq n)) atTop
      (𝓝 (discreteTransferErr (N + 1) ψ₀ ψ₁ u)) :=
  tendsto_transferErrMeasure_of_weak_measures
    (μ_seq := fun _ ↦ empiricalLatticeMeasure (N + 1))
    (μ := empiricalLatticeMeasure (N + 1))
    (fun _ ↦ tendsto_const_nhds) ψ₀ ψ₁ hweak

/-- Continuous ensemble optimal control functional
$\mathcal{J}^\alpha(u) = \frac{\alpha}{2} \|u\|_{L^2}^2 + \min_{\theta \in [0, 2\pi)}
\int_{\mathbb{T}} \big\||D\Phi_u^1|^{1/2}(\psi_0 \circ \Phi_u^1) - e^{i\theta}\psi_1\big\|^2\,d\mu$
restricted to a closed subspace $\mathcal{U} \subseteq L^2([0, 1], \mathbb{R}^3)$. -/
@[expose] def contEnsembleFunctional (U : Submodule ℝ ControlSpace) (ψ₀ ψ₁ : C(Torus1, ℂ))
    (α : ℝ) (u : U) : ℝ :=
  (α / 2) * ‖(u : ControlSpace)‖ ^ 2 + contTransferErr ψ₀ ψ₁ (u : ControlSpace)

/-- Spatially discretized ensemble optimal control functional
$\mathcal{J}_N^\alpha(u) = \frac{\alpha}{2} \|u\|_{L^2}^2 + \min_{\theta \in [0, 2\pi)}
\int_{\mathbb{T}} \big\||D\Phi_u^1|^{1/2}(\psi_0 \circ \Phi_u^1) - e^{i\theta}\psi_1\big\|^2\,
d\mu_N$ on $\mathcal{U} \subseteq L^2([0, 1], \mathbb{R}^3)$. -/
@[expose] def discreteEnsembleFunctional (N : ℕ) (U : Submodule ℝ ControlSpace)
    (ψ₀ ψ₁ : C(Torus1, ℂ)) (α : ℝ) (u : U) : ℝ :=
  (α / 2) * ‖(u : ControlSpace)‖ ^ 2 + discreteTransferErr N ψ₀ ψ₁ (u : ControlSpace)

/-- Explicit definition of `contEnsembleFunctional`. -/
theorem contEnsembleFunctional_def (U : Submodule ℝ ControlSpace) (ψ₀ ψ₁ : C(Torus1, ℂ))
    (α : ℝ) (u : U) :
    contEnsembleFunctional U ψ₀ ψ₁ α u =
      (α / 2) * ‖(u : ControlSpace)‖ ^ 2 + contTransferErr ψ₀ ψ₁ (u : ControlSpace) := rfl

/-- Explicit definition of `discreteEnsembleFunctional`. -/
theorem discreteEnsembleFunctional_def (N : ℕ) (U : Submodule ℝ ControlSpace)
    (ψ₀ ψ₁ : C(Torus1, ℂ)) (α : ℝ) (u : U) :
    discreteEnsembleFunctional N U ψ₀ ψ₁ α u =
      (α / 2) * ‖(u : ControlSpace)‖ ^ 2 + discreteTransferErr N ψ₀ ψ₁ (u : ControlSpace) := rfl

private lemma tendsto_toWeakSpace_coe_of_tendsto_toWeakSpace {U : Submodule ℝ ControlSpace}
    {u_seq : ℕ → U} {u : U}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ U (u_seq n)) atTop (𝓝 (toWeakSpace ℝ U u))) :
    Tendsto (fun n ↦ toWeakSpace ℝ ControlSpace (u_seq n : ControlSpace)) atTop
      (𝓝 (toWeakSpace ℝ ControlSpace (u : ControlSpace))) := by
  rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak ⊢
  intro ℓ
  simpa using hweak (ℓ.comp U.subtypeL)

private lemma scale_sq_norm_le_liminf_ereal {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {c : ℝ} (hc : 0 < c) {u_seq : ℕ → E} {u₀ : E}
    (hweak : Tendsto (fun n ↦ toWeakSpace ℝ E (u_seq n)) atTop (𝓝 (toWeakSpace ℝ E u₀))) :
    ((c * ‖u₀‖ ^ 2 : ℝ) : EReal) ≤
      liminf (fun n ↦ ((c * ‖u_seq n‖ ^ 2 : ℝ) : EReal)) atTop := by
  have hreal : ‖u₀‖ ^ 2 ≤ liminf (fun n ↦ ‖u_seq n‖ ^ 2) atTop := by
    have h := TauCeti.rpow_norm_le_liminf_of_tendsto_toWeakSpace (by norm_num : (1 : ℝ) ≤ 2) hweak
    simpa only [Real.rpow_two] using h
  refine le_of_forall_lt fun a ha ↦ ?_
  rcases EReal.lt_iff_exists_real_btwn.mp ha with ⟨r, har, hr_lt⟩
  rw [EReal.coe_lt_coe_iff] at hr_lt
  have hdiv_lt : r / c < liminf (fun n ↦ ‖u_seq n‖ ^ 2) atTop :=
    ((div_lt_iff₀ hc).mpr (mul_comm c (‖u₀‖ ^ 2) ▸ hr_lt)).trans_le hreal
  refine lt_of_lt_of_le har (le_liminf_of_le (by isBoundedDefault) ?_)
  have hbdd : IsBoundedUnder (· ≥ ·) atTop (fun n ↦ ‖u_seq n‖ ^ 2) :=
    Filter.isBoundedUnder_of ⟨0, fun n ↦ sq_nonneg _⟩
  filter_upwards [eventually_lt_of_lt_liminf hdiv_lt (hu := hbdd)] with n hn
  have hmul : r ≤ c * ‖u_seq n‖ ^ 2 := ((div_lt_iff₀ hc).mp hn).le.trans_eq (mul_comm _ c)
  exact EReal.coe_le_coe_iff.mpr hmul

private lemma exists_isMinOn_ensemble_aux
    {U : Submodule ℝ ControlSpace} (hU : IsClosed (U : Set ControlSpace))
    {α : ℝ} (hα : 0 < α) (err : ControlSpace → ℝ)
    (herr_nn : ∀ v : ControlSpace, 0 ≤ err v)
    (herr_wlsc : ∀ {v_seq : ℕ → ControlSpace} {v : ControlSpace},
      Tendsto (fun n ↦ toWeakSpace ℝ ControlSpace (v_seq n)) atTop
        (𝓝 (toWeakSpace ℝ ControlSpace v)) →
      Tendsto (fun n ↦ err (v_seq n)) atTop (𝓝 (err v))) :
    ∃ u_star : U, IsMinOn
      (fun u : U ↦ (α / 2) * ‖(u : ControlSpace)‖ ^ 2 + err (u : ControlSpace))
      Set.univ u_star := by
  have hcomp : CompleteSpace U := hU.completeSpace_coe
  let φ : U → EReal := fun u ↦
    (((α / 2) * ‖(u : ControlSpace)‖ ^ 2 + err (u : ControlSpace) : ℝ) : EReal)
  have hwlsc : TauCeti.IsWeakSeqLowerSemicontinuousOn φ Set.univ := by
    rw [TauCeti.isWeakSeqLowerSemicontinuousOn_iff]
    intro u₀ _ u_seq _ hweak
    have hweak_ctrl := tendsto_toWeakSpace_coe_of_tendsto_toWeakSpace hweak
    have hquad : (((α / 2) * ‖(u₀ : ControlSpace)‖ ^ 2 : ℝ) : EReal) ≤
        liminf (fun n ↦ (((α / 2) * ‖(u_seq n : ControlSpace)‖ ^ 2 : ℝ) : EReal)) atTop :=
      scale_sq_norm_le_liminf_ereal (half_pos hα) hweak_ctrl
    have herr_lim : Tendsto (fun n ↦ (err (u_seq n : ControlSpace) : EReal)) atTop
        (𝓝 (err (u₀ : ControlSpace) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp (herr_wlsc hweak_ctrl)
    calc φ u₀
      _ = (((α / 2) * ‖(u₀ : ControlSpace)‖ ^ 2 : ℝ) : EReal) +
            (err (u₀ : ControlSpace) : EReal) := by simp [φ, EReal.coe_add]
      _ ≤ liminf (fun n ↦ (((α / 2) * ‖(u_seq n : ControlSpace)‖ ^ 2 : ℝ) : EReal)) atTop +
            liminf (fun n ↦ (err (u_seq n : ControlSpace) : EReal)) atTop := by
          rw [herr_lim.liminf_eq]
          gcongr
      _ ≤ liminf (fun n ↦ (((α / 2) * ‖(u_seq n : ControlSpace)‖ ^ 2 : ℝ) : EReal) +
            (err (u_seq n : ControlSpace) : EReal)) atTop := EReal.le_liminf_add
      _ = liminf (fun n ↦ φ (u_seq n)) atTop := by
          refine liminf_congr (Eventually.of_forall fun n ↦ ?_)
          simp [φ, EReal.coe_add]
  have hcoerc : TauCeti.IsNormCoerciveOn φ Set.univ :=
    (TauCeti.isNormCoercive_of_rpow_norm_le (half_pos hα) (by norm_num : (1 : ℝ) ≤ 2) (β := 0)
      fun u ↦ by
        rw [sub_zero, EReal.coe_le_coe_iff, Submodule.norm_coe, Real.rpow_two]
        exact le_add_of_nonneg_right (a := (α / 2) * ‖u‖ ^ 2)
          (herr_nn (u : ControlSpace))).isNormCoerciveOn Set.univ
  obtain ⟨u_star, -, hmin_ereal, -⟩ := TauCeti.exists_isMinOn_of_isWeakSeqLowerSemicontinuousOn
    TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace Set.univ_nonempty
    TauCeti.isWeakSeqClosed_univ hwlsc (Or.inr hcoerc)
  exact ⟨u_star, fun u hu ↦ EReal.coe_le_coe_iff.mp (hmin_ereal hu)⟩

/-- Attainment of global minimizers for the continuous ensemble control functional
$\mathcal{J}^\alpha$ on any closed subspace $\mathcal{U} \subseteq L^2([0, 1], \mathbb{R}^3)$
for every $\alpha > 0$. -/
theorem exists_isMinOn_contEnsembleFunctional
    {U : Submodule ℝ ControlSpace} (hU : IsClosed (U : Set ControlSpace))
    (ψ₀ ψ₁ : C(Torus1, ℂ)) {α : ℝ} (hα : 0 < α) :
    ∃ u_star : U, IsMinOn (contEnsembleFunctional U ψ₀ ψ₁ α) Set.univ u_star :=
  exists_isMinOn_ensemble_aux hU hα (contTransferErr ψ₀ ψ₁)
    (fun _ ↦ transferErrMeasure_nonneg _ _ _ _)
    (fun hweak ↦ tendsto_contTransferErr_of_weak ψ₀ ψ₁ hweak)

/-- Attainment of global minimizers for the spatially discretized ensemble control functional
$\mathcal{J}_{N+1}^\alpha$ on any closed subspace $\mathcal{U} \subseteq L^2([0, 1], \mathbb{R}^3)$
for every $\alpha > 0$ (`main.tex:401`). -/
theorem exists_isMinOn_discreteEnsembleFunctional (N : ℕ)
    {U : Submodule ℝ ControlSpace} (hU : IsClosed (U : Set ControlSpace))
    (ψ₀ ψ₁ : C(Torus1, ℂ)) {α : ℝ} (hα : 0 < α) :
    ∃ u_star : U, IsMinOn (discreteEnsembleFunctional (N + 1) U ψ₀ ψ₁ α) Set.univ u_star :=
  exists_isMinOn_ensemble_aux hU hα (discreteTransferErr (N + 1) ψ₀ ψ₁)
    (fun _ ↦ transferErrMeasure_nonneg _ _ _ _)
    (fun hweak ↦ tendsto_discreteTransferErr_constN_of_weak N ψ₀ ψ₁ hweak)

/-! ### 3. Theorem 3.2: $\Gamma$-Convergence and Strong Pre-Compactness of Minimizers -/

/-- Extended-real-valued representation of $\mathcal{J}^\alpha$ on `WeakSpace ℝ U`. -/
@[expose] def contEnsembleEReal (U : Submodule ℝ ControlSpace) (ψ₀ ψ₁ : C(Torus1, ℂ)) (α : ℝ)
    (w : WeakSpace ℝ U) : EReal :=
  (contEnsembleFunctional U ψ₀ ψ₁ α ((toWeakSpace ℝ U).symm w) : EReal)

/-- Extended-real-valued representation of $\mathcal{J}_N^\alpha$ on `WeakSpace ℝ U`. -/
@[expose] def discreteEnsembleEReal (N : ℕ) (U : Submodule ℝ ControlSpace) (ψ₀ ψ₁ : C(Torus1, ℂ))
    (α : ℝ) (w : WeakSpace ℝ U) : EReal :=
  (discreteEnsembleFunctional N U ψ₀ ψ₁ α ((toWeakSpace ℝ U).symm w) : EReal)

/-- Explicit definition of `contEnsembleEReal`. -/
theorem contEnsembleEReal_def (U : Submodule ℝ ControlSpace) (ψ₀ ψ₁ : C(Torus1, ℂ)) (α : ℝ)
    (w : WeakSpace ℝ U) :
    contEnsembleEReal U ψ₀ ψ₁ α w =
      (contEnsembleFunctional U ψ₀ ψ₁ α ((toWeakSpace ℝ U).symm w) : EReal) := rfl

/-- Explicit definition of `discreteEnsembleEReal`. -/
theorem discreteEnsembleEReal_def (N : ℕ) (U : Submodule ℝ ControlSpace) (ψ₀ ψ₁ : C(Torus1, ℂ))
    (α : ℝ) (w : WeakSpace ℝ U) :
    discreteEnsembleEReal N U ψ₀ ψ₁ α w =
      (discreteEnsembleFunctional N U ψ₀ ψ₁ α ((toWeakSpace ℝ U).symm w) : EReal) := rfl

/-- Evaluation of `contEnsembleEReal` on `toWeakSpace ℝ U u`. -/
@[simp]
theorem contEnsembleEReal_toWeakSpace (U : Submodule ℝ ControlSpace) (ψ₀ ψ₁ : C(Torus1, ℂ))
    (α : ℝ) (u : U) :
    contEnsembleEReal U ψ₀ ψ₁ α (toWeakSpace ℝ U u) =
      (contEnsembleFunctional U ψ₀ ψ₁ α u : EReal) := by
  simp [contEnsembleEReal_def]

/-- Evaluation of `discreteEnsembleEReal` on `toWeakSpace ℝ U u`. -/
@[simp]
theorem discreteEnsembleEReal_toWeakSpace (N : ℕ) (U : Submodule ℝ ControlSpace)
    (ψ₀ ψ₁ : C(Torus1, ℂ)) (α : ℝ) (u : U) :
    discreteEnsembleEReal N U ψ₀ ψ₁ α (toWeakSpace ℝ U u) =
      (discreteEnsembleFunctional N U ψ₀ ψ₁ α u : EReal) := by
  simp [discreteEnsembleEReal_def]

/-- **Theorem 3.2 (part 1, $\Gamma$-convergence in weak-$L^2$)**: for every $\alpha > 0$ and
every closed subspace $\mathcal{U} \subseteq L^2([0, 1], \mathbb{R}^3)$, the spatially
discretized functionals $(\mathcal{J}_{N+1}^\alpha)_{N \ge 0}$ $\Gamma$-converge to
$\mathcal{J}^\alpha$ with respect to the weak topology on $\mathcal{U}$ (Theorem 3.2). -/
theorem tendstoGamma_discreteEnsembleEReal
    (U : Submodule ℝ ControlSpace)
    (ψ₀ ψ₁ : C(Torus1, ℂ)) {α : ℝ} (hα : 0 < α) :
    TauCeti.TendstoGamma (fun N ↦ discreteEnsembleEReal (N + 1) U ψ₀ ψ₁ α)
      (contEnsembleEReal U ψ₀ ψ₁ α) where
  le_liminf w_lim w_seq hw := by
    let u_seq : ℕ → U := fun n ↦ (toWeakSpace ℝ U).symm (w_seq n)
    let u : U := (toWeakSpace ℝ U).symm w_lim
    have hu_weak : Tendsto (fun n ↦ toWeakSpace ℝ U (u_seq n)) atTop (𝓝 (toWeakSpace ℝ U u)) := by
      simpa only [u_seq, u, LinearEquiv.apply_symm_apply] using hw
    have hu_ctrl : Tendsto (fun n ↦ toWeakSpace ℝ ControlSpace (u_seq n : ControlSpace)) atTop
        (𝓝 (toWeakSpace ℝ ControlSpace (u : ControlSpace))) :=
      tendsto_toWeakSpace_coe_of_tendsto_toWeakSpace hu_weak
    have hquad : (((α / 2) * ‖(u : ControlSpace)‖ ^ 2 : ℝ) : EReal) ≤
        liminf (fun n ↦ (((α / 2) * ‖(u_seq n : ControlSpace)‖ ^ 2 : ℝ) : EReal)) atTop :=
      scale_sq_norm_le_liminf_ereal (half_pos hα) hu_ctrl
    have herr_lim : Tendsto (fun n ↦ (discreteTransferErr (n + 1) ψ₀ ψ₁ (u_seq n) : EReal))
        atTop (𝓝 (contTransferErr ψ₀ ψ₁ (u : ControlSpace) : EReal)) :=
      (continuous_coe_real_ereal.tendsto _).comp
        (tendsto_discreteTransferErr_of_weak ψ₀ ψ₁ hu_ctrl)
    calc contEnsembleEReal U ψ₀ ψ₁ α w_lim
      _ = (((α / 2) * ‖(u : ControlSpace)‖ ^ 2 : ℝ) : EReal) +
            (contTransferErr ψ₀ ψ₁ (u : ControlSpace) : EReal) := by
          simp only [contEnsembleEReal_def, contEnsembleFunctional_def, u, EReal.coe_add]
      _ ≤ liminf (fun n ↦ (((α / 2) * ‖(u_seq n : ControlSpace)‖ ^ 2 : ℝ) : EReal)) atTop +
            liminf (fun n ↦ (discreteTransferErr (n + 1) ψ₀ ψ₁ (u_seq n) : EReal)) atTop := by
          rw [herr_lim.liminf_eq]
          gcongr
      _ ≤ liminf (fun n ↦ (((α / 2) * ‖(u_seq n : ControlSpace)‖ ^ 2 : ℝ) : EReal) +
            (discreteTransferErr (n + 1) ψ₀ ψ₁ (u_seq n) : EReal)) atTop := EReal.le_liminf_add
      _ = liminf (fun n ↦ discreteEnsembleEReal (n + 1) U ψ₀ ψ₁ α (w_seq n)) atTop := by
          refine liminf_congr (Eventually.of_forall fun n ↦ ?_)
          simp only [discreteEnsembleEReal_def, discreteEnsembleFunctional_def, u_seq,
            EReal.coe_add]
  exists_tendsto_limsup_le w := by
    let u : U := (toWeakSpace ℝ U).symm w
    refine ⟨fun _ ↦ w, tendsto_const_nhds, ?_⟩
    have hreal_lim : Tendsto (fun n ↦ discreteEnsembleFunctional (n + 1) U ψ₀ ψ₁ α u) atTop
        (𝓝 (contEnsembleFunctional U ψ₀ ψ₁ α u)) := by
      have herr := tendsto_discreteTransferErr_of_weak (u_seq := fun _ ↦ (u : ControlSpace))
        (u := (u : ControlSpace)) ψ₀ ψ₁ tendsto_const_nhds
      simpa only [discreteEnsembleFunctional_def, contEnsembleFunctional_def] using
        herr.const_add ((α / 2) * ‖(u : ControlSpace)‖ ^ 2)
    have hlim : Tendsto (fun n ↦ discreteEnsembleEReal (n + 1) U ψ₀ ψ₁ α w) atTop
        (𝓝 (contEnsembleEReal U ψ₀ ψ₁ α w)) :=
      (continuous_coe_real_ereal.tendsto _).comp hreal_lim
    exact hlim.limsup_eq.le

private lemma tendsto_strong_of_tendsto_weak_of_tendsto_norm_sq {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] {v_seq : ℕ → E} {v₀ : E}
    (hweak : Tendsto (fun k ↦ toWeakSpace ℝ E (v_seq k)) atTop (𝓝 (toWeakSpace ℝ E v₀)))
    (hnorm : Tendsto (fun k ↦ ‖v_seq k‖ ^ 2) atTop (𝓝 (‖v₀‖ ^ 2))) :
    Tendsto v_seq atTop (𝓝 v₀) := by
  have hinner : Tendsto (fun k ↦ ⟪v_seq k, v₀⟫_ℝ) atTop (𝓝 (‖v₀‖ ^ 2)) := by
    rw [TauCeti.tendsto_toWeakSpace_iff_forall_eval_tendsto] at hweak
    have h0 := hweak (InnerProductSpace.toDual ℝ E v₀)
    simpa only [InnerProductSpace.toDual_apply_apply, real_inner_comm,
      real_inner_self_eq_norm_sq] using h0
  have hdist_sq : Tendsto (fun k ↦ ‖v_seq k - v₀‖ ^ 2) atTop (𝓝 0) := by
    have hrew : (fun k ↦ ‖v_seq k - v₀‖ ^ 2) =
        fun k ↦ ‖v_seq k‖ ^ 2 - 2 * ⟪v_seq k, v₀⟫_ℝ + ‖v₀‖ ^ 2 := by
      ext k
      rw [← real_inner_self_eq_norm_sq, real_inner_sub_sub_self, real_inner_self_eq_norm_sq,
        real_inner_self_eq_norm_sq]
    rw [hrew]
    have hcomb := (hnorm.sub (hinner.const_mul 2)).add_const (‖v₀‖ ^ 2)
    convert hcomb using 2
    ring
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hsqrt := (Real.continuous_sqrt.tendsto 0).comp hdist_sq
  rw [Real.sqrt_zero] at hsqrt
  exact hsqrt.congr fun k ↦ Real.sqrt_sq (norm_nonneg _)

private lemma isBounded_minimizer_subseq
    {U : Submodule ℝ ControlSpace}
    (ψ₀ ψ₁ : C(Torus1, ℂ)) {α : ℝ} (hα : 0 < α)
    {u_star : ℕ → U}
    (hmin : ∀ N : ℕ, IsMinOn (discreteEnsembleFunctional (N + 1) U ψ₀ ψ₁ α) Set.univ (u_star N))
    (ν : ℕ → ℕ) :
    Bornology.IsBounded (Set.range fun k ↦ u_star (ν k)) := by
  have herr0_tend : Tendsto (fun N ↦ discreteTransferErr (N + 1) ψ₀ ψ₁ (0 : ControlSpace)) atTop
      (𝓝 (contTransferErr ψ₀ ψ₁ (0 : ControlSpace))) :=
    tendsto_discreteTransferErr_of_weak ψ₀ ψ₁ tendsto_const_nhds
  obtain ⟨M₀, hM₀⟩ := isBounded_iff_forall_norm_le.mp herr0_tend.cauchySeq.isBounded_range
  rw [isBounded_iff_forall_norm_le]
  refine ⟨Real.sqrt (M₀ / (α / 2)), ?_⟩
  rintro _ ⟨k, rfl⟩
  have hle0 := isMinOn_iff.mp (hmin (ν k)) (0 : U) (mem_univ (0 : U))
  rw [discreteEnsembleFunctional_def, discreteEnsembleFunctional_def] at hle0
  simp only [ZeroMemClass.coe_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, mul_zero, zero_add] at hle0
  have hnn := transferErrMeasure_nonneg (empiricalLatticeMeasure (ν k + 1)) ψ₀ ψ₁
    (u_star (ν k) : ControlSpace)
  rw [← discreteTransferErr_def] at hnn
  have hM_le : discreteTransferErr (ν k + 1) ψ₀ ψ₁ (0 : ControlSpace) ≤ M₀ :=
    (le_abs_self _).trans (hM₀ _ (mem_range_self (ν k)))
  have hsq_le : ‖u_star (ν k)‖ ^ 2 ≤ M₀ / (α / 2) := by
    rw [le_div_iff₀ (half_pos hα), mul_comm]
    change (α / 2) * ‖(u_star (ν k) : ControlSpace)‖ ^ 2 ≤ M₀
    linarith
  exact Real.le_sqrt_of_sq_le hsq_le

private lemma isMinOn_discreteEnsembleEReal_of_isMinOn
    {U : Submodule ℝ ControlSpace} (ψ₀ ψ₁ : C(Torus1, ℂ)) (α : ℝ) (N : ℕ) {u : U}
    (hu : IsMinOn (discreteEnsembleFunctional (N + 1) U ψ₀ ψ₁ α) Set.univ u) :
    IsMinOn (discreteEnsembleEReal (N + 1) U ψ₀ ψ₁ α) Set.univ (toWeakSpace ℝ U u) := by
  refine isMinOn_iff.mpr fun w _ ↦ ?_
  rw [discreteEnsembleEReal_toWeakSpace, discreteEnsembleEReal_def, EReal.coe_le_coe_iff]
  exact isMinOn_iff.mp hu ((toWeakSpace ℝ U).symm w) (mem_univ _)

private lemma isMinOn_contEnsembleFunctional_of_isMinOn_ereal
    {U : Submodule ℝ ControlSpace} (ψ₀ ψ₁ : C(Torus1, ℂ)) (α : ℝ) {u : U}
    (hu : IsMinOn (contEnsembleEReal U ψ₀ ψ₁ α) Set.univ (toWeakSpace ℝ U u)) :
    IsMinOn (contEnsembleFunctional U ψ₀ ψ₁ α) Set.univ u := by
  refine isMinOn_iff.mpr fun v _ ↦ ?_
  have h := isMinOn_iff.mp hu (toWeakSpace ℝ U v) (mem_univ _)
  rw [contEnsembleEReal_toWeakSpace, contEnsembleEReal_toWeakSpace, EReal.coe_le_coe_iff] at h
  exact h

private lemma subseq_convergent_minimizer_data
    {U : Submodule ℝ ControlSpace} (hU : IsClosed (U : Set ControlSpace))
    (ψ₀ ψ₁ : C(Torus1, ℂ)) {α : ℝ} (hα : 0 < α)
    {u_star : ℕ → U}
    (hmin : ∀ N : ℕ, IsMinOn (discreteEnsembleFunctional (N + 1) U ψ₀ ψ₁ α) Set.univ (u_star N))
    {ν : ℕ → ℕ} (hν : StrictMono ν) :
    ∃ (u₀ : U) (σ : ℕ → ℕ), StrictMono σ ∧
      IsMinOn (contEnsembleFunctional U ψ₀ ψ₁ α) Set.univ u₀ ∧
      Tendsto (fun k ↦ (u_star (ν (σ k)) : ControlSpace)) atTop (𝓝 (u₀ : ControlSpace)) ∧
      Tendsto (fun k ↦ discreteEnsembleFunctional (ν (σ k) + 1) U ψ₀ ψ₁ α (u_star (ν (σ k))))
        atTop (𝓝 (contEnsembleFunctional U ψ₀ ψ₁ α u₀)) := by
  have hcomp : CompleteSpace U := hU.completeSpace_coe
  have hbdd := isBounded_minimizer_subseq ψ₀ ψ₁ hα hmin ν
  obtain ⟨u₀, σ, hσ, hweak⟩ := TauCeti.tendsto_subseq_toWeakSpace_of_isCompact_closure
    (TauCeti.isCompact_closure_toWeakSpace_of_isBounded
      TauCeti.surjective_inclusionInDoubleDual_of_innerProductSpace hbdd)
    (fun k ↦ mem_range_self k)
  let φ : ℕ → ℕ := fun k ↦ ν (σ k)
  have hφ : StrictMono φ := hν.comp hσ
  have hu₀_min_ereal : IsMinOn (contEnsembleEReal U ψ₀ ψ₁ α) Set.univ (toWeakSpace ℝ U u₀) :=
    (tendstoGamma_discreteEnsembleEReal U ψ₀ ψ₁ hα).isMinOn_of_tendsto
      (fun N ↦ isMinOn_discreteEnsembleEReal_of_isMinOn ψ₀ ψ₁ α N (hmin N))
      hφ.tendsto_atTop hweak
  have hu₀_min : IsMinOn (contEnsembleFunctional U ψ₀ ψ₁ α) Set.univ u₀ :=
    isMinOn_contEnsembleFunctional_of_isMinOn_ereal ψ₀ ψ₁ α hu₀_min_ereal
  have hγ_sub := (tendstoGamma_discreteEnsembleEReal U ψ₀ ψ₁ hα).comp hφ.tendsto_atTop
  have h_upper_tend : Tendsto (fun k ↦ discreteEnsembleFunctional (φ k + 1) U ψ₀ ψ₁ α u₀) atTop
      (𝓝 (contEnsembleFunctional U ψ₀ ψ₁ α u₀)) := by
    have h1 : Tendsto (fun k ↦ discreteTransferErr (φ k + 1) ψ₀ ψ₁ (u₀ : ControlSpace)) atTop
        (𝓝 (contTransferErr ψ₀ ψ₁ (u₀ : ControlSpace))) :=
      (tendsto_discreteTransferErr_of_weak ψ₀ ψ₁ tendsto_const_nhds).comp hφ.tendsto_atTop
    simpa only [discreteEnsembleFunctional_def, contEnsembleFunctional_def] using
      h1.const_add ((α / 2) * ‖(u₀ : ControlSpace)‖ ^ 2)
  have h_liminf_ereal : (contEnsembleFunctional U ψ₀ ψ₁ α u₀ : EReal) ≤
      liminf (fun k ↦ (discreteEnsembleFunctional (φ k + 1) U ψ₀ ψ₁ α (u_star (φ k)) : EReal))
        atTop := by
    have h := hγ_sub.le_liminf hweak
    simpa only [contEnsembleEReal_toWeakSpace, discreteEnsembleEReal_toWeakSpace] using h
  have h_energy_tend :
      Tendsto (fun k ↦ discreteEnsembleFunctional (φ k + 1) U ψ₀ ψ₁ α (u_star (φ k))) atTop
        (𝓝 (contEnsembleFunctional U ψ₀ ψ₁ α u₀)) := by
    have h_ereal_tend :
        Tendsto (fun k ↦ (discreteEnsembleFunctional (φ k + 1) U ψ₀ ψ₁ α (u_star (φ k)) : EReal))
          atTop (𝓝 (contEnsembleFunctional U ψ₀ ψ₁ α u₀ : EReal)) := by
      refine tendsto_of_le_liminf_of_limsup_le h_liminf_ereal ?_
      calc limsup (fun k ↦ (discreteEnsembleFunctional (φ k + 1) U ψ₀ ψ₁ α
            (u_star (φ k)) : EReal)) atTop
        _ ≤ limsup (fun k ↦ (discreteEnsembleFunctional (φ k + 1) U ψ₀ ψ₁ α u₀ : EReal)) atTop :=
            limsup_le_limsup (Eventually.of_forall fun k ↦
              EReal.coe_le_coe_iff.mpr (isMinOn_iff.mp (hmin (φ k)) u₀ (mem_univ u₀)))
        _ = (contEnsembleFunctional U ψ₀ ψ₁ α u₀ : EReal) :=
            ((continuous_coe_real_ereal.tendsto _).comp h_upper_tend).limsup_eq
    exact EReal.tendsto_coe.mp h_ereal_tend
  have h_err_tend :
      Tendsto (fun k ↦ discreteTransferErr (φ k + 1) ψ₀ ψ₁ (u_star (φ k) : ControlSpace)) atTop
        (𝓝 (contTransferErr ψ₀ ψ₁ (u₀ : ControlSpace))) := by
    have hμ_sub : ∀ h : C(Torus1, ℝ),
        Tendsto (fun k ↦ ∫ x, h x ∂empiricalLatticeMeasure (φ k + 1)) atTop
          (𝓝 (∫ x, h x ∂(AddCircle.haarAddCircle : Measure Torus1))) := fun h ↦
      (tendsto_integral_empiricalLatticeMeasure h).comp hφ.tendsto_atTop
    exact tendsto_transferErrMeasure_of_weak_measures hμ_sub ψ₀ ψ₁
      (tendsto_toWeakSpace_coe_of_tendsto_toWeakSpace hweak)
  have h_norm_sq_tend : Tendsto (fun k ↦ ‖u_star (φ k)‖ ^ 2) atTop (𝓝 (‖u₀‖ ^ 2)) := by
    have hsub := h_energy_tend.sub h_err_tend
    have hrew : (fun k ↦ discreteEnsembleFunctional (φ k + 1) U ψ₀ ψ₁ α (u_star (φ k)) -
        discreteTransferErr (φ k + 1) ψ₀ ψ₁ (u_star (φ k) : ControlSpace)) =
        fun k ↦ (α / 2) * ‖u_star (φ k)‖ ^ 2 := by
      ext k
      dsimp [discreteEnsembleFunctional]
      ring
    rw [hrew, contEnsembleFunctional_def, add_sub_cancel_right, Submodule.norm_coe] at hsub
    have hdiv := hsub.const_mul ((α / 2)⁻¹)
    have hα2 : α / 2 ≠ 0 := (half_pos hα).ne'
    simpa only [inv_mul_cancel_left₀ hα2] using hdiv
  have hstrong_U : Tendsto (fun k ↦ u_star (φ k)) atTop (𝓝 u₀) :=
    tendsto_strong_of_tendsto_weak_of_tendsto_norm_sq hweak h_norm_sq_tend
  exact ⟨u₀, σ, hσ, hu₀_min, (continuous_subtype_val.tendsto u₀).comp hstrong_U, h_energy_tend⟩

/-- **Theorem 3.2 (part 2a, arbitrary-subsequence strong $L^2$ extraction)**: for every
$\alpha > 0$, every sequence $(u_N^\star)_{N \ge 1} \subset \mathcal{U}$ of minimizers of
$\mathcal{J}_N^\alpha$, and every strictly increasing index subsequence $\nu$, there exists a
further subsequence $(u_{\nu(\sigma(k))}^\star)_{k \ge 1}$ converging strongly in $L^2$ to some
$u_0 \in \mathcal{U}$ (Theorem 3.2, `main.tex:415`). -/
theorem strictMono_strong_subseq_of_isMinOn_discreteEnsembleFunctional
    {U : Submodule ℝ ControlSpace} (hU : IsClosed (U : Set ControlSpace))
    (ψ₀ ψ₁ : C(Torus1, ℂ)) {α : ℝ} (hα : 0 < α)
    {u_star : ℕ → U}
    (hmin : ∀ N : ℕ, IsMinOn (discreteEnsembleFunctional (N + 1) U ψ₀ ψ₁ α) Set.univ (u_star N))
    {ν : ℕ → ℕ} (hν : StrictMono ν) :
    ∃ (u₀ : U) (σ : ℕ → ℕ), StrictMono σ ∧
      Tendsto (fun k ↦ (u_star (ν (σ k)) : ControlSpace)) atTop (𝓝 (u₀ : ControlSpace)) := by
  obtain ⟨u₀, σ, hσ, -, hstrong, -⟩ :=
    subseq_convergent_minimizer_data hU ψ₀ ψ₁ hα hmin hν
  exact ⟨u₀, σ, hσ, hstrong⟩

/-- **Theorem 3.2 (part 2, strong $L^2$ pre-compactness of minimizers)**: for every
$\alpha > 0$ and every sequence $(u_N^\star)_{N \ge 1} \subset \mathcal{U}$ of minimizers of
$\mathcal{J}_N^\alpha$, the set $\{u_N^\star : N \ge 1\}$ is $L^2$-strongly pre-compact
(`IsCompact (closure (Set.range ...))`) (Theorem 3.2, `main.tex:415`). -/
theorem isCompact_closure_of_isMinOn_discreteEnsembleFunctional
    {U : Submodule ℝ ControlSpace} (hU : IsClosed (U : Set ControlSpace))
    (ψ₀ ψ₁ : C(Torus1, ℂ)) {α : ℝ} (hα : 0 < α)
    {u_star : ℕ → U}
    (hmin : ∀ N : ℕ, IsMinOn (discreteEnsembleFunctional (N + 1) U ψ₀ ψ₁ α) Set.univ (u_star N)) :
    IsCompact (closure (Set.range fun N ↦ (u_star N : ControlSpace))) := by
  refine isCompact_iff_isSeqCompact.mpr fun y hy ↦ ?_
  let S : Set ControlSpace := Set.range fun N ↦ (u_star N : ControlSpace)
  have hex : ∀ k : ℕ, ∃ m : ℕ,
      dist (y k) (u_star m : ControlSpace) < 1 / ((k : ℝ) + 1) := fun k ↦ by
    obtain ⟨x, ⟨m, rfl⟩, hdx⟩ :=
      Metric.mem_closure_iff.mp (hy k) (1 / ((k : ℝ) + 1)) (by positivity)
    exact ⟨m, hdx⟩
  choose m hm using hex
  have hinv_tend : Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((k : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  by_cases hfreq : ∃ n₀ : ℕ, ∃ᶠ k in atTop, m k = n₀
  · obtain ⟨n₀, hn₀⟩ := hfreq
    obtain ⟨φ, hφ_mono, hφ_eq⟩ := extraction_of_frequently_atTop hn₀
    have h_dist : Tendsto (fun k ↦ dist (y (φ k)) (u_star n₀ : ControlSpace)) atTop (𝓝 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hinv_tend.comp hφ_mono.tendsto_atTop) (fun _ ↦ dist_nonneg) fun k ↦ ?_
      rw [← hφ_eq k]
      exact (hm (φ k)).le
    exact ⟨(u_star n₀ : ControlSpace), subset_closure ⟨n₀, rfl⟩, φ, hφ_mono,
      tendsto_iff_dist_tendsto_zero.mpr h_dist⟩
  · push Not at hfreq
    have hm_tend : Tendsto m atTop atTop := by
      rw [tendsto_atTop_atTop]
      intro b
      induction b with
      | zero => exact ⟨0, fun _ _ ↦ Nat.zero_le _⟩
      | succ b ih =>
          obtain ⟨K₁, hK₁⟩ := ih
          obtain ⟨K₂, hK₂⟩ := eventually_atTop.mp (hfreq b)
          refine ⟨max K₁ K₂, fun k hk ↦ ?_⟩
          have h1 : b ≤ m k := hK₁ k (le_of_max_le_left hk)
          have h2 : m k ≠ b := hK₂ k (le_of_max_le_right hk)
          omega
    obtain ⟨η, hη_mono, hmη_mono⟩ := strictMono_subseq_of_tendsto_atTop hm_tend
    obtain ⟨u₀, σ, hσ_mono, -, hstrong, -⟩ :=
      subseq_convergent_minimizer_data hU ψ₀ ψ₁ hα hmin hmη_mono
    let φ : ℕ → ℕ := fun k ↦ η (σ k)
    have hφ_mono : StrictMono φ := hη_mono.comp hσ_mono
    have h_dist : Tendsto (fun k ↦ dist (u_star (m (φ k)) : ControlSpace) (y (φ k))) atTop
        (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (hinv_tend.comp hφ_mono.tendsto_atTop) (fun _ ↦ dist_nonneg) fun k ↦ by
          rw [dist_comm]
          exact (hm (φ k)).le
    have hy_tend : Tendsto (fun k ↦ y (φ k)) atTop (𝓝 (u₀ : ControlSpace)) :=
      hstrong.congr_dist h_dist
    have hu₀_mem : (u₀ : ControlSpace) ∈ closure S :=
      mem_closure_of_tendsto hstrong (Eventually.of_forall fun k ↦ ⟨m (φ k), rfl⟩)
    exact ⟨(u₀ : ControlSpace), hu₀_mem, φ, hφ_mono, hy_tend⟩

/-- **Theorem 3.2 (part 2b, strongly convergent subsequence of minimizers)**: for every
$\alpha > 0$, any sequence $(u_N^\star)_{N \ge 1} \subset \mathcal{U}$ of minimizers of
$\mathcal{J}_N^\alpha$ admits a strongly $L^2$-convergent subsequence in $\mathcal{U}$
(corollary of `isCompact_closure_of_isMinOn_discreteEnsembleFunctional`, `main.tex:415`). -/
theorem exists_strong_subseq_of_isMinOn_discreteEnsembleFunctional
    {U : Submodule ℝ ControlSpace} (hU : IsClosed (U : Set ControlSpace))
    (ψ₀ ψ₁ : C(Torus1, ℂ)) {α : ℝ} (hα : 0 < α)
    {u_star : ℕ → U}
    (hmin : ∀ N : ℕ, IsMinOn (discreteEnsembleFunctional (N + 1) U ψ₀ ψ₁ α) Set.univ (u_star N)) :
    ∃ (u₀ : U) (φ : ℕ → ℕ), StrictMono φ ∧
      Tendsto (fun k ↦ (u_star (φ k) : ControlSpace)) atTop (𝓝 (u₀ : ControlSpace)) := by
  obtain ⟨u₀, σ, hσ, -, hstrong, -⟩ :=
    subseq_convergent_minimizer_data hU ψ₀ ψ₁ hα hmin strictMono_id
  exact ⟨u₀, σ, hσ, hstrong⟩

/-- **Theorem 3.2 (part 3, optimality of strong cluster points)**: any strong $L^2$-limit
$u^\star$ of a subsequence $(u_{N_j}^\star)_{j \ge 1}$ of minimizers of $\mathcal{J}_{N_j}^\alpha$
is a global minimizer of $\mathcal{J}^\alpha$ on $\mathcal{U}$ (Theorem 3.2, `main.tex:416`). -/
theorem isMinOn_contEnsembleFunctional_of_tendsto_strong
    (U : Submodule ℝ ControlSpace)
    (ψ₀ ψ₁ : C(Torus1, ℂ)) {α : ℝ} (hα : 0 < α)
    {u_star : ℕ → U}
    (hmin : ∀ N : ℕ, IsMinOn (discreteEnsembleFunctional (N + 1) U ψ₀ ψ₁ α) Set.univ (u_star N))
    {N_j : ℕ → ℕ} (hNj : Tendsto N_j atTop atTop) {u₀ : U}
    (hstrong : Tendsto (fun j ↦ (u_star (N_j j) : ControlSpace)) atTop (𝓝 (u₀ : ControlSpace))) :
    IsMinOn (contEnsembleFunctional U ψ₀ ψ₁ α) Set.univ u₀ := by
  have hstrong_U : Tendsto (fun j ↦ u_star (N_j j)) atTop (𝓝 u₀) :=
    tendsto_subtype_rng.mpr hstrong
  have hweak_U : Tendsto (fun j ↦ toWeakSpace ℝ U (u_star (N_j j))) atTop
      (𝓝 (toWeakSpace ℝ U u₀)) :=
    ((toWeakSpaceCLM ℝ U).continuous.tendsto u₀).comp hstrong_U
  have hu₀_min_ereal : IsMinOn (contEnsembleEReal U ψ₀ ψ₁ α) Set.univ (toWeakSpace ℝ U u₀) :=
    (tendstoGamma_discreteEnsembleEReal U ψ₀ ψ₁ hα).isMinOn_of_tendsto
      (fun N ↦ isMinOn_discreteEnsembleEReal_of_isMinOn ψ₀ ψ₁ α N (hmin N)) hNj hweak_U
  exact isMinOn_contEnsembleFunctional_of_isMinOn_ereal ψ₀ ψ₁ α hu₀_min_ereal

/-- **Theorem 3.2 (part 4, convergence of minimum values)**: along any sequence of discrete
minimizers $u_{N+1}^\star \in \arg\min_{\mathcal{U}} \mathcal{J}_{N+1}^\alpha$, both
$\mathcal{J}_{N+1}^\alpha(u_{N+1}^\star)$ and $\inf_{\mathcal{U}} \mathcal{J}_{N+1}^\alpha$
converge to the attained minimum value $\min_{\mathcal{U}} \mathcal{J}^\alpha$
(Theorem 3.2, `main.tex:418–423`). -/
theorem tendsto_discreteEnsembleFunctional_min
    {U : Submodule ℝ ControlSpace} (hU : IsClosed (U : Set ControlSpace))
    (ψ₀ ψ₁ : C(Torus1, ℂ)) {α : ℝ} (hα : 0 < α)
    {u_star : ℕ → U}
    (hmin : ∀ N : ℕ, IsMinOn (discreteEnsembleFunctional (N + 1) U ψ₀ ψ₁ α) Set.univ (u_star N)) :
    Tendsto (fun N ↦ discreteEnsembleFunctional (N + 1) U ψ₀ ψ₁ α (u_star N)) atTop
      (𝓝 (sInf (Set.range (contEnsembleFunctional U ψ₀ ψ₁ α)))) ∧
    Tendsto (fun N ↦ sInf (Set.range (discreteEnsembleFunctional (N + 1) U ψ₀ ψ₁ α))) atTop
      (𝓝 (sInf (Set.range (contEnsembleFunctional U ψ₀ ψ₁ α)))) := by
  set m := sInf (Set.range (contEnsembleFunctional U ψ₀ ψ₁ α))
  have hmin_eq_m : ∀ u₀ : U, IsMinOn (contEnsembleFunctional U ψ₀ ψ₁ α) Set.univ u₀ →
      contEnsembleFunctional U ψ₀ ψ₁ α u₀ = m := fun u₀ hu₀ ↦ by
    have hbdd : BddBelow (Set.range (contEnsembleFunctional U ψ₀ ψ₁ α)) :=
      ⟨contEnsembleFunctional U ψ₀ ψ₁ α u₀,
        by rintro _ ⟨v, rfl⟩; exact isMinOn_iff.mp hu₀ v (mem_univ v)⟩
    exact le_antisymm
      (le_csInf (Set.range_nonempty _)
        (by rintro _ ⟨v, rfl⟩; exact isMinOn_iff.mp hu₀ v (mem_univ v)))
      (csInf_le hbdd ⟨u₀, rfl⟩)
  have hval_tend :
      Tendsto (fun N ↦ discreteEnsembleFunctional (N + 1) U ψ₀ ψ₁ α (u_star N)) atTop (𝓝 m) := by
    refine tendsto_of_subseq_tendsto fun ν hν ↦ ?_
    obtain ⟨η, hη, hνη⟩ := strictMono_subseq_of_tendsto_atTop hν
    obtain ⟨u₀, σ, hσ, hu₀_min, -, h_energy_tend⟩ :=
      subseq_convergent_minimizer_data hU ψ₀ ψ₁ hα hmin hνη
    rw [hmin_eq_m u₀ hu₀_min] at h_energy_tend
    exact ⟨η ∘ σ, h_energy_tend⟩
  have hinf_eq : ∀ N : ℕ,
      sInf (Set.range (discreteEnsembleFunctional (N + 1) U ψ₀ ψ₁ α)) =
        discreteEnsembleFunctional (N + 1) U ψ₀ ψ₁ α (u_star N) := fun N ↦ by
    have hbdd : BddBelow (Set.range (discreteEnsembleFunctional (N + 1) U ψ₀ ψ₁ α)) :=
      ⟨discreteEnsembleFunctional (N + 1) U ψ₀ ψ₁ α (u_star N),
        by rintro _ ⟨v, rfl⟩; exact isMinOn_iff.mp (hmin N) v (mem_univ v)⟩
    exact le_antisymm
      (csInf_le hbdd ⟨u_star N, rfl⟩)
      (le_csInf (Set.range_nonempty _)
        (by rintro _ ⟨v, rfl⟩; exact isMinOn_iff.mp (hmin N) v (mem_univ v)))
  exact ⟨hval_tend, hval_tend.congr fun N ↦ (hinf_eq N).symm⟩

end Papers.arxiv_2503_14450

end
