module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Pierre Fouque, Tomoyuki Ichiba, Ka Lok
   Lam, "Feynman Formula for Discrete-time Quantum Walks", arXiv:2510.12038 (v2),
   https://arxiv.org/abs/2510.12038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_12038.ScalingLimit

import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Probability.Distributions.Exponential.Basic
import TauCeti.Probability.Distributions.Poisson.Basic
import TauCeti.Probability.Distributions.Poisson.Tail
import TauCeti.Probability.Renewal.Exponential.Basic
import TauCeti.Topology.ContinuousMap.ZeroAtInfty.Basic

/-!
# Chirality Counterexample, Joint Continuity, and Single-Jump Asymptotics

This file formalizes the chirality-omission counterexample for the integrated telegraph position at
initial chirality `z = -1`, joint space-time continuity of `quantumScalingSol` on `ℝ≥0 × ℝ` for
arbitrary `C₀(ℝ, ℂ)` profiles, the uniform single-jump conditional expectation identity, and the
small-step `0`/`1`/`≥ 2`-jump expansion with an explicit quadratic remainder bound, all proved
under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2510.12038».not_identDistrib_telegraphPos_neg_one_omitted_chirality`,
  `Papers.«arxiv-2510.12038».telegraphPos_neg_one_ne_omitted_chirality`: omitting `z = -1` in
  `telegraphPos N 0 (-1) 1` changes its probability distribution.
* `Papers.«arxiv-2510.12038».continuous_quantumScalingSol_space`,
  `Papers.«arxiv-2510.12038».continuous_quantumScalingSol_uncurry`: spatial and joint space-time
  continuity of `quantumScalingSol`.
* `Papers.«arxiv-2510.12038».quantumScalingSol_condExp_one_jump`: uniform single-jump conditional
  expectation identity over `[0, h]`.
* `Papers.«arxiv-2510.12038».quantumScalingSol_add_expansion`,
  `Papers.«arxiv-2510.12038».norm_quantumScalingSol_two_le_jump_le`: small-step decomposition into
  `0`, `1`, and `≥ 2` Poisson jumps and `O(h²)` bound on the multi-jump remainder.

## Source correspondence

Formalizes the chirality-omission counterexample for Lemma 4.1 and the probabilistic small-step
expansion in the proof of Proposition 4.3 in Section 4 of `arXiv:2510.12038v2`:
* Section 4, Lemma (`\label{cvgD3}`, `Section4.tex`, lines 15–19):
  `not_identDistrib_telegraphPos_neg_one_omitted_chirality`,
  `telegraphPos_neg_one_ne_omitted_chirality`.
* Section 4, Proposition proof (`\label{eqns: pde_proof_3}`, `Section4.tex`, lines 96–116):
  `continuous_quantumScalingSol_space`, `continuous_quantumScalingSol_uncurry`,
  `quantumScalingSol_condExp_one_jump`, `quantumScalingSol_add_expansion`,
  `norm_quantumScalingSol_two_le_jump_le`.

## Formalization notes

In `Section4.tex` lines 17–19 (`\label{cvgD3}`), omitting `z` in `Y_t = y - T_t` disagrees in law
with `telegraphPos N y z t = y - z T_t` when `z = -1`, as witnessed by
`telegraphPos_neg_one_ne_omitted_chirality`.
-/

public section

open scoped NNReal ENNReal Nat Topology ZeroAtInfty
open Filter MeasureTheory ProbabilityTheory Set
open TauCeti.Probability

namespace Papers.arxiv_2510_12038

/-! ### Chirality-omission counterexample at `z = -1` -/

private lemma telegraphProcess_eq_coe_of_count_eq_zero {Ω : Type*} {N : ℝ≥0 → Ω → ℕ}
    (hmono : ∀ ω, Monotone (fun t ↦ N t ω)) (t : ℝ≥0) {ω : Ω} (h0 : N t ω = 0) :
    telegraphProcess N t ω = (t : ℝ) := by
  rw [telegraphProcess_def]
  have hcongr : EqOn (fun s : ℝ ↦ (-1 : ℝ) ^ (N s.toNNReal ω)) (fun _ ↦ (1 : ℝ))
      (uIcc (0 : ℝ) (t : ℝ)) := fun s hs ↦ by
    rw [uIcc_of_le (NNReal.coe_nonneg t)] at hs
    simp [Nat.eq_zero_of_le_zero ((hmono ω (Real.toNNReal_le_iff_le_coe.mpr hs.2)).trans_eq h0)]
  rw [intervalIntegral.integral_congr hcongr]; simp

/-- Omitting the initial chirality factor `z = -1` in `telegraphPos N 0 (-1) 1` changes its
probability distribution for any càdlàg Poisson process of rate `lam` with
`exp (-(lam : ℝ)) > 1 / 2` (for example `lam = 1 / 4`). -/
theorem not_identDistrib_telegraphPos_neg_one_omitted_chirality {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (hlam : Real.exp (-(lam : ℝ)) > 1 / 2) :
    ¬ IdentDistrib (telegraphPos N 0 (-1) 1) (fun ω ↦ (0 : ℝ) - telegraphProcess N 1 ω) P P := by
  have _ := hN.isProbabilityMeasure
  intro hid
  let E₀ : Set Ω := N 1 ⁻¹' {0}
  have hE₀_m : MeasurableSet E₀ := hN.measurable_eval 1 (measurableSet_singleton 0)
  have hlaw1 : HasLaw (N 1) (poissonMeasure lam) P := by simpa using hN.hasLaw_eval 1
  have hP_E₀ : P.real E₀ = Real.exp (-(lam : ℝ)) := by
    rw [Measure.real, ← Measure.map_apply (hN.measurable_eval 1) (measurableSet_singleton 0),
      hlaw1.map_eq, ← Measure.real, poissonMeasure_real_singleton_zero]
  have hsub₁ : E₀ ⊆ telegraphPos N 0 (-1) 1 ⁻¹' {1} := fun ω hω ↦ by
    simp only [E₀, mem_preimage, mem_singleton_iff, telegraphPos_def] at hω ⊢
    rw [telegraphProcess_eq_coe_of_count_eq_zero hN.monotone 1 hω]; norm_num
  have hsub₂ : (fun ω ↦ (0 : ℝ) - telegraphProcess N 1 ω) ⁻¹' {1} ⊆ E₀ᶜ := fun ω hω hω0 ↦ by
    simp only [E₀, mem_preimage, mem_singleton_iff] at hω hω0
    rw [telegraphProcess_eq_coe_of_count_eq_zero hN.monotone 1 hω0] at hω; norm_num at hω
  have hle₁ : P.real E₀ ≤ P.real (telegraphPos N 0 (-1) 1 ⁻¹' {1}) :=
    measureReal_mono hsub₁ (measure_ne_top P _)
  have hle₂ : P.real ((fun ω ↦ (0 : ℝ) - telegraphProcess N 1 ω) ⁻¹' {1}) ≤ 1 - P.real E₀ :=
    (measureReal_mono hsub₂ (measure_ne_top P _)).trans_eq (probReal_compl_eq_one_sub hE₀_m)
  have hm1 : Measurable (telegraphPos N 0 (-1) 1) := by
    rw [funext (telegraphPos_def N 0 (-1) 1)]
    exact measurable_const.sub (measurable_const.mul (measurable_telegraphProcess hN 1))
  have hm2 : Measurable (fun ω ↦ (0 : ℝ) - telegraphProcess N 1 ω) :=
    measurable_const.sub (measurable_telegraphProcess hN 1)
  have heq_map : P (telegraphPos N 0 (-1) 1 ⁻¹' {1}) =
      P ((fun ω ↦ (0 : ℝ) - telegraphProcess N 1 ω) ⁻¹' {1}) := by
    rw [← Measure.map_apply hm1 (measurableSet_singleton 1),
      ← Measure.map_apply hm2 (measurableSet_singleton 1), hid.map_eq]
  have heq_real : P.real (telegraphPos N 0 (-1) 1 ⁻¹' {1}) =
      P.real ((fun ω ↦ (0 : ℝ) - telegraphProcess N 1 ω) ⁻¹' {1}) := by simp [Measure.real, heq_map]
  linarith

/-- Concrete canonical-space witness at `lam = 1 / 4`, `t = 1`, `y = 0`, `z = -1` showing that
`telegraphPos canPoissonCount 0 (-1) 1` and `0 - telegraphProcess canPoissonCount 1` do not share
the same probability distribution under `canPoissonMeasure (1 / 4)`. -/
theorem telegraphPos_neg_one_ne_omitted_chirality :
    ¬ IdentDistrib (telegraphPos canPoissonCount 0 (-1) 1)
      (fun ω ↦ (0 : ℝ) - telegraphProcess canPoissonCount 1 ω)
      (canPoissonMeasure (1 / 4)) (canPoissonMeasure (1 / 4)) := by
  refine not_identDistrib_telegraphPos_neg_one_omitted_chirality
    (isCadlagPoissonProcess_canPoissonCount (by norm_num : (0 : ℝ≥0) < 1 / 4)) ?_
  have h := Real.add_one_le_exp (-(1 / 4 : ℝ)); push_cast; linarith

/-! ### Joint continuity and uniform single-jump asymptotic expansion -/

private noncomputable def c0MaxNorm (f : ℤˣ → C₀(ℝ, ℂ)) : ℝ := max ‖f 1‖ ‖f (-1)‖

private lemma norm_c0_le_max (f : ℤˣ → C₀(ℝ, ℂ)) (w : ℤˣ) (u : ℝ) :
    ‖f w u‖ ≤ c0MaxNorm f := by
  rcases unitsInt_cases w with rfl | rfl
  · exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (f 1) u).trans (le_max_left _ _)
  · exact (ZeroAtInftyContinuousMap.norm_coe_le_norm (f (-1)) u).trans (le_max_right _ _)

private lemma c0MaxNorm_nonneg (f : ℤˣ → C₀(ℝ, ℂ)) : 0 ≤ c0MaxNorm f :=
  (norm_nonneg (f 1)).trans (le_max_left _ _)

private lemma norm_quantumScalingSol_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    ‖quantumScalingSol P N lam f t y z‖ ≤ Real.exp ((t : ℝ) * (lam : ℝ)) * c0MaxNorm f := by
  have _ := hN.isProbabilityMeasure
  rw [quantumScalingSol_def, norm_mul,
    show ((t : ℂ) * (lam : ℂ)) = (((t : ℝ) * (lam : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_exp_ofReal]
  refine mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le
  refine (norm_integral_le_of_norm_le_const (C := c0MaxNorm f) (Eventually.of_forall fun ω ↦ ?_)
    ).trans (by simp)
  rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  exact norm_c0_le_max f _ _

/-- Spatial continuity of `y ↦ quantumScalingSol P N lam f t y z` for any `f : ℤˣ → C₀(ℝ, ℂ)`. -/
theorem continuous_quantumScalingSol_space {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) (z : ℤˣ) :
    Continuous (fun y : ℝ ↦ quantumScalingSol P N lam f t y z) := by
  have _ := hN.isProbabilityMeasure
  rw [continuous_iff_continuousAt]; intro y₀
  simp only [ContinuousAt, quantumScalingSol_def]
  refine tendsto_const_nhds.mul <|
    tendsto_integral_filter_of_dominated_convergence (fun _ ↦ c0MaxNorm f)
      (Eventually.of_forall fun y ↦ (integrable_quantumScalingIntegrand hN f t y z).1)
      (Eventually.of_forall fun y ↦ Eventually.of_forall fun ω ↦ by
        rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]; exact norm_c0_le_max f _ _)
      (integrable_const _) (Eventually.of_forall fun ω ↦ tendsto_const_nhds.mul ?_)
  have hpos : Continuous (fun y : ℝ ↦ telegraphPos N y z t ω) := by
    rw [funext fun y ↦ telegraphPos_def N y z t ω]; fun_prop
  exact ((map_continuous (f (maDirContinuous N z t ω))).comp hpos).tendsto y₀

private lemma measureReal_count_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam) (h : ℝ≥0) (k : ℕ) :
    P.real {ω | N h ω = k} =
      Real.exp (-((lam : ℝ) * (h : ℝ))) * ((lam : ℝ) * (h : ℝ)) ^ k / (k ! : ℝ) := by
  have hlaw := hN.hasLaw_eval h
  change P.real (N h ⁻¹' {k}) = _
  rw [Measure.real, ← Measure.map_apply (hN.measurable_eval h) (measurableSet_singleton k),
    hlaw.map_eq, ← Measure.real, poissonMeasure_real_singleton, NNReal.coe_mul]

private lemma integrable_stepIntegrand {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (t h : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    Integrable (fun ω ↦ Complex.I ^ (N h ω) *
      quantumScalingSol P N lam f t (telegraphPos N y z h ω) (maDirContinuous N z h ω)) P := by
  have _ := hN.isProbabilityMeasure
  have hpos_m : Measurable (telegraphPos N y z h) := by
    rw [funext (telegraphPos_def N y z h)]
    exact measurable_const.sub (measurable_const.mul (measurable_telegraphProcess hN h))
  have hcont : Continuous (fun p : ℕ × ℝ ↦
      Complex.I ^ p.1 * quantumScalingSol P N lam f t p.2 ((-1 : ℤˣ) ^ p.1 * z)) := by
    rw [continuous_prod_of_discrete_left]; intro k; dsimp only
    exact continuous_const.mul (continuous_quantumScalingSol_space hN f t _)
  have hm : Measurable (fun ω ↦ Complex.I ^ (N h ω) *
      quantumScalingSol P N lam f t (telegraphPos N y z h ω) (maDirContinuous N z h ω)) := by
    simpa only [Function.comp_def, maDirContinuous_def] using
      hcont.measurable.comp ((hN.measurable_eval h).prodMk hpos_m)
  refine Integrable.of_bound hm.aestronglyMeasurable
    (Real.exp ((t : ℝ) * (lam : ℝ)) * c0MaxNorm f) (Eventually.of_forall fun ω ↦ ?_)
  rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
  exact norm_quantumScalingSol_le hN f t _ _

private lemma quantumScalingSol_add_sub_zero_jump {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (t h : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    quantumScalingSol P N lam f (t + h) y z -
        quantumScalingSol P N lam f t (y - ((z : ℤ) : ℝ) * (h : ℝ)) z =
      Complex.exp ((h : ℂ) * (lam : ℂ)) *
        ∫ ω in {ω | N h ω ≠ 0}, Complex.I ^ (N h ω) *
          quantumScalingSol P N lam f t (telegraphPos N y z h ω) (maDirContinuous N z h ω) ∂P := by
  have _ := hN.isProbabilityMeasure
  let G : Ω → ℂ := fun ω ↦ Complex.I ^ (N h ω) *
    quantumScalingSol P N lam f t (telegraphPos N y z h ω) (maDirContinuous N z h ω)
  have hE₀_m : MeasurableSet {ω | N h ω = 0} := hN.measurable_eval h (measurableSet_singleton 0)
  rw [quantumScalingSol_add hN f t h y z,
    ← integral_add_compl hE₀_m (integrable_stepIntegrand hN f t h y z), mul_add]
  have hzero_int : Complex.exp ((h : ℂ) * (lam : ℂ)) * (∫ ω in {ω | N h ω = 0}, G ω ∂P) =
      quantumScalingSol P N lam f t (y - ((z : ℤ) : ℝ) * (h : ℝ)) z := by
    have hcongr : EqOn G
        (fun _ ↦ quantumScalingSol P N lam f t (y - ((z : ℤ) : ℝ) * (h : ℝ)) z)
        {ω | N h ω = 0} := fun ω hω ↦ by
      dsimp only [G]; rw [mem_ofPred_eq] at hω
      rw [hω, pow_zero, one_mul, maDirContinuous_def, hω, pow_zero, one_mul, telegraphPos_def,
        telegraphProcess_eq_coe_of_count_eq_zero hN.monotone h hω]
    rw [setIntegral_congr_fun hE₀_m hcongr, setIntegral_const, Complex.real_smul,
      measureReal_count_eq hN h 0]
    simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, mul_one, div_one]
    have hexp : Complex.exp ((h : ℂ) * (lam : ℂ)) *
        ((Real.exp (-((lam : ℝ) * (h : ℝ))) : ℝ) : ℂ) = 1 := by
      rw [Complex.ofReal_exp, ← Complex.exp_add]
      convert Complex.exp_zero using 1; push_cast; ring
    rw [← mul_assoc, hexp, one_mul]
  change Complex.exp ((h : ℂ) * (lam : ℂ)) * (∫ ω in {ω | N h ω = 0}, G ω ∂P) +
      Complex.exp ((h : ℂ) * (lam : ℂ)) * (∫ ω in {ω | N h ω = 0}ᶜ, G ω ∂P) - _ = _
  rw [hzero_int, add_sub_cancel_left]; rfl

private lemma norm_quantumScalingSol_add_sub_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (t h : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    ‖quantumScalingSol P N lam f (t + h) y z -
        quantumScalingSol P N lam f t (y - ((z : ℤ) : ℝ) * (h : ℝ)) z‖ ≤
      (Real.exp ((h : ℝ) * (lam : ℝ)) - 1) * Real.exp ((t : ℝ) * (lam : ℝ)) * c0MaxNorm f := by
  have _ := hN.isProbabilityMeasure
  rw [quantumScalingSol_add_sub_zero_jump hN f t h y z, norm_mul,
    show ((h : ℂ) * (lam : ℂ)) = (((h : ℝ) * (lam : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_exp_ofReal]
  have hE₀_m : MeasurableSet {ω | N h ω = 0} := hN.measurable_eval h (measurableSet_singleton 0)
  have hP_ne : P.real {ω | N h ω ≠ 0} = 1 - Real.exp (-((lam : ℝ) * (h : ℝ))) := by
    change P.real ({ω | N h ω = 0}ᶜ) = _
    rw [probReal_compl_eq_one_sub hE₀_m, measureReal_count_eq hN h 0]; simp
  have hint : ‖∫ ω in {ω | N h ω ≠ 0}, Complex.I ^ (N h ω) *
      quantumScalingSol P N lam f t (telegraphPos N y z h ω) (maDirContinuous N z h ω) ∂P‖ ≤
      (Real.exp ((t : ℝ) * (lam : ℝ)) * c0MaxNorm f) * P.real {ω | N h ω ≠ 0} :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top P _) fun ω _ ↦ by
      rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      exact norm_quantumScalingSol_le hN f t _ _
  have hexp : Real.exp ((h : ℝ) * (lam : ℝ)) * Real.exp (-((lam : ℝ) * (h : ℝ))) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero using 1; ring
  calc Real.exp ((h : ℝ) * (lam : ℝ)) * ‖∫ ω in {ω | N h ω ≠ 0}, Complex.I ^ (N h ω) *
        quantumScalingSol P N lam f t (telegraphPos N y z h ω) (maDirContinuous N z h ω) ∂P‖
    _ ≤ Real.exp ((h : ℝ) * (lam : ℝ)) *
        ((Real.exp ((t : ℝ) * (lam : ℝ)) * c0MaxNorm f) *
          (1 - Real.exp (-((lam : ℝ) * (h : ℝ))))) := by
      rw [← hP_ne]; exact mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le
    _ = (Real.exp ((h : ℝ) * (lam : ℝ)) -
          Real.exp ((h : ℝ) * (lam : ℝ)) * Real.exp (-((lam : ℝ) * (h : ℝ)))) *
        Real.exp ((t : ℝ) * (lam : ℝ)) * c0MaxNorm f := by ring
    _ = (Real.exp ((h : ℝ) * (lam : ℝ)) - 1) * Real.exp ((t : ℝ) * (lam : ℝ)) * c0MaxNorm f := by
      rw [hexp]

private lemma dist_quantumScalingSol_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (t t₀ : ℝ≥0) (y y₀ : ℝ) (z : ℤˣ) :
    dist (quantumScalingSol P N lam f t y z) (quantumScalingSol P N lam f t₀ y₀ z) ≤
      (Real.exp (|(t : ℝ) - (t₀ : ℝ)| * (lam : ℝ)) - 1) *
        Real.exp (max (t : ℝ) (t₀ : ℝ) * (lam : ℝ)) * c0MaxNorm f +
      dist (quantumScalingSol P N lam f t₀ (y - ((z : ℤ) : ℝ) * ((t : ℝ) - (t₀ : ℝ))) z)
        (quantumScalingSol P N lam f t₀ y₀ z) := by
  rcases le_total t₀ t with hle | hle
  · let h : ℝ≥0 := t - t₀
    have hh_eq : t₀ + h = t := add_tsub_cancel_of_le hle
    have hh_coe : (h : ℝ) = (t : ℝ) - (t₀ : ℝ) := NNReal.coe_sub hle
    have habs : |(t : ℝ) - (t₀ : ℝ)| = (h : ℝ) := by
      rw [← hh_coe, abs_of_nonneg (NNReal.coe_nonneg h)]
    have h1 := norm_quantumScalingSol_add_sub_le hN f t₀ h y z
    rw [hh_eq] at h1
    have hexp_le : Real.exp ((t₀ : ℝ) * (lam : ℝ)) ≤ Real.exp (max (t : ℝ) (t₀ : ℝ) * (lam : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_right _ _) (NNReal.coe_nonneg lam))
    have hnonneg : 0 ≤ Real.exp ((h : ℝ) * (lam : ℝ)) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by positivity))
    refine (dist_triangle _ (quantumScalingSol P N lam f t₀ (y - ((z : ℤ) : ℝ) * (h : ℝ)) z) _
      ).trans ?_
    rw [habs, ← hh_coe, dist_eq_norm]
    refine add_le_add (h1.trans ?_) le_rfl
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hnonneg)
      (c0MaxNorm_nonneg f)
  · let h : ℝ≥0 := t₀ - t
    have hh_eq : t + h = t₀ := add_tsub_cancel_of_le hle
    have hh_coe : (h : ℝ) = (t₀ : ℝ) - (t : ℝ) := NNReal.coe_sub hle
    have habs : |(t : ℝ) - (t₀ : ℝ)| = (h : ℝ) := by
      rw [abs_sub_comm, ← hh_coe, abs_of_nonneg (NNReal.coe_nonneg h)]
    have h1 := norm_quantumScalingSol_add_sub_le hN f t h (y + ((z : ℤ) : ℝ) * (h : ℝ)) z
    rw [hh_eq, add_sub_cancel_right] at h1
    have hexp_le : Real.exp ((t : ℝ) * (lam : ℝ)) ≤ Real.exp (max (t : ℝ) (t₀ : ℝ) * (lam : ℝ)) :=
      Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (le_max_left _ _) (NNReal.coe_nonneg lam))
    have hnonneg : 0 ≤ Real.exp ((h : ℝ) * (lam : ℝ)) - 1 :=
      sub_nonneg.mpr (Real.one_le_exp (by positivity))
    have hy_eq : y - ((z : ℤ) : ℝ) * ((t : ℝ) - (t₀ : ℝ)) = y + ((z : ℤ) : ℝ) * (h : ℝ) := by
      rw [hh_coe]; ring
    rw [hy_eq, habs]
    refine (dist_triangle _ (quantumScalingSol P N lam f t₀ (y + ((z : ℤ) : ℝ) * (h : ℝ)) z) _
      ).trans ?_
    rw [dist_comm (quantumScalingSol P N lam f t y z), dist_eq_norm]
    refine add_le_add (h1.trans ?_) le_rfl
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hexp_le hnonneg)
      (c0MaxNorm_nonneg f)

/-- Joint continuity of `(t, y) ↦ quantumScalingSol P N lam f t y z` on `ℝ≥0 × ℝ`. -/
theorem continuous_quantumScalingSol_uncurry {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (z : ℤˣ) :
    Continuous (fun p : ℝ≥0 × ℝ ↦ quantumScalingSol P N lam f p.1 p.2 z) := by
  rw [continuous_iff_continuousAt]; intro ⟨t₀, y₀⟩
  rw [ContinuousAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero (fun _ ↦ dist_nonneg)
    (fun p ↦ dist_quantumScalingSol_le hN f p.1 t₀ p.2 y₀ z) ?_
  have hc : Continuous (fun p : ℝ≥0 × ℝ ↦
      (Real.exp (|(p.1 : ℝ) - (t₀ : ℝ)| * (lam : ℝ)) - 1) *
        Real.exp (max (p.1 : ℝ) (t₀ : ℝ) * (lam : ℝ)) * c0MaxNorm f +
      dist (quantumScalingSol P N lam f t₀ (p.2 - ((z : ℤ) : ℝ) * ((p.1 : ℝ) - (t₀ : ℝ))) z)
        (quantumScalingSol P N lam f t₀ y₀ z)) := by
    refine Continuous.add (by fun_prop) (Continuous.dist ?_ continuous_const)
    exact (continuous_quantumScalingSol_space hN f t₀ z).comp (by fun_prop)
  simpa using hc.tendsto (t₀, y₀)

private lemma exp_mul_setIntegral_one_jump {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam) (h : ℝ≥0)
    {g : ℝ → ℂ} (hg : Continuous g) :
    Complex.exp ((h : ℂ) * (lam : ℂ)) *
        (∫ ω in {ω | N h ω = 1}, g (telegraphProcess N h ω) ∂P) =
      (lam : ℂ) * ∫ s in (0 : ℝ)..(h : ℝ), g (2 * s - (h : ℝ)) := by
  have _ := hN.isProbabilityMeasure
  rcases eq_or_lt_of_le (zero_le : (0 : ℝ≥0) ≤ lam) with rfl | hlam
  · have hP1 : P {ω | N h ω = 1} = 0 := by
      have hlaw : HasLaw (N h) (poissonMeasure 0) P := by simpa using hN.hasLaw_eval h
      change P (N h ⁻¹' {1}) = 0
      rw [← Measure.map_apply (hN.measurable_eval h) (measurableSet_singleton 1), hlaw.map_eq,
        TauCeti.Probability.poissonMeasure_zero, Measure.dirac_apply' _ (measurableSet_singleton 1)]
      simp
    simp [Measure.restrict_eq_zero.mpr hP1]
  · have _ := isProbabilityMeasure_canPoissonMeasure hlam
    have hcan := isCadlagPoissonProcess_canPoissonCount hlam
    let Ψ : (ℝ≥0 → ℕ) → ℂ := fun p ↦ if p h = 1 then g (pathTelegraph h p) else 0
    have hΨ_m : Measurable Ψ := Measurable.ite
      (measurableSet_eq_fun (measurable_pi_apply h) measurable_const)
      (hg.measurable.comp (measurable_pathTelegraph h)) measurable_const
    have htransfer : (∫ ω in {ω | N h ω = 1}, g (telegraphProcess N h ω) ∂P) =
        ∫ ω, Ψ (fun s ↦ canPoissonCount s ω) ∂canPoissonMeasure lam := by
      have hid := ((hN.identDistrib_path hcan).comp hΨ_m).integral_eq
      have hm1 : MeasurableSet {ω | N h ω = 1} :=
        measurableSet_eq_fun (hN.measurable_eval h) measurable_const
      rw [← integral_indicator hm1]
      refine (integral_congr_ae (Eventually.of_forall fun ω ↦ ?_)).trans hid
      simp [Ψ, indicator, telegraphProcess_eq_pathTelegraph hN h ω]
    rw [htransfer]
    let X₀ : (ℕ → ℝ≥0) → ℝ := fun ω ↦ (canInterarrival 0 ω : ℝ)
    let X₁ : (ℕ → ℝ≥0) → ℝ := fun ω ↦ (canInterarrival 1 ω : ℝ)
    have hind₀₁ : IndepFun X₀ X₁ (canPoissonMeasure lam) :=
      ((iIndepFun_canInterarrival hlam).indepFun (by decide : (0 : ℕ) ≠ 1)).comp
        measurable_coe_nnreal_real measurable_coe_nnreal_real
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := -(h : ℝ)) (b := (h : ℝ))).exists_bound_of_continuousOn
      hg.continuousOn
    let K : ℝ × ℝ → ℂ := fun q ↦
      if 0 < q.1 ∧ q.1 ≤ (h : ℝ) ∧ (h : ℝ) < q.1 + q.2 then g (2 * q.1 - (h : ℝ)) else 0
    have hK_m : Measurable K := Measurable.ite
      ((measurableSet_lt measurable_const measurable_fst).inter
        ((measurableSet_le measurable_fst measurable_const).inter
          (measurableSet_lt measurable_const (measurable_fst.add measurable_snd))))
      (hg.measurable.comp (by fun_prop)) measurable_const
    have hK_bd : ∀ q, ‖K q‖ ≤ max B 0 := fun q ↦ by
      dsimp only [K]; split_ifs with hq
      · exact (hB (2 * q.1 - (h : ℝ)) ⟨by linarith [hq.1], by linarith [hq.2.1]⟩).trans
          (le_max_left _ _)
      · simp
    have hae_K : ∀ᵐ ω ∂canPoissonMeasure lam,
        Ψ (fun s ↦ canPoissonCount s ω) = K (X₀ ω, X₁ ω) := by
      filter_upwards [ae_tendsto_arrival_canInterarrival hlam] with ω hω
      dsimp only [Ψ, K, X₀, X₁]
      rw [← telegraphProcess_eq_pathTelegraph hcan h ω]
      have harr1 : arrival canInterarrival 1 ω = canInterarrival 0 ω := by simp [arrival_succ]
      have harr2 : arrival canInterarrival 2 ω = canInterarrival 0 ω + canInterarrival 1 ω := by
        simp [arrival_succ]
      have hiff1 : canPoissonCount h ω = 1 ↔
          canInterarrival 0 ω ≤ h ∧ h < canInterarrival 0 ω + canInterarrival 1 ω := by
        rw [canPoissonCount_def, renewalCountNat_eq_iff hω, harr1, harr2]
      have hpos0 : (0 : ℝ) < (canInterarrival 0 ω : ℝ) :=
        NNReal.coe_pos.mpr (canInterarrival_pos 0 ω)
      have hiff_r : (0 < (canInterarrival 0 ω : ℝ) ∧ (canInterarrival 0 ω : ℝ) ≤ (h : ℝ) ∧
          (h : ℝ) < (canInterarrival 0 ω : ℝ) + (canInterarrival 1 ω : ℝ)) ↔
          canPoissonCount h ω = 1 := by
        rw [hiff1]
        exact ⟨fun ⟨_, h1, h2⟩ ↦ ⟨NNReal.coe_le_coe.mp h1,
          NNReal.coe_lt_coe.mp (by simpa [NNReal.coe_add] using h2)⟩,
          fun ⟨h1, h2⟩ ↦ ⟨hpos0, NNReal.coe_le_coe.mpr h1,
            by simpa [NNReal.coe_add] using NNReal.coe_lt_coe.mpr h2⟩⟩
      by_cases hc : canPoissonCount h ω = 1
      · have hcr := hiff_r.mpr hc
        simp only [hc, hcr, ↓reduceIte]
        rcases hiff1.mp hc with ⟨hle, hlt⟩
        have hint1 := intervalIntegrable_neg_one_pow (hcan.isCadlag ω) 0 (canInterarrival 0 ω : ℝ)
        have hint2 := intervalIntegrable_neg_one_pow (hcan.isCadlag ω)
          (canInterarrival 0 ω : ℝ) (h : ℝ)
        congr 1
        rw [telegraphProcess_def, ← intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
        have hi1 : (∫ s in (0 : ℝ)..(canInterarrival 0 ω : ℝ),
            (-1 : ℝ) ^ (canPoissonCount s.toNNReal ω)) = (canInterarrival 0 ω : ℝ) := by
          have hae1 : ∀ᵐ s ∂volume, s ∈ uIoc (0 : ℝ) (canInterarrival 0 ω : ℝ) →
              (-1 : ℝ) ^ (canPoissonCount s.toNNReal ω) = 1 := by
            have hnull : volume ({(canInterarrival 0 ω : ℝ)} : Set ℝ) = 0 := measure_singleton _
            filter_upwards [compl_mem_ae_iff.mpr hnull] with s hs_ne hs
            rw [uIoc_of_le (NNReal.coe_nonneg _)] at hs
            have hslt : s < (canInterarrival 0 ω : ℝ) :=
              lt_of_le_of_ne hs.2 (by simpa using hs_ne)
            have hc0 : canPoissonCount s.toNNReal ω = 0 := by
              rw [canPoissonCount_def, renewalCountNat_eq_iff hω, harr1]
              exact ⟨by simp, NNReal.coe_lt_coe.mp
                (by rw [Real.coe_toNNReal _ hs.1.le]; exact hslt)⟩
            simp [hc0]
          rw [intervalIntegral.integral_congr_ae hae1, intervalIntegral.integral_const,
            smul_eq_mul, sub_zero, mul_one]
        have hi2 : (∫ s in (canInterarrival 0 ω : ℝ)..(h : ℝ),
            (-1 : ℝ) ^ (canPoissonCount s.toNNReal ω)) =
            -((h : ℝ) - (canInterarrival 0 ω : ℝ)) := by
          have hcongr2 : EqOn (fun s : ℝ ↦ (-1 : ℝ) ^ (canPoissonCount s.toNNReal ω))
              (fun _ ↦ (-1 : ℝ)) (uIoc (canInterarrival 0 ω : ℝ) (h : ℝ)) := fun s hs ↦ by
            rw [uIoc_of_le (NNReal.coe_le_coe.mpr hle)] at hs
            have hs_nn : (s.toNNReal : ℝ) = s := Real.coe_toNNReal _ (by linarith [hpos0, hs.1])
            have hc1 : canPoissonCount s.toNNReal ω = 1 := by
              rw [canPoissonCount_def, renewalCountNat_eq_iff hω, harr1, harr2]
              exact ⟨NNReal.coe_le_coe.mp (by rw [hs_nn]; exact hs.1.le),
                (Real.toNNReal_le_iff_le_coe.mpr hs.2).trans_lt hlt⟩
            simp [hc1]
          rw [intervalIntegral.integral_congr_ae (Eventually.of_forall hcongr2),
            intervalIntegral.integral_const, smul_eq_mul, mul_neg_one]
        rw [hi1, hi2]; ring
      · have hcr : ¬(0 < (canInterarrival 0 ω : ℝ) ∧ (canInterarrival 0 ω : ℝ) ≤ (h : ℝ) ∧
            (h : ℝ) < (canInterarrival 0 ω : ℝ) + (canInterarrival 1 ω : ℝ)) := mt hiff_r.mp hc
        rw [ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hc,
          ite_eq_right_iff.mpr fun h1 ↦ absurd h1 hcr]
    rw [integral_congr_ae hae_K]
    have hX₀_m : Measurable X₀ := measurable_coe_nnreal_real.comp (measurable_canInterarrival 0)
    have hX₁_m : Measurable X₁ := measurable_coe_nnreal_real.comp (measurable_canInterarrival 1)
    have hr : 0 < (lam : ℝ) := NNReal.coe_pos.mpr hlam
    have _ : IsProbabilityMeasure (expMeasure (lam : ℝ)) := isProbabilityMeasure_expMeasure hr
    have hmap_prod : (canPoissonMeasure lam).map (fun ω ↦ (X₀ ω, X₁ ω)) =
        (expMeasure (lam : ℝ)).prod (expMeasure (lam : ℝ)) := by
      rw [(indepFun_iff_map_prod_eq_prod_map_map hX₀_m.aemeasurable hX₁_m.aemeasurable).mp hind₀₁,
        (hasLaw_canInterarrival hlam 0).map_eq, (hasLaw_canInterarrival hlam 1).map_eq]
    have hK_int : Integrable K ((expMeasure (lam : ℝ)).prod (expMeasure (lam : ℝ))) :=
      Integrable.of_bound hK_m.aestronglyMeasurable (max B 0) (Eventually.of_forall hK_bd)
    rw [← integral_map (hX₀_m.prodMk hX₁_m).aemeasurable hK_m.aestronglyMeasurable, hmap_prod,
      integral_prod _ hK_int]
    have hinner : ∀ s : ℝ, (∫ u, K (s, u) ∂expMeasure (lam : ℝ)) =
        if 0 < s ∧ s ≤ (h : ℝ) then
          Real.exp (-((lam : ℝ) * ((h : ℝ) - s))) • g (2 * s - (h : ℝ)) else 0 := fun s ↦ by
      by_cases hs : 0 < s ∧ s ≤ (h : ℝ)
      · rw [ite_eq_left_iff.mpr fun hn ↦ absurd hs hn]
        have heq_u : (fun u : ℝ ↦ K (s, u)) =
            (Ioi ((h : ℝ) - s)).indicator (fun _ ↦ g (2 * s - (h : ℝ))) := by
          ext u; dsimp only [K]; simp only [indicator, mem_Ioi]
          split_ifs with h1 h2
          · rfl
          · exfalso; exact h2 (by linarith [h1.2.2])
          · exfalso; exact h1 ⟨hs.1, hs.2, by linarith⟩
          · rfl
        have hsub0 : 0 ≤ (h : ℝ) - s := sub_nonneg.mpr hs.2
        rw [heq_u, integral_indicator measurableSet_Ioi, setIntegral_const,
          measureReal_Ioi_expMeasure hr ((h : ℝ) - s)]
        simp [hsub0]
      · rw [ite_eq_right_iff.mpr fun hy ↦ absurd hy hs]
        have heq0 : (fun u : ℝ ↦ K (s, u)) = 0 := by
          ext u; dsimp only [K]
          have hnot : ¬(0 < s ∧ s ≤ (h : ℝ) ∧ (h : ℝ) < s + u) := fun hq ↦ hs ⟨hq.1, hq.2.1⟩
          simp [hnot]
        simp [heq0]
    simp_rw [hinner]
    rw [integral_expMeasure_eq_integral_Ioi hr]
    have hIoi_eq : (∫ s in Ioi (0 : ℝ), ((lam : ℝ) * Real.exp (-((lam : ℝ) * s))) •
        (if 0 < s ∧ s ≤ (h : ℝ) then
          Real.exp (-((lam : ℝ) * ((h : ℝ) - s))) • g (2 * s - (h : ℝ)) else 0)) =
        ∫ s in Ioc (0 : ℝ) (h : ℝ),
          ((lam : ℝ) * Real.exp (-((lam : ℝ) * (h : ℝ)))) • g (2 * s - (h : ℝ)) := by
      rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioc]
      refine integral_congr_ae (Eventually.of_forall fun s ↦ ?_)
      simp only [indicator, mem_Ioi, mem_Ioc]
      by_cases hs0 : 0 < s
      · by_cases hsh : s ≤ (h : ℝ)
        · simp only [hs0, hsh, and_self, ↓reduceIte, smul_smul]
          congr 1
          rw [mul_assoc, ← Real.exp_add]; congr 2; ring
        · simp [hs0, hsh]
      · simp [hs0]
    rw [hIoi_eq, integral_smul, ← intervalIntegral.integral_of_le (NNReal.coe_nonneg h),
      Complex.real_smul, ← mul_assoc]
    congr 1
    have hexp_c : Complex.exp ((h : ℂ) * (lam : ℂ)) *
        (((lam : ℝ) * Real.exp (-((lam : ℝ) * (h : ℝ))) : ℝ) : ℂ) = (lam : ℂ) := by
      rw [Complex.ofReal_mul, Complex.ofReal_exp, ← mul_assoc,
        mul_comm (Complex.exp _) (lam : ℂ), mul_assoc, ← Complex.exp_add]
      have h0 : (h : ℂ) * (lam : ℂ) + ↑(-((lam : ℝ) * (h : ℝ))) = 0 := by push_cast; ring
      rw [h0, Complex.exp_zero, mul_one]
    exact hexp_c

/-- Uniform single-jump conditional expectation identity: conditioned on `{N_h = 1}` (for `0 < lam`
and `0 < h`), the single jump time is uniform on `[0, h]`, giving the integral average over `[0, h]`
of `ψ(t, y + z h - 2 z s, -z)`. -/
theorem quantumScalingSol_condExp_one_jump {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam) (hlam : 0 < lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (t : ℝ≥0) {h : ℝ≥0} (hh : 0 < h) (y : ℝ) (z : ℤˣ) :
    (P.real {ω | N h ω = 1})⁻¹ •
        (∫ ω in {ω | N h ω = 1},
          quantumScalingSol P N lam f t (telegraphPos N y z h ω) (-z) ∂P) =
      (h : ℝ)⁻¹ • ∫ s in (0 : ℝ)..(h : ℝ),
        quantumScalingSol P N lam f t
          (y + ((z : ℤ) : ℝ) * (h : ℝ) - 2 * ((z : ℤ) : ℝ) * s) (-z) := by
  let g : ℝ → ℂ := fun u ↦ quantumScalingSol P N lam f t (y - ((z : ℤ) : ℝ) * u) (-z)
  have hg : Continuous g := (continuous_quantumScalingSol_space hN f t (-z)).comp (by fun_prop)
  have hid := exp_mul_setIntegral_one_jump hN h hg
  have hcongr_l : (∫ ω in {ω | N h ω = 1},
      quantumScalingSol P N lam f t (telegraphPos N y z h ω) (-z) ∂P) =
      ∫ ω in {ω | N h ω = 1}, g (telegraphProcess N h ω) ∂P :=
    setIntegral_congr_fun (hN.measurable_eval h (measurableSet_singleton 1)) fun ω _ ↦ by
      simp [g, telegraphPos_def]
  have hcongr_r : (∫ s in (0 : ℝ)..(h : ℝ), g (2 * s - (h : ℝ))) =
      ∫ s in (0 : ℝ)..(h : ℝ), quantumScalingSol P N lam f t
        (y + ((z : ℤ) : ℝ) * (h : ℝ) - 2 * ((z : ℤ) : ℝ) * s) (-z) :=
    intervalIntegral.integral_congr fun s _ ↦ by dsimp only [g]; congr 1; ring
  rw [hcongr_l, ← hcongr_r, measureReal_count_eq hN h 1]
  simp only [pow_one, Nat.factorial_one, Nat.cast_one, div_one, Complex.real_smul]
  have hpos_l : (lam : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hlam).ne'
  have hpos_h : (h : ℝ) ≠ 0 := (NNReal.coe_pos.mpr hh).ne'
  have hinv_exp : (((Real.exp (-((lam : ℝ) * (h : ℝ))) * ((lam : ℝ) * (h : ℝ)))⁻¹ : ℝ) : ℂ) =
      Complex.exp ((h : ℂ) * (lam : ℂ)) * ((lam : ℂ) * (h : ℂ))⁻¹ := by
    rw [Complex.ofReal_inv, Complex.ofReal_mul, Complex.ofReal_exp, mul_inv, ← Complex.exp_neg]
    have he2 : -↑(-((lam : ℝ) * (h : ℝ))) = (h : ℂ) * (lam : ℂ) := by push_cast; ring
    rw [he2]; push_cast; ring
  rw [hinv_exp, mul_comm (Complex.exp _) _, mul_assoc, hid]
  push_cast; field_simp [hpos_l, hpos_h]

/-- Small-step decomposition of `quantumScalingSol P N lam f (t + h) y z` into `0`, `1`, and `≥ 2`
Poisson jumps. -/
theorem quantumScalingSol_add_expansion {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (t h : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    quantumScalingSol P N lam f (t + h) y z =
      quantumScalingSol P N lam f t (y - ((z : ℤ) : ℝ) * (h : ℝ)) z +
        Complex.I * (lam : ℂ) *
          (∫ s in (0 : ℝ)..(h : ℝ),
            quantumScalingSol P N lam f t
              (y + ((z : ℤ) : ℝ) * (h : ℝ) - 2 * ((z : ℤ) : ℝ) * s) (-z)) +
        Complex.exp ((h : ℂ) * (lam : ℂ)) *
          ∫ ω in {ω | 2 ≤ N h ω}, Complex.I ^ (N h ω) *
            quantumScalingSol P N lam f t (telegraphPos N y z h ω)
              (maDirContinuous N z h ω) ∂P := by
  have _ := hN.isProbabilityMeasure
  let G : Ω → ℂ := fun ω ↦ Complex.I ^ (N h ω) *
    quantumScalingSol P N lam f t (telegraphPos N y z h ω) (maDirContinuous N z h ω)
  have hG_int : Integrable G P := integrable_stepIntegrand hN f t h y z
  have hE₁_m : MeasurableSet {ω | N h ω = 1} := hN.measurable_eval h (measurableSet_singleton 1)
  have hE₂_m : MeasurableSet {ω | 2 ≤ N h ω} :=
    (measurableSet_Ici (a := 2)).preimage (hN.measurable_eval h)
  have hunion : {ω | N h ω ≠ 0} = {ω | N h ω = 1} ∪ {ω | 2 ≤ N h ω} := by
    ext ω; simp only [mem_ofPred_eq, mem_union]; omega
  have hdisj : Disjoint {ω | N h ω = 1} {ω | 2 ≤ N h ω} :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by simp only [mem_ofPred_eq] at h1 h2; omega
  have hstep := sub_eq_iff_eq_add'.mp (quantumScalingSol_add_sub_zero_jump hN f t h y z)
  rw [hstep, hunion, setIntegral_union hdisj hE₂_m hG_int.integrableOn hG_int.integrableOn, mul_add,
    ← add_assoc]
  congr 1; congr 1
  let g : ℝ → ℂ := fun u ↦ quantumScalingSol P N lam f t (y - ((z : ℤ) : ℝ) * u) (-z)
  have hg : Continuous g := (continuous_quantumScalingSol_space hN f t (-z)).comp (by fun_prop)
  have hcongr1 : EqOn G (fun ω ↦ Complex.I * g (telegraphProcess N h ω)) {ω | N h ω = 1} :=
    fun ω hω ↦ by
      dsimp only [G, g]; rw [mem_ofPred_eq] at hω
      simp [hω, maDirContinuous_def, telegraphPos_def]
  rw [setIntegral_congr_fun hE₁_m hcongr1, integral_const_mul, ← mul_assoc,
    mul_comm (Complex.exp _) Complex.I, mul_assoc, exp_mul_setIntegral_one_jump hN h hg,
    ← mul_assoc]
  congr 1
  exact intervalIntegral.integral_congr fun s _ ↦ by dsimp only [g]; congr 1; ring

private lemma exp_mul_measureReal_two_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam) (h : ℝ≥0) :
    Real.exp ((h : ℝ) * (lam : ℝ)) * P.real {ω | 2 ≤ N h ω} =
      Real.exp ((h : ℝ) * (lam : ℝ)) - 1 - (lam : ℝ) * (h : ℝ) := by
  have _ := hN.isProbabilityMeasure
  have hE₀_m : MeasurableSet {ω | N h ω = 0} := hN.measurable_eval h (measurableSet_singleton 0)
  have hE₁_m : MeasurableSet {ω | N h ω = 1} := hN.measurable_eval h (measurableSet_singleton 1)
  have hdisj01 : Disjoint {ω | N h ω = 0} {ω | N h ω = 1} :=
    Set.disjoint_left.mpr fun _ h0 h1 ↦ by simp only [mem_ofPred_eq] at h0 h1; omega
  have hcompl : {ω | 2 ≤ N h ω} = ({ω | N h ω = 0} ∪ {ω | N h ω = 1})ᶜ := by
    ext ω; simp only [mem_ofPred_eq, mem_compl_iff, mem_union]; omega
  rw [hcompl, probReal_compl_eq_one_sub (hE₀_m.union hE₁_m),
    measureReal_union hdisj01 hE₁_m, measureReal_count_eq hN h 0, measureReal_count_eq hN h 1]
  simp only [pow_zero, pow_one, Nat.factorial_zero, Nat.factorial_one, Nat.cast_one, mul_one,
    div_one]
  have hexp : Real.exp ((h : ℝ) * (lam : ℝ)) * Real.exp (-((lam : ℝ) * (h : ℝ))) = 1 := by
    rw [← Real.exp_add]; convert Real.exp_zero using 1; ring
  calc Real.exp ((h : ℝ) * (lam : ℝ)) * (1 - (Real.exp (-((lam : ℝ) * (h : ℝ))) +
        Real.exp (-((lam : ℝ) * (h : ℝ))) * ((lam : ℝ) * (h : ℝ))))
    _ = Real.exp ((h : ℝ) * (lam : ℝ)) -
        Real.exp ((h : ℝ) * (lam : ℝ)) * Real.exp (-((lam : ℝ) * (h : ℝ))) *
          (1 + (lam : ℝ) * (h : ℝ)) := by ring
    _ = Real.exp ((h : ℝ) * (lam : ℝ)) - 1 - (lam : ℝ) * (h : ℝ) := by rw [hexp]; ring

/-- Quadratic `O(h²)` norm bound on the multi-jump (`2 ≤ N h`) remainder in
`quantumScalingSol_add_expansion`. -/
theorem norm_quantumScalingSol_two_le_jump_le {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {N : ℝ≥0 → Ω → ℕ} {lam : ℝ≥0} (hN : IsCadlagPoissonProcess P N lam)
    (f : ℤˣ → C₀(ℝ, ℂ)) (t h : ℝ≥0) (y : ℝ) (z : ℤˣ) :
    ‖Complex.exp ((h : ℂ) * (lam : ℂ)) *
        ∫ ω in {ω | 2 ≤ N h ω}, Complex.I ^ (N h ω) *
          quantumScalingSol P N lam f t (telegraphPos N y z h ω)
            (maDirContinuous N z h ω) ∂P‖ ≤
      (Real.exp ((h : ℝ) * (lam : ℝ)) - 1 - (lam : ℝ) * (h : ℝ)) *
        Real.exp ((t : ℝ) * (lam : ℝ)) * max ‖f 1‖ ‖f (-1)‖ := by
  have _ := hN.isProbabilityMeasure
  rw [norm_mul, show ((h : ℂ) * (lam : ℂ)) = (((h : ℝ) * (lam : ℝ) : ℝ) : ℂ) by push_cast; rfl,
    Complex.norm_exp_ofReal]
  have hint : ‖∫ ω in {ω | 2 ≤ N h ω}, Complex.I ^ (N h ω) *
      quantumScalingSol P N lam f t (telegraphPos N y z h ω) (maDirContinuous N z h ω) ∂P‖ ≤
      (Real.exp ((t : ℝ) * (lam : ℝ)) * c0MaxNorm f) * P.real {ω | 2 ≤ N h ω} :=
    norm_setIntegral_le_of_norm_le_const (measure_lt_top P _) fun ω _ ↦ by
      rw [norm_mul, norm_pow, Complex.norm_I, one_pow, one_mul]
      exact norm_quantumScalingSol_le hN f t _ _
  calc Real.exp ((h : ℝ) * (lam : ℝ)) * ‖∫ ω in {ω | 2 ≤ N h ω}, _ ∂P‖
    _ ≤ Real.exp ((h : ℝ) * (lam : ℝ)) *
        ((Real.exp ((t : ℝ) * (lam : ℝ)) * c0MaxNorm f) * P.real {ω | 2 ≤ N h ω}) :=
      mul_le_mul_of_nonneg_left hint (Real.exp_pos _).le
    _ = (Real.exp ((h : ℝ) * (lam : ℝ)) * P.real {ω | 2 ≤ N h ω}) *
        Real.exp ((t : ℝ) * (lam : ℝ)) * max ‖f 1‖ ‖f (-1)‖ := by dsimp only [c0MaxNorm]; ring
    _ = (Real.exp ((h : ℝ) * (lam : ℝ)) - 1 - (lam : ℝ) * (h : ℝ)) *
        Real.exp ((t : ℝ) * (lam : ℝ)) * max ‖f 1‖ ‖f (-1)‖ := by
      rw [exp_mul_measureReal_two_le hN h]

end Papers.arxiv_2510_12038
