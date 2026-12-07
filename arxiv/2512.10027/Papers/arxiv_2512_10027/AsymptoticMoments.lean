module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yassin Bahid, Eduardo Corona, Nancy
   Rodriguez, "A Mass Preserving Numerical Scheme for Kinetic Equations that Model Social
   Phenomena", arXiv:2512.10027 (v1), https://arxiv.org/abs/2512.10027. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_10027.SocialPushforward

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Moment Dynamics and Asymptotic Convergence for Single-Subsystem Social Transitions

This module formalizes the moment, variance, threshold-deviation, and subpopulation-moment
evolution equations and global $t \to \infty$ asymptotic convergence for the single-subsystem
Dirac-delta kinetic equation on $[0, 1]$ across all four social transition families (`phiLeft`,
`phiRight`, `phiToward`, `phiAway`) of Yassin Bahid, Eduardo Corona, and Nancy Rodriguez,
*"A Mass Preserving Numerical Scheme for Kinetic Equations that Model Social Phenomena"*
(`arXiv:2512.10027v1`), under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.10027».firstMoment`, `Papers.«arxiv-2512.10027».secondMoment`,
  `Papers.«arxiv-2512.10027».kineticVariance`, `Papers.«arxiv-2512.10027».leftSubpopMoment`,
  `Papers.«arxiv-2512.10027».rightSubpopMoment`, `Papers.«arxiv-2512.10027».upperThresholdDev`,
  `Papers.«arxiv-2512.10027».lowerThresholdDev`, and
  `Papers.«arxiv-2512.10027».moment_and_variance_bounds_of_isNonnegState`.
- `Papers.«arxiv-2512.10027».hasDerivWithinAt_firstMoment_phiLeft`,
  `Papers.«arxiv-2512.10027».hasDerivWithinAt_kineticVariance_phiLeft`,
  `Papers.«arxiv-2512.10027».firstMoment_phiLeft_eq_Ici`, and
  `Papers.«arxiv-2512.10027».tendsto_moments_phiLeft_atTop`.
- `Papers.«arxiv-2512.10027».hasDerivWithinAt_firstMoment_phiRight`,
  `Papers.«arxiv-2512.10027».hasDerivWithinAt_kineticVariance_phiRight`,
  `Papers.«arxiv-2512.10027».one_sub_firstMoment_phiRight_eq_Ici`, and
  `Papers.«arxiv-2512.10027».tendsto_moments_phiRight_atTop`.
- `Papers.«arxiv-2512.10027».hasDerivWithinAt_upperThresholdDev_phiToward`,
  `Papers.«arxiv-2512.10027».hasDerivWithinAt_lowerThresholdDev_phiToward`,
  `Papers.«arxiv-2512.10027».hasDerivWithinAt_firstMoment_phiToward`,
  `Papers.«arxiv-2512.10027».thresholdDev_mul_phiToward_eq_Ici`, and
  `Papers.«arxiv-2512.10027».tendsto_moments_phiToward_atTop`.
- `Papers.«arxiv-2512.10027».subpopMass_phiAway_eq_initial_Ici`,
  `Papers.«arxiv-2512.10027».hasDerivWithinAt_leftSubpopMoment_one_phiAway`,
  `Papers.«arxiv-2512.10027».hasDerivWithinAt_rightSubpopMoment_one_phiAway`, and
  `Papers.«arxiv-2512.10027».tendsto_subpopMoments_phiAway_atTop`.
- `Papers.«arxiv-2512.10027».unitConstInitialState`,
  `Papers.«arxiv-2512.10027».phiLeft_variance_deriv_ne_truncated`,
  `Papers.«arxiv-2512.10027».phiRight_variance_deriv_ne_truncated`,
  `Papers.«arxiv-2512.10027».phiToward_firstMoment_deriv_ne_uncoupled`, and
  `Papers.«arxiv-2512.10027».phiAway_subpopMoment_deriv_ne_uncoupled`.

## Source correspondence

- `main.tex`, Appendix B (lines 1052–1097):
  Equations (11)–(15).
- Statement discrepancies in intermediate ODE displays (`arXiv:2512.10027v1`), while all
  qualitative $t \to \infty$ convergence claims hold unconditionally: Equation (12) omits
  $+\gamma^2 m_2^2$; Equation (13) writes $m_1$ for $(1 - m_1)$ and omits
  $+\gamma^2 (\int_0^1 (1 - u)^2 f\,du)^2$; Equation (14) writes $-\gamma (m_1 - a)^2$ for
  $-\gamma m_1 d_+ + \gamma (1 - m_1) d_-$; and Equation (15) uncouples
  $(m_1^L)' = -\gamma m_1^L m_1$ and $(m_1^R)' = \gamma (m_0^R - m_1^R)(1 - m_1)$.
-/

public section

open MeasureTheory Set Filter TopologicalSpace
open scoped ENNReal NNReal Topology ContDiff

namespace Papers.arxiv_2512_10027

/-! ### 1. Moments, Subpopulation Moments, Threshold Deviations, and State Bounds -/

/-- First moment $m_1(f) = \int_0^1 u f_0(u)\,du$ of a single-subsystem state on $[0, 1]$. -/
noncomputable def firstMoment (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) : ℝ :=
  ∫ u in Set.Icc (0 : ℝ) 1, u * (f 0 : ℝ → ℝ) u

/-- Unfolding identity for `firstMoment`. -/
theorem firstMoment_def (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) :
    firstMoment f = ∫ u in Set.Icc (0 : ℝ) 1, u * (f 0 : ℝ → ℝ) u := by rfl

/-- Second moment $m_2(f) = \int_0^1 u^2 f_0(u)\,du$ of a single-subsystem state on $[0, 1]$. -/
noncomputable def secondMoment (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) : ℝ :=
  ∫ u in Set.Icc (0 : ℝ) 1, u ^ 2 * (f 0 : ℝ → ℝ) u

/-- Unfolding identity for `secondMoment`. -/
theorem secondMoment_def (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) :
    secondMoment f = ∫ u in Set.Icc (0 : ℝ) 1, u ^ 2 * (f 0 : ℝ → ℝ) u := by rfl

/-- Variance $\mathrm{Var}(f) = m_2(f) - m_1(f)^2$ of a single-subsystem state on $[0, 1]$. -/
noncomputable def kineticVariance (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) : ℝ :=
  secondMoment f - (firstMoment f) ^ 2

/-- Unfolding identity for `kineticVariance`. -/
theorem kineticVariance_def (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) :
    kineticVariance f = secondMoment f - (firstMoment f) ^ 2 := by rfl

/-- Left subpopulation $i$-th moment $m_i^L(f) = \int_{[0, a] \cap [0, 1]} u^i f_0(u)\,du$. -/
noncomputable def leftSubpopMoment (a : ℝ) (i : ℕ)
    (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) : ℝ :=
  ∫ u in Set.Icc 0 a ∩ Set.Icc (0 : ℝ) 1, u ^ i * (f 0 : ℝ → ℝ) u

/-- Unfolding identity for `leftSubpopMoment`. -/
theorem leftSubpopMoment_def (a : ℝ) (i : ℕ) (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) :
    leftSubpopMoment a i f =
      ∫ u in Set.Icc 0 a ∩ Set.Icc (0 : ℝ) 1, u ^ i * (f 0 : ℝ → ℝ) u := by rfl

/-- Right subpopulation $i$-th moment $m_i^R(f) = \int_{(a, 1] \cap [0, 1]} u^i f_0(u)\,du$. -/
noncomputable def rightSubpopMoment (a : ℝ) (i : ℕ)
    (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) : ℝ :=
  ∫ u in Set.Ioc a 1 ∩ Set.Icc (0 : ℝ) 1, u ^ i * (f 0 : ℝ → ℝ) u

/-- Unfolding identity for `rightSubpopMoment`. -/
theorem rightSubpopMoment_def (a : ℝ) (i : ℕ) (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) :
    rightSubpopMoment a i f =
      ∫ u in Set.Ioc a 1 ∩ Set.Icc (0 : ℝ) 1, u ^ i * (f 0 : ℝ → ℝ) u := by rfl

/-- Upper one-sided threshold deviation $\int_0^1 \max(u - a, 0) f_0(u)\,du$. -/
noncomputable def upperThresholdDev (a : ℝ) (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) : ℝ :=
  ∫ u in Set.Icc (0 : ℝ) 1, max (u - a) 0 * (f 0 : ℝ → ℝ) u

/-- Unfolding identity for `upperThresholdDev`. -/
theorem upperThresholdDev_def (a : ℝ) (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) :
    upperThresholdDev a f = ∫ u in Set.Icc (0 : ℝ) 1, max (u - a) 0 * (f 0 : ℝ → ℝ) u := by rfl

/-- Lower one-sided threshold deviation $\int_0^1 \max(a - u, 0) f_0(u)\,du$. -/
noncomputable def lowerThresholdDev (a : ℝ) (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) : ℝ :=
  ∫ u in Set.Icc (0 : ℝ) 1, max (a - u) 0 * (f 0 : ℝ → ℝ) u

/-- Unfolding identity for `lowerThresholdDev`. -/
theorem lowerThresholdDev_def (a : ℝ) (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) :
    lowerThresholdDev a f = ∫ u in Set.Icc (0 : ℝ) 1, max (a - u) 0 * (f 0 : ℝ → ℝ) u := by rfl

private lemma totalMass_single_eq (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) :
    totalMass f = ∫ u in Set.Icc (0 : ℝ) 1, (f 0 : ℝ → ℝ) u := by
  rw [totalMass_def, Fin.sum_univ_one, subsystemMass_def]

private lemma integrable_mul_state_Icc {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ)
    {M : ℝ} (hψ_bdd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |ψ u| ≤ M)
    (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) :
    Integrable (fun u ↦ ψ u * (f 0 : ℝ → ℝ) u)
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) := by
  refine Integrable.mono' ((L1.integrable_coeFn (f 0)).norm.const_mul M)
    (hψ_meas.aestronglyMeasurable.mul (L1.integrable_coeFn (f 0)).aestronglyMeasurable) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with u hu
  rw [norm_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hψ_bdd u hu) (norm_nonneg ((f 0 : ℝ → ℝ) u))

private lemma integrable_cont_mul_state_Icc {ψ : ℝ → ℝ} (hψ : Continuous ψ)
    (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) :
    Integrable (fun u ↦ ψ u * (f 0 : ℝ → ℝ) u)
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  exact integrable_mul_state_Icc hψ.measurable
    (fun u hu ↦ by simpa [Real.norm_eq_abs] using hM u hu) f

private lemma integral_cont_mul_state_mono_Icc {ψ₁ ψ₂ : ℝ → ℝ}
    (hψ₁ : Continuous ψ₁) (hψ₂ : Continuous ψ₂)
    {f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)} (hf : IsNonnegState f)
    (hle : ∀ u ∈ Set.Icc (0 : ℝ) 1, ψ₁ u ≤ ψ₂ u) :
    ∫ u in Set.Icc (0 : ℝ) 1, ψ₁ u * (f 0 : ℝ → ℝ) u ≤
      ∫ u in Set.Icc (0 : ℝ) 1, ψ₂ u * (f 0 : ℝ → ℝ) u := by
  refine integral_mono_ae (integrable_cont_mul_state_Icc hψ₁ f)
    (integrable_cont_mul_state_Icc hψ₂ f) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc, isNonnegState_iff.mp hf 0] with u hu hfu
  exact mul_le_mul_of_nonneg_right (hle u hu) hfu

private lemma integral_one_sub_mul_state {f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)}
    (hm : totalMass f = 1) :
    ∫ u in Set.Icc (0 : ℝ) 1, (1 - u) * (f 0 : ℝ → ℝ) u = 1 - firstMoment f := by
  have hsub : (fun u ↦ (1 - u) * (f 0 : ℝ → ℝ) u) =
      fun u ↦ (f 0 : ℝ → ℝ) u - u * (f 0 : ℝ → ℝ) u := by ext u; ring
  rw [hsub, integral_sub (L1.integrable_coeFn (f 0))
    (integrable_cont_mul_state_Icc (by fun_prop) f), ← totalMass_single_eq, hm, ← firstMoment_def]

/-- For $a \in [0, 1]$, `leftSubpopMoment a i f` simplifies to the integral over $[0, a]$. -/
theorem leftSubpopMoment_eq_setIntegral_Icc {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (i : ℕ)
    (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) :
    leftSubpopMoment a i f = ∫ u in Set.Icc 0 a, u ^ i * (f 0 : ℝ → ℝ) u := by
  rw [leftSubpopMoment_def, Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right ha.2)]

/-- For $a \in [0, 1]$, `rightSubpopMoment a i f` equals the closed-interval integral over
$[a, 1]$ because $\{a\}$ is Lebesgue-null. -/
theorem rightSubpopMoment_eq_setIntegral_Icc {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (i : ℕ)
    (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) :
    rightSubpopMoment a i f = ∫ u in Set.Icc a 1, u ^ i * (f 0 : ℝ → ℝ) u := by
  have hinter : Set.Ioc a 1 ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc a 1 :=
    Set.inter_eq_left.mpr fun u hu ↦ ⟨ha.1.trans hu.1.le, hu.2⟩
  rw [rightSubpopMoment_def, hinter, ← integral_Icc_eq_integral_Ioc]

/-- Partition identity: for any $a \in [0, 1]$ and $i \in \mathbb{N}$, the left and right
subpopulation $i$-th moments sum to the full $i$-th moment over $[0, 1]$. -/
theorem leftSubpopMoment_add_rightSubpopMoment {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1) (i : ℕ)
    (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) :
    leftSubpopMoment a i f + rightSubpopMoment a i f =
      ∫ u in Set.Icc (0 : ℝ) 1, u ^ i * (f 0 : ℝ → ℝ) u := by
  let w : ℝ → ℝ := fun u ↦ u ^ i * (f 0 : ℝ → ℝ) u
  have hinterL : Set.Icc 0 a ∩ Set.Icc (0 : ℝ) 1 = Set.Icc 0 a :=
    Set.inter_eq_left.mpr (Set.Icc_subset_Icc_right ha.2)
  have hinterR : Set.Ioc a 1 ∩ Set.Icc (0 : ℝ) 1 = Set.Ioc a 1 :=
    Set.inter_eq_left.mpr fun u hu ↦ ⟨ha.1.trans hu.1.le, hu.2⟩
  have hint : IntegrableOn w (Set.Icc (0 : ℝ) 1) volume :=
    integrable_cont_mul_state_Icc (by fun_prop) f
  have hunion : Set.Icc 0 a ∪ Set.Ioc a 1 = Set.Icc (0 : ℝ) 1 :=
    Set.Icc_union_Ioc_eq_Icc ha.1 ha.2
  have hdisj : Disjoint (Set.Icc 0 a) (Set.Ioc a 1) :=
    Set.disjoint_left.mpr fun _ hu1 hu2 ↦ not_lt_of_ge hu1.2 hu2.1
  rw [leftSubpopMoment_def, rightSubpopMoment_def, hinterL, hinterR]
  change (∫ u in Set.Icc 0 a, w u) + (∫ u in Set.Ioc a 1, w u) = ∫ u in Set.Icc (0 : ℝ) 1, w u
  rw [← setIntegral_union hdisj measurableSet_Ioc
    (hint.mono_set (hunion ▸ Set.subset_union_left))
    (hint.mono_set (hunion ▸ Set.subset_union_right)), hunion]

/-- For unit-mass states, `firstMoment f - a` decomposes as the difference of upper and lower
threshold deviations. -/
theorem firstMoment_sub_eq_thresholdDev (a : ℝ)
    {f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)} (hm : totalMass f = 1) :
    firstMoment f - a = upperThresholdDev a f - lowerThresholdDev a f := by
  have hint_pos := integrable_cont_mul_state_Icc (ψ := fun u ↦ max (u - a) 0) (by fun_prop) f
  have hint_neg := integrable_cont_mul_state_Icc (ψ := fun u ↦ max (a - u) 0) (by fun_prop) f
  have hint_u := integrable_cont_mul_state_Icc (ψ := fun u ↦ u) (by fun_prop) f
  have hint_c := (L1.integrable_coeFn (f 0)).const_mul a
  rw [upperThresholdDev_def, lowerThresholdDev_def, ← integral_sub hint_pos hint_neg]
  have hpt : (fun u ↦ max (u - a) 0 * (f 0 : ℝ → ℝ) u - max (a - u) 0 * (f 0 : ℝ → ℝ) u) =
      fun u ↦ u * (f 0 : ℝ → ℝ) u - a * (f 0 : ℝ → ℝ) u := by
    ext u
    rcases le_total u a with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]; ring
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]; ring
  rw [hpt, integral_sub hint_u hint_c, integral_const_mul, ← firstMoment_def,
    ← totalMass_single_eq, hm, mul_one]

/-- Centered second-moment identity: for any $c \in \mathbb{R}$ and unit-mass state $f$,
$\int_0^1 (u - c)^2 f_0(u)\,du = \mathrm{Var}(f) + (m_1(f) - c)^2$. -/
theorem integral_sub_sq_eq_kineticVariance_add (c : ℝ)
    {f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)} (hm : totalMass f = 1) :
    ∫ u in Set.Icc (0 : ℝ) 1, (u - c) ^ 2 * (f 0 : ℝ → ℝ) u =
      kineticVariance f + (firstMoment f - c) ^ 2 := by
  have hint2 := integrable_cont_mul_state_Icc (ψ := fun u ↦ u ^ 2) (by fun_prop) f
  have hint1 := integrable_cont_mul_state_Icc (ψ := fun u ↦ u) (by fun_prop) f
  have hint0 := L1.integrable_coeFn (f 0)
  have hexp : (fun u ↦ (u - c) ^ 2 * (f 0 : ℝ → ℝ) u) =
      fun u ↦ (u ^ 2 * (f 0 : ℝ → ℝ) u - (2 * c) * (u * (f 0 : ℝ → ℝ) u)) +
        c ^ 2 * (f 0 : ℝ → ℝ) u := by ext u; ring
  have h12 : Integrable (fun u ↦ u ^ 2 * (f 0 : ℝ → ℝ) u - (2 * c) * (u * (f 0 : ℝ → ℝ) u))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) := hint2.sub (hint1.const_mul (2 * c))
  rw [hexp, integral_add h12 (hint0.const_mul (c ^ 2)),
    integral_sub hint2 (hint1.const_mul (2 * c)), integral_const_mul, integral_const_mul,
    ← secondMoment_def, ← firstMoment_def, ← totalMass_single_eq, hm, kineticVariance_def]
  ring

/-- Sharp moment and variance bounds for non-negative unit-mass states on $[0, 1]$:
$0 \le m_1 \le 1$, $0 \le m_2 \le m_1$, $0 \le \mathrm{Var}(f) \le m_1$, and
$\mathrm{Var}(f) \le 1 - m_1$. -/
theorem moment_and_variance_bounds_of_isNonnegState
    {f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)}
    (hf : IsNonnegState f) (hm : totalMass f = 1) :
    (0 ≤ firstMoment f ∧ firstMoment f ≤ 1) ∧
      (0 ≤ secondMoment f ∧ secondMoment f ≤ firstMoment f) ∧
      (0 ≤ kineticVariance f ∧ kineticVariance f ≤ firstMoment f ∧
        kineticVariance f ≤ 1 - firstMoment f) := by
  have hm1_0 : 0 ≤ firstMoment f := by
    simpa [firstMoment_def] using integral_cont_mul_state_mono_Icc (ψ₁ := fun _ ↦ 0)
      (ψ₂ := fun u ↦ u) continuous_const (by fun_prop) hf fun _ hu ↦ hu.1
  have hm1_1 : firstMoment f ≤ 1 := by
    simpa [firstMoment_def, ← totalMass_single_eq, hm] using integral_cont_mul_state_mono_Icc
      (ψ₁ := fun u ↦ u) (ψ₂ := fun _ ↦ 1) (by fun_prop) continuous_const hf fun _ hu ↦ hu.2
  have hm2_0 : 0 ≤ secondMoment f := by
    simpa [secondMoment_def] using integral_cont_mul_state_mono_Icc (ψ₁ := fun _ ↦ 0)
      (ψ₂ := fun u ↦ u ^ 2) continuous_const (by fun_prop) hf fun u _ ↦ sq_nonneg u
  have hm2_m1 : secondMoment f ≤ firstMoment f := by
    rw [secondMoment_def, firstMoment_def]
    exact integral_cont_mul_state_mono_Icc (by fun_prop) (by fun_prop) hf
      fun u hu ↦ by nlinarith [hu.1, hu.2]
  have hvar_0 : 0 ≤ kineticVariance f := by
    have hsq := integral_sub_sq_eq_kineticVariance_add (firstMoment f) hm
    rw [sub_self, sq, mul_zero, add_zero] at hsq; rw [← hsq]
    refine integral_nonneg_of_ae ?_
    filter_upwards [isNonnegState_iff.mp hf 0] with u hfu using mul_nonneg (sq_nonneg _) hfu
  have hvar_m1 : kineticVariance f ≤ firstMoment f := by
    rw [kineticVariance_def]; linarith [sq_nonneg (firstMoment f)]
  have hvar_1m1 : kineticVariance f ≤ 1 - firstMoment f := by
    have hsq := integral_sub_sq_eq_kineticVariance_add 1 hm
    have hle := integral_cont_mul_state_mono_Icc (ψ₁ := fun u ↦ (u - 1) ^ 2)
      (ψ₂ := fun u ↦ 1 - u) (by fun_prop) (by fun_prop) hf fun u hu ↦ by nlinarith [hu.1, hu.2]
    rw [integral_one_sub_mul_state hm] at hle
    linarith [sq_nonneg (firstMoment f - 1)]
  exact ⟨⟨hm1_0, hm1_1⟩, ⟨hm2_0, hm2_m1⟩, ⟨hvar_0, hvar_m1, hvar_1m1⟩⟩

/-- For any threshold $a \in [0, 1]$ and non-negative unit-mass state $f$, the variance is
dominated by the sum of upper and lower threshold deviations. -/
theorem kineticVariance_le_thresholdDev_add {a : ℝ} (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)}
    (hf : IsNonnegState f) (hm : totalMass f = 1) :
    kineticVariance f ≤ upperThresholdDev a f + lowerThresholdDev a f := by
  have hsq := integral_sub_sq_eq_kineticVariance_add a hm
  have hint_pos := integrable_cont_mul_state_Icc (ψ := fun u ↦ max (u - a) 0) (by fun_prop) f
  have hint_neg := integrable_cont_mul_state_Icc (ψ := fun u ↦ max (a - u) 0) (by fun_prop) f
  have hle : ∫ u in Set.Icc (0 : ℝ) 1, (u - a) ^ 2 * (f 0 : ℝ → ℝ) u ≤
      ∫ u in Set.Icc (0 : ℝ) 1, (max (u - a) 0 + max (a - u) 0) * (f 0 : ℝ → ℝ) u := by
    refine integral_cont_mul_state_mono_Icc (by fun_prop) (by fun_prop) hf fun u hu ↦ ?_
    rcases le_total u a with h | h
    · rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h), zero_add]
      nlinarith [hu.1, ha.2]
    · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h), add_zero]
      nlinarith [hu.2, ha.1]
  have hadd : (fun u ↦ (max (u - a) 0 + max (a - u) 0) * (f 0 : ℝ → ℝ) u) =
      fun u ↦ max (u - a) 0 * (f 0 : ℝ → ℝ) u + max (a - u) 0 * (f 0 : ℝ → ℝ) u := by ext u; ring
  rw [hadd, integral_add hint_pos hint_neg, ← upperThresholdDev_def, ← lowerThresholdDev_def] at hle
  linarith [sq_nonneg (firstMoment f - a)]

/-! ### 2. Observable Differentiation, Real Riccati Solution, and Monotone Decay Helpers -/

private lemma hasDerivWithinAt_Icc_observable {φ₀ : ℝ → ℝ → ℝ}
    (hφ₀_qmp : QuasiMeasurePreserving (Function.uncurry φ₀)
      ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
    (hφ₀_maps : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, φ₀ x y ∈ Set.Icc (0 : ℝ) 1)
    {s : Set ℝ} {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)} {t : ℝ}
    (ht : HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
      (fun _ _ ↦ 0) (fun _ _ ↦ φ₀) (fun _ _ _ _ ↦ 1) (f t)) s t)
    {ψ : ℝ → ℝ} (hψ_meas : Measurable ψ) {M : ℝ} (hψ_bdd : ∀ u ∈ Set.Icc (0 : ℝ) 1, |ψ u| ≤ M) :
    HasDerivWithinAt (fun τ ↦ ∫ u in Set.Icc (0 : ℝ) 1, ψ u * (f τ 0 : ℝ → ℝ) u)
      ((∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
          ψ (φ₀ x y) * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y) -
        (∫ x in Set.Icc (0 : ℝ) 1, ψ x * (f t 0 : ℝ → ℝ) x) * totalMass (f t)) s t := by
  let ψind : ℝ → ℝ := (Set.Icc (0 : ℝ) 1).indicator ψ
  have hψind_bdd : ∀ x, |ψind x| ≤ max M 0 := fun x ↦ by
    dsimp only [ψind]; rw [Set.indicator_apply]; split_ifs with hx
    · exact (hψ_bdd x hx).trans (le_max_left _ _)
    · simp
  have hd := hasDerivWithinAt_singleSub_test_dirac measurableSet_Icc hφ₀_qmp ht
    (hψ_meas.indicator measurableSet_Icc) (max M 0) hψind_bdd
  have hfun : (fun τ ↦ ∫ u in Set.Icc (0 : ℝ) 1, ψind u * (f τ 0 : ℝ → ℝ) u) =
      fun τ ↦ ∫ u in Set.Icc (0 : ℝ) 1, ψ u * (f τ 0 : ℝ → ℝ) u := by
    ext τ; exact setIntegral_congr_fun measurableSet_Icc fun u hu ↦ by
      simp [ψind, Set.indicator_of_mem hu]
  rw [hfun] at hd
  refine hd.congr_deriv ?_
  have hgain : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
      ψind (φ₀ x y) * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y) =
      ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        ψ (φ₀ x y) * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y :=
    setIntegral_congr_fun measurableSet_Icc fun x hx ↦
      setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
        simp [ψind, Set.indicator_of_mem (hφ₀_maps x hx y hy)]
  have hloss : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
      ψind x * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y) =
      (∫ x in Set.Icc (0 : ℝ) 1, ψ x * (f t 0 : ℝ → ℝ) x) * totalMass (f t) := by
    have h1 : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        ψind x * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y) =
        ∫ x in Set.Icc (0 : ℝ) 1, (ψ x * (f t 0 : ℝ → ℝ) x) * totalMass (f t) := by
      refine setIntegral_congr_fun measurableSet_Icc fun x hx ↦ ?_
      dsimp only [ψind]; rw [Set.indicator_of_mem hx, totalMass_single_eq, ← integral_const_mul]
    rw [h1, integral_mul_const]
  rw [hgain, hloss]

private lemma hasDerivWithinAt_cont_Icc {φ₀ : ℝ → ℝ → ℝ}
    (hφ₀_qmp : QuasiMeasurePreserving (Function.uncurry φ₀)
      ((Measure.restrict volume (Set.Icc (0 : ℝ) 1)).prod
        (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)))
    (hφ₀_maps : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1, φ₀ x y ∈ Set.Icc (0 : ℝ) 1)
    {s : Set ℝ} {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)} {t : ℝ}
    (ht : HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
      (fun _ _ ↦ 0) (fun _ _ ↦ φ₀) (fun _ _ _ _ ↦ 1) (f t)) s t)
    {ψ : ℝ → ℝ} (hψ : Continuous ψ) :
    HasDerivWithinAt (fun τ ↦ ∫ u in Set.Icc (0 : ℝ) 1, ψ u * (f τ 0 : ℝ → ℝ) u)
      ((∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
          ψ (φ₀ x y) * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y) -
        (∫ x in Set.Icc (0 : ℝ) 1, ψ x * (f t 0 : ℝ → ℝ) x) * totalMass (f t)) s t := by
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hψ.continuousOn
  exact hasDerivWithinAt_Icc_observable hφ₀_qmp hφ₀_maps ht hψ.measurable
    fun u hu ↦ by simpa [Real.norm_eq_abs] using hM u hu

private lemma integral_Icc_prod_three {c₁ c₂ c₃ : ℝ} {α₁ β₁ α₂ β₂ α₃ β₃ : ℝ → ℝ}
    {f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)}
    (hiα₁ : Integrable (fun u ↦ α₁ u * (f 0 : ℝ → ℝ) u) (Measure.restrict volume (Set.Icc 0 1)))
    (hiβ₁ : Integrable (fun u ↦ β₁ u * (f 0 : ℝ → ℝ) u) (Measure.restrict volume (Set.Icc 0 1)))
    (hiα₂ : Integrable (fun u ↦ α₂ u * (f 0 : ℝ → ℝ) u) (Measure.restrict volume (Set.Icc 0 1)))
    (hiβ₂ : Integrable (fun u ↦ β₂ u * (f 0 : ℝ → ℝ) u) (Measure.restrict volume (Set.Icc 0 1)))
    (hiα₃ : Integrable (fun u ↦ α₃ u * (f 0 : ℝ → ℝ) u) (Measure.restrict volume (Set.Icc 0 1)))
    (hiβ₃ : Integrable (fun u ↦ β₃ u * (f 0 : ℝ → ℝ) u) (Measure.restrict volume (Set.Icc 0 1))) :
    (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        (c₁ * (α₁ x * β₁ y) + c₂ * (α₂ x * β₂ y) + c₃ * (α₃ x * β₃ y)) *
          (f 0 : ℝ → ℝ) x * (f 0 : ℝ → ℝ) y) =
      c₁ * ((∫ x in Set.Icc (0 : ℝ) 1, α₁ x * (f 0 : ℝ → ℝ) x) *
          (∫ y in Set.Icc (0 : ℝ) 1, β₁ y * (f 0 : ℝ → ℝ) y)) +
        c₂ * ((∫ x in Set.Icc (0 : ℝ) 1, α₂ x * (f 0 : ℝ → ℝ) x) *
          (∫ y in Set.Icc (0 : ℝ) 1, β₂ y * (f 0 : ℝ → ℝ) y)) +
        c₃ * ((∫ x in Set.Icc (0 : ℝ) 1, α₃ x * (f 0 : ℝ → ℝ) x) *
          (∫ y in Set.Icc (0 : ℝ) 1, β₃ y * (f 0 : ℝ → ℝ) y)) := by
  let Iβ₁ := ∫ y in Set.Icc (0 : ℝ) 1, β₁ y * (f 0 : ℝ → ℝ) y
  let Iβ₂ := ∫ y in Set.Icc (0 : ℝ) 1, β₂ y * (f 0 : ℝ → ℝ) y
  let Iβ₃ := ∫ y in Set.Icc (0 : ℝ) 1, β₃ y * (f 0 : ℝ → ℝ) y
  have hinner : ∀ x : ℝ,
      (∫ y in Set.Icc (0 : ℝ) 1,
        (c₁ * (α₁ x * β₁ y) + c₂ * (α₂ x * β₂ y) + c₃ * (α₃ x * β₃ y)) *
          (f 0 : ℝ → ℝ) x * (f 0 : ℝ → ℝ) y) =
      (c₁ * Iβ₁) * (α₁ x * (f 0 : ℝ → ℝ) x) + (c₂ * Iβ₂) * (α₂ x * (f 0 : ℝ → ℝ) x) +
        (c₃ * Iβ₃) * (α₃ x * (f 0 : ℝ → ℝ) x) := fun x ↦ by
    have hpt : (fun y ↦ (c₁ * (α₁ x * β₁ y) + c₂ * (α₂ x * β₂ y) + c₃ * (α₃ x * β₃ y)) *
        (f 0 : ℝ → ℝ) x * (f 0 : ℝ → ℝ) y) =
        fun y ↦ ((c₁ * (α₁ x * (f 0 : ℝ → ℝ) x)) * (β₁ y * (f 0 : ℝ → ℝ) y) +
          (c₂ * (α₂ x * (f 0 : ℝ → ℝ) x)) * (β₂ y * (f 0 : ℝ → ℝ) y)) +
          (c₃ * (α₃ x * (f 0 : ℝ → ℝ) x)) * (β₃ y * (f 0 : ℝ → ℝ) y) := by ext y; ring
    have h12β : Integrable (fun y ↦ (c₁ * (α₁ x * (f 0 : ℝ → ℝ) x)) * (β₁ y * (f 0 : ℝ → ℝ) y) +
        (c₂ * (α₂ x * (f 0 : ℝ → ℝ) x)) * (β₂ y * (f 0 : ℝ → ℝ) y))
        (Measure.restrict volume (Set.Icc 0 1)) := (hiβ₁.const_mul _).add (hiβ₂.const_mul _)
    rw [hpt, integral_add h12β (hiβ₃.const_mul _),
      integral_add (hiβ₁.const_mul _) (hiβ₂.const_mul _),
      integral_const_mul, integral_const_mul, integral_const_mul]
    dsimp only [Iβ₁, Iβ₂, Iβ₃]; ring
  have h12α : Integrable (fun x ↦ (c₁ * Iβ₁) * (α₁ x * (f 0 : ℝ → ℝ) x) +
      (c₂ * Iβ₂) * (α₂ x * (f 0 : ℝ → ℝ) x)) (Measure.restrict volume (Set.Icc 0 1)) :=
    (hiα₁.const_mul _).add (hiα₂.const_mul _)
  rw [setIntegral_congr_fun measurableSet_Icc fun x _ ↦ hinner x,
    integral_add h12α (hiα₃.const_mul _),
    integral_add (hiα₁.const_mul _) (hiα₂.const_mul _),
    integral_const_mul, integral_const_mul, integral_const_mul]
  dsimp only [Iβ₁, Iβ₂, Iβ₃]; ring

private lemma integral_Icc_prod_cont_three (c₁ c₂ c₃ : ℝ) (α₁ β₁ α₂ β₂ α₃ β₃ : ℝ → ℝ)
    (hα₁ : Continuous α₁) (hβ₁ : Continuous β₁) (hα₂ : Continuous α₂) (hβ₂ : Continuous β₂)
    (hα₃ : Continuous α₃) (hβ₃ : Continuous β₃)
    (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) :
    (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        (c₁ * (α₁ x * β₁ y) + c₂ * (α₂ x * β₂ y) + c₃ * (α₃ x * β₃ y)) *
          (f 0 : ℝ → ℝ) x * (f 0 : ℝ → ℝ) y) =
      c₁ * ((∫ x in Set.Icc (0 : ℝ) 1, α₁ x * (f 0 : ℝ → ℝ) x) *
          (∫ y in Set.Icc (0 : ℝ) 1, β₁ y * (f 0 : ℝ → ℝ) y)) +
        c₂ * ((∫ x in Set.Icc (0 : ℝ) 1, α₂ x * (f 0 : ℝ → ℝ) x) *
          (∫ y in Set.Icc (0 : ℝ) 1, β₂ y * (f 0 : ℝ → ℝ) y)) +
        c₃ * ((∫ x in Set.Icc (0 : ℝ) 1, α₃ x * (f 0 : ℝ → ℝ) x) *
          (∫ y in Set.Icc (0 : ℝ) 1, β₃ y * (f 0 : ℝ → ℝ) y)) :=
  integral_Icc_prod_three
    (integrable_cont_mul_state_Icc hα₁ f) (integrable_cont_mul_state_Icc hβ₁ f)
    (integrable_cont_mul_state_Icc hα₂ f) (integrable_cont_mul_state_Icc hβ₂ f)
    (integrable_cont_mul_state_Icc hα₃ f) (integrable_cont_mul_state_Icc hβ₃ f)

private lemma integral_Icc_prod_cont_two (c₁ c₂ : ℝ) (α₁ β₁ α₂ β₂ : ℝ → ℝ)
    (hα₁ : Continuous α₁) (hβ₁ : Continuous β₁) (hα₂ : Continuous α₂) (hβ₂ : Continuous β₂)
    (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) :
    (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        (c₁ * (α₁ x * β₁ y) + c₂ * (α₂ x * β₂ y)) *
          (f 0 : ℝ → ℝ) x * (f 0 : ℝ → ℝ) y) =
      c₁ * ((∫ x in Set.Icc (0 : ℝ) 1, α₁ x * (f 0 : ℝ → ℝ) x) *
          (∫ y in Set.Icc (0 : ℝ) 1, β₁ y * (f 0 : ℝ → ℝ) y)) +
        c₂ * ((∫ x in Set.Icc (0 : ℝ) 1, α₂ x * (f 0 : ℝ → ℝ) x) *
          (∫ y in Set.Icc (0 : ℝ) 1, β₂ y * (f 0 : ℝ → ℝ) y)) := by
  simpa using integral_Icc_prod_cont_three c₁ c₂ 0 α₁ β₁ α₂ β₂ (fun _ ↦ 0) (fun _ ↦ 0)
    hα₁ hβ₁ hα₂ hβ₂ continuous_const continuous_const f

private lemma antitoneOn_Ici_of_hasDerivWithinAt_nonpos {g g' : ℝ → ℝ} {T₀ : ℝ}
    (hd : ∀ t ∈ Set.Ici T₀, HasDerivWithinAt g (g' t) (Set.Ici T₀) t)
    (hnonpos : ∀ t ∈ Set.Ici T₀, g' t ≤ 0) :
    AntitoneOn g (Set.Ici T₀) := by
  intro a ha b _ hab
  rcases eq_or_lt_of_le hab with rfl | hlt
  · exact le_rfl
  · have hg_cont : ContinuousOn g (Set.Icc a b) :=
      ContinuousOn.mono (fun s (hs : s ∈ Set.Ici T₀) ↦ (hd s hs).continuousWithinAt)
        (fun _ (hs : _ ∈ Set.Icc a b) ↦ ha.trans hs.1)
    have hg_deriv : ∀ s ∈ Set.Ioo a b, HasDerivAt g (g' s) s := fun s (hs : s ∈ Set.Ioo a b) ↦
      (hd s (ha.trans hs.1.le)).hasDerivAt (Ici_mem_nhds (lt_of_le_of_lt ha hs.1))
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hg_cont hg_deriv
    have hba : 0 < b - a := sub_pos.mpr hlt
    have hmul := mul_nonpos_of_nonpos_of_nonneg (hslope ▸ hnonpos c (ha.trans hc.1.le)) hba.le
    rw [div_mul_cancel₀ _ hba.ne'] at hmul
    linarith

private lemma exists_tendsto_of_antitoneOn_nonneg_Ici {g : ℝ → ℝ}
    (hant : AntitoneOn g (Set.Ici 0)) (hnn : ∀ t ∈ Set.Ici 0, 0 ≤ g t) :
    ∃ L : ℝ, 0 ≤ L ∧ (∀ t ∈ Set.Ici 0, L ≤ g t) ∧ Tendsto g atTop (𝓝 L) := by
  let S : Set ℝ := g '' Set.Ici 0
  have hne : S.Nonempty := ⟨g 0, 0, le_rfl, rfl⟩
  have hbdd : BddBelow S := ⟨0, by rintro _ ⟨t, ht, rfl⟩; exact hnn t ht⟩
  refine ⟨sInf S, le_csInf hne (by rintro _ ⟨t, ht, rfl⟩; exact hnn t ht),
    fun t ht ↦ csInf_le hbdd ⟨t, ht, rfl⟩, Metric.tendsto_atTop.mpr fun ε hε ↦ ?_⟩
  obtain ⟨_, ⟨t₀, ht₀, rfl⟩, hlt⟩ := exists_lt_of_csInf_lt hne (lt_add_of_pos_right (sInf S) hε)
  refine ⟨t₀, fun t ht ↦ ?_⟩
  have hge : sInf S ≤ g t := csInf_le hbdd ⟨t, ht₀.trans ht, rfl⟩
  have hle : g t ≤ g t₀ := hant ht₀ (ht₀.trans ht) ht
  rw [Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hge)]; linarith

private lemma false_of_hasDerivWithinAt_le_neg_const_Ici {g g' : ℝ → ℝ} {T₀ c : ℝ}
    (hT₀ : 0 ≤ T₀) (hc : 0 < c) (hnn : ∀ t ∈ Set.Ici T₀, 0 ≤ g t)
    (hd : ∀ t ∈ Set.Ici T₀, HasDerivWithinAt g (g' t) (Set.Ici 0) t)
    (hle : ∀ t ∈ Set.Ici T₀, g' t ≤ -c) : False := by
  have hgT₀ : 0 ≤ g T₀ := hnn T₀ le_rfl
  let T₁ : ℝ := T₀ + (g T₀ + 1) / c
  have hlt : T₀ < T₁ := lt_add_of_pos_right T₀ (div_pos (by linarith) hc)
  have hd_sub : ∀ t ∈ Set.Ici T₀, HasDerivWithinAt g (g' t) (Set.Ici T₀) t :=
    fun t ht ↦ (hd t ht).mono (Set.Ici_subset_Ici.mpr hT₀)
  have hg_cont : ContinuousOn g (Set.Icc T₀ T₁) :=
    ContinuousOn.mono (fun s (hs : s ∈ Set.Ici T₀) ↦ (hd_sub s hs).continuousWithinAt)
      (fun _ (hs : _ ∈ Set.Icc T₀ T₁) ↦ hs.1)
  have hg_deriv : ∀ s ∈ Set.Ioo T₀ T₁, HasDerivAt g (g' s) s :=
    fun s (hs : s ∈ Set.Ioo T₀ T₁) ↦ (hd_sub s hs.1.le).hasDerivAt (Ici_mem_nhds hs.1)
  obtain ⟨s, hs, hslope⟩ := exists_hasDerivAt_eq_slope g g' hlt hg_cont hg_deriv
  have hpos : 0 < T₁ - T₀ := sub_pos.mpr hlt
  have hmul := mul_le_mul_of_nonneg_right (hslope ▸ hle s hs.1.le) hpos.le
  have hdiff : T₁ - T₀ = (g T₀ + 1) / c := by simp [T₁]
  rw [div_mul_cancel₀ _ hpos.ne', hdiff, neg_mul, mul_div_cancel₀ _ hc.ne'] at hmul
  linarith [hnn T₁ hlt.le]

private lemma tendsto_zero_of_hasDerivWithinAt_le_neg_sq {g g' : ℝ → ℝ} {γ : ℝ} (hγ : 0 < γ)
    (hnn : ∀ t ∈ Set.Ici 0, 0 ≤ g t)
    (hd : ∀ t ∈ Set.Ici 0, HasDerivWithinAt g (g' t) (Set.Ici 0) t)
    (hle : ∀ t ∈ Set.Ici 0, g' t ≤ -γ * (g t) ^ 2) :
    Tendsto g atTop (𝓝 0) := by
  have hant : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_Ici_of_hasDerivWithinAt_nonpos hd fun t ht ↦
      (hle t ht).trans (by nlinarith [sq_nonneg (g t)])
  obtain ⟨L, hL0, hL_le, hlim⟩ := exists_tendsto_of_antitoneOn_nonneg_Ici hant hnn
  rcases eq_or_lt_of_le hL0 with rfl | hL_pos
  · exact hlim
  · exfalso
    refine false_of_hasDerivWithinAt_le_neg_const_Ici le_rfl (mul_pos hγ (sq_pos_of_pos hL_pos))
      hnn hd fun t ht ↦ ?_
    have hsq : L ^ 2 ≤ (g t) ^ 2 := sq_le_sq' (by linarith [hL_le t ht]) (hL_le t ht)
    linarith [hle t ht, mul_le_mul_of_nonneg_left hsq hγ.le]

private lemma riccati_inv_of_hasDerivWithinAt_Ici {g : ℝ → ℝ} {γ : ℝ} (hγ : 0 ≤ γ)
    (hnn : ∀ t ∈ Set.Ici 0, 0 ≤ g t)
    (hd : ∀ t ∈ Set.Ici 0, HasDerivWithinAt g (-γ * (g t) ^ 2) (Set.Ici 0) t)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    g t = g 0 / (1 + γ * g 0 * t) := by
  let q : ℝ → ℝ := fun τ ↦ g 0 / (1 + γ * g 0 * τ)
  have hden_pos : ∀ τ ∈ Set.Ici (0 : ℝ), 0 < 1 + γ * g 0 * τ := fun τ hτ ↦ by
    linarith [mul_nonneg (mul_nonneg hγ (hnn 0 le_rfl)) hτ]
  have hq_nn : ∀ τ ∈ Set.Ici (0 : ℝ), 0 ≤ q τ := fun τ hτ ↦
    div_nonneg (hnn 0 le_rfl) (hden_pos τ hτ).le
  have hq_deriv : ∀ τ ∈ Set.Ici (0 : ℝ), HasDerivWithinAt q (-γ * (q τ) ^ 2) (Set.Ici 0) τ := by
    intro τ hτ
    have hlin : HasDerivAt (fun s ↦ 1 + γ * g 0 * s) (γ * g 0) τ := by
      simpa using ((hasDerivAt_id τ).const_mul (γ * g 0)).const_add 1
    have hdiv : HasDerivWithinAt q _ (Set.Ici 0) τ :=
      ((hasDerivAt_const τ (g 0)).div hlin (hden_pos τ hτ).ne').hasDerivWithinAt
    refine hdiv.congr_deriv ?_
    dsimp only [q]
    have hne : 1 + γ * g 0 * τ ≠ 0 := (hden_pos τ hτ).ne'
    field_simp; ring
  let z : ℝ → ℝ := fun τ ↦ (g τ - q τ) ^ 2
  have hz_deriv : ∀ τ ∈ Set.Ici (0 : ℝ),
      HasDerivWithinAt z (-2 * γ * (g τ + q τ) * z τ) (Set.Ici 0) τ := fun τ hτ ↦ by
    have hp : HasDerivWithinAt z _ (Set.Ici 0) τ := ((hd τ hτ).sub (hq_deriv τ hτ)).pow 2
    exact hp.congr_deriv (by simp only [z, Pi.sub_apply]; ring)
  have hant : AntitoneOn z (Set.Ici 0) :=
    antitoneOn_Ici_of_hasDerivWithinAt_nonpos hz_deriv fun τ hτ ↦ by
      linarith [mul_nonneg (mul_nonneg (show 0 ≤ 2 * γ by linarith)
        (add_nonneg (hnn τ hτ) (hq_nn τ hτ))) (sq_nonneg (g τ - q τ))]
  have hz0 : z 0 = 0 := by simp [z, q]
  have hzt : z t = 0 := le_antisymm ((hant le_rfl ht ht).trans_eq hz0) (sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hzt)

private lemma tendsto_riccati_inv_atTop {m₀ γ : ℝ} (hm₀ : 0 ≤ m₀) (hγ : 0 < γ) :
    Tendsto (fun t : ℝ ↦ m₀ / (1 + γ * m₀ * t)) atTop (𝓝 0) := by
  rcases eq_or_lt_of_le hm₀ with rfl | hm₀_pos
  · simp
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using tendsto_inv_atTop_zero.const_mul (γ⁻¹)) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact div_nonneg hm₀_pos.le (by positivity)
    · filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
      calc
        m₀ / (1 + γ * m₀ * t) ≤ m₀ / (γ * m₀ * t) :=
          div_le_div_of_nonneg_left hm₀_pos.le (by positivity) (by linarith)
        _ = γ⁻¹ * t⁻¹ := by field_simp

private lemma hasDerivWithinAt_unique_Ici_zero {g : ℝ → ℝ} {d₁ d₂ : ℝ}
    (h₁ : HasDerivWithinAt g d₁ (Set.Ici 0) 0) (h₂ : HasDerivWithinAt g d₂ (Set.Ici 0) 0) :
    d₁ = d₂ :=
  (h₁.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl)).symm.trans
    (h₂.derivWithin (uniqueDiffOn_Ici 0 0 le_rfl))

/-! ### 3. Smooth Uniform Unit-Density Initial State and Baseline Moments -/

private lemma setIntegral_Icc_eq_sub_of_hasDerivAt {a b : ℝ} (hab : a ≤ b) (F g : ℝ → ℝ)
    (hg : Continuous g) (hF : ∀ x, HasDerivAt F (g x) x) :
    ∫ u in Set.Icc a b, g u = F b - F a := by
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hF x) (hg.intervalIntegrable a b)

/-- Exact baseline moments of `unitConstInitialState`: $m_1 = 1/2$, $m_2 = 1/3$, and
$\mathrm{Var} = 1/12$. -/
theorem moments_unitConstInitialState :
    firstMoment unitConstInitialState = 1 / 2 ∧
      secondMoment unitConstInitialState = 1 / 3 ∧
      kineticVariance unitConstInitialState = 1 / 12 := by
  have hm1 : firstMoment unitConstInitialState = 1 / 2 := by
    have hcae : (fun u ↦ u * (unitConstInitialState 0 : ℝ → ℝ) u)
        =ᵐ[Measure.restrict volume (Set.Icc (0 : ℝ) 1)] fun u ↦ u := by
      filter_upwards [unitConstInitialState_coeFn_ae] with u hu; rw [hu, mul_one]
    rw [firstMoment_def, integral_congr_ae hcae, setIntegral_Icc_eq_sub_of_hasDerivAt zero_le_one
      (fun x ↦ x ^ 2 / 2) (fun u ↦ u) (by fun_prop)
      (fun x ↦ by convert ((hasDerivAt_pow 2 x).div_const 2) using 1; ring)]
    norm_num
  have hm2 : secondMoment unitConstInitialState = 1 / 3 := by
    have hcae : (fun u ↦ u ^ 2 * (unitConstInitialState 0 : ℝ → ℝ) u)
        =ᵐ[Measure.restrict volume (Set.Icc (0 : ℝ) 1)] fun u ↦ u ^ 2 := by
      filter_upwards [unitConstInitialState_coeFn_ae] with u hu; rw [hu, mul_one]
    rw [secondMoment_def, integral_congr_ae hcae, setIntegral_Icc_eq_sub_of_hasDerivAt zero_le_one
      (fun x ↦ x ^ 3 / 3) (fun u ↦ u ^ 2) (by fun_prop)
      (fun x ↦ by convert ((hasDerivAt_pow 3 x).div_const 3) using 1; ring)]
    norm_num
  exact ⟨hm1, hm2, by rw [kineticVariance_def, hm1, hm2]; norm_num⟩

/-! ### 4. Lowering Transition `phiLeft`: Exact ODEs, Closed Form, and Counterexample -/

/-- Exact first-moment ODE $m_1'(t) = -\gamma m_1(t)^2$ along any differentiable solution of the
single-subsystem lowering model `phiLeft γ` ($\gamma \in [0, 1]$) at unit mass. -/
theorem hasDerivWithinAt_firstMoment_phiLeft {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {s : Set ℝ} {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)} {t : ℝ}
    (ht : HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
      (fun _ _ ↦ 0) (fun _ _ ↦ phiLeft γ) (fun _ _ _ _ ↦ 1) (f t)) s t)
    (hm : totalMass (f t) = 1) :
    HasDerivWithinAt (fun τ ↦ firstMoment (f τ)) (-γ * (firstMoment (f t)) ^ 2) s t := by
  refine (hasDerivWithinAt_cont_Icc (quasiMeasurePreserving_phiLeft hγ0 hγ1)
    (fun _ hx _ hy ↦ phiLeft_mem_Icc hγ0 hγ1 hx hy) ht (ψ := fun u ↦ u)
    (by fun_prop)).congr_deriv ?_
  have hpt : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
      phiLeft γ x y * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y) =
      ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        (1 * (x * 1) + (-γ) * (x * y)) * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y :=
    setIntegral_congr_fun measurableSet_Icc fun x _ ↦
      setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by rw [phiLeft_def]; ring
  rw [hpt, integral_Icc_prod_cont_two 1 (-γ) (fun x ↦ x) (fun _ ↦ 1) (fun x ↦ x) (fun y ↦ y)
    (by fun_prop) continuous_const (by fun_prop) (by fun_prop) (f t)]
  simp only [one_mul, ← firstMoment_def, ← totalMass_single_eq, hm]; ring

/-- Exact second-moment ODE $m_2'(t) = -2\gamma m_1(t) m_2(t) + \gamma^2 m_2(t)^2$ for `phiLeft γ`
($\gamma \in [0, 1]$) at unit mass. -/
theorem hasDerivWithinAt_secondMoment_phiLeft {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {s : Set ℝ} {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)} {t : ℝ}
    (ht : HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
      (fun _ _ ↦ 0) (fun _ _ ↦ phiLeft γ) (fun _ _ _ _ ↦ 1) (f t)) s t)
    (hm : totalMass (f t) = 1) :
    HasDerivWithinAt (fun τ ↦ secondMoment (f τ))
      (-2 * γ * firstMoment (f t) * secondMoment (f t) + γ ^ 2 * (secondMoment (f t)) ^ 2) s t := by
  refine (hasDerivWithinAt_cont_Icc (quasiMeasurePreserving_phiLeft hγ0 hγ1)
    (fun _ hx _ hy ↦ phiLeft_mem_Icc hγ0 hγ1 hx hy) ht (ψ := fun u ↦ u ^ 2)
    (by fun_prop)).congr_deriv ?_
  have hpt : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
      (phiLeft γ x y) ^ 2 * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y) =
      ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        (1 * (x ^ 2 * 1) + (-2 * γ) * (x ^ 2 * y) + (γ ^ 2) * (x ^ 2 * y ^ 2)) *
          (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y :=
    setIntegral_congr_fun measurableSet_Icc fun x _ ↦
      setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by rw [phiLeft_def]; ring
  rw [hpt, integral_Icc_prod_cont_three 1 (-2 * γ) (γ ^ 2)
    (fun x ↦ x ^ 2) (fun _ ↦ 1) (fun x ↦ x ^ 2) (fun y ↦ y) (fun x ↦ x ^ 2) (fun y ↦ y ^ 2)
    (by fun_prop) continuous_const (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (f t)]
  simp only [one_mul, ← firstMoment_def, ← secondMoment_def, ← totalMass_single_eq, hm]; ring

/-- Exact variance ODE $\mathrm{Var}'(t) = -2\gamma m_1(t)\mathrm{Var}(t) + \gamma^2 m_2(t)^2$ for
`phiLeft γ` ($\gamma \in [0, 1]$) at unit mass. -/
theorem hasDerivWithinAt_kineticVariance_phiLeft {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {s : Set ℝ} {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)} {t : ℝ}
    (ht : HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
      (fun _ _ ↦ 0) (fun _ _ ↦ phiLeft γ) (fun _ _ _ _ ↦ 1) (f t)) s t)
    (hm : totalMass (f t) = 1) :
    HasDerivWithinAt (fun τ ↦ kineticVariance (f τ))
      (-2 * γ * firstMoment (f t) * kineticVariance (f t) +
        γ ^ 2 * (secondMoment (f t)) ^ 2) s t := by
  have hsub : HasDerivWithinAt (fun τ ↦ kineticVariance (f τ)) _ s t :=
    (hasDerivWithinAt_secondMoment_phiLeft hγ0 hγ1 ht hm).sub
      ((hasDerivWithinAt_firstMoment_phiLeft hγ0 hγ1 ht hm).pow 2)
  exact hsub.congr_deriv (by rw [kineticVariance_def]; ring)

/-- Closed-form first-moment trajectory $m_1(t) = m_1(0) / (1 + \gamma m_1(0) t)$ on $[0, \infty)$
for `phiLeft γ` ($\gamma \in [0, 1]$). -/
theorem firstMoment_phiLeft_eq_Ici {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)}
    (hd : ∀ t ∈ Set.Ici 0, HasDerivWithinAt f
      (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
        (fun _ _ ↦ 0) (fun _ _ ↦ phiLeft γ) (fun _ _ _ _ ↦ 1) (f t)) (Set.Ici 0) t)
    (hnn : ∀ t ∈ Set.Ici 0, IsNonnegState (f t)) (hm : ∀ t ∈ Set.Ici 0, totalMass (f t) = 1)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    firstMoment (f t) = firstMoment (f 0) / (1 + γ * firstMoment (f 0) * t) :=
  riccati_inv_of_hasDerivWithinAt_Ici hγ0
    (fun s hs ↦ (moment_and_variance_bounds_of_isNonnegState (hnn s hs) (hm s hs)).1.1)
    (fun s hs ↦ hasDerivWithinAt_firstMoment_phiLeft hγ0 hγ1 (hd s hs) (hm s hs)) ht

/-- Global $t \to \infty$ convergence $m_1(t) \to 0$ and $\mathrm{Var}(t) \to 0$ for `phiLeft γ`
($0 < \gamma \le 1$). -/
theorem tendsto_moments_phiLeft_atTop {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)}
    (hd : ∀ t ∈ Set.Ici 0, HasDerivWithinAt f
      (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
        (fun _ _ ↦ 0) (fun _ _ ↦ phiLeft γ) (fun _ _ _ _ ↦ 1) (f t)) (Set.Ici 0) t)
    (hnn : ∀ t ∈ Set.Ici 0, IsNonnegState (f t)) (hm : ∀ t ∈ Set.Ici 0, totalMass (f t) = 1) :
    Tendsto (fun t ↦ firstMoment (f t)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ kineticVariance (f t)) atTop (𝓝 0) := by
  have hm0 := (moment_and_variance_bounds_of_isNonnegState (hnn 0 le_rfl) (hm 0 le_rfl)).1.1
  have hm1_lim : Tendsto (fun t ↦ firstMoment (f t)) atTop (𝓝 0) :=
    (tendsto_riccati_inv_atTop hm0 hγ0).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (firstMoment_phiLeft_eq_Ici hγ0.le hγ1 hd hnn hm ht).symm)
  refine ⟨hm1_lim, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hm1_lim ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (moment_and_variance_bounds_of_isNonnegState (hnn t ht) (hm t ht)).2.2.1
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (moment_and_variance_bounds_of_isNonnegState (hnn t ht) (hm t ht)).2.2.2.1

/-- Smooth-density initial-derivative witness for `phiLeft γ` ($0 < \gamma \le 1$): on the global
$C^1$ solution from `unitConstInitialState`, $\mathrm{Var}'(0) = -\gamma/12 + \gamma^2/9$, which
differs strictly from $-2\gamma m_1(0)\mathrm{Var}(0) = -\gamma/12$. -/
theorem phiLeft_variance_deriv_ne_truncated {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1),
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = unitConstInitialState ∧
      (∀ t ∈ Set.Ici 0, HasDerivWithinAt f
        (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
          (fun _ _ ↦ 0) (fun _ _ ↦ phiLeft γ) (fun _ _ _ _ ↦ 1) (f t)) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) ∧
      HasDerivWithinAt (fun τ ↦ kineticVariance (f τ)) (-γ / 12 + γ ^ 2 / 9) (Set.Ici 0) 0 ∧
      -γ / 12 + γ ^ 2 / 9 ≠
        -2 * γ * firstMoment unitConstInitialState * kineticVariance unitConstInitialState ∧
      ¬ HasDerivWithinAt (fun τ ↦ kineticVariance (f τ))
        (-2 * γ * firstMoment (f 0) * kineticVariance (f 0)) (Set.Ici 0) 0 := by
  obtain ⟨hnn0, hm0⟩ := isNonnegState_and_totalMass_unitConstInitialState
  obtain ⟨f, hcd, hf0, hd, hnn, hm, _⟩ :=
    existsUnique_singleSub_phiLeft_Ici hγ0.le hγ1 hnn0 hm0
  obtain ⟨hm1, hm2, hvar⟩ := moments_unitConstInitialState
  have hdv : HasDerivWithinAt (fun τ ↦ kineticVariance (f τ))
      (-γ / 12 + γ ^ 2 / 9) (Set.Ici 0) 0 :=
    (hasDerivWithinAt_kineticVariance_phiLeft hγ0.le hγ1 (hd 0 le_rfl) (hm 0 le_rfl)).congr_deriv
      (by rw [hf0, hm1, hm2, hvar]; ring)
  have hne : -γ / 12 + γ ^ 2 / 9 ≠
      -2 * γ * firstMoment unitConstInitialState * kineticVariance unitConstInitialState := by
    rw [hm1, hvar]; intro h; nlinarith [sq_pos_of_pos hγ0]
  exact ⟨f, hcd, hf0, hd, hnn, hm, hdv, hne,
    fun hbad ↦ hne (hf0 ▸ hasDerivWithinAt_unique_Ici_zero hdv hbad)⟩

/-! ### 5. Reinforcing Transition `phiRight`: Exact ODEs, Closed Form, and Counterexample -/

/-- Exact first-moment ODE $m_1'(t) = \gamma (1 - m_1(t))^2$ for `phiRight γ` ($\gamma \in [0, 1]$)
at unit mass. -/
theorem hasDerivWithinAt_firstMoment_phiRight {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {s : Set ℝ} {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)} {t : ℝ}
    (ht : HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
      (fun _ _ ↦ 0) (fun _ _ ↦ phiRight γ) (fun _ _ _ _ ↦ 1) (f t)) s t)
    (hm : totalMass (f t) = 1) :
    HasDerivWithinAt (fun τ ↦ firstMoment (f τ)) (γ * (1 - firstMoment (f t)) ^ 2) s t := by
  refine (hasDerivWithinAt_cont_Icc (quasiMeasurePreserving_phiRight hγ0 hγ1)
    (fun _ hx _ hy ↦ phiRight_mem_Icc hγ0 hγ1 hx hy) ht (ψ := fun u ↦ u)
    (by fun_prop)).congr_deriv ?_
  have hpt : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
      phiRight γ x y * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y) =
      ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        (1 * (x * 1) + γ * ((1 - x) * (1 - y))) * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y :=
    setIntegral_congr_fun measurableSet_Icc fun x _ ↦
      setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by rw [phiRight_def]; ring
  rw [hpt, integral_Icc_prod_cont_two 1 γ (fun x ↦ x) (fun _ ↦ 1) (fun x ↦ 1 - x) (fun y ↦ 1 - y)
    (by fun_prop) continuous_const (by fun_prop) (by fun_prop) (f t),
    integral_one_sub_mul_state hm]
  simp only [one_mul, ← firstMoment_def, ← totalMass_single_eq, hm]; ring

/-- Exact variance ODE
$\mathrm{Var}'(t) = -2\gamma (1 - m_1(t))\mathrm{Var}(t)
+ \gamma^2 (\int_0^1 (1 - u)^2 f(t, u)\,du)^2$
for `phiRight γ` ($\gamma \in [0, 1]$) at unit mass. -/
theorem hasDerivWithinAt_kineticVariance_phiRight {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {s : Set ℝ} {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)} {t : ℝ}
    (ht : HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
      (fun _ _ ↦ 0) (fun _ _ ↦ phiRight γ) (fun _ _ _ _ ↦ 1) (f t)) s t)
    (hm : totalMass (f t) = 1) :
    HasDerivWithinAt (fun τ ↦ kineticVariance (f τ))
      (-2 * γ * (1 - firstMoment (f t)) * kineticVariance (f t) +
        γ ^ 2 * (∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ 2 * (f t 0 : ℝ → ℝ) u) ^ 2) s t := by
  have hxx2 : ∫ u in Set.Icc (0 : ℝ) 1, (u - u ^ 2) * (f t 0 : ℝ → ℝ) u =
      firstMoment (f t) - secondMoment (f t) := by
    have hsub : (fun u ↦ (u - u ^ 2) * (f t 0 : ℝ → ℝ) u) =
        fun u ↦ u * (f t 0 : ℝ → ℝ) u - u ^ 2 * (f t 0 : ℝ → ℝ) u := by ext u; ring
    rw [hsub, integral_sub (integrable_cont_mul_state_Icc (by fun_prop) (f t))
      (integrable_cont_mul_state_Icc (by fun_prop) (f t)), ← firstMoment_def, ← secondMoment_def]
  have hd2 : HasDerivWithinAt (fun τ ↦ secondMoment (f τ))
      (2 * γ * (firstMoment (f t) - secondMoment (f t)) * (1 - firstMoment (f t)) +
        γ ^ 2 * (∫ u in Set.Icc (0 : ℝ) 1, (1 - u) ^ 2 * (f t 0 : ℝ → ℝ) u) ^ 2) s t := by
    refine (hasDerivWithinAt_cont_Icc (quasiMeasurePreserving_phiRight hγ0 hγ1)
      (fun _ hx _ hy ↦ phiRight_mem_Icc hγ0 hγ1 hx hy) ht (ψ := fun u ↦ u ^ 2)
      (by fun_prop)).congr_deriv ?_
    have hpt : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        (phiRight γ x y) ^ 2 * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y) =
        ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
          (1 * (x ^ 2 * 1) + (2 * γ) * ((x - x ^ 2) * (1 - y)) +
              (γ ^ 2) * ((1 - x) ^ 2 * (1 - y) ^ 2)) *
            (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y :=
      setIntegral_congr_fun measurableSet_Icc fun x _ ↦
        setIntegral_congr_fun measurableSet_Icc fun y _ ↦ by rw [phiRight_def]; ring
    rw [hpt, integral_Icc_prod_cont_three 1 (2 * γ) (γ ^ 2)
      (fun x ↦ x ^ 2) (fun _ ↦ 1) (fun x ↦ x - x ^ 2) (fun y ↦ 1 - y)
      (fun x ↦ (1 - x) ^ 2) (fun y ↦ (1 - y) ^ 2)
      (by fun_prop) continuous_const (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (f t),
      integral_one_sub_mul_state hm, hxx2]
    simp only [one_mul, ← secondMoment_def, ← totalMass_single_eq, hm]; ring
  have hsub : HasDerivWithinAt (fun τ ↦ kineticVariance (f τ)) _ s t :=
    hd2.sub ((hasDerivWithinAt_firstMoment_phiRight hγ0 hγ1 ht hm).pow 2)
  exact hsub.congr_deriv (by rw [kineticVariance_def]; ring)

/-- Closed-form trajectory $1 - m_1(t) = (1 - m_1(0)) / (1 + \gamma (1 - m_1(0)) t)$ on
$[0, \infty)$ for `phiRight γ` ($\gamma \in [0, 1]$). -/
theorem one_sub_firstMoment_phiRight_eq_Ici {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)}
    (hd : ∀ t ∈ Set.Ici 0, HasDerivWithinAt f
      (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
        (fun _ _ ↦ 0) (fun _ _ ↦ phiRight γ) (fun _ _ _ _ ↦ 1) (f t)) (Set.Ici 0) t)
    (hnn : ∀ t ∈ Set.Ici 0, IsNonnegState (f t)) (hm : ∀ t ∈ Set.Ici 0, totalMass (f t) = 1)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    1 - firstMoment (f t) = (1 - firstMoment (f 0)) / (1 + γ * (1 - firstMoment (f 0)) * t) :=
  riccati_inv_of_hasDerivWithinAt_Ici hγ0
    (fun s hs ↦ sub_nonneg.mpr
      (moment_and_variance_bounds_of_isNonnegState (hnn s hs) (hm s hs)).1.2)
    (fun s hs ↦ by
      simpa using (hasDerivWithinAt_firstMoment_phiRight hγ0 hγ1 (hd s hs) (hm s hs)).const_sub 1)
    ht

/-- Unconditional global $t \to \infty$ convergence $m_1(t) \to 1$ and $\mathrm{Var}(t) \to 0$ for
`phiRight γ` ($0 < \gamma \le 1$). -/
theorem tendsto_moments_phiRight_atTop {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)}
    (hd : ∀ t ∈ Set.Ici 0, HasDerivWithinAt f
      (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
        (fun _ _ ↦ 0) (fun _ _ ↦ phiRight γ) (fun _ _ _ _ ↦ 1) (f t)) (Set.Ici 0) t)
    (hnn : ∀ t ∈ Set.Ici 0, IsNonnegState (f t)) (hm : ∀ t ∈ Set.Ici 0, totalMass (f t) = 1) :
    Tendsto (fun t ↦ firstMoment (f t)) atTop (𝓝 1) ∧
      Tendsto (fun t ↦ kineticVariance (f t)) atTop (𝓝 0) := by
  have h1m0 : 0 ≤ 1 - firstMoment (f 0) :=
    sub_nonneg.mpr (moment_and_variance_bounds_of_isNonnegState (hnn 0 le_rfl) (hm 0 le_rfl)).1.2
  have hgap : Tendsto (fun t ↦ 1 - firstMoment (f t)) atTop (𝓝 0) :=
    (tendsto_riccati_inv_atTop h1m0 hγ0).congr' (by
      filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (one_sub_firstMoment_phiRight_eq_Ici hγ0.le hγ1 hd hnn hm ht).symm)
  have hm1_lim : Tendsto (fun t ↦ firstMoment (f t)) atTop (𝓝 1) := by
    have h := (tendsto_const_nhds (x := (1 : ℝ))).sub hgap
    simpa [sub_sub_cancel, sub_zero] using h
  refine ⟨hm1_lim, tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hgap ?_ ?_⟩
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (moment_and_variance_bounds_of_isNonnegState (hnn t ht) (hm t ht)).2.2.1
  · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (moment_and_variance_bounds_of_isNonnegState (hnn t ht) (hm t ht)).2.2.2.2

/-- Smooth-density initial-derivative witness for `phiRight γ` ($0 < \gamma \le 1$): on the global
$C^1$ solution from `unitConstInitialState`, $\mathrm{Var}'(0) = -\gamma/12 + \gamma^2/9$, which
differs strictly from $-2\gamma m_1(0)\mathrm{Var}(0) = -\gamma/12$. -/
theorem phiRight_variance_deriv_ne_truncated {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1),
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = unitConstInitialState ∧
      (∀ t ∈ Set.Ici 0, HasDerivWithinAt f
        (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
          (fun _ _ ↦ 0) (fun _ _ ↦ phiRight γ) (fun _ _ _ _ ↦ 1) (f t)) (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) ∧
      HasDerivWithinAt (fun τ ↦ kineticVariance (f τ)) (-γ / 12 + γ ^ 2 / 9) (Set.Ici 0) 0 ∧
      -γ / 12 + γ ^ 2 / 9 ≠
        -2 * γ * firstMoment unitConstInitialState * kineticVariance unitConstInitialState ∧
      ¬ HasDerivWithinAt (fun τ ↦ kineticVariance (f τ))
        (-2 * γ * firstMoment (f 0) * kineticVariance (f 0)) (Set.Ici 0) 0 := by
  obtain ⟨hnn0, hm0⟩ := isNonnegState_and_totalMass_unitConstInitialState
  obtain ⟨f, hcd, hf0, hd, hnn, hm, _⟩ :=
    existsUnique_singleSub_phiRight_Ici hγ0.le hγ1 hnn0 hm0
  obtain ⟨hm1, _, hvar⟩ := moments_unitConstInitialState
  have hr2 : ∫ u in Set.Icc (0 : ℝ) 1,
      (1 - u) ^ 2 * (unitConstInitialState 0 : ℝ → ℝ) u = 1 / 3 := by
    have heq : (fun u ↦ (1 - u) ^ 2 * (unitConstInitialState 0 : ℝ → ℝ) u) =
        fun u ↦ (u - 1) ^ 2 * (unitConstInitialState 0 : ℝ → ℝ) u := by ext u; ring
    rw [heq, integral_sub_sq_eq_kineticVariance_add 1 hm0, hm1, hvar]; norm_num
  have hdv : HasDerivWithinAt (fun τ ↦ kineticVariance (f τ))
      (-γ / 12 + γ ^ 2 / 9) (Set.Ici 0) 0 :=
    (hasDerivWithinAt_kineticVariance_phiRight hγ0.le hγ1 (hd 0 le_rfl) (hm 0 le_rfl)).congr_deriv
      (by rw [hf0, hm1, hvar, hr2]; ring)
  have hne : -γ / 12 + γ ^ 2 / 9 ≠
      -2 * γ * firstMoment unitConstInitialState * kineticVariance unitConstInitialState := by
    rw [hm1, hvar]; intro h; nlinarith [sq_pos_of_pos hγ0]
  exact ⟨f, hcd, hf0, hd, hnn, hm, hdv, hne,
    fun hbad ↦ hne (hf0 ▸ hasDerivWithinAt_unique_Ici_zero hdv hbad)⟩

/-! ### 6. Attractive Threshold `phiToward`: Deviation ODEs, Convergence, and Counterexample -/

private lemma max_phiToward_sub_eq {γ a x y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    max (phiToward γ a x y - a) 0 = max (x - a) 0 * (1 - γ * y) := by
  have h1γy : 0 ≤ 1 - γ * y := by linarith [mul_le_of_le_one_right hγ0 hy.2]
  have h1γ1y : 0 ≤ 1 - γ * (1 - y) := by
    linarith [mul_le_of_le_one_right hγ0 (show 1 - y ≤ 1 by linarith [hy.1])]
  by_cases hgt : a < x
  · rw [phiToward_of_gt hgt, max_eq_left (sub_nonneg.mpr hgt.le),
      show x - γ * (x - a) * y - a = (x - a) * (1 - γ * y) by ring,
      max_eq_left (mul_nonneg (sub_nonneg.mpr hgt.le) h1γy)]
  · have hle : x ≤ a := not_lt.mp hgt
    rw [phiToward_of_le hle, max_eq_right (sub_nonpos.mpr hle), zero_mul,
      show x + γ * (a - x) * (1 - y) - a = -((a - x) * (1 - γ * (1 - y))) by ring,
      max_eq_right (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hle) h1γ1y))]

private lemma max_sub_phiToward_eq {γ a x y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    max (a - phiToward γ a x y) 0 = max (a - x) 0 * (1 - γ * (1 - y)) := by
  have h1γy : 0 ≤ 1 - γ * y := by linarith [mul_le_of_le_one_right hγ0 hy.2]
  have h1γ1y : 0 ≤ 1 - γ * (1 - y) := by
    linarith [mul_le_of_le_one_right hγ0 (show 1 - y ≤ 1 by linarith [hy.1])]
  by_cases hgt : a < x
  · rw [phiToward_of_gt hgt, max_eq_right (sub_nonpos.mpr hgt.le), zero_mul,
      show a - (x - γ * (x - a) * y) = -((x - a) * (1 - γ * y)) by ring,
      max_eq_right (neg_nonpos.mpr (mul_nonneg (sub_nonneg.mpr hgt.le) h1γy))]
  · have hle : x ≤ a := not_lt.mp hgt
    rw [phiToward_of_le hle, max_eq_left (sub_nonneg.mpr hle),
      show a - (x + γ * (a - x) * (1 - y)) = (a - x) * (1 - γ * (1 - y)) by ring,
      max_eq_left (mul_nonneg (sub_nonneg.mpr hle) h1γ1y)]

/-- Exact ODE $d_+'(t) = -\gamma m_1(t) d_+(t)$ for `upperThresholdDev` under `phiToward γ a`
($\gamma \in [0, 1]$, $a \in [0, 1]$) at unit mass. -/
theorem hasDerivWithinAt_upperThresholdDev_phiToward {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {s : Set ℝ} {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)} {t : ℝ}
    (ht : HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
      (fun _ _ ↦ 0) (fun _ _ ↦ phiToward γ a) (fun _ _ _ _ ↦ 1) (f t)) s t)
    (hm : totalMass (f t) = 1) :
    HasDerivWithinAt (fun τ ↦ upperThresholdDev a (f τ))
      (-γ * firstMoment (f t) * upperThresholdDev a (f t)) s t := by
  refine (hasDerivWithinAt_cont_Icc (quasiMeasurePreserving_phiToward hγ0 hγ1 ha)
    (fun _ hx _ hy ↦ phiToward_mem_Icc hγ0 hγ1 ha hx hy) ht
    (ψ := fun u ↦ max (u - a) 0) (by fun_prop)).congr_deriv ?_
  have hpt : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
      max (phiToward γ a x y - a) 0 * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y) =
      ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        (1 * (max (x - a) 0 * 1) + (-γ) * (max (x - a) 0 * y)) *
          (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y :=
    setIntegral_congr_fun measurableSet_Icc fun x _ ↦
      setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
        rw [max_phiToward_sub_eq hγ0 hγ1 hy]; ring
  rw [hpt, integral_Icc_prod_cont_two 1 (-γ)
    (fun x ↦ max (x - a) 0) (fun _ ↦ 1) (fun x ↦ max (x - a) 0) (fun y ↦ y)
    (by fun_prop) continuous_const (by fun_prop) (by fun_prop) (f t)]
  simp only [one_mul, ← upperThresholdDev_def, ← firstMoment_def, ← totalMass_single_eq, hm]; ring

/-- Exact ODE $d_-'(t) = -\gamma (1 - m_1(t)) d_-(t)$ for `lowerThresholdDev` under
`phiToward γ a` ($\gamma \in [0, 1]$, $a \in [0, 1]$) at unit mass. -/
theorem hasDerivWithinAt_lowerThresholdDev_phiToward {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {s : Set ℝ} {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)} {t : ℝ}
    (ht : HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
      (fun _ _ ↦ 0) (fun _ _ ↦ phiToward γ a) (fun _ _ _ _ ↦ 1) (f t)) s t)
    (hm : totalMass (f t) = 1) :
    HasDerivWithinAt (fun τ ↦ lowerThresholdDev a (f τ))
      (-γ * (1 - firstMoment (f t)) * lowerThresholdDev a (f t)) s t := by
  refine (hasDerivWithinAt_cont_Icc (quasiMeasurePreserving_phiToward hγ0 hγ1 ha)
    (fun _ hx _ hy ↦ phiToward_mem_Icc hγ0 hγ1 ha hx hy) ht
    (ψ := fun u ↦ max (a - u) 0) (by fun_prop)).congr_deriv ?_
  have hpt : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
      max (a - phiToward γ a x y) 0 * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y) =
      ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        (1 * (max (a - x) 0 * 1) + (-γ) * (max (a - x) 0 * (1 - y))) *
          (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y :=
    setIntegral_congr_fun measurableSet_Icc fun x _ ↦
      setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
        rw [max_sub_phiToward_eq hγ0 hγ1 hy]; ring
  rw [hpt, integral_Icc_prod_cont_two 1 (-γ)
    (fun x ↦ max (a - x) 0) (fun _ ↦ 1) (fun x ↦ max (a - x) 0) (fun y ↦ 1 - y)
    (by fun_prop) continuous_const (by fun_prop) (by fun_prop) (f t),
    integral_one_sub_mul_state hm]
  simp only [one_mul, ← lowerThresholdDev_def, ← totalMass_single_eq, hm]; ring

/-- Exact first-moment ODE $m_1'(t) = -\gamma m_1(t) d_+(t) + \gamma (1 - m_1(t)) d_-(t)$ for
`phiToward γ a` ($\gamma \in [0, 1]$, $a \in [0, 1]$) at unit mass. -/
theorem hasDerivWithinAt_firstMoment_phiToward {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {s : Set ℝ} {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)} {t : ℝ}
    (ht : HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
      (fun _ _ ↦ 0) (fun _ _ ↦ phiToward γ a) (fun _ _ _ _ ↦ 1) (f t)) s t)
    (hm : totalMass (f t) = 1) :
    HasDerivWithinAt (fun τ ↦ firstMoment (f τ))
      (-γ * firstMoment (f t) * upperThresholdDev a (f t) +
        γ * (1 - firstMoment (f t)) * lowerThresholdDev a (f t)) s t := by
  refine (hasDerivWithinAt_cont_Icc (quasiMeasurePreserving_phiToward hγ0 hγ1 ha)
    (fun _ hx _ hy ↦ phiToward_mem_Icc hγ0 hγ1 ha hx hy) ht
    (ψ := fun u ↦ u) (by fun_prop)).congr_deriv ?_
  have hpt : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
      phiToward γ a x y * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y) =
      ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        (1 * (x * 1) + (-γ) * (max (x - a) 0 * y) + γ * (max (a - x) 0 * (1 - y))) *
          (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y := by
    refine setIntegral_congr_fun measurableSet_Icc fun x _ ↦
      setIntegral_congr_fun measurableSet_Icc fun y _ ↦ ?_
    by_cases hgt : a < x
    · rw [phiToward_of_gt hgt, max_eq_left (sub_nonneg.mpr hgt.le),
        max_eq_right (sub_nonpos.mpr hgt.le)]; ring
    · have hle : x ≤ a := not_lt.mp hgt
      rw [phiToward_of_le hle, max_eq_right (sub_nonpos.mpr hle),
        max_eq_left (sub_nonneg.mpr hle)]; ring
  rw [hpt, integral_Icc_prod_cont_three 1 (-γ) γ
    (fun x ↦ x) (fun _ ↦ 1) (fun x ↦ max (x - a) 0) (fun y ↦ y)
    (fun x ↦ max (a - x) 0) (fun y ↦ 1 - y)
    (by fun_prop) continuous_const (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop) (f t),
    integral_one_sub_mul_state hm]
  simp only [one_mul, ← firstMoment_def, ← upperThresholdDev_def, ← lowerThresholdDev_def,
    ← totalMass_single_eq, hm]; ring

/-- Exponential decay $d_+(t) d_-(t) = d_+(0) d_-(0) e^{-\gamma t}$ on $[0, \infty)$ for
`phiToward γ a` ($\gamma \in [0, 1]$, $a \in [0, 1]$). -/
theorem thresholdDev_mul_phiToward_eq_Ici {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)}
    (hd : ∀ t ∈ Set.Ici 0, HasDerivWithinAt f
      (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
        (fun _ _ ↦ 0) (fun _ _ ↦ phiToward γ a) (fun _ _ _ _ ↦ 1) (f t)) (Set.Ici 0) t)
    (hm : ∀ t ∈ Set.Ici 0, totalMass (f t) = 1) {t : ℝ} (ht : t ∈ Set.Ici 0) :
    upperThresholdDev a (f t) * lowerThresholdDev a (f t) =
      upperThresholdDev a (f 0) * lowerThresholdDev a (f 0) * Real.exp (-γ * t) := by
  refine exp_decay_of_hasDerivWithinAt_Ici (g := fun τ ↦
    upperThresholdDev a (f τ) * lowerThresholdDev a (f τ)) (c := γ) (fun s hs ↦ ?_) ht
  exact ((hasDerivWithinAt_upperThresholdDev_phiToward hγ0 hγ1 ha (hd s hs) (hm s hs)).mul
    (hasDerivWithinAt_lowerThresholdDev_phiToward hγ0 hγ1 ha (hd s hs) (hm s hs))).congr_deriv
    (by ring)

/-- Unconditional global $t \to \infty$ convergence $d_+(t) \to 0$, $d_-(t) \to 0$, $m_1(t) \to a$,
and $\mathrm{Var}(t) \to 0$ for `phiToward γ a` ($0 < \gamma \le 1$, $a \in [0, 1]$). -/
theorem tendsto_moments_phiToward_atTop {γ a : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1)
    {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)}
    (hd : ∀ t ∈ Set.Ici 0, HasDerivWithinAt f
      (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
        (fun _ _ ↦ 0) (fun _ _ ↦ phiToward γ a) (fun _ _ _ _ ↦ 1) (f t)) (Set.Ici 0) t)
    (hnn : ∀ t ∈ Set.Ici 0, IsNonnegState (f t)) (hm : ∀ t ∈ Set.Ici 0, totalMass (f t) = 1) :
    Tendsto (fun t ↦ upperThresholdDev a (f t)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ lowerThresholdDev a (f t)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ firstMoment (f t)) atTop (𝓝 a) ∧
      Tendsto (fun t ↦ kineticVariance (f t)) atTop (𝓝 0) := by
  have hdu_nn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ upperThresholdDev a (f t) := fun t ht ↦ by
    rw [upperThresholdDev_def]; refine integral_nonneg_of_ae ?_
    filter_upwards [isNonnegState_iff.mp (hnn t ht) 0] with _ hfu
      using mul_nonneg (le_max_right _ _) hfu
  have hdl_nn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ lowerThresholdDev a (f t) := fun t ht ↦ by
    rw [lowerThresholdDev_def]; refine integral_nonneg_of_ae ?_
    filter_upwards [isNonnegState_iff.mp (hnn t ht) 0] with _ hfu
      using mul_nonneg (le_max_right _ _) hfu
  have hdu_d := fun t (ht : t ∈ Set.Ici (0 : ℝ)) ↦
    hasDerivWithinAt_upperThresholdDev_phiToward hγ0.le hγ1 ha (hd t ht) (hm t ht)
  have hdl_d := fun t (ht : t ∈ Set.Ici (0 : ℝ)) ↦
    hasDerivWithinAt_lowerThresholdDev_phiToward hγ0.le hγ1 ha (hd t ht) (hm t ht)
  have hdu_ant := antitoneOn_Ici_of_hasDerivWithinAt_nonpos hdu_d fun t ht ↦ by
    linarith [mul_nonneg (mul_nonneg hγ0.le
      (moment_and_variance_bounds_of_isNonnegState (hnn t ht) (hm t ht)).1.1) (hdu_nn t ht)]
  have hdl_ant := antitoneOn_Ici_of_hasDerivWithinAt_nonpos hdl_d fun t ht ↦ by
    linarith [mul_nonneg (mul_nonneg hγ0.le (sub_nonneg.mpr
      (moment_and_variance_bounds_of_isNonnegState (hnn t ht) (hm t ht)).1.2)) (hdl_nn t ht)]
  obtain ⟨Lu, hLu0, hLu_le, hLu_lim⟩ := exists_tendsto_of_antitoneOn_nonneg_Ici hdu_ant hdu_nn
  obtain ⟨Ll, hLl0, hLl_le, hLl_lim⟩ := exists_tendsto_of_antitoneOn_nonneg_Ici hdl_ant hdl_nn
  have hexp_zero : Tendsto (fun t : ℝ ↦ Real.exp (-γ * t)) atTop (𝓝 0) :=
    Real.tendsto_exp_atBot.comp (Filter.tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hγ0))
  have hprod_zero : Tendsto (fun t ↦ upperThresholdDev a (f t) * lowerThresholdDev a (f t))
      atTop (𝓝 0) := by
    have hc := hexp_zero.const_mul (upperThresholdDev a (f 0) * lowerThresholdDev a (f 0))
    rw [mul_zero] at hc
    exact hc.congr' (by filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      using (thresholdDev_mul_phiToward_eq_Ici hγ0.le hγ1 ha hd hm ht).symm)
  have hmul_eq : Lu * Ll = 0 := tendsto_nhds_unique (hLu_lim.mul hLl_lim) hprod_zero
  have hkill : ∀ (g q rate : ℝ → ℝ) (L : ℝ), 0 ≤ L →
      (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ g t) → (∀ t ∈ Set.Ici (0 : ℝ), L ≤ g t) →
      (∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ q t) → Tendsto q atTop (𝓝 0) →
      (∀ t ∈ Set.Ici (0 : ℝ), g t - q t ≤ rate t) →
      (∀ t ∈ Set.Ici (0 : ℝ), HasDerivWithinAt g (-γ * rate t * g t) (Set.Ici 0) t) → L = 0 := by
    intro g q rate L hL0 hg_nn hL_le hq_nn hq_lim hrate hg_d
    by_contra hne
    have hpos : 0 < L := lt_of_le_of_ne hL0 (Ne.symm hne)
    obtain ⟨T₀, hT₀⟩ := Metric.tendsto_atTop.mp hq_lim (L / 2) (half_pos hpos)
    refine false_of_hasDerivWithinAt_le_neg_const_Ici (le_max_right T₀ 0)
      (mul_pos (mul_pos hγ0 (half_pos hpos)) hpos)
      (fun t ht ↦ hg_nn t ((le_max_right T₀ 0).trans ht))
      (fun t ht ↦ hg_d t ((le_max_right T₀ 0).trans ht)) fun t ht ↦ ?_
    have ht0 : 0 ≤ t := (le_max_right T₀ 0).trans ht
    have hq_lt : q t < L / 2 := by
      have hd_dist := hT₀ t ((le_max_left T₀ 0).trans ht)
      rwa [Real.dist_eq, sub_zero, abs_of_nonneg (hq_nn t ht0)] at hd_dist
    have hr_ge : L / 2 ≤ rate t := by linarith [hL_le t ht0, hrate t ht0]
    linarith [mul_le_mul (mul_le_mul_of_nonneg_left hr_ge hγ0.le) (hL_le t ht0) hpos.le
      (mul_nonneg hγ0.le (show 0 ≤ rate t by linarith))]
  have hLu_zero : Lu = 0 := by
    by_contra hLu_ne
    have hLl_zero : Ll = 0 := (mul_eq_zero.mp hmul_eq).resolve_left hLu_ne
    exact hLu_ne (hkill _ _ (fun t ↦ firstMoment (f t)) Lu hLu0 hdu_nn hLu_le hdl_nn
      (hLl_zero ▸ hLl_lim)
      (fun t ht ↦ by linarith [firstMoment_sub_eq_thresholdDev a (hm t ht), ha.1]) hdu_d)
  have hLl_zero : Ll = 0 :=
    hkill _ _ (fun t ↦ 1 - firstMoment (f t)) Ll hLl0 hdl_nn hLl_le hdu_nn
      (hLu_zero ▸ hLu_lim)
      (fun t ht ↦ by linarith [firstMoment_sub_eq_thresholdDev a (hm t ht), ha.2]) hdl_d
  rw [hLu_zero] at hLu_lim; rw [hLl_zero] at hLl_lim
  have hm1_lim : Tendsto (fun t ↦ firstMoment (f t)) atTop (𝓝 a) := by
    have hcomb := (tendsto_const_nhds (x := a)).add (hLu_lim.sub hLl_lim)
    rw [sub_zero, add_zero] at hcomb
    refine hcomb.congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    linarith [firstMoment_sub_eq_thresholdDev a (hm t ht)]
  have hvar_lim : Tendsto (fun t ↦ kineticVariance (f t)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hLu_lim.add hLl_lim) ?_ ?_
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact (moment_and_variance_bounds_of_isNonnegState (hnn t ht) (hm t ht)).2.2.1
    · filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
      exact kineticVariance_le_thresholdDev_add ha (hnn t ht) (hm t ht)
  exact ⟨hLu_lim, hLl_lim, hm1_lim, hvar_lim⟩

/-- Smooth-density initial-derivative witness for `phiToward γ (1/4)` ($0 < \gamma \le 1$): on the
global $C^1$ solution from `unitConstInitialState`, $m_1'(0) = -\gamma/8$, which differs strictly
from $-\gamma (m_1(0) - 1/4)^2 = -\gamma/16$. -/
theorem phiToward_firstMoment_deriv_ne_uncoupled {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1),
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = unitConstInitialState ∧
      (∀ t ∈ Set.Ici 0, HasDerivWithinAt f
        (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
          (fun _ _ ↦ 0) (fun _ _ ↦ phiToward γ (1 / 4)) (fun _ _ _ _ ↦ 1) (f t))
        (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) ∧
      HasDerivWithinAt (fun τ ↦ firstMoment (f τ)) (-γ / 8) (Set.Ici 0) 0 ∧
      -γ / 8 ≠ -γ * (firstMoment unitConstInitialState - 1 / 4) ^ 2 ∧
      ¬ HasDerivWithinAt (fun τ ↦ firstMoment (f τ))
        (-γ * (firstMoment (f 0) - 1 / 4) ^ 2) (Set.Ici 0) 0 := by
  have ha : (1 / 4 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨hnn0, hm0⟩ := isNonnegState_and_totalMass_unitConstInitialState
  obtain ⟨f, hcd, hf0, hd, hnn, hm, _⟩ :=
    existsUnique_singleSub_phiToward_Ici hγ0.le hγ1 ha hnn0 hm0
  have hm1 := moments_unitConstInitialState.1
  have hdu0 : upperThresholdDev (1 / 4) unitConstInitialState = 9 / 32 := by
    let g : ℝ → ℝ := fun u ↦ max (u - 1 / 4) 0
    have hcae : (fun u ↦ g u * (unitConstInitialState 0 : ℝ → ℝ) u)
        =ᵐ[Measure.restrict volume (Set.Icc (0 : ℝ) 1)] g := by
      filter_upwards [unitConstInitialState_coeFn_ae] with u hu; rw [hu, mul_one]
    have hg_cont : Continuous g := by fun_prop
    have hunion : Set.Icc (0 : ℝ) (1 / 4) ∪ Set.Ioc (1 / 4) 1 = Set.Icc (0 : ℝ) 1 :=
      Set.Icc_union_Ioc_eq_Icc ha.1 ha.2
    have hdisj : Disjoint (Set.Icc (0 : ℝ) (1 / 4)) (Set.Ioc (1 / 4) 1) :=
      Set.disjoint_left.mpr fun _ hu1 hu2 ↦ not_lt_of_ge hu1.2 hu2.1
    have hint : IntegrableOn g (Set.Icc (0 : ℝ) 1) volume :=
      hg_cont.continuousOn.integrableOn_compact isCompact_Icc
    rw [upperThresholdDev_def]
    change ∫ u in Set.Icc (0 : ℝ) 1, g u * (unitConstInitialState 0 : ℝ → ℝ) u = 9 / 32
    rw [integral_congr_ae hcae, ← hunion,
      setIntegral_union hdisj measurableSet_Ioc
        (hint.mono_set (hunion ▸ Set.subset_union_left))
        (hint.mono_set (hunion ▸ Set.subset_union_right)),
      ← integral_Icc_eq_integral_Ioc]
    have hleft : ∫ u in Set.Icc (0 : ℝ) (1 / 4), g u = 0 := by
      rw [setIntegral_congr_fun measurableSet_Icc fun u hu ↦ max_eq_right (sub_nonpos.mpr hu.2)]
      simp
    have hright : ∫ u in Set.Icc (1 / 4 : ℝ) 1, g u = 9 / 32 := by
      rw [setIntegral_congr_fun measurableSet_Icc fun u hu ↦ max_eq_left (sub_nonneg.mpr hu.1),
        setIntegral_Icc_eq_sub_of_hasDerivAt ha.2 (fun x ↦ (x - 1 / 4) ^ 2 / 2)
          (fun u ↦ u - 1 / 4) (by fun_prop) (fun x ↦ by
            convert (((hasDerivAt_id' x).sub_const (1 / 4)).pow 2).div_const 2 using 1; ring)]
      norm_num
    rw [hleft, hright]; norm_num
  have hdl0 : lowerThresholdDev (1 / 4) unitConstInitialState = 1 / 32 := by
    linarith [firstMoment_sub_eq_thresholdDev (1 / 4) hm0]
  have hdm : HasDerivWithinAt (fun τ ↦ firstMoment (f τ)) (-γ / 8) (Set.Ici 0) 0 :=
    (hasDerivWithinAt_firstMoment_phiToward hγ0.le hγ1 ha (hd 0 le_rfl) (hm 0 le_rfl)).congr_deriv
      (by rw [hf0, hm1, hdu0, hdl0]; ring)
  have hne : -γ / 8 ≠ -γ * (firstMoment unitConstInitialState - 1 / 4) ^ 2 := by
    rw [hm1]; intro h; linarith
  exact ⟨f, hcd, hf0, hd, hnn, hm, hdm, hne,
    fun hbad ↦ hne (hf0 ▸ hasDerivWithinAt_unique_Ici_zero hdm hbad)⟩

/-! ### 7. Repulsive Threshold `phiAway`: Subpopulation Conservation, ODEs, and Convergence -/

private lemma integral_indicator_pow_Icc {s : Set ℝ} (hs : MeasurableSet s) (i : ℕ)
    (f : KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)) :
    ∫ u in Set.Icc (0 : ℝ) 1, s.indicator (fun u ↦ u ^ i) u * (f 0 : ℝ → ℝ) u =
      ∫ u in s ∩ Set.Icc (0 : ℝ) 1, u ^ i * (f 0 : ℝ → ℝ) u := by
  classical
  have heq : (fun u ↦ s.indicator (fun u ↦ u ^ i) u * (f 0 : ℝ → ℝ) u) =
      s.indicator (fun u ↦ u ^ i * (f 0 : ℝ → ℝ) u) := by
    ext u; rw [Set.indicator_apply, Set.indicator_apply]; split_ifs <;> ring
  rw [heq, integral_indicator hs, Measure.restrict_restrict hs]

private lemma indicator_pow_bdd_on_Icc (s : Set ℝ) (i : ℕ) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    |s.indicator (fun u ↦ u ^ i) u| ≤ 1 := by
  classical
  rw [Set.indicator_apply]; split_ifs
  · rw [abs_of_nonneg (pow_nonneg hu.1 i)]; exact pow_le_one₀ hu.1 hu.2
  · norm_num

private lemma indicator_Icc_phiAway_pow {γ a x y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    (Set.Icc 0 a).indicator (fun u ↦ u ^ i) (phiAway γ a x y) =
      (Set.Icc 0 a).indicator (fun u ↦ (u * (1 - γ * y)) ^ i) x := by
  by_cases hxa : x ≤ a
  · have hxL : x ∈ Set.Icc 0 a := ⟨hx.1, hxa⟩
    have hφL : phiAway γ a x y ∈ Set.Icc 0 a := (phiAway_mem_Icc_left_and_le hγ0 hγ1 hxL hy).1
    rw [Set.indicator_of_mem hφL, Set.indicator_of_mem hxL, phiAway_of_le hxa, phiLeft_eq_mul]
  · have hxR : x ∈ Set.Ioc a 1 := ⟨not_le.mp hxa, hx.2⟩
    have hφR : phiAway γ a x y ∈ Set.Ioc a 1 := (phiAway_mem_Ioc_right_and_ge hγ0 hγ1 hxR hy).1
    rw [Set.indicator_of_notMem (fun (h : phiAway γ a x y ∈ Set.Icc 0 a) ↦ not_lt_of_ge h.2 hφR.1),
      Set.indicator_of_notMem (fun (h : x ∈ Set.Icc 0 a) ↦ hxa h.2)]

private lemma indicator_Ioc_phiAway_pow {γ a x y : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hx : x ∈ Set.Icc (0 : ℝ) 1) (hy : y ∈ Set.Icc (0 : ℝ) 1) (i : ℕ) :
    (Set.Ioc a 1).indicator (fun u ↦ u ^ i) (phiAway γ a x y) =
      (Set.Ioc a 1).indicator (fun u ↦ (phiRight γ u y) ^ i) x := by
  by_cases hxa : x ≤ a
  · have hxL : x ∈ Set.Icc 0 a := ⟨hx.1, hxa⟩
    have hφL : phiAway γ a x y ∈ Set.Icc 0 a := (phiAway_mem_Icc_left_and_le hγ0 hγ1 hxL hy).1
    rw [Set.indicator_of_notMem (fun (h : phiAway γ a x y ∈ Set.Ioc a 1) ↦ not_lt_of_ge hφL.2 h.1),
      Set.indicator_of_notMem (fun (h : x ∈ Set.Ioc a 1) ↦ not_lt_of_ge hxa h.1)]
  · have hxR : x ∈ Set.Ioc a 1 := ⟨not_le.mp hxa, hx.2⟩
    have hφR : phiAway γ a x y ∈ Set.Ioc a 1 := (phiAway_mem_Ioc_right_and_ge hγ0 hγ1 hxR hy).1
    rw [Set.indicator_of_mem hφR, Set.indicator_of_mem hxR, phiAway_of_gt hxR.1]

private lemma subpop_mass_const_helper {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {S : Set ℝ} (hS : MeasurableSet S)
    (hinv : ∀ x ∈ Set.Icc (0 : ℝ) 1, ∀ y ∈ Set.Icc (0 : ℝ) 1,
      S.indicator (fun u ↦ u ^ (0 : ℕ)) (phiAway γ a x y) = S.indicator (fun u ↦ u ^ (0 : ℕ)) x)
    {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)}
    (hd : ∀ t ∈ Set.Ici 0, HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
      (fun _ _ ↦ 0) (fun _ _ ↦ phiAway γ a) (fun _ _ _ _ ↦ 1) (f t)) (Set.Ici 0) t)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    ∫ u in S ∩ Set.Icc (0 : ℝ) 1, u ^ (0 : ℕ) * (f t 0 : ℝ → ℝ) u =
      ∫ u in S ∩ Set.Icc (0 : ℝ) 1, u ^ (0 : ℕ) * (f 0 0 : ℝ → ℝ) u := by
  refine eq_initial_of_hasDerivWithinAt_zero_Ici
    (g := fun τ ↦ ∫ u in S ∩ Set.Icc (0 : ℝ) 1, u ^ (0 : ℕ) * (f τ 0 : ℝ → ℝ) u)
    (fun s hs ↦ ?_) ht
  classical
  let ψ : ℝ → ℝ := S.indicator (fun u ↦ u ^ (0 : ℕ))
  have hraw := hasDerivWithinAt_singleSub_test_dirac measurableSet_Icc
    (quasiMeasurePreserving_phiAway hγ0 hγ1 a) (hd s hs) (ψ := ψ)
    ((measurable_id'.pow_const 0).indicator hS) 1
    (fun u ↦ by dsimp only [ψ]; rw [Set.indicator_apply]; split_ifs <;> norm_num)
  have hfn : (fun τ ↦ ∫ u in Set.Icc (0 : ℝ) 1, ψ u * (f τ 0 : ℝ → ℝ) u) =
      fun τ ↦ ∫ u in S ∩ Set.Icc (0 : ℝ) 1, u ^ (0 : ℕ) * (f τ 0 : ℝ → ℝ) u := by
    ext τ; exact integral_indicator_pow_Icc hS 0 (f τ)
  refine (hfn ▸ hraw).congr_deriv ?_
  have heq : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
      ψ (phiAway γ a x y) * (f s 0 : ℝ → ℝ) x * (f s 0 : ℝ → ℝ) y) =
      ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        ψ x * (f s 0 : ℝ → ℝ) x * (f s 0 : ℝ → ℝ) y :=
    setIntegral_congr_fun measurableSet_Icc fun x hx ↦
      setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by dsimp only [ψ]; rw [hinv x hx y hy]
  rw [heq, sub_self]

/-- Subpopulation mass conservation on $[0, \infty)$ for `phiAway γ a` ($\gamma \in [0, 1]$): both
$m_0^L(t) = m_0^L(0)$ and $m_0^R(t) = m_0^R(0)$ remain constant in time. -/
theorem subpopMass_phiAway_eq_initial_Ici {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (a : ℝ)
    {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)}
    (hd : ∀ t ∈ Set.Ici 0, HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
      (fun _ _ ↦ 0) (fun _ _ ↦ phiAway γ a) (fun _ _ _ _ ↦ 1) (f t)) (Set.Ici 0) t)
    {t : ℝ} (ht : t ∈ Set.Ici 0) :
    leftSubpopMoment a 0 (f t) = leftSubpopMoment a 0 (f 0) ∧
      rightSubpopMoment a 0 (f t) = rightSubpopMoment a 0 (f 0) :=
  ⟨subpop_mass_const_helper hγ0 hγ1 measurableSet_Icc
      (fun _ hx _ hy ↦ by simpa using indicator_Icc_phiAway_pow hγ0 hγ1 hx hy 0) hd ht,
    subpop_mass_const_helper hγ0 hγ1 measurableSet_Ioc
      (fun _ hx _ hy ↦ by simpa using indicator_Ioc_phiAway_pow hγ0 hγ1 hx hy 0) hd ht⟩

/-- Exact coupled left-subpopulation first-moment ODE $(m_1^L)'(t) = -\gamma m_1^L(t) m_1(t)$ for
`phiAway γ a` ($\gamma \in [0, 1]$, $a \in \mathbb{R}$) at unit mass. -/
theorem hasDerivWithinAt_leftSubpopMoment_one_phiAway {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {s : Set ℝ} {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)} {t : ℝ}
    (ht : HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
      (fun _ _ ↦ 0) (fun _ _ ↦ phiAway γ a) (fun _ _ _ _ ↦ 1) (f t)) s t)
    (hm : totalMass (f t) = 1) :
    HasDerivWithinAt (fun τ ↦ leftSubpopMoment a 1 (f τ))
      (-γ * leftSubpopMoment a 1 (f t) * firstMoment (f t)) s t := by
  classical
  let ψL : ℝ → ℝ := (Set.Icc 0 a).indicator (fun u ↦ u ^ (1 : ℕ))
  have hmψL : Measurable ψL := (measurable_id'.pow_const 1).indicator measurableSet_Icc
  have hbψL : ∀ u ∈ Set.Icc (0 : ℝ) 1, |ψL u| ≤ 1 := fun _ hu ↦
    indicator_pow_bdd_on_Icc (Set.Icc 0 a) 1 hu
  have hiψL := integrable_mul_state_Icc hmψL hbψL (f t)
  have hd := hasDerivWithinAt_Icc_observable (quasiMeasurePreserving_phiAway hγ0 hγ1 a)
    (fun _ hx _ hy ↦ phiAway_mem_Icc hγ0 hγ1 hx hy) ht hmψL hbψL
  have hfn : (fun τ ↦ ∫ u in Set.Icc (0 : ℝ) 1, ψL u * (f τ 0 : ℝ → ℝ) u) =
      fun τ ↦ leftSubpopMoment a 1 (f τ) := by
    ext τ; exact (integral_indicator_pow_Icc measurableSet_Icc 1 (f τ)).trans
      (leftSubpopMoment_def a 1 (f τ)).symm
  refine (hfn ▸ hd).congr_deriv ?_
  have hpt : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
      ψL (phiAway γ a x y) * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y) =
      ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        (1 * (ψL x * 1) + (-γ) * (ψL x * y) + 0 * (0 * 0)) *
          (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y :=
    setIntegral_congr_fun measurableSet_Icc fun x hx ↦
      setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
        have h1 : ψL (phiAway γ a x y) = 1 * (ψL x * 1) + (-γ) * (ψL x * y) + 0 * (0 * 0) := by
          dsimp only [ψL]; rw [indicator_Icc_phiAway_pow hγ0 hγ1 hx hy 1, Set.indicator_apply,
            Set.indicator_apply]; split_ifs <;> ring
        rw [h1]
  have hic := integrable_cont_mul_state_Icc (ψ := fun _ ↦ (0 : ℝ)) continuous_const (f t)
  rw [hpt, integral_Icc_prod_three hiψL (integrable_cont_mul_state_Icc continuous_const (f t))
    hiψL (integrable_cont_mul_state_Icc (by fun_prop) (f t)) hic hic,
    (integral_indicator_pow_Icc measurableSet_Icc 1 (f t)).trans
      (leftSubpopMoment_def a 1 (f t)).symm]
  simp only [one_mul, zero_mul, add_zero, ← firstMoment_def, ← totalMass_single_eq, hm]; ring

/-- Exact coupled right-subpopulation first-moment ODE
$(m_1^R)'(t) = \gamma (m_0^R(t) - m_1^R(t))(1 - m_1(t))$ for `phiAway γ a`
($\gamma \in [0, 1]$, $a \in \mathbb{R}$) at unit mass. -/
theorem hasDerivWithinAt_rightSubpopMoment_one_phiAway {γ a : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    {s : Set ℝ} {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)} {t : ℝ}
    (ht : HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
      (fun _ _ ↦ 0) (fun _ _ ↦ phiAway γ a) (fun _ _ _ _ ↦ 1) (f t)) s t)
    (hm : totalMass (f t) = 1) :
    HasDerivWithinAt (fun τ ↦ rightSubpopMoment a 1 (f τ))
      (γ * (rightSubpopMoment a 0 (f t) - rightSubpopMoment a 1 (f t)) *
        (1 - firstMoment (f t))) s t := by
  classical
  let ψR : ℝ → ℝ := (Set.Ioc a 1).indicator (fun u ↦ u ^ (1 : ℕ))
  let χR : ℝ → ℝ := (Set.Ioc a 1).indicator (fun u ↦ u ^ (0 : ℕ))
  have hmψR : Measurable ψR := (measurable_id'.pow_const 1).indicator measurableSet_Ioc
  have hbψR : ∀ u ∈ Set.Icc (0 : ℝ) 1, |ψR u| ≤ 1 := fun _ hu ↦
    indicator_pow_bdd_on_Icc (Set.Ioc a 1) 1 hu
  have hiψR := integrable_mul_state_Icc hmψR hbψR (f t)
  have hiχR := integrable_mul_state_Icc ((measurable_id'.pow_const 0).indicator measurableSet_Ioc)
    (fun _ hu ↦ indicator_pow_bdd_on_Icc (Set.Ioc a 1) 0 hu) (f t)
  have heq_sub : (fun x ↦ (χR x - ψR x) * (f t 0 : ℝ → ℝ) x) =
      fun x ↦ χR x * (f t 0 : ℝ → ℝ) x - ψR x * (f t 0 : ℝ → ℝ) x := by ext x; ring
  have hidiff : Integrable (fun x ↦ (χR x - ψR x) * (f t 0 : ℝ → ℝ) x)
      (Measure.restrict volume (Set.Icc (0 : ℝ) 1)) := heq_sub ▸ hiχR.sub hiψR
  have hIdiff : ∫ x in Set.Icc (0 : ℝ) 1, (χR x - ψR x) * (f t 0 : ℝ → ℝ) x =
      rightSubpopMoment a 0 (f t) - rightSubpopMoment a 1 (f t) := by
    rw [heq_sub, integral_sub hiχR hiψR, integral_indicator_pow_Icc measurableSet_Ioc 0 (f t),
      integral_indicator_pow_Icc measurableSet_Ioc 1 (f t),
      ← rightSubpopMoment_def, ← rightSubpopMoment_def]
  have hd := hasDerivWithinAt_Icc_observable (quasiMeasurePreserving_phiAway hγ0 hγ1 a)
    (fun _ hx _ hy ↦ phiAway_mem_Icc hγ0 hγ1 hx hy) ht hmψR hbψR
  have hfn : (fun τ ↦ ∫ u in Set.Icc (0 : ℝ) 1, ψR u * (f τ 0 : ℝ → ℝ) u) =
      fun τ ↦ rightSubpopMoment a 1 (f τ) := by
    ext τ; exact (integral_indicator_pow_Icc measurableSet_Ioc 1 (f τ)).trans
      (rightSubpopMoment_def a 1 (f τ)).symm
  refine (hfn ▸ hd).congr_deriv ?_
  have hpt : (∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
      ψR (phiAway γ a x y) * (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y) =
      ∫ x in Set.Icc (0 : ℝ) 1, ∫ y in Set.Icc (0 : ℝ) 1,
        (1 * (ψR x * 1) + γ * ((χR x - ψR x) * (1 - y)) + 0 * (0 * 0)) *
          (f t 0 : ℝ → ℝ) x * (f t 0 : ℝ → ℝ) y :=
    setIntegral_congr_fun measurableSet_Icc fun x hx ↦
      setIntegral_congr_fun measurableSet_Icc fun y hy ↦ by
        have h1 : ψR (phiAway γ a x y) =
            1 * (ψR x * 1) + γ * ((χR x - ψR x) * (1 - y)) + 0 * (0 * 0) := by
          dsimp only [ψR, χR]; rw [indicator_Ioc_phiAway_pow hγ0 hγ1 hx hy 1,
            Set.indicator_apply, Set.indicator_apply, Set.indicator_apply]
          split_ifs
          · rw [phiRight_def, pow_one, pow_zero]; ring
          · ring
        rw [h1]
  have hic := integrable_cont_mul_state_Icc (ψ := fun _ ↦ (0 : ℝ)) continuous_const (f t)
  rw [hpt, integral_Icc_prod_three hiψR (integrable_cont_mul_state_Icc continuous_const (f t))
    hidiff (integrable_cont_mul_state_Icc (by fun_prop) (f t)) hic hic,
    hIdiff, integral_one_sub_mul_state hm,
    (integral_indicator_pow_Icc measurableSet_Ioc 1 (f t)).trans
      (rightSubpopMoment_def a 1 (f t)).symm]
  simp only [one_mul, zero_mul, add_zero, ← totalMass_single_eq, hm]; ring

/-- Unconditional global $t \to \infty$ convergence $m_1^L(t) \to 0$ and $m_1^R(t) \to m_0^R(0)$
for `phiAway γ a` ($0 < \gamma \le 1$, $a \in [0, 1]$). -/
theorem tendsto_subpopMoments_phiAway_atTop {γ a : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1)
    (ha : a ∈ Set.Icc (0 : ℝ) 1) {f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1)}
    (hd : ∀ t ∈ Set.Ici 0, HasDerivWithinAt f (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
      (fun _ _ ↦ 0) (fun _ _ ↦ phiAway γ a) (fun _ _ _ _ ↦ 1) (f t)) (Set.Ici 0) t)
    (hnn : ∀ t ∈ Set.Ici 0, IsNonnegState (f t)) (hm : ∀ t ∈ Set.Ici 0, totalMass (f t) = 1) :
    Tendsto (fun t ↦ leftSubpopMoment a 1 (f t)) atTop (𝓝 0) ∧
      Tendsto (fun t ↦ rightSubpopMoment a 1 (f t)) atTop (𝓝 (rightSubpopMoment a 0 (f 0))) := by
  classical
  have hsub_nn : ∀ {s : Set ℝ} (hs : MeasurableSet s) (t : ℝ), t ∈ Set.Ici (0 : ℝ) →
      0 ≤ ∫ u in s ∩ Set.Icc (0 : ℝ) 1, u ^ 1 * (f t 0 : ℝ → ℝ) u := fun {s} hs t ht ↦ by
    rw [← integral_indicator_pow_Icc hs 1 (f t)]; refine integral_nonneg_of_ae ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, isNonnegState_iff.mp (hnn t ht) 0]
      with u hu hfu
    rw [Set.indicator_apply]; split_ifs
    · exact mul_nonneg (pow_nonneg hu.1 1) hfu
    · simp
  have hm1L_nn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ leftSubpopMoment a 1 (f t) :=
    fun t ht ↦ hsub_nn measurableSet_Icc t ht
  have hm1R_nn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ rightSubpopMoment a 1 (f t) :=
    fun t ht ↦ hsub_nn measurableSet_Ioc t ht
  have hmono_ind : ∀ {s : Set ℝ} (hs : MeasurableSet s) (t : ℝ), t ∈ Set.Ici (0 : ℝ) →
      ∫ u in s ∩ Set.Icc (0 : ℝ) 1, u ^ 1 * (f t 0 : ℝ → ℝ) u ≤
        ∫ u in s ∩ Set.Icc (0 : ℝ) 1, u ^ 0 * (f t 0 : ℝ → ℝ) u := fun {s} hs t ht ↦ by
    rw [← integral_indicator_pow_Icc hs 1 (f t), ← integral_indicator_pow_Icc hs 0 (f t)]
    refine integral_mono_ae
      (integrable_mul_state_Icc ((measurable_id'.pow_const 1).indicator hs)
        (fun _ hu ↦ indicator_pow_bdd_on_Icc s 1 hu) (f t))
      (integrable_mul_state_Icc ((measurable_id'.pow_const 0).indicator hs)
        (fun _ hu ↦ indicator_pow_bdd_on_Icc s 0 hu) (f t)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc, isNonnegState_iff.mp (hnn t ht) 0]
      with u hu hfu
    refine mul_le_mul_of_nonneg_right ?_ hfu
    rw [Set.indicator_apply, Set.indicator_apply]; split_ifs
    · simp [hu.2]
    · exact le_rfl
  have hsum_m1 : ∀ t,
      leftSubpopMoment a 1 (f t) + rightSubpopMoment a 1 (f t) = firstMoment (f t) :=
    fun t ↦ by simpa [firstMoment_def] using leftSubpopMoment_add_rightSubpopMoment ha 1 (f t)
  have hsum_m0 : ∀ t ∈ Set.Ici (0 : ℝ),
      leftSubpopMoment a 0 (f t) + rightSubpopMoment a 0 (f t) = 1 := fun t ht ↦ by
    simpa [← totalMass_single_eq, hm t ht] using leftSubpopMoment_add_rightSubpopMoment ha 0 (f t)
  have hlimL : Tendsto (fun t ↦ leftSubpopMoment a 1 (f t)) atTop (𝓝 0) := by
    refine tendsto_zero_of_hasDerivWithinAt_le_neg_sq hγ0 hm1L_nn
      (fun t ht ↦ hasDerivWithinAt_leftSubpopMoment_one_phiAway hγ0.le hγ1 (hd t ht) (hm t ht))
      fun t ht ↦ ?_
    have hm1_ge : leftSubpopMoment a 1 (f t) ≤ firstMoment (f t) := by
      linarith [hsum_m1 t, hm1R_nn t ht]
    have hmul := mul_le_mul_of_nonneg_left hm1_ge (mul_nonneg hγ0.le (hm1L_nn t ht))
    linarith [show γ * leftSubpopMoment a 1 (f t) * leftSubpopMoment a 1 (f t) =
      γ * (leftSubpopMoment a 1 (f t)) ^ 2 by ring]
  let dR : ℝ → ℝ := fun t ↦ rightSubpopMoment a 0 (f 0) - rightSubpopMoment a 1 (f t)
  have hdR_nn : ∀ t ∈ Set.Ici (0 : ℝ), 0 ≤ dR t := fun t ht ↦ by
    have hle : rightSubpopMoment a 1 (f t) ≤ rightSubpopMoment a 0 (f t) :=
      hmono_ind measurableSet_Ioc t ht
    dsimp only [dR]; linarith [(subpopMass_phiAway_eq_initial_Ici hγ0.le hγ1 a hd ht).2]
  have hdR_lim : Tendsto dR atTop (𝓝 0) := by
    refine tendsto_zero_of_hasDerivWithinAt_le_neg_sq
      (g' := fun t ↦ -γ * dR t * (1 - firstMoment (f t))) hγ0 hdR_nn
      (fun t ht ↦ by
        have hcons := (subpopMass_phiAway_eq_initial_Ici hγ0.le hγ1 a hd ht).2
        have hd1 := (hasDerivWithinAt_rightSubpopMoment_one_phiAway hγ0.le hγ1
          (hd t ht) (hm t ht)).const_sub (rightSubpopMoment a 0 (f 0))
        exact hd1.congr_deriv (by rw [hcons]; dsimp only [dR]; ring))
      fun t ht ↦ ?_
    have hleL : leftSubpopMoment a 1 (f t) ≤ leftSubpopMoment a 0 (f t) :=
      hmono_ind measurableSet_Icc t ht
    have h1m1_ge : dR t ≤ 1 - firstMoment (f t) := by
      dsimp only [dR]; linarith [hsum_m0 t ht, hsum_m1 t, hleL,
        (subpopMass_phiAway_eq_initial_Ici hγ0.le hγ1 a hd ht).2]
    have hmul := mul_le_mul_of_nonneg_left h1m1_ge (mul_nonneg hγ0.le (hdR_nn t ht))
    linarith [show γ * dR t * dR t = γ * (dR t) ^ 2 by ring]
  refine ⟨hlimL, ?_⟩
  have h := (tendsto_const_nhds (x := rightSubpopMoment a 0 (f 0))).sub hdR_lim
  simpa [dR, sub_sub_cancel] using h

/-- Smooth-density initial-derivative witness for `phiAway γ (1/2)` ($0 < \gamma \le 1$): on the
global $C^1$ solution from `unitConstInitialState`,
$(m_1^L)'(0) = -\gamma/16 \neq -\gamma (m_1^L(0))^2 = -\gamma/64$ and
$(m_1^R)'(0) = \gamma/16 \neq \gamma (1 - m_1^R(0))^2 = 25\gamma/64$. -/
theorem phiAway_subpopMoment_deriv_ne_uncoupled {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ ≤ 1) :
    ∃ f : ℝ → KineticSpace 1 (fun _ ↦ Set.Icc (0 : ℝ) 1),
      ContDiffOn ℝ 1 f (Set.Ici 0) ∧ f 0 = unitConstInitialState ∧
      (∀ t ∈ Set.Ici 0, HasDerivWithinAt f
        (diracKineticRHS (fun _ : Fin 1 ↦ Set.Icc (0 : ℝ) 1)
          (fun _ _ ↦ 0) (fun _ _ ↦ phiAway γ (1 / 2)) (fun _ _ _ _ ↦ 1) (f t))
        (Set.Ici 0) t) ∧
      (∀ t ∈ Set.Ici 0, IsNonnegState (f t)) ∧
      (∀ t ∈ Set.Ici 0, totalMass (f t) = 1) ∧
      HasDerivWithinAt (fun τ ↦ leftSubpopMoment (1 / 2) 1 (f τ)) (-γ / 16) (Set.Ici 0) 0 ∧
      HasDerivWithinAt (fun τ ↦ rightSubpopMoment (1 / 2) 1 (f τ)) (γ / 16) (Set.Ici 0) 0 ∧
      -γ / 16 ≠ -γ * (leftSubpopMoment (1 / 2) 1 unitConstInitialState) ^ 2 ∧
      γ / 16 ≠ γ * (1 - rightSubpopMoment (1 / 2) 1 unitConstInitialState) ^ 2 := by
  have ha : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨hnn0, hm0⟩ := isNonnegState_and_totalMass_unitConstInitialState
  obtain ⟨f, hcd, hf0, hd, hnn, hm, _⟩ :=
    existsUnique_singleSub_phiAway_Ici hγ0.le hγ1 (1 / 2) hnn0 hm0
  have hm1 := moments_unitConstInitialState.1
  have hmu : (unitConstInitialState 0 : ℝ → ℝ)
      =ᵐ[Measure.restrict volume (Set.Icc (0 : ℝ) (1 / 2))] fun _ ↦ (1 : ℝ) :=
    ae_mono (Measure.restrict_mono (Set.Icc_subset_Icc_right ha.2) le_rfl)
      unitConstInitialState_coeFn_ae
  have hm0L : leftSubpopMoment (1 / 2) 0 unitConstInitialState = 1 / 2 := by
    have hcae : (fun u ↦ u ^ (0 : ℕ) * (unitConstInitialState 0 : ℝ → ℝ) u)
        =ᵐ[Measure.restrict volume (Set.Icc (0 : ℝ) (1 / 2))] fun _ ↦ (1 : ℝ) := by
      filter_upwards [hmu] with u hu; rw [hu, pow_zero, one_mul]
    rw [leftSubpopMoment_eq_setIntegral_Icc ha, integral_congr_ae hcae,
      setIntegral_Icc_eq_sub_of_hasDerivAt ha.1 (fun x ↦ x) (fun _ ↦ 1)
        continuous_const hasDerivAt_id']; norm_num
  have hm0R : rightSubpopMoment (1 / 2) 0 unitConstInitialState = 1 / 2 := by
    have hrhs : ∫ u in Set.Icc (0 : ℝ) 1,
        u ^ (0 : ℕ) * (unitConstInitialState 0 : ℝ → ℝ) u = 1 := by
      simpa [← totalMass_single_eq] using hm0
    linarith [leftSubpopMoment_add_rightSubpopMoment ha 0 unitConstInitialState]
  have hm1L : leftSubpopMoment (1 / 2) 1 unitConstInitialState = 1 / 8 := by
    have hcae : (fun u ↦ u ^ (1 : ℕ) * (unitConstInitialState 0 : ℝ → ℝ) u)
        =ᵐ[Measure.restrict volume (Set.Icc (0 : ℝ) (1 / 2))] fun u ↦ u := by
      filter_upwards [hmu] with u hu; rw [hu, pow_one, mul_one]
    rw [leftSubpopMoment_eq_setIntegral_Icc ha, integral_congr_ae hcae,
      setIntegral_Icc_eq_sub_of_hasDerivAt ha.1 (fun x ↦ x ^ 2 / 2) (fun u ↦ u) (by fun_prop)
        (fun x ↦ by convert ((hasDerivAt_pow 2 x).div_const 2) using 1; ring)]; norm_num
  have hm1R : rightSubpopMoment (1 / 2) 1 unitConstInitialState = 3 / 8 := by
    have hrhs : ∫ u in Set.Icc (0 : ℝ) 1,
        u ^ (1 : ℕ) * (unitConstInitialState 0 : ℝ → ℝ) u = 1 / 2 := by
      simpa [← firstMoment_def] using hm1
    linarith [leftSubpopMoment_add_rightSubpopMoment ha 1 unitConstInitialState]
  refine ⟨f, hcd, hf0, hd, hnn, hm,
    (hasDerivWithinAt_leftSubpopMoment_one_phiAway hγ0.le hγ1 (hd 0 le_rfl)
      (hm 0 le_rfl)).congr_deriv (by rw [hf0, hm1L, hm1]; ring),
    (hasDerivWithinAt_rightSubpopMoment_one_phiAway hγ0.le hγ1 (hd 0 le_rfl)
      (hm 0 le_rfl)).congr_deriv (by rw [hf0, hm0R, hm1R, hm1]; ring),
    by rw [hm1L]; intro h; linarith, by rw [hm1R]; intro h; linarith⟩

end Papers.arxiv_2512_10027
