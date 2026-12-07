module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert Vrabel, "Piecewise Linear
   Approximation and PID Control Optimization for Nonlinear Systems", arXiv:2501.00820,
   https://arxiv.org/abs/2501.00820. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Distribution.OneDimDistribution
public import PaperLib.Analysis.ODE.DistributionalDampedJump
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntegrableOn

import Papers.arxiv_2501_00820.Preliminaries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import TauCeti.Analysis.Distribution.ComplexPairing
import TauCeti.Analysis.Distribution.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.LineDeriv
import TauCeti.Analysis.Distribution.TestFunction.PartitionOfUnity

/-!
# Distributional Closed-Loop PID Differential Equations and Jump Bridge

Formalizes the Section 7 distributional time-domain closed-loop ODEs (Equations (8) and (9),
`ms.tex`, lines 731–751) and the Section 8 Remark 4 / Example 1 jump analysis
(`ms.tex`, lines 895–998) from `arXiv:2501.00820`:
- Tempered (`𝓢'(ℝ, ℂ)`) and classical (`𝓓'((⊤ : Opens ℝ), ℂ)`) Dirac derivatives, Heaviside step,
  causal and polynomial-growth embeddings (`realSolTempered`, `realSolDist`), and `k`-th
  distributional derivative formulas for causal `C^k` functions.
- Distributional closed-loop solution predicates `IsClosedLoopPwlTemperedSol` and
  `IsClosedLoopPwlDistSol`, equivalence under `TemperedDistribution.toDistributionLM`, `n = 1`
  jump characterization, equivalence with `ODE.IsDistributionalDampedSecondOrderSol`, and the
  concrete Example 1 step-response witness.

## Main declarations

- `realDiracDeriv`, `realDistDiracDeriv`, `realDistHeaviside`, `causal`, `realSolTempered`,
  `realSolDist`, `iterate_lineDerivOp_realSolDist_causal`,
  `iterate_lineDerivOp_realSolTempered_causal`.
- `IsClosedLoopPwlTemperedSol`, `IsClosedLoopPwlDistSol`, `isClosedLoopPwlTemperedSol_iff_dist`,
  `isClosedLoopPwlDistSol_one_causal_iff`, `isDistributionalDampedSecondOrderSol_of_closedLoop_one`,
  `closedLoopPwlDistSol_one_of_isDistributionalDampedSecondOrderSol`,
  `example1_isClosedLoopPwlTemperedSol`, `example1_isDistributionalDampedSecondOrderSol`.

## Source correspondence

- `ms.tex`, Section 7 (lines 731–751), Equations (8)–(9), and Section 8 Remark 4 (lines 895–998).

## Formalization Notes

None.
-/

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Interval NNReal RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2501_00820

/-! ### 4. Distributional Time-Domain Closed-Loop Models & Jump Bridge -/

section DistributionalPID

/-- The `k`-th Dirac derivative `δ^(k)` at `0` in `𝓢'(ℝ, ℂ)`. -/
@[expose] def realDiracDeriv (k : ℕ) : 𝓢'(ℝ, ℂ) :=
  TemperedDistribution.realToFin1CLE.symm (TemperedDistribution.diracDeriv1D k)

theorem realDiracDeriv_def (k : ℕ) :
    realDiracDeriv k =
      TemperedDistribution.realToFin1CLE.symm (TemperedDistribution.diracDeriv1D k) := rfl

@[simp, grind =]
theorem realDiracDeriv_apply (k : ℕ) (φ : 𝓢(ℝ, ℂ)) :
    realDiracDeriv k φ = (-1 : ℂ) ^ k * iteratedDeriv k (φ : ℝ → ℂ) 0 := by
  rw [realDiracDeriv_def, TemperedDistribution.realToFin1CLE_symm_apply,
    TemperedDistribution.diracDeriv1D_apply_eq_iteratedDeriv]
  rfl

@[simp]
theorem realDiracDeriv_zero : realDiracDeriv 0 = TemperedDistribution.delta (0 : ℝ) := by
  ext φ; simp

@[simp]
theorem lineDerivOp_realDiracDeriv (k : ℕ) :
    ∂_{(1 : ℝ)} (realDiracDeriv k) = realDiracDeriv (k + 1) := by
  apply TemperedDistribution.realToFin1CLE.injective
  rw [← TemperedDistribution.lineDerivOp_realToFin1CLE]
  simp [realDiracDeriv_def]

@[simp]
theorem iterate_lineDerivOp_realDiracDeriv (j k : ℕ) :
    (LineDeriv.lineDerivOp (1 : ℝ))^[j] (realDiracDeriv k) = realDiracDeriv (k + j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, lineDerivOp_realDiracDeriv, add_assoc]

/-- Distributional derivative of `TemperedDistribution.heavisideReal` equals `realDiracDeriv 0`. -/
theorem lineDerivOp_heavisideReal_eq_realDiracDeriv :
    ∂_{(1 : ℝ)} TemperedDistribution.heavisideReal = realDiracDeriv 0 := by simp

private lemma iteratedDeriv_cexp_mul (z : ℂ) (k : ℕ) (t : ℝ) :
    iteratedDeriv k (fun x : ℝ ↦ Complex.exp (z * x)) t = z ^ k * Complex.exp (z * t) := by
  induction k generalizing t with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ]
    have hfun : iteratedDeriv k (fun x : ℝ ↦ Complex.exp (z * x)) =
        fun x : ℝ ↦ z ^ k * Complex.exp (z * x) := funext ih
    rw [hfun]
    have hd : HasDerivAt (fun x : ℝ ↦ z ^ k * Complex.exp (z * x))
        (z ^ (k + 1) * Complex.exp (z * t)) t := by
      have h1 : HasDerivAt (fun x : ℝ ↦ z * (x : ℂ)) z t := by
        simpa using (Complex.ofRealCLM.hasDerivAt (x := t)).const_mul z
      convert h1.cexp.const_mul (z ^ k) using 1
      rw [pow_succ']; ring
    exact hd.deriv

/-- Distributional Laplace transform of the `k`-th Dirac derivative (`ms.tex`, lines 733–737):
`\mathcal{L}_-[\delta^{(k)}(t)](s) = s^k` for any Schwartz test function `φ : 𝓢(ℝ, ℂ)` agreeing
with `t ↦ e^{-s t}` in a neighborhood of `0`. -/
theorem realDiracDeriv_apply_eq_pow (k : ℕ) (s : ℂ) {φ : 𝓢(ℝ, ℂ)}
    (hφ : (φ : ℝ → ℂ) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ Complex.exp (-s * t)) :
    realDiracDeriv k φ = s ^ k := by
  rw [realDiracDeriv_apply, hφ.iteratedDeriv_eq k, iteratedDeriv_cexp_mul, Complex.ofReal_zero,
    mul_zero, Complex.exp_zero, mul_one, ← mul_pow]
  congr 1; ring

/-- Existence of a Schwartz test function agreeing with `t ↦ e^{-s t}` on a neighborhood of `0`,
realizing `\mathcal{L}_-[\delta^{(k)}](s) = s^k` for every `k : ℕ`. -/
theorem exists_schwartz_eq_cexp_nhds_zero (s : ℂ) :
    ∃ φ : 𝓢(ℝ, ℂ),
      ((φ : ℝ → ℂ) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ Complex.exp (-s * t)) ∧
        ∀ k : ℕ, realDiracDeriv k φ = s ^ k := by
  obtain ⟨χ, -, hχ1, -⟩ := TestFunction.exists_cutoff_tsupport_subset
    (Ω := (⊤ : Opens ℝ)) (n := (⊤ : ℕ∞)) (K := ({0} : Set ℝ)) (W := univ)
    isCompact_singleton isOpen_univ (subset_univ _) (subset_univ _)
  have hsmooth : ContDiff ℝ (⊤ : ℕ∞) (fun t : ℝ ↦ (χ t : ℂ) * Complex.exp (-s * t)) :=
    (Complex.ofRealCLM.contDiff.comp χ.contDiff).mul
      ((Complex.contDiff_exp (𝕜 := ℝ)).comp
        ((contDiff_const (c := -s)).mul Complex.ofRealCLM.contDiff))
  have hcs : HasCompactSupport (fun t : ℝ ↦ (χ t : ℂ) * Complex.exp (-s * t)) :=
    (χ.hasCompactSupport.comp_left Complex.ofReal_zero).mul_right
  let φ : 𝓢(ℝ, ℂ) := hcs.toSchwartzMap hsmooth
  have hφ_ev : (φ : ℝ → ℂ) =ᶠ[𝓝 (0 : ℝ)] fun t : ℝ ↦ Complex.exp (-s * t) := by
    rw [nhdsSet_singleton] at hχ1
    filter_upwards [hχ1] with t ht
    change HasCompactSupport.toSchwartzMap hcs hsmooth t = _
    rw [HasCompactSupport.toSchwartzMap_toFun hcs hsmooth t, ht, Complex.ofReal_one, one_mul]
  exact ⟨φ, hφ_ev, fun k ↦ realDiracDeriv_apply_eq_pow k s hφ_ev⟩

/-- The `k`-th Dirac derivative `δ^(k)` at `0` in `𝓓'((⊤ : Opens ℝ), ℂ)`. -/
@[expose] def realDistDiracDeriv (k : ℕ) : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  Distribution.mapCLM Complex.ofRealCLM (Distribution.deltaDeriv (0 : ℝ) k)

theorem realDistDiracDeriv_def (k : ℕ) :
    realDistDiracDeriv k =
      Distribution.mapCLM Complex.ofRealCLM (Distribution.deltaDeriv (0 : ℝ) k) := rfl

@[simp, grind =]
theorem realDistDiracDeriv_apply (k : ℕ) (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    realDistDiracDeriv k φ = (-1 : ℂ) ^ k * ((iteratedDeriv k (φ : ℝ → ℝ) 0 : ℝ) : ℂ) := by
  rw [realDistDiracDeriv_def, Distribution.mapCLM_apply, Distribution.deltaDeriv_apply]
  simp [Complex.ofReal_mul]

private lemma iteratedDeriv_ofReal_smooth {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (k : ℕ) (x : ℝ) :
    iteratedDeriv k (fun t : ℝ ↦ (f t : ℂ)) x = ((iteratedDeriv k f x : ℝ) : ℂ) := by
  have hcoe : (fun t : ℝ ↦ (f t : ℂ)) = Complex.ofRealCLM ∘ f := rfl
  rw [hcoe, iteratedDeriv_eq_iteratedFDeriv,
    Complex.ofRealCLM.iteratedFDeriv_comp_left hf.contDiffAt (mod_cast le_top)]
  simp [ContinuousLinearMap.compContinuousMultilinearMap_coe, iteratedDeriv_eq_iteratedFDeriv]

theorem toDistributionLM_realDiracDeriv (k : ℕ) :
    TemperedDistribution.toDistributionLM (realDiracDeriv k) = realDistDiracDeriv k := by
  ext φ
  rw [TemperedDistribution.toDistributionLM_apply, realDiracDeriv_apply, realDistDiracDeriv_apply]
  have hcoe : (TestFunction.toSchwartzCLM φ : ℝ → ℂ) = fun t : ℝ ↦ (φ t : ℂ) := by
    ext t; simp
  rw [hcoe, iteratedDeriv_ofReal_smooth φ.contDiff k 0]

@[simp]
theorem lineDerivOp_realDistDiracDeriv (k : ℕ) :
    ∂_{(1 : ℝ)} (realDistDiracDeriv k) = realDistDiracDeriv (k + 1) := by
  rw [← toDistributionLM_realDiracDeriv, ← TemperedDistribution.toDistributionLM_lineDerivOp,
    lineDerivOp_realDiracDeriv, toDistributionLM_realDiracDeriv]

@[simp]
theorem iterate_lineDerivOp_realDistDiracDeriv (j k : ℕ) :
    (LineDeriv.lineDerivOp (1 : ℝ))^[j] (realDistDiracDeriv k) = realDistDiracDeriv (k + j) := by
  induction j with
  | zero => simp
  | succ j ih => rw [Function.iterate_succ_apply', ih, lineDerivOp_realDistDiracDeriv, add_assoc]

/-- The 1D Heaviside step distribution embedded in `𝓓'((⊤ : Opens ℝ), ℂ)`. -/
@[expose] def realDistHeaviside : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  TemperedDistribution.toDistributionLM TemperedDistribution.heavisideReal

theorem realDistHeaviside_def :
    realDistHeaviside = TemperedDistribution.toDistributionLM TemperedDistribution.heavisideReal :=
  rfl

@[simp, grind =]
theorem realDistHeaviside_apply (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    realDistHeaviside φ = ∫ t in Ioi (0 : ℝ), (φ t : ℂ) := by
  rw [realDistHeaviside_def, TemperedDistribution.toDistributionLM_apply,
    TemperedDistribution.heavisideReal_apply]
  exact setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ by simp

@[simp]
theorem lineDerivOp_realDistHeaviside :
    ∂_{(1 : ℝ)} realDistHeaviside = realDistDiracDeriv 0 := by
  rw [realDistHeaviside_def, ← TemperedDistribution.toDistributionLM_lineDerivOp,
    lineDerivOp_heavisideReal_eq_realDiracDeriv, toDistributionLM_realDiracDeriv]

private theorem distribution_lineDerivOp_complex_smul {Ω : Opens ℝ} (c : ℂ)
    (T : 𝓓'(Ω, ℂ)) (v : ℝ) : ∂_{v} (c • T) = c • ∂_{v} T := by
  ext φ; simp [Distribution.lineDerivOp_apply_apply]

private theorem toDistributionLM_iterate_lineDerivOp (k : ℕ) (T : 𝓢'(ℝ, ℂ)) (v : ℝ) :
    TemperedDistribution.toDistributionLM ((LineDeriv.lineDerivOp v)^[k] T) =
      (LineDeriv.lineDerivOp v)^[k] (TemperedDistribution.toDistributionLM T) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', TemperedDistribution.toDistributionLM_lineDerivOp, ih,
      Function.iterate_succ_apply']

/-- Causal truncation `t ↦ if 0 ≤ t then y t else 0` (`y(t) η(t)`). -/
@[expose] def causal (y : ℝ → ℝ) (t : ℝ) : ℝ :=
  if 0 ≤ t then y t else 0

theorem causal_def (y : ℝ → ℝ) (t : ℝ) :
    causal y t = if 0 ≤ t then y t else 0 := rfl

@[simp]
theorem causal_of_nonneg (y : ℝ → ℝ) {t : ℝ} (ht : 0 ≤ t) : causal y t = y t :=
  ite_eq_left_iff.mpr fun h ↦ False.elim (h ht)

@[simp]
theorem causal_of_neg (y : ℝ → ℝ) {t : ℝ} (ht : t < 0) : causal y t = 0 :=
  ite_eq_right_iff.mpr fun h ↦ False.elim (not_le_of_gt ht h)

theorem aestronglyMeasurable_causal {y : ℝ → ℝ}
    (hy : AEStronglyMeasurable y (volume.restrict (Ici 0))) :
    AEStronglyMeasurable (causal y) volume := by
  have heq : causal y = (Ici (0 : ℝ)).indicator y := by
    ext t; simp [causal, Set.indicator_apply]
  rw [heq]
  exact (aestronglyMeasurable_indicator_iff measurableSet_Ici).mpr hy

theorem locallyIntegrable_causal_of_continuousOn {y : ℝ → ℝ} (hy : ContinuousOn y (Ici 0)) :
    LocallyIntegrable (causal y) volume := by
  intro x
  refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hy.mono fun t (ht : t ∈ Icc (max 0 (x - 1)) (max 0 (x + 1))) ↦
      ht.1.trans' (le_max_left _ _))
  refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top
    (aestronglyMeasurable_causal (hy.aestronglyMeasurable measurableSet_Ici)).restrict
    (max M 0) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  by_cases ht0 : 0 ≤ t
  · rw [causal_of_nonneg y ht0]
    have hmem : t ∈ Icc (max 0 (x - 1)) (max 0 (x + 1)) :=
      ⟨max_le ht0 ht.1, le_max_of_le_right ht.2⟩
    exact (abs_le.mpr (abs_le.mp (by simpa [Real.norm_eq_abs] using hM t hmem))).trans
      (le_max_left M 0)
  · push Not at ht0; rw [causal_of_neg y ht0, abs_zero]; exact le_max_right M 0

theorem polyBound_causal {y : ℝ → ℝ} {C : ℝ} {m : ℕ}
    (hy : ∀ t ≥ 0, |y t| ≤ C * (1 + |t|) ^ m) (t : ℝ) :
    |causal y t| ≤ max C 0 * (1 + |t|) ^ m := by
  by_cases ht : 0 ≤ t
  · rw [causal_of_nonneg y ht]
    exact (hy t ht).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
  · push Not at ht; rw [causal_of_neg y ht, abs_zero]
    exact mul_nonneg (le_max_right C 0) (by positivity)

/-- Predicate asserting that `y : ℝ → ℝ` is measurable and has polynomial growth on `ℝ`. -/
@[expose] def HasPolyGrowth (y : ℝ → ℝ) : Prop :=
  AEStronglyMeasurable y volume ∧ ∃ C : ℝ, ∃ m : ℕ, ∀ t : ℝ, |y t| ≤ C * (1 + |t|) ^ m

theorem hasPolyGrowth_def (y : ℝ → ℝ) :
    HasPolyGrowth y ↔
      AEStronglyMeasurable y volume ∧ ∃ C : ℝ, ∃ m : ℕ, ∀ t : ℝ, |y t| ≤ C * (1 + |t|) ^ m :=
  Iff.rfl

@[simp, grind =]
theorem hasPolyGrowth_iff (y : ℝ → ℝ) :
    HasPolyGrowth y ↔
      AEStronglyMeasurable y volume ∧ ∃ C : ℝ, ∃ m : ℕ, ∀ t : ℝ, |y t| ≤ C * (1 + |t|) ^ m :=
  Iff.rfl

end DistributionalPID
end Papers.arxiv_2501_00820
end

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Interval NNReal RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2501_00820
section DistributionalPID

private lemma locallyIntegrable_of_hasPolyGrowth {y : ℝ → ℝ} (hy : HasPolyGrowth y) :
    LocallyIntegrable y volume := by
  obtain ⟨hy_meas, C, m, hC⟩ := hy
  intro x
  refine ⟨Icc (x - 1) (x + 1), Icc_mem_nhds (by linarith) (by linarith), ?_⟩
  refine IntegrableOn.of_bound isCompact_Icc.measure_lt_top hy_meas.restrict
    (max C 0 * (1 + max |x - 1| |x + 1|) ^ m) ?_
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [Real.norm_eq_abs]
  have habs : |t| ≤ max |x - 1| |x + 1| := abs_le_max_abs_abs ht.1 ht.2
  calc |y t| ≤ max C 0 * (1 + |t|) ^ m :=
        (hC t).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
    _ ≤ max C 0 * (1 + max |x - 1| |x + 1|) ^ m := by
        refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) m)
          (le_max_right C 0)

/-- Continuous linear functional `φ ↦ ∫ (y t : ℂ) * φ t` for `y` of polynomial growth. -/
@[expose] def temperedFunctional (y : ℝ → ℝ) (hy : HasPolyGrowth y) : 𝓢(ℝ, ℂ) →L[ℂ] ℂ := by
  have hy_meas : AEStronglyMeasurable y volume := hy.1
  let C : ℝ := Classical.choose hy.2
  let m : ℕ := Classical.choose (Classical.choose_spec hy.2)
  have hC : ∀ t : ℝ, |y t| ≤ C * (1 + |t|) ^ m := Classical.choose_spec (Classical.choose_spec hy.2)
  let n : ℕ := (volume : Measure ℝ).integrablePower
  have hn_int : Integrable (fun x : ℝ ↦ (1 + ‖x‖) ^ (-(n : ℝ))) volume :=
    Measure.integrable_pow_neg_integrablePower volume
  have hnorm_le : ∀ (φ : 𝓢(ℝ, ℂ)) (t : ℝ),
      ‖(y t : ℂ) * φ t‖ ≤
        (max C 0 * 2 ^ (m + n) *
          ((Finset.Iic (m + n, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ)) *
          (1 + ‖t‖) ^ (-(n : ℝ)) := by
    intro φ t
    have hφ := SchwartzMap.one_add_le_sup_seminorm_apply (𝕜 := ℂ) (m := (m + n, 0))
      (k := m + n) (n := 0) le_rfl le_rfl φ t
    rw [norm_iteratedFDeriv_zero] at hφ
    have hpow_pos : (0 : ℝ) < (1 + ‖t‖) ^ (m + n) := by positivity
    have hφ_le : ‖φ t‖ ≤ (2 ^ (m + n) *
        ((Finset.Iic (m + n, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ)) / (1 + ‖t‖) ^ (m + n) :=
      (le_div_iff₀' hpow_pos).mpr hφ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |y t| * ‖φ t‖
        ≤ (max C 0 * (1 + ‖t‖) ^ m) * ((2 ^ (m + n) *
            ((Finset.Iic (m + n, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ)) /
              (1 + ‖t‖) ^ (m + n)) := by
          gcongr
          exact (hC t).trans (mul_le_mul_of_nonneg_right (le_max_left C 0) (by positivity))
      _ = (max C 0 * 2 ^ (m + n) *
            ((Finset.Iic (m + n, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ)) *
            (1 + ‖t‖) ^ (-(n : ℝ)) := by
          rw [Real.rpow_neg (by positivity), Real.rpow_natCast, pow_add]
          have h1 : (1 + ‖t‖) ^ m ≠ 0 := by positivity
          have h2 : (1 + ‖t‖) ^ n ≠ 0 := by positivity
          field_simp [h1, h2]; ring
  have hint : ∀ φ : 𝓢(ℝ, ℂ), Integrable (fun t : ℝ ↦ (y t : ℂ) * φ t) volume := fun φ ↦
    (hn_int.const_mul _).mono'
      ((Complex.ofRealCLM.continuous.comp_aestronglyMeasurable hy_meas).mul
        φ.continuous.aestronglyMeasurable)
      (Eventually.of_forall (hnorm_le φ))
  refine SchwartzMap.mkCLMtoNormedSpace (fun φ ↦ ∫ t : ℝ, (y t : ℂ) * φ t)
    (fun φ ψ ↦ by
      rw [← integral_add (hint φ) (hint ψ)]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp [mul_add]))
    (fun c φ ↦ by
      rw [← integral_smul]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by
        simp only [smul_apply, smul_eq_mul, RingHom.id_apply]; ring))
    ⟨Finset.Iic (m + n, 0), max C 0 * 2 ^ (m + n) * ∫ x : ℝ, (1 + ‖x‖) ^ (-(n : ℝ)) ∂volume,
      by positivity, fun φ ↦ by
        calc ‖∫ t : ℝ, (y t : ℂ) * φ t‖
            ≤ ∫ t : ℝ, ‖(y t : ℂ) * φ t‖ := norm_integral_le_integral_norm _
          _ ≤ ∫ t : ℝ, (max C 0 * 2 ^ (m + n) *
                ((Finset.Iic (m + n, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ)) *
                  (1 + ‖t‖) ^ (-(n : ℝ)) :=
              integral_mono (hint φ).norm (hn_int.const_mul _) (hnorm_le φ)
          _ = (max C 0 * 2 ^ (m + n) * ∫ x : ℝ, (1 + ‖x‖) ^ (-(n : ℝ)) ∂volume) *
                ((Finset.Iic (m + n, 0)).sup (schwartzSeminormFamily ℂ ℝ ℂ) φ) := by
              rw [integral_const_mul]; ring⟩

theorem temperedFunctional_apply (y : ℝ → ℝ) (hy : HasPolyGrowth y) (φ : 𝓢(ℝ, ℂ)) :
    temperedFunctional y hy φ = ∫ t : ℝ, (y t : ℂ) * φ t := rfl

/-- Tempered distribution `φ ↦ ∫ (y t : ℂ) * φ t` for an `AEStronglyMeasurable` function `y` of
polynomial growth on `ℝ` (returning `0` otherwise). -/
def realSolTempered (y : ℝ → ℝ) : 𝓢'(ℝ, ℂ) := by
  classical
  exact if h : HasPolyGrowth y then
    ContinuousLinearMap.toPointwiseConvergenceCLM _ _ _ _ (temperedFunctional y h)
  else 0

theorem realSolTempered_apply {y : ℝ → ℝ} (hy_meas : AEStronglyMeasurable y volume)
    (hy_poly : ∃ C : ℝ, ∃ m : ℕ, ∀ t : ℝ, |y t| ≤ C * (1 + |t|) ^ m) (φ : 𝓢(ℝ, ℂ)) :
    realSolTempered y φ = ∫ t : ℝ, (y t : ℂ) * φ t := by
  classical
  have h : HasPolyGrowth y := ⟨hy_meas, hy_poly⟩
  rw [realSolTempered, dite_eq_left h]
  exact temperedFunctional_apply y h φ

/-- Classical distribution on `ℝ` associated to a locally integrable real-valued function `y`. -/
@[expose] def realSolDist (y : ℝ → ℝ) : 𝓓'((⊤ : Opens ℝ), ℂ) :=
  Distribution.ofFun (⊤ : Opens ℝ) (fun t : ℝ ↦ (y t : ℂ)) volume ⊤

theorem realSolDist_def (y : ℝ → ℝ) :
    realSolDist y = Distribution.ofFun (⊤ : Opens ℝ) (fun t : ℝ ↦ (y t : ℂ)) volume ⊤ := rfl

private lemma locallyIntegrable_ofReal_iff {y : ℝ → ℝ} :
    LocallyIntegrable (fun t : ℝ ↦ (y t : ℂ)) volume ↔ LocallyIntegrable y volume :=
  ⟨fun h x ↦ let ⟨s, hs, hi⟩ := h x; ⟨s, hs, Complex.reCLM.integrableOn_comp hi⟩,
   fun h x ↦ let ⟨s, hs, hi⟩ := h x; ⟨s, hs, Complex.ofRealCLM.integrableOn_comp hi⟩⟩

theorem realSolDist_apply {y : ℝ → ℝ} (hy : LocallyIntegrable y volume)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    realSolDist y φ = ∫ t : ℝ, (φ t : ℂ) * (y t : ℂ) := by
  have hyC : LocallyIntegrableOn (fun t : ℝ ↦ (y t : ℂ)) (⊤ : Opens ℝ) volume :=
    (locallyIntegrable_ofReal_iff.mpr hy).locallyIntegrableOn _
  rw [realSolDist_def, Distribution.ofFun_apply hyC]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by dsimp only; rw [Complex.real_smul])

theorem realSolDist_apply_ofReal {y : ℝ → ℝ} (hy : LocallyIntegrable y volume)
    (φ : 𝓓((⊤ : Opens ℝ), ℝ)) :
    realSolDist y φ = ((∫ t : ℝ, y t * φ t ∂volume : ℝ) : ℂ) := by
  rw [realSolDist_apply hy φ]
  have hint : Integrable (fun t : ℝ ↦ y t * φ t) volume :=
    (hy.integrable_smul_right_of_hasCompactSupport φ.contDiff.continuous
      φ.hasCompactSupport).congr (Eventually.of_forall fun t ↦ by simp [smul_eq_mul])
  have hcomm := Complex.ofRealCLM.integral_comp_comm hint
  simp only [Complex.ofRealCLM_apply] at hcomm
  rw [← hcomm]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp [mul_comm])

theorem realSolDist_congr_ae {y₁ y₂ : ℝ → ℝ} (h : y₁ =ᵐ[volume] y₂) :
    realSolDist y₁ = realSolDist y₂ := by
  refine Distribution.ofFun_congr_ae ?_
  rw [TopologicalSpace.Opens.coe_top, Measure.restrict_univ]
  exact h.mono fun t ht ↦ by simp [ht]

theorem realSolDist_add {y₁ y₂ : ℝ → ℝ}
    (h₁ : LocallyIntegrable y₁ volume) (h₂ : LocallyIntegrable y₂ volume) :
    realSolDist (fun t ↦ y₁ t + y₂ t) = realSolDist y₁ + realSolDist y₂ := by
  have h1C : LocallyIntegrableOn (fun t : ℝ ↦ (y₁ t : ℂ)) (⊤ : Opens ℝ) volume :=
    (locallyIntegrable_ofReal_iff.mpr h₁).locallyIntegrableOn _
  have h2C : LocallyIntegrableOn (fun t : ℝ ↦ (y₂ t : ℂ)) (⊤ : Opens ℝ) volume :=
    (locallyIntegrable_ofReal_iff.mpr h₂).locallyIntegrableOn _
  have hsum : (fun t : ℝ ↦ ((y₁ t + y₂ t : ℝ) : ℂ)) =
      (fun t : ℝ ↦ (y₁ t : ℂ)) + (fun t : ℝ ↦ (y₂ t : ℂ)) := by ext t; simp
  simpa only [realSolDist_def, hsum] using Distribution.ofFun_add h1C h2C

theorem realSolDist_smul (c : ℝ) (y : ℝ → ℝ) :
    realSolDist (fun t ↦ c * y t) = (c : ℂ) • realSolDist y := by
  ext φ
  by_cases hc : c = 0
  · subst hc
    have h0 : (fun t : ℝ ↦ (0 : ℝ) * y t) = 0 := by ext t; simp
    rw [h0, Complex.ofReal_zero, zero_smul, zero_apply]
    change realSolDist (fun _ : ℝ ↦ (0 : ℝ)) φ = 0
    rw [realSolDist_apply locallyIntegrable_zero]
    simp
  · by_cases hy : LocallyIntegrable y volume
    · have hyc : LocallyIntegrable (fun t ↦ c * y t) volume :=
        (hy.smul c).congr (Eventually.of_forall fun t ↦ by simp [smul_eq_mul])
      rw [realSolDist_apply hyc, smul_apply, realSolDist_apply hy, smul_eq_mul,
        ← integral_const_mul]
      exact integral_congr_ae (Eventually.of_forall fun t ↦ by push_cast; ring)
    · have hyC : ¬ LocallyIntegrableOn (fun t : ℝ ↦ (y t : ℂ)) (⊤ : Opens ℝ) volume := fun h ↦ by
        rw [TopologicalSpace.Opens.coe_top, locallyIntegrableOn_univ,
          locallyIntegrable_ofReal_iff] at h
        exact hy h
      have hcyc : ¬ LocallyIntegrableOn (fun t : ℝ ↦ ((c * y t : ℝ) : ℂ))
          (⊤ : Opens ℝ) volume := fun h ↦ by
        rw [TopologicalSpace.Opens.coe_top, locallyIntegrableOn_univ,
          locallyIntegrable_ofReal_iff] at h
        exact hy ((h.smul c⁻¹).congr (Eventually.of_forall fun t ↦ by
          simp only [Pi.smul_def, smul_eq_mul]; field_simp [hc]))
      simp only [realSolDist_def, Distribution.ofFun_eq_zero hyC,
        Distribution.ofFun_eq_zero hcyc, zero_apply, smul_zero]

theorem toDistributionLM_realSolTempered {y : ℝ → ℝ}
    (hy_meas : AEStronglyMeasurable y volume)
    (hy_poly : ∃ C : ℝ, ∃ m : ℕ, ∀ t : ℝ, |y t| ≤ C * (1 + |t|) ^ m) :
    TemperedDistribution.toDistributionLM (realSolTempered y) = realSolDist y := by
  ext φ
  rw [TemperedDistribution.toDistributionLM_apply, realSolTempered_apply hy_meas hy_poly,
    realSolDist_apply (locallyIntegrable_of_hasPolyGrowth ⟨hy_meas, hy_poly⟩)]
  exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp [mul_comm])

end DistributionalPID
end Papers.arxiv_2501_00820
end

public section

noncomputable section

open Complex Filter LineDeriv MeasureTheory Set TopologicalSpace
open scoped ContDiff Distributions Interval NNReal RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2501_00820
section DistributionalPID

private lemma causal_mul_integrable {f g : ℝ → ℝ} (hf : LocallyIntegrable (causal f) volume)
    (hg : Continuous g) (hg_cs : HasCompactSupport g) :
    Integrable (fun t : ℝ ↦ causal f t * g t) volume :=
  (hf.integrable_smul_right_of_hasCompactSupport hg hg_cs).congr
    (Eventually.of_forall fun t ↦ by simp [smul_eq_mul, mul_comm])

private lemma integral_causal_mul_eq_Ioi (f : ℝ → ℝ) {g : ℝ → ℝ} :
    ∫ t : ℝ, causal f t * g t ∂volume = ∫ t in Ioi (0 : ℝ), f t * g t := by
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici (0 : ℝ)) fun t ht ↦ by
      rw [causal_of_neg f (not_le.mp ht), zero_mul],
    integral_Ici_eq_integral_Ioi]
  exact setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by rw [causal_of_nonneg f ht.le]

private lemma hibp_Ioi {u u' v v' : ℝ → ℝ} (hu : ContDiff ℝ 1 u) (hu' : ∀ t, deriv u t = u' t)
    (hv : ContDiff ℝ ∞ v) (hv' : ∀ t, deriv v t = v' t) (hv_cs : HasCompactSupport v) :
    ∫ t in Ioi (0 : ℝ), u t * v' t = -(u 0 * v 0) - ∫ t in Ioi (0 : ℝ), u' t * v t := by
  have hu'_c : Continuous u' := by
    have : u' = deriv u := funext fun t ↦ (hu' t).symm
    rw [this]; exact hu.continuous_deriv le_rfl
  have hv'_c : Continuous v' := by
    have : v' = deriv v := funext fun t ↦ (hv' t).symm
    rw [this]; exact hv.continuous_deriv (by simp)
  have hv'_cs : HasCompactSupport v' := by
    have : v' = deriv v := funext fun t ↦ (hv' t).symm
    rw [this]; exact hv_cs.deriv
  have hi1 : IntegrableOn (fun t ↦ u' t * v t) (Ioi 0) :=
    (hu'_c.mul hv.continuous).integrable_of_hasCompactSupport hv_cs.mul_left |>.integrableOn
  have hi2 : IntegrableOn (fun t ↦ u t * v' t) (Ioi 0) :=
    (hu.continuous.mul hv'_c).integrable_of_hasCompactSupport hv'_cs.mul_left |>.integrableOn
  have htend : Tendsto (fun t ↦ u t * v t) atTop (𝓝 0) := by
    rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at hv_cs
    exact tendsto_const_nhds.congr' (Eventually.mono (hv_cs.filter_mono atTop_le_cocompact)
      fun t ht ↦ by simp [ht])
  have hftc := MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto'
    (fun t _ ↦ by
      dsimp only [Pi.add_apply]
      rw [← hu' t, ← hv' t]
      exact (hu.differentiable one_ne_zero t).hasDerivAt.mul
        (hv.differentiable (by simp) t).hasDerivAt)
    (hi1.add hi2) htend
  change ∫ x in Ioi (0 : ℝ), (u' x * v x + u x * v' x) = 0 - u 0 * v 0 at hftc
  rw [integral_add hi1 hi2, zero_sub] at hftc
  linarith

/-- First distributional derivative of `realSolDist (causal y)` for `y ∈ C¹`:
`∂₁ (y η) = y(0) δ + y' η`. -/
theorem lineDerivOp_realSolDist_causal {y : ℝ → ℝ} (hy : ContDiff ℝ 1 y) :
    ∂_{(1 : ℝ)} (realSolDist (causal y)) =
      (y 0 : ℂ) • realDistDiracDeriv 0 + realSolDist (causal (deriv y)) := by
  ext φ
  have hy_loc := locallyIntegrable_causal_of_continuousOn hy.continuous.continuousOn
  have hdy_loc := locallyIntegrable_causal_of_continuousOn (hy.continuous_deriv le_rfl).continuousOn
  rw [Distribution.lineDerivOp_apply_apply, realSolDist_apply hy_loc, add_apply,
    smul_apply, realDistDiracDeriv_apply, realSolDist_apply hdy_loc]
  simp only [pow_zero, one_mul, iteratedDeriv_zero, smul_eq_mul]
  have h_lhs : ∫ t : ℝ, ((-(∂_{(1 : ℝ)} φ) : 𝓓((⊤ : Opens ℝ), ℝ)) t : ℂ) * (causal y t : ℂ) =
      ((-∫ t in Ioi (0 : ℝ), y t * deriv (φ : ℝ → ℝ) t : ℝ) : ℂ) := by
    have hint := causal_mul_integrable hy_loc (φ.contDiff.continuous_deriv (by simp))
      φ.hasCompactSupport.deriv
    have hcoe : ∫ t : ℝ, ((-(∂_{(1 : ℝ)} φ) : 𝓓((⊤ : Opens ℝ), ℝ)) t : ℂ) * (causal y t : ℂ) =
        -((∫ t : ℝ, causal y t * deriv (φ : ℝ → ℝ) t ∂volume : ℝ) : ℂ) := by
      have hcomm := Complex.ofRealCLM.integral_comp_comm hint
      simp only [Complex.ofRealCLM_apply] at hcomm
      rw [← hcomm, ← integral_neg]
      refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
      dsimp only
      rw [FunLike.coe_neg, Pi.neg_apply, TestFunction.lineDerivOp_one_apply_eq_deriv]
      push_cast; ring
    rw [hcoe, integral_causal_mul_eq_Ioi y, ← Complex.ofReal_neg]
  have h_rhs : ∫ t : ℝ, (φ t : ℂ) * (causal (deriv y) t : ℂ) =
      ((∫ t in Ioi (0 : ℝ), deriv y t * φ t : ℝ) : ℂ) := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm
      (causal_mul_integrable hdy_loc φ.contDiff.continuous φ.hasCompactSupport)
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [← integral_causal_mul_eq_Ioi (deriv y), ← hcomm]
    exact integral_congr_ae (Eventually.of_forall fun t ↦ by simp [mul_comm])
  have hibp := hibp_Ioi hy (fun _ ↦ rfl) φ.contDiff (fun _ ↦ rfl) φ.hasCompactSupport
  rw [h_lhs, h_rhs, show -∫ t in Ioi (0 : ℝ), y t * deriv (φ : ℝ → ℝ) t =
    y 0 * φ 0 + ∫ t in Ioi (0 : ℝ), deriv y t * φ t by linarith]
  push_cast; ring

/-- Higher distributional derivative of `realSolDist (causal y)` for `y ∈ C^k`:
`D^k (y η) = y^(k) η + ∑ j < k, y^(j)(0) δ^(k - 1 - j)`. -/
theorem iterate_lineDerivOp_realSolDist_causal {y : ℝ → ℝ} {k : ℕ} (hy : ContDiff ℝ k y) :
    (LineDeriv.lineDerivOp (1 : ℝ))^[k] (realSolDist (causal y)) =
      realSolDist (causal (iteratedDeriv k y)) +
        ∑ j ∈ Finset.range k,
          ((iteratedDeriv j y 0 : ℝ) : ℂ) • realDistDiracDeriv (k - 1 - j) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have hy_k : ContDiff ℝ k y := hy.of_le (by exact_mod_cast Nat.le_succ k)
    have hcd1 : ContDiff ℝ 1 (iteratedDeriv k y) := by
      rw [contDiff_one_iff_deriv]
      refine ⟨fun t ↦ hy.differentiable_iteratedDeriv k (by exact_mod_cast Nat.lt_succ_self k) t,
        ?_⟩
      rw [← iteratedDeriv_succ]
      exact hy.continuous_iteratedDeriv (k + 1) (by exact_mod_cast le_rfl)
    rw [Function.iterate_succ_apply', ih hy_k, LineDeriv.lineDerivOp_add,
      lineDerivOp_realSolDist_causal hcd1, ← iteratedDeriv_succ, LineDeriv.lineDerivOp_sum]
    have hsum : (∑ j ∈ Finset.range k,
        ∂_{(1 : ℝ)} (((iteratedDeriv j y 0 : ℝ) : ℂ) • realDistDiracDeriv (k - 1 - j))) =
        ∑ j ∈ Finset.range k,
          ((iteratedDeriv j y 0 : ℝ) : ℂ) • realDistDiracDeriv (k + 1 - 1 - j) := by
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      rw [distribution_lineDerivOp_complex_smul, lineDerivOp_realDistDiracDeriv]
      congr 2; omega
    rw [hsum, Finset.sum_range_succ]
    simp only [Nat.add_sub_cancel, Nat.sub_self]; abel

/-- Higher distributional derivative of `realSolTempered (causal y)` in `𝓢'(ℝ, ℂ)`. -/
theorem iterate_lineDerivOp_realSolTempered_causal {y : ℝ → ℝ} {k : ℕ} (hy : ContDiff ℝ k y)
    (hy_poly : ∀ j ≤ k, ∃ C : ℝ, ∃ m : ℕ,
      ∀ t ≥ 0, |iteratedDeriv j y t| ≤ C * (1 + |t|) ^ m) :
    (LineDeriv.lineDerivOp (1 : ℝ))^[k] (realSolTempered (causal y)) =
      realSolTempered (causal (iteratedDeriv k y)) +
        ∑ j ∈ Finset.range k, ((iteratedDeriv j y 0 : ℝ) : ℂ) • realDiracDeriv (k - 1 - j) := by
  apply TemperedDistribution.toDistributionLM_injective
  obtain ⟨C₀, m₀, hC₀⟩ := hy_poly 0 (Nat.zero_le k)
  obtain ⟨Ck, mk, hCk⟩ := hy_poly k le_rfl
  rw [toDistributionLM_iterate_lineDerivOp,
    toDistributionLM_realSolTempered
      (aestronglyMeasurable_causal hy.continuous.aestronglyMeasurable)
      ⟨max C₀ 0, m₀, polyBound_causal hC₀⟩,
    map_add, map_sum,
    toDistributionLM_realSolTempered (aestronglyMeasurable_causal
      (hy.continuous_iteratedDeriv k (by exact_mod_cast le_rfl)).aestronglyMeasurable)
      ⟨max Ck 0, mk, polyBound_causal hCk⟩,
    iterate_lineDerivOp_realSolDist_causal hy]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ by rw [map_smul, toDistributionLM_realDiracDeriv]

/-- First distributional derivative of `realSolTempered (causal y)` in `𝓢'(ℝ, ℂ)`. -/
theorem lineDerivOp_realSolTempered_causal {y : ℝ → ℝ} (hy : ContDiff ℝ 1 y)
    (hy_poly : ∃ C : ℝ, ∃ m : ℕ, ∀ t ≥ 0, |y t| ≤ C * (1 + |t|) ^ m)
    (hdy_poly : ∃ C : ℝ, ∃ m : ℕ, ∀ t ≥ 0, |deriv y t| ≤ C * (1 + |t|) ^ m) :
    ∂_{(1 : ℝ)} (realSolTempered (causal y)) =
      (y 0 : ℂ) • realDiracDeriv 0 + realSolTempered (causal (deriv y)) := by
  have hall : ∀ j ≤ 1, ∃ C : ℝ, ∃ m : ℕ, ∀ t ≥ 0, |iteratedDeriv j y t| ≤ C * (1 + |t|) ^ m :=
    fun j hj ↦ by interval_cases j <;> simpa using ‹_›
  simpa [add_comm] using iterate_lineDerivOp_realSolTempered_causal (k := 1) hy hall

/-- Closed-loop piecewise linear PID distributional ODE predicate in `𝓢'(ℝ, ℂ)`. -/
def IsClosedLoopPwlTemperedSol (n : ℕ) (a : EuclideanSpace ℝ (Fin n))
    (Kp Ki Kd b : ℝ) (Y_dist : 𝓢'(ℝ, ℂ)) : Prop :=
  (LineDeriv.lineDerivOp (1 : ℝ))^[n + 1] Y_dist +
      ∑ i : Fin n, (a i : ℂ) • (LineDeriv.lineDerivOp (1 : ℝ))^[i.1 + 1] Y_dist +
      (Kp : ℂ) • ∂_{(1 : ℝ)} Y_dist + (Ki : ℂ) • Y_dist +
      (Kd : ℂ) • (LineDeriv.lineDerivOp (1 : ℝ))^[2] Y_dist =
    (Kp - b : ℂ) • realDiracDeriv 0 + (Ki : ℂ) • TemperedDistribution.heavisideReal +
      (Kd : ℂ) • realDiracDeriv 1

theorem isClosedLoopPwlTemperedSol_def (n : ℕ) (a : EuclideanSpace ℝ (Fin n))
    (Kp Ki Kd b : ℝ) (Y_dist : 𝓢'(ℝ, ℂ)) :
    IsClosedLoopPwlTemperedSol n a Kp Ki Kd b Y_dist ↔
      (LineDeriv.lineDerivOp (1 : ℝ))^[n + 1] Y_dist +
          ∑ i : Fin n, (a i : ℂ) • (LineDeriv.lineDerivOp (1 : ℝ))^[i.1 + 1] Y_dist +
          (Kp : ℂ) • ∂_{(1 : ℝ)} Y_dist + (Ki : ℂ) • Y_dist +
          (Kd : ℂ) • (LineDeriv.lineDerivOp (1 : ℝ))^[2] Y_dist =
        (Kp - b : ℂ) • realDiracDeriv 0 + (Ki : ℂ) • TemperedDistribution.heavisideReal +
          (Kd : ℂ) • realDiracDeriv 1 := Iff.rfl

@[simp, grind =]
theorem isClosedLoopPwlTemperedSol_iff (n : ℕ) (a : EuclideanSpace ℝ (Fin n))
    (Kp Ki Kd b : ℝ) (Y_dist : 𝓢'(ℝ, ℂ)) :
    IsClosedLoopPwlTemperedSol n a Kp Ki Kd b Y_dist ↔
      (LineDeriv.lineDerivOp (1 : ℝ))^[n + 1] Y_dist +
          ∑ i : Fin n, (a i : ℂ) • (LineDeriv.lineDerivOp (1 : ℝ))^[i.1 + 1] Y_dist +
          (Kp : ℂ) • ∂_{(1 : ℝ)} Y_dist + (Ki : ℂ) • Y_dist +
          (Kd : ℂ) • (LineDeriv.lineDerivOp (1 : ℝ))^[2] Y_dist =
        (Kp - b : ℂ) • realDiracDeriv 0 + (Ki : ℂ) • TemperedDistribution.heavisideReal +
          (Kd : ℂ) • realDiracDeriv 1 := Iff.rfl

/-- Closed-loop piecewise linear PID distributional ODE predicate in `𝓓'((⊤ : Opens ℝ), ℂ)`. -/
def IsClosedLoopPwlDistSol (n : ℕ) (a : EuclideanSpace ℝ (Fin n))
    (Kp Ki Kd b : ℝ) (Y_dist : 𝓓'((⊤ : Opens ℝ), ℂ)) : Prop :=
  (LineDeriv.lineDerivOp (1 : ℝ))^[n + 1] Y_dist +
      ∑ i : Fin n, (a i : ℂ) • (LineDeriv.lineDerivOp (1 : ℝ))^[i.1 + 1] Y_dist +
      (Kp : ℂ) • ∂_{(1 : ℝ)} Y_dist + (Ki : ℂ) • Y_dist +
      (Kd : ℂ) • (LineDeriv.lineDerivOp (1 : ℝ))^[2] Y_dist =
    (Kp - b : ℂ) • realDistDiracDeriv 0 + (Ki : ℂ) • realDistHeaviside +
      (Kd : ℂ) • realDistDiracDeriv 1

theorem isClosedLoopPwlDistSol_def (n : ℕ) (a : EuclideanSpace ℝ (Fin n))
    (Kp Ki Kd b : ℝ) (Y_dist : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    IsClosedLoopPwlDistSol n a Kp Ki Kd b Y_dist ↔
      (LineDeriv.lineDerivOp (1 : ℝ))^[n + 1] Y_dist +
          ∑ i : Fin n, (a i : ℂ) • (LineDeriv.lineDerivOp (1 : ℝ))^[i.1 + 1] Y_dist +
          (Kp : ℂ) • ∂_{(1 : ℝ)} Y_dist + (Ki : ℂ) • Y_dist +
          (Kd : ℂ) • (LineDeriv.lineDerivOp (1 : ℝ))^[2] Y_dist =
        (Kp - b : ℂ) • realDistDiracDeriv 0 + (Ki : ℂ) • realDistHeaviside +
          (Kd : ℂ) • realDistDiracDeriv 1 := Iff.rfl

@[simp, grind =]
theorem isClosedLoopPwlDistSol_iff (n : ℕ) (a : EuclideanSpace ℝ (Fin n))
    (Kp Ki Kd b : ℝ) (Y_dist : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    IsClosedLoopPwlDistSol n a Kp Ki Kd b Y_dist ↔
      (LineDeriv.lineDerivOp (1 : ℝ))^[n + 1] Y_dist +
          ∑ i : Fin n, (a i : ℂ) • (LineDeriv.lineDerivOp (1 : ℝ))^[i.1 + 1] Y_dist +
          (Kp : ℂ) • ∂_{(1 : ℝ)} Y_dist + (Ki : ℂ) • Y_dist +
          (Kd : ℂ) • (LineDeriv.lineDerivOp (1 : ℝ))^[2] Y_dist =
        (Kp - b : ℂ) • realDistDiracDeriv 0 + (Ki : ℂ) • realDistHeaviside +
          (Kd : ℂ) • realDistDiracDeriv 1 := Iff.rfl

/-- Exact equivalence between tempered and classical closed-loop distributional solutions. -/
theorem isClosedLoopPwlTemperedSol_iff_dist (n : ℕ) (a : EuclideanSpace ℝ (Fin n))
    (Kp Ki Kd b : ℝ) (Y_dist : 𝓢'(ℝ, ℂ)) :
    IsClosedLoopPwlTemperedSol n a Kp Ki Kd b Y_dist ↔
      IsClosedLoopPwlDistSol n a Kp Ki Kd b (TemperedDistribution.toDistributionLM Y_dist) := by
  rw [isClosedLoopPwlTemperedSol_iff, isClosedLoopPwlDistSol_iff,
    ← TemperedDistribution.toDistributionLM_injective.eq_iff]
  simp only [map_add, map_sum, map_smul, toDistributionLM_iterate_lineDerivOp,
    toDistributionLM_realDiracDeriv, TemperedDistribution.toDistributionLM_lineDerivOp]
  rfl

/-- First-order (`n = 1`) specialization of `IsClosedLoopPwlTemperedSol`. -/
theorem isClosedLoopPwlTemperedSol_one_iff (a : EuclideanSpace ℝ (Fin 1))
    (Kp Ki Kd b : ℝ) (Y_dist : 𝓢'(ℝ, ℂ)) :
    IsClosedLoopPwlTemperedSol 1 a Kp Ki Kd b Y_dist ↔
      (1 + Kd : ℂ) • (LineDeriv.lineDerivOp (1 : ℝ))^[2] Y_dist +
          (a 0 + Kp : ℂ) • ∂_{(1 : ℝ)} Y_dist + (Ki : ℂ) • Y_dist =
        (Kp - b : ℂ) • realDiracDeriv 0 + (Ki : ℂ) • TemperedDistribution.heavisideReal +
          (Kd : ℂ) • realDiracDeriv 1 := by
  rw [isClosedLoopPwlTemperedSol_iff]
  simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, Function.iterate_one]
  have h1 : (LineDeriv.lineDerivOp (1 : ℝ))^[2] Y_dist +
      (Kd : ℂ) • (LineDeriv.lineDerivOp (1 : ℝ))^[2] Y_dist =
      (1 + Kd : ℂ) • (LineDeriv.lineDerivOp (1 : ℝ))^[2] Y_dist := by rw [add_smul, one_smul]
  have h2 : (a 0 : ℂ) • ∂_{(1 : ℝ)} Y_dist + (Kp : ℂ) • ∂_{(1 : ℝ)} Y_dist =
      (a 0 + Kp : ℂ) • ∂_{(1 : ℝ)} Y_dist := by rw [add_smul]
  constructor <;> intro h
  · rw [← h1, ← h2]; exact (by rw [← h]; abel)
  · rw [← h1, ← h2] at h; exact (by rw [← h]; abel)

/-- First-order (`n = 1`) specialization of `IsClosedLoopPwlDistSol`. -/
theorem isClosedLoopPwlDistSol_one_iff (a : EuclideanSpace ℝ (Fin 1))
    (Kp Ki Kd b : ℝ) (Y_dist : 𝓓'((⊤ : Opens ℝ), ℂ)) :
    IsClosedLoopPwlDistSol 1 a Kp Ki Kd b Y_dist ↔
      (1 + Kd : ℂ) • (LineDeriv.lineDerivOp (1 : ℝ))^[2] Y_dist +
          (a 0 + Kp : ℂ) • ∂_{(1 : ℝ)} Y_dist + (Ki : ℂ) • Y_dist =
        (Kp - b : ℂ) • realDistDiracDeriv 0 + (Ki : ℂ) • realDistHeaviside +
          (Kd : ℂ) • realDistDiracDeriv 1 := by
  rw [isClosedLoopPwlDistSol_iff]
  simp only [Fin.sum_univ_one, Fin.val_zero, zero_add, Function.iterate_one]
  have h1 : (LineDeriv.lineDerivOp (1 : ℝ))^[2] Y_dist +
      (Kd : ℂ) • (LineDeriv.lineDerivOp (1 : ℝ))^[2] Y_dist =
      (1 + Kd : ℂ) • (LineDeriv.lineDerivOp (1 : ℝ))^[2] Y_dist := by rw [add_smul, one_smul]
  have h2 : (a 0 : ℂ) • ∂_{(1 : ℝ)} Y_dist + (Kp : ℂ) • ∂_{(1 : ℝ)} Y_dist =
      (a 0 + Kp : ℂ) • ∂_{(1 : ℝ)} Y_dist := by rw [add_smul]
  constructor <;> intro h
  · rw [← h1, ← h2]; exact (by rw [← h]; abel)
  · rw [← h1, ← h2] at h; exact (by rw [← h]; abel)

private lemma realDistHeaviside_eq_realSolDist :
    realDistHeaviside = realSolDist (causal fun _ ↦ (1 : ℝ)) := by
  ext φ
  rw [realDistHeaviside_apply, realSolDist_apply
    (locallyIntegrable_causal_of_continuousOn continuousOn_const)]
  conv_rhs =>
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := Ici (0 : ℝ)) fun t ht ↦ by
        rw [causal_of_neg _ (not_le.mp ht), Complex.ofReal_zero, mul_zero],
      integral_Ici_eq_integral_Ioi]
  exact (setIntegral_congr_fun measurableSet_Ioi fun t ht ↦ by
    rw [causal_of_nonneg _ ht.le, Complex.ofReal_one, mul_one]).symm

private lemma eq_zero_of_deltaDeriv_linear {c₀ c₁ : ℂ} {f : ℝ → ℝ} (hf : Continuous f)
    (h : c₁ • realDistDiracDeriv 1 + c₀ • realDistDiracDeriv 0 + realSolDist (causal f) = 0) :
    c₁ = 0 ∧ c₀ = 0 ∧ ∀ t ≥ 0, f t = 0 := by
  have h_pos : ∀ t > 0, f t = 0 := by
    have hloc : LocallyIntegrableOn (fun t : ℝ ↦ (causal f t : ℂ)) (Ioi 0) volume :=
      (locallyIntegrable_ofReal_iff.mpr
        (locallyIntegrable_causal_of_continuousOn hf.continuousOn)).locallyIntegrableOn _
    have hvan : Distribution.ofFun (⟨Ioi 0, isOpen_Ioi⟩ : Opens ℝ)
        (fun t : ℝ ↦ (causal f t : ℂ)) volume ⊤ = 0 := by
      ext φ
      rw [Distribution.ofFun_apply hloc]
      let ψ : 𝓓((⊤ : Opens ℝ), ℝ) := ⟨φ, φ.contDiff, φ.hasCompactSupport, fun _ _ ↦ trivial⟩
      have h0 : (c₁ • realDistDiracDeriv 1 + c₀ • realDistDiracDeriv 0 +
          realSolDist (causal f)) ψ = 0 := by rw [h]; rfl
      have hnhds0 : (ψ : ℝ → ℝ) =ᶠ[𝓝 (0 : ℝ)] 0 :=
        notMem_tsupport_iff_eventuallyEq.mp fun hm ↦ (not_lt_of_ge le_rfl) (φ.tsupport_subset hm)
      have hd0 : iteratedDeriv 0 (ψ : ℝ → ℝ) 0 = 0 := by simpa using hnhds0.eq_of_nhds
      have hd1 : iteratedDeriv 1 (ψ : ℝ → ℝ) 0 = 0 := by rw [hnhds0.iteratedDeriv_eq 1]; simp
      simp only [add_apply, smul_apply,
        realDistDiracDeriv_apply, hd0, hd1, Complex.ofReal_zero, mul_zero, smul_eq_mul,
        zero_add] at h0
      rw [realSolDist_apply (locallyIntegrable_causal_of_continuousOn hf.continuousOn)] at h0
      change ∫ t : ℝ, (φ t : ℂ) * (causal f t : ℂ) = 0 at h0
      simpa [Complex.real_smul] using h0
    have hzero : Distribution.ofFun (⟨Ioi 0, isOpen_Ioi⟩ : Opens ℝ) (0 : ℝ → ℂ) volume ⊤ = 0 := by
      ext χ
      change Distribution.ofFun (⟨Ioi 0, isOpen_Ioi⟩ : Opens ℝ)
        (fun _ : ℝ ↦ (0 : ℂ)) volume ⊤ χ = 0
      rw [Distribution.ofFun_apply locallyIntegrableOn_zero]
      simp
    have hae := Distribution.ofFun_injective hloc locallyIntegrableOn_zero (hvan.trans hzero.symm)
    have hcont_on : ContinuousOn (fun t : ℝ ↦ (causal f t : ℂ)) (Ioi 0) :=
      (Complex.continuous_ofReal.comp hf).continuousOn.congr fun t ht ↦ by
        simp [causal_of_nonneg f ht.le]
    have heq := Measure.eqOn_open_of_ae_eq hae isOpen_Ioi hcont_on continuousOn_const
    intro t ht
    have hct := heq ht
    dsimp only at hct
    rw [causal_of_nonneg f ht.le] at hct
    exact Complex.ofReal_eq_zero.mp hct
  have hge0 : ∀ t ≥ 0, f t = 0 := fun t ht ↦ by
    rcases ht.eq_or_lt with rfl | ht_pos
    · exact tendsto_nhds_unique
        (hf.continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0)))
        (tendsto_const_nhds.congr'
          (Eventually.mono (self_mem_nhdsWithin (s := Ioi 0)) fun s hs ↦ (h_pos s hs).symm))
    · exact h_pos t ht_pos
  have h_causal_zero : realSolDist (causal f) = 0 := by
    rw [realSolDist_congr_ae (y₂ := 0) (Eventually.of_forall fun t ↦ by
      by_cases ht : 0 ≤ t
      · simp [causal_of_nonneg f ht, hge0 t ht]
      · simp [causal_of_neg f (not_le.mp ht)])]
    ext φ
    change realSolDist (fun _ : ℝ ↦ (0 : ℝ)) φ = 0
    rw [realSolDist_apply locallyIntegrable_zero]
    simp
  rw [h_causal_zero, add_zero] at h
  have hsum_eq : (∑ k ∈ Finset.range 2,
      Distribution.deltaDerivSMul (Ω := (⊤ : Opens ℝ)) (0 : ℝ) k
        (if k = 0 then c₀ else c₁)) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]
    simp only [ite_true, one_ne_zero, ite_false]
    rw [← h]
    ext φ
    simp [Distribution.deltaDerivSMul_apply, realDistDiracDeriv_apply, Complex.real_smul,
      mul_comm]
    ring
  have hc0 := Distribution.eq_zero_of_sum_deltaDerivSMul_eq_zero (Ω := (⊤ : Opens ℝ))
    (a := (0 : ℝ)) trivial hsum_eq (k := 0) (by decide)
  have hc1 := Distribution.eq_zero_of_sum_deltaDerivSMul_eq_zero (Ω := (⊤ : Opens ℝ))
    (a := (0 : ℝ)) trivial hsum_eq (k := 1) (by decide)
  simp only [ite_true, one_ne_zero, ite_false] at hc0 hc1
  exact ⟨hc1, hc0, hge0⟩

private lemma locallyIntegrable_const_mul {c : ℝ} {f : ℝ → ℝ} (hf : LocallyIntegrable f volume) :
    LocallyIntegrable (fun t ↦ c * f t) volume :=
  (hf.smul c).congr (Eventually.of_forall fun _ ↦ smul_eq_mul _ _)

/-- **Exact classical-jump characterization** of `IsClosedLoopPwlDistSol` for `n = 1` on causal
`C²` trajectories `y η`. -/
theorem isClosedLoopPwlDistSol_one_causal_iff {a : EuclideanSpace ℝ (Fin 1)}
    {Kp Ki Kd b : ℝ} {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) :
    IsClosedLoopPwlDistSol 1 a Kp Ki Kd b (realSolDist (causal y)) ↔
      (1 + Kd) * y 0 = Kd ∧
      (1 + Kd) * deriv y 0 + (a 0 + Kp) * y 0 = Kp - b ∧
      ∀ t ≥ 0, (1 + Kd) * iteratedDeriv 2 y t + (a 0 + Kp) * deriv y t + Ki * y t = Ki := by
  have hy1 : ContDiff ℝ 1 y := hy.of_le (by norm_num)
  have hd1 := iterate_lineDerivOp_realSolDist_causal (k := 1) hy1
  have hd2 := iterate_lineDerivOp_realSolDist_causal (k := 2) hy
  rw [Finset.sum_range_one] at hd1
  rw [Finset.sum_range_succ, Finset.sum_range_one] at hd2
  simp only [Function.iterate_one, iteratedDeriv_zero, iteratedDeriv_one] at hd1 hd2
  have h1_loc := locallyIntegrable_causal_of_continuousOn
    (hy.continuous_iteratedDeriv 2 (by norm_num)).continuousOn
  have h2_loc := locallyIntegrable_causal_of_continuousOn
    (hy.continuous_deriv (by norm_num)).continuousOn
  have h3_loc := locallyIntegrable_causal_of_continuousOn hy.continuous.continuousOn
  have h4_loc := locallyIntegrable_causal_of_continuousOn (continuousOn_const (c := (1 : ℝ)))
  let res : ℝ → ℝ := fun t ↦ (1 + Kd) * iteratedDeriv 2 y t + (a 0 + Kp) * deriv y t + Ki * y t - Ki
  have hres_cont : Continuous res :=
    ((continuous_const.mul (hy.continuous_iteratedDeriv 2 (by norm_num))).add
      (continuous_const.mul (hy.continuous_deriv (by norm_num)))).add
      (continuous_const.mul hy.continuous) |>.sub continuous_const
  have h12_loc : LocallyIntegrable (fun t ↦ (1 + Kd) * causal (iteratedDeriv 2 y) t +
      (a 0 + Kp) * causal (deriv y) t) volume :=
    (locallyIntegrable_const_mul h1_loc).add (locallyIntegrable_const_mul h2_loc)
  have h123_loc : LocallyIntegrable (fun t ↦ (1 + Kd) * causal (iteratedDeriv 2 y) t +
      (a 0 + Kp) * causal (deriv y) t + Ki * causal y t) volume :=
    h12_loc.add (locallyIntegrable_const_mul h3_loc)
  have hres_dist :
      ((1 + Kd : ℂ) • realSolDist (causal (iteratedDeriv 2 y)) +
        (a 0 + Kp : ℂ) • realSolDist (causal (deriv y)) +
        (Ki : ℂ) • realSolDist (causal y) -
        (Ki : ℂ) • realDistHeaviside) = realSolDist (causal res) := by
    rw [realDistHeaviside_eq_realSolDist, ← Complex.ofReal_one, ← Complex.ofReal_add,
      ← Complex.ofReal_add, sub_eq_add_neg, ← neg_smul, ← Complex.ofReal_neg,
      ← realSolDist_smul (1 + Kd), ← realSolDist_smul (a 0 + Kp),
      ← realSolDist_smul Ki, ← realSolDist_smul (-Ki),
      ← realSolDist_add (locallyIntegrable_const_mul h1_loc) (locallyIntegrable_const_mul h2_loc),
      ← realSolDist_add h12_loc (locallyIntegrable_const_mul h3_loc),
      ← realSolDist_add h123_loc (locallyIntegrable_const_mul h4_loc)]
    refine realSolDist_congr_ae (Eventually.of_forall fun t ↦ ?_)
    by_cases ht : 0 ≤ t
    · simp only [res, causal_of_nonneg _ ht]; ring
    · push Not at ht; simp only [causal_of_neg _ ht]; ring
  rw [isClosedLoopPwlDistSol_one_iff,
    show ∀ A B : 𝓓'((⊤ : Opens ℝ), ℂ), A = B ↔ A - B = 0 from fun _ _ ↦ sub_eq_zero.symm, hd1, hd2]
  have hrearrange :
      ((1 + Kd : ℂ) • (realSolDist (causal (iteratedDeriv 2 y)) +
          (((y 0 : ℝ) : ℂ) • realDistDiracDeriv 1 +
            ((deriv y 0 : ℝ) : ℂ) • realDistDiracDeriv 0)) +
        (a 0 + Kp : ℂ) • (realSolDist (causal (deriv y)) +
          ((y 0 : ℝ) : ℂ) • realDistDiracDeriv 0) +
        (Ki : ℂ) • realSolDist (causal y) -
        ((Kp - b : ℂ) • realDistDiracDeriv 0 + (Ki : ℂ) • realDistHeaviside +
          (Kd : ℂ) • realDistDiracDeriv 1)) =
      (((1 + Kd) * y 0 - Kd : ℝ) : ℂ) • realDistDiracDeriv 1 +
        (((1 + Kd) * deriv y 0 + (a 0 + Kp) * y 0 - (Kp - b) : ℝ) : ℂ) • realDistDiracDeriv 0 +
        realSolDist (causal res) := by
    rw [← hres_dist]
    simp only [smul_add, smul_smul, Complex.ofReal_sub, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_one, sub_smul, add_smul]
    abel
  rw [hrearrange]
  constructor
  · intro h0
    obtain ⟨hc1, hc0, hres0⟩ := eq_zero_of_deltaDeriv_linear hres_cont h0
    rw [Complex.ofReal_eq_zero, sub_eq_zero] at hc1 hc0
    exact ⟨hc1, hc0, fun t ht ↦ by linarith [hres0 t ht]⟩
  · rintro ⟨h1, h2, h3⟩
    have hc1 : (((1 + Kd) * y 0 - Kd : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_eq_zero, sub_eq_zero]; exact h1
    have hc0 : (((1 + Kd) * deriv y 0 + (a 0 + Kp) * y 0 - (Kp - b) : ℝ) : ℂ) = 0 := by
      rw [Complex.ofReal_eq_zero, sub_eq_zero]; exact h2
    have h0_ae : causal res =ᵐ[volume] 0 := Eventually.of_forall fun t ↦ by
      by_cases ht : 0 ≤ t
      · rw [causal_of_nonneg _ ht]; dsimp only [res]; simp only [Pi.zero_apply]; linarith [h3 t ht]
      · rw [causal_of_neg _ (not_le.mp ht)]; rfl
    have hres_zero : realSolDist (causal res) = 0 := by
      rw [realSolDist_congr_ae h0_ae, realSolDist_def]
      exact Distribution.ofFun_zero
    rw [hc1, hc0, hres_zero, zero_smul, zero_smul, add_zero, add_zero]

/-- Tempered `n = 1` closed-loop solution from a `C²` causal trajectory with polynomial growth. -/
theorem isClosedLoopPwlTemperedSol_one_causal {a : EuclideanSpace ℝ (Fin 1)}
    {Kp Ki Kd b : ℝ} {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y)
    (hy_poly : ∀ j ≤ 2, ∃ C : ℝ, ∃ m : ℕ, ∀ t ≥ 0, |iteratedDeriv j y t| ≤ C * (1 + |t|) ^ m)
    (h1 : (1 + Kd) * y 0 = Kd)
    (h2 : (1 + Kd) * deriv y 0 + (a 0 + Kp) * y 0 = Kp - b)
    (h3 : ∀ t ≥ 0, (1 + Kd) * iteratedDeriv 2 y t + (a 0 + Kp) * deriv y t + Ki * y t = Ki) :
    IsClosedLoopPwlTemperedSol 1 a Kp Ki Kd b (realSolTempered (causal y)) := by
  rw [isClosedLoopPwlTemperedSol_iff_dist]
  obtain ⟨C₀, m₀, hC₀⟩ := hy_poly 0 (Nat.zero_le 2)
  rw [toDistributionLM_realSolTempered
      (aestronglyMeasurable_causal hy.continuous.aestronglyMeasurable)
      ⟨max C₀ 0, m₀, polyBound_causal hC₀⟩]
  exact (isClosedLoopPwlDistSol_one_causal_iff hy).mpr ⟨h1, h2, h3⟩

/-- **Forward bridge to `ODE.IsDistributionalDampedSecondOrderSol`**:
for a `C²` causal solution of the `n = 1` closed-loop PID model with `1 + K_d ≠ 0` and
nonnegative post-initial slope jump, the shifted continuous trajectory `w(t) = (y(t) - y₀) η(t)`
(`y₀ = K_d / (1 + K_d)`) satisfies `ODE.IsDistributionalDampedSecondOrderSol` and recovers the
post-initial slope `y'(0⁺)`. -/
theorem isDistributionalDampedSecondOrderSol_of_closedLoop_one {a : EuclideanSpace ℝ (Fin 1)}
    {Kp Ki Kd b : ℝ} {y : ℝ → ℝ} (hy : ContDiff ℝ 2 y) (hkd : 1 + Kd ≠ 0)
    (hsol : IsClosedLoopPwlDistSol 1 a Kp Ki Kd b (realSolDist (causal y)))
    (hjump_nn : 0 ≤ (Kp - b - (a 0 + Kp) * (Kd / (1 + Kd))) / (1 + Kd)) :
    let y₀ : ℝ := Kd / (1 + Kd)
    let c : ℝ := (a 0 + Kp) / (1 + Kd)
    let jump : ℝ := (Kp - b - (a 0 + Kp) * y₀) / (1 + Kd)
    let w : ℝ → ℝ := causal (fun t ↦ y t - y₀)
    let g : ℝ → ℝ := causal (fun t ↦ Ki * (y t - 1) / (1 + Kd))
    ODE.IsDistributionalDampedSecondOrderSol c g (ENNReal.ofReal jump • Measure.dirac 0) w ∧
      deriv y 0 = jump := by
  intro y₀ c jump w g
  obtain ⟨h1, h2, h3⟩ := (isClosedLoopPwlDistSol_one_causal_iff hy).mp hsol
  have hy0 : y 0 = y₀ := eq_div_of_mul_eq (by simpa [mul_comm] using hkd)
    (by simpa [mul_comm] using h1)
  have hdy0 : deriv y 0 = jump := by
    dsimp only [jump, y₀] at *
    rw [hy0] at h2
    exact eq_div_of_mul_eq (by simpa [mul_comm] using hkd) (by linarith)
  have hw_cont : Continuous w := by
    rw [continuous_iff_continuousAt]
    intro t
    rcases lt_trichotomy t 0 with ht | rfl | ht
    · exact continuousAt_const.congr (Eventually.mono (Iio_mem_nhds ht) fun s hs ↦
        (causal_of_neg _ hs).symm)
    · rw [Metric.continuousAt_iff]
      intro ε hε
      obtain ⟨δ, hδ, hδy⟩ := Metric.continuousAt_iff.mp hy.continuous.continuousAt ε hε
      refine ⟨δ, hδ, fun s hs ↦ ?_⟩
      by_cases hs0 : 0 ≤ s
      · simp only [w, causal_of_nonneg _ hs0, causal_of_nonneg _ le_rfl, hy0, sub_self,
          Real.dist_eq, sub_zero]
        simpa [Real.dist_eq, hy0] using hδy hs
      · push Not at hs0
        simpa [w, causal_of_neg _ hs0, causal_of_nonneg _ le_rfl, hy0] using hε
    · exact ((hy.continuous.sub continuous_const).continuousAt.congr
        (Eventually.mono (Ioi_mem_nhds ht) fun s hs ↦ (causal_of_nonneg _ hs.le).symm))
  have hν_fin : IsFiniteMeasure (ENNReal.ofReal jump • Measure.dirac (0 : ℝ)) := ⟨by simp⟩
  refine ⟨⟨hw_cont.locallyIntegrable, locallyIntegrable_causal_of_continuousOn
    (((continuous_const.mul (hy.continuous.sub continuous_const)).div_const _).continuousOn),
    inferInstance, fun φ hφ hφ_cs ↦ ?_⟩, hdy0⟩
  have hdφ : ContDiff ℝ ∞ (deriv φ) := (contDiff_infty_iff_deriv.mp hφ).2
  have h1_int : Integrable (fun s : ℝ ↦ w s * (c * deriv φ s)) volume :=
    (hw_cont.mul (continuous_const.mul
      (hφ.continuous_deriv (by simp)))).integrable_of_hasCompactSupport
        (hφ_cs.deriv.comp_left (mul_zero c)).mul_left
  have h2_int : Integrable (fun s : ℝ ↦ w s * deriv (deriv φ) s) volume :=
    (hw_cont.mul (hdφ.continuous_deriv (by simp))).integrable_of_hasCompactSupport
      hφ_cs.deriv.deriv.mul_left
  have hw_c_eq : ∫ s : ℝ, w s * (c * deriv φ s - deriv (deriv φ) s) ∂volume =
      c * (∫ s in Ioi (0 : ℝ), (y s - y₀) * deriv φ s) -
        ∫ s in Ioi (0 : ℝ), (y s - y₀) * deriv (deriv φ) s := by
    rw [show (fun s : ℝ ↦ w s * (c * deriv φ s - deriv (deriv φ) s)) =
        fun s ↦ w s * (c * deriv φ s) - w s * deriv (deriv φ) s by ext s; ring,
      integral_sub h1_int h2_int,
      show (fun s : ℝ ↦ w s * (c * deriv φ s)) = fun s ↦ c * (w s * deriv φ s) by ext s; ring,
      integral_const_mul, integral_causal_mul_eq_Ioi (fun s ↦ y s - y₀),
      integral_causal_mul_eq_Ioi (fun s ↦ y s - y₀)]
  have hy1 : ContDiff ℝ 1 y := hy.of_le (by norm_num)
  have hdy1 : ContDiff ℝ 1 (deriv y) := (contDiff_succ_iff_deriv.mp hy).2.2
  have hibp1 := hibp_Ioi (hy1.sub contDiff_const) (fun _ ↦ deriv_sub_const y₀) hφ (fun _ ↦ rfl)
    hφ_cs
  have hibp2 := hibp_Ioi (hy1.sub contDiff_const) (fun _ ↦ deriv_sub_const y₀) hdφ (fun _ ↦ rfl)
    hφ_cs.deriv
  have hibp3 := hibp_Ioi hdy1 (fun _ ↦ rfl) hφ (fun _ ↦ rfl) hφ_cs
  have hdd : deriv (deriv y) = iteratedDeriv 2 y := by
    rw [iteratedDeriv_succ, iteratedDeriv_one]
  rw [hdd] at hibp3
  rw [sub_eq_zero.mpr hy0, zero_mul, neg_zero, zero_sub] at hibp1 hibp2
  have hode_int : ∫ s : ℝ, g s * φ s ∂volume =
      ∫ s in Ioi (0 : ℝ), (-iteratedDeriv 2 y s - c * deriv y s) * φ s := by
    rw [integral_causal_mul_eq_Ioi (fun t ↦ Ki * (y t - 1) / (1 + Kd))]
    refine setIntegral_congr_fun measurableSet_Ioi fun s hs ↦ ?_
    have hs3 := h3 s hs.le
    have h4 : Ki * (y s - 1) = -((1 + Kd) * iteratedDeriv 2 y s) - (a 0 + Kp) * deriv y s := by
      linarith
    rw [h4]
    dsimp only [c]
    field_simp [hkd]
  have hi_dd : IntegrableOn (fun s ↦ iteratedDeriv 2 y s * φ s) (Ioi 0) volume :=
    ((hy.continuous_iteratedDeriv 2 (by norm_num)).mul
      hφ.continuous).integrable_of_hasCompactSupport hφ_cs.mul_left |>.integrableOn
  have hi_d : IntegrableOn (fun s ↦ deriv y s * φ s) (Ioi 0) volume :=
    ((hy.continuous_deriv (by norm_num)).mul hφ.continuous).integrable_of_hasCompactSupport
      hφ_cs.mul_left |>.integrableOn
  have hsplit_ode : ∫ s in Ioi (0 : ℝ), (-iteratedDeriv 2 y s - c * deriv y s) * φ s =
      -(∫ s in Ioi (0 : ℝ), iteratedDeriv 2 y s * φ s) -
        c * ∫ s in Ioi (0 : ℝ), deriv y s * φ s := by
    have hfun : (fun s ↦ (-iteratedDeriv 2 y s - c * deriv y s) * φ s) =
        (-fun s ↦ iteratedDeriv 2 y s * φ s) - (fun s ↦ c * (deriv y s * φ s)) := by
      ext s; simp only [Pi.sub_apply, Pi.neg_apply]; ring
    rw [hfun]
    refine (integral_sub hi_dd.neg (hi_d.const_mul c)).trans ?_
    simp only [Pi.neg_apply, integral_neg, integral_const_mul]
  have hν_int : ∫ s : ℝ, φ s ∂(ENNReal.ofReal jump • Measure.dirac (0 : ℝ)) = jump * φ 0 := by
    rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hjump_nn, smul_eq_mul]
  rw [hw_c_eq, hibp1, hibp2, hibp3, hode_int, hsplit_ode, hν_int, hdy0]
  ring

/-- **Reverse bridge from `ODE.IsDistributionalDampedSecondOrderSol`**:
for `K_d = 0` and `0 ≤ K_p - b`, any locally integrable causal solution of the damped second-order
jump equation satisfies `IsClosedLoopPwlDistSol 1 a Kp Ki 0 b (realSolDist (causal y))`. -/
theorem closedLoopPwlDistSol_one_of_isDistributionalDampedSecondOrderSol
    {a : EuclideanSpace ℝ (Fin 1)} {Kp Ki b : ℝ} {y : ℝ → ℝ} (hpb : 0 ≤ Kp - b)
    (hsol : ODE.IsDistributionalDampedSecondOrderSol (a 0 + Kp)
      (causal (fun t ↦ Ki * (y t - 1))) (ENNReal.ofReal (Kp - b) • Measure.dirac 0)
      (causal y)) :
    IsClosedLoopPwlDistSol 1 a Kp Ki 0 b (realSolDist (causal y)) := by
  rw [isClosedLoopPwlDistSol_one_iff]
  ext φ
  have hy_loc : LocallyIntegrable (causal y) volume := hsol.locallyIntegrable_sol
  have h1_loc : LocallyIntegrable (causal fun _ : ℝ ↦ (1 : ℝ)) volume :=
    locallyIntegrable_causal_of_continuousOn continuousOn_const
  have hint_eq := hsol.integral_eq φ.contDiff φ.hasCompactSupport
  rw [integral_smul_measure, integral_dirac, ENNReal.toReal_ofReal hpb, smul_eq_mul] at hint_eq
  have hφ' : ContDiff ℝ ∞ (deriv (φ : ℝ → ℝ)) := (contDiff_infty_iff_deriv.mp φ.contDiff).2
  have h_d1 : ∂_{(1 : ℝ)} (realSolDist (causal y)) φ =
      ((-∫ s : ℝ, causal y s * deriv (φ : ℝ → ℝ) s : ℝ) : ℂ) := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm
      (causal_mul_integrable hy_loc (φ.contDiff.continuous_deriv (by simp))
        φ.hasCompactSupport.deriv)
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [Distribution.lineDerivOp_apply_apply, realSolDist_apply hy_loc, Complex.ofReal_neg,
      ← hcomm, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by
      dsimp only
      rw [FunLike.coe_neg, Pi.neg_apply, TestFunction.lineDerivOp_one_apply_eq_deriv]
      push_cast; ring)
  have h_d2 : (LineDeriv.lineDerivOp (1 : ℝ))^[2] (realSolDist (causal y)) φ =
      ((∫ s : ℝ, causal y s * deriv (deriv (φ : ℝ → ℝ)) s : ℝ) : ℂ) := by
    have hcomm := Complex.ofRealCLM.integral_comp_comm
      (causal_mul_integrable hy_loc (hφ'.continuous_deriv (by simp))
        φ.hasCompactSupport.deriv.deriv)
    simp only [Complex.ofRealCLM_apply] at hcomm
    rw [Function.iterate_succ_apply', Function.iterate_one, Distribution.lineDerivOp_apply_apply,
      Distribution.lineDerivOp_apply_apply, realSolDist_apply hy_loc, ← hcomm]
    have h1 : ((-(∂_{(1 : ℝ)} φ) : 𝓓((⊤ : Opens ℝ), ℝ)) : ℝ → ℝ) =
        -deriv (φ : ℝ → ℝ) := by
      ext x; rw [Pi.neg_apply, FunLike.coe_neg, Pi.neg_apply,
        TestFunction.lineDerivOp_one_apply_eq_deriv]
    exact integral_congr_ae (Eventually.of_forall fun s ↦ by
      have hcoe : (-(∂_{(1 : ℝ)} (-(∂_{(1 : ℝ)} φ))) : 𝓓((⊤ : Opens ℝ), ℝ)) s =
          deriv (deriv (φ : ℝ → ℝ)) s := by
        rw [FunLike.coe_neg, Pi.neg_apply, TestFunction.lineDerivOp_one_apply_eq_deriv, h1,
          show deriv (-deriv (φ : ℝ → ℝ)) s = -deriv (deriv (φ : ℝ → ℝ)) s from
            (hφ'.differentiable (by simp) s).hasDerivAt.neg.deriv,
          neg_neg]
      dsimp only; rw [hcoe]; push_cast; ring)
  have hi1 : Integrable (fun s : ℝ ↦ causal y s * ((a 0 + Kp) * deriv (φ : ℝ → ℝ) s)) volume :=
    causal_mul_integrable hy_loc
      (continuous_const.mul (φ.contDiff.continuous_deriv (by simp)))
      (φ.hasCompactSupport.deriv.comp_left (mul_zero (a 0 + Kp)))
  have hi2 := causal_mul_integrable hy_loc (hφ'.continuous_deriv (by simp))
    φ.hasCompactSupport.deriv.deriv
  have hiy := causal_mul_integrable hy_loc φ.contDiff.continuous φ.hasCompactSupport
  have hi1' := causal_mul_integrable h1_loc φ.contDiff.continuous φ.hasCompactSupport
  have h_split_lhs : ∫ s : ℝ, causal y s *
      ((a 0 + Kp) * deriv (φ : ℝ → ℝ) s - deriv (deriv (φ : ℝ → ℝ)) s) =
      (a 0 + Kp) * (∫ s : ℝ, causal y s * deriv (φ : ℝ → ℝ) s) -
        ∫ s : ℝ, causal y s * deriv (deriv (φ : ℝ → ℝ)) s := by
    rw [show (fun s : ℝ ↦ causal y s * ((a 0 + Kp) * deriv (φ : ℝ → ℝ) s -
          deriv (deriv (φ : ℝ → ℝ)) s)) =
        fun s ↦ causal y s * ((a 0 + Kp) * deriv (φ : ℝ → ℝ) s) -
          causal y s * deriv (deriv (φ : ℝ → ℝ)) s by ext s; ring,
      integral_sub hi1 hi2,
      show (fun s : ℝ ↦ causal y s * ((a 0 + Kp) * deriv (φ : ℝ → ℝ) s)) =
        fun s ↦ (a 0 + Kp) * (causal y s * deriv (φ : ℝ → ℝ) s) by ext s; ring,
      integral_const_mul]
  have h_split_g : ∫ s : ℝ, causal (fun t ↦ Ki * (y t - 1)) s * (φ : ℝ → ℝ) s =
      Ki * (∫ s : ℝ, causal y s * (φ : ℝ → ℝ) s) -
        Ki * (∫ s : ℝ, causal (fun _ ↦ (1 : ℝ)) s * (φ : ℝ → ℝ) s) := by
    rw [show (fun s : ℝ ↦ causal (fun t ↦ Ki * (y t - 1)) s * (φ : ℝ → ℝ) s) =
        fun s ↦ Ki * (causal y s * (φ : ℝ → ℝ) s) -
          Ki * (causal (fun _ ↦ (1 : ℝ)) s * (φ : ℝ → ℝ) s) by
        ext s; by_cases hs : 0 ≤ s <;> simp [causal, hs]; ring,
      integral_sub (hiy.const_mul Ki) (hi1'.const_mul Ki), integral_const_mul, integral_const_mul]
  rw [h_split_lhs, h_split_g] at hint_eq
  simp only [add_apply, smul_apply, smul_eq_mul,
    realDistDiracDeriv_apply, pow_zero, pow_one, iteratedDeriv_zero, Complex.ofReal_zero,
    zero_mul, add_zero, one_mul]
  rw [h_d1, h_d2, realSolDist_apply_ofReal hy_loc φ,
    show realDistHeaviside φ = ((∫ s : ℝ, causal (fun _ ↦ (1 : ℝ)) s * (φ : ℝ → ℝ) s : ℝ) : ℂ)
      by rw [realDistHeaviside_eq_realSolDist, realSolDist_apply_ofReal h1_loc φ],
    Complex.ofReal_neg]
  have hcast := congrArg (fun x : ℝ ↦ (x : ℂ)) hint_eq
  push_cast at hcast
  linear_combination -hcast

/-! #### Concrete Closed-Loop Example 1 Witness (`ms.tex`, lines 895–998) -/

/-- Exact closed-loop unit-step response from Example 1 (`a₀ = 2, K_p = 2.4, K_i = 4.0,
K_d = 0.25, b = 0`):
`y(t) = 1 - (4/5) e^{-44t/25} cos(8t/25) - (3/5) e^{-44t/25} sin(8t/25)`. -/
def example1Response (t : ℝ) : ℝ :=
  1 - (4 / 5 : ℝ) * Real.exp (-(44 / 25 : ℝ) * t) * Real.cos ((8 / 25 : ℝ) * t) -
    (3 / 5 : ℝ) * Real.exp (-(44 / 25 : ℝ) * t) * Real.sin ((8 / 25 : ℝ) * t)

private lemma example1Response_contDiff : ContDiff ℝ 2 example1Response := by
  have h1 : ContDiff ℝ 2 (fun t : ℝ ↦ Real.exp (-(44 / 25 : ℝ) * t)) :=
    Real.contDiff_exp.comp (contDiff_const.mul contDiff_id)
  have h2 : ContDiff ℝ 2 (fun t : ℝ ↦ Real.cos ((8 / 25 : ℝ) * t)) :=
    Real.contDiff_cos.comp (contDiff_const.mul contDiff_id)
  have h3 : ContDiff ℝ 2 (fun t : ℝ ↦ Real.sin ((8 / 25 : ℝ) * t)) :=
    Real.contDiff_sin.comp (contDiff_const.mul contDiff_id)
  exact (contDiff_const.sub ((contDiff_const.mul h1).mul h2)).sub ((contDiff_const.mul h1).mul h3)

private lemma example1Response_deriv (t : ℝ) :
    deriv example1Response t =
      (152 / 125 : ℝ) * Real.exp (-(44 / 25 : ℝ) * t) * Real.cos ((8 / 25 : ℝ) * t) +
        (164 / 125 : ℝ) * Real.exp (-(44 / 25 : ℝ) * t) * Real.sin ((8 / 25 : ℝ) * t) := by
  have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-(44 / 25 : ℝ) * x))
      (-(44 / 25 : ℝ) * Real.exp (-(44 / 25 : ℝ) * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-(44 / 25 : ℝ))).exp
  have hc : HasDerivAt (fun x : ℝ ↦ Real.cos ((8 / 25 : ℝ) * x))
      (-Real.sin ((8 / 25 : ℝ) * t) * (8 / 25 : ℝ)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (8 / 25 : ℝ)).cos
  have hs : HasDerivAt (fun x : ℝ ↦ Real.sin ((8 / 25 : ℝ) * x))
      (Real.cos ((8 / 25 : ℝ) * t) * (8 / 25 : ℝ)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (8 / 25 : ℝ)).sin
  have htot : HasDerivAt example1Response
      ((0 - (4 / 5 * (-(44 / 25) * Real.exp (-(44 / 25) * t)) * Real.cos (8 / 25 * t) +
        4 / 5 * Real.exp (-(44 / 25) * t) * (-Real.sin (8 / 25 * t) * (8 / 25)))) -
        (3 / 5 * (-(44 / 25) * Real.exp (-(44 / 25) * t)) * Real.sin (8 / 25 * t) +
          3 / 5 * Real.exp (-(44 / 25) * t) * (Real.cos (8 / 25 * t) * (8 / 25)))) t :=
    ((hasDerivAt_const t (1 : ℝ)).sub ((he.const_mul (4 / 5 : ℝ)).mul hc)).sub
      ((he.const_mul (3 / 5 : ℝ)).mul hs)
  rw [htot.deriv]; ring

private lemma example1Response_iteratedDeriv_two (t : ℝ) :
    iteratedDeriv 2 example1Response t =
      -(5376 / 3125 : ℝ) * Real.exp (-(44 / 25 : ℝ) * t) * Real.cos ((8 / 25 : ℝ) * t) -
        (8432 / 3125 : ℝ) * Real.exp (-(44 / 25 : ℝ) * t) * Real.sin ((8 / 25 : ℝ) * t) := by
  rw [iteratedDeriv_succ, iteratedDeriv_one]
  have hfun : deriv example1Response = fun x : ℝ ↦
      (152 / 125 : ℝ) * Real.exp (-(44 / 25 : ℝ) * x) * Real.cos ((8 / 25 : ℝ) * x) +
        (164 / 125 : ℝ) * Real.exp (-(44 / 25 : ℝ) * x) * Real.sin ((8 / 25 : ℝ) * x) :=
    funext example1Response_deriv
  rw [hfun]
  have he : HasDerivAt (fun x : ℝ ↦ Real.exp (-(44 / 25 : ℝ) * x))
      (-(44 / 25 : ℝ) * Real.exp (-(44 / 25 : ℝ) * t)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (-(44 / 25 : ℝ))).exp
  have hc : HasDerivAt (fun x : ℝ ↦ Real.cos ((8 / 25 : ℝ) * x))
      (-Real.sin ((8 / 25 : ℝ) * t) * (8 / 25 : ℝ)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (8 / 25 : ℝ)).cos
  have hs : HasDerivAt (fun x : ℝ ↦ Real.sin ((8 / 25 : ℝ) * x))
      (Real.cos ((8 / 25 : ℝ) * t) * (8 / 25 : ℝ)) t := by
    simpa [mul_comm] using ((hasDerivAt_id' t).const_mul (8 / 25 : ℝ)).sin
  have htot : HasDerivAt (fun x : ℝ ↦
      (152 / 125 : ℝ) * Real.exp (-(44 / 25 : ℝ) * x) * Real.cos ((8 / 25 : ℝ) * x) +
        (164 / 125 : ℝ) * Real.exp (-(44 / 25 : ℝ) * x) * Real.sin ((8 / 25 : ℝ) * x))
      (152 / 125 * (-(44 / 25) * Real.exp (-(44 / 25) * t)) * Real.cos (8 / 25 * t) +
        152 / 125 * Real.exp (-(44 / 25) * t) * (-Real.sin (8 / 25 * t) * (8 / 25)) +
        (164 / 125 * (-(44 / 25) * Real.exp (-(44 / 25) * t)) * Real.sin (8 / 25 * t) +
          164 / 125 * Real.exp (-(44 / 25) * t) * (Real.cos (8 / 25 * t) * (8 / 25)))) t :=
    ((he.const_mul (152 / 125 : ℝ)).mul hc).add ((he.const_mul (164 / 125 : ℝ)).mul hs)
  rw [htot.deriv]; ring

private lemma abs_exp_cos_le {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    |c * Real.exp (-(44 / 25 : ℝ) * t) * Real.cos ((8 / 25 : ℝ) * t)| ≤ c := by
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hc]
  calc c * Real.exp (-(44 / 25 : ℝ) * t) * |Real.cos ((8 / 25 : ℝ) * t)|
      ≤ c * 1 * 1 := by
        gcongr
        · exact Real.exp_le_one_iff.mpr (by linarith)
        · exact Real.abs_cos_le_one _
    _ = c := by ring

private lemma abs_exp_sin_le {c : ℝ} (hc : 0 ≤ c) {t : ℝ} (ht : 0 ≤ t) :
    |c * Real.exp (-(44 / 25 : ℝ) * t) * Real.sin ((8 / 25 : ℝ) * t)| ≤ c := by
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hc]
  calc c * Real.exp (-(44 / 25 : ℝ) * t) * |Real.sin ((8 / 25 : ℝ) * t)|
      ≤ c * 1 * 1 := by
        gcongr
        · exact Real.exp_le_one_iff.mpr (by linarith)
        · exact Real.abs_sin_le_one _
    _ = c := by ring

private lemma example1Response_poly : ∀ j ≤ 2, ∃ C : ℝ, ∃ m : ℕ,
    ∀ t ≥ 0, |iteratedDeriv j example1Response t| ≤ C * (1 + |t|) ^ m := by
  intro j hj
  interval_cases j
  · refine ⟨3, 0, fun t ht ↦ ?_⟩
    simp only [iteratedDeriv_zero, pow_zero, mul_one, example1Response]
    linarith [abs_exp_cos_le (by norm_num : (0 : ℝ) ≤ 4 / 5) ht,
      abs_exp_sin_le (by norm_num : (0 : ℝ) ≤ 3 / 5) ht,
      abs_sub (1 - (4 / 5 : ℝ) * Real.exp (-(44 / 25 : ℝ) * t) * Real.cos ((8 / 25 : ℝ) * t))
        ((3 / 5 : ℝ) * Real.exp (-(44 / 25 : ℝ) * t) * Real.sin ((8 / 25 : ℝ) * t)),
      abs_sub (1 : ℝ) ((4 / 5 : ℝ) * Real.exp (-(44 / 25 : ℝ) * t) * Real.cos ((8 / 25 : ℝ) * t)),
      show |(1 : ℝ)| = 1 by norm_num]
  · refine ⟨3, 0, fun t ht ↦ ?_⟩
    simp only [iteratedDeriv_one, pow_zero, mul_one, example1Response_deriv]
    linarith [abs_exp_cos_le (by norm_num : (0 : ℝ) ≤ 152 / 125) ht,
      abs_exp_sin_le (by norm_num : (0 : ℝ) ≤ 164 / 125) ht,
      abs_add_le
        ((152 / 125 : ℝ) * Real.exp (-(44 / 25 : ℝ) * t) * Real.cos ((8 / 25 : ℝ) * t))
        ((164 / 125 : ℝ) * Real.exp (-(44 / 25 : ℝ) * t) * Real.sin ((8 / 25 : ℝ) * t))]
  · refine ⟨5, 0, fun t ht ↦ ?_⟩
    simp only [pow_zero, mul_one, example1Response_iteratedDeriv_two]
    have h1 : |-(5376 / 3125 : ℝ) * Real.exp (-(44 / 25 : ℝ) * t) *
        Real.cos ((8 / 25 : ℝ) * t)| ≤ 5376 / 3125 := by
      rw [show -(5376 / 3125 : ℝ) * Real.exp (-(44 / 25 : ℝ) * t) * Real.cos ((8 / 25 : ℝ) * t) =
          -((5376 / 3125 : ℝ) * Real.exp (-(44 / 25 : ℝ) * t) * Real.cos ((8 / 25 : ℝ) * t)) by
        ring, abs_neg]
      exact abs_exp_cos_le (by norm_num) ht
    linarith [h1, abs_exp_sin_le (by norm_num : (0 : ℝ) ≤ 8432 / 3125) ht,
      abs_sub (-(5376 / 3125 : ℝ) * Real.exp (-(44 / 25 : ℝ) * t) * Real.cos ((8 / 25 : ℝ) * t))
        ((8432 / 3125 : ℝ) * Real.exp (-(44 / 25 : ℝ) * t) * Real.sin ((8 / 25 : ℝ) * t))]

/-- Non-vacuity witness: the Example 1 closed-loop response `example1Response * η` solves the
tempered distributional ODE `1.25 D² Y + 4.4 D Y + 4 Y = 2.4 δ + 4 η + 0.25 δ'` in `𝓢'(ℝ, ℂ)`. -/
theorem example1_isClosedLoopPwlTemperedSol :
    IsClosedLoopPwlTemperedSol 1 (EuclideanSpace.single (0 : Fin 1) (2 : ℝ))
      (12 / 5) 4 (1 / 4) 0 (realSolTempered (causal example1Response)) := by
  have ha0 : (EuclideanSpace.single (0 : Fin 1) (2 : ℝ)) 0 = 2 := by simp
  refine isClosedLoopPwlTemperedSol_one_causal example1Response_contDiff example1Response_poly
    ?_ ?_ ?_
  · simp [example1Response]; norm_num
  · rw [ha0, example1Response_deriv]; simp [example1Response]; norm_num
  · intro t _; rw [ha0, example1Response_iteratedDeriv_two, example1Response_deriv]
    dsimp only [example1Response]; ring

/-- Classical-distribution and `ODE.IsDistributionalDampedSecondOrderSol` witness for Example 1,
recovering the exact post-initial jump `y(0⁺) = 0.2` and slope `y'(0⁺) = 1.216`. -/
theorem example1_isDistributionalDampedSecondOrderSol :
    IsClosedLoopPwlDistSol 1 (EuclideanSpace.single (0 : Fin 1) (2 : ℝ))
      (12 / 5) 4 (1 / 4) 0 (realSolDist (causal example1Response)) ∧
    ODE.IsDistributionalDampedSecondOrderSol (88 / 25)
      (causal (fun t ↦ 16 / 5 * (example1Response t - 1)))
      (ENNReal.ofReal (152 / 125) • Measure.dirac 0)
      (causal (fun t ↦ example1Response t - 1 / 5)) ∧
    example1Response 0 = 1 / 5 ∧ deriv example1Response 0 = 152 / 125 := by
  have hdist : IsClosedLoopPwlDistSol 1 (EuclideanSpace.single (0 : Fin 1) (2 : ℝ))
      (12 / 5) 4 (1 / 4) 0 (realSolDist (causal example1Response)) := by
    have ht := (isClosedLoopPwlTemperedSol_iff_dist 1 (EuclideanSpace.single (0 : Fin 1) (2 : ℝ))
      (12 / 5) 4 (1 / 4) 0 (realSolTempered (causal example1Response))).mp
      example1_isClosedLoopPwlTemperedSol
    obtain ⟨C₀, m₀, hC₀⟩ := example1Response_poly 0 (Nat.zero_le 2)
    rwa [toDistributionLM_realSolTempered
      (aestronglyMeasurable_causal example1Response_contDiff.continuous.aestronglyMeasurable)
      ⟨max C₀ 0, m₀, polyBound_causal (by simpa using hC₀)⟩] at ht
  have hbridge := isDistributionalDampedSecondOrderSol_of_closedLoop_one
    example1Response_contDiff (by norm_num) hdist (by simp; norm_num)
  dsimp only at hbridge
  have ha0 : (EuclideanSpace.single (0 : Fin 1) (2 : ℝ)) 0 = 2 := by simp
  rw [ha0] at hbridge
  have hnorm_num : (2 + 12 / 5) / (1 + (1 / 4 : ℝ)) = 88 / 25 ∧
      (1 / 4 : ℝ) / (1 + 1 / 4) = 1 / 5 ∧
      (12 / 5 - 0 - (2 + 12 / 5) * (1 / 4 / (1 + 1 / 4))) / (1 + 1 / 4 : ℝ) = 152 / 125 := by
    norm_num
  have hg_eq : causal (fun t ↦ 4 * (example1Response t - 1) / (1 + (1 / 4 : ℝ))) =
      causal (fun t ↦ 16 / 5 * (example1Response t - 1)) := by
    ext t; by_cases ht : 0 ≤ t <;> simp [causal, ht]; ring
  rw [hnorm_num.1, hnorm_num.2.2, hnorm_num.2.1, hg_eq] at hbridge
  exact ⟨hdist, hbridge.1, by simp [example1Response]; norm_num,
    by rw [example1Response_deriv]; simp⟩

end DistributionalPID

end Papers.arxiv_2501_00820

end
