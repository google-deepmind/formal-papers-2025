module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aristotelis Epanomeritakis, Davide Viviano,
   "Learning What to Learn: Experimental Design when Combining Experimental with Observational
   Evidence", arXiv:2510.23434 (v6), https://arxiv.org/abs/2510.23434v6. Public domain dedication
   under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without
   warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications:
   formalized in Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2510_23434.GaussianAudience
public import Papers.arxiv_2510_23434.LinearRegret
public import Papers.arxiv_2510_23434.Setup

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Multivariate
import TauCeti.Probability.Moments.Covariance

/-!
# Optimization Routines, Two-Parameter Shrinkage Trichotomy, Kenya GE Application, and Witnesses

Formalizes the two-parameter analytical example and optimal shrinkage trichotomy, sample-size
allocation and convex epigraph reformulations for linear and profiled audience regret, the stylized
Kenya general-equilibrium cash-transfer schooling model, and explicit multi-parameter joint
intended-domain non-vacuity witnesses (`arXiv:2510.23434v6`):

- **Two-parameter model**: `twoParamAlpha`, `twoParamBeta`, `twoParamVarOptWeight`,
  `twoParamAlphaStar`, `twoParamBetaStar`, `twoParamProportionalRegret`, `twoParamOptWeight`,
  `twoParamOptExperiment`, `twoParam_optimal_weight_trichotomy`, and `mseProportionalRegret` bridge.
- **Optimization routines**: `weightedRectUncertaintySet`, `optimalSampleSize`,
  `optimalSampleSize_budget_eq`, `variance_ge_optimalSampleSizeVar`, `linearRegret_epigraph_iff`,
  `profiledScalarizedRisk`, `profiledOracleRisk`, `profiledGrid_epigraph_iff`, and
  `sInf_profiledGridEpigraph_eq`.
- **Kenya GE model & witnesses**: `kenyaSchoolUtility`, `kenyaEnrollmentProb_eq`, `kenyaGEStimand`,
  `kenyaGEStimand_hasFDerivAt`, `kenyaGEStimand_gradient_eq`, `intendedDomain_joint_nonvacuity`,
  and `twoParam_trichotomy_benchmarks`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Matrix Set Filter
open scoped RealInnerProductSpace ENNReal Topology

namespace Papers.arxiv_2510_23434

/-! ### Two-parameter model and optimal shrinkage trichotomy -/

section TwoParameterModel

private lemma fin2_other_ne (j : Fin 2) : 1 - j ≠ j := by fin_cases j <;> decide
private lemma fin2_univ_sdiff (j : Fin 2) : (Finset.univ : Finset (Fin 2)) \ {j} = {1 - j} := by
  fin_cases j <;> decide
private lemma fin2_sum_eq (f : Fin 2 → ℝ) (j : Fin 2) : (∑ k : Fin 2, f k) = f j + f (1 - j) := by
  fin_cases j <;> simp [Fin.sum_univ_two, add_comm]

/-- Variance component `\alpha(j, W_j) = \omega_{-j}^2 \sigma_{-j}^2 + \omega_j^2 ((1 - W_j)^2
v_j^2 + W_j^2 \sigma_j^2)` in the two-parameter model for experiment `j \in \{0, 1\}`. -/
noncomputable def twoParamAlpha (ω σ v : Fin 2 → ℝ) (j : Fin 2) (w : ℝ) : ℝ :=
  ω (1 - j) ^ 2 * σ (1 - j) ^ 2 + ω j ^ 2 * ((1 - w) ^ 2 * v j ^ 2 + w ^ 2 * σ j ^ 2)
lemma twoParamAlpha_nonneg (ω σ v : Fin 2 → ℝ) (j : Fin 2) (w : ℝ) :
    0 ≤ twoParamAlpha ω σ v j w := by unfold twoParamAlpha; positivity
@[fun_prop] lemma continuous_twoParamAlpha (ω σ v : Fin 2 → ℝ) (j : Fin 2) :
    Continuous (twoParamAlpha ω σ v j) := by unfold twoParamAlpha; fun_prop
/-- Bias sensitivity component `\beta(j, W_j) = (|\omega_{-j}| + W_j |\omega_j|)^2` under
`\ell_\infty` uncertainty in the two-parameter model. -/
def twoParamBeta (ω : Fin 2 → ℝ) (j : Fin 2) (w : ℝ) : ℝ := (|ω (1 - j)| + w * |ω j|) ^ 2
@[fun_prop] lemma continuous_twoParamBeta (ω : Fin 2 → ℝ) (j : Fin 2) :
    Continuous (twoParamBeta ω j) := by unfold twoParamBeta; fun_prop
/-- Variance-minimizing observational weight `W_j^{\mathrm{var}} = v_j^2 / (\sigma_j^2 + v_j^2)`
for experiment `j` in the two-parameter model. -/
noncomputable def twoParamVarOptWeight (σ v : Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  v j ^ 2 / (σ j ^ 2 + v j ^ 2)
lemma twoParamVarOptWeight_pos {σ v : Fin 2 → ℝ} {j : Fin 2} (hσ : 0 < σ j) (hv : 0 < v j) :
    0 < twoParamVarOptWeight σ v j := by unfold twoParamVarOptWeight; positivity
lemma twoParamVarOptWeight_lt_one {σ v : Fin 2 → ℝ} {j : Fin 2} (hσ : 0 < σ j) (hv : 0 < v j) :
    twoParamVarOptWeight σ v j < 1 := by
  unfold twoParamVarOptWeight; rw [div_lt_one (by positivity)]; linarith [sq_pos_of_pos hσ]
lemma twoParamVarOptWeight_mem_Icc {σ v : Fin 2 → ℝ} {j : Fin 2} (hσ : 0 < σ j) (hv : 0 < v j) :
    twoParamVarOptWeight σ v j ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨(twoParamVarOptWeight_pos hσ hv).le, (twoParamVarOptWeight_lt_one hσ hv).le⟩
lemma twoParamAlpha_eq_varOpt_add (ω : Fin 2 → ℝ) {σ v : Fin 2 → ℝ} {j : Fin 2}
    (hden : σ j ^ 2 + v j ^ 2 ≠ 0) (w : ℝ) :
    twoParamAlpha ω σ v j w = twoParamAlpha ω σ v j (twoParamVarOptWeight σ v j) +
      ω j ^ 2 * (σ j ^ 2 + v j ^ 2) * (w - twoParamVarOptWeight σ v j) ^ 2 := by
  unfold twoParamAlpha twoParamVarOptWeight; field_simp; ring
lemma twoParamAlpha_at_varOpt (ω : Fin 2 → ℝ) {σ v : Fin 2 → ℝ} {j : Fin 2}
    (hden : σ j ^ 2 + v j ^ 2 ≠ 0) : twoParamAlpha ω σ v j (twoParamVarOptWeight σ v j) =
      ω (1 - j) ^ 2 * σ (1 - j) ^ 2 + ω j ^ 2 * σ j ^ 2 * (v j ^ 2 / (σ j ^ 2 + v j ^ 2)) := by
  unfold twoParamAlpha twoParamVarOptWeight; field_simp; ring
private lemma twoParamAlpha_lt_iff {ω σ v : Fin 2 → ℝ} {j : Fin 2}
    (hω : ω j ≠ 0) (hσ : 0 < σ j) (hv : 0 < v j) (w₁ w₂ : ℝ) :
    twoParamAlpha ω σ v j w₁ < twoParamAlpha ω σ v j w₂ ↔
      (w₁ - twoParamVarOptWeight σ v j) ^ 2 < (w₂ - twoParamVarOptWeight σ v j) ^ 2 := by
  have hden : σ j ^ 2 + v j ^ 2 ≠ 0 := by positivity
  rw [twoParamAlpha_eq_varOpt_add ω hden w₁, twoParamAlpha_eq_varOpt_add ω hden w₂]
  have hc : 0 < ω j ^ 2 * (σ j ^ 2 + v j ^ 2) := mul_pos (sq_pos_iff.mpr hω) (by positivity)
  constructor <;> intro h <;> nlinarith
lemma twoParamAlpha_strictAntiOn {ω σ v : Fin 2 → ℝ} {j : Fin 2} (hω : ω j ≠ 0) (hσ : 0 < σ j)
    (hv : 0 < v j) : StrictAntiOn (twoParamAlpha ω σ v j) (Set.Iic (twoParamVarOptWeight σ v j)) :=
  fun w₁ hw₁ w₂ hw₂ _ ↦ (twoParamAlpha_lt_iff hω hσ hv w₂ w₁).2
    (by nlinarith [show w₁ ≤ twoParamVarOptWeight σ v j from hw₁,
      show w₂ ≤ twoParamVarOptWeight σ v j from hw₂])
lemma twoParamAlpha_strictMonoOn {ω σ v : Fin 2 → ℝ} {j : Fin 2} (hω : ω j ≠ 0) (hσ : 0 < σ j)
    (hv : 0 < v j) : StrictMonoOn (twoParamAlpha ω σ v j) (Set.Ici (twoParamVarOptWeight σ v j)) :=
  fun w₁ hw₁ w₂ _ _ ↦ (twoParamAlpha_lt_iff hω hσ hv w₁ w₂).2 (by nlinarith [sub_nonneg.2 hw₁])
lemma twoParamBeta_strictMonoOn {ω : Fin 2 → ℝ} {j : Fin 2} (hω : ω j ≠ 0) :
    StrictMonoOn (twoParamBeta ω j) (Set.Ici 0) := fun w₁ hw₁ w₂ _ hlt ↦ by
  unfold twoParamBeta; have hpos : 0 < |ω j| := abs_pos.2 hω
  exact pow_lt_pow_left₀ (by nlinarith [mul_pos (sub_pos.2 hlt) hpos])
    (add_nonneg (abs_nonneg _) (mul_nonneg hw₁ hpos.le)) (by norm_num)

private lemma twoParam_sInf_Icc_eq_min {f : Fin 2 → ℝ → ℝ} {lo : Fin 2 → ℝ}
    (hlo : ∀ j : Fin 2, ∀ w ∈ Set.Icc (0 : ℝ) 1, lo j ≤ f j w)
    (hmem : ∀ j : Fin 2, ∃ w ∈ Set.Icc (0 : ℝ) 1, f j w = lo j) :
    sInf { r : ℝ | ∃ j : Fin 2, ∃ w ∈ Set.Icc (0 : ℝ) 1, r = f j w } = min (lo 0) (lo 1) := by
  have hle : ∀ j : Fin 2, ∀ w ∈ Set.Icc (0 : ℝ) 1, min (lo 0) (lo 1) ≤ f j w := fun j w hw ↦
    (by fin_cases j <;> [exact min_le_left _ _; exact min_le_right _ _] :
      min (lo 0) (lo 1) ≤ lo j).trans (hlo j w hw)
  have hbdd : BddBelow { r : ℝ | ∃ j : Fin 2, ∃ w ∈ Set.Icc (0 : ℝ) 1, r = f j w } :=
    ⟨min (lo 0) (lo 1), fun _ ⟨j, w, hw, h⟩ ↦ h ▸ hle j w hw⟩
  obtain ⟨w₀, hw₀, h0⟩ := hmem 0; obtain ⟨w₁, hw₁, h1⟩ := hmem 1
  exact le_antisymm
    (le_min (csInf_le hbdd ⟨0, w₀, hw₀, h0.symm⟩) (csInf_le hbdd ⟨1, w₁, hw₁, h1.symm⟩))
    (le_csInf ⟨_, 0, 0, ⟨le_rfl, zero_le_one⟩, rfl⟩ fun _ ⟨j, w, hw, h⟩ ↦ h ▸ hle j w hw)

/-- Oracle minimum variance `\alpha^\star = \min_{j \in \{0, 1\}} (\omega_{-j}^2 \sigma_{-j}^2 +
\omega_j^2 \sigma_j^2 v_j^2 / (\sigma_j^2 + v_j^2))` in the two-parameter model. -/
noncomputable def twoParamAlphaStar (ω σ v : Fin 2 → ℝ) : ℝ := min
  (twoParamAlpha ω σ v 0 (twoParamVarOptWeight σ v 0))
  (twoParamAlpha ω σ v 1 (twoParamVarOptWeight σ v 1))
lemma twoParamAlphaStar_pos {ω σ v : Fin 2 → ℝ} (hω : ∀ k, ω k ≠ 0) (hσ : ∀ k, 0 < σ k)
    (hv : ∀ k, 0 < v k) : 0 < twoParamAlphaStar ω σ v := by
  have hterm : ∀ j : Fin 2, 0 < twoParamAlpha ω σ v j (twoParamVarOptWeight σ v j) := fun j ↦ by
    rw [twoParamAlpha_at_varOpt ω (add_pos (sq_pos_of_pos (hσ j)) (sq_pos_of_pos (hv j))).ne']
    have h1 := mul_pos (sq_pos_iff.mpr (hω (1 - j))) (sq_pos_of_pos (hσ (1 - j)))
    have h2 : 0 ≤ ω j ^ 2 * σ j ^ 2 * (v j ^ 2 / (σ j ^ 2 + v j ^ 2)) := by positivity
    linarith
  exact lt_min (hterm 0) (hterm 1)
lemma twoParamAlphaStar_le (ω : Fin 2 → ℝ) {σ v : Fin 2 → ℝ} (hden : ∀ k, σ k ^ 2 + v k ^ 2 ≠ 0)
    (j : Fin 2) (w : ℝ) : twoParamAlphaStar ω σ v ≤ twoParamAlpha ω σ v j w :=
  ((by fin_cases j <;> [exact min_le_left _ _; exact min_le_right _ _] :
    twoParamAlphaStar ω σ v ≤ twoParamAlpha ω σ v j (twoParamVarOptWeight σ v j))).trans
    ((twoParamAlpha_eq_varOpt_add ω (hden j) w).symm ▸ le_add_of_nonneg_right (by positivity))
lemma twoParamAlphaStar_eq_sInf (ω : Fin 2 → ℝ) {σ v : Fin 2 → ℝ}
    (hσ : ∀ k, 0 < σ k) (hv : ∀ k, 0 < v k) :
    sInf { r : ℝ | ∃ j : Fin 2, ∃ w ∈ Set.Icc (0 : ℝ) 1, r = twoParamAlpha ω σ v j w } =
      twoParamAlphaStar ω σ v := twoParam_sInf_Icc_eq_min
  (fun j w _ ↦ (twoParamAlpha_eq_varOpt_add ω (add_pos (sq_pos_of_pos (hσ j))
    (sq_pos_of_pos (hv j))).ne' w).symm ▸ le_add_of_nonneg_right (by positivity))
  (fun j ↦ ⟨twoParamVarOptWeight σ v j, twoParamVarOptWeight_mem_Icc (hσ j) (hv j), rfl⟩)
/-- Oracle minimum bias sensitivity `\beta^\star = \min\{\omega_0^2, \omega_1^2\}` in the
two-parameter model. -/
def twoParamBetaStar (ω : Fin 2 → ℝ) : ℝ := min (ω 0 ^ 2) (ω 1 ^ 2)
lemma twoParamBetaStar_pos {ω : Fin 2 → ℝ} (hω : ∀ k, ω k ≠ 0) : 0 < twoParamBetaStar ω :=
  lt_min (sq_pos_iff.mpr (hω 0)) (sq_pos_iff.mpr (hω 1))
lemma twoParamBetaStar_le (ω : Fin 2 → ℝ) (j : Fin 2) {w : ℝ} (hw : 0 ≤ w) :
    twoParamBetaStar ω ≤ twoParamBeta ω j w :=
  (by fin_cases j <;> [exact min_le_right _ _; exact min_le_left _ _] :
    twoParamBetaStar ω ≤ ω (1 - j) ^ 2).trans (by
      unfold twoParamBeta; rw [← sq_abs (ω (1 - j))]
      nlinarith [abs_nonneg (ω (1 - j)), mul_nonneg hw (abs_nonneg (ω j))])
lemma twoParamBetaStar_eq_sInf (ω : Fin 2 → ℝ) :
    sInf { r : ℝ | ∃ j : Fin 2, ∃ w ∈ Set.Icc (0 : ℝ) 1, r = twoParamBeta ω j w } =
      twoParamBetaStar ω := by
  have h10 : (1 : Fin 2) - 0 = 1 := rfl; have h11 : (1 : Fin 2) - 1 = 0 := rfl
  simpa [twoParamBetaStar, h10, h11] using (twoParam_sInf_Icc_eq_min
    (f := twoParamBeta ω) (lo := fun j ↦ ω (1 - j) ^ 2) (fun j w hw ↦ by
      unfold twoParamBeta; rw [← sq_abs (ω (1 - j))]
      nlinarith [abs_nonneg (ω (1 - j)), mul_nonneg hw.1 (abs_nonneg (ω j))])
    (fun j ↦ ⟨0, ⟨le_rfl, zero_le_one⟩, by simp [twoParamBeta]⟩)).trans (min_comm _ _)

/-- Worst-case proportional regret `\max\{\alpha(j, W_j) / \alpha^\star, \beta(j, W_j) /
\beta^\star\}` for experiment `j` and observational shrinkage weight `W_j` in the two-parameter
model. -/
noncomputable def twoParamProportionalRegret (ω σ v : Fin 2 → ℝ) (j : Fin 2) (w : ℝ) : ℝ :=
  max (twoParamAlpha ω σ v j w / twoParamAlphaStar ω σ v) (twoParamBeta ω j w / twoParamBetaStar ω)
lemma twoParamProportionalRegret_strictMonoOn_Ici {ω σ v : Fin 2 → ℝ} (hω : ∀ k, ω k ≠ 0)
    (hσ : ∀ k, 0 < σ k) (hv : ∀ k, 0 < v k) (j : Fin 2) :
    StrictMonoOn (twoParamProportionalRegret ω σ v j) (Set.Ici (twoParamVarOptWeight σ v j)) :=
  fun _ hw₁ _ hw₂ hlt ↦ max_lt_max
    (div_lt_div_of_pos_right (twoParamAlpha_strictMonoOn (hω j) (hσ j) (hv j) hw₁ hw₂ hlt)
      (twoParamAlphaStar_pos hω hσ hv))
    (div_lt_div_of_pos_right (twoParamBeta_strictMonoOn (hω j)
      ((twoParamVarOptWeight_pos (hσ j) (hv j)).le.trans hw₁)
      ((twoParamVarOptWeight_pos (hσ j) (hv j)).le.trans hw₂) hlt) (twoParamBetaStar_pos hω))

/-- No weight strictly larger than `v_j^2 / (\sigma_j^2 + v_j^2)` can minimize proportional regret
in the two-parameter model. -/
theorem twoParam_min_mem_Icc_varOpt {ω σ v : Fin 2 → ℝ} (hω : ∀ k, ω k ≠ 0)
    (hσ : ∀ k, 0 < σ k) (hv : ∀ k, 0 < v k) (j : Fin 2) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1)
    (hmin : ∀ w' ∈ Set.Icc (0 : ℝ) (twoParamVarOptWeight σ v j),
      twoParamProportionalRegret ω σ v j w ≤ twoParamProportionalRegret ω σ v j w') :
    w ∈ Set.Icc (0 : ℝ) (twoParamVarOptWeight σ v j) := by
  refine ⟨hw.1, ?_⟩; by_contra! hgt
  linarith [twoParamProportionalRegret_strictMonoOn_Ici hω hσ hv j le_rfl hgt.le hgt,
    hmin (twoParamVarOptWeight σ v j) ⟨(twoParamVarOptWeight_pos (hσ j) (hv j)).le, le_rfl⟩]
theorem isMinOn_twoParamProportionalRegret_Icc_iff {ω σ v : Fin 2 → ℝ}
    (hω : ∀ k, ω k ≠ 0) (hσ : ∀ k, 0 < σ k) (hv : ∀ k, 0 < v k) (j : Fin 2)
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    IsMinOn (twoParamProportionalRegret ω σ v j) (Set.Icc (0 : ℝ) 1) w ↔
      w ∈ Set.Icc (0 : ℝ) (twoParamVarOptWeight σ v j) ∧ IsMinOn
        (twoParamProportionalRegret ω σ v j) (Set.Icc (0 : ℝ) (twoParamVarOptWeight σ v j)) w := by
  have hwVar_mem := twoParamVarOptWeight_mem_Icc (hσ j) (hv j)
  refine ⟨fun hmin ↦ ⟨twoParam_min_mem_Icc_varOpt hω hσ hv j hw fun w' hw' ↦
      hmin ⟨hw'.1, hw'.2.trans hwVar_mem.2⟩, fun w' hw' ↦ hmin ⟨hw'.1, hw'.2.trans hwVar_mem.2⟩⟩,
    fun ⟨_, hw_min⟩ w' hw' ↦ ?_⟩
  rcases le_total w' (twoParamVarOptWeight σ v j) with hle | hge
  · exact hw_min ⟨hw'.1, hle⟩
  · exact (hw_min ⟨(twoParamVarOptWeight_pos (hσ j) (hv j)).le, le_rfl⟩).trans
      ((twoParamProportionalRegret_strictMonoOn_Ici hω hσ hv j).monotoneOn le_rfl hge hge)

/-- Unique proportional-regret optimal observational shrinkage weight `W_j^\star \in [0, 1]` for
experiment `j` in the two-parameter model. -/
noncomputable def twoParamOptWeight (ω σ v : Fin 2 → ℝ) (j : Fin 2) : ℝ :=
  let wVar := twoParamVarOptWeight σ v j
  let αStar := twoParamAlphaStar ω σ v; let βStar := twoParamBetaStar ω
  if twoParamAlpha ω σ v j 0 / αStar ≤ twoParamBeta ω j 0 / βStar then 0
  else if twoParamBeta ω j wVar / βStar ≤ twoParamAlpha ω σ v j wVar / αStar then wVar
  else Classical.epsilon fun w ↦
    w ∈ Set.Ioo (0 : ℝ) wVar ∧ twoParamAlpha ω σ v j w / αStar = twoParamBeta ω j w / βStar
private lemma exists_twoParam_interior_root {ω σ v : Fin 2 → ℝ} (hσ : ∀ k, 0 < σ k)
    (hv : ∀ k, 0 < v k) (j : Fin 2) (hleft : twoParamBeta ω j 0 / twoParamBetaStar ω <
      twoParamAlpha ω σ v j 0 / twoParamAlphaStar ω σ v)
    (hright : twoParamAlpha ω σ v j (twoParamVarOptWeight σ v j) / twoParamAlphaStar ω σ v <
      twoParamBeta ω j (twoParamVarOptWeight σ v j) / twoParamBetaStar ω) :
    ∃ w ∈ Set.Ioo (0 : ℝ) (twoParamVarOptWeight σ v j),
      twoParamAlpha ω σ v j w / twoParamAlphaStar ω σ v =
        twoParamBeta ω j w / twoParamBetaStar ω := by
  obtain ⟨w, hw_mem, hw_eq⟩ := intermediate_value_Icc' (twoParamVarOptWeight_pos (hσ j) (hv j)).le
    ((((continuous_twoParamAlpha ω σ v j).div_const _).sub
      ((continuous_twoParamBeta ω j).div_const _)).continuousOn :
      ContinuousOn (fun w ↦ twoParamAlpha ω σ v j w / twoParamAlphaStar ω σ v -
        twoParamBeta ω j w / twoParamBetaStar ω) (Set.Icc 0 (twoParamVarOptWeight σ v j)))
    ⟨(sub_neg.2 hright).le, (sub_pos.2 hleft).le⟩
  have hratio := sub_eq_zero.1 hw_eq
  exact ⟨w, ⟨lt_of_le_of_ne hw_mem.1 (Ne.symm fun h0 ↦ by rw [h0] at hratio; linarith),
    lt_of_le_of_ne hw_mem.2 (fun hV ↦ by rw [hV] at hratio; linarith)⟩, hratio⟩

/-- Complete three-case optimal shrinkage weight trichotomy in the two-parameter model:
for experiment `j \in \{0, 1\}` with `W_j^{\mathrm{var}} = v_j^2 / (\sigma_j^2 + v_j^2)`,
(1) if `\alpha(j, 0) / \alpha^\star \le \beta(j, 0) / \beta^\star`, `W_j^\star = 0`;
(2) if `\beta(j, W_j^{\mathrm{var}}) / \beta^\star \le
\alpha(j, W_j^{\mathrm{var}}) / \alpha^\star`, `W_j^\star = W_j^{\mathrm{var}}`;
(3) otherwise, `W_j^\star \in (0, W_j^{\mathrm{var}})` uniquely equates
`\alpha(j, W_j^\star) / \alpha^\star = \beta(j, W_j^\star) / \beta^\star`. -/
theorem twoParam_optimal_weight_trichotomy {ω σ v : Fin 2 → ℝ}
    (hω : ∀ k, ω k ≠ 0) (hσ : ∀ k, 0 < σ k) (hv : ∀ k, 0 < v k) (j : Fin 2) :
    twoParamOptWeight ω σ v j ∈ Set.Icc (0 : ℝ) (twoParamVarOptWeight σ v j) ∧
    (∀ w ∈ Set.Icc (0 : ℝ) 1, w ≠ twoParamOptWeight ω σ v j →
      twoParamProportionalRegret ω σ v j (twoParamOptWeight ω σ v j) <
        twoParamProportionalRegret ω σ v j w) ∧
    (twoParamAlpha ω σ v j 0 / twoParamAlphaStar ω σ v ≤
        twoParamBeta ω j 0 / twoParamBetaStar ω → twoParamOptWeight ω σ v j = 0) ∧
    (twoParamBeta ω j (twoParamVarOptWeight σ v j) / twoParamBetaStar ω ≤
        twoParamAlpha ω σ v j (twoParamVarOptWeight σ v j) / twoParamAlphaStar ω σ v →
      twoParamOptWeight ω σ v j = twoParamVarOptWeight σ v j) ∧
    (twoParamBeta ω j 0 / twoParamBetaStar ω <
        twoParamAlpha ω σ v j 0 / twoParamAlphaStar ω σ v →
      twoParamAlpha ω σ v j (twoParamVarOptWeight σ v j) / twoParamAlphaStar ω σ v <
        twoParamBeta ω j (twoParamVarOptWeight σ v j) / twoParamBetaStar ω →
      twoParamOptWeight ω σ v j ∈ Set.Ioo (0 : ℝ) (twoParamVarOptWeight σ v j) ∧
        twoParamAlpha ω σ v j (twoParamOptWeight ω σ v j) / twoParamAlphaStar ω σ v =
          twoParamBeta ω j (twoParamOptWeight ω σ v j) / twoParamBetaStar ω) := by
  set wVar := twoParamVarOptWeight σ v j; set αStar := twoParamAlphaStar ω σ v
  set βStar := twoParamBetaStar ω; set wStar := twoParamOptWeight ω σ v j
  have hαPos := twoParamAlphaStar_pos hω hσ hv; have hβPos := twoParamBetaStar_pos hω
  have hwVar_pos := twoParamVarOptWeight_pos (hσ j) (hv j)
  have hg1 : StrictAntiOn (fun w ↦ twoParamAlpha ω σ v j w / αStar) (Set.Icc 0 wVar) :=
    fun _ hx _ hy hxy ↦ div_lt_div_of_pos_right ((twoParamAlpha_strictAntiOn (hω j) (hσ j)
      (hv j)).mono Set.Icc_subset_Iic_self hx hy hxy) hαPos
  have hg2 : StrictMonoOn (fun w ↦ twoParamBeta ω j w / βStar) (Set.Icc 0 wVar) :=
    fun _ hx _ hy hxy ↦ div_lt_div_of_pos_right
      ((twoParamBeta_strictMonoOn (hω j)) hx.1 hy.1 hxy) hβPos
  have hw0_eq : twoParamAlpha ω σ v j 0 / αStar ≤ twoParamBeta ω j 0 / βStar → wStar = 0 :=
    fun h1 ↦ by simp [wStar, twoParamOptWeight, αStar, βStar, h1]
  have hwV_eq : twoParamBeta ω j wVar / βStar ≤ twoParamAlpha ω σ v j wVar / αStar →
      wStar = wVar := fun h2 ↦ by
    have hnot1 : ¬ (twoParamAlpha ω σ v j 0 / αStar ≤ twoParamBeta ω j 0 / βStar) := fun h1 ↦ by
      linarith [hg1 ⟨le_rfl, hwVar_pos.le⟩ ⟨hwVar_pos.le, le_rfl⟩ hwVar_pos,
        hg2 ⟨le_rfl, hwVar_pos.le⟩ ⟨hwVar_pos.le, le_rfl⟩ hwVar_pos]
    simp [wStar, twoParamOptWeight, wVar, αStar, βStar, hnot1, h2]
  have hwE_spec : twoParamBeta ω j 0 / βStar < twoParamAlpha ω σ v j 0 / αStar →
      twoParamAlpha ω σ v j wVar / αStar < twoParamBeta ω j wVar / βStar →
      wStar ∈ Set.Ioo (0 : ℝ) wVar ∧
        twoParamAlpha ω σ v j wStar / αStar = twoParamBeta ω j wStar / βStar := fun h1 h2 ↦ by
    rw [show wStar = Classical.epsilon fun w ↦ w ∈ Set.Ioo (0 : ℝ) wVar ∧
        twoParamAlpha ω σ v j w / αStar = twoParamBeta ω j w / βStar by
      simp [wStar, twoParamOptWeight, wVar, αStar, βStar, h1.not_ge, h2.not_ge]]
    exact Classical.epsilon_spec (exists_twoParam_interior_root hσ hv j h1 h2)
  have hwStar_mem : wStar ∈ Set.Icc (0 : ℝ) wVar := by
    by_cases h1 : twoParamAlpha ω σ v j 0 / αStar ≤ twoParamBeta ω j 0 / βStar
    · rw [hw0_eq h1]; exact ⟨le_rfl, hwVar_pos.le⟩
    · by_cases h2 : twoParamBeta ω j wVar / βStar ≤ twoParamAlpha ω σ v j wVar / αStar
      · rw [hwV_eq h2]; exact ⟨hwVar_pos.le, le_rfl⟩
      · push Not at h1 h2; exact Set.Ioo_subset_Icc_self (hwE_spec h1 h2).1
  have hIcc_var : ∀ w ∈ Set.Icc (0 : ℝ) wVar, w ≠ wStar →
      twoParamProportionalRegret ω σ v j wStar < twoParamProportionalRegret ω σ v j w := by
    intro w hw hne
    by_cases h1 : twoParamAlpha ω σ v j 0 / αStar ≤ twoParamBeta ω j 0 / βStar
    · rw [hw0_eq h1] at hne ⊢
      have hb := hg2 ⟨le_rfl, hwVar_pos.le⟩ hw (lt_of_le_of_ne hw.1 (Ne.symm hne))
      have ha := hg1 ⟨le_rfl, hwVar_pos.le⟩ hw (lt_of_le_of_ne hw.1 (Ne.symm hne))
      rw [twoParamProportionalRegret, twoParamProportionalRegret, max_eq_right h1,
        max_eq_right (ha.le.trans (h1.trans hb.le))]; exact hb
    · by_cases h2 : twoParamBeta ω j wVar / βStar ≤ twoParamAlpha ω σ v j wVar / αStar
      · rw [hwV_eq h2] at hne ⊢
        have ha := hg1 hw ⟨hwVar_pos.le, le_rfl⟩ (lt_of_le_of_ne hw.2 hne)
        have hb := hg2 hw ⟨hwVar_pos.le, le_rfl⟩ (lt_of_le_of_ne hw.2 hne)
        rw [twoParamProportionalRegret, twoParamProportionalRegret, max_eq_left h2,
          max_eq_left (hb.le.trans (h2.trans ha.le))]; exact ha
      · push Not at h1 h2; obtain ⟨wMem, hratio⟩ := hwE_spec h1 h2
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact (max_eq_left hratio.ge).trans_lt
            (lt_max_of_lt_left (hg1 hw (Set.Ioo_subset_Icc_self wMem) hlt))
        · exact (max_eq_right hratio.le).trans_lt
            (lt_max_of_lt_right (hg2 (Set.Ioo_subset_Icc_self wMem) hw hgt))
  refine ⟨hwStar_mem, fun w hw hne ↦ ?_, hw0_eq, hwV_eq, hwE_spec⟩
  rcases le_total w wVar with hle | hge
  · exact hIcc_var w ⟨hw.1, hle⟩ hne
  · rcases eq_or_lt_of_le hge with rfl | hgt
    · exact hIcc_var wVar ⟨hwVar_pos.le, le_rfl⟩ hne
    · have hstep1 : twoParamProportionalRegret ω σ v j wStar ≤
          twoParamProportionalRegret ω σ v j wVar := by
        by_cases hEq : wStar = wVar <;>
          [rw [hEq]; exact (hIcc_var wVar ⟨hwVar_pos.le, le_rfl⟩ (Ne.symm hEq)).le]
      exact hstep1.trans_lt (twoParamProportionalRegret_strictMonoOn_Ici hω hσ hv j le_rfl hge hgt)

lemma twoParamOptWeight_mem_Icc_varOpt {ω σ v : Fin 2 → ℝ} (hω : ∀ k, ω k ≠ 0)
    (hσ : ∀ k, 0 < σ k) (hv : ∀ k, 0 < v k) (j : Fin 2) :
    twoParamOptWeight ω σ v j ∈ Set.Icc (0 : ℝ) (twoParamVarOptWeight σ v j) :=
  (twoParam_optimal_weight_trichotomy hω hσ hv j).1
lemma twoParamOptWeight_mem_Icc {ω σ v : Fin 2 → ℝ} (hω : ∀ k, ω k ≠ 0) (hσ : ∀ k, 0 < σ k)
    (hv : ∀ k, 0 < v k) (j : Fin 2) : twoParamOptWeight ω σ v j ∈ Set.Icc (0 : ℝ) 1 :=
  Set.Icc_subset_Icc_right (twoParamVarOptWeight_lt_one (hσ j) (hv j)).le
    (twoParamOptWeight_mem_Icc_varOpt hω hσ hv j)
theorem twoParamOptWeight_strictMinOn {ω σ v : Fin 2 → ℝ} (hω : ∀ k, ω k ≠ 0)
    (hσ : ∀ k, 0 < σ k) (hv : ∀ k, 0 < v k) (j : Fin 2) :
    ∀ w ∈ Set.Icc (0 : ℝ) 1, w ≠ twoParamOptWeight ω σ v j →
      twoParamProportionalRegret ω σ v j (twoParamOptWeight ω σ v j) <
        twoParamProportionalRegret ω σ v j w :=
  (twoParam_optimal_weight_trichotomy hω hσ hv j).2.1
theorem existsUnique_min_twoParamProportionalRegret {ω σ v : Fin 2 → ℝ} (hω : ∀ k, ω k ≠ 0)
    (hσ : ∀ k, 0 < σ k) (hv : ∀ k, 0 < v k) (j : Fin 2) :
    ∃! w ∈ Set.Icc (0 : ℝ) 1, ∀ w' ∈ Set.Icc (0 : ℝ) 1,
      twoParamProportionalRegret ω σ v j w ≤ twoParamProportionalRegret ω σ v j w' := by
  refine ⟨twoParamOptWeight ω σ v j, ⟨twoParamOptWeight_mem_Icc hω hσ hv j, fun w' hw' ↦ ?_⟩,
    fun w' ⟨hw', hmin⟩ ↦ ?_⟩
  · by_cases hEq : w' = twoParamOptWeight ω σ v j <;>
      [rw [hEq]; exact (twoParamOptWeight_strictMinOn hω hσ hv j w' hw' hEq).le]
  · by_contra hne; linarith [twoParamOptWeight_strictMinOn hω hσ hv j w' hw' hne,
      hmin (twoParamOptWeight ω σ v j) (twoParamOptWeight_mem_Icc hω hσ hv j)]
lemma twoParamOptWeight_eq_of_eq_ratio {ω σ v : Fin 2 → ℝ} (hω : ∀ k, ω k ≠ 0)
    (hσ : ∀ k, 0 < σ k) (hv : ∀ k, 0 < v k) (j : Fin 2)
    {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) (twoParamVarOptWeight σ v j))
    (hratio : twoParamAlpha ω σ v j w / twoParamAlphaStar ω σ v =
      twoParamBeta ω j w / twoParamBetaStar ω) : w = twoParamOptWeight ω σ v j := by
  obtain ⟨hwStar_mem, hmin, hcase1, hcase2, _⟩ := twoParam_optimal_weight_trichotomy hω hσ hv j
  rcases eq_or_lt_of_le hw.1 with rfl | _; · exact (hcase1 hratio.le).symm
  rcases eq_or_lt_of_le hw.2 with rfl | _; · exact (hcase2 hratio.ge).symm
  by_contra hne
  have hlt_reg := hmin w ⟨hw.1, hw.2.trans (twoParamVarOptWeight_lt_one (hσ j) (hv j)).le⟩ hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hb := div_lt_div_of_pos_right ((twoParamBeta_strictMonoOn (hω j)) hw.1 hwStar_mem.1 hlt)
      (twoParamBetaStar_pos hω)
    linarith [lt_of_le_of_lt (le_max_right (twoParamAlpha ω σ v j (twoParamOptWeight ω σ v j) /
      twoParamAlphaStar ω σ v) (twoParamBeta ω j (twoParamOptWeight ω σ v j) /
      twoParamBetaStar ω)) (by simpa [twoParamProportionalRegret, max_eq_right hratio.le] using
        hlt_reg)]
  · have ha := div_lt_div_of_pos_right ((twoParamAlpha_strictAntiOn (hω j) (hσ j)
      (hv j)).mono Set.Icc_subset_Iic_self hwStar_mem hw hgt) (twoParamAlphaStar_pos hω hσ hv)
    linarith [lt_of_le_of_lt (le_max_left (twoParamAlpha ω σ v j (twoParamOptWeight ω σ v j) /
      twoParamAlphaStar ω σ v) (twoParamBeta ω j (twoParamOptWeight ω σ v j) /
      twoParamBetaStar ω)) (by simpa [twoParamProportionalRegret, max_eq_left hratio.ge] using
        hlt_reg)]

/-- Optimal experiment selection `j^\star \in \{0, 1\}` minimizing worst-case proportional regret
across the two candidate single-coordinate experiments. -/
noncomputable def twoParamOptExperiment (ω σ v : Fin 2 → ℝ) : Fin 2 :=
  if twoParamProportionalRegret ω σ v 0 (twoParamOptWeight ω σ v 0) ≤
      twoParamProportionalRegret ω σ v 1 (twoParamOptWeight ω σ v 1) then 0 else 1
/-- Joint optimality of `(twoParamOptExperiment ω σ v, twoParamOptWeight ω σ v j^\star)` over all
`(j, W_j) \in \{0, 1\} \times [0, 1]`. -/
theorem twoParamOptExperiment_spec {ω σ v : Fin 2 → ℝ} (hω : ∀ k, ω k ≠ 0)
    (hσ : ∀ k, 0 < σ k) (hv : ∀ k, 0 < v k) (j : Fin 2) {w : ℝ} (hw : w ∈ Set.Icc (0 : ℝ) 1) :
    twoParamProportionalRegret ω σ v (twoParamOptExperiment ω σ v)
        (twoParamOptWeight ω σ v (twoParamOptExperiment ω σ v)) ≤
      twoParamProportionalRegret ω σ v j w := by
  have hj_min : twoParamProportionalRegret ω σ v j (twoParamOptWeight ω σ v j) ≤
      twoParamProportionalRegret ω σ v j w := by
    by_cases hEq : w = twoParamOptWeight ω σ v j <;>
      [rw [hEq]; exact (twoParamOptWeight_strictMinOn hω hσ hv j w hw hEq).le]
  refine le_trans ?_ hj_min; dsimp only [twoParamOptExperiment]; split_ifs with h01
  · fin_cases j <;> [exact le_rfl; exact h01]
  · push Not at h01; fin_cases j <;> [exact h01.le; exact le_rfl]

/-! #### Bridge from the two-parameter model to `ExperimentDesign 2 2` and proportional regret -/

private lemma ddm_inl {p : ℕ} (E : Finset (Fin p)) (i k : Fin p) :
    directDesignMatrix E (Sum.inl i) k = if i = k then 1 else 0 := rfl
private lemma ddm_inr {p : ℕ} (E : Finset (Fin p)) (j : E) (k : Fin p) :
    directDesignMatrix E (Sum.inr j) k = if j.1 = k then 1 else 0 := rfl
private lemma dwm_diag {p : ℕ} (E : Finset (Fin p)) (W : Fin p → ℝ) :
    directWeightMatrix E W = Matrix.diagonal
      (Sum.elim (fun j : Fin p ↦ if j ∈ E then W j else 1) (fun j : E ↦ 1 - W j.1)) := rfl

private lemma transpose_directDesignMatrix_mul_directWeightMatrix_mul {p : ℕ}
    (E : Finset (Fin p)) (W : Fin p → ℝ) :
    (directDesignMatrix E)ᵀ * directWeightMatrix E W * directDesignMatrix E = 1 := by
  classical
  ext k l
  have h1 : (∑ x : Fin p, directDesignMatrix E (Sum.inl x) k * (if x ∈ E then W x else 1) *
      directDesignMatrix E (Sum.inl x) l) = if k = l then (if k ∈ E then W k else 1) else 0 :=
    (Finset.sum_eq_single k (fun x _ hx ↦ by simp [ddm_inl, hx]) (by simp)).trans
      (by simp [ddm_inl])
  have h2 : (∑ x : E, directDesignMatrix E (Sum.inr x) k * (1 - W x.1) *
      directDesignMatrix E (Sum.inr x) l) =
      if k = l then (if k ∈ E then 1 - W k else 0) else 0 := by
    by_cases hk : k ∈ E
    · exact (Finset.sum_eq_single ⟨k, hk⟩ (fun b _ hb ↦ by
        by_cases h1 : b.1 = k <;> [exact absurd (Subtype.ext h1) hb; simp [ddm_inr, h1]])
        (by simp)).trans (by simp [ddm_inr, hk])
    · exact (Finset.sum_eq_zero fun b _ ↦ by
        by_cases h1 : b.1 = k <;> [exact absurd (h1 ▸ b.2) hk; simp [ddm_inr, h1]]).trans
        (by simp [hk])
  rw [show ((directDesignMatrix E)ᵀ * directWeightMatrix E W * directDesignMatrix E) k l =
    (∑ x : Fin p, directDesignMatrix E (Sum.inl x) k * (if x ∈ E then W x else 1) *
      directDesignMatrix E (Sum.inl x) l) + ∑ x : E, directDesignMatrix E (Sum.inr x) k *
      (1 - W x.1) * directDesignMatrix E (Sum.inr x) l by
    simp [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_sum_type, dwm_diag,
      Matrix.diagonal_apply, mul_assoc], Matrix.one_apply, h1, h2]; split_ifs <;> ring
/-- Exact identification of `linearEstimatorWeights` for `directWeightMatrix` with
`directWeightEstimator`. -/
lemma linearEstimatorWeights_directWeightMatrix {p : ℕ} (E : Finset (Fin p))
    (W : Fin p → ℝ) (ω : EuclideanSpace ℝ (Fin p)) :
    linearEstimatorWeights (directDesignMatrix E) (directWeightMatrix E W) ω =
      directWeightEstimator E W ω := by
  classical
  rw [linearEstimatorWeights_def,
    transpose_directDesignMatrix_mul_directWeightMatrix_mul E W, inv_one, Matrix.mul_one]
  ext (i | j)
  · simp only [directWeightEstimator_apply_inl, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      Fintype.sum_sum_type, dwm_diag, Matrix.diagonal_apply, Sum.inl.injEq,
      reduceCtorEq, ↓reduceIte, zero_mul, Finset.sum_const_zero, add_zero]
    rw [Finset.sum_eq_single i (fun b _ hb ↦ by simp [ddm_inl, Ne.symm hb]) (by simp)]
    simp [ddm_inl]
  · simp only [directWeightEstimator_apply_inr, Matrix.mulVec, dotProduct, Matrix.mul_apply,
      dwm_diag, Matrix.diagonal_apply, ↓reduceIte, zero_mul, ite_mul,
      Finset.sum_ite_eq, Finset.mem_univ, Sum.elim_inr]
    rw [Finset.sum_eq_single j.1 (fun x _ hx ↦ by simp [ddm_inr, Ne.symm hx]) (by simp)]
    simp [ddm_inr]
/-- Diagonal `3 \times 3` covariance matrix for single-experiment two-parameter design `j`. -/
@[reducible] def twoParamCov (σ v : Fin 2 → ℝ) (j : Fin 2) : Matrix (Fin 2 ⊕ ({j} : Finset
    (Fin 2))) (Fin 2 ⊕ ({j} : Finset (Fin 2))) ℝ := Matrix.diagonal (Sum.elim
  (fun k : Fin 2 ↦ σ k ^ 2) (fun k : ({j} : Finset (Fin 2)) ↦ v k.1 ^ 2))
/-- Single-experiment design `j` in the two-parameter model. -/
@[reducible] def twoParamDesign (σ v : Fin 2 → ℝ) (j : Fin 2) : ExperimentDesign 2 2 :=
  ⟨{j}, twoParamCov σ v j⟩
/-- Feasible two-parameter design family `\{d_0, d_1\}`. -/
def twoParamDesignSet (σ v : Fin 2 → ℝ) : Set (ExperimentDesign 2 2) :=
  Set.range (twoParamDesign σ v)
/-- Feasible weight-matrix family `w \in [0, 1]` on the active experiment in the two-parameter
model. -/
def twoParamWeightSets : (d : ExperimentDesign 2 2) → Set (Matrix (Fin 2 ⊕ d.experiments)
    (Fin 2 ⊕ d.experiments) ℝ) := fun d ↦ { W | ∃ w ∈ Set.Icc (0 : ℝ) 1,
  W = directWeightMatrix d.experiments
    (Function.update 1 (if (0 : Fin 2) ∈ d.experiments then 0 else 1) w) }
private lemma twoParam_active_coord_eq (j : Fin 2) :
    (if (0 : Fin 2) ∈ ({j} : Finset (Fin 2)) then (0 : Fin 2) else 1) = j := by
  fin_cases j <;> decide
private lemma twoParam_singleton_univ (j : Fin 2) : (Finset.univ : Finset ({j} : Finset
    (Fin 2))) = {⟨j, Finset.mem_singleton_self j⟩} := by
  ext ⟨x, hx⟩; obtain rfl := Finset.mem_singleton.1 hx; rfl
private lemma directDesignMatrix_singleton_injective_and_bound (j : Fin 2) : Function.Injective
    (directDesignMatrix ({j} : Finset (Fin 2))).mulVecLin ∧ ∀ θ : EuclideanSpace ℝ (Fin 2),
      ‖WithLp.toLp 2 ((directDesignMatrix ({j} : Finset (Fin 2))) *ᵥ θ.ofLp)‖ ≤ 2 * ‖θ‖ := by
  refine ⟨fun θ₁ θ₂ hEq ↦ funext fun i ↦ ?_, fun θ ↦ ?_⟩
  · have hi := congrFun hEq (Sum.inl i)
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, ddm_inl] at hi; simpa using hi
  · rw [← sq_le_sq₀ (norm_nonneg _) (by positivity), mul_pow, EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, twoParam_singleton_univ j,
      Finset.sum_singleton]
    have h1 : (∑ i : Fin 2, (WithLp.toLp 2 ((directDesignMatrix ({j} : Finset (Fin 2))) *ᵥ
        θ.ofLp) : EuclideanSpace ℝ (Fin 2 ⊕ ({j} : Finset (Fin 2)))) (Sum.inl i) ^ 2) =
        ∑ i : Fin 2, θ i ^ 2 :=
      Finset.sum_congr rfl fun i _ ↦ by simp [Matrix.mulVec, dotProduct, ddm_inl]
    have hval : (WithLp.toLp 2 ((directDesignMatrix ({j} : Finset (Fin 2))) *ᵥ θ.ofLp) :
        EuclideanSpace ℝ (Fin 2 ⊕ ({j} : Finset (Fin 2))))
        (Sum.inr ⟨j, Finset.mem_singleton_self j⟩) = θ j := by
      simp [Matrix.mulVec, dotProduct, ddm_inr]
    have hle := Finset.single_le_sum (fun i _ ↦ sq_nonneg (θ i)) (Finset.mem_univ j)
    have hnn : 0 ≤ ∑ i : Fin 2, θ i ^ 2 := Finset.sum_nonneg fun i _ ↦ sq_nonneg (θ i)
    rw [h1, hval]; linarith
/-- Equivalence between `alphaVar` on `twoParamDesign` and `twoParamAlpha`. -/
theorem alphaVar_twoParamDesign (ω : EuclideanSpace ℝ (Fin 2)) (σ v : Fin 2 → ℝ) (j : Fin 2)
    (w : ℝ) : alphaVar (twoParamDesign σ v j).cov (linearEstimatorWeights (directDesignMatrix {j})
      (directWeightMatrix {j} (Function.update 1 j w)) ω) = twoParamAlpha ω.ofLp σ v j w := by
  rw [linearEstimatorWeights_directWeightMatrix, alphaVar_def]
  simp only [dotProduct, mulVec_diagonal, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr,
    directWeightEstimator_apply_inl, directWeightEstimator_apply_inr, fin2_sum_eq _ j,
    twoParam_singleton_univ j, Finset.sum_singleton, Finset.mem_singleton_self, ↓reduceIte,
    Function.update_self, Function.update_of_ne (fin2_other_ne j), Pi.one_apply, one_mul,
    twoParamAlpha]; split_ifs <;> ring
/-- Equivalence between `betaSens` on `linfUncertaintySet 2` and `twoParamBeta`. -/
theorem betaSens_twoParamDesign (ω : EuclideanSpace ℝ (Fin 2)) (j : Fin 2) {w : ℝ} (hw : 0 ≤ w) :
    betaSens (linfUncertaintySet 2) (linearEstimatorWeights (directDesignMatrix {j})
      (directWeightMatrix {j} (Function.update 1 j w)) ω) = twoParamBeta ω.ofLp j w := by
  rw [linearEstimatorWeights_directWeightMatrix, betaSens_directWeightEstimator {j} (fun k hk ↦ by
    obtain rfl := Finset.mem_singleton.1 hk; simpa using hw), fin2_univ_sdiff j,
    Finset.sum_singleton, Finset.sum_singleton, Function.update_self, twoParamBeta]
lemma isFeasibleDesignSet_twoParamDesignSet {σ v : Fin 2 → ℝ} (hσ : ∀ k, 0 < σ k)
    (hv : ∀ k, 0 < v k) : IsFeasibleDesignSet directDesignMatrix (twoParamDesignSet σ v) := by
  refine ⟨⟨twoParamDesign σ v 0, 0, rfl⟩, ?_⟩
  let lamMin := min (min (σ 0 ^ 2) (σ 1 ^ 2)) (min (v 0 ^ 2) (v 1 ^ 2))
  let lamMax := max (max (σ 0 ^ 2) (σ 1 ^ 2)) (max (v 0 ^ 2) (v 1 ^ 2))
  refine ⟨lamMin, lamMax, 2, lt_min (lt_min (sq_pos_of_pos (hσ 0)) (sq_pos_of_pos (hσ 1)))
    (lt_min (sq_pos_of_pos (hv 0)) (sq_pos_of_pos (hv 1))),
    lt_max_of_lt_left (lt_max_of_lt_left (sq_pos_of_pos (hσ 0))), by norm_num, ?_⟩
  rintro d ⟨j, rfl⟩; obtain ⟨hinj, hbound⟩ := directDesignMatrix_singleton_injective_and_bound j
  refine ⟨Matrix.isHermitian_diagonal _, fun x ↦ ?_, fun x ↦ ?_, hinj, hbound⟩
  · rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
    simp only [mulVec_diagonal]; nlinarith [sq_nonneg (x r), show lamMin ≤ Sum.elim
      (fun k : Fin 2 ↦ σ k ^ 2) (fun k : ({j} : Finset (Fin 2)) ↦ v k.1 ^ 2) r by
      rcases r with (k | ⟨k, _⟩) <;> fin_cases k <;> simp [lamMin]]
  · rw [EuclideanSpace.real_norm_sq_eq, Finset.mul_sum]; refine Finset.sum_le_sum fun r _ ↦ ?_
    simp only [mulVec_diagonal]; nlinarith [sq_nonneg (x r), show Sum.elim
      (fun k : Fin 2 ↦ σ k ^ 2) (fun k : ({j} : Finset (Fin 2)) ↦ v k.1 ^ 2) r ≤ lamMax by
      rcases r with (k | ⟨k, _⟩) <;> fin_cases k <;> simp [lamMax]]
lemma isFeasibleWeightSet_twoParamWeightSets (σ v : Fin 2 → ℝ) :
    IsFeasibleWeightSet directDesignMatrix (twoParamDesignSet σ v) twoParamWeightSets := by
  refine ⟨?_, ⟨twoParamDesign σ v 0, ⟨0, rfl⟩, directWeightMatrix {0} (Function.update 1 0 0),
    ⟨0, ⟨le_rfl, zero_le_one⟩, rfl⟩⟩⟩
  rintro d ⟨j, rfl⟩ W ⟨w, hw, rfl⟩; rw [twoParam_active_coord_eq j]
  exact isAdmissibleWeightMatrix_directWeightMatrix {j} fun k hk ↦ by
    obtain rfl := Finset.mem_singleton.1 hk; simpa using hw
theorem alphaStar_twoParamDesign (ω : EuclideanSpace ℝ (Fin 2)) {σ v : Fin 2 → ℝ} (hσ : ∀ k,
    0 < σ k) (hv : ∀ k, 0 < v k) : alphaStar (linfUncertaintySet 2) directDesignMatrix
      (twoParamDesignSet σ v) twoParamWeightSets ω = twoParamAlphaStar ω.ofLp σ v := by
  rw [alphaStar_eq_sInf, ← twoParamAlphaStar_eq_sInf ω.ofLp hσ hv]; congr 1; ext r
  simp only [mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨j, rfl⟩, _, ⟨w, hw, rfl⟩, hr⟩ ↦ ⟨j, w, hw, by
      rw [twoParam_active_coord_eq j] at hr; exact hr.trans (alphaVar_twoParamDesign ω σ v j w)⟩,
    fun ⟨j, w, hw, hr⟩ ↦ ⟨twoParamDesign σ v j, ⟨j, rfl⟩,
      directWeightMatrix {j} (Function.update 1 j w), ⟨w, hw, by rw [twoParam_active_coord_eq j]⟩,
      hr.trans (alphaVar_twoParamDesign ω σ v j w).symm⟩⟩
theorem betaStar_twoParamDesign (ω : EuclideanSpace ℝ (Fin 2)) (σ v : Fin 2 → ℝ) :
    betaStar (linfUncertaintySet 2) directDesignMatrix (twoParamDesignSet σ v)
      twoParamWeightSets ω = twoParamBetaStar ω.ofLp := by
  rw [betaStar_def, ← twoParamBetaStar_eq_sInf ω.ofLp]; congr 1; ext r; simp only [mem_ofPred_eq]
  exact ⟨fun ⟨_, ⟨j, rfl⟩, _, ⟨w, hw, rfl⟩, hr⟩ ↦ ⟨j, w, hw, by
      rw [twoParam_active_coord_eq j] at hr; exact hr.trans (betaSens_twoParamDesign ω j hw.1)⟩,
    fun ⟨j, w, hw, hr⟩ ↦ ⟨twoParamDesign σ v j, ⟨j, rfl⟩,
      directWeightMatrix {j} (Function.update 1 j w), ⟨w, hw, by rw [twoParam_active_coord_eq j]⟩,
      hr.trans (betaSens_twoParamDesign ω j hw.1).symm⟩⟩
/-- Bridge between general minimax proportional regret (`mseProportionalRegret`) and the closed-form
two-parameter proportional regret (`twoParamProportionalRegret`). -/
theorem mseProportionalRegret_twoParamDesign {ω : EuclideanSpace ℝ (Fin 2)} (hω : ∀ k, ω.ofLp k ≠ 0)
    {σ v : Fin 2 → ℝ} (hσ : ∀ k, 0 < σ k) (hv : ∀ k, 0 < v k) (j : Fin 2) {w : ℝ}
    (hw : w ∈ Set.Icc (0 : ℝ) 1) : mseProportionalRegret (linfUncertaintySet 2) directDesignMatrix
      (twoParamDesignSet σ v) twoParamWeightSets ω (twoParamDesign σ v j)
      (directWeightMatrix {j} (Function.update 1 j w)) =
      ENNReal.ofReal (twoParamProportionalRegret ω.ofLp σ v j w) := by
  rw [mseProportionalRegret_eq_max (linfUncertaintySet 2) (isFeasibleDesignSet_twoParamDesignSet hσ
      hv) (isFeasibleWeightSet_twoParamWeightSets σ v) (fun h0 ↦ hω 0 (by simp [h0])) ⟨j, rfl⟩
      ⟨w, hw, by rw [twoParam_active_coord_eq j]⟩, alphaStar_twoParamDesign ω hσ hv,
    betaStar_twoParamDesign ω σ v, alphaVar_twoParamDesign ω σ v j w, betaSens_twoParamDesign ω j
    hw.1, regretRatio_eq_of_pos (twoParamAlphaStar_pos hω hσ hv), regretRatio_eq_of_pos
    (twoParamBetaStar_pos hω), ← Monotone.map_max ENNReal.ofReal_mono, twoParamProportionalRegret]
end TwoParameterModel
/-! ### Optimal sample-size allocation, linear regret epigraph, and profiled posterior grid -/
section OptimizationRoutines
section WeightedRectUncertainty
/-- Weighted rectangular uncertainty set
`\mathcal{C}_\kappa = \{c \in \mathbb{R}^{p_o} : |c_\ell| \le \kappa_\ell\}` for nonnegative
coordinate weights `\kappa \in \mathbb{R}_+^{p_o}`. -/
def weightedRectUncertaintySet (p_o : ℕ) (κ : Fin p_o → ℝ) (hκ : ∀ ℓ, 0 ≤ κ ℓ) :
    UncertaintySet p_o where
  carrier := { u | ∀ ℓ : Fin p_o, |u ℓ| ≤ κ ℓ }
  isCompact := Eq.mpr (congrArg IsCompact (by
    ext u; simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_pi, Set.mem_univ, Set.mem_Icc,
      forall_const, abs_le]
    exact ⟨fun hu ↦ ⟨u.ofLp, hu, rfl⟩, fun ⟨f, hf, hfu⟩ ↦ hfu ▸ hf⟩ :
    { u : EuclideanSpace ℝ (Fin p_o) | ∀ ℓ : Fin p_o, |u ℓ| ≤ κ ℓ } =
      WithLp.toLp 2 '' Set.pi Set.univ (fun ℓ : Fin p_o ↦ Set.Icc (-κ ℓ) (κ ℓ))))
    ((isCompact_univ_pi fun _ ↦ isCompact_Icc).image (PiLp.continuous_toLp 2 _))
  convex := fun u hu v hv a b ha hb hab ℓ ↦ by
    simp only [Set.mem_ofPred_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at hu hv ⊢
    have h1 : |a * u ℓ + b * v ℓ| ≤ a * |u ℓ| + b * |v ℓ| :=
      (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb])
    linarith [mul_le_mul_of_nonneg_left (hu ℓ) ha, mul_le_mul_of_nonneg_left (hv ℓ) hb,
      show a * κ ℓ + b * κ ℓ = κ ℓ by rw [← add_mul, hab, one_mul]]
  zero_mem := fun ℓ ↦ by simpa using hκ ℓ
@[simp, grind =] lemma mem_weightedRectUncertaintySet_iff (p_o : ℕ) (κ : Fin p_o → ℝ)
    (hκ : ∀ ℓ, 0 ≤ κ ℓ) (u : EuclideanSpace ℝ (Fin p_o)) :
    u ∈ weightedRectUncertaintySet p_o κ hκ ↔ ∀ ℓ : Fin p_o, |u ℓ| ≤ κ ℓ := Iff.rfl
/-- Exact dual sensitivity seminorm squared under the weighted rectangular ambiguity set:
`\|v\|_*^2 = (\sum_{\ell=1}^{p_o} \kappa_\ell |v_\ell|)^2`. -/
theorem dualSeminormSq_weightedRectUncertaintySet (p_o : ℕ) (κ : Fin p_o → ℝ) (hκ : ∀ ℓ, 0 ≤ κ ℓ)
    (v : EuclideanSpace ℝ (Fin p_o)) :
    dualSeminormSq (weightedRectUncertaintySet p_o κ hκ) v = (∑ ℓ : Fin p_o, κ ℓ * |v ℓ|) ^ 2 := by
  let u : EuclideanSpace ℝ (Fin p_o) := WithLp.toLp 2 fun ℓ ↦ if 0 ≤ v ℓ then κ ℓ else -κ ℓ
  have hu_mem : u ∈ weightedRectUncertaintySet p_o κ hκ := fun ℓ ↦ by
    dsimp only [u]; split_ifs <;> simp [abs_of_nonneg (hκ ℓ)]
  have hu_inner : ⟪v, u⟫ = ∑ ℓ : Fin p_o, κ ℓ * |v ℓ| := by
    simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
    refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; dsimp only [u]; split_ifs with h
    · rw [abs_of_nonneg h, mul_comm]
    · push Not at h; rw [abs_of_neg h]; ring
  refine le_antisymm ?_
    (hu_inner ▸ inner_sq_le_dualSeminormSq (weightedRectUncertaintySet p_o κ hκ) v hu_mem)
  refine csSup_le ((weightedRectUncertaintySet p_o κ hκ).nonempty.image _) fun _ ⟨w, hw, hw_eq⟩ ↦ ?_
  dsimp only at hw_eq; rw [← hw_eq, ← sq_abs ⟪v, w⟫]; refine pow_le_pow_left₀ (abs_nonneg _) ?_ 2
  simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun ℓ _ ↦ by
    simpa only [abs_mul] using mul_le_mul_of_nonneg_right
      ((mem_weightedRectUncertaintySet_iff p_o κ hκ w).1 hw ℓ) (abs_nonneg _))
end WeightedRectUncertainty
section SampleAllocation
variable {p_o p p_e : ℕ}

/-- Neyman-style optimal sample-size allocation
`n_j^\star(a, x) = n (|a_j^{\mathrm{exp}}| v_j / \sqrt{c_j}) /
\sum_{k \in \mathcal{E}(x)} |a_k^{\mathrm{exp}}| v_k \sqrt{c_k}` across active experiments. -/
noncomputable def optimalSampleSize {E : Finset (Fin p_e)} (aExp v c : E → ℝ) (n : ℝ) (j : E) :
    ℝ := n * (|aExp j| * v j / √(c j)) / ∑ k : E, |aExp k| * v k * √(c k)
lemma optimalSampleSize_nonneg {E : Finset (Fin p_e)} (aExp : E → ℝ) {v c : E → ℝ}
    (hv : ∀ j, 0 ≤ v j) {n : ℝ} (hn : 0 ≤ n) (j : E) : 0 ≤ optimalSampleSize aExp v c n j := by
  have hsum : 0 ≤ ∑ k : E, |aExp k| * v k * √(c k) :=
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (hv k)) (Real.sqrt_nonneg _)
  unfold optimalSampleSize; have hvj := hv j; positivity
lemma optimalSampleSize_pos {E : Finset (Fin p_e)} {aExp v c : E → ℝ} {j : E} (ha : aExp j ≠ 0)
    (hv : ∀ k, 0 < v k) (hc : ∀ k, 0 < c k) {n : ℝ} (hn : 0 < n) :
    0 < optimalSampleSize aExp v c n j := by
  unfold optimalSampleSize
  have hsum_pos : 0 < ∑ k : E, |aExp k| * v k * √(c k) := lt_of_lt_of_le (mul_pos (mul_pos
    (abs_pos.2 ha) (hv j)) (Real.sqrt_pos.2 (hc j))) (Finset.single_le_sum (fun k _ ↦ mul_nonneg
      (mul_nonneg (abs_nonneg _) (hv k).le) (Real.sqrt_nonneg _)) (Finset.mem_univ j))
  have hvj := hv j; have hcj := Real.sqrt_pos.2 (hc j); have haj := abs_pos.2 ha; positivity
/-- Budget constraint identity `\sum_{j \in \mathcal{E}(x)} c_j n_j^\star = n`. -/
theorem optimalSampleSize_budget_eq {E : Finset (Fin p_e)} {aExp v c : E → ℝ} (ha : ∃ j : E,
    aExp j ≠ 0) (hv : ∀ j, 0 < v j) (hc : ∀ j, 0 < c j) (n : ℝ) :
    ∑ j : E, c j * optimalSampleSize aExp v c n j = n := by
  obtain ⟨j₀, hj₀⟩ := ha
  have hsum_pos : 0 < ∑ k : E, |aExp k| * v k * √(c k) := lt_of_lt_of_le (mul_pos (mul_pos
    (abs_pos.2 hj₀) (hv j₀)) (Real.sqrt_pos.2 (hc j₀))) (Finset.single_le_sum (fun k _ ↦ mul_nonneg
      (mul_nonneg (abs_nonneg _) (hv k).le) (Real.sqrt_nonneg _)) (Finset.mem_univ j₀))
  have hterm : ∀ j : E, c j * optimalSampleSize aExp v c n j = n * (|aExp j| * v j * √(c j)) /
      ∑ k : E, |aExp k| * v k * √(c k) := fun j ↦ by
    unfold optimalSampleSize; have hsqrt_ne : √(c j) ≠ 0 := (Real.sqrt_pos.2 (hc j)).ne'
    calc c j * (n * (|aExp j| * v j / √(c j)) / ∑ k : E, |aExp k| * v k * √(c k)) =
          (√(c j) * √(c j)) * (n * (|aExp j| * v j / √(c j))) /
            ∑ k : E, |aExp k| * v k * √(c k) := by rw [Real.mul_self_sqrt (hc j).le, mul_div_assoc']
      _ = n * (|aExp j| * v j * √(c j)) / ∑ k : E, |aExp k| * v k * √(c k) := by field_simp
  simp_rw [hterm, ← Finset.sum_div, ← Finset.mul_sum]; exact mul_div_cancel_right₀ n hsum_pos.ne'
/-- Cauchy–Schwarz experimental variance lower bound under
`\sum_{j \in \mathcal{E}(x)} c_j n_j \le n`. -/
theorem variance_ge_optimalSampleSizeVar {E : Finset (Fin p_e)} (aExp : E → ℝ) {v c nAlloc : E → ℝ}
    (hc : ∀ j, 0 < c j) (hnAlloc_nn : ∀ j, 0 ≤ nAlloc j) (hnAlloc_pos : ∀ j, aExp j ≠ 0 →
      0 < nAlloc j) {n : ℝ} (hn : 0 < n) (hbudget : ∑ j : E, c j * nAlloc j ≤ n) :
    (∑ j : E, |aExp j| * v j * √(c j)) ^ 2 / n ≤ ∑ j : E, aExp j ^ 2 * (v j ^ 2 / nAlloc j) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.univ : Finset E)
    (fun j ↦ |aExp j| * v j / √(nAlloc j)) (fun j ↦ √(c j * nAlloc j))
  rw [Finset.sum_congr rfl fun j _ ↦ show (|aExp j| * v j / √(nAlloc j)) * √(c j * nAlloc j) =
      |aExp j| * v j * √(c j) by by_cases ha : aExp j = 0 <;> [simp [ha];
        (have h1 : √(nAlloc j) ≠ 0 := (Real.sqrt_pos.2 (hnAlloc_pos j ha)).ne'
         rw [Real.sqrt_mul (hc j).le]; field_simp)],
    Finset.sum_congr rfl fun j _ ↦ show (|aExp j| * v j / √(nAlloc j)) ^ 2 = aExp j ^ 2 *
      (v j ^ 2 / nAlloc j) by by_cases ha : aExp j = 0 <;> [simp [ha];
        (rw [div_pow, mul_pow, sq_abs, Real.sq_sqrt (hnAlloc_pos j ha).le]; ring)],
    Finset.sum_congr rfl fun j _ ↦ Real.sq_sqrt (mul_nonneg (hc j).le (hnAlloc_nn j))] at hcs
  exact (div_le_iff₀ hn).2 (hcs.trans (mul_le_mul_of_nonneg_left hbudget (Finset.sum_nonneg
    fun j _ ↦ mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (hnAlloc_nn j)))))
/-- Exact experimental variance attainment at `optimalSampleSize`. -/
theorem variance_optimalSampleSize_eq {E : Finset (Fin p_e)} (aExp : E → ℝ) {v c : E → ℝ}
    (hv : ∀ j, 0 < v j) (hc : ∀ j, 0 < c j) {n : ℝ} (hn : 0 < n) : ∑ j : E, aExp j ^ 2 *
      (v j ^ 2 / optimalSampleSize aExp v c n j) = (∑ j : E, |aExp j| * v j * √(c j)) ^ 2 / n := by
  let D : ℝ := ∑ k : E, |aExp k| * v k * √(c k)
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun k _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _)
      (hv k).le) (Real.sqrt_nonneg _) : 0 ≤ D) with hD0 | _
  · have ha0 : ∀ j : E, aExp j = 0 := fun j ↦ by
      have hzero := (Finset.sum_eq_zero_iff_of_nonneg (s := Finset.univ) (f := fun k : E ↦
        |aExp k| * v k * √(c k)) fun k _ ↦ mul_nonneg (mul_nonneg (abs_nonneg _) (hv k).le)
        (Real.sqrt_nonneg _)).1 hD0.symm j (Finset.mem_univ j)
      rcases (by simpa [mul_assoc] using hzero : aExp j = 0 ∨ v j = 0 ∨ √(c j) = 0) with h | h | h
      · exact h
      · exact absurd h (hv j).ne'
      · exact absurd h (Real.sqrt_pos.2 (hc j)).ne'
    rw [show ∑ j : E, |aExp j| * v j * √(c j) = 0 from hD0.symm]; simp [ha0]
  · have hterm : ∀ j : E, aExp j ^ 2 * (v j ^ 2 / optimalSampleSize aExp v c n j) =
        (|aExp j| * v j * √(c j)) * D / n := fun j ↦ by
      by_cases ha : aExp j = 0 <;> [simp [ha];
        (unfold optimalSampleSize; rw [← sq_abs (aExp j)]
         have h1 : √(c j) ≠ 0 := (Real.sqrt_pos.2 (hc j)).ne'
         have h2 : v j ≠ 0 := (hv j).ne'; have h3 : |aExp j| ≠ 0 := (abs_pos.2 ha).ne'
         change |aExp j| ^ 2 * (v j ^ 2 / (n * (|aExp j| * v j / √(c j)) / D)) =
           |aExp j| * v j * √(c j) * D / n; field_simp)]
    simp_rw [hterm, ← Finset.sum_div, ← Finset.sum_mul]; change D * D / n = D ^ 2 / n; rw [sq]
/-- Block-diagonal covariance matrix `\mathrm{diag}(\Sigma_{\mathrm{obs}}, v_j^2 / n_j)`. -/
@[reducible] noncomputable def blockExpCov {E : Finset (Fin p_e)} (Sigma_obs : Matrix (Fin p_o)
    (Fin p_o) ℝ) (v nAlloc : E → ℝ) : Matrix (Fin p_o ⊕ E) (Fin p_o ⊕ E) ℝ :=
  Matrix.fromBlocks Sigma_obs 0 0 (Matrix.diagonal fun j : E ↦ v j ^ 2 / nAlloc j)
/-- Experiment design induced by `blockExpCov` for sample allocation `nAlloc`. -/
@[reducible] noncomputable def blockExpDesign {E : Finset (Fin p_e)} (Sigma_obs : Matrix (Fin p_o)
    (Fin p_o) ℝ) (v nAlloc : E → ℝ) : ExperimentDesign p_o p_e :=
  ⟨E, blockExpCov Sigma_obs v nAlloc⟩
/-- Exact decomposition of `alphaVar` on `blockExpDesign`. -/
theorem alphaVar_blockExpDesign_eq {E : Finset (Fin p_e)} (Sigma_obs : Matrix (Fin p_o)
    (Fin p_o) ℝ) (v nAlloc : E → ℝ) (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) : alphaVar
      (blockExpDesign Sigma_obs v nAlloc).cov a = (obsPart a).ofLp ⬝ᵥ (Sigma_obs *ᵥ
      (obsPart a).ofLp) + ∑ j : E, (expPart a j) ^ 2 * (v j ^ 2 / nAlloc j) := by
  rw [alphaVar_def]; simp only [dotProduct, mulVec, Fintype.sum_sum_type,
    Matrix.fromBlocks_apply₁₁, Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁,
    Matrix.fromBlocks_apply₂₂, Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add, Matrix.diagonal_apply, obsPart_apply, expPart_apply]
  congr 1; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Finset.sum_eq_single j (fun k _ hk ↦ by simp [Ne.symm hk]) (by simp)]
  simp only [↓reduceIte]; ring

end SampleAllocation

section LinearRegretEpigraph

variable {p_o p p_e : ℕ}

/-- Sample-size-optimized variance functional `\alpha_x(a)`. -/
noncomputable def alphaAlloc {E : Finset (Fin p_e)} (Sigma_obs : Matrix (Fin p_o) (Fin p_o) ℝ)
    (v c : E → ℝ) (n : ℝ) (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) : ℝ :=
  (obsPart a).ofLp ⬝ᵥ (Sigma_obs *ᵥ (obsPart a).ofLp) +
    (∑ j : E, |expPart a j| * v j * √(c j)) ^ 2 / n
lemma alphaAlloc_nonneg {E : Finset (Fin p_e)} {Sigma_obs : Matrix (Fin p_o) (Fin p_o) ℝ}
    (hSigma : Sigma_obs.PosSemidef) (v c : E → ℝ) {n : ℝ} (hn : 0 ≤ n)
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) : 0 ≤ alphaAlloc Sigma_obs v c n a :=
  add_nonneg (by simpa only [star_trivial] using hSigma.dotProduct_mulVec_nonneg (obsPart a).ofLp)
    (div_nonneg (sq_nonneg _) hn)
theorem alphaVar_blockExpDesign_optimalSampleSize_eq {E : Finset (Fin p_e)}
    (Sigma_obs : Matrix (Fin p_o) (Fin p_o) ℝ) {v c : E → ℝ} (hv : ∀ j, 0 < v j)
    (hc : ∀ j, 0 < c j) {n : ℝ} (hn : 0 < n) (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    alphaVar (blockExpDesign Sigma_obs v (optimalSampleSize (expPart a) v c n)).cov a =
      alphaAlloc Sigma_obs v c n a := by
  rw [alphaVar_blockExpDesign_eq, variance_optimalSampleSize_eq (expPart a) hv hc hn]; rfl
theorem alphaAlloc_le_alphaVar_blockExpDesign {E : Finset (Fin p_e)}
    (Sigma_obs : Matrix (Fin p_o) (Fin p_o) ℝ) {v c nAlloc : E → ℝ} (hc : ∀ j, 0 < c j)
    (hnAlloc_nn : ∀ j, 0 ≤ nAlloc j) (a : EuclideanSpace ℝ (Fin p_o ⊕ E))
    (hnAlloc_pos : ∀ j, expPart a j ≠ 0 → 0 < nAlloc j) {n : ℝ} (hn : 0 < n)
    (hbudget : ∑ j : E, c j * nAlloc j ≤ n) :
    alphaAlloc Sigma_obs v c n a ≤ alphaVar (blockExpDesign Sigma_obs v nAlloc).cov a := by
  unfold alphaAlloc; rw [alphaVar_blockExpDesign_eq]
  gcongr; exact variance_ge_optimalSampleSizeVar (expPart a) hc hnAlloc_nn hnAlloc_pos hn hbudget
/-- Weighted `\ell_1`-squared bias sensitivity functional
`\beta_\kappa(a) = (\sum_{\ell=1}^{p_o} \kappa_\ell |a_\ell^{\mathrm{obs}}|)^2`. -/
def betaWeighted (κ : Fin p_o → ℝ) {E : Finset (Fin p_e)}
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) : ℝ := (∑ ℓ : Fin p_o, κ ℓ * |obsPart a ℓ|) ^ 2
lemma betaWeighted_nonneg (κ : Fin p_o → ℝ) {E : Finset (Fin p_e)}
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) : 0 ≤ betaWeighted κ a := sq_nonneg _
theorem betaSens_weightedRectUncertaintySet_eq (p_o : ℕ) (κ : Fin p_o → ℝ) (hκ : ∀ ℓ, 0 ≤ κ ℓ)
    {E : Finset (Fin p_e)} (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) :
    betaSens (weightedRectUncertaintySet p_o κ hκ) a = betaWeighted κ a := by
  rw [betaSens_def, dualSeminormSq_weightedRectUncertaintySet p_o κ hκ (obsPart a)]; rfl
private lemma sum_weighted_abs_le {ι : Type*} [Fintype ι] {x z w : ι → ℝ}
    (hw : ∀ i, 0 ≤ w i) (hxz : ∀ i, x i ≤ z i ∧ -x i ≤ z i) :
    (∑ i : ι, w i * |x i|) ^ 2 ≤ (∑ i : ι, w i * z i) ^ 2 :=
  pow_le_pow_left₀ (Finset.sum_nonneg fun i _ ↦ mul_nonneg (hw i) (abs_nonneg _))
    (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (abs_le.2 ⟨by linarith [(hxz i).2], (hxz i).1⟩) (hw i)) 2

/-- Epigraph feasibility predicate for the conic linear-regret optimization program. -/
def IsLinearRegretEpigraphFeasible {E : Finset (Fin p_e)}
    (Sigma_obs : Matrix (Fin p_o) (Fin p_o) ℝ) (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (ω : EuclideanSpace ℝ (Fin p)) (v c : E → ℝ) (κ : Fin p_o → ℝ) (n αStar βStar : ℝ)
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) (r : E → ℝ) (z : Fin p_o → ℝ) (t : ℝ) : Prop :=
  Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp ∧ 0 ≤ t ∧ (obsPart a).ofLp ⬝ᵥ (Sigma_obs *ᵥ (obsPart a).ofLp) +
    (∑ j : E, r j * v j * √(c j)) ^ 2 / n ≤ t * αStar ∧
  (∑ ℓ : Fin p_o, κ ℓ * z ℓ) ^ 2 ≤ t * βStar ∧
  (∀ j : E, expPart a j ≤ r j ∧ -expPart a j ≤ r j) ∧
  (∀ ℓ : Fin p_o, obsPart a ℓ ≤ z ℓ ∧ -obsPart a ℓ ≤ z ℓ)

/-- Exact epigraph equivalence for minimax linear regret. -/
theorem linearRegret_epigraph_iff {E : Finset (Fin p_e)}
    (Sigma_obs : Matrix (Fin p_o) (Fin p_o) ℝ) (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (ω : EuclideanSpace ℝ (Fin p)) {v c : E → ℝ} (hv : ∀ j, 0 ≤ v j) (_hc : ∀ j, 0 ≤ c j)
    {κ : Fin p_o → ℝ} (hκ : ∀ ℓ, 0 ≤ κ ℓ) {n : ℝ} (hn : 0 < n) (αStar βStar : ℝ)
    (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) (t : ℝ) : (∃ (r : E → ℝ) (z : Fin p_o → ℝ),
      IsLinearRegretEpigraphFeasible Sigma_obs Λ_E ω v c κ n αStar βStar a r z t) ↔
      Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp ∧ 0 ≤ t ∧
        alphaAlloc Sigma_obs v c n a ≤ t * αStar ∧ betaWeighted κ a ≤ t * βStar := by
  refine ⟨fun ⟨r, z, hcal, ht, hα, hβ, hr, hz⟩ ↦
      ⟨hcal, ht, ?_, (sum_weighted_abs_le hκ hz).trans hβ⟩,
    fun ⟨hcal, ht, hα, hβ⟩ ↦ ⟨fun j ↦ |expPart a j|, fun ℓ ↦ |obsPart a ℓ|, hcal, ht, hα, hβ,
      fun j ↦ ⟨le_abs_self _, neg_le_abs _⟩, fun ℓ ↦ ⟨le_abs_self _, neg_le_abs _⟩⟩⟩
  have hsq' : (∑ j : E, |expPart a j| * v j * √(c j)) ^ 2 ≤
      (∑ j : E, r j * v j * √(c j)) ^ 2 := by
    have hle := sum_weighted_abs_le (x := (expPart a).ofLp) (z := r)
      (w := fun j : E ↦ v j * √(c j)) (fun j ↦ mul_nonneg (hv j) (Real.sqrt_nonneg (c j))) hr
    simpa only [mul_assoc, mul_comm, mul_left_comm] using hle
  have hdiv := div_le_div_of_nonneg_right hsq' hn.le; unfold alphaAlloc; linarith
theorem linearRegret_epigraph_ratio_iff {E : Finset (Fin p_e)} (Sigma_obs : Matrix (Fin p_o)
    (Fin p_o) ℝ) (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (ω : EuclideanSpace ℝ (Fin p))
    {v c : E → ℝ} (hv : ∀ j, 0 ≤ v j) (hc : ∀ j, 0 ≤ c j) {κ : Fin p_o → ℝ} (hκ : ∀ ℓ, 0 ≤ κ ℓ)
    {n αStar βStar : ℝ} (hn : 0 < n) (hα : 0 < αStar) (hβ : 0 < βStar) (a : EuclideanSpace ℝ
      (Fin p_o ⊕ E)) (t : ℝ) : (∃ (r : E → ℝ) (z : Fin p_o → ℝ), IsLinearRegretEpigraphFeasible
      Sigma_obs Λ_E ω v c κ n αStar βStar a r z t) ↔ Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp ∧ 0 ≤ t ∧
      max (alphaAlloc Sigma_obs v c n a / αStar) (betaWeighted κ a / βStar) ≤ t := by
  rw [linearRegret_epigraph_iff Sigma_obs Λ_E ω hv hc hκ hn αStar βStar a t,
    max_le_iff, div_le_iff₀ hα, div_le_iff₀ hβ]
theorem sInf_linearRegretEpigraph_eq {E : Finset (Fin p_e)} {Sigma_obs : Matrix (Fin p_o)
    (Fin p_o) ℝ} (hSigma : Sigma_obs.PosSemidef) (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (ω : EuclideanSpace ℝ (Fin p)) (hfeas : ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ E),
      Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp) {v c : E → ℝ} (hv : ∀ j, 0 ≤ v j) (hc : ∀ j, 0 ≤ c j)
    {κ : Fin p_o → ℝ} (hκ : ∀ ℓ, 0 ≤ κ ℓ) {n αStar βStar : ℝ} (hn : 0 < n) (hα : 0 < αStar)
    (hβ : 0 < βStar) : sInf { t : ℝ | ∃ (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) (r : E → ℝ)
      (z : Fin p_o → ℝ), IsLinearRegretEpigraphFeasible Sigma_obs Λ_E ω v c κ n αStar βStar a r z
      t } = sInf { m : ℝ | ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ E), Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp ∧
      m = max (alphaAlloc Sigma_obs v c n a / αStar) (betaWeighted κ a / βStar) } := by
  obtain ⟨a₀, ha₀⟩ := hfeas
  have hm_nn : ∀ a : EuclideanSpace ℝ (Fin p_o ⊕ E), 0 ≤ max (alphaAlloc Sigma_obs v c n a /
      αStar) (betaWeighted κ a / βStar) := fun a ↦
    le_max_of_le_left (div_nonneg (alphaAlloc_nonneg hSigma v c hn.le a) hα.le)
  have hS₂_bdd : BddBelow { m : ℝ | ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ E), Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp ∧
      m = max (alphaAlloc Sigma_obs v c n a / αStar) (betaWeighted κ a / βStar) } :=
    ⟨0, fun _ ⟨a, _, hr⟩ ↦ hr ▸ hm_nn a⟩
  have hS₁_bdd : BddBelow { t : ℝ | ∃ (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) (r : E → ℝ)
      (z : Fin p_o → ℝ), IsLinearRegretEpigraphFeasible Sigma_obs Λ_E ω v c κ n αStar βStar a r
      z t } := ⟨0, fun _ ⟨_, _, _, h⟩ ↦ h.2.1⟩
  obtain ⟨r₀, z₀, hrz₀⟩ := (linearRegret_epigraph_ratio_iff Sigma_obs Λ_E ω hv hc hκ hn hα hβ
    a₀ (max (alphaAlloc Sigma_obs v c n a₀ / αStar) (betaWeighted κ a₀ / βStar))).2
    ⟨ha₀, hm_nn a₀, le_rfl⟩
  exact le_antisymm (le_csInf ⟨_, a₀, ha₀, rfl⟩ fun m ⟨a, ha, hm⟩ ↦
      ((linearRegret_epigraph_ratio_iff Sigma_obs Λ_E ω hv hc hκ hn hα hβ a m).2
        ⟨ha, hm ▸ hm_nn a, hm ▸ le_rfl⟩).elim fun r ⟨z, hrz⟩ ↦ csInf_le hS₁_bdd ⟨a, r, z, hrz⟩)
    (le_csInf ⟨_, a₀, r₀, z₀, hrz₀⟩ fun t ⟨a, r, z, h⟩ ↦
      ((linearRegret_epigraph_ratio_iff Sigma_obs Λ_E ω hv hc hκ hn hα hβ a t).1 ⟨r, z, h⟩).elim
        fun ha ⟨_, hm⟩ ↦ (csInf_le hS₂_bdd ⟨a, ha, rfl⟩).trans hm)

end LinearRegretEpigraph

section ProfiledPosteriorGrid

variable {p_o p p_e : ℕ}

/-- Scalarized Bayes objective `(1 - λ) \alpha(n, a) + λ \beta_\kappa(a)` for fixed allocation
`n`. -/
noncomputable def profiledScalarizedObj {E : Finset (Fin p_e)}
    (Sigma_obs : Matrix (Fin p_o) (Fin p_o) ℝ) (v : E → ℝ) (κ : Fin p_o → ℝ) (lam : ℝ)
    (nAlloc : E → ℝ) (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) : ℝ := (1 - lam) * ((obsPart a).ofLp ⬝ᵥ
  (Sigma_obs *ᵥ (obsPart a).ofLp) + ∑ j : E, (expPart a j) ^ 2 * (v j ^ 2 / nAlloc j)) +
  lam * betaWeighted κ a
private lemma profiledScalarizedObj_bddBelow {E : Finset (Fin p_e)} {Sigma_obs : Matrix (Fin p_o)
    (Fin p_o) ℝ} (hSigma : Sigma_obs.PosSemidef) (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (ω : EuclideanSpace ℝ (Fin p)) (v : E → ℝ) (κ : Fin p_o → ℝ) {lam : ℝ} (hlam : lam ∈
    Set.Icc (0 : ℝ) 1) {nAlloc : E → ℝ} (hnAlloc : ∀ j, 0 ≤ nAlloc j) : BddBelow { val : ℝ | ∃ a :
      EuclideanSpace ℝ (Fin p_o ⊕ E), Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp ∧
      val = profiledScalarizedObj Sigma_obs v κ lam nAlloc a } := by
  refine ⟨0, fun _ ⟨a, _, hr⟩ ↦ ?_⟩
  have hq : 0 ≤ (obsPart a).ofLp ⬝ᵥ (Sigma_obs *ᵥ (obsPart a).ofLp) := by
    simpa only [star_trivial] using hSigma.dotProduct_mulVec_nonneg (obsPart a).ofLp
  exact hr ▸ add_nonneg (mul_nonneg (sub_nonneg.2 hlam.2) (add_nonneg hq
    (Finset.sum_nonneg fun j _ ↦ mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _)
      (hnAlloc j))))) (mul_nonneg hlam.1 (betaWeighted_nonneg κ a))
/-- Scalarized Bayes objective `(1 - λ) \alpha_x(a) + λ \beta_\kappa(a)` with optimal sample
allocation. -/
noncomputable def profiledOracleObj {E : Finset (Fin p_e)} (Sigma_obs : Matrix (Fin p_o) (Fin p_o)
    ℝ) (v c : E → ℝ) (κ : Fin p_o → ℝ) (lam n : ℝ) (a : EuclideanSpace ℝ (Fin p_o ⊕ E)) : ℝ :=
  (1 - lam) * alphaAlloc Sigma_obs v c n a + lam * betaWeighted κ a
private lemma profiledOracleObj_bddBelow {E : Finset (Fin p_e)} {Sigma_obs : Matrix (Fin p_o)
    (Fin p_o) ℝ} (hSigma : Sigma_obs.PosSemidef) (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (ω : EuclideanSpace ℝ (Fin p)) (v c : E → ℝ) (κ : Fin p_o → ℝ) {lam n : ℝ} (hlam : lam ∈
    Set.Icc (0 : ℝ) 1) (hn : 0 ≤ n) : BddBelow { val : ℝ | ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ E),
      Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp ∧ val = profiledOracleObj Sigma_obs v c κ lam n a } :=
  ⟨0, fun _ ⟨a, _, hr⟩ ↦ hr ▸ add_nonneg (mul_nonneg (sub_nonneg.2 hlam.2)
    (alphaAlloc_nonneg hSigma v c hn a)) (mul_nonneg hlam.1 (betaWeighted_nonneg κ a))⟩
lemma scalarized_risk_eq_one_sub_mul_riskCurve (B α β : ℝ) : let lam := B ^ 2 / (1 + B ^ 2)
    lam ∈ Set.Icc (0 : ℝ) 1 ∧ (1 - lam) * α + lam * β = (1 - lam) * (α + B ^ 2 * β) := by
  intro lam; have hden : 0 < 1 + B ^ 2 := by positivity
  exact ⟨⟨div_nonneg (sq_nonneg B) hden.le, (div_le_one hden).2 (by linarith)⟩,
    by dsimp only [lam]; field_simp; ring⟩
/-- Profiled scalarized posterior risk `F_x(\lambda, n_{\mathrm{alloc}})`. -/
noncomputable def profiledScalarizedRisk {E : Finset (Fin p_e)} (Sigma_obs : Matrix (Fin p_o)
    (Fin p_o) ℝ) (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (ω : EuclideanSpace ℝ (Fin p))
    (v : E → ℝ) (κ : Fin p_o → ℝ) (lam : ℝ) (nAlloc : E → ℝ) : ℝ := sInf { val : ℝ | ∃ a :
  EuclideanSpace ℝ (Fin p_o ⊕ E), Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp ∧
  val = profiledScalarizedObj Sigma_obs v κ lam nAlloc a }
/-- Profiled oracle posterior risk `\bar{F}_x(\lambda)`. -/
noncomputable def profiledOracleRisk {E : Finset (Fin p_e)} (Sigma_obs : Matrix (Fin p_o) (Fin p_o)
    ℝ) (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (ω : EuclideanSpace ℝ (Fin p)) (v c : E → ℝ)
    (κ : Fin p_o → ℝ) (lam n : ℝ) : ℝ := sInf { val : ℝ | ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ E),
  Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp ∧ val = profiledOracleObj Sigma_obs v c κ lam n a }
theorem profiledOracleRisk_zero {E : Finset (Fin p_e)} (Sigma_obs : Matrix (Fin p_o) (Fin p_o) ℝ)
    (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (ω : EuclideanSpace ℝ (Fin p)) (v c : E → ℝ)
    (κ : Fin p_o → ℝ) (n : ℝ) : profiledOracleRisk Sigma_obs Λ_E ω v c κ 0 n = sInf { val : ℝ |
      ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ E), Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp ∧
      val = alphaAlloc Sigma_obs v c n a } := by
  unfold profiledOracleRisk; congr 1; ext val; simp [profiledOracleObj]
theorem profiledOracleRisk_one {E : Finset (Fin p_e)} (Sigma_obs : Matrix (Fin p_o) (Fin p_o) ℝ)
    (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (ω : EuclideanSpace ℝ (Fin p)) (v c : E → ℝ)
    (κ : Fin p_o → ℝ) (n : ℝ) : profiledOracleRisk Sigma_obs Λ_E ω v c κ 1 n = sInf { val : ℝ |
      ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ E), Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp ∧
      val = betaWeighted κ a } := by
  unfold profiledOracleRisk; congr 1; ext val; simp [profiledOracleObj]
theorem profiledScalarizedRisk_one_eq_profiledOracleRisk_one {E : Finset (Fin p_e)}
    (Sigma_obs : Matrix (Fin p_o) (Fin p_o) ℝ) (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (ω : EuclideanSpace ℝ (Fin p)) (v c : E → ℝ) (κ : Fin p_o → ℝ) (n : ℝ) (nAlloc : E → ℝ) :
    profiledScalarizedRisk Sigma_obs Λ_E ω v κ 1 nAlloc = profiledOracleRisk Sigma_obs Λ_E ω v c κ
      1 n := by
  unfold profiledScalarizedRisk; rw [profiledOracleRisk_one]; congr 1; ext val
  simp [profiledScalarizedObj]
/-- Oracle lower bound `\bar{F}_x(\lambda) \le F_x(\lambda, n_{\mathrm{alloc}})`. -/
theorem profiledOracleRisk_le_profiledScalarizedRisk {E : Finset (Fin p_e)}
    {Sigma_obs : Matrix (Fin p_o) (Fin p_o) ℝ} (hSigma : Sigma_obs.PosSemidef)
    (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (ω : EuclideanSpace ℝ (Fin p))
    (hfeas : ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ E), Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp)
    {v c nAlloc : E → ℝ} (hc : ∀ j, 0 < c j) (hnAlloc_nn : ∀ j, 0 ≤ nAlloc j)
    (hnAlloc_pos : ∀ j, 0 < nAlloc j) (κ : Fin p_o → ℝ) {lam n : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hn : 0 < n) (hbudget : ∑ j : E, c j * nAlloc j ≤ n) :
    profiledOracleRisk Sigma_obs Λ_E ω v c κ lam n ≤
      profiledScalarizedRisk Sigma_obs Λ_E ω v κ lam nAlloc := by
  obtain ⟨a₀, ha₀⟩ := hfeas; unfold profiledOracleRisk profiledScalarizedRisk
  refine le_csInf ⟨_, a₀, ha₀, rfl⟩ fun _ ⟨a, ha, hr⟩ ↦ hr ▸ (csInf_le (profiledOracleObj_bddBelow
    hSigma Λ_E ω v c κ hlam hn.le) ⟨a, ha, rfl⟩).trans ?_
  dsimp only [profiledOracleObj, profiledScalarizedObj, alphaAlloc]
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.2 hlam.2
  have hvar := variance_ge_optimalSampleSizeVar (v := v) (expPart a) hc hnAlloc_nn
    (fun j _ ↦ hnAlloc_pos j) hn hbudget
  gcongr

/-- Equivalence between `\bar{F}_x(\lambda)` and the infimum of `F_x(\lambda, n_{\mathrm{alloc}})`
over strictly positive budget-feasible allocations `n_{\mathrm{alloc}}`. -/
theorem sInf_profiledScalarizedRisk_eq_profiledOracleRisk {E : Finset (Fin p_e)} [Nonempty E]
    {Sigma_obs : Matrix (Fin p_o) (Fin p_o) ℝ} (hSigma : Sigma_obs.PosSemidef)
    (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (ω : EuclideanSpace ℝ (Fin p))
    (hfeas : ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ E), Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp) {v c : E → ℝ}
    (hv : ∀ j, 0 < v j) (hc : ∀ j, 0 < c j) (κ : Fin p_o → ℝ) {lam n : ℝ}
    (hlam : lam ∈ Set.Icc (0 : ℝ) 1) (hn : 0 < n) :
    sInf { r : ℝ | ∃ nAlloc : E → ℝ, (∀ j, 0 < nAlloc j) ∧ ∑ j : E, c j * nAlloc j = n ∧
        r = profiledScalarizedRisk Sigma_obs Λ_E ω v κ lam nAlloc } =
      profiledOracleRisk Sigma_obs Λ_E ω v c κ lam n := by
  let S : Set ℝ := { r : ℝ | ∃ nAlloc : E → ℝ, (∀ j, 0 < nAlloc j) ∧
    ∑ j : E, c j * nAlloc j = n ∧ r = profiledScalarizedRisk Sigma_obs Λ_E ω v κ lam nAlloc }
  have hcard : (0 : ℝ) < (Fintype.card E : ℝ) := Nat.cast_pos.2 Fintype.card_pos
  let nBase : E → ℝ := fun j ↦ n / ((Fintype.card E : ℝ) * c j)
  have hnBase_pos : ∀ j, 0 < nBase j := fun j ↦ by have hcj := hc j; positivity
  have hnBase_budget : ∑ j : E, c j * nBase j = n := by
    have hterm : ∀ j : E, c j * nBase j = n / (Fintype.card E : ℝ) := fun j ↦ by
      dsimp only [nBase]; have hcj : c j ≠ 0 := (hc j).ne'; field_simp
    simp_rw [hterm, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]; field_simp
  have hle_S : ∀ r ∈ S, profiledOracleRisk Sigma_obs Λ_E ω v c κ lam n ≤ r :=
    fun r ⟨_, hnP, hbud, hr⟩ ↦ hr ▸ profiledOracleRisk_le_profiledScalarizedRisk hSigma Λ_E ω
      hfeas hc (fun j ↦ (hnP j).le) hnP κ hlam hn hbud.le
  have hS_bdd : BddBelow S := ⟨_, hle_S⟩
  refine le_antisymm ?_ (le_csInf ⟨_, nBase, hnBase_pos, hnBase_budget, rfl⟩ hle_S)
  refine le_of_forall_pos_lt_add fun δ hδ ↦ ?_; obtain ⟨a₀, ha₀⟩ := hfeas
  obtain ⟨_, ⟨a, ha, rfl⟩, ha_lt⟩ := (csInf_lt_iff (profiledOracleObj_bddBelow hSigma Λ_E ω v c κ
    hlam hn.le) ⟨_, a₀, ha₀, rfl⟩).1 (lt_add_of_pos_right _ (half_pos hδ))
  change _ < profiledOracleRisk Sigma_obs Λ_E ω v c κ lam n + δ / 2 at ha_lt
  by_cases hexp0 : ∀ j : E, expPart a j = 0
  · have hexp' : ∀ j : E, a.ofLp (Sum.inr j) = 0 := fun j ↦ by
      simpa [expPart_apply] using hexp0 j
    have hle_obj : profiledScalarizedRisk Sigma_obs Λ_E ω v κ lam nBase ≤
        profiledOracleObj Sigma_obs v c κ lam n a :=
      (csInf_le (profiledScalarizedObj_bddBelow hSigma Λ_E ω v κ hlam
        (fun j ↦ (hnBase_pos j).le)) ⟨a, ha, rfl⟩).trans_eq
        (by simp [profiledScalarizedObj, profiledOracleObj, alphaAlloc, hexp'])
    exact (csInf_le hS_bdd ⟨nBase, hnBase_pos, hnBase_budget, rfl⟩).trans_lt
      (hle_obj.trans_lt (by linarith))
  · push Not at hexp0; let nStar : E → ℝ := optimalSampleSize (expPart a) v c n
    have hnStar_nn : ∀ j, 0 ≤ nStar j := fun j ↦
      optimalSampleSize_nonneg (expPart a) (fun k ↦ (hv k).le) hn.le j
    have hnStar_budget := optimalSampleSize_budget_eq hexp0 hv hc n
    let V := ∑ j : E, (expPart a j) ^ 2 * (v j ^ 2 / nStar j)
    let ε := min (1 / 2 : ℝ) (δ / (4 * (V + 1)))
    let nAlloc : E → ℝ := fun j ↦ (1 - ε) * nStar j + ε * nBase j
    have hV_nonneg : 0 ≤ V := Finset.sum_nonneg fun j _ ↦
      mul_nonneg (sq_nonneg _) (div_nonneg (sq_nonneg _) (hnStar_nn j))
    have hε_pos : 0 < ε := lt_min (by norm_num) (by positivity)
    have h1ε_pos : 0 < 1 - ε := sub_pos.2 ((min_le_left _ _).trans_lt (by norm_num))
    have hnAlloc_pos : ∀ j, 0 < nAlloc j := fun j ↦ add_pos_of_nonneg_of_pos
      (mul_nonneg h1ε_pos.le (hnStar_nn j)) (mul_pos hε_pos (hnBase_pos j))
    have hnAlloc_budget : ∑ j : E, c j * nAlloc j = n := by
      simp_rw [nAlloc, nStar, mul_add, Finset.sum_add_distrib, mul_left_comm (c _),
        ← Finset.mul_sum, hnStar_budget, hnBase_budget]; ring
    have hvar_bound : ∑ j : E, (expPart a j) ^ 2 * (v j ^ 2 / nAlloc j) ≤ (1 - ε)⁻¹ * V := by
      rw [Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases haj : expPart a j = 0
      · rw [haj]; simp
      · exact (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sq_nonneg (v j))
          (mul_pos h1ε_pos (optimalSampleSize_pos haj hv hc hn)) (show (1 - ε) * nStar j ≤
            nAlloc j by dsimp only [nAlloc]; linarith [mul_pos hε_pos (hnBase_pos j)]))
          (sq_nonneg _)).trans_eq (by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring)
    have hinv_diff : (1 - ε)⁻¹ * V - V ≤ δ / 2 := by
      rw [show (1 - ε)⁻¹ * V - V = ε / (1 - ε) * V by field_simp; ring]
      have h1ε_ge : (1 / 2 : ℝ) ≤ 1 - ε := by linarith [min_le_left (1 / 2 : ℝ) (δ / (4 * (V + 1)))]
      exact (mul_le_mul_of_nonneg_right ((div_le_iff₀ h1ε_pos).2 (by nlinarith)) hV_nonneg).trans
        ((mul_le_mul (mul_le_mul_of_nonneg_left (min_le_right _ _) zero_le_two)
          (le_add_of_nonneg_right zero_le_one) hV_nonneg (by positivity)).trans_eq
          (by field_simp; ring))
    have hF_le : profiledScalarizedRisk Sigma_obs Λ_E ω v κ lam nAlloc ≤
        profiledOracleObj Sigma_obs v c κ lam n a + δ / 2 := by
      refine (csInf_le (profiledScalarizedObj_bddBelow hSigma Λ_E ω v κ hlam
        (fun j ↦ (hnAlloc_pos j).le)) ⟨a, ha, rfl⟩).trans ?_
      dsimp only [profiledScalarizedObj, profiledOracleObj, alphaAlloc]
      have h1lam_nn : 0 ≤ 1 - lam := sub_nonneg.2 hlam.2
      have hprod : (1 - lam) * ((1 - ε)⁻¹ * V - V) ≤ δ / 2 := (mul_le_mul (by linarith [hlam.1])
        hinv_diff (by nlinarith [show 1 ≤ (1 - ε)⁻¹ from (one_le_inv₀ h1ε_pos).2 (by linarith)])
        zero_le_one).trans_eq (one_mul _)
      rw [← variance_optimalSampleSize_eq (expPart a) hv hc hn]; nlinarith
    exact (csInf_le hS_bdd ⟨nAlloc, hnAlloc_pos, hnAlloc_budget, rfl⟩).trans_lt (by linarith)

/-- Epigraph feasibility predicate for the finite-grid profiled audience-regret program. -/
def IsProfiledGridEpigraphFeasible {E : Finset (Fin p_e)} {K : ℕ} (Sigma_obs : Matrix (Fin p_o)
    (Fin p_o) ℝ) (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (ω : EuclideanSpace ℝ (Fin p))
    (v : E → ℝ) (κ : Fin p_o → ℝ) (lam FStar : Fin (K + 1) → ℝ) (nAlloc : E → ℝ)
    (a : Fin (K + 1) → EuclideanSpace ℝ (Fin p_o ⊕ E)) (z : Fin (K + 1) → Fin p_o → ℝ) (r : ℝ) :
    Prop := (∀ k : Fin (K + 1), Λ_Eᵀ *ᵥ (a k).ofLp = ω.ofLp) ∧ (∀ k : Fin (K + 1), (1 - lam k) *
  ((obsPart (a k)).ofLp ⬝ᵥ (Sigma_obs *ᵥ (obsPart (a k)).ofLp) + ∑ j : E, (expPart (a k) j) ^ 2 *
    (v j ^ 2 / nAlloc j)) + lam k * (∑ ℓ : Fin p_o, κ ℓ * z k ℓ) ^ 2 ≤ r * FStar k) ∧
  (∀ k : Fin (K + 1), ∀ ℓ : Fin p_o, obsPart (a k) ℓ ≤ z k ℓ ∧ -obsPart (a k) ℓ ≤ z k ℓ) ∧ 1 ≤ r
/-- Exact epigraph equivalence for the finite-grid profiled audience-regret problem. -/
theorem profiledGrid_epigraph_iff {E : Finset (Fin p_e)} {K : ℕ} (Sigma_obs : Matrix (Fin p_o)
    (Fin p_o) ℝ) (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ) (ω : EuclideanSpace ℝ (Fin p))
    (v : E → ℝ) {κ : Fin p_o → ℝ} (hκ : ∀ ℓ, 0 ≤ κ ℓ) {lam : Fin (K + 1) → ℝ}
    (hlam : ∀ k, 0 ≤ lam k) (FStar : Fin (K + 1) → ℝ) (nAlloc : E → ℝ) (a : Fin (K + 1) →
      EuclideanSpace ℝ (Fin p_o ⊕ E)) (r : ℝ) : (∃ z : Fin (K + 1) → Fin p_o → ℝ,
      IsProfiledGridEpigraphFeasible Sigma_obs Λ_E ω v κ lam FStar nAlloc a z r) ↔
      (∀ k : Fin (K + 1), Λ_Eᵀ *ᵥ (a k).ofLp = ω.ofLp) ∧ (∀ k : Fin (K + 1), (1 - lam k) *
        ((obsPart (a k)).ofLp ⬝ᵥ (Sigma_obs *ᵥ (obsPart (a k)).ofLp) + ∑ j : E,
          (expPart (a k) j) ^ 2 * (v j ^ 2 / nAlloc j)) + lam k * betaWeighted κ (a k) ≤
        r * FStar k) ∧ 1 ≤ r :=
  ⟨fun ⟨z, hcal, hobj, hz, hr⟩ ↦ ⟨hcal, fun k ↦ by
      have hsq := mul_le_mul_of_nonneg_left (sum_weighted_abs_le hκ (hz k)) (hlam k)
      change lam k * betaWeighted κ (a k) ≤ _ at hsq; linarith [hobj k], hr⟩,
    fun ⟨hcal, hobj, hr⟩ ↦ ⟨fun k ℓ ↦ |obsPart (a k) ℓ|, hcal, hobj,
      fun k ℓ ↦ ⟨le_abs_self _, neg_le_abs _⟩, hr⟩⟩
/-- Equality between the finite-grid epigraph optimal value and profiled posterior grid regret. -/
theorem sInf_profiledGridEpigraph_eq {E : Finset (Fin p_e)} {K : ℕ} {Sigma_obs : Matrix (Fin p_o)
    (Fin p_o) ℝ} (hSigma : Sigma_obs.PosSemidef) (Λ_E : Matrix (Fin p_o ⊕ E) (Fin p) ℝ)
    (ω : EuclideanSpace ℝ (Fin p)) (hfeas : ∃ a : EuclideanSpace ℝ (Fin p_o ⊕ E),
      Λ_Eᵀ *ᵥ a.ofLp = ω.ofLp) {v c : E → ℝ} (hc : ∀ j, 0 < c j) {κ : Fin p_o → ℝ}
    (hκ : ∀ ℓ, 0 ≤ κ ℓ) {lam FStar : Fin (K + 1) → ℝ} (hlam : ∀ k, lam k ∈ Set.Icc (0 : ℝ) 1)
    (hFStar_pos : ∀ k, 0 < FStar k) {n : ℝ} (hn : 0 < n) (hFStar_le : ∀ k, FStar k ≤
      profiledOracleRisk Sigma_obs Λ_E ω v c κ (lam k) n) {nAlloc : E → ℝ}
    (hnAlloc_pos : ∀ j, 0 < nAlloc j) (hbudget : ∑ j : E, c j * nAlloc j ≤ n) :
    sInf { r : ℝ | ∃ (a : Fin (K + 1) → EuclideanSpace ℝ (Fin p_o ⊕ E))
        (z : Fin (K + 1) → Fin p_o → ℝ), IsProfiledGridEpigraphFeasible Sigma_obs Λ_E ω v κ lam
        FStar nAlloc a z r } = Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (K + 1) ↦
      profiledScalarizedRisk Sigma_obs Λ_E ω v κ (lam k) nAlloc / FStar k) := by
  let S : Set ℝ := { r : ℝ | ∃ (a : Fin (K + 1) → EuclideanSpace ℝ (Fin p_o ⊕ E))
    (z : Fin (K + 1) → Fin p_o → ℝ), IsProfiledGridEpigraphFeasible Sigma_obs Λ_E ω v κ lam FStar
    nAlloc a z r }
  let M : ℝ := Finset.univ.sup' Finset.univ_nonempty (fun k : Fin (K + 1) ↦
    profiledScalarizedRisk Sigma_obs Λ_E ω v κ (lam k) nAlloc / FStar k)
  have hS_bdd : BddBelow S := ⟨1, fun _ ⟨_, _, _, _, _, hr⟩ ↦ hr⟩; obtain ⟨a₀, ha₀⟩ := hfeas
  have hmem_add : ∀ ε : ℝ, 0 < ε → M + ε ∈ S := fun ε hε ↦ by
    have hk_exists : ∀ k : Fin (K + 1), ∃ ak : EuclideanSpace ℝ (Fin p_o ⊕ E),
        Λ_Eᵀ *ᵥ ak.ofLp = ω.ofLp ∧ profiledScalarizedObj Sigma_obs v κ (lam k) nAlloc ak <
          (M + ε) * FStar k := fun k ↦ (csInf_lt_iff (profiledScalarizedObj_bddBelow hSigma Λ_E ω
        v κ (hlam k) (fun j ↦ (hnAlloc_pos j).le)) ⟨_, a₀, ha₀, rfl⟩).1 (((div_le_iff₀
        (hFStar_pos k)).1 (Finset.le_sup' (fun k' : Fin (K + 1) ↦ profiledScalarizedRisk Sigma_obs
        Λ_E ω v κ (lam k') nAlloc / FStar k') (Finset.mem_univ k))).trans_lt
        (mul_lt_mul_of_pos_right (lt_add_of_pos_right M hε) (hFStar_pos k))) |>
        fun ⟨_, ⟨ak, hak, rfl⟩, h⟩ ↦ ⟨ak, hak, h⟩
    choose a hak hobj using hk_exists
    have h1_le_M : 1 ≤ M := ((one_le_div (hFStar_pos 0)).2 ((hFStar_le 0).trans
      (profiledOracleRisk_le_profiledScalarizedRisk hSigma Λ_E ω ⟨a₀, ha₀⟩ hc
        (fun j ↦ (hnAlloc_pos j).le) hnAlloc_pos κ (hlam 0) hn hbudget))).trans
      (Finset.le_sup' (fun k : Fin (K + 1) ↦ profiledScalarizedRisk Sigma_obs Λ_E ω v κ
        (lam k) nAlloc / FStar k) (Finset.mem_univ (0 : Fin (K + 1))))
    obtain ⟨z, hz⟩ := (profiledGrid_epigraph_iff Sigma_obs Λ_E ω v hκ
      (fun k ↦ (hlam k).1) FStar nAlloc a (M + ε)).2 ⟨hak, fun k ↦ (hobj k).le, by linarith⟩
    exact ⟨a, z, hz⟩
  refine le_antisymm (le_of_forall_pos_lt_add fun ε hε ↦
      (csInf_le hS_bdd (hmem_add (ε / 2) (half_pos hε))).trans_lt (by linarith))
    (le_csInf ⟨M + 1, hmem_add 1 zero_lt_one⟩ fun r ⟨a, z, hfeas_r⟩ ↦ by
      obtain ⟨hak, hobj, _⟩ := (profiledGrid_epigraph_iff Sigma_obs Λ_E ω v hκ
        (fun k ↦ (hlam k).1) FStar nAlloc a r).1 ⟨z, hfeas_r⟩
      exact Finset.sup'_le Finset.univ_nonempty _ fun k _ ↦ (div_le_iff₀ (hFStar_pos k)).2
        ((csInf_le (profiledScalarizedObj_bddBelow hSigma Λ_E ω v κ (hlam k)
          (fun j ↦ (hnAlloc_pos j).le)) ⟨a k, hak k, rfl⟩).trans (hobj k)))
end ProfiledPosteriorGrid
end OptimizationRoutines
/-! ### Kenya general-equilibrium cash-transfer schooling model -/
section KenyaGEModel
/-- Stylized household schooling utility
`U(C, S, t, \varepsilon) = \xi_3 C + \xi_1 C S + (\xi_2 - \xi_3 - \xi_1) t S + \xi_4 S +
S \varepsilon` in the Kenya conditional cash-transfer model. -/
def kenyaSchoolUtility (ξ₁ ξ₂ ξ₃ ξ₄ C S t ε : ℝ) : ℝ :=
  ξ₃ * C + ξ₁ * (C * S) + (ξ₂ - ξ₃ - ξ₁) * (t * S) + ξ₄ * S + S * ε
/-- Enrollment shock threshold `Z(Y, W, t) = \xi_3 W - \xi_1 Y - \xi_2 t - \xi_4`. -/
def kenyaEnrollmentThreshold (ξ₁ ξ₂ ξ₃ ξ₄ Y W t : ℝ) : ℝ := ξ₃ * W - ξ₁ * Y - ξ₂ * t - ξ₄
/-- Exact enrollment threshold equivalence
`U(Y + t, 1, t, \varepsilon) > U(Y + W, 0, 0, 0) \iff \varepsilon > Z(Y, W, t)`. -/
theorem kenyaSchoolUtility_enrollment_iff (ξ₁ ξ₂ ξ₃ ξ₄ Y W t ε : ℝ) :
    kenyaSchoolUtility ξ₁ ξ₂ ξ₃ ξ₄ (Y + t) 1 t ε >
      kenyaSchoolUtility ξ₁ ξ₂ ξ₃ ξ₄ (Y + W) 0 0 0 ↔
      ε > kenyaEnrollmentThreshold ξ₁ ξ₂ ξ₃ ξ₄ Y W t := by
  simp only [kenyaSchoolUtility, kenyaEnrollmentThreshold]; constructor <;> intro h <;> linarith

/-- Enrollment probability identity `P(S = 1 \mid Y, W, t) = D(-Z(Y, W, t))` for a symmetric,
atomless utility shock distribution `\mu` on `\mathbb{R}`. -/
theorem kenyaEnrollmentProb_eq (μ : Measure ℝ)
    (hsymm : μ.map Neg.neg = μ) (ξ₁ ξ₂ ξ₃ ξ₄ Y W t : ℝ)
    (hcont : μ { -kenyaEnrollmentThreshold ξ₁ ξ₂ ξ₃ ξ₄ Y W t } = 0) :
    μ.real { ε : ℝ | kenyaSchoolUtility ξ₁ ξ₂ ξ₃ ξ₄ (Y + t) 1 t ε >
        kenyaSchoolUtility ξ₁ ξ₂ ξ₃ ξ₄ (Y + W) 0 0 0 } =
      μ.real { ε : ℝ | ε ≤ -kenyaEnrollmentThreshold ξ₁ ξ₂ ξ₃ ξ₄ Y W t } := by
  let z := kenyaEnrollmentThreshold ξ₁ ξ₂ ξ₃ ξ₄ Y W t
  have hset_eq : { ε : ℝ | kenyaSchoolUtility ξ₁ ξ₂ ξ₃ ξ₄ (Y + t) 1 t ε >
      kenyaSchoolUtility ξ₁ ξ₂ ξ₃ ξ₄ (Y + W) 0 0 0 } = { ε : ℝ | z < ε } :=
    Set.ext fun ε ↦ kenyaSchoolUtility_enrollment_iff ξ₁ ξ₂ ξ₃ ξ₄ Y W t ε
  have hmap : μ { ε : ℝ | z < ε } = μ (Set.Iio (-z)) := by
    rw [show { ε : ℝ | z < ε } = Neg.neg ⁻¹' Set.Iio (-z) by ext ε; simp,
      ← Measure.map_apply measurable_neg measurableSet_Iio, hsymm]
  have hmeas_union : μ { ε : ℝ | ε ≤ -z } = μ (Set.Iio (-z)) := by
    have hsub : { ε : ℝ | ε ≤ -z } ⊆ Set.Iio (-z) ∪ ({ -z } : Set ℝ) := fun ε hε ↦
      lt_or_eq_of_le hε
    exact le_antisymm ((measure_mono hsub).trans ((measure_union_le _ _).trans_eq
      (by rw [hcont, add_zero]))) (measure_mono fun ε hε ↦ le_of_lt hε)
  rw [hset_eq, Measure.real_def, Measure.real_def, hmap, hmeas_union]

/-- Baseline ratio `\kappa_0 = (1 - S_0) / W_0` in the Kenya general-equilibrium model. -/
noncomputable def kenyaBaselineRatio (S₀ W₀ : ℝ) : ℝ := (1 - S₀) / W₀
/-- General-equilibrium wage response derivative
`w_0(\theta) = (\theta_2 + \theta_4 \theta_1) / (\kappa_0 e^{\theta_5} - \theta_3)` at `t = 0`. -/
noncomputable def kenyaWageDerivative (κ₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  (θ 1 + θ 3 * θ 0) / (κ₀ * Real.exp (θ 4) - θ 2)
/-- General-equilibrium marginal schooling attendance estimand
`\tau(\theta) = \theta_2 + \theta_4 \theta_1 + w_0(\theta) \theta_3`. -/
noncomputable def kenyaGEStimand (κ₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  θ 1 + θ 3 * θ 0 + kenyaWageDerivative κ₀ θ * θ 2
/-- Closed-form rational-exponential identity
`\tau(\theta) = \kappa_0 e^{\theta_5} (\theta_2 + \theta_4 \theta_1) /
(\kappa_0 e^{\theta_5} - \theta_3)`. -/
theorem kenyaGEStimand_eq (κ₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 5))
    (hden : κ₀ * Real.exp (θ 4) - θ 2 ≠ 0) : kenyaGEStimand κ₀ θ =
      κ₀ * Real.exp (θ 4) * (θ 1 + θ 3 * θ 0) / (κ₀ * Real.exp (θ 4) - θ 2) := by
  unfold kenyaGEStimand kenyaWageDerivative; field_simp; ring

/-- Structural parameter correspondence connecting `(\delta_0, \xi_1, \xi_2, \xi_3, y_0, \zeta,
S_0, W_0)` to `kenyaWageDerivative` and `kenyaGEStimand`. -/
theorem kenyaGEStimand_of_structural (δ₀ ξ₁ ξ₂ ξ₃ y₀ ζ S₀ W₀ : ℝ) (hζ : 0 < ζ)
    (hden : δ₀ * ξ₃ + ζ * kenyaBaselineRatio S₀ W₀ ≠ 0) :
    let θ : EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (fun i : Fin 5 ↦ match i with
      | ⟨0, _⟩ => δ₀ * ξ₁ | ⟨1, _⟩ => δ₀ * ξ₂ | ⟨2, _⟩ => -(δ₀ * ξ₃)
      | ⟨3, _⟩ => y₀ | ⟨4, _⟩ => Real.log ζ)
    let w₀ : ℝ := δ₀ * (ξ₂ + ξ₁ * y₀) / (δ₀ * ξ₃ + ζ * kenyaBaselineRatio S₀ W₀)
    kenyaBaselineRatio S₀ W₀ * Real.exp (θ 4) - θ 2 ≠ 0 ∧
      kenyaWageDerivative (kenyaBaselineRatio S₀ W₀) θ = w₀ ∧
      kenyaGEStimand (kenyaBaselineRatio S₀ W₀) θ = δ₀ * (ξ₂ + ξ₁ * y₀ - ξ₃ * w₀) := by
  intro θ w₀
  have hden' : kenyaBaselineRatio S₀ W₀ * Real.exp (θ 4) - θ 2 ≠ 0 := by
    change kenyaBaselineRatio S₀ W₀ * Real.exp (Real.log ζ) - -(δ₀ * ξ₃) ≠ 0
    rw [Real.exp_log hζ]; simpa [add_comm, mul_comm, sub_eq_add_neg] using hden
  have hw₀_eq : kenyaWageDerivative (kenyaBaselineRatio S₀ W₀) θ = w₀ := by
    change (δ₀ * ξ₂ + y₀ * (δ₀ * ξ₁)) /
      (kenyaBaselineRatio S₀ W₀ * Real.exp (Real.log ζ) - -(δ₀ * ξ₃)) = w₀
    rw [Real.exp_log hζ]; dsimp only [w₀]; ring_nf
  refine ⟨hden', hw₀_eq, ?_⟩
  change δ₀ * ξ₂ + y₀ * (δ₀ * ξ₁) + kenyaWageDerivative (kenyaBaselineRatio S₀ W₀) θ *
    -(δ₀ * ξ₃) = _
  rw [hw₀_eq]; ring
/-- Exact `i`-th partial derivative `\partial \tau(\theta) / \partial \theta_i` of the Kenya
general-equilibrium estimand for `i \in \{0, 1, 2, 3, 4\}`. -/
noncomputable def kenyaGEStimandPartial (κ₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 5)) (i : Fin 5) : ℝ :=
  let den := κ₀ * Real.exp (θ 4) - θ 2; let e := κ₀ * Real.exp (θ 4)
  match i with
  | ⟨0, _⟩ => e * θ 3 / den | ⟨1, _⟩ => e / den | ⟨2, _⟩ => e * (θ 1 + θ 3 * θ 0) / den ^ 2
  | ⟨3, _⟩ => e * θ 0 / den | ⟨4, _⟩ => -(e * θ 2 * (θ 1 + θ 3 * θ 0) / den ^ 2)
/-- Analytical gradient vector `\nabla \tau(\theta) \in \mathbb{R}^5`. -/
noncomputable def kenyaGEStimandGradient (κ₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) := WithLp.toLp 2 (kenyaGEStimandPartial κ₀ θ)
@[simp, grind =] lemma kenyaGEStimandGradient_apply (κ₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 5))
    (i : Fin 5) : kenyaGEStimandGradient κ₀ θ i = kenyaGEStimandPartial κ₀ θ i := rfl
/-- Analytical Fréchet derivative `D\tau(\theta) : \mathbb{R}^5 \to \mathbb{R}`. -/
noncomputable def kenyaGEStimandFDeriv (κ₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 5)) :
    EuclideanSpace ℝ (Fin 5) →L[ℝ] ℝ := innerSL ℝ (kenyaGEStimandGradient κ₀ θ)
/-- Exact Fréchet differentiability of `kenyaGEStimand` wherever
`\kappa_0 e^{\theta_5} - \theta_3 \neq 0`. -/
theorem kenyaGEStimand_hasFDerivAt (κ₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 5))
    (hden : κ₀ * Real.exp (θ 4) - θ 2 ≠ 0) :
    HasFDerivAt (kenyaGEStimand κ₀) (kenyaGEStimandFDeriv κ₀ θ) θ := by
  let p := EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 5)
  have hexp := ((p 4).hasFDerivAt (x := θ)).exp.const_mul κ₀
  have hnum := hexp.mul
    (((p 1).hasFDerivAt (x := θ)).add (((p 3).hasFDerivAt (x := θ)).mul
      ((p 0).hasFDerivAt (x := θ))))
  have hmul : HasFDerivAt _ (kenyaGEStimandFDeriv κ₀ θ) θ :=
    (hnum.mul ((hasDerivAt_inv hden).comp_hasFDerivAt θ
      (hexp.sub ((p 2).hasFDerivAt (x := θ))))).congr_fderiv
      (by ext v; simp only [add_apply, smul_apply, sub_apply, Function.comp_apply, Pi.sub_apply,
            Pi.mul_apply, Pi.add_apply, smul_eq_mul, kenyaGEStimandFDeriv, innerSL_apply_apply,
            PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Fin.sum_univ_five,
            kenyaGEStimandGradient_apply, kenyaGEStimandPartial, p, PiLp.proj_apply]
          field_simp; ring)
  refine hmul.congr_of_eventuallyEq ((((continuous_const.mul (Real.continuous_exp.comp
    (p 4).continuous)).sub (p 2).continuous).continuousAt.eventually_ne hden).mono fun x hx ↦ ?_)
  change kenyaGEStimand κ₀ x =
    κ₀ * Real.exp (x 4) * (x 1 + x 3 * x 0) * (κ₀ * Real.exp (x 4) - x 2)⁻¹
  rw [← div_eq_mul_inv, kenyaGEStimand_eq κ₀ x hx]
/-- Exact gradient identity
`\nabla \tau(\theta) = \mathrm{kenyaGEStimandGradient}(\kappa_0, \theta)`. -/
theorem kenyaGEStimand_gradient_eq (κ₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 5))
    (hden : κ₀ * Real.exp (θ 4) - θ 2 ≠ 0) :
    gradient (kenyaGEStimand κ₀) θ = kenyaGEStimandGradient κ₀ θ :=
  (kenyaGEStimand_hasFDerivAt κ₀ θ hden).hasGradientAt.gradient.trans
    (LinearIsometryEquiv.symm_apply_apply _ _)
/-- Coordinate partial derivative `HasDerivAt` for each parameter `i \in \{0, 1, 2, 3, 4\}`. -/
theorem kenyaGEStimand_hasDerivAt_coord (κ₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 5))
    (hden : κ₀ * Real.exp (θ 4) - θ 2 ≠ 0) (i : Fin 5) :
    HasDerivAt (fun t : ℝ ↦ kenyaGEStimand κ₀ (WithLp.toLp 2 (Function.update θ.ofLp i t)))
      (kenyaGEStimandPartial κ₀ θ i) (θ i) := by
  let e_i : EuclideanSpace ℝ (Fin 5) := EuclideanSpace.single i (1 : ℝ)
  let γ : ℝ → EuclideanSpace ℝ (Fin 5) := fun t ↦ (θ - θ i • e_i) + t • e_i
  have hγ_eq : ∀ t : ℝ, WithLp.toLp 2 (Function.update θ.ofLp i t) = γ t := fun t ↦ by
    ext k; by_cases hk : k = i
    · subst hk; simp [γ, e_i]
    · simp [γ, e_i, hk]
  have hγ_at : γ (θ i) = θ := by ext k; simp [γ]
  have hf := kenyaGEStimand_hasFDerivAt κ₀ θ hden; rw [← hγ_at] at hf
  have hcomp := hf.comp_hasDerivAt (θ i)
    (by simpa [γ] using ((hasDerivAt_id (θ i)).smul_const e_i).const_add (θ - θ i • e_i))
  rw [show kenyaGEStimandFDeriv κ₀ (γ (θ i)) e_i = kenyaGEStimandPartial κ₀ θ i by
    rw [hγ_at]; unfold kenyaGEStimandFDeriv; rw [innerSL_apply_apply]; simp [e_i, PiLp.inner_apply]]
    at hcomp
  simpa only [Function.comp_def, hγ_eq] using hcomp
theorem kenyaGEStimand_partial_0 (κ₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 5)) (hden : κ₀ * Real.exp
    (θ 4) - θ 2 ≠ 0) : HasDerivAt (fun t : ℝ ↦ kenyaGEStimand κ₀ (WithLp.toLp 2 (Function.update
    θ.ofLp 0 t))) (κ₀ * Real.exp (θ 4) * θ 3 / (κ₀ * Real.exp (θ 4) - θ 2)) (θ 0) :=
  kenyaGEStimand_hasDerivAt_coord κ₀ θ hden 0
theorem kenyaGEStimand_partial_1 (κ₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 5)) (hden : κ₀ * Real.exp
    (θ 4) - θ 2 ≠ 0) : HasDerivAt (fun t : ℝ ↦ kenyaGEStimand κ₀ (WithLp.toLp 2 (Function.update
    θ.ofLp 1 t))) (κ₀ * Real.exp (θ 4) / (κ₀ * Real.exp (θ 4) - θ 2)) (θ 1) :=
  kenyaGEStimand_hasDerivAt_coord κ₀ θ hden 1
theorem kenyaGEStimand_partial_2 (κ₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 5)) (hden : κ₀ * Real.exp
    (θ 4) - θ 2 ≠ 0) : HasDerivAt (fun t : ℝ ↦ kenyaGEStimand κ₀ (WithLp.toLp 2 (Function.update
    θ.ofLp 2 t))) (κ₀ * Real.exp (θ 4) * (θ 1 + θ 3 * θ 0) / (κ₀ * Real.exp (θ 4) - θ 2) ^ 2)
    (θ 2) := kenyaGEStimand_hasDerivAt_coord κ₀ θ hden 2
theorem kenyaGEStimand_partial_3 (κ₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 5)) (hden : κ₀ * Real.exp
    (θ 4) - θ 2 ≠ 0) : HasDerivAt (fun t : ℝ ↦ kenyaGEStimand κ₀ (WithLp.toLp 2 (Function.update
    θ.ofLp 3 t))) (κ₀ * Real.exp (θ 4) * θ 0 / (κ₀ * Real.exp (θ 4) - θ 2)) (θ 3) :=
  kenyaGEStimand_hasDerivAt_coord κ₀ θ hden 3
theorem kenyaGEStimand_partial_4 (κ₀ : ℝ) (θ : EuclideanSpace ℝ (Fin 5)) (hden : κ₀ * Real.exp
    (θ 4) - θ 2 ≠ 0) : HasDerivAt (fun t : ℝ ↦ kenyaGEStimand κ₀ (WithLp.toLp 2 (Function.update
    θ.ofLp 4 t))) (-(κ₀ * Real.exp (θ 4) * θ 2 * (θ 1 + θ 3 * θ 0) / (κ₀ * Real.exp (θ 4) -
    θ 2) ^ 2)) (θ 4) := kenyaGEStimand_hasDerivAt_coord κ₀ θ hden 4
end KenyaGEModel
/-! ### Joint intended-domain non-vacuity witnesses (`p_o = p = p_e = 2`) -/
section IntendedDomainWitness

/-- Non-diagonal `2 \times 2` observational covariance matrix `[[2, 1/2], [1/2, 2]]`. -/
noncomputable def witnessObsCov : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦ if i = j then 2 else 1 / 2
lemma witnessObsCov_isHermitian : witnessObsCov.IsHermitian := by
  ext i j; simp only [Matrix.conjTranspose_apply, star_trivial, witnessObsCov, Matrix.of_apply]
  split_ifs with h1 h2 h2 <;> [rfl; exact absurd h1.symm h2; exact absurd h2.symm h1; rfl]
lemma witnessObsCov_quadForm_bounds (x : Fin 2 → ℝ) : (3 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) ≤
    x ⬝ᵥ (witnessObsCov *ᵥ x) ∧ x ⬝ᵥ (witnessObsCov *ᵥ x) ≤ (5 / 2 : ℝ) * (x 0 ^ 2 + x 1 ^ 2) := by
  rw [show x ⬝ᵥ (witnessObsCov *ᵥ x) = 2 * x 0 ^ 2 + x 0 * x 1 + 2 * x 1 ^ 2 by
    simp [dotProduct, mulVec, witnessObsCov, Fin.sum_univ_two]; ring]
  exact ⟨by nlinarith [sq_nonneg (x 0 + x 1)], by nlinarith [sq_nonneg (x 0 - x 1)]⟩
/-- Experimental outcome variance in the `p_o = p = p_e = 2` witness model. -/
def witnessExpVar (j : Fin 2) : ℝ := if j = 0 then 1 else 4
/-- Block-diagonal covariance matrix for experimental subset `E` in the witness model. -/
@[reducible] noncomputable def witnessCov (E : Finset (Fin 2)) : Matrix (Fin 2 ⊕ E) (Fin 2 ⊕ E) ℝ :=
  Matrix.fromBlocks witnessObsCov 0 0 (Matrix.diagonal fun j : E ↦ witnessExpVar j.1)
/-- Single-experiment design `j` in the witness model. -/
@[reducible] noncomputable def witnessDesign (j : Fin 2) : ExperimentDesign 2 2 :=
  ⟨{j}, witnessCov {j}⟩
/-- Feasible experimental design family in the witness model. -/
noncomputable def witnessDesignSet : Set (ExperimentDesign 2 2) := Set.range witnessDesign
/-- Admissible weight-matrix sets in the witness model. -/
noncomputable def witnessWeightSets : (d : ExperimentDesign 2 2) →
    Set (Matrix (Fin 2 ⊕ d.experiments) (Fin 2 ⊕ d.experiments) ℝ) := twoParamWeightSets
/-- Interior weight matrix at `w = 1 / 2` for design `j` in the witness model. -/
@[reducible] noncomputable def witnessInteriorWeight (j : Fin 2) : Matrix (Fin 2 ⊕ ({j} : Finset
    (Fin 2))) (Fin 2 ⊕ ({j} : Finset (Fin 2))) ℝ :=
  directWeightMatrix {j} (Function.update 1 j (1 / 2))
/-- Target parameter gradient vector `(2, -3)` in the witness model. -/
def witnessOmega : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then (2 : ℝ) else -3)
lemma witnessOmega_ne_zero : witnessOmega ≠ 0 := by
  intro h0; have : witnessOmega 0 = 0 := by simp [h0]
  linarith [show witnessOmega 0 = 2 from rfl]
/-- Linear target functional `θ ↦ ⟪witnessOmega, θ⟫` in the witness model. -/
noncomputable def witnessTarget (θ : EuclideanSpace ℝ (Fin 2)) : ℝ := ⟪witnessOmega, θ⟫
/-- Reported Gaussian law `\mathcal{N}(μ(θ, b), Σ_d)` in the witness model. -/
noncomputable def witnessReportedLaw (d : ExperimentDesign 2 2) (θ b : EuclideanSpace ℝ (Fin 2)) :
    Measure (EuclideanSpace ℝ (Fin 2 ⊕ d.experiments)) :=
  multivariateGaussian (meanVec directDesignMatrix d.experiments θ b) d.cov
/-- Reported estimator random variable `ε ↦ μ(θ, b) + ε` in the witness model. -/
def witnessReportedRV (d : ExperimentDesign 2 2) (θ b : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2 ⊕ d.experiments) → EuclideanSpace ℝ (Fin 2 ⊕ d.experiments) :=
  fun ε ↦ meanVec directDesignMatrix d.experiments θ b + ε
/-- Gaussian test prior `π` in `\Pi_1(\mathcal{C}_\infty)` for the witness model. -/
noncomputable def witnessPrior : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  gaussianTestPrior (p := 2) 1 1 (Matrix.vecMulVec (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))).ofLp
    (WithLp.toLp 2 (fun _ : Fin 2 ↦ (1 : ℝ))).ofLp)
lemma witness_isFeasibleDesignSet : IsFeasibleDesignSet directDesignMatrix witnessDesignSet := by
  refine ⟨⟨witnessDesign 0, 0, rfl⟩, 1, 4, 2, zero_lt_one, by norm_num, by norm_num, ?_⟩
  rintro d ⟨j, rfl⟩; obtain ⟨hinj, hbound⟩ := directDesignMatrix_singleton_injective_and_bound j
  have hquad : ∀ v : EuclideanSpace ℝ (Fin 2 ⊕ ({j} : Finset (Fin 2))), v.ofLp ⬝ᵥ
      ((witnessDesign j).cov *ᵥ v.ofLp) = (obsPart v).ofLp ⬝ᵥ (witnessObsCov *ᵥ (obsPart v).ofLp) +
      witnessExpVar j * v (Sum.inr ⟨j, Finset.mem_singleton_self j⟩) ^ 2 := fun v ↦ by
    simp only [dotProduct, mulVec, Fintype.sum_sum_type, Matrix.fromBlocks_apply₁₁,
      Matrix.fromBlocks_apply₁₂, Matrix.fromBlocks_apply₂₁, Matrix.fromBlocks_apply₂₂,
      Matrix.zero_apply, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
      Matrix.diagonal_apply, obsPart_apply, twoParam_singleton_univ j, Finset.sum_singleton,
      ↓reduceIte]; ring
  refine ⟨Matrix.isHermitian_fromBlocks_iff.2 ⟨witnessObsCov_isHermitian, by simp, by simp,
      Matrix.isHermitian_diagonal _⟩, fun v ↦ ?_, fun v ↦ ?_, hinj, hbound⟩
  · rw [hquad v, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
      twoParam_singleton_univ j, Finset.sum_singleton, one_mul]
    have hobs := (witnessObsCov_quadForm_bounds (obsPart v).ofLp).1; simp only [obsPart_apply]
      at hobs; nlinarith [sq_nonneg (v (Sum.inr ⟨j, Finset.mem_singleton_self j⟩)),
      show (1 : ℝ) ≤ witnessExpVar j by unfold witnessExpVar; split_ifs <;> norm_num]
  · rw [hquad v, EuclideanSpace.real_norm_sq_eq, Fintype.sum_sum_type, Fin.sum_univ_two,
      twoParam_singleton_univ j, Finset.sum_singleton]
    have hobs := (witnessObsCov_quadForm_bounds (obsPart v).ofLp).2; simp only [obsPart_apply]
      at hobs; nlinarith [sq_nonneg (v (Sum.inr ⟨j, Finset.mem_singleton_self j⟩)),
      show witnessExpVar j ≤ (4 : ℝ) by unfold witnessExpVar; split_ifs <;> norm_num]
lemma witness_isFeasibleWeightSet :
    IsFeasibleWeightSet directDesignMatrix witnessDesignSet witnessWeightSets := by
  refine ⟨?_, ⟨witnessDesign 0, ⟨0, rfl⟩, witnessInteriorWeight 0,
    ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩⟩⟩
  rintro d ⟨j, rfl⟩ W ⟨w, hw, rfl⟩; rw [twoParam_active_coord_eq j]
  exact isAdmissibleWeightMatrix_directWeightMatrix {j} fun k hk ↦ by
    obtain rfl := Finset.mem_singleton.1 hk; simpa using hw
lemma witness_isSymmetric_linf : (linfUncertaintySet 2).IsSymmetric :=
  fun u hu i ↦ by simpa using hu i
lemma witness_isReportedEstimateLaw {d : ExperimentDesign 2 2} (hd : d ∈ witnessDesignSet)
    (θ b : EuclideanSpace ℝ (Fin 2)) : IsReportedEstimateLaw (directDesignMatrix d.experiments)
      d.cov θ b (witnessReportedLaw d θ b) := by
  rw [isReportedEstimateLaw_def, witnessReportedLaw]
  exact ⟨inferInstance, IsGaussian.memLp_two_id, integral_id_multivariateGaussian.trans
    (meanVec_def _ _ _ _).symm, TauCeti.Probability.covMatrix_multivariateGaussian _
      (witness_isFeasibleDesignSet.cov_posSemidef hd)⟩
lemma witness_isReportedEstimateRV {d : ExperimentDesign 2 2} (hd : d ∈ witnessDesignSet)
    (θ b : EuclideanSpace ℝ (Fin 2)) : IsReportedEstimateRV (multivariateGaussian 0 d.cov)
      (directDesignMatrix d.experiments) d.cov θ b (witnessReportedRV d θ b) := by
  rw [isReportedEstimateRV_def]; let m := meanVec directDesignMatrix d.experiments θ b
  have hpsd := witness_isFeasibleDesignSet.cov_posSemidef hd
  let G := multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2 ⊕ d.experiments)) d.cov
  let I : Matrix (Fin 2 ⊕ d.experiments) (Fin 2 ⊕ d.experiments) ℝ := 1
  have hmap : G.map (witnessReportedRV d θ b) = multivariateGaussian m d.cov := by
    have haff := TauCeti.Probability.map_affine_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2 ⊕ d.experiments)) hpsd I m
    have hfun : (fun x ↦ I.toEuclideanLin x + m) = witnessReportedRV d θ b := by
      ext x i; simp [witnessReportedRV, I, m, add_comm]
    rwa [hfun, show I.toEuclideanLin 0 + m = m by simp [I],
      show I * d.cov * Iᵀ = d.cov by simp [I]] at haff
  have hint : ∫ ε, witnessReportedRV d θ b ε ∂G =
      WithLp.toLp 2 ((directDesignMatrix d.experiments) *ᵥ θ.ofLp) + embedBias d.experiments b := by
    calc ∫ ε, witnessReportedRV d θ b ε ∂G
        = ∫ y, (fun x ↦ x) y ∂(G.map (witnessReportedRV d θ b)) :=
            (integral_map (continuous_const.add continuous_id).aemeasurable
              (aestronglyMeasurable_id : AEStronglyMeasurable (fun x ↦ x) _)).symm
      _ = ∫ y, y ∂multivariateGaussian m d.cov := by rw [hmap]
      _ = WithLp.toLp 2 ((directDesignMatrix d.experiments) *ᵥ θ.ofLp) +
            embedBias d.experiments b := integral_id_multivariateGaussian
  exact ⟨inferInstance, (memLp_const m).add IsGaussian.memLp_two_id, hint,
    hmap ▸ TauCeti.Probability.covMatrix_multivariateGaussian m hpsd⟩
lemma witness_isAdmissiblePrior : IsAdmissiblePrior (linfUncertaintySet 2) 1 witnessPrior :=
  gaussianTestPrior_mem_priorClass (linfUncertaintySet 2) 1 1
    (subset_convexHull ℝ _ (mem_image_of_mem _ (fun _ ↦ by simp)))
/-- Joint intended-domain non-vacuity witness theorem for `p_o = p = p_e = 2`. -/
theorem intendedDomain_joint_nonvacuity :
    let a₀ := linearEstimatorWeights (directDesignMatrix (witnessDesign 0).experiments)
      (witnessInteriorWeight 0) witnessOmega
    IsFeasibleDesignSet directDesignMatrix witnessDesignSet ∧ IsFeasibleWeightSet directDesignMatrix
      witnessDesignSet witnessWeightSets ∧ (linfUncertaintySet 2).IsSymmetric ∧ witnessOmega ≠ 0 ∧
    (∀ j : Fin 2, witnessDesign j ∈ witnessDesignSet) ∧ (∀ j : Fin 2, (witnessInteriorWeight j :
      Matrix (Fin 2 ⊕ (witnessDesign j).experiments) (Fin 2 ⊕ (witnessDesign j).experiments) ℝ) ∈
      witnessWeightSets (witnessDesign j)) ∧ (∀ (d : ExperimentDesign 2 2) (_ : d ∈
      witnessDesignSet) (θ b : EuclideanSpace ℝ (Fin 2)), IsReportedEstimateLaw (directDesignMatrix
      d.experiments) d.cov θ b (witnessReportedLaw d θ b)) ∧ (∀ (d : ExperimentDesign 2 2)
      (_ : d ∈ witnessDesignSet) (θ b : EuclideanSpace ℝ (Fin 2)), IsReportedEstimateRV
      (multivariateGaussian 0 d.cov) (directDesignMatrix d.experiments) d.cov θ b (witnessReportedRV
      d θ b)) ∧ IsAdmissiblePrior (linfUncertaintySet 2) 1 witnessPrior ∧ mseProportionalRegret
      (linfUncertaintySet 2) directDesignMatrix witnessDesignSet witnessWeightSets witnessOmega
      (witnessDesign 0) (witnessInteriorWeight 0) = max (regretRatio (alphaVar
      (witnessDesign 0).cov a₀) (alphaStar (linfUncertaintySet 2) directDesignMatrix
      witnessDesignSet witnessWeightSets witnessOmega)) (regretRatio (betaSens
      (linfUncertaintySet 2) a₀) (betaStar (linfUncertaintySet 2) directDesignMatrix
      witnessDesignSet witnessWeightSets witnessOmega)) ∧ restrictedMSEProportionalRegret
      (linfUncertaintySet 2) directDesignMatrix witnessDesignSet witnessWeightSets witnessOmega 1
      (witnessDesign 0) (witnessInteriorWeight 0) = max (regretRatio (alphaVar
      (witnessDesign 0).cov a₀) (alphaStar (linfUncertaintySet 2) directDesignMatrix
      witnessDesignSet witnessWeightSets witnessOmega)) (regretRatio (riskCurve
      (linfUncertaintySet 2) (witnessDesign 0).cov a₀ 1) (oracleMinRisk (linfUncertaintySet 2)
      directDesignMatrix witnessDesignSet witnessWeightSets witnessOmega 1)) ∧
    worstCaseAudienceRisk directDesignMatrix (witnessDesign 0) (linfUncertaintySet 2) 1
      witnessTarget 0 = sInf ((fun a : EuclideanSpace ℝ (Fin 2 ⊕ (witnessDesign 0).experiments) ↦
        riskCurve (linfUncertaintySet 2) (witnessDesign 0).cov a 1) '' { a |
        (directDesignMatrix (witnessDesign 0).experiments)ᵀ *ᵥ a.ofLp =
          (gradient witnessTarget 0).ofLp }) := by
  intro a₀
  exact ⟨witness_isFeasibleDesignSet, witness_isFeasibleWeightSet, witness_isSymmetric_linf,
    witnessOmega_ne_zero, fun j ↦ ⟨j, rfl⟩, fun j ↦ ⟨1 / 2, ⟨by norm_num, by norm_num⟩,
    by rw [twoParam_active_coord_eq j]⟩, fun _ hd ↦ witness_isReportedEstimateLaw hd,
    fun _ hd ↦ witness_isReportedEstimateRV hd, witness_isAdmissiblePrior,
    mseProportionalRegret_eq_max _ witness_isFeasibleDesignSet witness_isFeasibleWeightSet
      witnessOmega_ne_zero ⟨0, rfl⟩ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩,
    restrictedMSEProportionalRegret_eq_max _ witness_isFeasibleDesignSet witness_isFeasibleWeightSet
      witnessOmega_ne_zero zero_le_one ⟨0, rfl⟩ ⟨1 / 2, ⟨by norm_num, by norm_num⟩, rfl⟩,
    worstCaseAudienceRisk_eq_min_riskCurve_of_feasible witness_isFeasibleDesignSet ⟨0, rfl⟩ _ 1
      witnessTarget 0⟩
/-- Concrete benchmark sanity checks verifying all three branches (left boundary, interior
intersection, and right boundary) of `twoParam_optimal_weight_trichotomy`. -/
theorem twoParam_trichotomy_benchmarks :
    (let ω : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else -3
     let σ : Fin 2 → ℝ := fun _ ↦ √2
     let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 2
     twoParamOptWeight ω σ v 0 = 0 ∧ twoParamOptWeight ω σ v 1 ∈ Set.Ioo (0 : ℝ)
       (twoParamVarOptWeight σ v 1) ∧ twoParamOptExperiment ω σ v = 1) ∧
    (let ω : Fin 2 → ℝ := fun _ ↦ 1
     let σ : Fin 2 → ℝ := fun i ↦ if i = 0 then √10 else 1
     let v : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else √10
     twoParamOptWeight ω σ v 1 = twoParamVarOptWeight σ v 1) := by
  have h10 : (1 : Fin 2) - 0 = 1 := rfl; constructor
  · intro ω σ v
    obtain ⟨hω, hσ, hv, hσsq, hv0, hv1⟩ : (∀ k, ω k ≠ 0) ∧ (∀ k, 0 < σ k) ∧ (∀ k, 0 < v k) ∧
        (∀ k, σ k ^ 2 = 2) ∧ v 0 ^ 2 = 1 ∧ v 1 ^ 2 = 4 := ⟨fun k ↦ by fin_cases k <;> norm_num [ω],
      fun k ↦ by simp [σ], fun k ↦ by fin_cases k <;> norm_num [v],
      fun k ↦ Real.sq_sqrt (by norm_num), by norm_num [v], by norm_num [v]⟩
    have haStar : twoParamAlphaStar ω σ v = 20 := by
      simp [twoParamAlphaStar, twoParamAlpha, twoParamVarOptWeight, h10, hσsq, hv0, hv1, ω]
      norm_num
    have hbStar : twoParamBetaStar ω = 4 := by simp [twoParamBetaStar, ω]; norm_num
    have hw0_eq : twoParamOptWeight ω σ v 0 = 0 := by
      refine (twoParam_optimal_weight_trichotomy hω hσ hv 0).2.2.1 ?_
      simp [twoParamAlpha, twoParamBeta, haStar, hbStar, h10, hσsq, hv0, ω]; norm_num
    obtain ⟨hw1_mem, hw1_ratio⟩ := (twoParam_optimal_weight_trichotomy hω hσ hv 1).2.2.2.2
      (by simp [twoParamAlpha, twoParamBeta, haStar, hbStar, hσsq, hv1, ω]; norm_num) (by
        simp [twoParamAlpha, twoParamBeta, twoParamVarOptWeight, haStar, hbStar, hσsq, hv1, ω]
        norm_num)
    have hb13 : twoParamBeta ω 1 (1 / 3) / twoParamBetaStar ω = 9 / 4 := by
      simp [twoParamBeta, hbStar, ω]; norm_num
    have hw1_lt : twoParamOptWeight ω σ v 1 < 1 / 3 := by
      by_contra! hge
      linarith [div_le_div_of_nonneg_right (((twoParamAlpha_strictAntiOn (hω 1) (hσ 1)
        (hv 1)).mono Set.Icc_subset_Iic_self).antitoneOn ⟨by norm_num, by
        simp [twoParamVarOptWeight, hσsq, hv1]; norm_num⟩ (Set.Ioo_subset_Icc_self hw1_mem) hge)
        (twoParamAlphaStar_pos hω hσ hv).le, div_le_div_of_nonneg_right
        ((twoParamBeta_strictMonoOn (hω 1)).monotoneOn (by norm_num) hw1_mem.1.le hge)
        (twoParamBetaStar_pos hω).le, show twoParamAlpha ω σ v 1 (1 / 3) /
        twoParamAlphaStar ω σ v = 13 / 10 by simp [twoParamAlpha, haStar, hσsq, hv1, ω]; norm_num]
    refine ⟨hw0_eq, hw1_mem, ?_⟩; dsimp only [twoParamOptExperiment]
    have hr1_lt : twoParamProportionalRegret ω σ v 1 (twoParamOptWeight ω σ v 1) <
        twoParamProportionalRegret ω σ v 0 (twoParamOptWeight ω σ v 0) := by
      rw [show twoParamProportionalRegret ω σ v 0 (twoParamOptWeight ω σ v 0) = 9 / 4 by
        rw [hw0_eq]; simp [twoParamProportionalRegret, twoParamAlpha, twoParamBeta, haStar,
          hbStar, h10, hσsq, hv0, ω]; norm_num]
      unfold twoParamProportionalRegret; rw [max_eq_right hw1_ratio.le]
      linarith [div_lt_div_of_pos_right (twoParamBeta_strictMonoOn (hω 1) hw1_mem.1.le
        (by norm_num) hw1_lt) (twoParamBetaStar_pos hω)]
    split_ifs with hle <;> [exact absurd hle (not_le.2 hr1_lt); rfl]
  · intro ω σ v
    obtain ⟨hω, hσ, hv, hσ0, hσ1, hv0, hv1⟩ : (∀ k, ω k ≠ 0) ∧ (∀ k, 0 < σ k) ∧
        (∀ k, 0 < v k) ∧ σ 0 ^ 2 = 10 ∧ σ 1 ^ 2 = 1 ∧ v 0 ^ 2 = 1 ∧ v 1 ^ 2 = 10 :=
      ⟨fun k ↦ by simp [ω], fun k ↦ by fin_cases k <;> simp [σ], fun k ↦ by
        fin_cases k <;> simp [v], Real.sq_sqrt (by norm_num), by norm_num [σ],
       by norm_num [v], Real.sq_sqrt (by norm_num)⟩
    have haStar : twoParamAlphaStar ω σ v = 21 / 11 := by
      simp [twoParamAlphaStar, twoParamAlpha, twoParamVarOptWeight, h10, hσ0, hσ1, hv0, hv1, ω]
      norm_num
    have hbStar : twoParamBetaStar ω = 1 := by simp [twoParamBetaStar, ω]
    refine (twoParam_optimal_weight_trichotomy hω hσ hv 1).2.2.2.1 ?_
    simp [twoParamAlpha, twoParamBeta, twoParamVarOptWeight, haStar, hbStar, hσ0, hσ1, hv1, ω]
    norm_num
end IntendedDomainWitness
end Papers.arxiv_2510_23434
