module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jan Giesselmann, Hendrik Ranocha,
   "Convergence of hyperbolic approximations to higher-order PDEs for smooth solutions",
   arXiv:2508.04112v2, https://arxiv.org/abs/2508.04112, DOI: https://doi.org/10.5802/jcm.144.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
public import TauCeti.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm

/-!
# Dafermos Relative Energy and Periodic Weak Entropy Solutions

This module develops the foundational analytic and measure-theoretic infrastructure for the
Dafermos relative energy method on periodic spatial domains `AddCircle L` over finite time
horizons `(0, T)`, supporting the convergence analysis of hyperbolic relaxations of higher-order
dispersive and dissipative partial differential equations in `arxiv-2508.04112`.

## Main declarations

* `Papers.«arxiv-2508.04112».linfL2ENorm`, `Papers.«arxiv-2508.04112».MemLinfL2`,
  `Papers.«arxiv-2508.04112».linfL2Norm`: guarded Bochner norm and membership predicate in
  `L^\infty(0, T; L^2(\mathrm{AddCircle}\ L))`, together with subadditivity, scaling, upper bounds
  from almost-everywhere spatial `L^2` bounds, continuity lower bounds, and asymptotic `O(\tau)`
  and `\Omega(\sqrt{\tau})` helpers.
* `Papers.«arxiv-2508.04112».IsNonnegTimeCutoff`,
  `Papers.«arxiv-2508.04112».ae_le_add_integral_of_time_cutoff_ineq`,
  `Papers.«arxiv-2508.04112».ae_le_mul_exp_of_ae_le_add_mul_integral`: smooth nonnegative
  time-cutoff testing on `[0, T)`, conversion of distributional time inequalities into almost
  everywhere integral inequalities, and the almost-everywhere integral Grönwall inequality.
* `Papers.«arxiv-2508.04112».IsPeriodicSpacetimeTest`,
  `Papers.«arxiv-2508.04112».periodicTestTimeDeriv`,
  `Papers.«arxiv-2508.04112».periodicTestSpaceDeriv`,
  `Papers.«arxiv-2508.04112».IsPeriodicWeakBalanceSolution`,
  `Papers.«arxiv-2508.04112».IsPeriodicEntropySolution`,
  `Papers.«arxiv-2508.04112».IsPeriodicEntropySolution.time_cutoff_entropy_ineq`,
  `Papers.«arxiv-2508.04112».isPeriodicEntropySolution_of_classical`: Dafermos periodic weak
  balance laws and entropy solutions up to `t = 0`, spatially integrated time-cutoff entropy
  inequalities, and consistency for `C^1` classical solutions.

## Source correspondence

* Section 1 and Section 2.1: Dafermos relative energy method for periodic weak
  entropy solutions against smooth approximate solutions with residuals, guarded
  `L^\infty(0, T; L^2(\Omega))` error norms, and `O(\tau)` vs `\sqrt{\tau}` relaxation rates.

## Formalization notes

None.
-/

public section

noncomputable section

open MeasureTheory Set Filter Asymptotics
open scoped Topology ENNReal NNReal ContDiff

namespace Papers.arxiv_2508_04112

/-! ### Guarded Bochner norm `L^\infty(0, T; L^2(\mathrm{AddCircle}\ L))` -/

section BochnerNorm

variable {L : ℝ} [Fact (0 < L)]

/-- Extended-real `L^\infty(0, T; L^2(\mathrm{AddCircle}\ L))` Bochner seminorm of a
time-dependent periodic field `w : ℝ → AddCircle L → ℝ`, defined as the essential supremum on
`Set.Ioo 0 T` of the spatial `L^2` `eLpNorm`. -/
def linfL2ENorm (T : ℝ) (w : ℝ → AddCircle L → ℝ) : ENNReal :=
  essSup (fun t ↦ eLpNorm (w t) 2 (volume : Measure (AddCircle L))) (volume.restrict (Ioo 0 T))

theorem linfL2ENorm_def (T : ℝ) (w : ℝ → AddCircle L → ℝ) :
    linfL2ENorm T w =
      essSup (fun t ↦ eLpNorm (w t) 2 (volume : Measure (AddCircle L)))
        (volume.restrict (Ioo 0 T)) := by rfl

/-- Guarded membership predicate in the Bochner space
`L^\infty(0, T; L^2(\mathrm{AddCircle}\ L))`, requiring joint almost-everywhere strong
measurability on `(0, T) × AddCircle L` together with finiteness of `linfL2ENorm T w`. -/
def MemLinfL2 (T : ℝ) (w : ℝ → AddCircle L → ℝ) : Prop :=
  AEStronglyMeasurable (fun z : ℝ × AddCircle L ↦ w z.1 z.2)
    ((volume.restrict (Ioo 0 T)).prod volume) ∧ linfL2ENorm T w < ⊤

theorem memLinfL2_def (T : ℝ) (w : ℝ → AddCircle L → ℝ) :
    MemLinfL2 T w = (AEStronglyMeasurable (fun z : ℝ × AddCircle L ↦ w z.1 z.2)
      ((volume.restrict (Ioo 0 T)).prod volume) ∧ linfL2ENorm T w < ⊤) := by rfl

@[simp] theorem memLinfL2_iff (T : ℝ) (w : ℝ → AddCircle L → ℝ) :
    MemLinfL2 T w ↔ AEStronglyMeasurable (fun z : ℝ × AddCircle L ↦ w z.1 z.2)
      ((volume.restrict (Ioo 0 T)).prod volume) ∧ linfL2ENorm T w < ⊤ := by rfl

/-- Real-valued `L^\infty(0, T; L^2(\mathrm{AddCircle}\ L))` Bochner norm of `w`, defined as
`(linfL2ENorm T w).toReal` and guarded in quantitative estimates by `MemLinfL2 T w`. -/
def linfL2Norm (T : ℝ) (w : ℝ → AddCircle L → ℝ) : ℝ := (linfL2ENorm T w).toReal

theorem linfL2Norm_def (T : ℝ) (w : ℝ → AddCircle L → ℝ) :
    linfL2Norm T w = (linfL2ENorm T w).toReal := by rfl

/-- The real-valued Bochner norm `linfL2Norm T w` is always nonnegative. -/
theorem linfL2Norm_nonneg (T : ℝ) (w : ℝ → AddCircle L → ℝ) : 0 ≤ linfL2Norm T w :=
  ENNReal.toReal_nonneg

@[simp] theorem linfL2ENorm_zero (T : ℝ) : linfL2ENorm T (0 : ℝ → AddCircle L → ℝ) = 0 := by
  simp [linfL2ENorm, Pi.zero_def]

@[simp] theorem linfL2Norm_zero (T : ℝ) : linfL2Norm T (0 : ℝ → AddCircle L → ℝ) = 0 := by
  simp [linfL2Norm]

/-- The zero field belongs to `MemLinfL2 T`. -/
theorem memLinfL2_zero (T : ℝ) : MemLinfL2 T (0 : ℝ → AddCircle L → ℝ) :=
  ⟨aestronglyMeasurable_const, by simp⟩

theorem MemLinfL2.aestronglyMeasurable {T : ℝ} {w : ℝ → AddCircle L → ℝ} (hw : MemLinfL2 T w) :
    AEStronglyMeasurable (fun z : ℝ × AddCircle L ↦ w z.1 z.2)
      ((volume.restrict (Ioo 0 T)).prod volume) := hw.1

theorem MemLinfL2.linfL2ENorm_lt_top {T : ℝ} {w : ℝ → AddCircle L → ℝ} (hw : MemLinfL2 T w) :
    linfL2ENorm T w < ⊤ := hw.2

theorem MemLinfL2.linfL2ENorm_ne_top {T : ℝ} {w : ℝ → AddCircle L → ℝ} (hw : MemLinfL2 T w) :
    linfL2ENorm T w ≠ ⊤ := hw.2.ne

@[simp] theorem linfL2ENorm_neg (T : ℝ) (w : ℝ → AddCircle L → ℝ) :
    linfL2ENorm T (fun t x ↦ -w t x) = linfL2ENorm T w := by
  unfold linfL2ENorm; congr 1 with t; exact eLpNorm_neg (w t) 2 volume

@[simp] theorem linfL2Norm_neg (T : ℝ) (w : ℝ → AddCircle L → ℝ) :
    linfL2Norm T (fun t x ↦ -w t x) = linfL2Norm T w := by simp [linfL2Norm]

theorem linfL2ENorm_sub_comm (T : ℝ) (u v : ℝ → AddCircle L → ℝ) :
    linfL2ENorm T (fun t x ↦ u t x - v t x) = linfL2ENorm T (fun t x ↦ v t x - u t x) := by
  have h : (fun t x ↦ u t x - v t x) = fun t x ↦ -(v t x - u t x) := by ext t x; ring
  rw [h, linfL2ENorm_neg]

/-- Symmetry of the `L^\infty(0, T; L^2(\mathrm{AddCircle}\ L))` distance `linfL2Norm T (u - v)`. -/
theorem linfL2Norm_sub_comm (T : ℝ) (u v : ℝ → AddCircle L → ℝ) :
    linfL2Norm T (fun t x ↦ u t x - v t x) = linfL2Norm T (fun t x ↦ v t x - u t x) := by
  rw [linfL2Norm_def, linfL2Norm_def, linfL2ENorm_sub_comm]

theorem linfL2ENorm_smul (T : ℝ) (c : ℝ) (w : ℝ → AddCircle L → ℝ) :
    linfL2ENorm T (fun t x ↦ c • w t x) = ENNReal.ofReal |c| * linfL2ENorm T w := by
  unfold linfL2ENorm
  have h : (fun t ↦ eLpNorm (fun x ↦ c • w t x) 2 (volume : Measure (AddCircle L))) =
      fun t ↦ ENNReal.ofReal |c| * eLpNorm (w t) 2 (volume : Measure (AddCircle L)) := by
    ext t
    change eLpNorm (c • w t) 2 volume = ENNReal.ofReal |c| * eLpNorm (w t) 2 volume
    rw [eLpNorm_const_smul c (w t), Real.eNorm_eq_ofReal_abs]
  rw [h, ENNReal.essSup_const_mul]

theorem linfL2ENorm_const_mul (T : ℝ) (c : ℝ) (w : ℝ → AddCircle L → ℝ) :
    linfL2ENorm T (fun t x ↦ c * w t x) = ENNReal.ofReal |c| * linfL2ENorm T w :=
  linfL2ENorm_smul T c w

/-- Positive homogeneity of `linfL2Norm` under scalar multiplication. -/
theorem linfL2Norm_smul (T : ℝ) (c : ℝ) (w : ℝ → AddCircle L → ℝ) :
    linfL2Norm T (fun t x ↦ c • w t x) = |c| * linfL2Norm T w := by
  rw [linfL2Norm_def, linfL2ENorm_smul, ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg c),
    linfL2Norm_def]

/-- Positive homogeneity of `linfL2Norm` under multiplication by a real constant. -/
theorem linfL2Norm_const_mul (T : ℝ) (c : ℝ) (w : ℝ → AddCircle L → ℝ) :
    linfL2Norm T (fun t x ↦ c * w t x) = |c| * linfL2Norm T w := linfL2Norm_smul T c w

/-- Closure of `MemLinfL2` under scalar multiplication. -/
theorem memLinfL2_smul {T : ℝ} (c : ℝ) {w : ℝ → AddCircle L → ℝ} (hw : MemLinfL2 T w) :
    MemLinfL2 T (fun t x ↦ c • w t x) :=
  ⟨hw.1.const_smul c, (linfL2ENorm_smul T c w).trans_lt
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top hw.2)⟩

/-- Closure of `MemLinfL2` under multiplication by a real constant. -/
theorem memLinfL2_const_mul {T : ℝ} (c : ℝ) {w : ℝ → AddCircle L → ℝ} (hw : MemLinfL2 T w) :
    MemLinfL2 T (fun t x ↦ c * w t x) := memLinfL2_smul c hw

/-- Closure of `MemLinfL2` under negation. -/
theorem memLinfL2_neg {T : ℝ} {w : ℝ → AddCircle L → ℝ} (hw : MemLinfL2 T w) :
    MemLinfL2 T (fun t x ↦ -w t x) := by simpa using memLinfL2_smul (-1 : ℝ) hw

/-- Extended-real triangle inequality for `linfL2ENorm`. -/
theorem linfL2ENorm_add_le (T : ℝ) (u v : ℝ → AddCircle L → ℝ) :
    linfL2ENorm T (fun t x ↦ u t x + v t x) ≤ linfL2ENorm T u + linfL2ENorm T v := by
  let fu : ℝ → ℝ≥0∞ := fun t ↦ eLpNorm (u t) 2 (volume : Measure (AddCircle L))
  let fv : ℝ → ℝ≥0∞ := fun t ↦ eLpNorm (v t) 2 (volume : Measure (AddCircle L))
  exact (essSup_mono_ae (Eventually.of_forall fun _ ↦ eLpNorm_add_le one_le_two)).trans
    (ENNReal.essSup_add_le fu fv)

/-- Closure of `MemLinfL2` under pointwise addition. -/
theorem memLinfL2_add {T : ℝ} {u v : ℝ → AddCircle L → ℝ}
    (hu : MemLinfL2 T u) (hv : MemLinfL2 T v) : MemLinfL2 T (fun t x ↦ u t x + v t x) :=
  ⟨hu.1.add hv.1, (linfL2ENorm_add_le T u v).trans_lt (ENNReal.add_lt_top.mpr ⟨hu.2, hv.2⟩)⟩

/-- Guarded triangle inequality for `linfL2Norm` on `MemLinfL2` fields. -/
theorem linfL2Norm_add_le {T : ℝ} {u v : ℝ → AddCircle L → ℝ}
    (hu : MemLinfL2 T u) (hv : MemLinfL2 T v) :
    linfL2Norm T (fun t x ↦ u t x + v t x) ≤ linfL2Norm T u + linfL2Norm T v := by
  rw [linfL2Norm_def, linfL2Norm_def, linfL2Norm_def,
    ← ENNReal.toReal_add hu.linfL2ENorm_ne_top hv.linfL2ENorm_ne_top]
  exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hu.linfL2ENorm_ne_top, hv.linfL2ENorm_ne_top⟩)
    (linfL2ENorm_add_le T u v)

/-- Closure of `MemLinfL2` under pointwise subtraction. -/
theorem memLinfL2_sub {T : ℝ} {u v : ℝ → AddCircle L → ℝ}
    (hu : MemLinfL2 T u) (hv : MemLinfL2 T v) : MemLinfL2 T (fun t x ↦ u t x - v t x) := by
  have h : (fun t x ↦ u t x - v t x) = fun t x ↦ u t x + -v t x := by ext t x; ring
  rw [h]; exact memLinfL2_add hu (memLinfL2_neg hv)

/-- Guarded subadditivity of `linfL2Norm` for differences of `MemLinfL2` fields. -/
theorem linfL2Norm_sub_le {T : ℝ} {u v : ℝ → AddCircle L → ℝ}
    (hu : MemLinfL2 T u) (hv : MemLinfL2 T v) :
    linfL2Norm T (fun t x ↦ u t x - v t x) ≤ linfL2Norm T u + linfL2Norm T v := by
  have h : (fun t x ↦ u t x - v t x) = fun t x ↦ u t x + -v t x := by ext t x; ring
  rw [h]; exact (linfL2Norm_add_le hu (memLinfL2_neg hv)).trans_eq (by simp)

/-- Guarded triangle inequality for three fields with `MemLinfL2` pairwise differences. -/
theorem linfL2Norm_sub_triangle {T : ℝ} {u v w : ℝ → AddCircle L → ℝ}
    (huv : MemLinfL2 T (fun t x ↦ u t x - v t x))
    (hvw : MemLinfL2 T (fun t x ↦ v t x - w t x)) :
    linfL2Norm T (fun t x ↦ u t x - w t x) ≤
      linfL2Norm T (fun t x ↦ u t x - v t x) + linfL2Norm T (fun t x ↦ v t x - w t x) := by
  have h : (fun t x ↦ u t x - w t x) = fun t x ↦ (u t x - v t x) + (v t x - w t x) := by
    ext t x; ring
  rw [h]; exact linfL2Norm_add_le huv hvw

open scoped InnerProductSpace in
private theorem eLpNorm_two_sq_eq_integral_sq {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f : α → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ).toReal ^ 2 = ∫ x, f x ^ 2 ∂μ := by
  rw [(Lp.norm_toLp f hf).symm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [hf.coeFn_toLp] with x hx
  simp [hx, sq]

private theorem linfL2ENorm_le_ofReal_of_ae_integral_sq_le {T B : ℝ} {w : ℝ → AddCircle L → ℝ}
    (hw_meas : AEStronglyMeasurable (fun z : ℝ × AddCircle L ↦ w z.1 z.2)
      ((volume.restrict (Set.Ioo 0 T)).prod volume))
    (hB : 0 ≤ B)
    (hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x : AddCircle L ↦ (w t x) ^ 2) volume ∧
        ∫ x : AddCircle L, (w t x) ^ 2 ≤ B ^ 2) :
    linfL2ENorm T w ≤ ENNReal.ofReal B := by
  refine essSup_le_of_ae_le (ENNReal.ofReal B) ?_
  filter_upwards [hw_meas.prodMk_left, hae] with t hwm ht
  have hf_lp : MemLp (w t) 2 volume := (memLp_two_iff_integrable_sq hwm).mpr ht.1
  have hsq : (eLpNorm (w t) 2 volume).toReal ^ 2 ≤ B ^ 2 :=
    (eLpNorm_two_sq_eq_integral_sq hf_lp).le.trans ht.2
  have htoReal : (eLpNorm (w t) 2 volume).toReal ≤ B := by
    nlinarith [ENNReal.toReal_nonneg (a := eLpNorm (w t) 2 volume)]
  rw [← ENNReal.ofReal_toReal hf_lp.eLpNorm_ne_top]
  exact ENNReal.ofReal_le_ofReal htoReal

/-- Almost-everywhere spatial `L^2` bounds on `(0, T)` imply membership in `MemLinfL2 T`. -/
theorem memLinfL2_of_ae_integral_sq_le {T B : ℝ} {w : ℝ → AddCircle L → ℝ}
    (hw_meas : AEStronglyMeasurable (fun z : ℝ × AddCircle L ↦ w z.1 z.2)
      ((volume.restrict (Set.Ioo 0 T)).prod volume))
    (hB : 0 ≤ B)
    (hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x : AddCircle L ↦ (w t x) ^ 2) volume ∧
        ∫ x : AddCircle L, (w t x) ^ 2 ≤ B ^ 2) :
    MemLinfL2 T w :=
  ⟨hw_meas, (linfL2ENorm_le_ofReal_of_ae_integral_sq_le hw_meas hB hae).trans_lt
    ENNReal.ofReal_lt_top⟩

/-- Almost-everywhere spatial `L^2` bounds `∫ x, (w t x) ^ 2 ≤ B ^ 2` on `(0, T)` yield the
guarded Bochner norm estimate `linfL2Norm T w ≤ B`. -/
theorem linfL2Norm_le_of_ae_integral_sq_le {T B : ℝ} {w : ℝ → AddCircle L → ℝ}
    (hw_meas : AEStronglyMeasurable (fun z : ℝ × AddCircle L ↦ w z.1 z.2)
      ((volume.restrict (Set.Ioo 0 T)).prod volume))
    (hB : 0 ≤ B)
    (hae : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      Integrable (fun x : AddCircle L ↦ (w t x) ^ 2) volume ∧
        ∫ x : AddCircle L, (w t x) ^ 2 ≤ B ^ 2) :
    linfL2Norm T w ≤ B := by
  rw [linfL2Norm_def]
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top
    (linfL2ENorm_le_ofReal_of_ae_integral_sq_le hw_meas hB hae)).trans_eq (ENNReal.toReal_ofReal hB)

/-- Almost-everywhere slice membership in `L^2(AddCircle L)` and quantitative spatial `L^2` bound
for any `MemLinfL2 T w` field. -/
theorem MemLinfL2.ae_memLp_two {T : ℝ} {w : ℝ → AddCircle L → ℝ} (hw : MemLinfL2 T w) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)),
      MemLp (w t) 2 volume ∧ ∫ x : AddCircle L, (w t x) ^ 2 ≤ (linfL2Norm T w) ^ 2 := by
  filter_upwards [ENNReal.ae_le_essSup
    (fun t ↦ eLpNorm (w t) 2 (volume : Measure (AddCircle L)))
      (μ := volume.restrict (Set.Ioo 0 T))] with t hle
  have hlp : MemLp (w t) 2 volume := hle.trans_lt hw.2
  refine ⟨hlp, ?_⟩
  rw [← eLpNorm_two_sq_eq_integral_sq hlp, linfL2Norm_def]
  exact pow_le_pow_left₀ ENNReal.toReal_nonneg (ENNReal.toReal_mono hw.linfL2ENorm_ne_top hle) 2

/-- Every `MemLinfL2 T w` field belongs to `L^2((0, T) × AddCircle L)`. -/
theorem MemLinfL2.memLp_two_prod {T : ℝ} {w : ℝ → AddCircle L → ℝ} (hw : MemLinfL2 T w) :
    MemLp (fun z : ℝ × AddCircle L ↦ w z.1 z.2) 2
      ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) := ⟨by simp [Real.volume_Ioo]⟩
  rw [memLp_two_iff_integrable_sq hw.1]
  change Integrable ((fun z : ℝ × AddCircle L ↦ w z.1 z.2) ^ 2)
    ((volume.restrict (Set.Ioo 0 T)).prod volume)
  rw [integrable_prod_iff (hw.1.pow 2)]
  refine ⟨?_, Integrable.mono' (integrable_const ((linfL2Norm T w) ^ 2))
    (hw.1.pow 2).norm.integral_prod_right' ?_⟩
  · filter_upwards [hw.ae_memLp_two] with t ht using ht.1.integrable_sq
  · filter_upwards [hw.ae_memLp_two] with t ht
    rw [Real.norm_of_nonneg (integral_nonneg fun x ↦ norm_nonneg _)]
    simpa using ht.2

/-- Every `MemLinfL2 T w` field is square-integrable on `(0, T) × AddCircle L`. -/
theorem MemLinfL2.integrable_sq_prod {T : ℝ} {w : ℝ → AddCircle L → ℝ} (hw : MemLinfL2 T w) :
    Integrable (fun z : ℝ × AddCircle L ↦ (w z.1 z.2) ^ 2)
      ((volume.restrict (Set.Ioo 0 T)).prod volume) :=
  hw.memLp_two_prod.integrable_sq

/-- Every `MemLinfL2 T w` field is integrable on `(0, T) × AddCircle L`. -/
theorem MemLinfL2.integrable_prod {T : ℝ} {w : ℝ → AddCircle L → ℝ} (hw : MemLinfL2 T w) :
    Integrable (fun z : ℝ × AddCircle L ↦ w z.1 z.2)
      ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) := ⟨by simp [Real.volume_Ioo]⟩
  exact hw.memLp_two_prod.integrable one_le_two

/-- Right-continuity lower bound on `linfL2Norm T w` at any `t₀ ∈ Set.Ico 0 T`. -/
theorem sqrt_integral_sq_le_linfL2Norm_of_continuousWithinAt_Ioi
    {T t₀ : ℝ} {w : ℝ → AddCircle L → ℝ} (hw : MemLinfL2 T w) (ht₀ : t₀ ∈ Set.Ico 0 T)
    (hcont : ContinuousWithinAt (fun t ↦ ∫ x : AddCircle L, (w t x) ^ 2) (Set.Ioi t₀) t₀) :
    Real.sqrt (∫ x : AddCircle L, (w t₀ x) ^ 2) ≤ linfL2Norm T w := by
  suffices hsq : ∫ x : AddCircle L, (w t₀ x) ^ 2 ≤ (linfL2Norm T w) ^ 2 by
    exact (Real.sqrt_le_sqrt hsq).trans_eq (Real.sqrt_sq (linfL2Norm_nonneg T w))
  by_contra! hlt
  have hmem : ∀ᶠ t in 𝓝[>] t₀, (linfL2Norm T w) ^ 2 < ∫ x : AddCircle L, (w t x) ^ 2 :=
    hcont (Ioi_mem_nhds hlt)
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmem
  obtain ⟨δ, hδ, hball⟩ := hmem
  let b : ℝ := min T (t₀ + δ)
  have ht₀b : t₀ < b := lt_min ht₀.2 (by linarith)
  have hsub : Set.Ioo t₀ b ⊆ Set.Ioo 0 T := fun t ht ↦
    ⟨ht₀.1.trans_lt ht.1, ht.2.trans_le (min_le_left _ _)⟩
  have hgt_on : ∀ t ∈ Set.Ioo t₀ b, (linfL2Norm T w) ^ 2 < ∫ x : AddCircle L, (w t x) ^ 2 := by
    intro t ht
    refine hball ?_ ht.1
    rw [Real.dist_eq, abs_of_pos (sub_pos.mpr ht.1)]
    linarith [ht.2.trans_le (min_le_right T (t₀ + δ))]
  have hnull : volume (Set.Ioo t₀ b) = 0 := by
    rw [measure_eq_zero_iff_ae_notMem]
    filter_upwards [(ae_restrict_iff' measurableSet_Ioo).mp hw.ae_memLp_two] with t ht htJ
    exact (hgt_on t htJ).not_ge (ht (hsub htJ)).2
  have hpos : 0 < volume (Set.Ioo t₀ b) := by
    rw [Real.volume_Ioo]
    exact ENNReal.ofReal_pos.mpr (sub_pos.mpr ht₀b)
  exact hpos.ne' hnull

/-- Continuity lower bound on `linfL2Norm T w` at an interior time `t₀ ∈ Set.Ioo 0 T`. -/
theorem sqrt_integral_sq_le_linfL2Norm_of_continuousAt
    {T t₀ : ℝ} {w : ℝ → AddCircle L → ℝ} (hw : MemLinfL2 T w) (ht₀ : t₀ ∈ Set.Ioo 0 T)
    (hcont : ContinuousAt (fun t ↦ ∫ x : AddCircle L, (w t x) ^ 2) t₀) :
    Real.sqrt (∫ x : AddCircle L, (w t₀ x) ^ 2) ≤ linfL2Norm T w :=
  sqrt_integral_sq_le_linfL2Norm_of_continuousWithinAt_Ioi hw ⟨ht₀.1.le, ht₀.2⟩
    hcont.continuousWithinAt

/-- Right-continuity lower bound on `linfL2Norm T w` at the initial time `t = 0`. -/
theorem sqrt_integral_sq_zero_le_linfL2Norm_of_continuousWithinAt
    {T : ℝ} {w : ℝ → AddCircle L → ℝ} (hT : 0 < T) (hw : MemLinfL2 T w)
    (hcont : ContinuousWithinAt (fun t ↦ ∫ x : AddCircle L, (w t x) ^ 2) (Set.Ioi 0) 0) :
    Real.sqrt (∫ x : AddCircle L, (w 0 x) ^ 2) ≤ linfL2Norm T w :=
  sqrt_integral_sq_le_linfL2Norm_of_continuousWithinAt_Ioi hw ⟨le_rfl, hT⟩ hcont

end BochnerNorm

section AsymptoticsHelpers

/-- A nonnegative quantity bounded by `C * τ` on `(0, τ₀)` satisfies `Φ = O(τ)` as `τ → 0⁺`. -/
theorem isBigO_id_nhdsWithin_Ioi_of_le {Φ : ℝ → ℝ}
    (h : ∃ C ≥ 0, ∃ τ₀ > 0, ∀ τ ∈ Set.Ioo 0 τ₀, 0 ≤ Φ τ ∧ Φ τ ≤ C * τ) :
    Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) Φ id := by
  obtain ⟨C, _, τ₀, hτ₀, hΦ⟩ := h
  refine Asymptotics.IsBigO.of_bound C ?_
  filter_upwards [inter_mem_nhdsWithin _ (Iio_mem_nhds hτ₀)] with τ hτ
  rw [Real.norm_of_nonneg (hΦ τ ⟨hτ.1, hτ.2⟩).1, id_eq, Real.norm_of_nonneg hτ.1.le]
  exact (hΦ τ ⟨hτ.1, hτ.2⟩).2

/-- A quantity bounded below by `c * √τ` (`c > 0`) on `(0, τ₀)` is not `O(τ)` as `τ → 0⁺`. -/
theorem not_isBigO_id_nhdsWithin_Ioi_of_sqrt_le {Φ : ℝ → ℝ}
    (h : ∃ c > 0, ∃ τ₀ > 0, ∀ τ ∈ Set.Ioo 0 τ₀, c * Real.sqrt τ ≤ Φ τ) :
    ¬ Asymptotics.IsBigO (nhdsWithin (0 : ℝ) (Set.Ioi 0)) Φ id := by
  obtain ⟨c, hc, τ₀, hτ₀, hΦ⟩ := h
  intro hO
  obtain ⟨C, hC⟩ := hO.bound
  have hmem : ∀ᶠ τ in nhdsWithin (0 : ℝ) (Set.Ioi 0),
      τ ∈ Set.Ioo 0 τ₀ ∧ ‖Φ τ‖ ≤ C * ‖id τ‖ :=
    (eventually_mem_set.mpr (inter_mem_nhdsWithin _ (Iio_mem_nhds hτ₀))).and hC
  rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hmem
  obtain ⟨δ, hδ, hball⟩ := hmem
  let M : ℝ := max C 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right C 1)
  let r : ℝ := min (min (δ / 2) (τ₀ / 2)) ((c / (2 * M)) ^ 2)
  have hr_pos : 0 < r := by positivity
  have hr_δ : dist r 0 < δ := by
    rw [Real.dist_eq, sub_zero, abs_of_pos hr_pos]
    exact (min_le_left _ _).trans_lt ((min_le_left _ _).trans_lt (half_lt_self hδ))
  obtain ⟨hr_Ioo, hr_le⟩ := hball hr_δ hr_pos
  have hlow : c * Real.sqrt r ≤ Φ r := hΦ r hr_Ioo
  have hΦ_nn : 0 ≤ Φ r := (by positivity : 0 ≤ c * Real.sqrt r).trans hlow
  rw [Real.norm_of_nonneg hΦ_nn, id_eq, Real.norm_of_nonneg hr_pos.le] at hr_le
  have hsqrt_le : Real.sqrt r ≤ c / (2 * M) :=
    (Real.sqrt_le_sqrt (min_le_right _ _)).trans_eq (Real.sqrt_sq (by positivity))
  have hchain : c * Real.sqrt r ≤ M * Real.sqrt r * Real.sqrt r := by
    calc
      c * Real.sqrt r ≤ C * r := hlow.trans hr_le
      _ ≤ M * r := mul_le_mul_of_nonneg_right (le_max_left C 1) hr_pos.le
      _ = M * Real.sqrt r * Real.sqrt r := by rw [mul_assoc, Real.mul_self_sqrt hr_pos.le]
  have hc_le : c ≤ M * Real.sqrt r := le_of_mul_le_mul_right hchain (Real.sqrt_pos.mpr hr_pos)
  have hc_half : M * Real.sqrt r ≤ c / 2 :=
    (mul_le_mul_of_nonneg_left hsqrt_le hM.le).trans_eq (by field_simp)
  linarith

end AsymptoticsHelpers

/-! ### Nonnegative time cutoffs and almost-everywhere Grönwall inequalities -/

section TimeCutoffAndGronwall

/-- Smooth nonnegative time-cutoff test function on `[0, T)` vanishing identically to the right
of some strict sub-horizon `T₁ < T`. -/
def IsNonnegTimeCutoff (T : ℝ) (θ : ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) θ ∧ (∀ t, 0 ≤ θ t) ∧ ∃ T₁ < T, ∀ t ≥ T₁, θ t = 0

theorem isNonnegTimeCutoff_def (T : ℝ) (θ : ℝ → ℝ) :
    IsNonnegTimeCutoff T θ =
      (ContDiff ℝ (⊤ : ℕ∞) θ ∧ (∀ t, 0 ≤ θ t) ∧ ∃ T₁ < T, ∀ t ≥ T₁, θ t = 0) := by rfl

@[simp] theorem isNonnegTimeCutoff_iff (T : ℝ) (θ : ℝ → ℝ) :
    IsNonnegTimeCutoff T θ ↔
      ContDiff ℝ (⊤ : ℕ∞) θ ∧ (∀ t, 0 ≤ θ t) ∧ ∃ T₁ < T, ∀ t ≥ T₁, θ t = 0 := by rfl

theorem IsNonnegTimeCutoff.contDiff {T : ℝ} {θ : ℝ → ℝ} (hθ : IsNonnegTimeCutoff T θ) :
    ContDiff ℝ (⊤ : ℕ∞) θ := hθ.1

theorem IsNonnegTimeCutoff.nonneg {T : ℝ} {θ : ℝ → ℝ} (hθ : IsNonnegTimeCutoff T θ) (t : ℝ) :
    0 ≤ θ t := hθ.2.1 t

theorem IsNonnegTimeCutoff.exists_eq_zero {T : ℝ} {θ : ℝ → ℝ} (hθ : IsNonnegTimeCutoff T θ) :
    ∃ T₁ < T, ∀ t ≥ T₁, θ t = 0 := hθ.2.2

/-- Every `IsNonnegTimeCutoff T θ` vanishes for `t ≥ T`. -/
theorem IsNonnegTimeCutoff.apply_of_ge {T : ℝ} {θ : ℝ → ℝ} (hθ : IsNonnegTimeCutoff T θ)
    {t : ℝ} (ht : T ≤ t) : θ t = 0 := by
  obtain ⟨T₁, hT₁, hzero⟩ := hθ.2.2; exact hzero t (hT₁.le.trans ht)

theorem IsNonnegTimeCutoff.eval_horizon {T : ℝ} {θ : ℝ → ℝ} (hθ : IsNonnegTimeCutoff T θ) :
    θ T = 0 := hθ.apply_of_ge le_rfl

/-- Almost-everywhere integral Grönwall inequality on `(a, b)`: if `φ` is integrable on `(a, b)`,
`0 ≤ K`, and `φ t ≤ c + K * ∫ s in a..t, φ s` for almost every `t ∈ (a, b)`, then
`φ t ≤ c * Real.exp (K * (t - a))` for almost every `t ∈ (a, b)`. -/
theorem ae_le_mul_exp_of_ae_le_add_mul_integral {φ : ℝ → ℝ} {a b c K : ℝ}
    (hab : a ≤ b) (hφ : IntegrableOn φ (Set.Ioo a b) volume) (hK : 0 ≤ K)
    (h : ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), φ t ≤ c + K * ∫ s in a..t, φ s) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo a b)), φ t ≤ c * Real.exp (K * (t - a)) := by
  have hint : IntegrableOn φ (Set.Icc a b) volume := by
    rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  let Ψ : ℝ → ℝ := fun t ↦ ∫ s in a..t, φ s
  let G : ℝ → ℝ := fun t ↦ c + K * Ψ t
  let Φ : ℝ → ℝ := fun t ↦ ∫ s in a..t, G s
  have hΨ_cont : ContinuousOn Ψ (Set.Icc a b) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rwa [uIcc_of_le hab] : IntegrableOn φ (uIcc a b) volume)
    rwa [uIcc_of_le hab] at hprim
  have hG_cont : ContinuousOn G (Set.Icc a b) :=
    continuousOn_const.add (continuousOn_const.mul hΨ_cont)
  have hG_int : IntegrableOn G (Set.Icc a b) volume := hG_cont.integrableOn_Icc
  have hderivΦ (x : ℝ) (hx : x ∈ Set.Ico a b) : HasDerivWithinAt Φ (G x) (Set.Ici x) x := by
    have hmem : Set.Icc a b ∈ 𝓝[>] x := Icc_mem_nhdsGT_of_mem hx
    have hsub : uIcc a x ⊆ Set.Icc a b := by
      rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2.le
    refine intervalIntegral.integral_hasDerivWithinAt_right
      (hG_int.mono_set hsub).intervalIntegrable ?_
      ((hG_cont x (Ico_subset_Icc_self hx)).mono_of_mem_nhdsWithin hmem)
    exact (hG_cont.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x).filter_mono
      (nhdsWithin_le_of_mem hmem)
  have hae_unres : ∀ᵐ s ∂volume, s ∈ Set.Ioo a b → φ s ≤ G s :=
    (ae_restrict_iff' measurableSet_Ioo).mp h
  have hslope_le (x : ℝ) (hx : x ∈ Set.Ico a b) :
      ∀ᶠ z in 𝓝[>] x, (z - x)⁻¹ * (Ψ z - Ψ x) ≤ (z - x)⁻¹ * (Φ z - Φ x) := by
    filter_upwards [Ioc_mem_nhdsGT hx.2] with z hz
    have hsub_ax : uIcc a x ⊆ Set.Icc a b := by
      rw [uIcc_of_le hx.1]; exact Icc_subset_Icc_right hx.2.le
    have hsub_xz : uIcc x z ⊆ Set.Icc a b := by
      rw [uIcc_of_le hz.1.le]; exact Icc_subset_Icc hx.1 hz.2
    have hax : IntervalIntegrable φ volume a x := (hint.mono_set hsub_ax).intervalIntegrable
    have hxz : IntervalIntegrable φ volume x z := (hint.mono_set hsub_xz).intervalIntegrable
    have hGax : IntervalIntegrable G volume a x := (hG_int.mono_set hsub_ax).intervalIntegrable
    have hGxz : IntervalIntegrable G volume x z := (hG_int.mono_set hsub_xz).intervalIntegrable
    have hΨ_sub : Ψ z - Ψ x = ∫ s in x..z, φ s := by
      linarith [intervalIntegral.integral_add_adjacent_intervals hax hxz]
    have hΦ_sub : Φ z - Φ x = ∫ s in x..z, G s := by
      linarith [intervalIntegral.integral_add_adjacent_intervals hGax hGxz]
    have hle_int : ∫ s in x..z, φ s ≤ ∫ s in x..z, G s := by
      refine intervalIntegral.integral_mono_ae_restrict hz.1.le hxz hGxz ?_
      rw [Filter.EventuallyLE, ae_restrict_iff' measurableSet_Icc]
      filter_upwards [hae_unres, (by simp [ae_iff] : ∀ᵐ s ∂volume, s ≠ x),
        (by simp [ae_iff] : ∀ᵐ s ∂volume, s ≠ z)] with s hs hsx hsz hsIcc
      exact hs ⟨hx.1.trans_lt (lt_of_le_of_ne hsIcc.1 hsx.symm),
        (lt_of_le_of_ne hsIcc.2 hsz).trans_le hz.2⟩
    rw [hΨ_sub, hΦ_sub]
    exact mul_le_mul_of_nonneg_left hle_int (inv_nonneg.mpr (sub_nonneg.mpr hz.1.le))
  have hΨ_bound : ∀ t ∈ Set.Icc a b, Ψ t ≤ gronwallBound 0 K c (t - a) := by
    refine le_gronwallBound_of_liminf_deriv_right_le (f := Ψ) (f' := G) (δ := 0) (K := K) (ε := c)
      hΨ_cont (fun x hx r hr ↦ ?_) (by simp [Ψ]) (fun x _ ↦ by dsimp [G]; linarith)
    exact (((hderivΦ x hx).liminf_right_slope_le hr).and_eventually (hslope_le x hx)).mono
      fun z hz ↦ hz.2.trans_lt hz.1
  filter_upwards [h, self_mem_ae_restrict measurableSet_Ioo] with t ht htIoo
  calc
    φ t ≤ c + K * Ψ t := ht
    _ ≤ c + K * gronwallBound 0 K c (t - a) := by
          gcongr; exact hΨ_bound t (Ioo_subset_Icc_self htIoo)
    _ = c * Real.exp (K * (t - a)) := by
          rcases hK.eq_or_lt with rfl | hKpos
          · simp
          · rw [gronwallBound_of_K_ne_0 hKpos.ne']; field_simp; ring

private theorem integral_deriv_cutoff_mul_primitive {T : ℝ}
    {G θ : ℝ → ℝ} (hG : IntegrableOn G (Set.Ioo 0 T) volume) (hθ : IsNonnegTimeCutoff T θ) :
    ∫ t in Set.Ioo 0 T, deriv θ t * (∫ s in 0..t, G s) =
      - ∫ s in Set.Ioo 0 T, θ s * G s := by
  let μI : Measure ℝ := volume.restrict (Set.Ioo 0 T)
  have : IsFiniteMeasure μI := ⟨by simp [μI, Real.volume_Ioo]⟩
  have hθ'_int : Integrable (deriv θ) μI :=
    ((hθ.1.continuous_deriv (by simp)).continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self)
  let U : Set (ℝ × ℝ) := {p : ℝ × ℝ | p.2 < p.1}
  let K2 : ℝ × ℝ → ℝ := U.indicator (fun p ↦ deriv θ p.1 * G p.2)
  have hK2_int : Integrable K2 (μI.prod μI) :=
    (hθ'_int.mul_prod hG).indicator (isOpen_lt continuous_snd continuous_fst).measurableSet
  have hiter1 : ∫ p, K2 p ∂(μI.prod μI) =
      ∫ t in Set.Ioo 0 T, deriv θ t * (∫ s in 0..t, G s) := by
    rw [integral_prod K2 hK2_int]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦ ?_
    have hind : (fun s ↦ K2 (t, s)) =ᵐ[μI]
        (Set.Ioo 0 t).indicator (fun s ↦ deriv θ t * G s) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with s hs
      by_cases hst : s < t
      · simp [K2, U, hs.1, hst]
      · simp [K2, U, hst]
    rw [integral_congr_ae hind, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_right ht.2.le),
      integral_const_mul, intervalIntegral.integral_of_le ht.1.le, restrict_Ioo_eq_restrict_Ioc]
  have hiter2 : ∫ p, K2 p ∂(μI.prod μI) = - ∫ s in Set.Ioo 0 T, θ s * G s := by
    rw [integral_prod_symm K2 hK2_int, ← integral_neg]
    refine setIntegral_congr_fun measurableSet_Ioo fun s hs ↦ ?_
    have hind : (fun t ↦ K2 (t, s)) =ᵐ[μI]
        (Set.Ioo s T).indicator (fun t ↦ deriv θ t * G s) := by
      filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
      by_cases hst : s < t
      · simp [K2, U, ht.2, hst]
      · simp [K2, U, hst]
    rw [integral_congr_ae hind, integral_indicator measurableSet_Ioo,
      Measure.restrict_restrict_of_subset (Ioo_subset_Ioo_left hs.1.le),
      integral_mul_const, restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hs.2.le,
      intervalIntegral.integral_deriv_of_contDiffOn_Icc
        ((hθ.1.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contDiffOn) hs.2.le,
      hθ.eval_horizon, zero_sub, neg_mul]
  exact hiter1.symm.trans hiter2

/-- Distributional time-cutoff inequality implies the corresponding pointwise almost-everywhere
integral inequality on `(0, T)`. -/
theorem ae_le_add_integral_of_time_cutoff_ineq {E G : ℝ → ℝ} {T E₀ : ℝ}
    (hT : 0 < T) (hE : IntegrableOn E (Set.Ioo 0 T) volume)
    (hG : IntegrableOn G (Set.Ioo 0 T) volume)
    (hineq : ∀ θ : ℝ → ℝ, IsNonnegTimeCutoff T θ →
      - (∫ t in Set.Ioo 0 T, deriv θ t * E t) - θ 0 * E₀ ≤
        ∫ t in Set.Ioo 0 T, θ t * G t) :
    ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), E t ≤ E₀ + ∫ s in 0..t, G s := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) := ⟨by simp [Real.volume_Ioo]⟩
  let ΨG : ℝ → ℝ := fun t ↦ ∫ s in 0..t, G s
  let H : ℝ → ℝ := fun t ↦ E t - E₀ - ΨG t
  have hΨG_cont : ContinuousOn ΨG (Set.Icc 0 T) := by
    have hprim := intervalIntegral.continuousOn_primitive_interval (μ := volume)
      (by rwa [uIcc_of_le hT.le, IntegrableOn,
        Measure.restrict_congr_set Ioo_ae_eq_Icc.symm] : IntegrableOn G (uIcc 0 T) volume)
    rwa [uIcc_of_le hT.le] at hprim
  have hΨG_int : IntegrableOn ΨG (Set.Ioo 0 T) volume :=
    hΨG_cont.integrableOn_Icc.mono_set Ioo_subset_Icc_self
  have hH_int : IntegrableOn H (Set.Ioo 0 T) volume :=
    (hE.sub (integrable_const E₀)).sub hΨG_int
  have hH_cutoff : ∀ θ : ℝ → ℝ, IsNonnegTimeCutoff T θ →
      - ∫ t in Set.Ioo 0 T, deriv θ t * H t ≤ 0 := by
    intro θ hθ
    have hθ'cont : Continuous (deriv θ) := hθ.1.continuous_deriv (by simp)
    obtain ⟨M, hM⟩ := isCompact_Icc.exists_bound_of_continuousOn hθ'cont.continuousOn (s := Icc 0 T)
    have hbdd : ∀ᵐ t ∂(volume.restrict (Set.Ioo 0 T)), ‖deriv θ t‖ ≤ M :=
      (ae_restrict_iff' measurableSet_Ioo).mpr
        (Eventually.of_forall fun t ht ↦ hM t (Ioo_subset_Icc_self ht))
    have hint_E := hE.bdd_mul (hθ'cont.continuousOn.aestronglyMeasurable measurableSet_Ioo) hbdd
    have hint_c : IntegrableOn (fun t ↦ deriv θ t * E₀) (Set.Ioo 0 T) volume :=
      (hθ'cont.continuousOn.integrableOn_Icc.mono_set Ioo_subset_Icc_self).mul_const E₀
    have hint_Ψ := hΨG_int.bdd_mul
      (hθ'cont.continuousOn.aestronglyMeasurable measurableSet_Ioo) hbdd
    have hint_Ec : IntegrableOn (fun t ↦ deriv θ t * E t - deriv θ t * E₀) (Set.Ioo 0 T) volume :=
      hint_E.sub hint_c
    have hsplit : ∫ t in Set.Ioo 0 T, deriv θ t * H t =
        (∫ t in Set.Ioo 0 T, deriv θ t * E t) - (∫ t in Set.Ioo 0 T, deriv θ t * E₀) -
          (∫ t in Set.Ioo 0 T, deriv θ t * ΨG t) := by
      have hfun : (fun t ↦ deriv θ t * H t) =
          fun t ↦ (deriv θ t * E t - deriv θ t * E₀) - deriv θ t * ΨG t := by
        ext t; dsimp [H]; ring
      rw [hfun, integral_sub hint_Ec hint_Ψ, integral_sub hint_E hint_c]
    have hftc_θ : ∫ t in Set.Ioo 0 T, deriv θ t * E₀ = -(θ 0 * E₀) := by
      rw [integral_mul_const, restrict_Ioo_eq_restrict_Ioc,
        ← intervalIntegral.integral_of_le hT.le,
        intervalIntegral.integral_deriv_of_contDiffOn_Icc
          ((hθ.1.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))).contDiffOn) hT.le,
        hθ.eval_horizon, zero_sub, neg_mul]
    rw [hsplit, hftc_θ, integral_deriv_cutoff_mul_primitive hG hθ]
    linarith [hineq θ hθ]
  have hH_bump : ∀ ρ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ρ → (∀ t, 0 ≤ ρ t) →
      (∃ T₁ < T, ∀ t ≥ T₁, ρ t = 0) → ∫ t in Set.Ioo 0 T, ρ t * H t ≤ 0 := by
    intro ρ hρ_smooth hρ_nn ⟨T₁, hT₁T, hρ_zero⟩
    let θ : ℝ → ℝ := fun t ↦ ∫ s in t..T, ρ s
    have hderiv_θ : ∀ t, HasDerivAt θ (-ρ t) t := by
      intro t
      have hsymm : θ = fun s ↦ - ∫ u in T..s, ρ u := by
        ext s; dsimp [θ]; rw [intervalIntegral.integral_symm]
      rw [hsymm]
      exact (hρ_smooth.continuous.integral_hasStrictDerivAt T t).hasDerivAt.neg
    have hderiv_eq : deriv θ = fun t ↦ -ρ t := funext fun t ↦ (hderiv_θ t).deriv
    have hθ_smooth : ContDiff ℝ (⊤ : ℕ∞) θ :=
      contDiff_infty_iff_deriv.mpr
        ⟨fun t ↦ (hderiv_θ t).differentiableAt, hderiv_eq ▸ hρ_smooth.neg⟩
    have hθ_zero : ∀ t ≥ T₁, θ t = 0 := by
      intro t ht
      have hcongr : ∫ s in t..T, ρ s = ∫ _ in t..T, (0 : ℝ) := by
        refine intervalIntegral.integral_congr fun s hs ↦ hρ_zero s ?_
        rcases le_or_gt t T with htT | htT
        · rw [uIcc_of_le htT] at hs; exact ht.trans hs.1
        · rw [uIcc_of_ge htT.le] at hs; exact hT₁T.le.trans hs.1
      simpa [θ] using hcongr
    have hθ_nn : ∀ t, 0 ≤ θ t := fun t ↦ by
      rcases le_or_gt T₁ t with ht | ht
      · simp [hθ_zero t ht]
      · exact intervalIntegral.integral_nonneg (ht.le.trans hT₁T.le) fun s _ ↦ hρ_nn s
    have hres := hH_cutoff θ ⟨hθ_smooth, hθ_nn, T₁, hT₁T, hθ_zero⟩
    simpa [hderiv_eq, neg_mul, integral_neg] using hres
  have hH_interval : ∀ a b : ℝ, 0 < a → a < b → b < T → ∫ t in a..b, H t ≤ 0 := by
    intro a b ha hab hbT
    let c : ℝ := (a + b) / 2
    let rIn : ℝ := (b - a) / 2
    have hrIn : 0 < rIn := by dsimp [rIn]; linarith
    let δ₀ : ℝ := min a (T - b) / 2
    have hδ₀ : 0 < δ₀ := div_pos (lt_min ha (sub_pos.mpr hbT)) zero_lt_two
    let δ : ℕ → ℝ := fun n ↦ δ₀ / ((n : ℝ) + 1)
    have hδ_pos : ∀ n, 0 < δ n := fun n ↦ div_pos hδ₀ (by positivity)
    have hδ_le : ∀ n, δ n ≤ δ₀ := fun n ↦
      div_le_self hδ₀.le (by linarith [Nat.cast_nonneg (α := ℝ) n])
    have hδ_tendsto : Tendsto δ atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    let B : ℕ → ContDiffBump c := fun n ↦
      { rIn := rIn, rOut := rIn + δ n, rIn_pos := hrIn, rIn_lt_rOut := by linarith [hδ_pos n] }
    have h_int_le : ∀ n, ∫ t in Set.Ioo 0 T, B n t * H t ≤ 0 := fun n ↦ by
      refine hH_bump (fun t ↦ B n t) (B n).contDiff (fun t ↦ (B n).nonneg' t) ⟨b + δ₀, ?_, ?_⟩
      · have h1 : δ₀ ≤ (T - b) / 2 :=
          div_le_div_of_nonneg_right (min_le_right a (T - b)) zero_le_two
        linarith
      · intro t ht
        apply Function.notMem_support.mp
        rw [(B n).support_eq, Metric.mem_ball, Real.dist_eq, not_lt]
        have h1 : rIn + δ n ≤ t - c := by dsimp [c, rIn]; linarith [hδ_le n]
        exact h1.trans (le_abs_self _)
    have hlim : Tendsto (fun n ↦ ∫ t in Set.Ioo 0 T, B n t * H t) atTop
        (𝓝 (∫ t in Set.Ioo 0 T, (Set.Ioo a b).indicator H t)) := by
      refine tendsto_integral_of_dominated_convergence (fun t ↦ ‖H t‖)
        (fun n ↦ ((B n).contDiff (n := (⊤ : ℕ∞))).continuous.aestronglyMeasurable.mul
          hH_int.aestronglyMeasurable) hH_int.norm (fun n ↦ ?_) ?_
      · filter_upwards with t
        rw [norm_mul, Real.norm_of_nonneg ((B n).nonneg' t)]
        exact mul_le_of_le_one_left (norm_nonneg _) (B n).le_one
      · filter_upwards [ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ t ∂volume, t ≠ a),
          ae_restrict_of_ae (by simp [ae_iff] : ∀ᵐ t ∂volume, t ≠ b)] with t hta htb
        by_cases htab : t ∈ Set.Ioo a b
        · have hmem_cb : t ∈ Metric.closedBall c rIn := by
            rw [Metric.mem_closedBall, Real.dist_eq, abs_le]; dsimp [c, rIn]
            exact ⟨by linarith [htab.1], by linarith [htab.2]⟩
          simp [htab, (B _).one_of_mem_closedBall hmem_cb]
        · simp only [indicator_of_notMem htab]
          have hdist : rIn < |t - c| := by
            rcases lt_or_ge t a with hta' | hta'
            · linarith [neg_le_abs (t - c), show t - c < -rIn by dsimp [c, rIn]; linarith]
            · have hbt : b ≤ t := by
                by_contra hlt; exact htab ⟨lt_of_le_of_ne hta' hta.symm, not_le.mp hlt⟩
              exact (show rIn < t - c by dsimp [c, rIn]; linarith [lt_of_le_of_ne hbt htb.symm])
                |>.trans_le (le_abs_self _)
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [(tendsto_order.1 hδ_tendsto).2 (|t - c| - rIn) (sub_pos.mpr hdist)]
            with n hn
          have hnot : t ∉ Function.support (B n) := by
            rw [(B n).support_eq, Metric.mem_ball, Real.dist_eq]; linarith
          simp [Function.notMem_support.mp hnot]
    have hlim_le : ∫ t in Set.Ioo 0 T, (Set.Ioo a b).indicator H t ≤ 0 :=
      le_of_tendsto hlim (Eventually.of_forall h_int_le)
    have hsub : Set.Ioo a b ⊆ Set.Ioo 0 T := fun t ht ↦ ⟨ha.trans ht.1, ht.2.trans hbT⟩
    rwa [setIntegral_indicator measurableSet_Ioo, inter_eq_right.mpr hsub,
      restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hab.le] at hlim_le
  have hH_Icc : IntegrableOn H (Set.Icc 0 T) volume := by
    rwa [IntegrableOn, Measure.restrict_congr_set Ioo_ae_eq_Icc.symm]
  have hH_ivl : IntervalIntegrable H volume 0 T :=
    (by rwa [uIcc_of_le hT.le] : IntegrableOn H (uIcc 0 T) volume).intervalIntegrable
  rw [ae_restrict_iff' measurableSet_Ioo]
  filter_upwards [hH_ivl.ae_hasDerivAt_integral] with t ht htIoo
  have ht_uIcc : t ∈ uIcc 0 T := by rw [uIcc_of_le hT.le]; exact Ioo_subset_Icc_self htIoo
  have hdt : HasDerivAt (fun x ↦ ∫ s in 0..x, H s) (H t) t := ht ht_uIcc 0 left_mem_uIcc
  have hH_nonpos : H t ≤ 0 := by
    refine le_of_tendsto
      ((hasDerivAt_iff_tendsto_slope.mp hdt).mono_left
        (nhdsWithin_mono t (s := Set.Ioi t) fun _ hx ↦ ne_of_gt hx))
      ?_
    filter_upwards [Ioo_mem_nhdsGT htIoo.2] with y hy
    have hsub_0t : uIcc 0 t ⊆ Set.Icc 0 T := by
      rw [uIcc_of_le htIoo.1.le]; exact Icc_subset_Icc_right htIoo.2.le
    have hsub_ty : uIcc t y ⊆ Set.Icc 0 T := by
      rw [uIcc_of_le hy.1.le]; exact Icc_subset_Icc htIoo.1.le hy.2.le
    have h0t := (hH_Icc.mono_set hsub_0t).intervalIntegrable
    have hty := (hH_Icc.mono_set hsub_ty).intervalIntegrable
    have hsub_int : (∫ s in 0..y, H s) - (∫ s in 0..t, H s) = ∫ s in t..y, H s := by
      linarith [intervalIntegral.integral_add_adjacent_intervals h0t hty]
    rw [slope_def_field, hsub_int]
    exact div_nonpos_of_nonpos_of_nonneg (hH_interval t y htIoo.1 hy.1 hy.2)
      (sub_nonneg.mpr hy.1.le)
  dsimp [H, ΨG] at hH_nonpos
  linarith

end TimeCutoffAndGronwall

/-! ### Periodic spacetime test functions, weak balance laws, and entropy solutions -/

section PeriodicWeakSolutions

/-- Smooth `L`-periodic spacetime test function on `ℝ × AddCircle L` vanishing identically to the
right of some strict sub-horizon `T₁ < T`. -/
def IsPeriodicSpacetimeTest (L T : ℝ) (φ : ℝ → AddCircle L → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ φ z.1 z.2) ∧ ∃ T₁ < T, ∀ t ≥ T₁, ∀ x, φ t x = 0

theorem isPeriodicSpacetimeTest_def (L T : ℝ) (φ : ℝ → AddCircle L → ℝ) :
    IsPeriodicSpacetimeTest L T φ =
      (ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ φ z.1 z.2) ∧ ∃ T₁ < T, ∀ t ≥ T₁, ∀ x, φ t x = 0) := by
  rfl

@[simp] theorem isPeriodicSpacetimeTest_iff (L T : ℝ) (φ : ℝ → AddCircle L → ℝ) :
    IsPeriodicSpacetimeTest L T φ ↔
      ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ φ z.1 z.2) ∧ ∃ T₁ < T, ∀ t ≥ T₁, ∀ x, φ t x = 0 := by
  rfl

theorem IsPeriodicSpacetimeTest.contDiff_lift {L T : ℝ} {φ : ℝ → AddCircle L → ℝ}
    (hφ : IsPeriodicSpacetimeTest L T φ) : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ φ z.1 z.2) := hφ.1

theorem IsPeriodicSpacetimeTest.exists_eq_zero {L T : ℝ} {φ : ℝ → AddCircle L → ℝ}
    (hφ : IsPeriodicSpacetimeTest L T φ) : ∃ T₁ < T, ∀ t ≥ T₁, ∀ x, φ t x = 0 := hφ.2

/-- Every `IsPeriodicSpacetimeTest L T φ` vanishes for `t ≥ T`. -/
theorem IsPeriodicSpacetimeTest.apply_of_ge {L T : ℝ} {φ : ℝ → AddCircle L → ℝ}
    (hφ : IsPeriodicSpacetimeTest L T φ) {t : ℝ} (ht : T ≤ t) (x : AddCircle L) : φ t x = 0 := by
  obtain ⟨T₁, hT₁, hzero⟩ := hφ.2; exact hzero t (hT₁.le.trans ht) x

theorem IsPeriodicSpacetimeTest.eval_horizon {L T : ℝ} {φ : ℝ → AddCircle L → ℝ}
    (hφ : IsPeriodicSpacetimeTest L T φ) (x : AddCircle L) : φ T x = 0 := hφ.apply_of_ge le_rfl x

theorem isPeriodicSpacetimeTest_zero (L T : ℝ) : IsPeriodicSpacetimeTest L T 0 :=
  ⟨contDiff_const, T - 1, by linarith, fun _ _ _ ↦ rfl⟩

/-- Every `IsNonnegTimeCutoff T θ` defines a spatially constant `IsPeriodicSpacetimeTest`. -/
theorem IsNonnegTimeCutoff.isPeriodicSpacetimeTest_const (L : ℝ) {T : ℝ} {θ : ℝ → ℝ}
    (hθ : IsNonnegTimeCutoff T θ) : IsPeriodicSpacetimeTest L T (fun t _ ↦ θ t) := by
  obtain ⟨T₁, hT₁, hzero⟩ := hθ.2.2
  exact ⟨hθ.1.comp contDiff_fst, T₁, hT₁, fun t ht _ ↦ hzero t ht⟩

/-- Multiplying a smooth periodic spacetime function by `IsNonnegTimeCutoff T θ` yields an
`IsPeriodicSpacetimeTest`. -/
theorem IsNonnegTimeCutoff.isPeriodicSpacetimeTest_mul {L T : ℝ} {θ : ℝ → ℝ}
    (hθ : IsNonnegTimeCutoff T θ) {ψ : ℝ → AddCircle L → ℝ}
    (hψ : ContDiff ℝ (⊤ : ℕ∞) (fun z : ℝ × ℝ ↦ ψ z.1 z.2)) :
    IsPeriodicSpacetimeTest L T (fun t x ↦ θ t * ψ t x) := by
  obtain ⟨T₁, hT₁, hzero⟩ := hθ.2.2
  exact ⟨(hθ.1.comp contDiff_fst).mul hψ, T₁, hT₁, fun t ht _ ↦ by simp [hzero t ht]⟩

/-- Time partial derivative `∂_t φ` of a periodic spacetime function `φ : ℝ → AddCircle L → ℝ`. -/
def periodicTestTimeDeriv {L : ℝ} (φ : ℝ → AddCircle L → ℝ) (t : ℝ) (x : AddCircle L) : ℝ :=
  deriv (fun s ↦ φ s x) t

theorem periodicTestTimeDeriv_def {L : ℝ} (φ : ℝ → AddCircle L → ℝ) (t : ℝ) (x : AddCircle L) :
    periodicTestTimeDeriv φ t x = deriv (fun s ↦ φ s x) t := by rfl

@[simp] theorem periodicTestTimeDeriv_apply {L : ℝ} (φ : ℝ → AddCircle L → ℝ) (t : ℝ)
    (x : AddCircle L) : periodicTestTimeDeriv φ t x = deriv (fun s ↦ φ s x) t := by rfl

/-- The derivative along `ℝ` of the lift of any function `g : AddCircle L → ℝ` is `L`-periodic. -/
theorem periodic_space_deriv_coe {L : ℝ} (g : AddCircle L → ℝ) :
    Function.Periodic (fun y : ℝ ↦ deriv (fun z : ℝ ↦ g z) y) L := fun y ↦ by
  have hshift : (fun z : ℝ ↦ g ((z + L : ℝ) : AddCircle L)) = fun z : ℝ ↦ g z := by ext z; simp
  simpa [hshift] using (deriv_comp_add_const (f := fun z : ℝ ↦ g z) (a := L) (x := y)).symm

/-- Spatial partial derivative `∂_x φ` of a periodic spacetime function `φ : ℝ → AddCircle L → ℝ`,
defined by descending the `L`-periodic derivative of `y ↦ φ t y` along `ℝ → AddCircle L`. -/
def periodicTestSpaceDeriv {L : ℝ} (φ : ℝ → AddCircle L → ℝ) (t : ℝ) : AddCircle L → ℝ :=
  (periodic_space_deriv_coe (φ t)).lift

theorem periodicTestSpaceDeriv_def {L : ℝ} (φ : ℝ → AddCircle L → ℝ) (t : ℝ) :
    periodicTestSpaceDeriv φ t = (periodic_space_deriv_coe (φ t)).lift := by rfl

@[simp] theorem periodicTestSpaceDeriv_coe {L : ℝ} (φ : ℝ → AddCircle L → ℝ) (t x : ℝ) :
    periodicTestSpaceDeriv φ t (x : AddCircle L) = deriv (fun z : ℝ ↦ φ t z) x :=
  Function.Periodic.lift_coe _ x

theorem periodicTestTimeDeriv_const_space (L : ℝ) (θ : ℝ → ℝ) (t : ℝ) (x : AddCircle L) :
    periodicTestTimeDeriv (L := L) (fun s _ ↦ θ s) t x = deriv θ t := by rfl

@[simp] theorem periodicTestSpaceDeriv_const_space (L : ℝ) (θ : ℝ → ℝ) (t : ℝ) (x : AddCircle L) :
    periodicTestSpaceDeriv (L := L) (fun s _ ↦ θ s) t x = 0 := by
  induction x using QuotientAddGroup.induction_on with | H y => simp

/-- Product rule in `t` for `periodicTestTimeDeriv` under left multiplication by `θ : ℝ → ℝ`. -/
theorem periodicTestTimeDeriv_mul_left {L : ℝ} {θ : ℝ → ℝ} {ψ : ℝ → AddCircle L → ℝ}
    {t : ℝ} {x : AddCircle L} (hθ : DifferentiableAt ℝ θ t)
    (hψ : DifferentiableAt ℝ (fun s ↦ ψ s x) t) :
    periodicTestTimeDeriv (fun s y ↦ θ s * ψ s y) t x =
      deriv θ t * ψ t x + θ t * periodicTestTimeDeriv ψ t x := by
  simp only [periodicTestTimeDeriv_apply]; exact deriv_mul hθ hψ

/-- Linearity in `t`-dependent factors for `periodicTestSpaceDeriv`. -/
@[simp] theorem periodicTestSpaceDeriv_mul_left {L : ℝ} (θ : ℝ → ℝ) (ψ : ℝ → AddCircle L → ℝ)
    (t : ℝ) (x : AddCircle L) :
    periodicTestSpaceDeriv (fun s y ↦ θ s * ψ s y) t x = θ t * periodicTestSpaceDeriv ψ t x := by
  induction x using QuotientAddGroup.induction_on with | H y => simp

private theorem continuous_uncurry_of_continuous_lift {L : ℝ} {g : ℝ → AddCircle L → ℝ}
    (hg : Continuous (fun z : ℝ × ℝ ↦ g z.1 z.2)) :
    Continuous (fun z : ℝ × AddCircle L ↦ g z.1 z.2) := by
  let p : ℝ × ℝ → ℝ × AddCircle L := Prod.map id ((↑) : ℝ → AddCircle L)
  have hp_open : IsOpenMap p := IsOpenMap.id.prodMap QuotientAddGroup.isOpenMap_coe
  have hp_cont : Continuous p := continuous_id.prodMap (AddCircle.continuous_mk' L)
  have hp_surj : Function.Surjective p :=
    Function.Surjective.prodMap Function.surjective_id QuotientAddGroup.mk_surjective
  exact (hp_open.isQuotientMap hp_cont hp_surj).continuous_iff.mpr hg

private theorem timeDeriv_coe_eq_fderiv {L : ℝ} {g : ℝ → AddCircle L → ℝ} {t x : ℝ}
    (hg : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ g z.1 z.2) (t, x)) :
    periodicTestTimeDeriv g t (x : AddCircle L) =
      fderiv ℝ (fun z : ℝ × ℝ ↦ g z.1 z.2) (t, x) (1, 0) := by
  rw [periodicTestTimeDeriv_def]
  exact (hg.hasFDerivAt.comp_hasDerivAt t
    (HasDerivAt.prodMk (hasDerivAt_id' t) (hasDerivAt_const t x))).deriv

private theorem spaceDeriv_coe_eq_fderiv {L : ℝ} {g : ℝ → AddCircle L → ℝ} {t x : ℝ}
    (hg : DifferentiableAt ℝ (fun z : ℝ × ℝ ↦ g z.1 z.2) (t, x)) :
    periodicTestSpaceDeriv g t (x : AddCircle L) =
      fderiv ℝ (fun z : ℝ × ℝ ↦ g z.1 z.2) (t, x) (0, 1) := by
  rw [periodicTestSpaceDeriv_coe]
  exact (hg.hasFDerivAt.comp_hasDerivAt x
    (HasDerivAt.prodMk (hasDerivAt_const x t) (hasDerivAt_id x))).deriv

private theorem continuous_timeDeriv_of_contDiff_one {L : ℝ} {g : ℝ → AddCircle L → ℝ}
    (hg : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ g z.1 z.2)) :
    Continuous (fun z : ℝ × AddCircle L ↦ periodicTestTimeDeriv g z.1 z.2) := by
  refine continuous_uncurry_of_continuous_lift ?_
  have hfun : (fun z : ℝ × ℝ ↦ periodicTestTimeDeriv g z.1 (z.2 : AddCircle L)) =
      fun z : ℝ × ℝ ↦ fderiv ℝ (fun w : ℝ × ℝ ↦ g w.1 w.2) z (1, 0) :=
    funext fun z ↦ timeDeriv_coe_eq_fderiv (hg.differentiable one_ne_zero z)
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ ℝ ((1 : ℝ), (0 : ℝ))).continuous.comp
    (hg.continuous_fderiv one_ne_zero)

private theorem continuous_spaceDeriv_of_contDiff_one {L : ℝ} {g : ℝ → AddCircle L → ℝ}
    (hg : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ g z.1 z.2)) :
    Continuous (fun z : ℝ × AddCircle L ↦ periodicTestSpaceDeriv g z.1 z.2) := by
  refine continuous_uncurry_of_continuous_lift ?_
  have hfun : (fun z : ℝ × ℝ ↦ periodicTestSpaceDeriv g z.1 (z.2 : AddCircle L)) =
      fun z : ℝ × ℝ ↦ fderiv ℝ (fun w : ℝ × ℝ ↦ g w.1 w.2) z (0, 1) :=
    funext fun z ↦ spaceDeriv_coe_eq_fderiv (hg.differentiable one_ne_zero z)
  rw [hfun]
  exact (ContinuousLinearMap.apply ℝ ℝ ((0 : ℝ), (1 : ℝ))).continuous.comp
    (hg.continuous_fderiv one_ne_zero)

private theorem integrable_prod_of_continuous {L T : ℝ} [Fact (0 < L)]
    {g : ℝ × AddCircle L → ℝ} (hg : Continuous g) :
    Integrable g ((volume.restrict (Set.Ioo 0 T)).prod volume) := by
  have : IsFiniteMeasure (volume.restrict (Set.Ioo 0 T)) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_univ (X := AddCircle L)))
    |>.exists_bound_of_continuousOn (s := Set.Icc 0 T ×ˢ Set.univ) hg.continuousOn
  refine Integrable.mono' (integrable_const M) hg.aestronglyMeasurable ?_
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae
    (self_mem_ae_restrict measurableSet_Ioo)] with z hz
  exact hM z ⟨Ioo_subset_Icc_self hz, mem_univ z.2⟩

/-- Dafermos periodic weak balance-law solution of `∂_t q_j + ∂_x F_j(q) = S_j(q)` on
`(0, T) × AddCircle L` with initial data `qInit` at `t = 0`. -/
def IsPeriodicWeakBalanceSolution (L T : ℝ) [Fact (0 < L)] {N : ℕ}
    (F S : Fin N → (Fin N → ℝ) → ℝ) (qInit : Fin N → AddCircle L → ℝ)
    (q : Fin N → ℝ → AddCircle L → ℝ) : Prop :=
  (∀ j : Fin N, MemLinfL2 T (q j)) ∧
  (∀ j : Fin N, MemLp (qInit j) 2 volume) ∧
  (∀ j : Fin N, Integrable (fun z : ℝ × AddCircle L ↦ F j (fun i ↦ q i z.1 z.2))
    ((volume.restrict (Ioo 0 T)).prod volume)) ∧
  (∀ j : Fin N, Integrable (fun z : ℝ × AddCircle L ↦ S j (fun i ↦ q i z.1 z.2))
    ((volume.restrict (Ioo 0 T)).prod volume)) ∧
  (∀ (j : Fin N) (φ : ℝ → AddCircle L → ℝ), IsPeriodicSpacetimeTest L T φ →
    - (∫ t in Ioo 0 T, ∫ x : AddCircle L,
        (periodicTestTimeDeriv φ t x * q j t x +
          periodicTestSpaceDeriv φ t x * F j (fun i ↦ q i t x))) -
      (∫ x : AddCircle L, φ 0 x * qInit j x) =
      ∫ t in Ioo 0 T, ∫ x : AddCircle L, φ t x * S j (fun i ↦ q i t x))

theorem isPeriodicWeakBalanceSolution_def (L T : ℝ) [Fact (0 < L)] {N : ℕ}
    (F S : Fin N → (Fin N → ℝ) → ℝ) (qInit : Fin N → AddCircle L → ℝ)
    (q : Fin N → ℝ → AddCircle L → ℝ) :
    IsPeriodicWeakBalanceSolution L T F S qInit q =
      ((∀ j : Fin N, MemLinfL2 T (q j)) ∧
      (∀ j : Fin N, MemLp (qInit j) 2 volume) ∧
      (∀ j : Fin N, Integrable (fun z : ℝ × AddCircle L ↦ F j (fun i ↦ q i z.1 z.2))
        ((volume.restrict (Ioo 0 T)).prod volume)) ∧
      (∀ j : Fin N, Integrable (fun z : ℝ × AddCircle L ↦ S j (fun i ↦ q i z.1 z.2))
        ((volume.restrict (Ioo 0 T)).prod volume)) ∧
      (∀ (j : Fin N) (φ : ℝ → AddCircle L → ℝ), IsPeriodicSpacetimeTest L T φ →
        - (∫ t in Ioo 0 T, ∫ x : AddCircle L,
            (periodicTestTimeDeriv φ t x * q j t x +
              periodicTestSpaceDeriv φ t x * F j (fun i ↦ q i t x))) -
          (∫ x : AddCircle L, φ 0 x * qInit j x) =
          ∫ t in Ioo 0 T, ∫ x : AddCircle L, φ t x * S j (fun i ↦ q i t x))) := by rfl

@[simp]
theorem isPeriodicWeakBalanceSolution_iff (L T : ℝ) [Fact (0 < L)] {N : ℕ}
    (F S : Fin N → (Fin N → ℝ) → ℝ) (qInit : Fin N → AddCircle L → ℝ)
    (q : Fin N → ℝ → AddCircle L → ℝ) :
    IsPeriodicWeakBalanceSolution L T F S qInit q ↔
      (∀ j : Fin N, MemLinfL2 T (q j)) ∧
      (∀ j : Fin N, MemLp (qInit j) 2 volume) ∧
      (∀ j : Fin N, Integrable (fun z : ℝ × AddCircle L ↦ F j (fun i ↦ q i z.1 z.2))
        ((volume.restrict (Ioo 0 T)).prod volume)) ∧
      (∀ j : Fin N, Integrable (fun z : ℝ × AddCircle L ↦ S j (fun i ↦ q i z.1 z.2))
        ((volume.restrict (Ioo 0 T)).prod volume)) ∧
      (∀ (j : Fin N) (φ : ℝ → AddCircle L → ℝ), IsPeriodicSpacetimeTest L T φ →
        - (∫ t in Ioo 0 T, ∫ x : AddCircle L,
            (periodicTestTimeDeriv φ t x * q j t x +
              periodicTestSpaceDeriv φ t x * F j (fun i ↦ q i t x))) -
          (∫ x : AddCircle L, φ 0 x * qInit j x) =
          ∫ t in Ioo 0 T, ∫ x : AddCircle L, φ t x * S j (fun i ↦ q i t x)) := by rfl

section WeakBalanceAPI

variable {L T : ℝ} [Fact (0 < L)] {N : ℕ} {F S : Fin N → (Fin N → ℝ) → ℝ}
  {qInit : Fin N → AddCircle L → ℝ} {q : Fin N → ℝ → AddCircle L → ℝ}

theorem IsPeriodicWeakBalanceSolution.memLinfL2
    (hq : IsPeriodicWeakBalanceSolution L T F S qInit q) (j : Fin N) :
    MemLinfL2 T (q j) := hq.1 j

theorem IsPeriodicWeakBalanceSolution.memLp_init
    (hq : IsPeriodicWeakBalanceSolution L T F S qInit q) (j : Fin N) :
    MemLp (qInit j) 2 volume := hq.2.1 j

theorem IsPeriodicWeakBalanceSolution.integrable_flux
    (hq : IsPeriodicWeakBalanceSolution L T F S qInit q) (j : Fin N) :
    Integrable (fun z : ℝ × AddCircle L ↦ F j (fun i ↦ q i z.1 z.2))
      ((volume.restrict (Ioo 0 T)).prod volume) := hq.2.2.1 j

theorem IsPeriodicWeakBalanceSolution.integrable_source
    (hq : IsPeriodicWeakBalanceSolution L T F S qInit q) (j : Fin N) :
    Integrable (fun z : ℝ × AddCircle L ↦ S j (fun i ↦ q i z.1 z.2))
      ((volume.restrict (Ioo 0 T)).prod volume) := hq.2.2.2.1 j

theorem IsPeriodicWeakBalanceSolution.weak_balance
    (hq : IsPeriodicWeakBalanceSolution L T F S qInit q)
    (j : Fin N) (φ : ℝ → AddCircle L → ℝ) (hφ : IsPeriodicSpacetimeTest L T φ) :
    - (∫ t in Ioo 0 T, ∫ x : AddCircle L,
        (periodicTestTimeDeriv φ t x * q j t x +
          periodicTestSpaceDeriv φ t x * F j (fun i ↦ q i t x))) -
      (∫ x : AddCircle L, φ 0 x * qInit j x) =
      ∫ t in Ioo 0 T, ∫ x : AddCircle L, φ t x * S j (fun i ↦ q i t x) := hq.2.2.2.2 j φ hφ

end WeakBalanceAPI

/-- Dafermos periodic weak entropy solution of `∂_t q_j + ∂_x F_j(q) = S_j(q)` on
`(0, T) × AddCircle L` with entropy-entropy flux pair `(η, ψ)` and entropy production rate `D`,
satisfying the weak inequality `∂_t η(q) + ∂_x ψ(q) ≤ D(q)` up to `t = 0`. -/
def IsPeriodicEntropySolution (L T : ℝ) [Fact (0 < L)] {N : ℕ}
    (F S : Fin N → (Fin N → ℝ) → ℝ) (η ψ D : (Fin N → ℝ) → ℝ)
    (qInit : Fin N → AddCircle L → ℝ) (q : Fin N → ℝ → AddCircle L → ℝ) : Prop :=
  IsPeriodicWeakBalanceSolution L T F S qInit q ∧
  Integrable (fun z : ℝ × AddCircle L ↦ η (fun i ↦ q i z.1 z.2))
    ((volume.restrict (Ioo 0 T)).prod volume) ∧
  Integrable (fun z : ℝ × AddCircle L ↦ ψ (fun i ↦ q i z.1 z.2))
    ((volume.restrict (Ioo 0 T)).prod volume) ∧
  Integrable (fun z : ℝ × AddCircle L ↦ D (fun i ↦ q i z.1 z.2))
    ((volume.restrict (Ioo 0 T)).prod volume) ∧
  Integrable (fun x : AddCircle L ↦ η (fun i ↦ qInit i x)) volume ∧
  (∀ φ : ℝ → AddCircle L → ℝ, IsPeriodicSpacetimeTest L T φ → (∀ t x, 0 ≤ φ t x) →
    - (∫ t in Ioo 0 T, ∫ x : AddCircle L,
        (periodicTestTimeDeriv φ t x * η (fun i ↦ q i t x) +
          periodicTestSpaceDeriv φ t x * ψ (fun i ↦ q i t x))) -
      (∫ x : AddCircle L, φ 0 x * η (fun i ↦ qInit i x)) ≤
      ∫ t in Ioo 0 T, ∫ x : AddCircle L, φ t x * D (fun i ↦ q i t x))

theorem isPeriodicEntropySolution_def (L T : ℝ) [Fact (0 < L)] {N : ℕ}
    (F S : Fin N → (Fin N → ℝ) → ℝ) (η ψ D : (Fin N → ℝ) → ℝ)
    (qInit : Fin N → AddCircle L → ℝ) (q : Fin N → ℝ → AddCircle L → ℝ) :
    IsPeriodicEntropySolution L T F S η ψ D qInit q =
      (IsPeriodicWeakBalanceSolution L T F S qInit q ∧
      Integrable (fun z : ℝ × AddCircle L ↦ η (fun i ↦ q i z.1 z.2))
        ((volume.restrict (Ioo 0 T)).prod volume) ∧
      Integrable (fun z : ℝ × AddCircle L ↦ ψ (fun i ↦ q i z.1 z.2))
        ((volume.restrict (Ioo 0 T)).prod volume) ∧
      Integrable (fun z : ℝ × AddCircle L ↦ D (fun i ↦ q i z.1 z.2))
        ((volume.restrict (Ioo 0 T)).prod volume) ∧
      Integrable (fun x : AddCircle L ↦ η (fun i ↦ qInit i x)) volume ∧
      (∀ φ : ℝ → AddCircle L → ℝ, IsPeriodicSpacetimeTest L T φ → (∀ t x, 0 ≤ φ t x) →
        - (∫ t in Ioo 0 T, ∫ x : AddCircle L,
            (periodicTestTimeDeriv φ t x * η (fun i ↦ q i t x) +
              periodicTestSpaceDeriv φ t x * ψ (fun i ↦ q i t x))) -
          (∫ x : AddCircle L, φ 0 x * η (fun i ↦ qInit i x)) ≤
          ∫ t in Ioo 0 T, ∫ x : AddCircle L, φ t x * D (fun i ↦ q i t x))) := by rfl

@[simp]
theorem isPeriodicEntropySolution_iff (L T : ℝ) [Fact (0 < L)] {N : ℕ}
    (F S : Fin N → (Fin N → ℝ) → ℝ) (η ψ D : (Fin N → ℝ) → ℝ)
    (qInit : Fin N → AddCircle L → ℝ) (q : Fin N → ℝ → AddCircle L → ℝ) :
    IsPeriodicEntropySolution L T F S η ψ D qInit q ↔
      IsPeriodicWeakBalanceSolution L T F S qInit q ∧
      Integrable (fun z : ℝ × AddCircle L ↦ η (fun i ↦ q i z.1 z.2))
        ((volume.restrict (Ioo 0 T)).prod volume) ∧
      Integrable (fun z : ℝ × AddCircle L ↦ ψ (fun i ↦ q i z.1 z.2))
        ((volume.restrict (Ioo 0 T)).prod volume) ∧
      Integrable (fun z : ℝ × AddCircle L ↦ D (fun i ↦ q i z.1 z.2))
        ((volume.restrict (Ioo 0 T)).prod volume) ∧
      Integrable (fun x : AddCircle L ↦ η (fun i ↦ qInit i x)) volume ∧
      (∀ φ : ℝ → AddCircle L → ℝ, IsPeriodicSpacetimeTest L T φ → (∀ t x, 0 ≤ φ t x) →
        - (∫ t in Ioo 0 T, ∫ x : AddCircle L,
            (periodicTestTimeDeriv φ t x * η (fun i ↦ q i t x) +
              periodicTestSpaceDeriv φ t x * ψ (fun i ↦ q i t x))) -
          (∫ x : AddCircle L, φ 0 x * η (fun i ↦ qInit i x)) ≤
          ∫ t in Ioo 0 T, ∫ x : AddCircle L, φ t x * D (fun i ↦ q i t x)) := by rfl

section EntropyAPI

variable {L T : ℝ} [Fact (0 < L)] {N : ℕ} {F S : Fin N → (Fin N → ℝ) → ℝ}
  {η ψ D : (Fin N → ℝ) → ℝ} {qInit : Fin N → AddCircle L → ℝ}
  {q : Fin N → ℝ → AddCircle L → ℝ}

theorem IsPeriodicEntropySolution.toIsPeriodicWeakBalanceSolution
    (hq : IsPeriodicEntropySolution L T F S η ψ D qInit q) :
    IsPeriodicWeakBalanceSolution L T F S qInit q := hq.1

theorem IsPeriodicEntropySolution.memLinfL2
    (hq : IsPeriodicEntropySolution L T F S η ψ D qInit q) (j : Fin N) :
    MemLinfL2 T (q j) := hq.1.memLinfL2 j

theorem IsPeriodicEntropySolution.memLp_init
    (hq : IsPeriodicEntropySolution L T F S η ψ D qInit q) (j : Fin N) :
    MemLp (qInit j) 2 volume := hq.1.memLp_init j

theorem IsPeriodicEntropySolution.integrable_flux
    (hq : IsPeriodicEntropySolution L T F S η ψ D qInit q) (j : Fin N) :
    Integrable (fun z : ℝ × AddCircle L ↦ F j (fun i ↦ q i z.1 z.2))
      ((volume.restrict (Ioo 0 T)).prod volume) := hq.1.integrable_flux j

theorem IsPeriodicEntropySolution.integrable_source
    (hq : IsPeriodicEntropySolution L T F S η ψ D qInit q) (j : Fin N) :
    Integrable (fun z : ℝ × AddCircle L ↦ S j (fun i ↦ q i z.1 z.2))
      ((volume.restrict (Ioo 0 T)).prod volume) := hq.1.integrable_source j

theorem IsPeriodicEntropySolution.weak_balance
    (hq : IsPeriodicEntropySolution L T F S η ψ D qInit q)
    (j : Fin N) (φ : ℝ → AddCircle L → ℝ) (hφ : IsPeriodicSpacetimeTest L T φ) :
    - (∫ t in Ioo 0 T, ∫ x : AddCircle L,
        (periodicTestTimeDeriv φ t x * q j t x +
          periodicTestSpaceDeriv φ t x * F j (fun i ↦ q i t x))) -
      (∫ x : AddCircle L, φ 0 x * qInit j x) =
      ∫ t in Ioo 0 T, ∫ x : AddCircle L, φ t x * S j (fun i ↦ q i t x) :=
  hq.1.weak_balance j φ hφ

theorem IsPeriodicEntropySolution.integrable_entropy
    (hq : IsPeriodicEntropySolution L T F S η ψ D qInit q) :
    Integrable (fun z : ℝ × AddCircle L ↦ η (fun i ↦ q i z.1 z.2))
      ((volume.restrict (Ioo 0 T)).prod volume) := hq.2.1

theorem IsPeriodicEntropySolution.integrable_entropyFlux
    (hq : IsPeriodicEntropySolution L T F S η ψ D qInit q) :
    Integrable (fun z : ℝ × AddCircle L ↦ ψ (fun i ↦ q i z.1 z.2))
      ((volume.restrict (Ioo 0 T)).prod volume) := hq.2.2.1

theorem IsPeriodicEntropySolution.integrable_dissipation
    (hq : IsPeriodicEntropySolution L T F S η ψ D qInit q) :
    Integrable (fun z : ℝ × AddCircle L ↦ D (fun i ↦ q i z.1 z.2))
      ((volume.restrict (Ioo 0 T)).prod volume) := hq.2.2.2.1

theorem IsPeriodicEntropySolution.integrable_entropy_init
    (hq : IsPeriodicEntropySolution L T F S η ψ D qInit q) :
    Integrable (fun x : AddCircle L ↦ η (fun i ↦ qInit i x)) volume := hq.2.2.2.2.1

theorem IsPeriodicEntropySolution.entropy_ineq
    (hq : IsPeriodicEntropySolution L T F S η ψ D qInit q)
    (φ : ℝ → AddCircle L → ℝ) (hφ : IsPeriodicSpacetimeTest L T φ)
    (hφ_nn : ∀ t x, 0 ≤ φ t x) :
    - (∫ t in Ioo 0 T, ∫ x : AddCircle L,
        (periodicTestTimeDeriv φ t x * η (fun i ↦ q i t x) +
          periodicTestSpaceDeriv φ t x * ψ (fun i ↦ q i t x))) -
      (∫ x : AddCircle L, φ 0 x * η (fun i ↦ qInit i x)) ≤
      ∫ t in Ioo 0 T, ∫ x : AddCircle L, φ t x * D (fun i ↦ q i t x) :=
  hq.2.2.2.2.2 φ hφ hφ_nn

/-- Spatially integrated entropy inequality obtained by testing `IsPeriodicEntropySolution` with a
spatially constant nonnegative time cutoff `φ(t, x) := θ(t)`. -/
theorem IsPeriodicEntropySolution.time_cutoff_entropy_ineq
    (hq : IsPeriodicEntropySolution L T F S η ψ D qInit q)
    {θ : ℝ → ℝ} (hθ : IsNonnegTimeCutoff T θ) :
    - (∫ t in Ioo 0 T, deriv θ t * (∫ x : AddCircle L, η (fun i ↦ q i t x))) -
      θ 0 * (∫ x : AddCircle L, η (fun i ↦ qInit i x)) ≤
      ∫ t in Ioo 0 T, θ t * (∫ x : AddCircle L, D (fun i ↦ q i t x)) := by
  simpa [integral_const_mul] using
    hq.entropy_ineq (fun t _ ↦ θ t) (hθ.isPeriodicSpacetimeTest_const L) (fun t _ ↦ hθ.nonneg t)

end EntropyAPI

private theorem periodic_space_ibp_c1 {L : ℝ} [hL : Fact (0 < L)] {u v : AddCircle L → ℝ}
    (hu : ContDiff ℝ 1 (fun y : ℝ ↦ u y)) (hv : ContDiff ℝ 1 (fun y : ℝ ↦ v y)) :
    ∫ x : AddCircle L,
      ((periodic_space_deriv_coe u).lift x * v x + u x * (periodic_space_deriv_coe v).lift x) =
        0 := by
  rw [← AddCircle.intervalIntegral_preimage L 0, zero_add]
  have hderiv : ∀ y : ℝ, deriv (fun z : ℝ ↦ u z * v z) y =
      (periodic_space_deriv_coe u).lift (y : AddCircle L) * v y +
        u y * (periodic_space_deriv_coe v).lift (y : AddCircle L) := fun y ↦ by
    rw [Function.Periodic.lift_coe, Function.Periodic.lift_coe]
    exact deriv_mul (hu.differentiable one_ne_zero y) (hv.differentiable one_ne_zero y)
  simp_rw [← hderiv]
  rw [intervalIntegral.integral_deriv_of_contDiffOn_Icc (hu.mul hv).contDiffOn hL.out.le]
  have h0L : ((L : ℝ) : AddCircle L) = (0 : ℝ) := by simp
  simp [h0L]

private theorem classical_weak_pairing_ibp {L T : ℝ} [Fact (0 < L)] (hT : 0 < T)
    (φ U V : ℝ → AddCircle L → ℝ)
    (hφ : IsPeriodicSpacetimeTest L T φ)
    (hU : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ U z.1 z.2))
    (hV : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ V z.1 z.2)) :
    - (∫ t in Set.Ioo 0 T, ∫ x : AddCircle L,
        (periodicTestTimeDeriv φ t x * U t x + periodicTestSpaceDeriv φ t x * V t x)) -
      (∫ x : AddCircle L, φ 0 x * U 0 x) =
      ∫ t in Set.Ioo 0 T, ∫ x : AddCircle L,
        φ t x * (periodicTestTimeDeriv U t x + periodicTestSpaceDeriv V t x) := by
  have hφ1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ φ z.1 z.2) :=
    hφ.1.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))
  have hc_φ := continuous_uncurry_of_continuous_lift hφ1.continuous
  have hc_dtφ := continuous_timeDeriv_of_contDiff_one hφ1
  have hc_dxφ := continuous_spaceDeriv_of_contDiff_one hφ1
  have hc_U := continuous_uncurry_of_continuous_lift hU.continuous
  have hc_dtU := continuous_timeDeriv_of_contDiff_one hU
  have hc_V := continuous_uncurry_of_continuous_lift hV.continuous
  have hc_dxV := continuous_spaceDeriv_of_contDiff_one hV
  have hint_t1 : Integrable (fun z : ℝ × AddCircle L ↦ periodicTestTimeDeriv φ z.1 z.2 * U z.1 z.2)
      ((volume.restrict (Set.Ioo 0 T)).prod volume) :=
    integrable_prod_of_continuous (T := T) (hc_dtφ.mul hc_U)
  have hint_x1 : Integrable (fun z : ℝ × AddCircle L ↦ periodicTestSpaceDeriv φ z.1 z.2 * V z.1 z.2)
      ((volume.restrict (Set.Ioo 0 T)).prod volume) :=
    integrable_prod_of_continuous (T := T) (hc_dxφ.mul hc_V)
  have hint_t2 : Integrable (fun z : ℝ × AddCircle L ↦ φ z.1 z.2 * periodicTestTimeDeriv U z.1 z.2)
      ((volume.restrict (Set.Ioo 0 T)).prod volume) :=
    integrable_prod_of_continuous (T := T) (hc_φ.mul hc_dtU)
  have hint_x2 : Integrable (fun z : ℝ × AddCircle L ↦ φ z.1 z.2 * periodicTestSpaceDeriv V z.1 z.2)
      ((volume.restrict (Set.Ioo 0 T)).prod volume) :=
    integrable_prod_of_continuous (T := T) (hc_φ.mul hc_dxV)
  have h_time : - (∫ t in Set.Ioo 0 T, ∫ x : AddCircle L, periodicTestTimeDeriv φ t x * U t x) -
      (∫ x : AddCircle L, φ 0 x * U 0 x) =
      ∫ t in Set.Ioo 0 T, ∫ x : AddCircle L, φ t x * periodicTestTimeDeriv U t x := by
    rw [← integral_prod _ hint_t1, integral_prod_symm _ hint_t1,
      ← integral_prod _ hint_t2, integral_prod_symm _ hint_t2]
    have hpt : ∀ x : AddCircle L,
        (∫ t in Set.Ioo 0 T, periodicTestTimeDeriv φ t x * U t x) + φ 0 x * U 0 x =
          - ∫ t in Set.Ioo 0 T, φ t x * periodicTestTimeDeriv U t x := fun x ↦ by
      induction x using QuotientAddGroup.induction_on with
      | H y =>
        have hφy : ContDiff ℝ 1 (fun s : ℝ ↦ φ s (y : AddCircle L)) :=
          hφ1.comp (contDiff_id.prodMk contDiff_const)
        have hUy : ContDiff ℝ 1 (fun s : ℝ ↦ U s (y : AddCircle L)) :=
          hU.comp (contDiff_id.prodMk contDiff_const)
        have hprod_eq : ∀ s : ℝ, deriv (fun r ↦ φ r (y : AddCircle L) * U r (y : AddCircle L)) s =
            periodicTestTimeDeriv φ s y * U s y + φ s y * periodicTestTimeDeriv U s y := fun s ↦
          deriv_mul (hφy.differentiable one_ne_zero s) (hUy.differentiable one_ne_zero s)
        have hi1 : IntegrableOn (fun s ↦ periodicTestTimeDeriv φ s y * U s y)
            (Set.Ioo 0 T) volume :=
          ((hφy.continuous_deriv le_rfl).mul hUy.continuous).continuousOn.integrableOn_Icc
            |>.mono_set Ioo_subset_Icc_self
        have hi2 : IntegrableOn (fun s ↦ φ s y * periodicTestTimeDeriv U s y)
            (Set.Ioo 0 T) volume :=
          (hφy.continuous.mul (hUy.continuous_deriv le_rfl)).continuousOn.integrableOn_Icc
            |>.mono_set Ioo_subset_Icc_self
        have hsum_int : (∫ s in Set.Ioo 0 T, periodicTestTimeDeriv φ s y * U s y) +
            (∫ s in Set.Ioo 0 T, φ s y * periodicTestTimeDeriv U s y) = - (φ 0 y * U 0 y) := by
          rw [← integral_add hi1 hi2]
          simp_rw [← hprod_eq]
          rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hT.le,
            intervalIntegral.integral_deriv_of_contDiffOn_Icc (hφy.mul hUy).contDiffOn hT.le,
            hφ.eval_horizon, zero_mul, zero_sub]
        linarith
    have hi_lhs : Integrable (fun x : AddCircle L ↦
        ∫ t in Set.Ioo 0 T, periodicTestTimeDeriv φ t x * U t x) volume :=
      hint_t1.swap.integral_prod_left
    have hi_0 : Integrable (fun x : AddCircle L ↦ φ 0 x * U 0 x) volume :=
      ((hc_φ.comp (continuous_const.prodMk continuous_id)).mul
        (hc_U.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [show - (∫ x : AddCircle L, ∫ t in Set.Ioo 0 T, periodicTestTimeDeriv φ t x * U t x) -
        (∫ x : AddCircle L, φ 0 x * U 0 x) = - ∫ x : AddCircle L,
          ((∫ t in Set.Ioo 0 T, periodicTestTimeDeriv φ t x * U t x) + φ 0 x * U 0 x) by
      rw [integral_add hi_lhs hi_0]; ring, ← integral_neg]
    exact integral_congr_ae (Eventually.of_forall fun x ↦ by dsimp; rw [hpt x, neg_neg])
  have h_space : ∀ t : ℝ, - (∫ x : AddCircle L, periodicTestSpaceDeriv φ t x * V t x) =
      ∫ x : AddCircle L, φ t x * periodicTestSpaceDeriv V t x := fun t ↦ by
    have hibp := periodic_space_ibp_c1 (u := φ t) (v := V t)
      (hφ1.comp (contDiff_const.prodMk contDiff_id))
      (hV.comp (contDiff_const.prodMk contDiff_id))
    have hi1 : Integrable (fun x : AddCircle L ↦ periodicTestSpaceDeriv φ t x * V t x) volume :=
      ((hc_dxφ.comp (continuous_const.prodMk continuous_id)).mul
        (hc_V.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hi2 : Integrable (fun x : AddCircle L ↦ φ t x * periodicTestSpaceDeriv V t x) volume :=
      ((hc_φ.comp (continuous_const.prodMk continuous_id)).mul
        (hc_dxV.comp (continuous_const.prodMk continuous_id))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    change ∫ x : AddCircle L, (periodicTestSpaceDeriv φ t x * V t x +
      φ t x * periodicTestSpaceDeriv V t x) = 0 at hibp
    rw [integral_add hi1 hi2] at hibp
    linarith
  have hsplit_lhs : ∫ t in Set.Ioo 0 T, ∫ x : AddCircle L,
      (periodicTestTimeDeriv φ t x * U t x + periodicTestSpaceDeriv φ t x * V t x) =
      (∫ t in Set.Ioo 0 T, ∫ x : AddCircle L, periodicTestTimeDeriv φ t x * U t x) +
        (∫ t in Set.Ioo 0 T, ∫ x : AddCircle L, periodicTestSpaceDeriv φ t x * V t x) := by
    have hi_sum1 : Integrable (fun z : ℝ × AddCircle L ↦
        periodicTestTimeDeriv φ z.1 z.2 * U z.1 z.2 +
          periodicTestSpaceDeriv φ z.1 z.2 * V z.1 z.2)
        ((volume.restrict (Set.Ioo 0 T)).prod volume) := hint_t1.add hint_x1
    rw [← integral_prod _ hi_sum1, integral_add hint_t1 hint_x1,
      integral_prod _ hint_t1, integral_prod _ hint_x1]
  have hsplit_rhs : ∫ t in Set.Ioo 0 T, ∫ x : AddCircle L,
      φ t x * (periodicTestTimeDeriv U t x + periodicTestSpaceDeriv V t x) =
      (∫ t in Set.Ioo 0 T, ∫ x : AddCircle L, φ t x * periodicTestTimeDeriv U t x) +
        (∫ t in Set.Ioo 0 T, ∫ x : AddCircle L, φ t x * periodicTestSpaceDeriv V t x) := by
    have hi_sum2 : Integrable (fun z : ℝ × AddCircle L ↦
        φ z.1 z.2 * (periodicTestTimeDeriv U z.1 z.2 + periodicTestSpaceDeriv V z.1 z.2))
        ((volume.restrict (Set.Ioo 0 T)).prod volume) :=
      integrable_prod_of_continuous (T := T) (hc_φ.mul (hc_dtU.add hc_dxV))
    rw [← integral_prod _ hi_sum2]
    simp_rw [mul_add]
    rw [integral_add hint_t2 hint_x2, integral_prod _ hint_t2, integral_prod _ hint_x2]
  have hspace_int : - (∫ t in Set.Ioo 0 T, ∫ x : AddCircle L,
      periodicTestSpaceDeriv φ t x * V t x) =
      ∫ t in Set.Ioo 0 T, ∫ x : AddCircle L, φ t x * periodicTestSpaceDeriv V t x := by
    rw [← integral_neg]
    exact setIntegral_congr_fun measurableSet_Ioo fun t _ ↦ h_space t
  rw [hsplit_lhs, hsplit_rhs, ← hspace_int, ← h_time]
  ring

private theorem memLinfL2_of_continuous {L T : ℝ} [hL : Fact (0 < L)]
    {w : ℝ → AddCircle L → ℝ} (hw : Continuous (fun z : ℝ × AddCircle L ↦ w z.1 z.2)) :
    MemLinfL2 T w := by
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod (isCompact_univ (X := AddCircle L)))
    |>.exists_bound_of_continuousOn (s := Set.Icc 0 T ×ˢ Set.univ) hw.continuousOn
  let M' : ℝ := max M 0
  have hM' : 0 ≤ M' := le_max_right M 0
  refine memLinfL2_of_ae_integral_sq_le (B := Real.sqrt L * M') hw.aestronglyMeasurable
    (by positivity) ?_
  filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with t ht
  have hwt : Continuous (w t) := hw.comp (continuous_const.prodMk continuous_id)
  have hint_wt : Integrable (fun x : AddCircle L ↦ (w t x) ^ 2) volume :=
    (hwt.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  refine ⟨hint_wt, ?_⟩
  have hle_pt : ∀ x : AddCircle L, (w t x) ^ 2 ≤ M' ^ 2 := fun x ↦ by
    have h1 : |w t x| ≤ M' := by
      rw [← Real.norm_eq_abs]
      exact (hM (t, x) ⟨Ioo_subset_Icc_self ht, mem_univ x⟩).trans (le_max_left M 0)
    nlinarith [abs_le.mp h1]
  calc
    ∫ x : AddCircle L, (w t x) ^ 2 ≤ ∫ _ : AddCircle L, M' ^ 2 :=
      integral_mono hint_wt (integrable_const (μ := (volume : Measure (AddCircle L))) (M' ^ 2))
        hle_pt
    _ = (Real.sqrt L * M') ^ 2 := by
          rw [mul_pow, Real.sq_sqrt hL.out.le]
          simp [Measure.real, AddCircle.measure_univ, ENNReal.toReal_ofReal hL.out.le]

/-- Every `C^1` periodic classical solution of `∂_t q_j + ∂_x F_j(q) = S_j(q)` on `[0, T] × ℝ`
satisfying the classical entropy inequality `∂_t η(q) + ∂_x ψ(q) ≤ D(q)` descends to a
Dafermos `IsPeriodicEntropySolution` on `(0, T) × AddCircle L`. -/
theorem isPeriodicEntropySolution_of_classical {L T : ℝ} [Fact (0 < L)] {N : ℕ}
    {F S : Fin N → (Fin N → ℝ) → ℝ} {η ψ D : (Fin N → ℝ) → ℝ}
    {qInit : Fin N → AddCircle L → ℝ} {q : Fin N → ℝ → AddCircle L → ℝ}
    (hT : 0 < T)
    (hq_c1 : ∀ j : Fin N, ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ q j z.1 z.2))
    (hF_c1 : ∀ j : Fin N, ContDiff ℝ 1 (F j))
    (hS_cont : ∀ j : Fin N, Continuous (S j))
    (hη_c1 : ContDiff ℝ 1 η)
    (hψ_c1 : ContDiff ℝ 1 ψ)
    (hD_cont : Continuous D)
    (hq_init : ∀ (j : Fin N) (x : AddCircle L), q j 0 x = qInit j x)
    (hbal : ∀ (j : Fin N), ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      deriv (fun s ↦ q j s (x : AddCircle L)) t +
        deriv (fun y : ℝ ↦ F j (fun i ↦ q i t (y : AddCircle L))) x =
        S j (fun i ↦ q i t (x : AddCircle L)))
    (hent : ∀ t ∈ Set.Icc 0 T, ∀ x : ℝ,
      deriv (fun s ↦ η (fun i ↦ q i s (x : AddCircle L))) t +
        deriv (fun y : ℝ ↦ ψ (fun i ↦ q i t (y : AddCircle L))) x ≤
        D (fun i ↦ q i t (x : AddCircle L))) :
    IsPeriodicEntropySolution L T F S η ψ D qInit q := by
  have hQ_c1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ fun i : Fin N ↦ q i z.1 z.2) := contDiff_pi.mpr hq_c1
  have hQ_cont : Continuous (fun z : ℝ × AddCircle L ↦ fun i : Fin N ↦ q i z.1 z.2) :=
    continuous_pi fun i ↦ continuous_uncurry_of_continuous_lift (hq_c1 i).continuous
  have hQ0_cont : Continuous (fun x : AddCircle L ↦ fun i : Fin N ↦ qInit i x) := by
    refine continuous_pi fun i ↦ ?_
    rw [show qInit i = q i 0 from funext fun x ↦ (hq_init i x).symm]
    exact (continuous_uncurry_of_continuous_lift (hq_c1 i).continuous).comp
      (continuous_const.prodMk continuous_id)
  refine ⟨⟨fun j ↦
      memLinfL2_of_continuous (continuous_uncurry_of_continuous_lift (hq_c1 j).continuous),
    fun j ↦ by
      have hc : Continuous (qInit j) := (continuous_apply j).comp hQ0_cont
      exact (memLp_two_iff_integrable_sq hc.aestronglyMeasurable).mpr
        ((hc.pow 2).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)),
    fun j ↦ integrable_prod_of_continuous ((hF_c1 j).continuous.comp hQ_cont),
    fun j ↦ integrable_prod_of_continuous ((hS_cont j).comp hQ_cont),
    fun j φ hφ ↦ by
      have hibp := classical_weak_pairing_ibp hT φ (q j)
        (fun t x ↦ F j (fun i ↦ q i t x)) hφ (hq_c1 j) ((hF_c1 j).comp hQ_c1)
      have hinit_eq : (∫ x : AddCircle L, φ 0 x * qInit j x) =
          ∫ x : AddCircle L, φ 0 x * q j 0 x := by
        congr 1 with x; rw [hq_init j x]
      rw [hinit_eq, hibp]
      refine setIntegral_congr_fun measurableSet_Ioo fun t ht ↦
        integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      induction x using QuotientAddGroup.induction_on with
      | H y =>
        simp only [periodicTestTimeDeriv_apply, periodicTestSpaceDeriv_coe]
        rw [hbal j t (Ioo_subset_Icc_self ht) y]⟩,
    integrable_prod_of_continuous (hη_c1.continuous.comp hQ_cont),
    integrable_prod_of_continuous (hψ_c1.continuous.comp hQ_cont),
    integrable_prod_of_continuous (hD_cont.comp hQ_cont),
    (hη_c1.continuous.comp hQ0_cont).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _),
    fun φ hφ hφ_nn ↦ by
      have hηQ_c1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ η (fun i ↦ q i z.1 z.2)) := hη_c1.comp hQ_c1
      have hψQ_c1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ ψ (fun i ↦ q i z.1 z.2)) := hψ_c1.comp hQ_c1
      have hibp := classical_weak_pairing_ibp hT φ (fun t x ↦ η (fun i ↦ q i t x))
        (fun t x ↦ ψ (fun i ↦ q i t x)) hφ hηQ_c1 hψQ_c1
      have hinit_eq : (∫ x : AddCircle L, φ 0 x * η (fun i ↦ qInit i x)) =
          ∫ x : AddCircle L, φ 0 x * η (fun i ↦ q i 0 x) := by
        congr 1 with x
        rw [show (fun i ↦ qInit i x) = fun i ↦ q i 0 x from funext fun i ↦ (hq_init i x).symm]
      rw [hinit_eq, hibp]
      have hφ1 : ContDiff ℝ 1 (fun z : ℝ × ℝ ↦ φ z.1 z.2) :=
        hφ.1.of_le (by simp : (1 : ℕ∞ω) ≤ (⊤ : ℕ∞))
      have hc_φ := continuous_uncurry_of_continuous_lift hφ1.continuous
      have hi_lhs : Integrable (fun z : ℝ × AddCircle L ↦
          φ z.1 z.2 *
            (periodicTestTimeDeriv (fun s y ↦ η (fun i ↦ q i s y)) z.1 z.2 +
              periodicTestSpaceDeriv (fun s y ↦ ψ (fun i ↦ q i s y)) z.1 z.2))
          ((volume.restrict (Set.Ioo 0 T)).prod volume) :=
        integrable_prod_of_continuous (T := T)
          (hc_φ.mul ((continuous_timeDeriv_of_contDiff_one
            (g := fun s y ↦ η (fun i ↦ q i s y)) hηQ_c1).add
            (continuous_spaceDeriv_of_contDiff_one
              (g := fun s y ↦ ψ (fun i ↦ q i s y)) hψQ_c1)))
      have hi_rhs : Integrable (fun z : ℝ × AddCircle L ↦ φ z.1 z.2 * D (fun i ↦ q i z.1 z.2))
          ((volume.restrict (Set.Ioo 0 T)).prod volume) :=
        integrable_prod_of_continuous (T := T) (hc_φ.mul (hD_cont.comp hQ_cont))
      rw [← integral_prod _ hi_lhs, ← integral_prod _ hi_rhs]
      refine integral_mono_ae hi_lhs hi_rhs ?_
      filter_upwards [Measure.quasiMeasurePreserving_fst.ae
        (self_mem_ae_restrict measurableSet_Ioo)] with z hz
      rcases z with ⟨t, x⟩
      induction x using QuotientAddGroup.induction_on with
      | H y =>
        dsimp at hz ⊢
        simp only [periodicTestTimeDeriv_apply, periodicTestSpaceDeriv_coe]
        exact mul_le_mul_of_nonneg_left (hent t (Ioo_subset_Icc_self hz) y) (hφ_nn t y)⟩

end PeriodicWeakSolutions

end Papers.arxiv_2508_04112
