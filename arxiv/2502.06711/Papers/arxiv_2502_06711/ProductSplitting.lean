module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jean-Christophe Mourrat, "Operator
   $\ell^\infty \to \ell^\infty$ norm of products of random matrices", arXiv:2502.06711v2,
   https://arxiv.org/abs/2502.06711v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Moments.Rosenthal
public import Papers.arxiv_2502_06711.Defs

import PaperLib.Probability.Martingale.VonBahrEsseen
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Shared Moment, Rosenthal, and Matrix-Splitting Helpers for Random Matrix Products

This internal helper module collects reusable moment, Jensen, Rosenthal/von Bahr--Esseen,
matrix-splitting independence, and conditional Fubini/Tonelli helpers used across the moment and
concentration formalizations for `randomMatrixProd`.

All results are proved in Lean under standard Lean axioms.

## Main declarations

* `indepFun_randomMatrixProd_init_last`,
  `indepFun_first_randomMatrixProd_tail`: right-splitting and left-splitting
  matrix independence for `randomMatrixProd`.

## Source correspondence

Internal support infrastructure for Sections 2, 3, and 4 of Jean-Christophe Mourrat, *Operator
$\ell^\infty \to \ell^\infty$ norm of products of random matrices with iid entries*
(`arXiv:2502.06711`), `matrix_norms.tex`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory Set ProbabilityTheory
open scoped BigOperators ENNReal NNReal Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2502_06711

/-! ### 1. Moment, Jensen, Rosenthal, and Von Bahr--Esseen Helpers -/

section MomentHelpers

lemma measurable_abs_rpow (q : ℝ) : Measurable (fun x : ℝ ↦ |x| ^ q) :=
  (continuous_abs.measurable).pow_const q

lemma integrable_abs_rpow_of_memLp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ} (hq : 0 < q) {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal q) μ) :
    Integrable (fun ω ↦ |f ω| ^ q) μ := by
  have hne : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  have h := hf.integrable_norm_rpow hne ENNReal.ofReal_ne_top
  rw [ENNReal.toReal_ofReal hq.le] at h
  exact h.congr (ae_of_all _ fun ω ↦ by simp [Real.norm_eq_abs])

lemma memLp_of_integrable_abs_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ} (hq : 0 < q) {f : Ω → ℝ} (hf_ae : AEMeasurable f μ)
    (hint : Integrable (fun ω ↦ |f ω| ^ q) μ) :
    MemLp f (ENNReal.ofReal q) μ := by
  have hne : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  rw [MemLp, eLpNorm_lt_top_iff_lintegral_rpow_eNorm_lt_top hne ENNReal.ofReal_ne_top
    hf_ae.aestronglyMeasurable, ENNReal.toReal_ofReal hq.le]
  have hEq : (∫⁻ ω, ‖f ω‖ₑ ^ q ∂μ) = ∫⁻ ω, ‖|f ω| ^ q‖ₑ ∂μ :=
    lintegral_congr fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs,
        Real.eNorm_eq_ofReal (Real.rpow_nonneg (abs_nonneg _) q),
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]
  rw [hEq]
  exact hint.2

lemma memLp_rpow_of_memLp_abs {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {r s : ℝ} (hr : 0 < r) (hs : 0 < s) {f : Ω → ℝ}
    (hf : MemLp f (ENNReal.ofReal s) μ) :
    MemLp (fun ω ↦ |f ω| ^ r) (ENNReal.ofReal (s / r)) μ := by
  have hqr : 0 < s / r := div_pos hs hr
  refine memLp_of_integrable_abs_rpow hqr
    ((measurable_abs_rpow r).comp_aemeasurable hf.aemeasurable)
    ((integrable_abs_rpow_of_memLp hs hf).congr (ae_of_all _ fun ω ↦ ?_))
  dsimp only
  rw [abs_of_nonneg (Real.rpow_nonneg (abs_nonneg _) r), ← Real.rpow_mul (abs_nonneg _),
    mul_div_cancel₀ _ hr.ne']

lemma eLpNorm_rpow_eq_ofReal_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {q : ℝ} (hq : 0 < q) {f : Ω → ℝ} (hf : MemLp f (ENNReal.ofReal q) μ) :
    (eLpNorm f (ENNReal.ofReal q) μ) ^ q = ENNReal.ofReal (∫ ω, |f ω| ^ q ∂μ) := by
  have hne : ENNReal.ofReal q ≠ 0 := ENNReal.ofReal_ne_zero_iff.mpr hq
  rw [eLpNorm_eq_eLpNorm' hne ENNReal.ofReal_ne_top hf.aestronglyMeasurable,
    eLpNorm'_eq_lintegral_eNorm, ENNReal.toReal_ofReal hq.le, ← ENNReal.rpow_mul,
    one_div_mul_cancel hq.ne', ENNReal.rpow_one,
    ofReal_integral_eq_lintegral_ofReal (integrable_abs_rpow_of_memLp hq hf)
      (ae_of_all _ fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q)]
  exact lintegral_congr fun ω ↦ by
    rw [Real.eNorm_eq_ofReal_abs, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hq.le]

lemma eLpNorm_two_sq_eq_ofReal_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : Ω → ℝ} (hf : MemLp f 2 μ) :
    (eLpNorm f 2 μ) ^ (2 : ℝ) = ENNReal.ofReal (∫ ω, (f ω) ^ 2 ∂μ) := by
  have h2 : (2 : ℝ≥0∞) = ENNReal.ofReal 2 := by norm_num
  rw [h2, eLpNorm_rpow_eq_ofReal_integral two_pos (h2 ▸ hf)]
  congr 1
  exact integral_congr_ae (ae_of_all _ fun ω ↦ by dsimp only; rw [Real.rpow_two, sq_abs])

lemma rpow_integral_le_integral_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {p : ℝ} (hp : 1 ≤ p) {f : Ω → ℝ} (hf0 : 0 ≤ᵐ[μ] f)
    (hfi : Integrable f μ) (hfpi : Integrable (fun ω ↦ (f ω) ^ p) μ) :
    (∫ ω, f ω ∂μ) ^ p ≤ ∫ ω, (f ω) ^ p ∂μ :=
  (convexOn_rpow hp).map_integral_le (Real.continuous_rpow_const (by linarith)).continuousOn
    isClosed_Ici hf0 hfi hfpi

lemma add_rpow_le_two_rpow_mul {p u v : ℝ} (hp : 1 ≤ p) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) ^ p ≤ 2 ^ (p - 1) * (u ^ p + v ^ p) := by
  have h := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.univ : Finset (Fin 2)) hp
    (f := ![u, v]) (fun i _ ↦ by fin_cases i <;> assumption)
  simpa [Fin.sum_univ_two] using h

lemma abs_add_rpow_le_two_rpow_mul {p : ℝ} (hp : 1 ≤ p) (u v : ℝ) :
    |u + v| ^ p ≤ 2 ^ (p - 1) * (|u| ^ p + |v| ^ p) :=
  (Real.rpow_le_rpow (abs_nonneg _) (abs_add_le u v) (by linarith)).trans
    (add_rpow_le_two_rpow_mul hp (abs_nonneg u) (abs_nonneg v))

lemma identDistrib_integral_abs_rpow {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {X Y : Ω → ℝ} (hXY : IdentDistrib X Y μ μ) (q : ℝ) :
    ∫ ω, |X ω| ^ q ∂μ = ∫ ω, |Y ω| ^ q ∂μ :=
  (hXY.comp (measurable_abs_rpow q)).integral_eq

lemma integral_sq_sum_of_iIndepFun {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : ι → Ω → ℝ} (s : Finset ι)
    (hindep : iIndepFun X μ) (hmean : ∀ i ∈ s, ∫ ω, X i ω ∂μ = 0)
    (hL2 : ∀ i ∈ s, MemLp (X i) 2 μ) :
    ∫ ω, (∑ i ∈ s, X i ω) ^ 2 ∂μ = ∑ i ∈ s, ∫ ω, (X i ω) ^ 2 ∂μ := by
  have hsum_L2 : MemLp (fun ω ↦ ∑ i ∈ s, X i ω) 2 μ := memLp_finsetSum s hL2
  have heq := congrArg (fun x : ℝ≥0∞ ↦ x ^ (2 : ℝ)) (hindep.eLpNorm_sum_two_eq hmean hL2)
  rw [← ENNReal.rpow_mul, one_div_mul_cancel (by norm_num : (2 : ℝ) ≠ 0),
    ENNReal.rpow_one, eLpNorm_two_sq_eq_ofReal_integral hsum_L2] at heq
  have hrhs : ∑ i ∈ s, (eLpNorm (X i) 2 μ) ^ (2 : ℝ) =
      ENNReal.ofReal (∑ i ∈ s, ∫ ω, (X i ω) ^ 2 ∂μ) := by
    rw [ENNReal.ofReal_sum_of_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _]
    exact Finset.sum_congr rfl fun i hi ↦ eLpNorm_two_sq_eq_ofReal_integral (hL2 i hi)
  rw [hrhs] at heq
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun _ ↦ sq_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)).mp heq

/-- Explicit `L^q` Rosenthal moment constant
`2 * (rosenthalExplicitConst * rosenthalOrderScale q) ^ q` for `q ≥ 2`. -/
def rosenthalMomentConst (q : ℝ) : ℝ :=
  2 * (rosenthalExplicitConst * rosenthalOrderScale q) ^ q

/-- Definitional unfolding of `rosenthalMomentConst`. -/
theorem rosenthalMomentConst_def (q : ℝ) :
    rosenthalMomentConst q = 2 * (rosenthalExplicitConst * rosenthalOrderScale q) ^ q := by rfl

lemma rosenthalMomentConst_nonneg {q : ℝ} (hq : 2 ≤ q) :
    0 ≤ rosenthalMomentConst q := by
  have hpos := mul_pos rosenthalExplicitConst_pos (rosenthalOrderScale_pos hq)
  exact mul_nonneg zero_le_two (Real.rpow_nonneg hpos.le q)

lemma integral_abs_sum_rpow_le_card_rpow_sum {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {d : ℕ} (hd : 1 ≤ d) {q : ℝ} (hq : 2 ≤ q)
    {X : Fin d → Ω → ℝ} (hindep : iIndepFun X μ)
    (hmean : ∀ j, ∫ ω, X j ω ∂μ = 0)
    (hmom : ∀ j, MemLp (X j) (ENNReal.ofReal q) μ) :
    ∫ ω, |∑ j : Fin d, X j ω| ^ q ∂μ ≤
      rosenthalMomentConst q * (d : ℝ) ^ (q / 2 - 1) *
        ∑ j : Fin d, ∫ ω, |X j ω| ^ q ∂μ := by
  have hq0 : 0 < q := by linarith
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal q := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal hq
  have hL2 : ∀ j : Fin d, MemLp (X j) 2 μ := fun j ↦ (hmom j).mono_exponent h2le
  have hsum_Lp : MemLp (fun ω ↦ ∑ j : Fin d, X j ω) (ENNReal.ofReal q) μ :=
    memLp_finsetSum Finset.univ fun j _ ↦ hmom j
  have hros := eLpNorm_sum_le_explicit_rosenthal hq hindep (s := Finset.univ)
    (fun j _ ↦ hmean j) (fun j _ ↦ hmom j)
  set R : ℝ := rosenthalExplicitConst * rosenthalOrderScale q
  have hR_pos : 0 < R := mul_pos rosenthalExplicitConst_pos (rosenthalOrderScale_pos hq)
  have hpow := ENNReal.rpow_le_rpow hros hq0.le
  rw [eLpNorm_rpow_eq_ofReal_integral hq0 hsum_Lp,
    ENNReal.mul_rpow_of_nonneg _ _ hq0.le,
    ENNReal.ofReal_rpow_of_nonneg hR_pos.le hq0.le] at hpow
  set A := eLpNorm (fun ω ↦ ∑ j : Fin d, X j ω) 2 μ
  set B := (∑ j : Fin d, (eLpNorm (X j) (ENNReal.ofReal q) μ) ^ q) ^ (1 / q)
  have hmax_le : (max A B) ^ q ≤ A ^ q + B ^ q := by
    rcases le_total A B with hAB | hBA
    · rw [max_eq_right hAB]; exact le_add_of_nonneg_left bot_le
    · rw [max_eq_left hBA]; exact le_add_of_nonneg_right bot_le
  have hAq : A ^ q = ENNReal.ofReal ((∑ j : Fin d, ∫ ω, (X j ω) ^ 2 ∂μ) ^ (q / 2)) := by
    have hA2 : A ^ (2 : ℝ) = ENNReal.ofReal (∑ j : Fin d, ∫ ω, (X j ω) ^ 2 ∂μ) := by
      rw [eLpNorm_two_sq_eq_ofReal_integral (memLp_finsetSum Finset.univ fun j _ ↦ hL2 j),
        integral_sq_sum_of_iIndepFun Finset.univ hindep (fun j _ ↦ hmean j) (fun j _ ↦ hL2 j)]
    calc A ^ q = (A ^ (2 : ℝ)) ^ (q / 2) := by rw [← ENNReal.rpow_mul]; ring_nf
      _ = ENNReal.ofReal ((∑ j : Fin d, ∫ ω, (X j ω) ^ 2 ∂μ) ^ (q / 2)) := by
        rw [hA2, ENNReal.ofReal_rpow_of_nonneg
          (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) (by positivity)]
  have hBq : B ^ q = ENNReal.ofReal (∑ j : Fin d, ∫ ω, |X j ω| ^ q ∂μ) := by
    dsimp only [B]
    rw [← ENNReal.rpow_mul, one_div_mul_cancel hq0.ne', ENNReal.rpow_one,
      ENNReal.ofReal_sum_of_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q]
    exact Finset.sum_congr rfl fun j _ ↦ eLpNorm_rpow_eq_ofReal_integral hq0 (hmom j)
  have hstep1 : ∫ ω, |∑ j : Fin d, X j ω| ^ q ∂μ ≤
      R ^ q * ((∑ j : Fin d, ∫ ω, (X j ω) ^ 2 ∂μ) ^ (q / 2) +
        ∑ j : Fin d, ∫ ω, |X j ω| ^ q ∂μ) := by
    have h1 := hpow.trans (mul_le_mul_of_nonneg_left hmax_le bot_le)
    rw [hAq, hBq, ← ENNReal.ofReal_add
      (Real.rpow_nonneg (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) _)
      (Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q),
      ← ENNReal.ofReal_mul (Real.rpow_nonneg hR_pos.le q)] at h1
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp h1
  have hpm : (∑ j : Fin d, ∫ ω, (X j ω) ^ 2 ∂μ) ^ (q / 2) ≤
      (d : ℝ) ^ (q / 2 - 1) * ∑ j : Fin d, ∫ ω, |X j ω| ^ q ∂μ := by
    have h1 := Real.rpow_sum_le_const_mul_sum_rpow_of_nonneg (Finset.univ : Finset (Fin d))
      (by linarith : 1 ≤ q / 2) (f := fun j ↦ ∫ ω, (X j ω) ^ 2 ∂μ)
      (fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
    simp only [Finset.card_univ, Fintype.card_fin] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun j _ ↦ ?_) (by positivity))
    have hjen := rpow_integral_le_integral_rpow (p := q / 2) (by linarith)
      (ae_of_all _ fun ω ↦ sq_nonneg (X j ω)) (hL2 j).integrable_sq
      ((integrable_abs_rpow_of_memLp hq0 (hmom j)).congr (ae_of_all _ fun ω ↦ by
        dsimp only
        rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
        push_cast; ring_nf))
    refine hjen.trans_eq (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
    dsimp only
    rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
    push_cast; ring_nf
  have hd1 : (1 : ℝ) ≤ (d : ℝ) ^ (q / 2 - 1) :=
    Real.one_le_rpow (by exact_mod_cast hd) (by linarith)
  have hsum_nn : 0 ≤ ∑ j : Fin d, ∫ ω, |X j ω| ^ q ∂μ :=
    Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q
  have hsum_le : ∑ j : Fin d, ∫ ω, |X j ω| ^ q ∂μ ≤
      (d : ℝ) ^ (q / 2 - 1) * ∑ j : Fin d, ∫ ω, |X j ω| ^ q ∂μ :=
    le_mul_of_one_le_left hsum_nn hd1
  calc ∫ ω, |∑ j : Fin d, X j ω| ^ q ∂μ
      ≤ R ^ q * (2 * ((d : ℝ) ^ (q / 2 - 1) * ∑ j : Fin d, ∫ ω, |X j ω| ^ q ∂μ)) :=
        hstep1.trans (mul_le_mul_of_nonneg_left (by linarith) (Real.rpow_nonneg hR_pos.le q))
    _ = rosenthalMomentConst q * (d : ℝ) ^ (q / 2 - 1) * ∑ j : Fin d, ∫ ω, |X j ω| ^ q ∂μ := by
        dsimp only [rosenthalMomentConst, R]; ring

lemma integral_abs_sum_rpow_le_two_mul {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {d : ℕ} {q : ℝ} (hq₁ : 1 ≤ q) (hq₂ : q ≤ 2)
    {X : Fin d → Ω → ℝ} (hindep : iIndepFun X μ)
    (hmeas : ∀ j, AEMeasurable (X j) μ)
    (hint : ∀ j, Integrable (fun ω ↦ |X j ω| ^ q) μ)
    (hmean : ∀ j, ∫ ω, X j ω ∂μ = 0) :
    ∫ ω, |∑ j : Fin d, X j ω| ^ q ∂μ ≤ 2 * ∑ j : Fin d, ∫ ω, |X j ω| ^ q ∂μ := by
  rcases eq_or_lt_of_le hq₁ with rfl | hq_gt
  · simp only [Real.rpow_one] at hint ⊢
    have htri : ∫ ω, |∑ j : Fin d, X j ω| ∂μ ≤ ∑ j : Fin d, ∫ ω, |X j ω| ∂μ := by
      have hsum_ae : AEMeasurable (fun ω ↦ ∑ j : Fin d, X j ω) μ :=
        Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ hmeas j
      have hdom : Integrable (fun ω ↦ ∑ j : Fin d, |X j ω|) μ :=
        integrable_finsetSum Finset.univ fun j _ ↦ hint j
      have hlhs : Integrable (fun ω ↦ |∑ j : Fin d, X j ω|) μ :=
        hdom.mono' hsum_ae.norm.aestronglyMeasurable (ae_of_all _ fun ω ↦ by
          rw [Real.norm_of_nonneg (abs_nonneg _)]
          exact Finset.abs_sum_le_sum_abs _ _)
      exact (integral_mono hlhs hdom fun ω ↦ Finset.abs_sum_le_sum_abs _ _).trans_eq
        (integral_finsetSum Finset.univ fun j _ ↦ hint j)
    have hnn : 0 ≤ ∑ j : Fin d, ∫ ω, |X j ω| ∂μ :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ abs_nonneg _
    linarith
  · have hvbe := hindep.integral_abs_sum_rpow_le (s := Finset.univ) hq_gt hq₂
      (fun j _ ↦ hmeas j) (fun j _ ↦ hint j) (fun j _ ↦ hmean j)
    have h2 : (2 : ℝ) ^ (2 - q) ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : 2 - q ≤ 1)
    have hnn : 0 ≤ ∑ j : Fin d, ∫ ω, |X j ω| ^ q ∂μ :=
      Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) q
    exact hvbe.trans (mul_le_mul_of_nonneg_right h2 hnn)

lemma integral_sq_rpow_le_four {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {q : ℝ} (hq : 1 ≤ q) {X : Ω → ℝ}
    (hX : MemLp X (ENNReal.ofReal (2 * q)) μ) :
    (∫ ω, (X ω) ^ 2 ∂μ) ^ q ≤ ∫ ω, |X ω| ^ (2 * q) ∂μ := by
  have h2le : (2 : ℝ≥0∞) ≤ ENNReal.ofReal (2 * q) := by
    rw [show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by linarith)
  have h1 := rpow_integral_le_integral_rpow hq (ae_of_all _ fun ω ↦ sq_nonneg (X ω))
    ((hX.mono_exponent h2le).integrable_sq)
    ((integrable_abs_rpow_of_memLp (by linarith) hX).congr (ae_of_all _ fun ω ↦ by
      dsimp only; rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
      push_cast; ring_nf))
  refine h1.trans_eq (integral_congr_ae (ae_of_all _ fun ω ↦ ?_))
  dsimp only; rw [← sq_abs, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  push_cast; ring_nf

lemma single_step_linear_rpow_le {α : ℝ} (hα : (1 : ℝ) / 2 ≤ α) :
    ∃ K : ℝ, 0 ≤ K ∧
      ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
        {d : ℕ} (hd : 1 ≤ d) (a : Fin d → ℝ) (B : Fin d → Ω → ℝ),
        iIndepFun B μ →
        (∀ k : Fin d, IdentDistrib (B k) (B ⟨0, hd⟩) μ μ) →
        ∫ ω, B ⟨0, hd⟩ ω ∂μ = 0 →
        MemLp (B ⟨0, hd⟩) (ENNReal.ofReal (2 * α)) μ →
        Integrable (fun ω ↦ |∑ k : Fin d, a k * B k ω| ^ (2 * α)) μ ∧
          ∫ ω, |∑ k : Fin d, a k * B k ω| ^ (2 * α) ∂μ ≤
            K * (d : ℝ) ^ (max α 1 - 1) * (∑ k : Fin d, |a k| ^ (2 * α)) *
              ∫ ω, |B ⟨0, hd⟩ ω| ^ (2 * α) ∂μ := by
  have h2α1 : 1 ≤ 2 * α := by linarith
  have hq0 : 0 < 2 * α := by linarith
  let K : ℝ := if α ≤ 1 then 2 else rosenthalMomentConst (2 * α)
  have hK0 : 0 ≤ K := by
    by_cases hle : α ≤ 1
    · simp [K, hle]
    · simp only [K, hle, ↓reduceIte]
      exact rosenthalMomentConst_nonneg (by linarith)
  refine ⟨K, hK0, ?_⟩
  intro Ω _ μ _ d hd a B hindep hiid hmean0 hmom0
  let X : Fin d → Ω → ℝ := fun k ω ↦ a k * B k ω
  have hB_Lp : ∀ k : Fin d, MemLp (B k) (ENNReal.ofReal (2 * α)) μ :=
    fun k ↦ (hiid k).symm.memLp_snd hmom0
  have hX_Lp : ∀ k : Fin d, MemLp (X k) (ENNReal.ofReal (2 * α)) μ :=
    fun k ↦ (hB_Lp k).const_mul (a k)
  have hX_indep : iIndepFun X μ :=
    hindep.comp (fun k x ↦ a k * x) fun k ↦ measurable_const.mul measurable_id
  have hX_mean : ∀ k : Fin d, ∫ ω, X k ω ∂μ = 0 := fun k ↦ by
    dsimp only [X]
    rw [integral_const_mul, (hiid k).integral_eq, hmean0, mul_zero]
  have hint : Integrable (fun ω ↦ |∑ k : Fin d, X k ω| ^ (2 * α)) μ :=
    integrable_abs_rpow_of_memLp hq0 (memLp_finsetSum Finset.univ fun k _ ↦ hX_Lp k)
  refine ⟨hint, ?_⟩
  have hX_mom : ∀ k : Fin d, ∫ ω, |X k ω| ^ (2 * α) ∂μ =
      |a k| ^ (2 * α) * ∫ ω, |B ⟨0, hd⟩ ω| ^ (2 * α) ∂μ := fun k ↦ by
    have heq : (fun ω ↦ |X k ω| ^ (2 * α)) = fun ω ↦ |a k| ^ (2 * α) * |B k ω| ^ (2 * α) := by
      ext ω; dsimp only [X]; rw [abs_mul, Real.mul_rpow (abs_nonneg _) (abs_nonneg _)]
    rw [heq, integral_const_mul, identDistrib_integral_abs_rpow (hiid k) (2 * α)]
  by_cases hle : α ≤ 1
  · have hmax : max α 1 = 1 := max_eq_right hle
    have h1 := integral_abs_sum_rpow_le_two_mul h2α1 (by linarith) hX_indep
      (fun k ↦ (hX_Lp k).aemeasurable)
      (fun k ↦ integrable_abs_rpow_of_memLp hq0 (hX_Lp k)) hX_mean
    refine h1.trans_eq ?_
    simp_rw [K, ite_eq_left hle, hmax, sub_self, Real.rpow_zero, mul_one, hX_mom,
      ← Finset.sum_mul, mul_assoc]
  · push Not at hle
    have hmax : max α 1 = α := max_eq_left hle.le
    have h1 := integral_abs_sum_rpow_le_card_rpow_sum hd (by linarith) hX_indep hX_mean hX_Lp
    refine h1.trans_eq ?_
    simp_rw [K, ite_eq_right hle.not_ge, hmax, show (2 * α) / 2 - 1 = α - 1 by ring, hX_mom,
      ← Finset.sum_mul, mul_assoc]

end MomentHelpers

/-! ### 2. Matrix-Factor Independence and Right-Splitting Fubini Helpers -/

section MatrixSplitting

lemma measurable_rectProd_of_coord {ι : Type*} [MeasurableSpace (ι → ℝ)]
    (hpi : ∀ u : ι, Measurable (fun x : ι → ℝ ↦ x u)) :
    {p : ℕ} → {dims : Fin (p + 1) → ℕ} →
    (idx : (r : Fin p) → Fin (dims ⟨r.1, Nat.lt_succ_of_lt r.2⟩) →
      Fin (dims ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩) → ι) →
    Measurable (fun x : ι → ℝ ↦
      rectProd (dims := dims) fun r ↦ Matrix.of fun a b ↦ x (idx r a b))
  | 0, _, _ => by
      simp only [rectProd_zero]
      exact measurable_const
  | p + 1, dims, idx => by
      refine Measurable.of_eval_matrix _ fun i j ↦ ?_
      simp only [rectProd_succ, Matrix.mul_apply, Matrix.of_apply]
      refine Finset.measurable_sum Finset.univ fun k _ ↦ ?_
      have hrec := measurable_rectProd_of_coord hpi
        (dims := fun q : Fin (p + 1) ↦ dims ⟨q.1, Nat.lt_succ_of_lt q.2⟩)
        (fun r a b ↦ idx ⟨r.1, Nat.lt_succ_of_lt r.2⟩ a b)
      exact hrec.eval_matrix.mul (hpi _)

/-- Right-splitting matrix independence for `randomMatrixProd`: the product of
the first `p` random matrices is independent of the last random matrix. -/
theorem indepFun_randomMatrixProd_init_last
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} {A : Fin (p + 1) → ℕ → ℕ → Ω → ℝ} (dims : Fin (p + 2) → ℕ)
    (hindep : iIndepFun (fun q : Fin (p + 1) × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hA : ∀ r i j, AEMeasurable (A r i j) μ) :
    IndepFun
      (randomMatrixProd (fun r : Fin p ↦ A ⟨r.1, Nat.lt_succ_of_lt r.2⟩)
        (fun q : Fin (p + 1) ↦ dims ⟨q.1, Nat.lt_succ_of_lt q.2⟩))
      (fun ω ↦ Matrix.of fun (i : Fin (dims ⟨p, Nat.lt_succ_of_lt (Nat.lt_succ_self p)⟩))
        (j : Fin (dims ⟨p + 1, Nat.lt_succ_self (p + 1)⟩)) ↦
          A ⟨p, Nat.lt_succ_self p⟩ i.1 j.1 ω) μ := by
  classical
  let N : ℕ := Finset.univ.sup dims
  have hdim_le : ∀ q : Fin (p + 2), dims q ≤ N := fun q ↦ Finset.le_sup (Finset.mem_univ q)
  let S : Finset (Fin (p + 1) × ℕ × ℕ) :=
    (Finset.univ.filter fun r : Fin (p + 1) ↦ r.1 < p) ×ˢ (Finset.range N ×ˢ Finset.range N)
  let T : Finset (Fin (p + 1) × ℕ × ℕ) :=
    ({⟨p, Nat.lt_succ_self p⟩} : Finset (Fin (p + 1))) ×ˢ (Finset.range N ×ˢ Finset.range N)
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro q hqS hqT
    have hlt : q.1.1 < p := (Finset.mem_filter.mp (Finset.mem_product.mp hqS).1).2
    have heq : q.1.1 = p := congrArg Fin.val
      (Finset.mem_singleton.mp (Finset.mem_product.mp hqT).1)
    omega
  have hbase := hindep.indepFun_finset₀ S T hST fun q ↦ hA q.1 q.2.1 q.2.2
  let idx₁ : (r : Fin p) → Fin (dims ⟨r.1, Nat.lt_succ_of_lt (Nat.lt_succ_of_lt r.2)⟩) →
      Fin (dims ⟨r.1 + 1, Nat.lt_succ_of_lt (Nat.succ_lt_succ r.2)⟩) → S :=
    fun r a b ↦ ⟨(⟨r.1, Nat.lt_succ_of_lt r.2⟩, a.1, b.1),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, r.2⟩,
        Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (a.2.trans_le (hdim_le _)),
            Finset.mem_range.mpr (b.2.trans_le (hdim_le _))⟩⟩⟩
  let idx₂ : Fin (dims ⟨p, Nat.lt_succ_of_lt (Nat.lt_succ_self p)⟩) →
      Fin (dims ⟨p + 1, Nat.lt_succ_self (p + 1)⟩) → T :=
    fun a b ↦ ⟨(⟨p, Nat.lt_succ_self p⟩, a.1, b.1),
      Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
        Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (a.2.trans_le (hdim_le _)),
            Finset.mem_range.mpr (b.2.trans_le (hdim_le _))⟩⟩⟩
  have hΦ : Measurable (fun x : S → ℝ ↦
      rectProd (dims := fun q : Fin (p + 1) ↦ dims ⟨q.1, Nat.lt_succ_of_lt q.2⟩)
        fun r ↦ Matrix.of fun a b ↦ x (idx₁ r a b)) :=
    measurable_rectProd_of_coord
      (dims := fun q : Fin (p + 1) ↦ dims ⟨q.1, Nat.lt_succ_of_lt q.2⟩)
      measurable_pi_apply idx₁
  have hΨ : Measurable (fun y : T → ℝ ↦ Matrix.of fun a b ↦ y (idx₂ a b)) :=
    Measurable.of_eval_matrix _ fun a b ↦ measurable_pi_apply (idx₂ a b)
  rw [funext (randomMatrixProd_def _ _)]
  exact hbase.comp hΦ hΨ

/-- Left-splitting matrix independence for `randomMatrixProd`: the first random
matrix is independent of the product of the remaining `p` random matrices. -/
theorem indepFun_first_randomMatrixProd_tail
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} {A : Fin (p + 1) → ℕ → ℕ → Ω → ℝ} (dims : Fin (p + 2) → ℕ)
    (hindep : iIndepFun (fun q : Fin (p + 1) × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ)
    (hA : ∀ r i j, AEMeasurable (A r i j) μ) :
    IndepFun
      (fun ω ↦ Matrix.of fun (i : Fin (dims ⟨0, Nat.zero_lt_succ (p + 1)⟩))
        (j : Fin (dims ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ p)⟩)) ↦
          A ⟨0, Nat.zero_lt_succ p⟩ i.1 j.1 ω)
      (randomMatrixProd (fun r : Fin p ↦ A ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩)
        (fun q : Fin (p + 1) ↦ dims ⟨q.1 + 1, Nat.succ_lt_succ q.2⟩)) μ := by
  classical
  let N : ℕ := Finset.univ.sup dims
  have hdim_le : ∀ q : Fin (p + 2), dims q ≤ N := fun q ↦ Finset.le_sup (Finset.mem_univ q)
  let S : Finset (Fin (p + 1) × ℕ × ℕ) :=
    ({⟨0, Nat.zero_lt_succ p⟩} : Finset (Fin (p + 1))) ×ˢ (Finset.range N ×ˢ Finset.range N)
  let T : Finset (Fin (p + 1) × ℕ × ℕ) :=
    (Finset.univ.filter fun r : Fin (p + 1) ↦ 0 < r.1) ×ˢ (Finset.range N ×ˢ Finset.range N)
  have hST : Disjoint S T := by
    rw [Finset.disjoint_left]
    intro q hqS hqT
    have heq : q.1.1 = 0 := congrArg Fin.val
      (Finset.mem_singleton.mp (Finset.mem_product.mp hqS).1)
    have hpos : 0 < q.1.1 := (Finset.mem_filter.mp (Finset.mem_product.mp hqT).1).2
    omega
  have hbase := hindep.indepFun_finset₀ S T hST fun q ↦ hA q.1 q.2.1 q.2.2
  let idx₁ : Fin (dims ⟨0, Nat.zero_lt_succ (p + 1)⟩) →
      Fin (dims ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ p)⟩) → S :=
    fun a b ↦ ⟨(⟨0, Nat.zero_lt_succ p⟩, a.1, b.1),
      Finset.mem_product.mpr ⟨Finset.mem_singleton_self _,
        Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (a.2.trans_le (hdim_le _)),
            Finset.mem_range.mpr (b.2.trans_le (hdim_le _))⟩⟩⟩
  let idx₂ : (r : Fin p) → Fin (dims ⟨r.1 + 1, Nat.succ_lt_succ (Nat.lt_succ_of_lt r.2)⟩) →
      Fin (dims ⟨r.1 + 2, Nat.succ_lt_succ (Nat.succ_lt_succ r.2)⟩) → T :=
    fun r a b ↦ ⟨(⟨r.1 + 1, Nat.succ_lt_succ r.2⟩, a.1, b.1),
      Finset.mem_product.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.succ_pos r.1⟩,
        Finset.mem_product.mpr
          ⟨Finset.mem_range.mpr (a.2.trans_le (hdim_le _)),
            Finset.mem_range.mpr (b.2.trans_le (hdim_le _))⟩⟩⟩
  have hΦ : Measurable (fun x : S → ℝ ↦ Matrix.of fun a b ↦ x (idx₁ a b)) :=
    Measurable.of_eval_matrix _ fun a b ↦ measurable_pi_apply (idx₁ a b)
  have hΨ : Measurable (fun y : T → ℝ ↦
      rectProd (dims := fun q : Fin (p + 1) ↦ dims ⟨q.1 + 1, Nat.succ_lt_succ q.2⟩)
        fun r ↦ Matrix.of fun a b ↦ y (idx₂ r a b)) :=
    measurable_rectProd_of_coord
      (dims := fun q : Fin (p + 1) ↦ dims ⟨q.1 + 1, Nat.succ_lt_succ q.2⟩)
      measurable_pi_apply idx₂
  rw [funext (randomMatrixProd_def _ _)]
  exact hbase.comp hΦ hΨ

lemma indepFun_integral_le_of_cond
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hind : IndepFun X Y μ)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {F : α → β → ℝ} (hF_meas : Measurable (Function.uncurry F))
    (hF_nn : ∀ x y, 0 ≤ F x y)
    {G : α → ℝ} (hG_int : Integrable (fun ω ↦ G (X ω)) μ)
    (hcond_int : ∀ x, Integrable (fun ω ↦ F x (Y ω)) μ)
    (hcond_le : ∀ x, ∫ ω, F x (Y ω) ∂μ ≤ G x) :
    Integrable (fun ω ↦ F (X ω) (Y ω)) μ ∧
      ∫ ω, F (X ω) (Y ω) ∂μ ≤ ∫ ω, G (X ω) ∂μ := by
  let νX : Measure α := μ.map X
  let νY : Measure β := μ.map Y
  have hνX_prob : IsProbabilityMeasure νX := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hνY_prob : IsProbabilityMeasure νY := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  have hprod_eq : μ.map (fun ω ↦ (X ω, Y ω)) = νX.prod νY :=
    hind.map_prod_eq_prod_map_map hX hY
  let f : α × β → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (F z.1 z.2)
  have hf_meas : Measurable f := ENNReal.measurable_ofReal.comp hF_meas
  have hG_nn : ∀ x, 0 ≤ G x := fun x ↦
    (integral_nonneg fun ω ↦ hF_nn x (Y ω)).trans (hcond_le x)
  have hslice_le : ∀ x, ∫⁻ y, f (x, y) ∂νY ≤ ENNReal.ofReal (G x) := fun x ↦ by
    have hmap : ∫⁻ y, f (x, y) ∂νY = ∫⁻ ω, ENNReal.ofReal (F x (Y ω)) ∂μ :=
      lintegral_map' (hf_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable hY
    rw [hmap, ← ofReal_integral_eq_lintegral_ofReal (hcond_int x)
      (ae_of_all _ fun ω ↦ hF_nn x (Y ω))]
    exact ENNReal.ofReal_le_ofReal (hcond_le x)
  have hlint_eq : ∫⁻ ω, ENNReal.ofReal (F (X ω) (Y ω)) ∂μ =
      ∫⁻ ω, (∫⁻ y, f (X ω, y) ∂νY) ∂μ := by
    calc ∫⁻ ω, ENNReal.ofReal (F (X ω) (Y ω)) ∂μ
        = ∫⁻ z, f z ∂(μ.map (fun ω ↦ (X ω, Y ω))) :=
          (lintegral_map' hf_meas.aemeasurable (hX.prodMk hY)).symm
      _ = ∫⁻ x, (∫⁻ y, f (x, y) ∂νY) ∂νX := by
          rw [hprod_eq, lintegral_prod f hf_meas.aemeasurable]
      _ = ∫⁻ ω, (∫⁻ y, f (X ω, y) ∂νY) ∂μ :=
          lintegral_map' hf_meas.lintegral_prod_right'.aemeasurable hX
  have hlint_le : ∫⁻ ω, ENNReal.ofReal (F (X ω) (Y ω)) ∂μ ≤
      ENNReal.ofReal (∫ ω, G (X ω) ∂μ) := by
    rw [hlint_eq, ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ fun ω ↦ hG_nn (X ω))]
    exact lintegral_mono fun ω ↦ hslice_le (X ω)
  have hFG_int : Integrable (fun ω ↦ F (X ω) (Y ω)) μ := by
    refine ⟨(hF_meas.comp_aemeasurable (hX.prodMk hY)).aestronglyMeasurable, ?_⟩
    have hcongr : (∫⁻ ω, ‖F (X ω) (Y ω)‖ₑ ∂μ) = ∫⁻ ω, ENNReal.ofReal (F (X ω) (Y ω)) ∂μ :=
      lintegral_congr fun ω ↦ Real.eNorm_eq_ofReal (hF_nn (X ω) (Y ω))
    rw [HasFiniteIntegral, hcongr]
    exact hlint_le.trans_lt ENNReal.ofReal_lt_top
  refine ⟨hFG_int, ?_⟩
  rw [← ofReal_integral_eq_lintegral_ofReal hFG_int (ae_of_all _ fun ω ↦ hF_nn (X ω) (Y ω))]
    at hlint_le
  exact (ENNReal.ofReal_le_ofReal_iff (integral_nonneg fun ω ↦ hG_nn (X ω))).mp hlint_le

lemma indepFun_integral_eq_of_cond
    {Ω α β : Type*} [MeasurableSpace Ω] [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → α} {Y : Ω → β} (hind : IndepFun X Y μ)
    (hX : AEMeasurable X μ) (hY : AEMeasurable Y μ)
    {F : α → β → ℝ} (hF_meas : Measurable (Function.uncurry F))
    (hF_nn : ∀ x y, 0 ≤ F x y)
    {G : α → ℝ} (hG_int : Integrable (fun ω ↦ G (X ω)) μ)
    (hcond_int : ∀ x, Integrable (fun ω ↦ F x (Y ω)) μ)
    (hcond_eq : ∀ x, ∫ ω, F x (Y ω) ∂μ = G x) :
    ∫ ω, F (X ω) (Y ω) ∂μ = ∫ ω, G (X ω) ∂μ := by
  let νX : Measure α := μ.map X
  let νY : Measure β := μ.map Y
  have hνX_prob : IsProbabilityMeasure νX := (Measure.isProbabilityMeasure_map_iff hX).mpr ‹_›
  have hνY_prob : IsProbabilityMeasure νY := (Measure.isProbabilityMeasure_map_iff hY).mpr ‹_›
  have hprod_eq : μ.map (fun ω ↦ (X ω, Y ω)) = νX.prod νY :=
    hind.map_prod_eq_prod_map_map hX hY
  obtain ⟨hFG_int, _⟩ := indepFun_integral_le_of_cond hind hX hY hF_meas hF_nn hG_int
    hcond_int fun x ↦ (hcond_eq x).le
  let f : α × β → ℝ≥0∞ := fun z ↦ ENNReal.ofReal (F z.1 z.2)
  have hf_meas : Measurable f := ENNReal.measurable_ofReal.comp hF_meas
  have hG_nn : ∀ x, 0 ≤ G x := fun x ↦
    hcond_eq x ▸ integral_nonneg fun ω ↦ hF_nn x (Y ω)
  have hslice_eq : ∀ x, ∫⁻ y, f (x, y) ∂νY = ENNReal.ofReal (G x) := fun x ↦ by
    have hmap : ∫⁻ y, f (x, y) ∂νY = ∫⁻ ω, ENNReal.ofReal (F x (Y ω)) ∂μ :=
      lintegral_map' (hf_meas.comp (measurable_const.prodMk measurable_id)).aemeasurable hY
    rw [hmap, ← ofReal_integral_eq_lintegral_ofReal (hcond_int x)
      (ae_of_all _ fun ω ↦ hF_nn x (Y ω)), hcond_eq x]
  have hlint_eq : ENNReal.ofReal (∫ ω, F (X ω) (Y ω) ∂μ) =
      ENNReal.ofReal (∫ ω, G (X ω) ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hFG_int (ae_of_all _ fun ω ↦ hF_nn (X ω) (Y ω)),
      ofReal_integral_eq_lintegral_ofReal hG_int (ae_of_all _ fun ω ↦ hG_nn (X ω)),
      ← lintegral_map' hf_meas.aemeasurable (hX.prodMk hY), hprod_eq,
      lintegral_prod f hf_meas.aemeasurable,
      lintegral_map' hf_meas.lintegral_prod_right'.aemeasurable hX]
    exact lintegral_congr fun ω ↦ hslice_eq (X ω)
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun ω ↦ hF_nn (X ω) (Y ω))
    (integral_nonneg fun ω ↦ hG_nn (X ω))).mp hlint_eq

lemma iIndepFun_init_of_succ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} {A : Fin (p + 1) → ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun q : Fin (p + 1) × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ) :
    iIndepFun (fun u : Fin p × ℕ × ℕ ↦ A ⟨u.1.1, Nat.lt_succ_of_lt u.1.2⟩ u.2.1 u.2.2) μ :=
  hindep.precomp (g := fun u : Fin p × ℕ × ℕ ↦ (⟨u.1.1, Nat.lt_succ_of_lt u.1.2⟩, u.2.1, u.2.2))
    fun u₁ u₂ h ↦ by
      rcases u₁ with ⟨r₁, a₁, b₁⟩; rcases u₂ with ⟨r₂, a₂, b₂⟩
      simp only [Prod.mk.injEq, Fin.ext_iff] at h ⊢; exact ⟨h.1, h.2.1, h.2.2⟩

lemma iIndepFun_tail_of_succ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p : ℕ} {A : Fin (p + 1) → ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun q : Fin (p + 1) × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ) :
    iIndepFun (fun u : Fin p × ℕ × ℕ ↦ A ⟨u.1.1 + 1, Nat.succ_lt_succ u.1.2⟩ u.2.1 u.2.2) μ :=
  hindep.precomp (g := fun u : Fin p × ℕ × ℕ ↦ (⟨u.1.1 + 1, Nat.succ_lt_succ u.1.2⟩, u.2.1, u.2.2))
    fun u₁ u₂ h ↦ by
      rcases u₁ with ⟨r₁, a₁, b₁⟩; rcases u₂ with ⟨r₂, a₂, b₂⟩
      simp only [Prod.mk.injEq, Fin.ext_iff] at h ⊢
      exact ⟨Nat.succ.inj h.1, h.2.1, h.2.2⟩

lemma aemeasurable_matrix_of {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m n : ℕ} {B : ℕ → ℕ → Ω → ℝ} (hB : ∀ i j, AEMeasurable (B i j) μ) :
    AEMeasurable (fun ω ↦ Matrix.of fun (i : Fin m) (j : Fin n) ↦ B i.1 j.1 ω) μ :=
  (Matrix.measurable_of _ _ ℝ).comp_aemeasurable
    (aemeasurable_pi_iff.mpr fun k ↦ aemeasurable_pi_iff.mpr fun l ↦ hB k.1 l.1)

lemma iIndepFun_slice_uncurry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p d m_last : ℕ} {A : Fin p → ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ) (r : Fin p) :
    iIndepFun (Function.uncurry fun k : Fin d ↦ fun l : Fin m_last ↦ A r k.1 l.1) μ :=
  hindep.precomp (g := fun u : Fin d × Fin m_last ↦ (r, u.1.1, u.2.1)) fun u₁ u₂ h ↦ by
    rcases u₁ with ⟨k₁, l₁⟩; rcases u₂ with ⟨k₂, l₂⟩
    simp only [Prod.mk.injEq, Fin.ext_iff] at h ⊢; exact ⟨h.2.1, h.2.2⟩

lemma iIndepFun_slice_col {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p d : ℕ} {A : Fin p → ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ) (r : Fin p) (j : ℕ) :
    iIndepFun (fun k : Fin d ↦ A r k.1 j) μ :=
  hindep.precomp (g := fun k : Fin d ↦ (r, k.1, j))
    fun _ _ h ↦ Fin.ext (Prod.mk.inj (Prod.mk.inj h).2).1

lemma iIndepFun_slice_row {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {p d : ℕ} {A : Fin p → ℕ → ℕ → Ω → ℝ}
    (hindep : iIndepFun (fun q : Fin p × ℕ × ℕ ↦ A q.1 q.2.1 q.2.2) μ) (r : Fin p) (i : ℕ) :
    iIndepFun (fun l : Fin d ↦ A r i l.1) μ :=
  hindep.precomp (g := fun l : Fin d ↦ (r, i, l.1))
    fun _ _ h ↦ Fin.ext (Prod.mk.inj (Prod.mk.inj h).2).2

/-- Prefix subarray keeping the first `p` random arrays of a `(p + 1)`-step family. -/
abbrev prefixArray {Ω : Type*} {p : ℕ} (A : Fin (p + 1) → ℕ → ℕ → Ω → ℝ) :
    Fin p → ℕ → ℕ → Ω → ℝ := fun r ↦ A ⟨r.1, Nat.lt_succ_of_lt r.2⟩

/-- Prefix dimension tuple keeping the first `p + 1` dimensions of a `(p + 2)`-tuple. -/
abbrev prefixDims {p : ℕ} (dims : Fin (p + 2) → ℕ) : Fin (p + 1) → ℕ :=
  fun s ↦ dims ⟨s.1, Nat.lt_succ_of_lt s.2⟩

/-- Tail subarray keeping the last `p` random arrays of a `(p + 1)`-step family. -/
abbrev tailArray {Ω : Type*} {p : ℕ} (A : Fin (p + 1) → ℕ → ℕ → Ω → ℝ) :
    Fin p → ℕ → ℕ → Ω → ℝ := fun r ↦ A ⟨r.1 + 1, Nat.succ_lt_succ r.2⟩

/-- Tail dimension tuple keeping the last `p + 1` dimensions of a `(p + 2)`-tuple. -/
abbrev tailDims {p : ℕ} (dims : Fin (p + 2) → ℕ) : Fin (p + 1) → ℕ :=
  fun s ↦ dims ⟨s.1 + 1, Nat.succ_lt_succ s.2⟩

/-- Random `dims p × dims (p + 1)` matrix slice extracted from the last factor `A p`. -/
abbrev lastSliceMat {Ω : Type*} {p : ℕ} (A : Fin (p + 1) → ℕ → ℕ → Ω → ℝ)
    (dims : Fin (p + 2) → ℕ) (ω : Ω) :
    Matrix (Fin (dims ⟨p, Nat.lt_succ_of_lt (Nat.lt_succ_self p)⟩))
      (Fin (dims ⟨p + 1, Nat.lt_succ_self (p + 1)⟩)) ℝ :=
  Matrix.of fun k l ↦ A ⟨p, Nat.lt_succ_self p⟩ k.1 l.1 ω

/-- Random `dims 0 × dims 1` matrix slice extracted from the first factor `A 0`. -/
abbrev firstSliceMat {Ω : Type*} {p : ℕ} (A : Fin (p + 1) → ℕ → ℕ → Ω → ℝ)
    (dims : Fin (p + 2) → ℕ) (ω : Ω) :
    Matrix (Fin (dims ⟨0, Nat.zero_lt_succ (p + 1)⟩))
      (Fin (dims ⟨1, Nat.succ_lt_succ (Nat.zero_lt_succ p)⟩)) ℝ :=
  Matrix.of fun k l ↦ A ⟨0, Nat.zero_lt_succ p⟩ k.1 l.1 ω

lemma iIndepFun_col_of_uncurry {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {m n : ℕ} {B : Fin m → Fin n → Ω → ℝ}
    (hindep : iIndepFun (Function.uncurry B) μ)
    (hB : ∀ j k, AEMeasurable (B j k) μ) :
    iIndepFun (fun (k : Fin n) ω (j : Fin m) ↦ B j k ω) μ := by
  let Y : Fin m × Fin n → Ω → ℝ := fun p ↦ (hB p.1 p.2).mk (B p.1 p.2)
  have hY_meas : ∀ p, Measurable (Y p) := fun p ↦ (hB p.1 p.2).measurable_mk
  have hY_indep : iIndepFun Y μ := hindep.congr fun p ↦ (hB p.1 p.2).ae_eq_mk
  have hcolY : iIndepFun (fun (k : Fin n) ω (j : Fin m) ↦ Y (j, k) ω) μ := by
    rw [iIndepFun_iff_measure_inter_preimage_eq_mul]
    intro S sets hsets
    induction S using Finset.cons_induction with
    | empty =>
      have : IsProbabilityMeasure μ := hindep.isProbabilityMeasure
      simp
    | cons k₀ t hk₀ iht =>
      have hts : ∀ k ∈ t, MeasurableSet (sets k) :=
        fun k hk ↦ hsets k (Finset.mem_cons_of_mem hk)
      let U : Finset (Fin m × Fin n) := Finset.univ ×ˢ {k₀}
      let V : Finset (Fin m × Fin n) := Finset.univ ×ˢ t
      have hUV : Disjoint U V :=
        Finset.disjoint_product.mpr (Or.inr (Finset.disjoint_singleton_left.mpr hk₀))
      have hindUV := hY_indep.indepFun_finset U V hUV hY_meas
      let φU : (U → ℝ) → (Fin m → ℝ) := fun u j ↦
        u ⟨(j, k₀), Finset.mem_product.mpr ⟨Finset.mem_univ j, Finset.mem_singleton_self k₀⟩⟩
      let E_V : Set (V → ℝ) :=
        ⋂ k : t, (fun (v : V → ℝ) (j : Fin m) ↦
          v ⟨(j, k.1), Finset.mem_product.mpr ⟨Finset.mem_univ j, k.2⟩⟩) ⁻¹' sets k.1
      have hφU : Measurable φU := measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
      have hEV_meas : MeasurableSet E_V := by
        refine MeasurableSet.iInter fun k : t ↦ ?_
        have hψ : Measurable (fun (v : V → ℝ) (j : Fin m) ↦
            v ⟨(j, k.1), Finset.mem_product.mpr ⟨Finset.mem_univ j, k.2⟩⟩) :=
          measurable_pi_iff.mpr fun _ ↦ measurable_pi_apply _
        exact hψ (hts k.1 k.2)
      have hpreU : (fun ω (p : U) ↦ Y p ω) ⁻¹' (φU ⁻¹' sets k₀) =
          (fun ω (j : Fin m) ↦ Y (j, k₀) ω) ⁻¹' sets k₀ := by rfl
      have hpreV : (fun ω (p : V) ↦ Y p ω) ⁻¹' E_V =
          ⋂ k ∈ t, (fun ω (j : Fin m) ↦ Y (j, k) ω) ⁻¹' sets k := by
        ext ω; simp [E_V]
      have hmul := hindUV.measure_inter_preimage_eq_mul _ _
        (hφU (hsets k₀ (Finset.mem_cons_self k₀ t))) hEV_meas
      rw [hpreU, hpreV, iht hts] at hmul
      have hcons : (⋂ i ∈ Finset.cons k₀ t hk₀, (fun ω j ↦ Y (j, i) ω) ⁻¹' sets i) =
          ((fun ω j ↦ Y (j, k₀) ω) ⁻¹' sets k₀) ∩
            ⋂ k ∈ t, (fun ω (j : Fin m) ↦ Y (j, k) ω) ⁻¹' sets k := by
        ext ω; simp
      rw [hcons, Finset.prod_cons, hmul]
  refine hcolY.congr fun k ↦ ?_
  have hall : ∀ᵐ ω ∂μ, ∀ j : Fin m, Y (j, k) ω = B j k ω :=
    eventually_all.mpr fun j ↦ (hB j k).ae_eq_mk.symm
  filter_upwards [hall] with ω hω
  exact funext hω

end MatrixSplitting

end Papers.arxiv_2502_06711
