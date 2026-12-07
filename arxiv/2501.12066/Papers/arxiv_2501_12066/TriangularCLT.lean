module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jihad Fahs, Ibrahim Abou Faycal, Ibrahim
   Issa, "The Generalized Chernoff-Stein Lemma, Applications and Examples", arXiv:2501.12066
   (v2), https://arxiv.org/abs/2501.12066. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.CentralLimitTheorem.LindebergFeller
public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Cdf

import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.Independence.CharacteristicFunction
import TauCeti.MeasureTheory.Measure.ProbabilityMeasure.Cdf
import TauCeti.Probability.Distributions.Gaussian.ChiSquared
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.PolynomialMemLp

/-!
# Gnedenko–Kolmogorov Triangular CLT and Shifted Weighted χ²₁ Arrays

Formalizes Section V-B (`th:kolmo` and the shifted weighted `χ²₁` Lindeberg verification) of Fahs,
Abou Faycal, and Issa (`arXiv:2501.12066v2`) under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

## Main declarations
- `IsInfinitesimal` and `isInfinitesimal_of_isLindebergArray`.
- `gnedenko_kolmogorov_iff_eventually` and `gnedenko_kolmogorov_iff`.
- `shiftedChiSqArray`, `isLindebergArray_shiftedChiSqArray`,
  `tendsto_cdf_sum_shiftedChiSqArray`, and `tendsto_measureReal_abs_le_shiftedChiSqArray_tendsto`.

## Source correspondence
- `th:kolmo` (`eq:CDFn`, `eq:iffcond`) and the shifted `χ²₁` triangular-array CLT verification in
  Section V-B (`ISIT_arxiv.tex` L1076–1167).
-/

public section

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal NNReal Topology Nat

namespace Papers.arxiv_2501_12066

section InfinitesimalArray

private lemma fold_max_zero_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ) :
    0 ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert _ _ _ ih => rw [Finset.fold_insert_idem]; exact le_max_of_le_right ih

private lemma fold_max_zero_le {ι : Type*} (s : Finset ι) {f : ι → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hf : ∀ j ∈ s, f j ≤ c) : s.fold max (0 : ℝ) f ≤ c := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hc
  | insert a t _ ih =>
    rw [Finset.fold_insert_idem]
    exact max_le (hf a (Finset.mem_insert_self a t))
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma le_fold_max_zero {ι : Type*} {s : Finset ι} {f : ι → ℝ} {j : ι} (hj : j ∈ s) :
    f j ≤ s.fold max (0 : ℝ) f := by
  classical
  induction s using Finset.induction with
  | empty => simp at hj
  | insert _ _ _ ih =>
    rw [Finset.fold_insert_idem]
    exact (Finset.mem_insert.mp hj).elim (fun h ↦ h ▸ le_max_left _ _)
      fun hjt ↦ (ih hjt).trans (le_max_right _ _)

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

/-- A triangular array `X` with row lengths `k` is **infinitesimal** (uniformly asymptotically
negligible) with respect to `P` if for every `ε > 0`, `max_{j < k n} P n {|X n j| ≥ ε} → 0`. -/
@[expose] def IsInfinitesimal (X : (n : ℕ) → ℕ → Ω n → ℝ) (k : ℕ → ℕ)
    (P : (n : ℕ) → Measure (Ω n)) : Prop :=
  ∀ ε : ℝ, 0 < ε →
    Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ)
      (fun j ↦ (P n).real {ω | ε ≤ |X n j ω|})) atTop (𝓝 0)

/-- Defining equation for `IsInfinitesimal`. -/
theorem isInfinitesimal_def (X : (n : ℕ) → ℕ → Ω n → ℝ) (k : ℕ → ℕ)
    (P : (n : ℕ) → Measure (Ω n)) :
    IsInfinitesimal X k P =
      (∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ)
          (fun j ↦ (P n).real {ω | ε ≤ |X n j ω|})) atTop (𝓝 0)) := rfl

/-- Characterization of `IsInfinitesimal`. -/
@[simp, grind =]
theorem isInfinitesimal_iff {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} :
    IsInfinitesimal X k P ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ)
          (fun j ↦ (P n).real {ω | ε ≤ |X n j ω|})) atTop (𝓝 0) := Iff.rfl

/-- Strict (`ε < |X n j ω|`) and weak (`ε ≤ |X n j ω|`) tail thresholds define the same
infinitesimality condition on finite measure spaces. -/
theorem isInfinitesimal_iff_lt {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsFiniteMeasure (P n)] :
    IsInfinitesimal X k P ↔
      ∀ ε : ℝ, 0 < ε →
        Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ)
          (fun j ↦ (P n).real {ω | ε < |X n j ω|})) atTop (𝓝 0) := by
  rw [isInfinitesimal_iff]
  refine ⟨fun hge ε hε ↦ ?_, fun hlt ε hε ↦ ?_⟩
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (hge ε hε)
      (fun _ ↦ fold_max_zero_nonneg _ _) fun n ↦ fold_max_zero_le _ (fold_max_zero_nonneg _ _)
        fun j hj ↦ (measureReal_mono (s₁ := {ω | ε < |X n j ω|}) (s₂ := {ω | ε ≤ |X n j ω|})
          fun _ (hx : ε < |X n j _|) ↦ hx.le).trans
          (le_fold_max_zero (f := fun j ↦ (P n).real {ω | ε ≤ |X n j ω|}) hj)
  · refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (hlt (ε / 2) (half_pos hε)) (fun _ ↦ fold_max_zero_nonneg _ _) fun n ↦
      fold_max_zero_le _ (fold_max_zero_nonneg _ _) fun j hj ↦
        (measureReal_mono (s₁ := {ω | ε ≤ |X n j ω|}) (s₂ := {ω | ε / 2 < |X n j ω|})
          fun _ (hx : ε ≤ |X n j _|) ↦ lt_of_lt_of_le (half_lt_self hε) hx).trans
          (le_fold_max_zero (f := fun j ↦ (P n).real {ω | ε / 2 < |X n j ω|}) hj)

/-- Every triangular array satisfying `ProbabilityTheory.IsLindebergArray` on probability spaces
is infinitesimal. -/
theorem isInfinitesimal_of_isLindebergArray {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ}
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    (hX : IsLindebergArray X k P) : IsInfinitesimal X k P := by
  rw [isInfinitesimal_iff]
  intro ε hε
  have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
  have htend : Tendsto (fun n ↦
      (ε ^ 2)⁻¹ * (Finset.range (k n)).fold max (0 : ℝ) (fun j ↦ ∫ ω, X n j ω ^ 2 ∂P n))
      atTop (𝓝 0) := by
    simpa using hX.tendsto_fold_max_integral_sq.const_mul (ε ^ 2)⁻¹
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htend
    (fun _ ↦ fold_max_zero_nonneg _ _) fun n ↦ fold_max_zero_le _
      (mul_nonneg (inv_nonneg.mpr hε2.le) (fold_max_zero_nonneg _ _)) fun j hj ↦ ?_
  have hjk : j < k n := Finset.mem_range.mp hj
  have hs : NullMeasurableSet {ω | ε ≤ |X n j ω|} (P n) :=
    (continuous_abs.measurable.comp_aemeasurable (hX.memLp n hjk).aemeasurable).nullMeasurable
      measurableSet_Ici
  have hmarkov : (P n).real {ω | ε ≤ |X n j ω|} * ε ^ 2 ≤ ∫ ω, X n j ω ^ 2 ∂P n := by
    rw [← smul_eq_mul, ← setIntegral_const]
    refine (setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top (P n) _))
      (hX.integrable_sq n hjk).integrableOn ?_).trans
      (setIntegral_le_integral (hX.integrable_sq n hjk) (.of_forall fun _ ↦ sq_nonneg _))
    filter_upwards [ae_restrict_mem₀ hs] with ω (hω : ε ≤ |X n j ω|)
    rw [← sq_abs (X n j ω)]
    exact pow_le_pow_left₀ hε.le hω 2
  calc
    (P n).real {ω | ε ≤ |X n j ω|} ≤ (ε ^ 2)⁻¹ * ∫ ω, X n j ω ^ 2 ∂P n :=
      (le_inv_mul_iff₀ hε2).mpr (by linarith)
    _ ≤ (ε ^ 2)⁻¹ * (Finset.range (k n)).fold max (0 : ℝ) (fun i ↦ ∫ ω, X n i ω ^ 2 ∂P n) :=
      mul_le_mul_of_nonneg_left
        (le_fold_max_zero (f := fun i ↦ ∫ ω, X n i ω ^ 2 ∂P n) hj) (inv_nonneg.mpr hε2.le)

end InfinitesimalArray

section GnedenkoKolmogorov

private lemma norm_charFun_sub_one_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Z : Ω₀ → ℝ} (hZ : AEMeasurable Z P₀)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ‖charFun (P₀.map Z) t - 1‖ ≤ |t| * ε + 2 * P₀.real {ω | ε ≤ |Z ω|} := by
  have hs : NullMeasurableSet {ω | ε ≤ |Z ω|} P₀ :=
    (continuous_abs.measurable.comp_aemeasurable hZ).nullMeasurable measurableSet_Ici
  have hint1 : Integrable (fun ω ↦ Complex.exp ((t * Z ω : ℝ) * Complex.I)) P₀ :=
    Integrable.mono' (integrable_const (1 : ℝ))
      ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
          continuous_const)).comp_aestronglyMeasurable hZ.aestronglyMeasurable)
      (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)
  have heq : charFun (P₀.map Z) t - 1 =
      ∫ ω, (Complex.exp ((t * Z ω : ℝ) * Complex.I) - 1) ∂P₀ := by
    have hsub : ∫ ω, (Complex.exp ((t * Z ω : ℝ) * Complex.I) - 1) ∂P₀ =
        (∫ ω, Complex.exp ((t * Z ω : ℝ) * Complex.I) ∂P₀) - 1 := by
      rw [integral_sub hint1 (integrable_const (1 : ℂ)), integral_const, probReal_univ, one_smul]
    rw [charFun_apply_real, integral_map hZ (by fun_prop), hsub]
    simp only [Complex.ofReal_mul]
  rw [heq]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hind : Integrable (fun ω ↦ {ω' | ε ≤ |Z ω'|}.indicator (fun _ ↦ (2 : ℝ)) ω) P₀ :=
    (integrable_const (2 : ℝ)).integrableOn.integrable_indicator₀ hs
  have hnorm : Integrable (fun ω ↦ ‖Complex.exp ((t * Z ω : ℝ) * Complex.I) - 1‖) P₀ :=
    (hint1.sub (integrable_const 1)).norm
  have hdom : Integrable (fun ω ↦ |t| * ε + {ω' | ε ≤ |Z ω'|}.indicator (fun _ ↦ (2 : ℝ)) ω)
      P₀ :=
    (integrable_const (|t| * ε)).add hind
  refine (integral_mono hnorm hdom fun ω ↦ ?_).trans_eq ?_
  · by_cases hω : ε ≤ |Z ω|
    · rw [Set.indicator_of_mem hω]
      have h1 : ‖Complex.exp ((t * Z ω : ℝ) * Complex.I) - 1‖ ≤ 2 :=
        (norm_sub_le _ _).trans (by rw [Complex.norm_exp_ofReal_mul_I, norm_one]; norm_num)
      linarith [mul_nonneg (abs_nonneg t) hε.le]
    · rw [Set.indicator_of_notMem hω, add_zero]
      have hle : ‖Complex.exp ((t * Z ω : ℝ) * Complex.I) - 1‖ ≤ |t * Z ω| := by
        simpa [mul_comm, Real.norm_eq_abs] using
          Real.norm_exp_I_mul_ofReal_sub_one_le (x := t * Z ω)
      exact hle.trans (by
        rw [abs_mul]
        exact mul_le_mul_of_nonneg_left (not_le.mp hω).le (abs_nonneg t))
  · rw [integral_add (integrable_const _) hind, integral_const, smul_eq_mul, probReal_univ,
      one_mul, integral_indicator₀ hs, setIntegral_const, smul_eq_mul, mul_comm (P₀.real _)]

private lemma one_sub_sq_norm_charFun_le {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P₀ : Measure Ω₀} [IsProbabilityMeasure P₀] {Z : Ω₀ → ℝ} (hZ : AEMeasurable Z P₀)
    (t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    1 - ‖charFun (P₀.map Z) t‖ ^ 2 ≤ 2 * |t| * ε + 4 * P₀.real {ω | ε ≤ |Z ω|} := by
  have hle1 : ‖charFun (P₀.map Z) t‖ ≤ 1 := norm_charFun_le_one t
  have h1 : 1 - ‖charFun (P₀.map Z) t‖ ^ 2 =
      (1 - ‖charFun (P₀.map Z) t‖) * (1 + ‖charFun (P₀.map Z) t‖) := by ring
  have h2 : 1 - ‖charFun (P₀.map Z) t‖ ≤ ‖charFun (P₀.map Z) t - 1‖ := by
    have := norm_sub_norm_le (1 : ℂ) (charFun (P₀.map Z) t)
    rwa [norm_one, norm_sub_rev] at this
  have h3 : 1 - ‖charFun (P₀.map Z) t‖ ^ 2 ≤ 2 * ‖charFun (P₀.map Z) t - 1‖ := by
    rw [h1]
    calc
      (1 - ‖charFun (P₀.map Z) t‖) * (1 + ‖charFun (P₀.map Z) t‖) ≤
          (1 - ‖charFun (P₀.map Z) t‖) * 2 :=
        mul_le_mul_of_nonneg_left (by linarith) (sub_nonneg.mpr hle1)
      _ = 2 * (1 - ‖charFun (P₀.map Z) t‖) := mul_comm _ _
      _ ≤ 2 * ‖charFun (P₀.map Z) t - 1‖ := mul_le_mul_of_nonneg_left h2 zero_le_two
  linarith [norm_charFun_sub_one_le hZ t hε]

private lemma tendsto_sum_one_sub_sq_norm_charFun {k : ℕ → ℕ} {u : ℕ → ℕ → ℝ} {t : ℝ}
    (hu_nonneg : ∀ᶠ n in atTop, ∀ j < k n, 0 ≤ u n j)
    (hu_le_one : ∀ᶠ n in atTop, ∀ j < k n, u n j ≤ 1)
    (hu_max : Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ) (u n)) atTop (𝓝 0))
    (hu_prod : Tendsto (fun n ↦ ∏ j ∈ Finset.range (k n), (1 - u n j)) atTop
      (𝓝 (Real.exp (-t ^ 2)))) :
    Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), u n j) atTop (𝓝 (t ^ 2)) := by
  have hL : Tendsto (fun n ↦ -Real.log (∏ j ∈ Finset.range (k n), (1 - u n j))) atTop
      (𝓝 (t ^ 2)) := by
    have ht := ((Real.continuousAt_log (Real.exp_pos (-t ^ 2)).ne').tendsto.comp hu_prod).neg
    simpa [Real.log_exp] using ht
  rw [Metric.tendsto_atTop]
  intro ε hε
  let δ : ℝ := min (1 / 2) (ε / (4 * (t ^ 2 + 1)))
  have hδ_pos : 0 < δ := lt_min (by norm_num) (div_pos hε (by positivity))
  have hδ_lt_one : δ < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hδ_mul : δ * (t ^ 2 + 1) ≤ ε / 4 := by
    calc
      δ * (t ^ 2 + 1) ≤ (ε / (4 * (t ^ 2 + 1))) * (t ^ 2 + 1) :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ = ε / 4 := by field_simp [show t ^ 2 + 1 ≠ 0 by positivity]
  have hmax_ev : ∀ᶠ n in atTop, ∀ j < k n, u n j ≤ δ := by
    filter_upwards [(tendsto_order.mp hu_max).2 δ hδ_pos] with n hn j hj
    exact (le_fold_max_zero (Finset.mem_range.mpr hj)).trans hn.le
  have hL_ball : ∀ᶠ n in atTop,
      |-Real.log (∏ j ∈ Finset.range (k n), (1 - u n j)) - t ^ 2| < min (1 : ℝ) (ε / 2) := by
    filter_upwards [eventually_atTop.mpr
      (Metric.tendsto_atTop.mp hL (min (1 : ℝ) (ε / 2)) (lt_min one_pos (half_pos hε)))]
      with n hn
    simpa [Real.dist_eq] using hn
  suffices ∀ᶠ n in atTop, dist (∑ j ∈ Finset.range (k n), u n j) (t ^ 2) < ε from
    eventually_atTop.mp this
  filter_upwards [hu_nonneg, hu_le_one, hmax_ev, hL_ball] with n hn0 hn1 hn_max hnL
  have hfac_pos : ∀ j ∈ Finset.range (k n), 1 - u n j ≠ 0 := fun j hj ↦ by
    have := hn_max j (Finset.mem_range.mp hj); linarith
  have hlog_eq : -Real.log (∏ j ∈ Finset.range (k n), (1 - u n j)) =
      ∑ j ∈ Finset.range (k n), -Real.log (1 - u n j) := by
    rw [Real.log_prod hfac_pos, Finset.sum_neg_distrib]
  have hlog_bounds : ∀ j ∈ Finset.range (k n),
      u n j ≤ -Real.log (1 - u n j) ∧ (1 - δ) * (-Real.log (1 - u n j)) ≤ u n j := by
    intro j hj
    have hjk : j < k n := Finset.mem_range.mp hj
    have hj0 := hn0 j hjk
    have hjδ := hn_max j hjk
    have h1u_pos : 0 < 1 - u n j := by linarith
    have hlo : u n j ≤ -Real.log (1 - u n j) := by
      have hexp := Real.add_one_le_exp (-u n j)
      have hlog := Real.log_le_log h1u_pos (by linarith : 1 - u n j ≤ Real.exp (-u n j))
      rw [Real.log_exp] at hlog
      linarith
    have hhi : -Real.log (1 - u n j) ≤ u n j / (1 - δ) := by
      have h1 : -Real.log (1 - u n j) = Real.log (1 - u n j)⁻¹ := by rw [Real.log_inv]
      rw [h1]
      have h2 := (Real.log_le_sub_one_of_pos (inv_pos.mpr h1u_pos)).trans_eq
        (show (1 - u n j)⁻¹ - 1 = u n j / (1 - u n j) by field_simp [h1u_pos.ne']; ring)
      exact h2.trans (div_le_div_of_nonneg_left hj0 (by linarith) (by linarith))
    exact ⟨hlo, (le_div_iff₀' (by linarith)).mp hhi⟩
  have hS_le_L : ∑ j ∈ Finset.range (k n), u n j ≤
      -Real.log (∏ j ∈ Finset.range (k n), (1 - u n j)) := by
    rw [hlog_eq]; exact Finset.sum_le_sum fun j hj ↦ (hlog_bounds j hj).1
  have hL_le_S : (1 - δ) * (-Real.log (∏ j ∈ Finset.range (k n), (1 - u n j))) ≤
      ∑ j ∈ Finset.range (k n), u n j := by
    rw [hlog_eq, Finset.mul_sum]; exact Finset.sum_le_sum fun j hj ↦ (hlog_bounds j hj).2
  have hnL1 : |-Real.log (∏ j ∈ Finset.range (k n), (1 - u n j)) - t ^ 2| < 1 :=
    hnL.trans_le (min_le_left _ _)
  have hnL2 : |-Real.log (∏ j ∈ Finset.range (k n), (1 - u n j)) - t ^ 2| < ε / 2 :=
    hnL.trans_le (min_le_right _ _)
  have hL_lt : -Real.log (∏ j ∈ Finset.range (k n), (1 - u n j)) < t ^ 2 + 1 := by
    linarith [(abs_lt.mp hnL1).2]
  have hL_nonneg : 0 ≤ -Real.log (∏ j ∈ Finset.range (k n), (1 - u n j)) := by
    have hS0 : 0 ≤ ∑ j ∈ Finset.range (k n), u n j :=
      Finset.sum_nonneg fun j hj ↦ hn0 j (Finset.mem_range.mp hj)
    linarith
  have hS_lt_ub : ∑ j ∈ Finset.range (k n), u n j - t ^ 2 < ε := by
    linarith [(abs_lt.mp hnL2).2]
  have hS_gt_lb : t ^ 2 - ∑ j ∈ Finset.range (k n), u n j < ε := by
    have h1 := (abs_lt.mp hnL2).1
    nlinarith
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

private lemma integrable_exp_mul_I {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {Z : Ω₀ → ℝ} (hZ : AEMeasurable Z P₀) (t : ℝ) :
    Integrable (fun ω ↦ Complex.exp ((t * Z ω : ℝ) * Complex.I)) P₀ :=
  Integrable.mono' (integrable_const (1 : ℝ))
    ((Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul
        continuous_const)).comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    (.of_forall fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le)

private lemma re_charFun_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {Z : Ω₀ → ℝ} (hZ : AEMeasurable Z P₀) (t : ℝ) :
    (charFun (P₀.map Z) t).re = ∫ ω, Real.cos (t * Z ω) ∂P₀ := by
  rw [charFun_apply_real, integral_map hZ (by fun_prop)]
  have h1 : (fun ω ↦ Complex.exp ((t : ℂ) * (Z ω : ℂ) * Complex.I)) =
      fun ω ↦ Complex.exp (((t * Z ω : ℝ) : ℂ) * Complex.I) :=
    funext fun ω ↦ by push_cast; rfl
  have hcomm : (∫ ω, Complex.exp (((t * Z ω : ℝ) : ℂ) * Complex.I) ∂P₀).re =
      ∫ ω, (Complex.exp (((t * Z ω : ℝ) : ℂ) * Complex.I)).re ∂P₀ :=
    (Complex.reCLM.integral_comp_comm (integrable_exp_mul_I hZ t)).symm
  rw [h1, hcomm]
  congr 1; ext ω; exact Complex.exp_ofReal_mul_I_re (t * Z ω)

private lemma im_charFun_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {Z : Ω₀ → ℝ} (hZ : AEMeasurable Z P₀) (t : ℝ) :
    (charFun (P₀.map Z) t).im = ∫ ω, Real.sin (t * Z ω) ∂P₀ := by
  rw [charFun_apply_real, integral_map hZ (by fun_prop)]
  have h1 : (fun ω ↦ Complex.exp ((t : ℂ) * (Z ω : ℂ) * Complex.I)) =
      fun ω ↦ Complex.exp (((t * Z ω : ℝ) : ℂ) * Complex.I) :=
    funext fun ω ↦ by push_cast; rfl
  have hcomm : (∫ ω, Complex.exp (((t * Z ω : ℝ) : ℂ) * Complex.I) ∂P₀).im =
      ∫ ω, (Complex.exp (((t * Z ω : ℝ) : ℂ) * Complex.I)).im ∂P₀ :=
    (Complex.imCLM.integral_comp_comm (integrable_exp_mul_I hZ t)).symm
  rw [h1, hcomm]
  congr 1; ext ω; exact Complex.exp_ofReal_mul_I_im (t * Z ω)

private lemma integrable_cos_mul {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {Z : Ω₀ → ℝ} (hZ : AEMeasurable Z P₀) (t : ℝ) :
    Integrable (fun ω ↦ Real.cos (t * Z ω)) P₀ :=
  Integrable.mono' (integrable_const (1 : ℝ))
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
      hZ.aestronglyMeasurable) (.of_forall fun _ ↦ Real.abs_cos_le_one _)

private lemma integrable_sin_mul {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {Z : Ω₀ → ℝ} (hZ : AEMeasurable Z P₀) (t : ℝ) :
    Integrable (fun ω ↦ Real.sin (t * Z ω)) P₀ :=
  Integrable.mono' (integrable_const (1 : ℝ))
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
      hZ.aestronglyMeasurable) (.of_forall fun _ ↦ Real.abs_sin_le_one _)

private lemma integral_cos_sub_sq_eq {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {Z : Ω₀ → ℝ} (hZ : MemLp Z 2 P₀) (t : ℝ) :
    ∫ ω₁, ((t ^ 2 / 2) * (Z ω₁ ^ 2 + ∫ ω₂, Z ω₂ ^ 2 ∂P₀) -
      (1 - (Real.cos (t * Z ω₁) * (charFun (P₀.map Z) t).re +
        Real.sin (t * Z ω₁) * (charFun (P₀.map Z) t).im))) ∂P₀ =
      t ^ 2 * (∫ ω, Z ω ^ 2 ∂P₀) - (1 - ‖charFun (P₀.map Z) t‖ ^ 2) := by
  have hZm : AEMeasurable Z P₀ := hZ.aemeasurable
  have hZ2 : Integrable (fun ω ↦ Z ω ^ 2) P₀ := hZ.integrable_sq
  have hcos_int := integrable_cos_mul hZm t
  have hsin_int := integrable_sin_mul hZm t
  have hint_c : Integrable (fun ω₁ ↦ Real.cos (t * Z ω₁) * (charFun (P₀.map Z) t).re) P₀ :=
    hcos_int.mul_const _
  have hint_s : Integrable (fun ω₁ ↦ Real.sin (t * Z ω₁) * (charFun (P₀.map Z) t).im) P₀ :=
    hsin_int.mul_const _
  have hint_cs : Integrable (fun ω₁ ↦ Real.cos (t * Z ω₁) * (charFun (P₀.map Z) t).re +
      Real.sin (t * Z ω₁) * (charFun (P₀.map Z) t).im) P₀ := hint_c.add hint_s
  have hint_left : Integrable (fun ω₁ ↦ (t ^ 2 / 2) * (Z ω₁ ^ 2 + ∫ ω₂, Z ω₂ ^ 2 ∂P₀)) P₀ :=
    (hZ2.add (integrable_const _)).const_mul _
  have hint_right : Integrable (fun ω₁ ↦
      1 - (Real.cos (t * Z ω₁) * (charFun (P₀.map Z) t).re +
        Real.sin (t * Z ω₁) * (charFun (P₀.map Z) t).im)) P₀ :=
    (integrable_const _).sub hint_cs
  rw [integral_sub hint_left hint_right, integral_const_mul,
    integral_add hZ2 (integrable_const _), integral_const, smul_eq_mul, probReal_univ, one_mul,
    integral_sub (integrable_const _) hint_cs, integral_const, smul_eq_mul, probReal_univ,
    one_mul, integral_add hint_c hint_s, integral_mul_const, integral_mul_const,
    ← re_charFun_eq hZm t, ← im_charFun_eq hZm t, Complex.sq_norm, Complex.normSq_apply]
  ring

private lemma setIntegral_sq_le_symm {Ω₀ : Type*} [MeasurableSpace Ω₀] {P₀ : Measure Ω₀}
    [IsProbabilityMeasure P₀] {Z : Ω₀ → ℝ} (hZ : MemLp Z 2 P₀) (hmean : ∫ ω, Z ω ∂P₀ = 0)
    {ε : ℝ} (hε : 0 < ε) :
    P₀.real {ω | |Z ω| ≤ ε / 2} * ((6 / ε) ^ 2 / 16) *
        ∫ ω in {ω | ε < |Z ω|}, Z ω ^ 2 ∂P₀ ≤
      (6 / ε) ^ 2 * (∫ ω, Z ω ^ 2 ∂P₀) - (1 - ‖charFun (P₀.map Z) (6 / ε)‖ ^ 2) := by
  let t : ℝ := 6 / ε
  have ht_pos : 0 < t := div_pos (by norm_num) hε
  have hZm : AEMeasurable Z P₀ := hZ.aemeasurable
  have hZ1 : Integrable Z P₀ := hZ.integrable one_le_two
  have hZ2 : Integrable (fun ω ↦ Z ω ^ 2) P₀ := hZ.integrable_sq
  have hcos_int := integrable_cos_mul hZm t
  have hsin_int := integrable_sin_mul hZm t
  have hsq_rw : ∀ ω₁ ω₂ : Ω₀, (t * (Z ω₁ - Z ω₂)) ^ 2 / 2 =
      (t ^ 2 / 2) * Z ω₁ ^ 2 - (t ^ 2 * Z ω₁) * Z ω₂ + (t ^ 2 / 2) * Z ω₂ ^ 2 := fun _ _ ↦ by
    ring
  have hcos_rw : ∀ ω₁ ω₂ : Ω₀, 1 - Real.cos (t * (Z ω₁ - Z ω₂)) =
      1 - (Real.cos (t * Z ω₁) * Real.cos (t * Z ω₂) +
        Real.sin (t * Z ω₁) * Real.sin (t * Z ω₂)) := fun ω₁ ω₂ ↦ by
    rw [mul_sub, Real.cos_sub]
  have hint_sq (ω₁ : Ω₀) : Integrable (fun ω₂ ↦ (t * (Z ω₁ - Z ω₂)) ^ 2 / 2) P₀ := by
    simp only [hsq_rw]
    exact ((integrable_const _).sub (hZ1.const_mul _)).add (hZ2.const_mul _)
  have hint_cos (ω₁ : Ω₀) : Integrable (fun ω₂ ↦ 1 - Real.cos (t * (Z ω₁ - Z ω₂))) P₀ := by
    simp only [hcos_rw]
    exact (integrable_const _).sub ((hcos_int.const_mul _).add (hsin_int.const_mul _))
  let outer : Ω₀ → ℝ := fun ω₁ ↦
    (t ^ 2 / 2) * (Z ω₁ ^ 2 + ∫ ω₂, Z ω₂ ^ 2 ∂P₀) -
      (1 - (Real.cos (t * Z ω₁) * (charFun (P₀.map Z) t).re +
        Real.sin (t * Z ω₁) * (charFun (P₀.map Z) t).im))
  have houter_eq (ω₁ : Ω₀) :
      ∫ ω₂, ((t * (Z ω₁ - Z ω₂)) ^ 2 / 2 - (1 - Real.cos (t * (Z ω₁ - Z ω₂)))) ∂P₀ =
        outer ω₁ := by
    rw [integral_sub (hint_sq ω₁) (hint_cos ω₁)]
    have hI1 : ∫ ω₂, (t * (Z ω₁ - Z ω₂)) ^ 2 / 2 ∂P₀ =
        (t ^ 2 / 2) * (Z ω₁ ^ 2 + ∫ ω₂, Z ω₂ ^ 2 ∂P₀) := by
      have hint1 : Integrable (fun ω₂ ↦ (t ^ 2 / 2) * Z ω₁ ^ 2 - (t ^ 2 * Z ω₁) * Z ω₂) P₀ :=
        (integrable_const _).sub (hZ1.const_mul _)
      simp only [hsq_rw]
      rw [integral_add hint1 (hZ2.const_mul _),
        integral_sub (integrable_const _) (hZ1.const_mul _), integral_const, smul_eq_mul,
        probReal_univ, one_mul, integral_const_mul, hmean, mul_zero, sub_zero,
        integral_const_mul]
      ring
    have hI2 : ∫ ω₂, (1 - Real.cos (t * (Z ω₁ - Z ω₂))) ∂P₀ =
        1 - (Real.cos (t * Z ω₁) * (charFun (P₀.map Z) t).re +
          Real.sin (t * Z ω₁) * (charFun (P₀.map Z) t).im) := by
      have hint_c : Integrable (fun ω₂ ↦ Real.cos (t * Z ω₁) * Real.cos (t * Z ω₂)) P₀ :=
        hcos_int.const_mul _
      have hint_s : Integrable (fun ω₂ ↦ Real.sin (t * Z ω₁) * Real.sin (t * Z ω₂)) P₀ :=
        hsin_int.const_mul _
      have hint_cs : Integrable (fun ω₂ ↦ Real.cos (t * Z ω₁) * Real.cos (t * Z ω₂) +
          Real.sin (t * Z ω₁) * Real.sin (t * Z ω₂)) P₀ := hint_c.add hint_s
      simp only [hcos_rw]
      rw [integral_sub (integrable_const _) hint_cs, integral_const, smul_eq_mul, probReal_univ,
        one_mul, integral_add hint_c hint_s, integral_const_mul, integral_const_mul,
        re_charFun_eq hZm t, im_charFun_eq hZm t]
    rw [hI1, hI2]
  have hg_nonneg : ∀ u : ℝ, 0 ≤ u ^ 2 / 2 - (1 - Real.cos u) := fun u ↦ by
    linarith [Real.one_sub_sq_div_two_le_cos (x := u)]
  have hg_lower : ∀ u : ℝ, 3 ≤ |u| → u ^ 2 / 4 ≤ u ^ 2 / 2 - (1 - Real.cos u) := fun u hu ↦ by
    have hsq : 9 ≤ u ^ 2 := by rw [← sq_abs]; nlinarith
    have hcos : 1 - Real.cos u ≤ 2 := by linarith [Real.neg_one_le_cos u]
    linarith
  have hs1 : NullMeasurableSet {ω | ε < |Z ω|} P₀ :=
    (continuous_abs.measurable.comp_aemeasurable hZm).nullMeasurable measurableSet_Ioi
  have hpoint : ∀ ω₁ : Ω₀,
      {ω | ε < |Z ω|}.indicator (fun ω ↦ P₀.real {ω₂ | |Z ω₂| ≤ ε / 2} * (t ^ 2 / 16) *
        Z ω ^ 2) ω₁ ≤ outer ω₁ := by
    intro ω₁
    rw [← houter_eq ω₁]
    by_cases hω₁ : ε < |Z ω₁|
    · rw [Set.indicator_of_mem hω₁]
      have hint_g := (hint_sq ω₁).sub (hint_cos ω₁)
      have hconst_eq : P₀.real {ω₂ | |Z ω₂| ≤ ε / 2} * (t ^ 2 / 16) * Z ω₁ ^ 2 =
          ∫ _ in {ω₂ | |Z ω₂| ≤ ε / 2}, (t ^ 2 / 16 * Z ω₁ ^ 2) ∂P₀ := by
        rw [setIntegral_const, smul_eq_mul, mul_assoc]
      rw [hconst_eq]
      refine (setIntegral_mono_ae_restrict (integrableOn_const (hs := measure_ne_top P₀ _))
        hint_g.integrableOn ?_).trans (setIntegral_le_integral hint_g (.of_forall fun ω₂ ↦
        hg_nonneg _))
      have hs2 : NullMeasurableSet {ω₂ | |Z ω₂| ≤ ε / 2} P₀ :=
        (continuous_abs.measurable.comp_aemeasurable hZm).nullMeasurable measurableSet_Iic
      filter_upwards [ae_restrict_mem₀ hs2] with ω₂ (hω₂ : |Z ω₂| ≤ ε / 2)
      have hdiff_gt : ε / 2 < |Z ω₁ - Z ω₂| := by
        have := abs_sub_abs_le_abs_sub (Z ω₁) (Z ω₂); linarith
      have hdiff_half : |Z ω₁| / 2 < |Z ω₁ - Z ω₂| := by
        have := abs_sub_abs_le_abs_sub (Z ω₁) (Z ω₂); linarith
      have hu : 3 ≤ |t * (Z ω₁ - Z ω₂)| := by
        rw [abs_mul, abs_of_pos ht_pos]
        have : t * (ε / 2) = 3 := by dsimp only [t]; field_simp [hε.ne']; norm_num
        linarith [mul_lt_mul_of_pos_left hdiff_gt ht_pos]
      have hsq_diff : Z ω₁ ^ 2 / 4 ≤ (Z ω₁ - Z ω₂) ^ 2 := by
        rw [← sq_abs (Z ω₁), ← sq_abs (Z ω₁ - Z ω₂)]
        have : (|Z ω₁| / 2) ^ 2 ≤ |Z ω₁ - Z ω₂| ^ 2 :=
          pow_le_pow_left₀ (by positivity) hdiff_half.le 2
        linarith
      have hmul_sq : t ^ 2 / 16 * Z ω₁ ^ 2 ≤ (t * (Z ω₁ - Z ω₂)) ^ 2 / 4 := by
        calc
          t ^ 2 / 16 * Z ω₁ ^ 2 = (t ^ 2 / 4) * (Z ω₁ ^ 2 / 4) := by ring
          _ ≤ (t ^ 2 / 4) * (Z ω₁ - Z ω₂) ^ 2 :=
            mul_le_mul_of_nonneg_left hsq_diff (by positivity)
          _ = (t * (Z ω₁ - Z ω₂)) ^ 2 / 4 := by ring
      exact hmul_sq.trans (hg_lower (t * (Z ω₁ - Z ω₂)) hu)
    · rw [Set.indicator_of_notMem hω₁]
      exact integral_nonneg fun _ ↦ hg_nonneg _
  have hint_lhs : Integrable ({ω | ε < |Z ω|}.indicator
      (fun ω ↦ P₀.real {ω₂ | |Z ω₂| ≤ ε / 2} * (t ^ 2 / 16) * Z ω ^ 2)) P₀ :=
    (hZ2.const_mul _).integrableOn.integrable_indicator₀ hs1
  have hint_outer : Integrable outer P₀ :=
    ((hZ2.add (integrable_const _)).const_mul _).sub
      ((integrable_const _).sub ((hcos_int.mul_const _).add (hsin_int.mul_const _)))
  have hint_mono := integral_mono hint_lhs hint_outer hpoint
  rw [integral_indicator₀ hs1, integral_const_mul, integral_cos_sub_sq_eq hZ t] at hint_mono
  exact hint_mono

/-- **Lindeberg–Feller CLT in CDF form (eventual row conditions)**: any `IsLindebergArray`
satisfying eventual row-wise independence, zero means, and unit total row variance converges in
CDF to `gaussianReal 0 1` (with centering constants `A n = 0`). -/
theorem tendsto_cdf_sum_of_isLindebergArray {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ}
    (hL : IsLindebergArray X k P)
    (hindep : ∀ᶠ n in atTop, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ᶠ n in atTop, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0)
    (hvar : ∀ᶠ n in atTop, ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n = 1) (x : ℝ) :
    Tendsto (fun n ↦ cdf ((P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)) x)
      atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
  obtain ⟨N, hN⟩ := eventually_atTop.mp (hindep.and (hmean.and hvar))
  let X' : (n : ℕ) → ℕ → Ω n → ℝ := fun n j ω ↦ if N ≤ n then X n j ω else 0
  let k' : ℕ → ℕ := fun n ↦ if N ≤ n then k n else 0
  have hX'_lind : IsLindebergArray X' k' P := by
    rw [isLindebergArray_iff]
    refine ⟨fun n j hj ↦ ?_, fun ε hε ↦ ?_⟩
    · by_cases hn : N ≤ n
      · simp only [k', hn, ↓reduceIte] at hj
        simpa only [X', hn, ↓reduceIte] using hL.memLp n hj
      · simp [k', hn] at hj
    · refine (hL.tendsto_sum_setIntegral hε).congr' ?_
      filter_upwards [eventually_ge_atTop N] with n hn
      simp only [k', X', hn, ↓reduceIte]
  have hX'_indep : ∀ n, iIndepFun ((Finset.range (k' n)).restrict (X' n)) (P n) := by
    intro n
    by_cases hn : N ≤ n
    · have hk_eq : k' n = k n := by simp [k', hn]
      have hX_eq : X' n = X n := by funext j ω; simp [X', hn]
      rw [hk_eq, hX_eq]
      exact (hN n hn).1
    · have : IsEmpty ↥(Finset.range (k' n)) := ⟨fun ⟨_, hj⟩ ↦ by simp [k', hn] at hj⟩
      exact iIndepFun.of_subsingleton
  have hX'_mean : ∀ n, ∀ j < k' n, ∫ ω, X' n j ω ∂P n = 0 := by
    intro n j hj
    by_cases hn : N ≤ n
    · simp only [k', hn, ↓reduceIte] at hj
      simp only [X', hn, ↓reduceIte]
      exact (hN n hn).2.1 j hj
    · simp [k', hn] at hj
  have hX'_var : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k' n), ∫ ω, X' n j ω ^ 2 ∂P n)
      atTop (𝓝 ((1 : ℝ≥0) : ℝ)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop N] with n hn
    simp only [k', X', hn, ↓reduceIte]
    exact ((hN n hn).2.2).symm
  have htend := hX'_lind.tendstoInDistribution_sum hX'_indep hX'_mean hX'_var
    (Z := (id : ℝ → ℝ)) (P' := gaussianReal 0 1) ⟨aemeasurable_id, Measure.map_id⟩
  have : NullSingletonClass ((gaussianReal 0 1).map id) := by
    rw [Measure.map_id]
    exact nullSingletonClass_gaussianReal one_ne_zero
  have hcdf_eq : Tendsto (fun n ↦ cdf ((P n).map (fun ω ↦ ∑ j ∈ Finset.range (k' n), X' n j ω)) x)
      atTop (𝓝 (cdf (gaussianReal 0 1) x)) := by
    simpa [Measure.map_id] using htend.tendsto_cdf x
  refine hcdf_eq.congr' ?_
  filter_upwards [eventually_ge_atTop N] with n hn
  simp only [k', X', hn, ↓reduceIte]

/-- **Gnedenko–Kolmogorov Necessary and Sufficient Criterion** (`th:kolmo`), eventual version:
under eventual row-wise mutual independence, zero means, `L²` integrability, and eventual unit
sum of variances, weak convergence of centered row sums to `N(0, 1)` together with
infinitesimality holds if and only if the array satisfies `ProbabilityTheory.IsLindebergArray`. -/
theorem gnedenko_kolmogorov_iff_eventually {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ}
    (hindep : ∀ᶠ n in atTop, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ᶠ n in atTop, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0)
    (hmem : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n))
    (hvar : ∀ᶠ n in atTop, ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n = 1) :
    (∃ A : ℕ → ℝ,
      (∀ x : ℝ, Tendsto (fun n ↦
        cdf ((P n).map (fun ω ↦ (∑ j ∈ Finset.range (k n), X n j ω) - A n)) x)
        atTop (𝓝 (cdf (gaussianReal 0 1) x))) ∧
      IsInfinitesimal X k P) ↔
    IsLindebergArray X k P := by
  constructor
  · rintro ⟨A, hcdf, hinf⟩
    rw [isLindebergArray_iff]
    refine ⟨hmem, fun ε hε ↦ ?_⟩
    let t : ℝ := 6 / ε
    have ht_pos : 0 < t := div_pos (by norm_num) hε
    let u : ℕ → ℕ → ℝ := fun n j ↦ 1 - ‖charFun ((P n).map (X n j)) t‖ ^ 2
    have hu_nonneg : ∀ᶠ n in atTop, ∀ j < k n, 0 ≤ u n j := .of_forall fun n j _ ↦ by
      have h1 : ‖charFun ((P n).map (X n j)) t‖ ≤ 1 := norm_charFun_le_one t
      nlinarith [norm_nonneg (charFun ((P n).map (X n j)) t)]
    have hu_le_one : ∀ᶠ n in atTop, ∀ j < k n, u n j ≤ 1 := .of_forall fun n j _ ↦ by
      dsimp only [u]; linarith [sq_nonneg ‖charFun ((P n).map (X n j)) t‖]
    have hu_max : Tendsto (fun n ↦ (Finset.range (k n)).fold max (0 : ℝ) (u n)) atTop (𝓝 0) := by
      rw [Metric.tendsto_atTop]
      intro δ hδ
      let η : ℝ := δ / (8 * (|t| + 1))
      have hη_pos : 0 < η := div_pos hδ (by positivity)
      have hinf_η := (tendsto_order.mp (hinf η hη_pos)).2 (δ / 8) (by positivity)
      suffices ∀ᶠ n in atTop,
          dist ((Finset.range (k n)).fold max (0 : ℝ) (u n)) 0 < δ from
        eventually_atTop.mp this
      filter_upwards [hinf_η] with n hn
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (fold_max_zero_nonneg _ _)]
      refine (fold_max_zero_le _ (by positivity : 0 ≤ 3 * δ / 4) fun j hj ↦ ?_).trans_lt
        (by linarith)
      have hjk : j < k n := Finset.mem_range.mp hj
      have hbound := one_sub_sq_norm_charFun_le (hmem n j hjk).aemeasurable t hη_pos
      have hp_le : (P n).real {ω | η ≤ |X n j ω|} < δ / 8 :=
        (le_fold_max_zero hj).trans_lt hn
      have hmul_η : 2 * |t| * η ≤ δ / 4 := by
        dsimp only [η]
        have h1 : |t| / (|t| + 1) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
        calc
          2 * |t| * (δ / (8 * (|t| + 1))) = (δ / 4) * (|t| / (|t| + 1)) := by field_simp; ring
          _ ≤ (δ / 4) * 1 := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = δ / 4 := mul_one _
      linarith
    have hS_meas : ∀ n, AEMeasurable (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω) (P n) :=
      fun n ↦ Finset.aemeasurable_fun_sum _ fun j hj ↦
        (hmem n j (Finset.mem_range.mp hj)).aemeasurable
    have htend_dist : TendstoInDistribution
        (fun n ω ↦ (∑ j ∈ Finset.range (k n), X n j ω) - A n)
        atTop (id : ℝ → ℝ) P (gaussianReal 0 1) := by
      refine TendstoInDistribution.of_tendsto_cdf
        (fun n ↦ (hS_meas n).sub aemeasurable_const) aemeasurable_id fun x ↦ ?_
      simpa [Measure.map_id] using hcdf x
    have hchar_tend := htend_dist.tendsto_charFun t
    have hu_prod : Tendsto (fun n ↦ ∏ j ∈ Finset.range (k n), (1 - u n j)) atTop
        (𝓝 (Real.exp (-t ^ 2))) := by
      have hnorm_sq : Tendsto
          (fun n ↦ ‖charFun ((P n).map (fun ω ↦ (∑ j ∈ Finset.range (k n), X n j ω) - A n)) t‖ ^
            2) atTop (𝓝 (Real.exp (-t ^ 2))) := by
        have hgauss : ‖charFun ((gaussianReal 0 1).map id) t‖ ^ 2 = Real.exp (-t ^ 2) := by
          rw [Measure.map_id, charFun_gaussianReal, Complex.norm_exp, ← Real.exp_nat_mul]
          congr 1
          simp [← Complex.ofReal_pow]
          ring
        rw [← hgauss]
        exact (hchar_tend.norm.pow 2)
      refine hnorm_sq.congr' ?_
      filter_upwards [hindep] with n hind_n
      have hshift : ‖charFun ((P n).map (fun ω ↦ (∑ j ∈ Finset.range (k n), X n j ω) - A n)) t‖ =
          ‖charFun ((P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)) t‖ := by
        have heq1 : charFun ((P n).map (fun ω ↦ (∑ j ∈ Finset.range (k n), X n j ω) - A n)) t =
            Complex.exp ((-(t * A n) : ℝ) * Complex.I) *
              charFun ((P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)) t := by
          have hm : AEMeasurable (fun ω ↦ (∑ j ∈ Finset.range (k n), X n j ω) - A n) (P n) :=
            (hS_meas n).sub aemeasurable_const
          rw [charFun_apply_real, integral_map hm (by fun_prop),
            charFun_apply_real, integral_map (hS_meas n) (by fun_prop), ← integral_const_mul]
          refine integral_congr_ae (.of_forall fun ω ↦ ?_)
          dsimp only
          rw [← Complex.exp_add]
          congr 1
          push_cast; ring
        rw [heq1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
      have hprod_char :
          charFun ((P n).map (fun ω ↦ ∑ j ∈ Finset.range (k n), X n j ω)) t =
            ∏ j ∈ Finset.range (k n), charFun ((P n).map (X n j)) t := by
        simpa [Finset.prod_apply] using congr_fun (hind_n.charFun_map_fun_finsetSum_eq_prod
          fun j hj ↦ (hmem n j (Finset.mem_range.mp hj)).aemeasurable) t
      rw [hshift, hprod_char, norm_prod, ← Finset.prod_pow]
      exact Finset.prod_congr rfl fun j _ ↦ by dsimp only [u]; ring
    have hu_sum : Tendsto (fun n ↦ ∑ j ∈ Finset.range (k n), u n j) atTop (𝓝 (t ^ 2)) :=
      tendsto_sum_one_sub_sq_norm_charFun hu_nonneg hu_le_one hu_max hu_prod
    have hdiff_zero : Tendsto (fun n ↦
        t ^ 2 * (∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n) -
          ∑ j ∈ Finset.range (k n), u n j) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n ↦ t ^ 2 * ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n)
          atTop (𝓝 (t ^ 2)) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [hvar] with n hvn
        rw [hvn, mul_one]
      simpa using h1.sub hu_sum
    have hscale_tend : Tendsto (fun n ↦ (t ^ 2 / 32)⁻¹ *
        (t ^ 2 * (∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n) -
          ∑ j ∈ Finset.range (k n), u n j)) atTop (𝓝 0) := by
      simpa only [mul_zero] using hdiff_zero.const_mul (t ^ 2 / 32)⁻¹
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hscale_tend
      (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦ integral_nonneg fun _ ↦ sq_nonneg _) ?_
    have hinf_half := (tendsto_order.mp (hinf (ε / 2) (half_pos hε))).2 (1 / 2) (by norm_num)
    filter_upwards [hmean, hinf_half] with n hmean_n hinf_n
    rw [le_inv_mul_iff₀ (show 0 < t ^ 2 / 32 by positivity)]
    have hsum_le : (t ^ 2 / 32) *
        ∑ j ∈ Finset.range (k n), ∫ ω in {ω | ε < |X n j ω|}, X n j ω ^ 2 ∂P n ≤
        ∑ j ∈ Finset.range (k n), (t ^ 2 * ∫ ω, X n j ω ^ 2 ∂P n - u n j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j hj ↦ ?_
      have hjk : j < k n := Finset.mem_range.mp hj
      have hp_half : 1 / 2 ≤ (P n).real {ω | |X n j ω| ≤ ε / 2} := by
        have hlt_le : {ω | ε / 2 < |X n j ω|} ⊆ {ω | ε / 2 ≤ |X n j ω|} :=
          fun _ (h : ε / 2 < |X n j _|) ↦ show ε / 2 ≤ |X n j _| from h.le
        have hnot : {ω | |X n j ω| ≤ ε / 2} = {ω | ε / 2 < |X n j ω|}ᶜ := by
          ext ω; simp [not_lt]
        have hs_lt : NullMeasurableSet {ω | ε / 2 < |X n j ω|} (P n) :=
          (continuous_abs.measurable.comp_aemeasurable
            (hmem n j hjk).aemeasurable).nullMeasurable measurableSet_Ioi
        have hsum_compl := measureReal_add_measureReal_compl₀ (μ := P n) hs_lt
        rw [probReal_univ] at hsum_compl
        have htail_lt : (P n).real {ω | ε / 2 < |X n j ω|} ≤ 1 / 2 :=
          (measureReal_mono hlt_le).trans ((le_fold_max_zero hj).trans hinf_n.le)
        rw [hnot]; linarith
      have hsymm := setIntegral_sq_le_symm (hmem n j hjk) (hmean_n j hjk) hε
      have hmul_le : (t ^ 2 / 32) * ∫ ω in {ω | ε < |X n j ω|}, X n j ω ^ 2 ∂P n ≤
          (P n).real {ω | |X n j ω| ≤ ε / 2} * (t ^ 2 / 16) *
            ∫ ω in {ω | ε < |X n j ω|}, X n j ω ^ 2 ∂P n := by
        have h1 : t ^ 2 / 32 ≤ (P n).real {ω | |X n j ω| ≤ ε / 2} * (t ^ 2 / 16) := by
          nlinarith [sq_nonneg t]
        exact mul_le_mul_of_nonneg_right h1 (integral_nonneg fun _ ↦ sq_nonneg _)
      exact hmul_le.trans hsymm
    refine hsum_le.trans_eq ?_
    rw [Finset.sum_sub_distrib, ← Finset.mul_sum]
  · intro hL
    refine ⟨fun _ ↦ 0, fun x ↦ ?_, isInfinitesimal_of_isLindebergArray hL⟩
    simpa only [sub_zero] using tendsto_cdf_sum_of_isLindebergArray hL hindep hmean hvar x

/-- **Gnedenko–Kolmogorov Necessary and Sufficient Criterion** (`th:kolmo`):
exact `∀ n` formulation for row-wise mutually independent zero-mean `L²` triangular arrays with
unit total row variance. -/
theorem gnedenko_kolmogorov_iff {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {P : (n : ℕ) → Measure (Ω n)} [∀ n, IsProbabilityMeasure (P n)]
    {X : (n : ℕ) → ℕ → Ω n → ℝ} {k : ℕ → ℕ}
    (hindep : ∀ n, iIndepFun ((Finset.range (k n)).restrict (X n)) (P n))
    (hmean : ∀ n, ∀ j < k n, ∫ ω, X n j ω ∂P n = 0)
    (hmem : ∀ n, ∀ j < k n, MemLp (X n j) 2 (P n))
    (hvar : ∀ n, ∑ j ∈ Finset.range (k n), ∫ ω, X n j ω ^ 2 ∂P n = 1) :
    (∃ A : ℕ → ℝ,
      (∀ x : ℝ, Tendsto (fun n ↦
        cdf ((P n).map (fun ω ↦ (∑ j ∈ Finset.range (k n), X n j ω) - A n)) x)
        atTop (𝓝 (cdf (gaussianReal 0 1) x))) ∧
      IsInfinitesimal X k P) ↔
    IsLindebergArray X k P :=
  gnedenko_kolmogorov_iff_eventually (.of_forall hindep) (.of_forall hmean) hmem
    (.of_forall hvar)

end GnedenkoKolmogorov

section ShiftedChiSquaredArray

private lemma integral_pow_two_mul_gaussianReal_std (k : ℕ) :
    ∫ x : ℝ, x ^ (2 * k) ∂gaussianReal 0 1 = (2 * k - 1 : ℕ)‼ := by
  simpa using TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 1 k

/-- The centered chi-squared variable `x ^ 2 - 1` has mean `0` under `gaussianReal 0 1`. -/
theorem integral_sq_sub_one_gaussianReal :
    ∫ x : ℝ, (x ^ 2 - 1) ∂gaussianReal 0 1 = 0 := by
  have h2 := integral_pow_two_mul_gaussianReal_std 1
  simp only [mul_one] at h2
  rw [integral_sub (TauCeti.integrable_pow_gaussianReal 0 1 2) (integrable_const 1), h2,
    integral_const, smul_eq_mul, probReal_univ, one_mul]
  norm_num [Nat.doubleFactorial]

/-- The centered chi-squared variable `x ^ 2 - 1` has variance `2` under `gaussianReal 0 1`. -/
theorem integral_sq_sub_one_sq_gaussianReal :
    ∫ x : ℝ, (x ^ 2 - 1) ^ 2 ∂gaussianReal 0 1 = 2 := by
  have h2 := integral_pow_two_mul_gaussianReal_std 1
  have h4 := integral_pow_two_mul_gaussianReal_std 2
  have hi2 := TauCeti.integrable_pow_gaussianReal 0 1 2
  have hi4 := TauCeti.integrable_pow_gaussianReal 0 1 4
  have hi2m : Integrable (fun x : ℝ ↦ 2 * x ^ 2) (gaussianReal 0 1) := hi2.const_mul 2
  have hi42 : Integrable (fun x : ℝ ↦ x ^ 4 - 2 * x ^ 2) (gaussianReal 0 1) := hi4.sub hi2m
  have heq : (fun x : ℝ ↦ (x ^ 2 - 1) ^ 2) = fun x ↦ x ^ 4 - 2 * x ^ 2 + 1 := by ext x; ring
  rw [heq, integral_add hi42 (integrable_const 1), integral_sub hi4 hi2m, integral_const_mul,
    integral_const, smul_eq_mul, probReal_univ, one_mul]
  simp only [Nat.reduceMul] at h2 h4
  rw [h2, h4]
  norm_num [Nat.doubleFactorial]

/-- The fourth moment of `x ^ 2 - 1` under `gaussianReal 0 1` equals `60`. -/
theorem integral_sq_sub_one_pow_four_gaussianReal :
    ∫ x : ℝ, (x ^ 2 - 1) ^ 4 ∂gaussianReal 0 1 = 60 := by
  have h2 := integral_pow_two_mul_gaussianReal_std 1
  have h4 := integral_pow_two_mul_gaussianReal_std 2
  have h6 := integral_pow_two_mul_gaussianReal_std 3
  have h8 := integral_pow_two_mul_gaussianReal_std 4
  have hi2 : Integrable (fun x : ℝ ↦ 4 * x ^ 2) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul 4
  have hi4 : Integrable (fun x : ℝ ↦ 6 * x ^ 4) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 4).const_mul 6
  have hi6 : Integrable (fun x : ℝ ↦ 4 * x ^ 6) (gaussianReal 0 1) :=
    (TauCeti.integrable_pow_gaussianReal 0 1 6).const_mul 4
  have hi8 := TauCeti.integrable_pow_gaussianReal 0 1 8
  have h86 : Integrable (fun x : ℝ ↦ x ^ 8 - 4 * x ^ 6) (gaussianReal 0 1) := hi8.sub hi6
  have h864 : Integrable (fun x : ℝ ↦ x ^ 8 - 4 * x ^ 6 + 6 * x ^ 4) (gaussianReal 0 1) :=
    h86.add hi4
  have h8642 : Integrable (fun x : ℝ ↦ x ^ 8 - 4 * x ^ 6 + 6 * x ^ 4 - 4 * x ^ 2)
      (gaussianReal 0 1) := h864.sub hi2
  have heq : (fun x : ℝ ↦ (x ^ 2 - 1) ^ 4) =
      fun x ↦ x ^ 8 - 4 * x ^ 6 + 6 * x ^ 4 - 4 * x ^ 2 + 1 := by ext x; ring
  rw [heq, integral_add h8642 (integrable_const 1), integral_sub h864 hi2,
    integral_add h86 hi4, integral_sub hi8 hi6, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const, smul_eq_mul, probReal_univ, one_mul]
  simp only [Nat.reduceMul] at h2 h4 h6 h8
  rw [h2, h4, h6, h8]
  norm_num [Nat.doubleFactorial]

/-- Exponential tail bound for a scaled shifted `χ²₁` variable `a * (x ^ 2 - 1)` under
`gaussianReal 0 1` when `2 * |a| ≤ ε` and `a ≠ 0`. -/
theorem setIntegral_sq_mul_sq_sub_one_le_exp {a ε : ℝ} (ha : a ≠ 0) (hsmall : 2 * |a| ≤ ε) :
    ∫ x in {x : ℝ | ε < |a * (x ^ 2 - 1)|}, (a * (x ^ 2 - 1)) ^ 2 ∂gaussianReal 0 1 ≤
      256 * √2 * a ^ 2 * Real.exp (-(1 + ε / |a|) / 8) := by
  have ha_pos : 0 < |a| := abs_pos.mpr ha
  have hexp_int : Integrable (fun x : ℝ ↦ Real.exp ((1 / 4 : ℝ) * (1 * x ^ 2)))
      (gaussianReal 0 1) := by
    have hm := (TauCeti.Probability.mem_integrableExpSet_mul_sq_gaussianReal_iff 1 (1 / 4)).mpr
      (by norm_num)
    simpa only [integrableExpSet, Set.mem_ofPred_eq] using hm
  have hmgf : ∫ x : ℝ, Real.exp ((1 / 4 : ℝ) * (1 * x ^ 2)) ∂gaussianReal 0 1 = √2 := by
    have hm := TauCeti.Probability.mgf_mul_sq_gaussianReal (w := 1) (t := 1 / 4) (by norm_num)
    rw [mgf] at hm
    rw [hm]
    have hpow : (1 - 2 * ((1 : ℝ) / 4) * 1) ^ (-1 / 2 : ℝ) = (2 : ℝ) ^ (1 / 2 : ℝ) := by
      rw [show (1 - 2 * ((1 : ℝ) / 4) * 1 : ℝ) = (2 : ℝ)⁻¹ by norm_num,
        show (-1 / 2 : ℝ) = -(1 / 2 : ℝ) by ring, Real.inv_rpow zero_le_two,
        Real.rpow_neg zero_le_two, inv_inv]
    rw [hpow, ← Real.sqrt_eq_rpow]
  have hdom_int : Integrable (fun x : ℝ ↦
      256 * a ^ 2 * Real.exp (-(1 + ε / |a|) / 8) * Real.exp ((1 / 4 : ℝ) * (1 * x ^ 2)))
      (gaussianReal 0 1) := hexp_int.const_mul _
  have hint_sq : Integrable (fun x : ℝ ↦ (a * (x ^ 2 - 1)) ^ 2) (gaussianReal 0 1) := by
    have heq : (fun x : ℝ ↦ (a * (x ^ 2 - 1)) ^ 2) =
        fun x ↦ a ^ 2 * x ^ 4 - 2 * a ^ 2 * x ^ 2 + a ^ 2 := by ext x; ring
    rw [heq]
    exact (((TauCeti.integrable_pow_gaussianReal 0 1 4).const_mul _).sub
      ((TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul _)).add (integrable_const _)
  have hs : MeasurableSet {x : ℝ | ε < |a * (x ^ 2 - 1)|} :=
    (isOpen_lt continuous_const (continuous_abs.comp (continuous_const.mul
      ((continuous_pow 2).sub continuous_const)))).measurableSet
  refine (integral_mono_ae hint_sq.integrableOn hdom_int.integrableOn ?_).trans
    ((setIntegral_le_integral hdom_int (.of_forall fun _ ↦ by positivity)).trans_eq ?_)
  · filter_upwards [ae_restrict_mem hs] with x (hx : ε < |a * (x ^ 2 - 1)|)
    rw [abs_mul] at hx
    have hx1 : 2 < |x ^ 2 - 1| :=
      lt_of_mul_lt_mul_left (by linarith : |a| * 2 < |a| * |x ^ 2 - 1|) ha_pos.le
    have hpos_sub : 0 < x ^ 2 - 1 := by
      by_contra hle
      rw [abs_of_nonpos (not_lt.mp hle)] at hx1
      linarith [sq_nonneg x]
    rw [abs_of_pos hpos_sub] at hx
    have hx_sq_gt : 1 + ε / |a| < x ^ 2 := by
      linarith [(div_lt_iff₀' ha_pos).mpr hx]
    have hsq_le : (x ^ 2 - 1) ^ 2 ≤ x ^ 4 := by
      have hx1' : 1 ≤ x ^ 2 := by linarith
      nlinarith [sq_nonneg x]
    have hexp_u : x ^ 4 ≤ 256 * Real.exp (x ^ 2 / 8) := by
      have h1 : x ^ 2 / 16 ≤ Real.exp (x ^ 2 / 16) := by
        linarith [Real.add_one_le_exp (x ^ 2 / 16)]
      have h2 := pow_le_pow_left₀ (by positivity) h1 2
      have hpow_exp : Real.exp (x ^ 2 / 16) ^ 2 = Real.exp (x ^ 2 / 8) := by
        rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
      rw [hpow_exp] at h2
      linarith
    have hexp_shift : Real.exp (x ^ 2 / 8) ≤
        Real.exp (-(1 + ε / |a|) / 8) * Real.exp ((1 / 4 : ℝ) * (1 * x ^ 2)) := by
      rw [← Real.exp_add]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      (a * (x ^ 2 - 1)) ^ 2 = a ^ 2 * (x ^ 2 - 1) ^ 2 := by ring
      _ ≤ a ^ 2 * x ^ 4 := mul_le_mul_of_nonneg_left hsq_le (sq_nonneg a)
      _ ≤ a ^ 2 * (256 * Real.exp (x ^ 2 / 8)) := mul_le_mul_of_nonneg_left hexp_u (sq_nonneg a)
      _ ≤ a ^ 2 * (256 * (Real.exp (-(1 + ε / |a|) / 8) *
            Real.exp ((1 / 4 : ℝ) * (1 * x ^ 2)))) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left hexp_shift (by norm_num)) (sq_nonneg a)
      _ = 256 * a ^ 2 * Real.exp (-(1 + ε / |a|) / 8) * Real.exp ((1 / 4 : ℝ) * (1 * x ^ 2)) := by
        ring
  · rw [integral_const_mul, hmgf]; ring

/-- Scaled weights `B n j / (√2 * ‖B n‖₂)` for the shifted weighted `χ²₁` triangular array. -/
@[expose] noncomputable def shiftedChiSqWeight (B : ∀ n, Fin n → ℝ) (n j : ℕ) : ℝ :=
  if h : j < n then B n ⟨j, h⟩ / (√2 * √(∑ k : Fin n, B n k ^ 2)) else 0

/-- Defining equation for `shiftedChiSqWeight`. -/
theorem shiftedChiSqWeight_def (B : ∀ n, Fin n → ℝ) (n j : ℕ) :
    shiftedChiSqWeight B n j =
      if h : j < n then B n ⟨j, h⟩ / (√2 * √(∑ k : Fin n, B n k ^ 2)) else 0 := rfl

/-- Shifted weighted `χ²₁` triangular array `ψ_{n,j}(x) = (B_{n,j} / (√2 ‖B_n‖)) (x_j² - 1)`. -/
@[expose] noncomputable def shiftedChiSqArray (B : ∀ n, Fin n → ℝ) (n j : ℕ) (x : Fin n → ℝ) :
    ℝ :=
  if h : j < n then shiftedChiSqWeight B n j * (x ⟨j, h⟩ ^ 2 - 1) else 0

/-- Defining equation for `shiftedChiSqArray`. -/
theorem shiftedChiSqArray_def (B : ∀ n, Fin n → ℝ) (n j : ℕ) (x : Fin n → ℝ) :
    shiftedChiSqArray B n j x =
      if h : j < n then shiftedChiSqWeight B n j * (x ⟨j, h⟩ ^ 2 - 1) else 0 := rfl

/-- On active coordinates `j < n`, `shiftedChiSqArray` simplifies cleanly. -/
theorem shiftedChiSqArray_of_lt (B : ∀ n, Fin n → ℝ) {n j : ℕ} (h : j < n) (x : Fin n → ℝ) :
    shiftedChiSqArray B n j x =
      (B n ⟨j, h⟩ / (√2 * √(∑ k : Fin n, B n k ^ 2))) * (x ⟨j, h⟩ ^ 2 - 1) := by
  simp [shiftedChiSqArray_def, shiftedChiSqWeight_def, h]

/-- The row sum `∑ j < n, shiftedChiSqArray B n j x` equals the `Fin n` sum. -/
theorem sum_shiftedChiSqArray_eq (B : ∀ n, Fin n → ℝ) (n : ℕ) (x : Fin n → ℝ) :
    ∑ j ∈ Finset.range n, shiftedChiSqArray B n j x =
      ∑ j : Fin n, (B n j / (√2 * √(∑ k : Fin n, B n k ^ 2))) * (x j ^ 2 - 1) := by
  rw [← Fin.sum_univ_eq_sum_range (fun j ↦ shiftedChiSqArray B n j x) n]
  exact Finset.sum_congr rfl fun j _ ↦ shiftedChiSqArray_of_lt B j.isLt x

/-- Every active entry of `shiftedChiSqArray` is measurable. -/
@[fun_prop]
theorem measurable_shiftedChiSqArray (B : ∀ n, Fin n → ℝ) (n j : ℕ) :
    Measurable (shiftedChiSqArray B n j) := by
  by_cases h : j < n
  · have hrew : shiftedChiSqArray B n j =
        fun x : Fin n → ℝ ↦ shiftedChiSqWeight B n j * (x ⟨j, h⟩ ^ 2 - 1) :=
      funext fun x ↦ by simp [shiftedChiSqArray_def, h]
    rw [hrew]
    exact measurable_const.mul
      (((measurable_pi_apply (⟨j, h⟩ : Fin n)).pow_const 2).sub measurable_const)
  · have hrew : shiftedChiSqArray B n j = fun _ ↦ (0 : ℝ) :=
      funext fun x ↦ by simp [shiftedChiSqArray_def, h]
    rw [hrew]
    exact measurable_const

/-- Row-wise mutual independence of `shiftedChiSqArray` under
`Measure.pi (fun _ ↦ gaussianReal 0 1)`. -/
theorem iIndepFun_shiftedChiSqArray (B : ∀ n, Fin n → ℝ) (n : ℕ) :
    iIndepFun ((Finset.range n).restrict (shiftedChiSqArray B n))
      (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  let e : ↥(Finset.range n) → Fin n := fun j ↦ ⟨j.1, Finset.mem_range.mp j.2⟩
  have he : Function.Injective e := fun _ _ h ↦ Subtype.ext (congrArg Fin.val h)
  have hcomp : (fun (k : Fin n) (x : Fin n → ℝ) ↦
        shiftedChiSqWeight B n k.1 * (x k ^ 2 - 1)) ∘ e =
      (Finset.range n).restrict (shiftedChiSqArray B n) := by
    funext j
    ext x
    have hj := Finset.mem_range.mp j.2
    simp only [Function.comp_apply, Finset.restrict_def, shiftedChiSqArray_def, hj, ↓reduceDIte]
    rfl
  exact hcomp ▸ (iIndepFun_pi (μ := fun _ : Fin n ↦ gaussianReal 0 1)
    (X := fun (k : Fin n) (y : ℝ) ↦ shiftedChiSqWeight B n k.1 * (y ^ 2 - 1))
    fun _ ↦ (measurable_const.mul
      ((measurable_id.pow_const 2).sub measurable_const)).aemeasurable).precomp
    (g := e) he

/-- Every entry of `shiftedChiSqArray` has mean `0` under
`Measure.pi (fun _ ↦ gaussianReal 0 1)`. -/
theorem integral_shiftedChiSqArray (B : ∀ n, Fin n → ℝ) (n j : ℕ) :
    ∫ x, shiftedChiSqArray B n j x ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = 0 := by
  by_cases h : j < n
  · have hrew : shiftedChiSqArray B n j =
        fun x : Fin n → ℝ ↦ shiftedChiSqWeight B n j * (x ⟨j, h⟩ ^ 2 - 1) := by
      ext x; simp [shiftedChiSqArray_def, h]
    rw [hrew, integral_const_mul, integral_comp_eval (f := fun y : ℝ ↦ y ^ 2 - 1)
      (μ := fun _ : Fin n ↦ gaussianReal 0 1) (i := ⟨j, h⟩) (by fun_prop),
      integral_sq_sub_one_gaussianReal, mul_zero]
  · simp [shiftedChiSqArray_def, h]

/-- Every entry of `shiftedChiSqArray` belongs to `L²` under
`Measure.pi (fun _ ↦ gaussianReal 0 1)`. -/
theorem memLp_shiftedChiSqArray (B : ∀ n, Fin n → ℝ) (n j : ℕ) :
    MemLp (shiftedChiSqArray B n j) 2 (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  by_cases h : j < n
  · have hrew : shiftedChiSqArray B n j =
        fun x : Fin n → ℝ ↦ shiftedChiSqWeight B n j * (x ⟨j, h⟩ ^ 2 - 1) := by
      ext x; simp [shiftedChiSqArray_def, h]
    rw [hrew]
    have h1d : MemLp (fun y : ℝ ↦ y ^ 2 - 1) 2 (gaussianReal 0 1) :=
      (memLp_two_iff_integrable_sq (by fun_prop)).mpr (by
        have heq : (fun y : ℝ ↦ (y ^ 2 - 1) ^ 2) = fun y ↦ y ^ 4 - 2 * y ^ 2 + 1 := by
          ext y; ring
        rw [heq]
        exact ((TauCeti.integrable_pow_gaussianReal 0 1 4).sub
          ((TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul 2)).add (integrable_const _))
    exact (h1d.comp_measurePreserving
      (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) ⟨j, h⟩)).const_mul _
  · have hrew : shiftedChiSqArray B n j = fun _ ↦ (0 : ℝ) := by
      ext x; simp [shiftedChiSqArray_def, h]
    rw [hrew]
    exact MemLp.zero

/-- Whenever `‖B n‖₂ > 0`, the row second-moment sum of `shiftedChiSqArray B` equals `1`. -/
theorem sum_integral_sq_shiftedChiSqArray_eq_one {B : ∀ n, Fin n → ℝ} {n : ℕ}
    (hB_pos : 0 < √(∑ k : Fin n, B n k ^ 2)) :
    ∑ j ∈ Finset.range n,
        ∫ x, shiftedChiSqArray B n j x ^ 2 ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
      1 := by
  have hB2_pos : 0 < ∑ k : Fin n, B n k ^ 2 := by
    by_contra hle
    have h0 : ∑ k : Fin n, B n k ^ 2 = 0 :=
      le_antisymm (not_lt.mp hle) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
    rw [h0, Real.sqrt_zero] at hB_pos
    exact lt_irrefl 0 hB_pos
  have hterm : ∀ j : ℕ, j < n →
      ∫ x, shiftedChiSqArray B n j x ^ 2 ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
        if h : j < n then B n ⟨j, h⟩ ^ 2 / ∑ k : Fin n, B n k ^ 2 else 0 := by
    intro j hjk
    have hrew : (fun x : Fin n → ℝ ↦ shiftedChiSqArray B n j x ^ 2) =
        fun x ↦ shiftedChiSqWeight B n j ^ 2 * (x ⟨j, hjk⟩ ^ 2 - 1) ^ 2 := by
      ext x; simp [shiftedChiSqArray_def, hjk, mul_pow]
    rw [hrew, integral_const_mul, integral_comp_eval (f := fun y : ℝ ↦ (y ^ 2 - 1) ^ 2)
      (μ := fun _ : Fin n ↦ gaussianReal 0 1) (i := ⟨j, hjk⟩) (by fun_prop),
      integral_sq_sub_one_sq_gaussianReal, shiftedChiSqWeight_def]
    simp only [hjk, ↓reduceDIte, div_pow, mul_pow, Real.sq_sqrt zero_le_two,
      Real.sq_sqrt hB2_pos.le]
    field_simp [hB2_pos.ne']
  rw [Finset.sum_congr rfl fun j hj ↦ hterm j (Finset.mem_range.mp hj),
    ← Fin.sum_univ_eq_sum_range (fun j ↦
      if h : j < n then B n ⟨j, h⟩ ^ 2 / ∑ k : Fin n, B n k ^ 2 else 0) n]
  simp only [Fin.isLt, ↓reduceDIte, Fin.eta, ← Finset.sum_div, div_self hB2_pos.ne']

/-- Verification of `ProbabilityTheory.IsLindebergArray` for the shifted weighted `χ²₁` array
under uniform upper bound `|B n k| ≤ M` and lower norm growth `c * √n ≤ ‖B n‖₂` (`c > 0`). -/
theorem isLindebergArray_shiftedChiSqArray {B : ∀ n, Fin n → ℝ} {M c : ℝ}
    (hc : 0 < c) (hB_bound : ∀ n (k : Fin n), |B n k| ≤ M)
    (hB_lower : ∀ᶠ (n : ℕ) in atTop, c * √(n : ℝ) ≤ √(∑ k : Fin n, B n k ^ 2)) :
    IsLindebergArray (shiftedChiSqArray B) id
      (fun n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) := by
  refine isLindebergArray_of_lyapunov (δ := 2) zero_lt_two
    (fun n j _ ↦ (measurable_shiftedChiSqArray B n j).aestronglyMeasurable)
    (fun n j hjk ↦ ?_) ?_
  · rw [id_eq] at hjk
    have heq : (fun x : Fin n → ℝ ↦ |shiftedChiSqArray B n j x| ^ ((2 : ℝ) + 2)) =
        fun x ↦ shiftedChiSqWeight B n j ^ 4 * (x ⟨j, hjk⟩ ^ 2 - 1) ^ 4 := by
      ext x
      rw [show (2 : ℝ) + 2 = (4 : ℕ) by norm_num, Real.rpow_natCast,
        show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul, shiftedChiSqArray_def]
      simp only [hjk, ↓reduceDIte, mul_pow]
    rw [heq]
    refine Integrable.const_mul ?_ _
    refine (measurePreserving_eval (fun _ : Fin n ↦ gaussianReal 0 1) ⟨j, hjk⟩).integrable_comp
      (g := fun y : ℝ ↦ (y ^ 2 - 1) ^ 4)
      ((((continuous_pow 2).sub continuous_const).pow 4).aestronglyMeasurable) |>.mpr ?_
    have hexp : (fun y : ℝ ↦ (y ^ 2 - 1) ^ 4) =
        fun y ↦ y ^ 8 - 4 * y ^ 6 + 6 * y ^ 4 - 4 * y ^ 2 + 1 := by ext y; ring
    rw [hexp]
    exact ((((TauCeti.integrable_pow_gaussianReal 0 1 8).sub
      ((TauCeti.integrable_pow_gaussianReal 0 1 6).const_mul 4)).add
      ((TauCeti.integrable_pow_gaussianReal 0 1 4).const_mul 6)).sub
      ((TauCeti.integrable_pow_gaussianReal 0 1 2).const_mul 4)).add (integrable_const 1)
  · have hdom : Tendsto (fun n : ℕ ↦ 15 * M ^ 2 / (c ^ 2 * (n : ℝ))) atTop (𝓝 0) := by
      have h1 : Tendsto (fun n : ℕ ↦ 15 * M ^ 2 / c ^ 2 * (n : ℝ)⁻¹) atTop (𝓝 0) := by
        rw [show (0 : ℝ) = 15 * M ^ 2 / c ^ 2 * 0 by ring]
        exact (tendsto_const_nhds (x := 15 * M ^ 2 / c ^ 2)).mul
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      exact h1.congr fun n ↦ by ring
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hdom
      (.of_forall fun _ ↦ Finset.sum_nonneg fun _ _ ↦
        integral_nonneg fun _ ↦ Real.rpow_nonneg (abs_nonneg _) _) ?_
    filter_upwards [hB_lower, eventually_gt_atTop 0] with n hBn hn_pos
    have hn_real : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hB2_ge : c ^ 2 * (n : ℝ) ≤ ∑ k : Fin n, B n k ^ 2 := by
      have hsq := pow_le_pow_left₀ (mul_pos hc (Real.sqrt_pos.mpr hn_real)).le hBn 2
      rw [mul_pow, Real.sq_sqrt hn_real.le, Real.sq_sqrt
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)] at hsq
      exact hsq
    have hB2_pos : 0 < ∑ k : Fin n, B n k ^ 2 := lt_of_lt_of_le (by positivity) hB2_ge
    have hterm : ∀ j : ℕ, j < n →
        ∫ x, |shiftedChiSqArray B n j x| ^ ((2 : ℝ) + 2)
          ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) =
          if h : j < n then 15 * B n ⟨j, h⟩ ^ 4 / (∑ k : Fin n, B n k ^ 2) ^ 2 else 0 := by
      intro j hjk
      have heq : (fun x : Fin n → ℝ ↦ |shiftedChiSqArray B n j x| ^ ((2 : ℝ) + 2)) =
          fun x ↦ shiftedChiSqWeight B n j ^ 4 * (x ⟨j, hjk⟩ ^ 2 - 1) ^ 4 := by
        ext x
        rw [show (2 : ℝ) + 2 = (4 : ℕ) by norm_num, Real.rpow_natCast,
          show (4 : ℕ) = 2 * 2 by rfl, pow_mul, sq_abs, ← pow_mul, shiftedChiSqArray_def]
        simp only [hjk, ↓reduceDIte, mul_pow]
      rw [heq, integral_const_mul, integral_comp_eval (f := fun y : ℝ ↦ (y ^ 2 - 1) ^ 4)
        (μ := fun _ : Fin n ↦ gaussianReal 0 1) (i := ⟨j, hjk⟩) (by fun_prop),
        integral_sq_sub_one_pow_four_gaussianReal, shiftedChiSqWeight_def]
      simp only [hjk, ↓reduceDIte, div_pow, mul_pow]
      have hs2 : (√2) ^ 4 = 4 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt zero_le_two]; norm_num
      have hsB : (√(∑ k : Fin n, B n k ^ 2)) ^ 4 = (∑ k : Fin n, B n k ^ 2) ^ 2 := by
        rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, Real.sq_sqrt hB2_pos.le]
      rw [hs2, hsB]
      ring
    rw [id_eq, Finset.sum_congr rfl fun j hj ↦ hterm j (Finset.mem_range.mp hj),
      ← Fin.sum_univ_eq_sum_range (fun j ↦
        if h : j < n then 15 * B n ⟨j, h⟩ ^ 4 / (∑ k : Fin n, B n k ^ 2) ^ 2 else 0) n]
    simp only [Fin.isLt, ↓reduceDIte, Fin.eta, ← Finset.sum_div, ← Finset.mul_sum]
    have h4_le : ∑ j : Fin n, B n j ^ 4 ≤ M ^ 2 * ∑ j : Fin n, B n j ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hsq_le : B n j ^ 2 ≤ M ^ 2 := by
        rw [← sq_abs (B n j)]
        exact pow_le_pow_left₀ (abs_nonneg _) (hB_bound n j) 2
      calc
        B n j ^ 4 = B n j ^ 2 * B n j ^ 2 := by ring
        _ ≤ M ^ 2 * B n j ^ 2 := mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    calc
      15 * (∑ j : Fin n, B n j ^ 4) / (∑ k : Fin n, B n k ^ 2) ^ 2 ≤
          15 * (M ^ 2 * ∑ j : Fin n, B n j ^ 2) / (∑ k : Fin n, B n k ^ 2) ^ 2 := by
        gcongr
      _ = 15 * M ^ 2 / (∑ k : Fin n, B n k ^ 2) := by
        field_simp [hB2_pos.ne']
      _ ≤ 15 * M ^ 2 / (c ^ 2 * (n : ℝ)) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hB2_ge

/-- **Shifted weighted `χ²₁` CLT (CDF form)**: under uniform bound `|B n k| ≤ M` and lower norm
growth `c * √n ≤ ‖B n‖₂` (`c > 0`), the standardized sum
`∑ j, (B n j / (√2 * ‖B n‖₂)) * (x j ^ 2 - 1)` converges in CDF to `gaussianReal 0 1`. -/
theorem tendsto_cdf_sum_shiftedChiSqArray {B : ∀ n, Fin n → ℝ} {M c : ℝ}
    (hc : 0 < c) (hB_bound : ∀ n (k : Fin n), |B n k| ≤ M)
    (hB_lower : ∀ᶠ (n : ℕ) in atTop, c * √(n : ℝ) ≤ √(∑ k : Fin n, B n k ^ 2)) (y : ℝ) :
    Tendsto (fun n ↦
      cdf ((Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).map
        (fun x ↦ ∑ j : Fin n, (B n j / (√2 * √(∑ k : Fin n, B n k ^ 2))) * (x j ^ 2 - 1))) y)
      atTop (𝓝 (cdf (gaussianReal 0 1) y)) := by
  have hlind := isLindebergArray_shiftedChiSqArray hc hB_bound hB_lower
  have hvar : ∀ᶠ n in atTop, ∑ j ∈ Finset.range (id n),
      ∫ x, shiftedChiSqArray B n j x ^ 2 ∂(Measure.pi fun _ : Fin n ↦ gaussianReal 0 1) = 1 := by
    filter_upwards [hB_lower, eventually_gt_atTop 0] with n hBn hn_pos
    exact sum_integral_sq_shiftedChiSqArray_eq_one
      (lt_of_lt_of_le (mul_pos hc (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn_pos))) hBn)
  have hcdf := tendsto_cdf_sum_of_isLindebergArray hlind
    (.of_forall fun n ↦ iIndepFun_shiftedChiSqArray B n)
    (.of_forall fun n j _ ↦ integral_shiftedChiSqArray B n j) hvar y
  dsimp only [id_eq] at hcdf
  refine hcdf.congr fun n ↦ ?_
  rw [funext (sum_shiftedChiSqArray_eq B n)]

/-- Symmetric-interval probability convergence for the shifted weighted `χ²₁` triangular array
with possibly varying threshold `r n → y` (`0 ≤ y`):
`(Measure.pi fun _ ↦ gaussianReal 0 1).real {x | |∑ j, ψ n j x| ≤ r n} → 1 - 2 Q(y)`. -/
theorem tendsto_measureReal_abs_le_shiftedChiSqArray_tendsto {B : ∀ n, Fin n → ℝ} {M c y : ℝ}
    {r : ℕ → ℝ} (hc : 0 < c) (hB_bound : ∀ n (k : Fin n), |B n k| ≤ M)
    (hB_lower : ∀ᶠ (n : ℕ) in atTop, c * √(n : ℝ) ≤ √(∑ k : Fin n, B n k ^ 2))
    (hy : 0 ≤ y) (hr : Tendsto r atTop (𝓝 y)) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
      {x : Fin n → ℝ | |∑ j : Fin n,
        (B n j / (√2 * √(∑ k : Fin n, B n k ^ 2))) * (x j ^ 2 - 1)| ≤ r n})
      atTop (𝓝 (1 - 2 * (gaussianReal 0 1).real (Set.Ioi y))) := by
  let P : ∀ n : ℕ, Measure (Fin n → ℝ) := fun n ↦ Measure.pi fun _ : Fin n ↦ gaussianReal 0 1
  let S : ∀ n : ℕ, (Fin n → ℝ) → ℝ := fun n x ↦
    ∑ j : Fin n, (B n j / (√2 * √(∑ k : Fin n, B n k ^ 2))) * (x j ^ 2 - 1)
  have hS_meas : ∀ n, Measurable (S n) := fun n ↦ Finset.measurable_sum Finset.univ fun j _ ↦
    measurable_const.mul (((measurable_pi_apply j).pow_const 2).sub measurable_const)
  have hcdf (z : ℝ) : Tendsto (fun n ↦ cdf ((P n).map (S n)) z) atTop
      (𝓝 (cdf (gaussianReal 0 1) z)) :=
    tendsto_cdf_sum_shiftedChiSqArray hc hB_bound hB_lower z
  have hlim_val : cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) (-y) =
      1 - 2 * (gaussianReal 0 1).real (Set.Ioi y) := by
    rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
      Measure.measureReal_Ioi_eq_one_sub_cdf]
    ring
  have hcont : Continuous (cdf (gaussianReal 0 1)) := by
    have : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    exact Measure.continuous_cdf_of_noAtoms (gaussianReal 0 1)
  rw [← hlim_val, Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨d₁, hd₁_pos, hd₁⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := y)) (ε / 4)
    (by positivity)
  obtain ⟨d₂, hd₂_pos, hd₂⟩ := Metric.continuousAt_iff.mp (hcont.continuousAt (x := -y)) (ε / 4)
    (by positivity)
  have hr_ball (δ : ℝ) (hδ : 0 < δ) : ∀ᶠ n in atTop, |r n - y| < δ := by
    filter_upwards [eventually_atTop.mpr (Metric.tendsto_atTop.mp hr δ hδ)] with n hn
    simpa [Real.dist_eq] using hn
  have hIoc (n : ℕ) {a b : ℝ} (hab : a ≤ b) :
      cdf ((P n).map (S n)) b - cdf ((P n).map (S n)) a =
        (P n).real (S n ⁻¹' Set.Ioc a b) := by
    rw [← Measure.measureReal_Ioc_eq_cdf_sub _ hab,
      map_measureReal_apply (hS_meas n) measurableSet_Ioc]
  rcases hy.eq_or_lt with rfl | hy_pos
  · let d : ℝ := min d₁ d₂ / 2
    have hd_pos : 0 < d := half_pos (lt_min hd₁_pos hd₂_pos)
    have hd1 : d < d₁ := (half_lt_self (lt_min hd₁_pos hd₂_pos)).trans_le (min_le_left _ _)
    have hd2 : d < d₂ := (half_lt_self (lt_min hd₁_pos hd₂_pos)).trans_le (min_le_right _ _)
    have hΦ_hi : cdf (gaussianReal 0 1) d - cdf (gaussianReal 0 1) (-d) < ε / 2 := by
      have h1 := hd₁ (show dist d 0 < d₁ by
        rw [Real.dist_eq, sub_zero, abs_of_pos hd_pos]; exact hd1)
      have h2 := hd₂ (show dist (-d) (-0) < d₂ by
        rw [neg_zero, Real.dist_eq, sub_zero, abs_neg, abs_of_pos hd_pos]; exact hd2)
      rw [Real.dist_eq] at h1 h2
      rw [neg_zero] at h2
      linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]
    have hdiff_tend : Tendsto (fun n ↦
        cdf ((P n).map (S n)) d - cdf ((P n).map (S n)) (-d)) atTop
        (𝓝 (cdf (gaussianReal 0 1) d - cdf (gaussianReal 0 1) (-d))) :=
      (hcdf d).sub (hcdf (-d))
    obtain ⟨N, hN⟩ := eventually_atTop.mp <| (hr_ball d hd_pos).and
      (eventually_atTop.mpr (Metric.tendsto_atTop.mp hdiff_tend (ε / 2) (half_pos hε)))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hrn, hcdf_n⟩ := hN n hn
    rw [Real.dist_eq] at hcdf_n ⊢
    have hsub : {x : Fin n → ℝ | |S n x| ≤ r n} ⊆ S n ⁻¹' Set.Ioc (-d) d := by
      intro x hx
      have h_abs : |S n x| < d := lt_of_le_of_lt hx (by linarith [(abs_lt.mp hrn).2])
      exact ⟨(abs_lt.mp h_abs).1, (abs_lt.mp h_abs).2.le⟩
    have hup : (P n).real {x : Fin n → ℝ | |S n x| ≤ r n} ≤
        cdf ((P n).map (S n)) d - cdf ((P n).map (S n)) (-d) := by
      rw [hIoc n (by linarith : -d ≤ d)]
      exact measureReal_mono hsub
    have hlo : 0 ≤ (P n).real {x : Fin n → ℝ | |S n x| ≤ r n} := ENNReal.toReal_nonneg
    rw [neg_zero, sub_self, sub_zero, abs_of_nonneg hlo]
    linarith [(abs_lt.mp hcdf_n).2]
  · let d : ℝ := min (min d₁ d₂) y / 2
    have hd_pos : 0 < d := half_pos (lt_min (lt_min hd₁_pos hd₂_pos) hy_pos)
    have hd_y : d < y := (half_lt_self (lt_min (lt_min hd₁_pos hd₂_pos) hy_pos)).trans_le
      (min_le_right _ _)
    have hd1 : d < d₁ := (half_lt_self (lt_min (lt_min hd₁_pos hd₂_pos) hy_pos)).trans_le
      ((min_le_left _ _).trans (min_le_left _ _))
    have hd2 : d < d₂ := (half_lt_self (lt_min (lt_min hd₁_pos hd₂_pos) hy_pos)).trans_le
      ((min_le_left _ _).trans (min_le_right _ _))
    have hΦ_hi : cdf (gaussianReal 0 1) (y + d) - cdf (gaussianReal 0 1) (-y - d) <
        cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) (-y) + ε / 2 := by
      have h1 := hd₁ (show dist (y + d) y < d₁ by
        rw [Real.dist_eq, add_sub_cancel_left, abs_of_pos hd_pos]; exact hd1)
      have h2 := hd₂ (show dist (-y - d) (-y) < d₂ by
        rw [Real.dist_eq, show -y - d - -y = -d by ring, abs_neg, abs_of_pos hd_pos]
        exact hd2)
      rw [Real.dist_eq] at h1 h2
      linarith [(abs_lt.mp h1).2, (abs_lt.mp h2).1]
    have hΦ_lo : cdf (gaussianReal 0 1) y - cdf (gaussianReal 0 1) (-y) - ε / 2 <
        cdf (gaussianReal 0 1) (y - d) - cdf (gaussianReal 0 1) (-y + d) := by
      have h1 := hd₁ (show dist (y - d) y < d₁ by
        rw [Real.dist_eq, sub_sub_cancel_left, abs_neg, abs_of_pos hd_pos]; exact hd1)
      have h2 := hd₂ (show dist (-y + d) (-y) < d₂ by
        rw [Real.dist_eq, show -y + d - -y = d by ring, abs_of_pos hd_pos]; exact hd2)
      rw [Real.dist_eq] at h1 h2
      linarith [(abs_lt.mp h1).1, (abs_lt.mp h2).2]
    have hdiff_hi := (hcdf (y + d)).sub (hcdf (-y - d))
    have hdiff_lo := (hcdf (y - d)).sub (hcdf (-y + d))
    obtain ⟨N, hN⟩ := eventually_atTop.mp <| (hr_ball d hd_pos).and
      ((eventually_atTop.mpr (Metric.tendsto_atTop.mp hdiff_hi (ε / 2) (half_pos hε))).and
       (eventually_atTop.mpr (Metric.tendsto_atTop.mp hdiff_lo (ε / 2) (half_pos hε))))
    refine ⟨N, fun n hn ↦ ?_⟩
    obtain ⟨hrn, hcdf_hi_n, hcdf_lo_n⟩ := hN n hn
    rw [Real.dist_eq] at hcdf_hi_n hcdf_lo_n ⊢
    have hsub_hi : {x : Fin n → ℝ | |S n x| ≤ r n} ⊆ S n ⁻¹' Set.Ioc (-y - d) (y + d) := by
      intro x hx
      have h_abs : |S n x| < y + d := lt_of_le_of_lt hx (by linarith [(abs_lt.mp hrn).2])
      exact ⟨by linarith [(abs_lt.mp h_abs).1], by linarith [(abs_lt.mp h_abs).2]⟩
    have hsub_lo : S n ⁻¹' Set.Ioc (-y + d) (y - d) ⊆ {x : Fin n → ℝ | |S n x| ≤ r n} := by
      intro x hx
      have h1 : -(r n) ≤ S n x := by linarith [hx.1, (abs_lt.mp hrn).1]
      have h2 : S n x ≤ r n := by linarith [hx.2, (abs_lt.mp hrn).1]
      exact abs_le.mpr ⟨h1, h2⟩
    have hup : (P n).real {x : Fin n → ℝ | |S n x| ≤ r n} ≤
        cdf ((P n).map (S n)) (y + d) - cdf ((P n).map (S n)) (-y - d) := by
      rw [hIoc n (by linarith : -y - d ≤ y + d)]
      exact measureReal_mono hsub_hi
    have hlo : cdf ((P n).map (S n)) (y - d) - cdf ((P n).map (S n)) (-y + d) ≤
        (P n).real {x : Fin n → ℝ | |S n x| ≤ r n} := by
      rw [hIoc n (by linarith : -y + d ≤ y - d)]
      exact measureReal_mono hsub_lo
    rw [abs_lt]
    exact ⟨by linarith [(abs_lt.mp hcdf_lo_n).1], by linarith [(abs_lt.mp hcdf_hi_n).2]⟩

/-- Symmetric-interval probability convergence for the shifted weighted `χ²₁` triangular array
at any fixed threshold `y ≥ 0`. -/
theorem tendsto_measureReal_abs_le_shiftedChiSqArray {B : ∀ n, Fin n → ℝ} {M c y : ℝ}
    (hc : 0 < c) (hB_bound : ∀ n (k : Fin n), |B n k| ≤ M)
    (hB_lower : ∀ᶠ (n : ℕ) in atTop, c * √(n : ℝ) ≤ √(∑ k : Fin n, B n k ^ 2)) (hy : 0 ≤ y) :
    Tendsto (fun n ↦ (Measure.pi fun _ : Fin n ↦ gaussianReal 0 1).real
      {x : Fin n → ℝ | |∑ j : Fin n,
        (B n j / (√2 * √(∑ k : Fin n, B n k ^ 2))) * (x j ^ 2 - 1)| ≤ y})
      atTop (𝓝 (1 - 2 * (gaussianReal 0 1).real (Set.Ioi y))) :=
  tendsto_measureReal_abs_le_shiftedChiSqArray_tendsto hc hB_bound hB_lower hy tendsto_const_nhds

end ShiftedChiSquaredArray

end Papers.arxiv_2501_12066
