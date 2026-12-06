module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zheng-Yan Guo, Ze-Chun Hu, Run-Yu Wang, "A
   note on the binomial distribution motivated by Chvátal's theorem and Tomasewski's theorem",
   arXiv:2503.15899, https://arxiv.org/abs/2503.15899v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_15899.Defs
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.CDF

import PaperLib.Probability.CentralLimitTheorem.BerryEsseen.Rate
import TauCeti.Probability.Distributions.Bernoulli.Basic
import TauCeti.Probability.Distributions.Gaussian.Cdf
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Analysis.SpecialFunctions.Stirling
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# Large-`n`, Large-`k` Regime (`n ≥ 40`, `k ≥ 10`) for `stdDevProb`

Formalizes Subsection 2.2 of *A note on the binomial distribution motivated by Chvátal's theorem
and Tomasewski's theorem* (`arXiv:2503.15899`), proving `f_n(1) ≤ f_n(k)` whenever `40 ≤ n`,
`10 ≤ k`, and `2 * k ≤ n`.

## Main declarations

* `Papers.arxiv_2503_15899.integral_id_bernoulli_binomialParam`,
  `Papers.arxiv_2503_15899.variance_id_bernoulli_binomialParam`,
  `Papers.arxiv_2503_15899.integral_abs_sub_cube_bernoulli_binomialParam`: mean, variance, and
  third absolute central moment of `Ber(1, 0, k / n)` (eq. `(2.3)`).
* `Papers.arxiv_2503_15899.lyapunov_ratio_le_sqrt_div`,
  `Papers.arxiv_2503_15899.sqrt_div_le_inv_sqrt`: Lyapunov ratio upper bounds `(n - k) / (n k)`
  and `1 / √k` for `2 * k ≤ n` (eqs. `(2.4)`–`(2.5)`).
* `Papers.arxiv_2503_15899.abs_stdDevProb_sub_gaussian_le`: Berry–Esseen concentration estimate
  `|f_n(k) - (Φ(1) - Φ(-1))| ≤ 54 / √k` via `Measure.infinitePi`.
* `Papers.arxiv_2503_15899.gt_stdDevProb_of_kolmogorov_shevtsova`: conditional consequence
  `0.38239958 < f_n(k)` under Shevtsova's constant `C₀ ≤ 0.4748` (eqs. `(2.6)`–`(2.8)`).
* `Papers.arxiv_2503_15899.stdDevProb_one_antitone`,
  `Papers.arxiv_2503_15899.stdDevProb_forty_one_lt`,
  `Papers.arxiv_2503_15899.zero_point_three_seven_lt_stdDevProb_forty_one`: monotonicity
  `f_n(1) ≤ f_{40}(1) < 0.373` and erratum counterexample `0.37 < f_{40}(1)`.
* `Papers.arxiv_2503_15899.zero_point_three_eight_lt_stdDevProb`: unconditional lower bound
  `0.38 < f_n(k)` for `40 ≤ n`, `10 ≤ k`, `2 * k ≤ n` via Stirling's sequence.
* `Papers.arxiv_2503_15899.stdDevProb_one_le_of_forty_le_of_ten_le`: main inequality
  `f_n(1) ≤ f_n(k)` for `40 ≤ n`, `10 ≤ k`, `2 * k ≤ n`.

## Source correspondence

Corresponds to `main.tex`, Subsection 2.2 (lines 126–192),
equations `(2.3)`–`(2.8)`.

## Formalization Notes

* Line 188 of `main.tex` (`arXiv:2503.15899v1`) reports
  `f_{40}(1) ≈ 0.36323244` (which is `(39 / 40) ^ 40`), whereas by Proposition 2.1 /
  `stdDevProb_one` the exact value is `f_{40}(1) = (39 / 40) ^ 39 ≈ 0.37254609 > 0.37`
  (`zero_point_three_seven_lt_stdDevProb_forty_one`); the inequality `f_{40}(1) < 0.373 < 0.38`
  still suffices for `stdDevProb_one_le_of_forty_le_of_ten_le`.
-/

public section

open MeasureTheory ProbabilityTheory Real Set Filter
open scoped Topology

namespace Papers.arxiv_2503_15899

/-! ### Bernoulli i.i.d. moments and Lyapunov ratio (eqs. `(2.3)`–`(2.5)`) -/

/-- Mean `k / n` of `Ber(1, 0, k / n)` for `1 ≤ k` and `2 * k ≤ n`. -/
theorem integral_id_bernoulli_binomialParam {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) :
    ∫ x : ℝ, x ∂Ber((1 : ℝ), 0, binomialParam n k (by omega)) = (k : ℝ) / (n : ℝ) := by
  rw [TauCeti.Probability.integral_id_bernoulliMeasure, binomialParam_val (by omega) (by omega)]

/-- Variance `k(n - k) / n^2` of `Ber(1, 0, k / n)` for `1 ≤ k` and `2 * k ≤ n`. -/
theorem variance_id_bernoulli_binomialParam {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) :
    Var[id; Ber((1 : ℝ), 0, binomialParam n k (by omega))] =
      (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) ^ 2 := by
  rw [TauCeti.Probability.variance_id_bernoulliMeasure, binomialParam_val (by omega) (by omega)]
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hn_ne]

/-- Third absolute central moment `k(n - k)(n^2 + 2k^2 - 2nk) / n^4` of `Ber(1, 0, k / n)`
(eq. `(2.3)`). -/
theorem integral_abs_sub_cube_bernoulli_binomialParam {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) :
    ∫ x : ℝ, |x - (k : ℝ) / (n : ℝ)| ^ 3 ∂Ber((1 : ℝ), 0, binomialParam n k (by omega)) =
      (k : ℝ) * ((n : ℝ) - (k : ℝ)) *
        ((n : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) * (k : ℝ)) / (n : ℝ) ^ 4 := by
  rw [integral_bernoulliMeasure, binomialParam_val (by omega) (by omega)]
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hkn_le : (k : ℝ) / (n : ℝ) ≤ 1 := (div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega))
  rw [smul_eq_mul, smul_eq_mul, abs_of_nonneg (sub_nonneg.mpr hkn_le),
    zero_sub, abs_neg, abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) / (n : ℝ))]
  field_simp [hn_pos.ne']; ring

/-- First Lyapunov ratio inequality in eqs. `(2.4)`–`(2.5)` when `2 * k ≤ n`. -/
theorem lyapunov_ratio_le_sqrt_div {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) :
    ((n : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) * (k : ℝ)) /
        ((n : ℝ) * √((n : ℝ) * (k : ℝ) * ((n : ℝ) - (k : ℝ)))) ≤
      √(((n : ℝ) - (k : ℝ)) / ((n : ℝ) * (k : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  have h2kn : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk2
  have hnum : (n : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) * (k : ℝ) ≤
      (n : ℝ) * ((n : ℝ) - (k : ℝ)) := by nlinarith
  calc
    ((n : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) * (k : ℝ)) /
        ((n : ℝ) * √((n : ℝ) * (k : ℝ) * ((n : ℝ) - (k : ℝ))))
      ≤ ((n : ℝ) * ((n : ℝ) - (k : ℝ))) /
          ((n : ℝ) * √((n : ℝ) * (k : ℝ) * ((n : ℝ) - (k : ℝ)))) :=
        div_le_div_of_nonneg_right hnum (by positivity)
    _ = ((n : ℝ) - (k : ℝ)) / √((n : ℝ) * (k : ℝ) * ((n : ℝ) - (k : ℝ))) :=
        mul_div_mul_left _ _ hn_pos.ne'
    _ = (√((n : ℝ) - (k : ℝ)) ^ 2) / (√((n : ℝ) * (k : ℝ)) * √((n : ℝ) - (k : ℝ))) := by
        rw [Real.sq_sqrt hnk_pos.le, Real.sqrt_mul (by positivity)]
    _ = √((n : ℝ) - (k : ℝ)) / √((n : ℝ) * (k : ℝ)) := by
        rw [sq, mul_div_mul_right _ _ (Real.sqrt_pos.mpr hnk_pos).ne']
    _ = √(((n : ℝ) - (k : ℝ)) / ((n : ℝ) * (k : ℝ))) := (Real.sqrt_div hnk_pos.le _).symm

/-- Second Lyapunov ratio inequality `√((n - k) / (n k)) ≤ 1 / √k` in eq. `(2.5)`. -/
theorem sqrt_div_le_inv_sqrt {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) :
    √(((n : ℝ) - (k : ℝ)) / ((n : ℝ) * (k : ℝ))) ≤ 1 / √(k : ℝ) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hle : ((n : ℝ) - (k : ℝ)) / ((n : ℝ) * (k : ℝ)) ≤ 1 / (k : ℝ) := by
    rw [div_le_div_iff₀ (by positivity) hk_pos]; nlinarith
  calc
    √(((n : ℝ) - (k : ℝ)) / ((n : ℝ) * (k : ℝ))) ≤ √(1 / (k : ℝ)) := Real.sqrt_le_sqrt hle
    _ = 1 / √(k : ℝ) := by rw [Real.sqrt_div zero_le_one, Real.sqrt_one]

/-! ### Berry–Esseen Kolmogorov concentration bound (eqs. `(2.4)`–`(2.8)`) -/

private lemma abs_stdDevProb_sub_gaussian_le_two_mul {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n)
    {B : ℝ}
    (hbound : ∀ x : ℝ,
      |(binomialRVMeasure n k (by omega)).real
          {j : ℕ | ((j : ℝ) - (k : ℝ)) / √(binomialVariance n k) ≤ x} -
        cdf (gaussianReal 0 1) x| ≤ B) :
    |stdDevProb n k (by omega) - (cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (-1))| ≤
      2 * B := by
  have hsd_pos : 0 < √(binomialVariance n k) :=
    Real.sqrt_pos.mpr (binomialVariance_pos hk1 (by omega))
  let Z : ℕ → ℝ := fun j ↦ ((j : ℝ) - (k : ℝ)) / √(binomialVariance n k)
  have hiff : ∀ j : ℕ, |(j : ℝ) - (k : ℝ)| ≤ √(binomialVariance n k) ↔ -1 ≤ Z j ∧ Z j ≤ 1 := by
    intro j; dsimp [Z]; rw [abs_le, div_le_one hsd_pos, le_div_iff₀ hsd_pos, neg_one_mul]
  have hdecomp :
      stdDevProb n k (by omega) =
        (binomialRVMeasure n k (by omega)).real {j : ℕ | Z j ≤ 1} -
          (binomialRVMeasure n k (by omega)).real {j : ℕ | Z j < -1} := by
    rw [stdDevProb_def, show {j : ℕ | |(j : ℝ) - (k : ℝ)| ≤ √(binomialVariance n k)} =
        {j : ℕ | Z j ≤ 1} \ {j : ℕ | Z j < -1} by
      ext j; simp only [Set.mem_ofPred_eq, Set.mem_sdiff, hiff j, not_lt]; tauto]
    exact measureReal_sdiff (fun j hj ↦ by simp only [Set.mem_ofPred_eq] at hj ⊢; linarith)
      MeasurableSet.of_discrete
  let y : ℕ → ℝ := fun m ↦ -1 - ((m + 1 : ℝ))⁻¹
  have hy_tendsto : Tendsto y atTop (𝓝 (-1)) := by
    have h0 : Tendsto (fun m : ℕ ↦ ((m + 1 : ℝ))⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [y] using tendsto_const_nhds.sub h0
  let s : ℕ → Set ℕ := fun m ↦ {j : ℕ | Z j ≤ y m}
  have hs_mono : Monotone s := fun a b hab j hj ↦ by
    simp only [s, y, Set.mem_ofPred_eq] at hj ⊢
    have hinv : ((b + 1 : ℝ))⁻¹ ≤ ((a + 1 : ℝ))⁻¹ :=
      inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hab 1)
    linarith
  have hs_union : (⋃ m : ℕ, s m) = {j : ℕ | Z j < -1} := by
    ext j; simp only [s, y, Set.mem_iUnion, Set.mem_ofPred_eq]
    refine ⟨fun ⟨m, hm⟩ ↦ ?_, fun hj ↦ ?_⟩
    · have : (0 : ℝ) < ((m + 1 : ℝ))⁻¹ := by positivity
      linarith
    · obtain ⟨m, hm⟩ := exists_nat_one_div_lt (sub_pos.mpr hj)
      have h1 : ((m + 1 : ℝ))⁻¹ < -1 - Z j := by simpa [one_div] using hm
      exact ⟨m, by linarith⟩
  have hmeas_lim :
      Tendsto (fun m : ℕ ↦ (binomialRVMeasure n k (by omega)).real (s m)) atTop
        (𝓝 ((binomialRVMeasure n k (by omega)).real {j : ℕ | Z j < -1})) := by
    rw [← hs_union, Measure.real_def]
    exact (ENNReal.tendsto_toReal (measure_ne_top _ _)).comp (tendsto_measure_iUnion_atTop hs_mono)
  have hcdf_lim :
      Tendsto (fun m : ℕ ↦ cdf (gaussianReal 0 1) (y m)) atTop
        (𝓝 (cdf (gaussianReal 0 1) (-1))) :=
    (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero (-1)).continuousAt.tendsto.comp
      hy_tendsto
  have hleft :
      |(binomialRVMeasure n k (by omega)).real {j : ℕ | Z j < -1} -
        cdf (gaussianReal 0 1) (-1)| ≤ B :=
    le_of_tendsto' ((hmeas_lim.sub hcdf_lim).abs) fun m ↦ hbound (y m)
  have hright :
      |(binomialRVMeasure n k (by omega)).real {j : ℕ | Z j ≤ 1} -
        cdf (gaussianReal 0 1) 1| ≤ B := hbound 1
  rw [hdecomp]
  have heq :
      (binomialRVMeasure n k (by omega)).real {j : ℕ | Z j ≤ 1} -
          (binomialRVMeasure n k (by omega)).real {j : ℕ | Z j < -1} -
          (cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (-1)) =
        ((binomialRVMeasure n k (by omega)).real {j : ℕ | Z j ≤ 1} - cdf (gaussianReal 0 1) 1) -
          ((binomialRVMeasure n k (by omega)).real {j : ℕ | Z j < -1} -
            cdf (gaussianReal 0 1) (-1)) := by ring
  rw [heq]
  linarith [abs_sub
    ((binomialRVMeasure n k (by omega)).real {j : ℕ | Z j ≤ 1} - cdf (gaussianReal 0 1) 1)
    ((binomialRVMeasure n k (by omega)).real {j : ℕ | Z j < -1} - cdf (gaussianReal 0 1) (-1))]

private lemma kolmogorov_binomial_le_berryEsseen {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) (x : ℝ) :
    |(binomialRVMeasure n k (by omega)).real
        {j : ℕ | ((j : ℝ) - (k : ℝ)) / √(binomialVariance n k) ≤ x} -
      cdf (gaussianReal 0 1) x| ≤
      27 * (((n : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) * (k : ℝ)) /
        ((n : ℝ) * √((n : ℝ) * (k : ℝ) * ((n : ℝ) - (k : ℝ))))) := by
  let p : unitInterval := binomialParam n k (by omega)
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ Ber((1 : ℝ), 0, p))
  let Pnat : Measure (ℕ → ℕ) := Measure.infinitePi (fun _ : ℕ ↦ Ber((1 : ℕ), 0, p))
  let X : ℕ → (ℕ → ℝ) → ℝ := fun j ω ↦ ω j
  have hX0_law : HasLaw (X 0) Ber((1 : ℝ), 0, p) P :=
    ⟨by fun_prop, Measure.infinitePi_map_eval (fun _ : ℕ ↦ Ber((1 : ℝ), 0, p)) 0⟩
  have hind : iIndepFun X P := iIndepFun_infinitePi (fun _ ↦ measurable_id)
  have hident : ∀ j : ℕ, IdentDistrib (X j) (X 0) P P := fun j ↦
    ⟨by fun_prop, by fun_prop,
      (Measure.infinitePi_map_eval (fun _ : ℕ ↦ Ber((1 : ℝ), 0, p)) j).trans
        (Measure.infinitePi_map_eval (fun _ : ℕ ↦ Ber((1 : ℝ), 0, p)) 0).symm⟩
  have hint3 : Integrable (fun ω ↦ |X 0 ω| ^ 3) P :=
    hX0_law.integrable_comp (f := fun z : ℝ ↦ |z| ^ 3) (integrable_bernoulliMeasure _ _ _ _)
  have hmean0 : P[X 0] = (k : ℝ) / (n : ℝ) :=
    hX0_law.integral_eq.trans (integral_id_bernoulli_binomialParam hk1 hk2)
  have hvar0 : Var[X 0; P] = (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) ^ 2 :=
    hX0_law.variance_eq.trans (variance_id_bernoulli_binomialParam hk1 hk2)
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  have hpt :
      |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
          ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} - cdf (gaussianReal 0 1) x| ≤
        27 * (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(n : ℝ)) := by
    refine (le_csSup (s := Set.range fun y : ℝ ↦
        |P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
            ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ y} - cdf (gaussianReal 0 1) y|)
      ⟨2, ?_⟩ ⟨x, rfl⟩).trans
      (sSup_abs_measureReal_iid_sum_sub_cdf_gaussianReal_le
        hind hident hint3 (by rw [hvar0]; positivity) (by omega : 1 ≤ n))
    rintro _ ⟨y, rfl⟩
    have h1 :
        P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
          ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ y} ≤ 1 := by
      rw [Measure.real_def]; exact ENNReal.toReal_mono ENNReal.one_ne_top prob_le_one
    have h2 :
        0 ≤ P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ *
          ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ y} := measureReal_nonneg
    have h3 : cdf (gaussianReal 0 1) y ≤ 1 := cdf_le_one _ _
    have h4 : 0 ≤ cdf (gaussianReal 0 1) y := cdf_nonneg _ _
    rw [abs_le]; constructor <;> linarith
  have hP_map : Pnat.map (fun (ω : ℕ → ℕ) (j : ℕ) ↦ (ω j : ℝ)) = P := by
    rw [Measure.infinitePi_map_pi _ (fun _ ↦ measurable_from_top)]
    congr 1; funext j
    exact (TauCeti.Probability.hasLaw_natCast_bernoulliMeasure p).map_eq
  have hind_fin : iIndepFun (fun (i : Fin n) (ω : ℕ → ℕ) ↦ ω i.val) Pnat :=
    (iIndepFun_infinitePi (X := fun _ (m : ℕ) ↦ m) (fun _ ↦ measurable_id)).precomp
      Fin.val_injective
  have hsum_law :
      HasLaw (fun ω : ℕ → ℕ ↦ ∑ j ∈ Finset.range n, ω j)
        (binomialRVMeasure n k (by omega)) Pnat := by
    have hl := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind_fin
      (fun i ↦ ⟨(measurable_pi_apply i.val).aemeasurable,
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ Ber((1 : ℕ), 0, p)) i.val⟩)
    simpa only [Fintype.card_fin, Fin.sum_univ_eq_sum_range, binomialRVMeasure_def] using hl
  have hscale : √Var[X 0; P] * √(n : ℝ) = √(binomialVariance n k) := by
    rw [hvar0, binomialVariance_def, Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le,
      Real.sqrt_div (by positivity), div_mul_eq_mul_div,
      div_eq_div_iff hn_pos.ne' (Real.sqrt_pos.mpr hn_pos).ne',
      mul_assoc, ← Real.sqrt_mul hn_pos.le, Real.sqrt_mul_self hn_pos.le]
  have hprob_eq :
      P.real {ω | (√Var[X 0; P] * √(n : ℝ))⁻¹ * ∑ j ∈ Finset.range n, (X j ω - P[X 0]) ≤ x} =
        (binomialRVMeasure n k (by omega)).real
          {j : ℕ | ((j : ℝ) - (k : ℝ)) / √(binomialVariance n k) ≤ x} := by
    rw [hscale, hmean0, ← hP_map]
    have hmeas_set :
        MeasurableSet {ω : ℕ → ℝ | (√(binomialVariance n k))⁻¹ *
          ∑ j ∈ Finset.range n, (X j ω - (k : ℝ) / (n : ℝ)) ≤ x} :=
      measurableSet_le (by fun_prop) measurable_const
    rw [Measure.real_def, Measure.map_apply (by fun_prop) hmeas_set, ← hsum_law.map_eq,
      Measure.real_def, Measure.map_apply (by fun_prop) MeasurableSet.of_discrete]
    congr 2; ext ω
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, X, Finset.sum_sub_distrib,
      Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Nat.cast_sum]
    rw [mul_div_cancel₀ _ hn_pos.ne', inv_mul_eq_div]
  have hrhs_eq :
      27 * (∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P) / ((√Var[X 0; P]) ^ 3 * √(n : ℝ)) =
        27 * (((n : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) * (k : ℝ)) /
          ((n : ℝ) * √((n : ℝ) * (k : ℝ) * ((n : ℝ) - (k : ℝ))))) := by
    have hcube :
        ∫ ω, |X 0 ω - P[X 0]| ^ 3 ∂P =
          (k : ℝ) * ((n : ℝ) - (k : ℝ)) *
            ((n : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) * (k : ℝ)) / (n : ℝ) ^ 4 := by
      rw [hmean0]
      change P[(fun z : ℝ ↦ |z - (k : ℝ) / (n : ℝ)| ^ 3) ∘ X 0] = _
      rw [hX0_law.integral_comp (by fun_prop)]
      exact integral_abs_sub_cube_bernoulli_binomialParam hk1 hk2
    rw [hcube, hvar0, Real.sqrt_div (by positivity), Real.sqrt_sq hn_pos.le, div_pow,
      show (√((k : ℝ) * ((n : ℝ) - (k : ℝ)))) ^ 3 =
        (k : ℝ) * ((n : ℝ) - (k : ℝ)) * √((k : ℝ) * ((n : ℝ) - (k : ℝ))) by
        calc (√((k : ℝ) * ((n : ℝ) - (k : ℝ)))) ^ 3
            = (√((k : ℝ) * ((n : ℝ) - (k : ℝ)))) ^ 2 * √((k : ℝ) * ((n : ℝ) - (k : ℝ))) := by ring
          _ = (k : ℝ) * ((n : ℝ) - (k : ℝ)) * √((k : ℝ) * ((n : ℝ) - (k : ℝ))) := by
              rw [Real.sq_sqrt (by positivity)]]
    have hsq_prod :
        √((k : ℝ) * ((n : ℝ) - (k : ℝ))) * √(n : ℝ) =
          √((k : ℝ) * (n : ℝ) * ((n : ℝ) - (k : ℝ))) := by
      rw [← Real.sqrt_mul (by positivity)]; ring_nf
    have h1 : √((k : ℝ) * ((n : ℝ) - (k : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have h2 : √((n : ℝ) * (k : ℝ) * ((n : ℝ) - (k : ℝ))) ≠ 0 :=
      (Real.sqrt_pos.mpr (by positivity)).ne'
    field_simp [hn_pos.ne', hk_pos.ne', hnk_pos.ne', h1, h2]
    calc
      ((n : ℝ) ^ 2 + (k : ℝ) ^ 2 * 2 - (k : ℝ) * (n : ℝ) * 2) *
          √((k : ℝ) * (n : ℝ) * ((n : ℝ) - (k : ℝ)))
        = ((n : ℝ) ^ 2 + (k : ℝ) ^ 2 * 2 - (k : ℝ) * (n : ℝ) * 2) *
            (√((k : ℝ) * ((n : ℝ) - (k : ℝ))) * √(n : ℝ)) := by rw [hsq_prod]
      _ = ((n : ℝ) ^ 2 + (k : ℝ) ^ 2 * 2 - (k : ℝ) * (n : ℝ) * 2) *
            √((k : ℝ) * ((n : ℝ) - (k : ℝ))) * √(n : ℝ) := by ring
  rw [← hprob_eq, ← hrhs_eq]
  exact hpt

/-- Berry–Esseen Kolmogorov rate bound for `stdDevProb n k` (eqs. `(2.4)`–`(2.5)`). -/
theorem abs_stdDevProb_sub_gaussian_le {n k : ℕ} (hk1 : 1 ≤ k) (hk2 : 2 * k ≤ n) :
    |stdDevProb n k (by omega) - (cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (-1))| ≤
      54 / √(k : ℝ) := by
  have h1 :=
    abs_stdDevProb_sub_gaussian_le_two_mul hk1 hk2 (kolmogorov_binomial_le_berryEsseen hk1 hk2)
  have h2 := (lyapunov_ratio_le_sqrt_div hk1 hk2).trans (sqrt_div_le_inv_sqrt hk1 hk2)
  calc
    |stdDevProb n k (by omega) - (cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (-1))|
      ≤ 2 * (27 * (((n : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) * (k : ℝ)) /
          ((n : ℝ) * √((n : ℝ) * (k : ℝ) * ((n : ℝ) - (k : ℝ)))))) := h1
    _ ≤ 2 * (27 * (1 / √(k : ℝ))) := by gcongr
    _ = 54 / √(k : ℝ) := by ring

private noncomputable def altExpSum (m : ℕ) (x : ℝ) : ℝ :=
  ∑ j ∈ Finset.range m, (-x) ^ j / (j.factorial : ℝ)

private lemma hasDerivAt_altExpSum (m : ℕ) (x : ℝ) :
    HasDerivAt (altExpSum (m + 1)) (-altExpSum m x) x := by
  induction m with
  | zero =>
    have h1 : altExpSum 1 = fun _ ↦ (1 : ℝ) := by ext y; simp [altExpSum]
    have h0 : -altExpSum 0 x = 0 := by simp [altExpSum]
    rw [h1, h0]
    exact hasDerivAt_const x 1
  | succ k ih =>
    have hrew :
        altExpSum (k + 2) = fun y ↦
          altExpSum (k + 1) y + (-y) ^ (k + 1) / ((k + 1).factorial : ℝ) := by
      ext y; simp [altExpSum, Finset.sum_range_succ]
    rw [hrew]
    have hterm :
        HasDerivAt (fun y : ℝ ↦ (-y) ^ (k + 1) / ((k + 1).factorial : ℝ))
          (-((-x) ^ k / (k.factorial : ℝ))) x := by
      convert (((hasDerivAt_neg x).pow (k + 1)).div_const (((k + 1).factorial : ℝ))) using 1
      rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, Nat.add_sub_cancel]
      have hfac_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
      have hk1_ne : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hfac_ne, hk1_ne]
    convert ih.add hterm using 1
    simp [altExpSum, Finset.sum_range_succ]; ring

private lemma altExpSum_bounds (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    altExpSum (2 * k) u ≤ Real.exp (-u) ∧ Real.exp (-u) ≤ altExpSum (2 * k + 1) u := by
  induction k generalizing u with
  | zero =>
    simp only [Nat.mul_zero, zero_add, altExpSum, Finset.range_zero, Finset.sum_empty,
      Finset.range_one, Finset.sum_singleton, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    refine ⟨(Real.exp_pos _).le, ?_⟩
    rw [Real.exp_neg]
    simpa using inv_anti₀ zero_lt_one (Real.one_le_exp hu)
  | succ k ih =>
    have hexp : ∀ v : ℝ, (∫ t in (0 : ℝ)..v, Real.exp (-t)) = 1 - Real.exp (-v) := fun v ↦ by
      have hd : ∀ t ∈ Set.uIcc (0 : ℝ) v,
          HasDerivAt (fun x : ℝ ↦ -Real.exp (-x)) (Real.exp (-t)) t := fun t _ ↦ by
        simpa [Pi.neg_def] using (hasDerivAt_neg t).exp.neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x)).intervalIntegrable 0 v)]
      simp; ring
    have hstep_le : ∀ {m : ℕ} {v : ℝ}, 0 ≤ v →
        (∀ t ∈ Set.Icc (0 : ℝ) v, Real.exp (-t) ≤ altExpSum m t) →
          altExpSum (m + 1) v ≤ Real.exp (-v) := by
      intro m v hv hle
      have hc_alt : Continuous (altExpSum m) := by unfold altExpSum; fun_prop
      have hint := intervalIntegral.integral_mono_on (μ := volume) hv
        ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x)).intervalIntegrable 0 v)
        (hc_alt.intervalIntegrable 0 v) hle
      have hd_alt : ∀ t ∈ Set.uIcc (0 : ℝ) v,
          HasDerivAt (fun x : ℝ ↦ -altExpSum (m + 1) x) (altExpSum m t) t := fun t _ ↦ by
        simpa [Pi.neg_def] using (hasDerivAt_altExpSum m t).neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_alt (hc_alt.intervalIntegrable 0 v),
        hexp v] at hint
      have h0 : altExpSum (m + 1) 0 = 1 := by simp [altExpSum, Finset.sum_range_succ']
      linarith
    have hstep_ge : ∀ {m : ℕ} {v : ℝ}, 0 ≤ v →
        (∀ t ∈ Set.Icc (0 : ℝ) v, altExpSum m t ≤ Real.exp (-t)) →
          Real.exp (-v) ≤ altExpSum (m + 1) v := by
      intro m v hv hle
      have hc_alt : Continuous (altExpSum m) := by unfold altExpSum; fun_prop
      have hint := intervalIntegral.integral_mono_on (μ := volume) hv
        (hc_alt.intervalIntegrable 0 v)
        ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-x)).intervalIntegrable 0 v) hle
      have hd_alt : ∀ t ∈ Set.uIcc (0 : ℝ) v,
          HasDerivAt (fun x : ℝ ↦ -altExpSum (m + 1) x) (altExpSum m t) t := fun t _ ↦ by
        simpa [Pi.neg_def] using (hasDerivAt_altExpSum m t).neg
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd_alt (hc_alt.intervalIntegrable 0 v),
        hexp v] at hint
      have h0 : altExpSum (m + 1) 0 = 1 := by simp [altExpSum, Finset.sum_range_succ']
      linarith
    have heven : ∀ {v : ℝ}, 0 ≤ v → altExpSum (2 * (k + 1)) v ≤ Real.exp (-v) := fun hv ↦ by
      rw [show 2 * (k + 1) = (2 * k + 1) + 1 by ring]
      exact hstep_le hv fun t ht ↦ (ih ht.1).2
    exact ⟨heven hu, hstep_ge hu fun t ht ↦ heven ht.1⟩

private lemma poly7_le_exp_neg {u : ℝ} (hu : 0 ≤ u) :
    1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - u ^ 5 / 120 + u ^ 6 / 720 - u ^ 7 / 5040 ≤
      Real.exp (-u) := by
  have h := (altExpSum_bounds 4 hu).1
  simp only [altExpSum, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty,
    Nat.factorial] at h
  norm_num at h; linarith

private lemma gaussian_unit_interval_gt :
    (0.68268948 : ℝ) < cdf (gaussianReal 0 1) 1 - cdf (gaussianReal 0 1) (-1) := by
  rw [TauCeti.Probability.cdf_gaussianReal_zero_one_neg,
    TauCeti.Probability.cdf_gaussianReal_zero_one, TauCeti.Real.erf_def]
  have hint :
      (∫ t in (0 : ℝ)..(1 / √2),
        (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120 +
          t ^ 12 / 720 - t ^ 14 / 5040)) ≤
      ∫ t in (0 : ℝ)..(1 / √2), Real.exp (-t ^ 2) := by
    refine intervalIntegral.integral_mono_on (by positivity)
      ((by fun_prop : Continuous fun t : ℝ ↦
        1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120 +
          t ^ 12 / 720 - t ^ 14 / 5040).intervalIntegrable 0 (1 / √2))
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable 0 (1 / √2))
      fun t _ ↦ ?_
    have h := poly7_le_exp_neg (sq_nonneg t)
    linarith [show (t ^ 2) ^ 2 = t ^ 4 by ring, show (t ^ 2) ^ 3 = t ^ 6 by ring,
      show (t ^ 2) ^ 4 = t ^ 8 by ring, show (t ^ 2) ^ 5 = t ^ 10 by ring,
      show (t ^ 2) ^ 6 = t ^ 12 by ring, show (t ^ 2) ^ 7 = t ^ 14 by ring]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) (1 / √2),
      HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 3 + x ^ 5 / 10 - x ^ 7 / 42 + x ^ 9 / 216 -
        x ^ 11 / 1320 + x ^ 13 / 9360 - x ^ 15 / 75600)
        (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120 +
          t ^ 12 / 720 - t ^ 14 / 5040) t := by
    intro t _
    convert (((((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
      ((hasDerivAt_pow 5 t).div_const 10)).sub ((hasDerivAt_pow 7 t).div_const 42)).add
      ((hasDerivAt_pow 9 t).div_const 216)).sub ((hasDerivAt_pow 11 t).div_const 1320)).add
      ((hasDerivAt_pow 13 t).div_const 9360)).sub ((hasDerivAt_pow 15 t).div_const 75600) using 1
    · ext x; simp
    · norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦
      1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120 +
        t ^ 12 / 720 - t ^ 14 / 5040).intervalIntegrable 0 (1 / √2))] at hint
  have hsq2 : (1 / √2 : ℝ) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, Real.sq_sqrt zero_le_two]
  have hval :
      (1 / √2 : ℝ) - (1 / √2) ^ 3 / 3 + (1 / √2) ^ 5 / 10 - (1 / √2) ^ 7 / 42 +
        (1 / √2) ^ 9 / 216 - (1 / √2) ^ 11 / 1320 + (1 / √2) ^ 13 / 9360 -
        (1 / √2) ^ 15 / 75600 -
        (0 - 0 ^ 3 / 3 + 0 ^ 5 / 10 - 0 ^ 7 / 42 + 0 ^ 9 / 216 - 0 ^ 11 / 1320 +
          0 ^ 13 / 9360 - 0 ^ 15 / 75600) =
        (1 / √2 : ℝ) * (394665989 / 461260800) := by
    calc
      (1 / √2 : ℝ) - (1 / √2) ^ 3 / 3 + (1 / √2) ^ 5 / 10 - (1 / √2) ^ 7 / 42 +
          (1 / √2) ^ 9 / 216 - (1 / √2) ^ 11 / 1320 + (1 / √2) ^ 13 / 9360 -
          (1 / √2) ^ 15 / 75600 -
          (0 - 0 ^ 3 / 3 + 0 ^ 5 / 10 - 0 ^ 7 / 42 + 0 ^ 9 / 216 - 0 ^ 11 / 1320 +
            0 ^ 13 / 9360 - 0 ^ 15 / 75600)
        = (1 / √2 : ℝ) * (1 - ((1 / √2) ^ 2) / 3 + ((1 / √2) ^ 2) ^ 2 / 10 -
            ((1 / √2) ^ 2) ^ 3 / 42 + ((1 / √2) ^ 2) ^ 4 / 216 - ((1 / √2) ^ 2) ^ 5 / 1320 +
            ((1 / √2) ^ 2) ^ 6 / 9360 - ((1 / √2) ^ 2) ^ 7 / 75600) := by ring
      _ = (1 / √2 : ℝ) * (394665989 / 461260800) := by rw [hsq2]; norm_num
  rw [hval] at hint
  have hprod :
      (2 / √Real.pi) * ((1 / √2 : ℝ) * (394665989 / 461260800)) =
        √(2 / Real.pi) * (394665989 / 461260800) := by
    rw [Real.sqrt_div zero_le_two]
    have h2 : (2 : ℝ) = √2 * √2 := (Real.mul_self_sqrt zero_le_two).symm
    have hsq2_ne : √2 ≠ 0 := by positivity
    have hsqpi_ne : √Real.pi ≠ 0 := by positivity
    calc
      (2 / √Real.pi) * ((1 / √2) * (394665989 / 461260800))
        = ((√2 * √2) / √Real.pi) * ((1 / √2) * (394665989 / 461260800)) := by
            nth_rewrite 1 [h2]; rfl
      _ = (√2 / √Real.pi) * (394665989 / 461260800) := by field_simp [hsq2_ne, hsqpi_ne]
  have hsq_lt : (0.68268948 / (394665989 / 461260800 : ℝ)) ^ 2 < 2 / Real.pi := by
    have h1 : (0.68268948 / (394665989 / 461260800 : ℝ)) ^ 2 < 2 / 3.14159265358979323847 := by
      norm_num
    have h2 : (2 : ℝ) / 3.14159265358979323847 < 2 / Real.pi :=
      div_lt_div_of_pos_left zero_lt_two Real.pi_pos Real.pi_lt_d20
    linarith
  have hrt_lt : 0.68268948 / (394665989 / 461260800 : ℝ) < √(2 / Real.pi) :=
    (Real.lt_sqrt (by norm_num)).mpr hsq_lt
  have hmul : (0.68268948 : ℝ) < √(2 / Real.pi) * (394665989 / 461260800) := by
    have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 394665989 / 461260800)).mp hrt_lt; linarith
  have hfinal :
      √(2 / Real.pi) * (394665989 / 461260800) ≤
        2 / √Real.pi * ∫ t in (0 : ℝ)..(1 / √2), Real.exp (-t ^ 2) := by
    rw [← hprod]; exact mul_le_mul_of_nonneg_left hint (by positivity)
  linarith

/-- Conditional Berry–Esseen consequence under Shevtsova's constant `C₀ ≤ 0.4748`
(eqs. `(2.6)`–`(2.8)`): `0.38239958 < f_n(k)` for `40 ≤ n`, `10 ≤ k`, `2 * k ≤ n`. -/
theorem gt_stdDevProb_of_kolmogorov_shevtsova {n k : ℕ} {C₀ : ℝ}
    (_hn : 40 ≤ n) (hk10 : 10 ≤ k) (hk2 : 2 * k ≤ n) (hC₀ : C₀ ≤ 0.4748)
    (hkolm : ∀ x : ℝ,
      |(binomialRVMeasure n k (by omega)).real
          {j : ℕ | ((j : ℝ) - (k : ℝ)) / √(binomialVariance n k) ≤ x} -
        cdf (gaussianReal 0 1) x| ≤
      C₀ * (((n : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) * (k : ℝ)) /
        ((n : ℝ) * √((n : ℝ) * (k : ℝ) * ((n : ℝ) - (k : ℝ)))))) :
    (0.38239958 : ℝ) < stdDevProb n k (by omega) := by
  have hk1 : 1 ≤ k := by omega
  have htwo := abs_stdDevProb_sub_gaussian_le_two_mul hk1 hk2 hkolm
  have hlyap := (lyapunov_ratio_le_sqrt_div hk1 hk2).trans (sqrt_div_le_inv_sqrt hk1 hk2)
  have hratio_pos :
      0 < ((n : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) * (k : ℝ)) /
        ((n : ℝ) * √((n : ℝ) * (k : ℝ) * ((n : ℝ) - (k : ℝ)))) := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
    have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
    have hnum_pos : 0 < (n : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) * (k : ℝ) := by nlinarith
    positivity
  have hinv_le : 1 / √(k : ℝ) ≤ 1 / √(10 : ℝ) :=
    div_le_div_of_nonneg_left zero_le_one (by positivity)
      (Real.sqrt_le_sqrt (by exact_mod_cast hk10))
  have hnum_lt : (0.4748 : ℝ) / 0.15014495 < √(10 : ℝ) :=
    (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
  have hshev_lt : (0.4748 : ℝ) * (1 / √(10 : ℝ)) < 0.15014495 := by
    rw [mul_one_div, div_lt_iff₀ (by positivity)]
    have := (div_lt_iff₀ (by norm_num : (0 : ℝ) < 0.15014495)).mp hnum_lt; linarith
  have hstep1 :
      C₀ * (((n : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) * (k : ℝ)) /
        ((n : ℝ) * √((n : ℝ) * (k : ℝ) * ((n : ℝ) - (k : ℝ))))) ≤
        0.4748 * (1 / √(10 : ℝ)) := by
    calc
      C₀ * (((n : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) * (k : ℝ)) /
          ((n : ℝ) * √((n : ℝ) * (k : ℝ) * ((n : ℝ) - (k : ℝ)))))
        ≤ 0.4748 * (((n : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2 - 2 * (n : ℝ) * (k : ℝ)) /
            ((n : ℝ) * √((n : ℝ) * (k : ℝ) * ((n : ℝ) - (k : ℝ))))) :=
          mul_le_mul_of_nonneg_right hC₀ hratio_pos.le
      _ ≤ 0.4748 * (1 / √(k : ℝ)) := mul_le_mul_of_nonneg_left hlyap (by norm_num)
      _ ≤ 0.4748 * (1 / √(10 : ℝ)) := mul_le_mul_of_nonneg_left hinv_le (by norm_num)
  have habs := (abs_le.mp htwo).1
  linarith [gaussian_unit_interval_gt]

/-! ### Monotonicity at `k = 1` and unconditional lower bound for `n ≥ 40, k ≥ 10` -/

/-- `f_n(1)` is antitone in `n ≥ 40`, hence `f_n(1) ≤ f_{40}(1)`. -/
theorem stdDevProb_one_antitone {n : ℕ} (hn : 40 ≤ n) :
    stdDevProb n 1 (by omega) ≤ stdDevProb 40 1 (by omega) := by
  have hanti : Antitone (fun m : ℕ ↦ stdDevProb (m + 1) 1 (by omega)) := by
    refine antitone_nat_of_succ_le fun m ↦ ?_
    rw [stdDevProb_one (by omega), stdDevProb_one (by omega)]
    simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    rcases m with _ | m
    · norm_num
    · push_cast
      set x : ℝ := (m : ℝ) + 1
      have hx_pos : 0 < x := by positivity
      change ((x + 1 + 1 - 1) / (x + 1 + 1)) ^ (m + 1 + 1) ≤ ((x + 1 - 1) / (x + 1)) ^ (m + 1)
      have hsub1 : x + 1 - 1 = x := by ring
      have hsub2 : x + 1 + 1 - 1 = x + 1 := by ring
      rw [hsub1, hsub2]
      have hbern :
          1 + (m + 1 : ℕ) * (-1 / (x + 1) ^ 2) ≤ (1 + -1 / (x + 1) ^ 2) ^ (m + 1) :=
        one_add_mul_le_pow ((le_div_iff₀ (by positivity)).mpr (by nlinarith)) (m + 1)
      have hbase : 1 + -1 / (x + 1) ^ 2 = (x * (x + 2)) / (x + 1) ^ 2 := by
        field_simp [show x + 1 ≠ 0 by linarith]; ring
      rw [hbase] at hbern
      have hstep : 1 < ((x + 2) / (x + 1)) * (1 + (m + 1 : ℕ) * (-1 / (x + 1) ^ 2)) := by
        have hcast : ((m + 1 : ℕ) : ℝ) = x := by simp [x]
        have heq : (x + 2) * ((x + 1) ^ 2 + x * (-1)) = (x + 1) ^ 3 + 1 := by ring
        have hdiv : ((x + 2) / (x + 1)) * (1 + x * (-1 / (x + 1) ^ 2)) =
            ((x + 2) * ((x + 1) ^ 2 + x * (-1))) / (x + 1) ^ 3 := by
          field_simp [show x + 1 ≠ 0 by linarith]
        rw [hcast, hdiv, one_lt_div (by positivity), heq]; linarith
      have h1 : 1 ≤ ((x + 2) / (x + 1)) * ((x * (x + 2)) / (x + 1) ^ 2) ^ (m + 1) :=
        hstep.le.trans (mul_le_mul_of_nonneg_left hbern (by positivity))
      have hlhs_pos : 0 < (x + 1) / (x + 2) := by positivity
      have _ := hlhs_pos
      have hmul_le :
          ((x + 1) / (x + 2)) ^ (m + 1 + 1) ≤
            (((x + 2) / (x + 1)) * ((x * (x + 2)) / (x + 1) ^ 2) ^ (m + 1)) *
              ((x + 1) / (x + 2)) ^ (m + 1 + 1) := by
        simpa [one_mul] using mul_le_mul_of_nonneg_right h1 (by positivity)
      have hid :
          (((x + 2) / (x + 1)) * ((x * (x + 2)) / (x + 1) ^ 2) ^ (m + 1)) *
              ((x + 1) / (x + 2)) ^ (m + 1 + 1) =
            (x / (x + 1)) ^ (m + 1) := by
        rw [pow_succ ((x + 1) / (x + 2)) (m + 1)]
        calc
          (((x + 2) / (x + 1)) * ((x * (x + 2)) / (x + 1) ^ 2) ^ (m + 1)) *
              (((x + 1) / (x + 2)) ^ (m + 1) * ((x + 1) / (x + 2)))
            = (((x + 2) / (x + 1)) * ((x + 1) / (x + 2))) *
                (((x * (x + 2)) / (x + 1) ^ 2) * ((x + 1) / (x + 2))) ^ (m + 1) := by
              rw [mul_pow]; ring
          _ = 1 * (x / (x + 1)) ^ (m + 1) := by
              have hx1 : x + 1 ≠ 0 := by linarith
              have hx2 : x + 2 ≠ 0 := by linarith
              rw [show ((x + 2) / (x + 1)) * ((x + 1) / (x + 2)) = 1 by field_simp [hx1, hx2],
                show ((x * (x + 2)) / (x + 1) ^ 2) * ((x + 1) / (x + 2)) = x / (x + 1) by
                  field_simp [hx1, hx2]]
          _ = (x / (x + 1)) ^ (m + 1) := one_mul _
      rw [show x + 1 + 1 = x + 2 by ring]
      exact hmul_le.trans_eq hid
  have h := hanti (show 39 ≤ n - 1 by omega)
  have h40 : 39 + 1 = 40 := rfl
  have hn1 : n - 1 + 1 = n := by omega
  simp only [h40, hn1] at h
  exact h

/-- Numerical upper bound `f_{40}(1) = (39 / 40) ^ 39 < 0.373`. -/
theorem stdDevProb_forty_one_lt : stdDevProb 40 1 (by omega) < (0.373 : ℝ) := by
  rw [stdDevProb_one (by omega)]; norm_num

/-- Erratum counterexample for `main.tex` line 188:
`0.37 < f_{40}(1) = (39 / 40) ^ 39 ≈ 0.37254609` (contradicting the stated `≈ 0.36323244`). -/
theorem zero_point_three_seven_lt_stdDevProb_forty_one :
    (0.37 : ℝ) < stdDevProb 40 1 (by omega) := by
  rw [stdDevProb_one (by omega)]; norm_num

private lemma central_binom_prob_eq_stirling {n k : ℕ} (hk1 : 1 ≤ k) (hkn : k < n) :
    (n.choose k : ℝ) * ((k : ℝ) / (n : ℝ)) ^ k * (1 - (k : ℝ) / (n : ℝ)) ^ (n - k) =
      (Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k))) /
        √(2 * binomialVariance n k) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk1
  have hnk_pos : (0 : ℝ) < ((n - k : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos' : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr hkn)
  have hfac : ∀ m : ℕ, 1 ≤ m →
      (m.factorial : ℝ) = Stirling.stirlingSeq m * √(2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
    intro m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    rw [Stirling.stirlingSeq]
    field_simp [show √(2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m ≠ 0 by positivity]
  have hchoose :
      (n.choose k : ℝ) = (n.factorial : ℝ) / ((k.factorial : ℝ) * ((n - k).factorial : ℝ)) := by
    rw [Nat.choose_eq_factorial_div_factorial hkn.le,
      Nat.cast_div (Nat.factorial_mul_factorial_dvd_factorial hkn.le) (by positivity)]
    push_cast; rfl
  rw [hchoose, hfac n (by omega), hfac k hk1, hfac (n - k) (by omega),
    show (1 : ℝ) - (k : ℝ) / (n : ℝ) = ((n - k : ℕ) : ℝ) / (n : ℝ) by
      rw [Nat.cast_sub hkn.le]; field_simp [hn_pos.ne']]
  rw [div_pow, div_pow, div_pow, div_pow, div_pow, binomialVariance_def, Nat.cast_sub hkn.le]
  have hst_k : Stirling.stirlingSeq k ≠ 0 := by
    have h := Stirling.stirlingSeq'_pos (k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h; exact h.ne'
  have hst_nk : Stirling.stirlingSeq (n - k) ≠ 0 := by
    have h := Stirling.stirlingSeq'_pos (n - k - 1)
    rw [Nat.sub_add_cancel (by omega : 1 ≤ n - k)] at h; exact h.ne'
  have hsq_rel :
      √(2 * ((k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ))) * √(2 * (n : ℝ)) =
        √(2 * (k : ℝ)) * √(2 * ((n : ℝ) - (k : ℝ))) := by
    rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 1; field_simp [hn_pos.ne']
  have hexp_pow : (Real.exp 1) ^ n = (Real.exp 1) ^ k * (Real.exp 1) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn.le]
  have hn_pow : (n : ℝ) ^ n = (n : ℝ) ^ k * (n : ℝ) ^ (n - k) := by
    rw [← pow_add, Nat.add_sub_of_le hkn.le]
  have h1 : √(2 * (n : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h2 : √(2 * (k : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have h3 : √(2 * ((n : ℝ) - (k : ℝ))) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hsq_sub :
      √(2 * ((k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ))) =
        √(2 * (k : ℝ)) * √(2 * ((n : ℝ) - (k : ℝ))) / √(2 * (n : ℝ)) := by
    rw [← hsq_rel, mul_div_cancel_right₀ _ h1]
  have h4 : √(2 * (k : ℝ)) * √(2 * ((n : ℝ) - (k : ℝ))) / √(2 * (n : ℝ)) ≠ 0 := by positivity
  rw [hsq_sub, hn_pow, hexp_pow]
  field_simp [hn_pos.ne', hk_pos.ne', hnk_pos'.ne', hst_k, hst_nk, h1, h2, h3, h4]

private lemma stirling_ratio_gt {n k : ℕ} (hk10 : 10 ≤ k) (hk2 : 2 * k ≤ n) :
    (0.39105 : ℝ) <
      (Stirling.stirlingSeq n / (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k))) / √2 := by
  have hst_n : √Real.pi ≤ Stirling.stirlingSeq n := Stirling.sqrt_pi_le_stirlingSeq (by omega)
  have hst_k : Stirling.stirlingSeq k ≤ Stirling.stirlingSeq 10 := by
    have h := Stirling.stirlingSeq'_antitone (show 9 ≤ k - 1 by omega)
    dsimp only [Function.comp_apply] at h
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
    exact h
  have hst_nk : Stirling.stirlingSeq (n - k) ≤ Stirling.stirlingSeq 10 := by
    have h := Stirling.stirlingSeq'_antitone (show 9 ≤ n - k - 1 by omega)
    dsimp only [Function.comp_apply] at h
    rw [Nat.succ_eq_add_one, Nat.sub_add_cancel (by omega : 1 ≤ n - k)] at h
    exact h
  have hexp1 : Real.exp 1 ≤ 280 / 103 := by
    have hneg := poly7_le_exp_neg zero_le_one
    norm_num at hneg; rw [Real.exp_neg] at hneg
    have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 103 / 280) hneg
    rw [inv_inv] at hinv
    linarith [show (103 / 280 : ℝ)⁻¹ = 280 / 103 by norm_num]
  have hst10_lt : Stirling.stirlingSeq 10 < (1.79 : ℝ) := by
    rw [Stirling.stirlingSeq]
    have hrt20 : (4.472 : ℝ) < √(2 * (10 : ℕ)) := (Real.lt_sqrt (by norm_num)).mpr (by norm_num)
    have hpow10 : ((10 : ℕ) / Real.exp 1) ^ 10 ≥ (10 / (280 / 103 : ℝ)) ^ 10 :=
      pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left (by norm_num) (Real.exp_pos 1) hexp1) 10
    calc
      ((10).factorial : ℝ) / (√(2 * (10 : ℕ)) * ((10 : ℕ) / Real.exp 1) ^ 10)
        ≤ (3628800 : ℝ) / (4.472 * (10 / (280 / 103 : ℝ)) ^ 10) := by gcongr; norm_num
      _ < 1.79 := by norm_num
  have hst_k_pos : 0 < Stirling.stirlingSeq k := by
    have h := Stirling.stirlingSeq'_pos (k - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ k)] at h
  have hst_nk_pos : 0 < Stirling.stirlingSeq (n - k) := by
    have h := Stirling.stirlingSeq'_pos (n - k - 1)
    rwa [Nat.sub_add_cancel (by omega : 1 ≤ n - k)] at h
  have hrtpi : (1.772 : ℝ) < √Real.pi :=
    (Real.lt_sqrt (by norm_num)).mpr (by linarith [Real.pi_gt_d6])
  have hrt2 : √2 < (1.414214 : ℝ) := (Real.sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hden_lt :
      Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) * √2 < 1.79 * 1.79 * 1.414214 :=
    mul_lt_mul''
      (mul_lt_mul'' (hst_k.trans_lt hst10_lt) (hst_nk.trans_lt hst10_lt)
        hst_k_pos.le hst_nk_pos.le)
      hrt2 (mul_nonneg hst_k_pos.le hst_nk_pos.le) (by positivity)
  rw [div_div, lt_div_iff₀ (by positivity)]
  calc
    (0.39105 : ℝ) * (Stirling.stirlingSeq k * Stirling.stirlingSeq (n - k) * √2)
      < 0.39105 * (1.79 * 1.79 * 1.414214) := mul_lt_mul_of_pos_left hden_lt (by norm_num)
    _ < 1.772 := by norm_num
    _ < √Real.pi := hrtpi
    _ ≤ Stirling.stirlingSeq n := hst_n

private lemma exp_neg_pair_div_le_prod {d : ℕ} {v : ℝ} {f : ℕ → ℝ}
    (hf : ∀ i < d, Real.exp (-2 * ((i + 1 : ℝ) / v)) ≤ f i) :
    Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v) ≤ ∏ i ∈ Finset.range d, f i := by
  have hsum : ∀ m : ℕ, ∑ i ∈ Finset.range m, ((i : ℝ) + 1) = (m : ℝ) * ((m : ℝ) + 1) / 2 := by
    intro m; induction m with
    | zero => simp
    | succ r ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
  calc
    Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v)
      = ∏ i ∈ Finset.range d, Real.exp (-2 * ((i + 1 : ℝ) / v)) := by
        rw [← Real.exp_sum]; congr 1
        rw [← Finset.mul_sum, ← Finset.sum_div, hsum]; ring
    _ ≤ ∏ i ∈ Finset.range d, f i :=
        Finset.prod_le_prod₀ (fun _ _ ↦ by positivity) fun i hi ↦ hf i (Finset.mem_range.mp hi)

private lemma exp_neg_two_mul_le_one_sub {u : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1 / 2) :
    Real.exp (-2 * u) ≤ 1 - u := by
  have h1 := Real.add_one_le_exp (2 * u)
  rw [show -2 * u = -(2 * u) by ring, Real.exp_neg, inv_le_iff_one_le_mul₀' (Real.exp_pos (2 * u))]
  have hmul : 1 ≤ (2 * u + 1) * (1 - u) := by nlinarith
  nlinarith [show 0 < 1 - u by linarith]

private lemma binom_term_ge_aux {n k d : ℕ} (hk10 : 10 ≤ k) (hk2 : 2 * k ≤ n)
    (hd : (d : ℝ) ≤ √(binomialVariance n k)) :
    let p := fun j : ℕ ↦
      (n.choose j : ℝ) * ((k : ℝ) / (n : ℝ)) ^ j * (1 - (k : ℝ) / (n : ℝ)) ^ (n - j)
    p k * Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / binomialVariance n k) ≤ p (k + d) ∧
      p k * Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / binomialVariance n k) ≤ p (k - d) := by
  intro p
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  have hv_ge5 : (5 : ℝ) ≤ binomialVariance n k := by
    rw [binomialVariance_def, le_div_iff₀ hn_pos]
    have h1 : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
    have h2 : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk2
    nlinarith
  have hd_lt_k : d < k := by
    have hsq : (d : ℝ) ^ 2 ≤ binomialVariance n k :=
      (pow_le_pow_left₀ (Nat.cast_nonneg d) hd 2).trans_eq (Real.sq_sqrt (by linarith))
    have hlt : (d : ℝ) < (k : ℝ) := by
      rw [binomialVariance_def] at hsq
      have hmul : (d : ℝ) ^ 2 * (n : ℝ) ≤ (k : ℝ) * ((n : ℝ) - (k : ℝ)) :=
        (le_div_iff₀ hn_pos).mp hsq
      have hk10' : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
      have h2kn' : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk2
      by_contra! hkd
      have hsq_le : (k : ℝ) ^ 2 ≤ (d : ℝ) ^ 2 := by nlinarith
      have hmul_le : (k : ℝ) ^ 2 * (n : ℝ) ≤ (d : ℝ) ^ 2 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hsq_le hn_pos.le
      have h1 : (k : ℝ) ^ 2 * (n : ℝ) ≤ (k : ℝ) * (n : ℝ) - (k : ℝ) ^ 2 := by
        linarith [show (k : ℝ) * ((n : ℝ) - (k : ℝ)) = (k : ℝ) * (n : ℝ) - (k : ℝ) ^ 2 by ring]
      have h2 : (k : ℝ) ^ 2 * (n : ℝ) ≤ (k : ℝ) * (n : ℝ) := by nlinarith
      have h3 : (k : ℝ) * (n : ℝ) < (k : ℝ) ^ 2 * (n : ℝ) :=
        mul_lt_mul_of_pos_right (by nlinarith : (k : ℝ) < (k : ℝ) ^ 2) hn_pos
      linarith
    exact_mod_cast hlt
  have hu_bound : ∀ i < d, (i + 1 : ℝ) / binomialVariance n k ≤ 1 / 2 := fun i hid ↦ by
    have hi1_le : (i + 1 : ℝ) ≤ √(binomialVariance n k) :=
      le_trans (by exact_mod_cast hid) hd
    have hv_pos : 0 < binomialVariance n k := by linarith
    rw [div_le_div_iff₀ hv_pos zero_lt_two]
    have hrt5 : (2 : ℝ) < √(binomialVariance n k) := (Real.lt_sqrt zero_le_two).mpr (by linarith)
    have hsq : √(binomialVariance n k) ^ 2 = binomialVariance n k := Real.sq_sqrt hv_pos.le
    nlinarith
  have hp_nn : 0 ≤ p k := by
    dsimp [p]
    have h1 : 0 ≤ 1 - (k : ℝ) / (n : ℝ) :=
      sub_nonneg.mpr ((div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega)))
    positivity
  have h1sub : (1 : ℝ) - (k : ℝ) / (n : ℝ) = ((n : ℝ) - (k : ℝ)) / (n : ℝ) := by
    field_simp [hn_pos.ne']
  have hright_prod :
      ∀ m ≤ d, p (k + m) = p k * ∏ i ∈ Finset.range m,
        ((((n - k - i : ℕ) : ℝ) * (k : ℝ)) / (((k + 1 + i : ℕ) : ℝ) * ((n : ℝ) - (k : ℝ)))) := by
    intro m hm; induction m with
    | zero => simp [p]
    | succ r ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ← ih (by omega)]
      dsimp [p]
      have hch : (n.choose (k + (r + 1)) : ℝ) * ((k + 1 + r : ℕ) : ℝ) =
          (n.choose (k + r) : ℝ) * ((n - k - r : ℕ) : ℝ) := by
        exact_mod_cast (by
          have h := Nat.choose_succ_right_eq n (k + r)
          rw [show k + r + 1 = k + (r + 1) by omega, show n - (k + r) = n - k - r by omega] at h
          rw [show k + 1 + r = k + (r + 1) by omega]
          exact h :
            n.choose (k + (r + 1)) * (k + 1 + r) = n.choose (k + r) * (n - k - r))
      rw [h1sub, show k + (r + 1) = (k + r) + 1 by omega, pow_succ]
      have hk1r : ((k + 1 + r : ℕ) : ℝ) ≠ 0 := by positivity
      have hexp : n - (k + r) = (n - (k + (r + 1))) + 1 := by omega
      calc
        (n.choose (k + r + 1) : ℝ) * (((k : ℝ) / (n : ℝ)) ^ (k + r) * ((k : ℝ) / (n : ℝ))) *
            (((n : ℝ) - (k : ℝ)) / (n : ℝ)) ^ (n - (k + r + 1))
          = ((n.choose (k + (r + 1)) : ℝ) * ((k + 1 + r : ℕ) : ℝ)) *
              ((k : ℝ) / (n : ℝ)) ^ (k + r) *
              (((n : ℝ) - (k : ℝ)) / (n : ℝ)) ^ (n - (k + r + 1)) *
              ((k : ℝ) / (((k + 1 + r : ℕ) : ℝ) * (n : ℝ))) := by
            rw [show k + r + 1 = k + (r + 1) by omega]
            field_simp [hn_pos.ne', hk1r]
        _ = ((n.choose (k + r) : ℝ) * ((n - k - r : ℕ) : ℝ)) *
              ((k : ℝ) / (n : ℝ)) ^ (k + r) *
              (((n : ℝ) - (k : ℝ)) / (n : ℝ)) ^ (n - (k + r + 1)) *
              ((k : ℝ) / (((k + 1 + r : ℕ) : ℝ) * (n : ℝ))) := by rw [hch]
        _ = (n.choose (k + r) : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (k + r) *
              ((((n : ℝ) - (k : ℝ)) / (n : ℝ)) ^ (n - (k + r + 1)) *
                (((n : ℝ) - (k : ℝ)) / (n : ℝ))) *
              ((((n - k - r : ℕ) : ℝ) * (k : ℝ)) /
                (((k + 1 + r : ℕ) : ℝ) * ((n : ℝ) - (k : ℝ)))) := by
            field_simp [hn_pos.ne', hnk_pos.ne', hk1r]
        _ = (n.choose (k + r) : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (k + r) *
              (((n : ℝ) - (k : ℝ)) / (n : ℝ)) ^ (n - (k + r)) *
              ((((n - k - r : ℕ) : ℝ) * (k : ℝ)) /
                (((k + 1 + r : ℕ) : ℝ) * ((n : ℝ) - (k : ℝ)))) := by
            rw [show k + r + 1 = k + (r + 1) by omega, hexp, pow_succ]
  have hleft_prod :
      ∀ m ≤ d, p (k - m) = p k * ∏ i ∈ Finset.range m,
        ((((k - i : ℕ) : ℝ) * ((n : ℝ) - (k : ℝ))) / (((n - k + 1 + i : ℕ) : ℝ) * (k : ℝ))) := by
    intro m hm; induction m with
    | zero => simp [p]
    | succ r ih =>
      rw [Finset.prod_range_succ, ← mul_assoc, ← ih (by omega)]
      dsimp [p]
      have hch : (n.choose (k - (r + 1)) : ℝ) * ((n - k + 1 + r : ℕ) : ℝ) =
          (n.choose (k - r) : ℝ) * ((k - r : ℕ) : ℝ) := by
        exact_mod_cast (by
          have h := Nat.choose_succ_right_eq n (k - (r + 1))
          rw [show k - (r + 1) + 1 = k - r by omega,
            show n - (k - (r + 1)) = n - k + 1 + r by omega] at h
          exact h.symm :
            n.choose (k - (r + 1)) * (n - k + 1 + r) = n.choose (k - r) * (k - r))
      rw [h1sub, show n - (k - (r + 1)) = (n - (k - r)) + 1 by omega, pow_succ]
      have hnk1r : ((n - k + 1 + r : ℕ) : ℝ) ≠ 0 := by positivity
      have hexp : k - r = (k - (r + 1)) + 1 := by omega
      calc
        (n.choose (k - (r + 1)) : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (k - (r + 1)) *
            ((((n : ℝ) - (k : ℝ)) / (n : ℝ)) ^ (n - (k - r)) *
              (((n : ℝ) - (k : ℝ)) / (n : ℝ)))
          = ((n.choose (k - (r + 1)) : ℝ) * ((n - k + 1 + r : ℕ) : ℝ)) *
              ((k : ℝ) / (n : ℝ)) ^ (k - (r + 1)) *
              (((n : ℝ) - (k : ℝ)) / (n : ℝ)) ^ (n - (k - r)) *
              (((n : ℝ) - (k : ℝ)) / (((n - k + 1 + r : ℕ) : ℝ) * (n : ℝ))) := by
            field_simp [hn_pos.ne', hnk1r]
        _ = ((n.choose (k - r) : ℝ) * ((k - r : ℕ) : ℝ)) *
              ((k : ℝ) / (n : ℝ)) ^ (k - (r + 1)) *
              (((n : ℝ) - (k : ℝ)) / (n : ℝ)) ^ (n - (k - r)) *
              (((n : ℝ) - (k : ℝ)) / (((n - k + 1 + r : ℕ) : ℝ) * (n : ℝ))) := by rw [hch]
        _ = (n.choose (k - r) : ℝ) * (((k : ℝ) / (n : ℝ)) ^ (k - (r + 1)) * ((k : ℝ) / (n : ℝ))) *
              (((n : ℝ) - (k : ℝ)) / (n : ℝ)) ^ (n - (k - r)) *
              ((((k - r : ℕ) : ℝ) * ((n : ℝ) - (k : ℝ))) /
                (((n - k + 1 + r : ℕ) : ℝ) * (k : ℝ))) := by
            field_simp [hn_pos.ne', hk_pos.ne', hnk1r]
        _ = (n.choose (k - r) : ℝ) * ((k : ℝ) / (n : ℝ)) ^ (k - r) *
              (((n : ℝ) - (k : ℝ)) / (n : ℝ)) ^ (n - (k - r)) *
              ((((k - r : ℕ) : ℝ) * ((n : ℝ) - (k : ℝ))) /
                (((n - k + 1 + r : ℕ) : ℝ) * (k : ℝ))) := by
            rw [hexp, pow_succ]
  refine ⟨?_, ?_⟩
  · rw [hright_prod d le_rfl]
    refine mul_le_mul_of_nonneg_left (exp_neg_pair_div_le_prod fun i hid ↦ ?_) hp_nn
    refine (exp_neg_two_mul_le_one_sub (by positivity) (hu_bound i hid)).trans ?_
    rw [show ((n - k - i : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) - (i : ℝ) by
        rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega)],
      binomialVariance_def, div_div_eq_mul_div]
    push_cast
    have hk1i : (k : ℝ) + 1 + (i : ℝ) ≠ 0 := by positivity
    have hdiff :
        (((n : ℝ) - (k : ℝ) - (i : ℝ)) * (k : ℝ)) /
            (((k : ℝ) + 1 + (i : ℝ)) * ((n : ℝ) - (k : ℝ))) -
          (1 - ((i : ℝ) + 1) * (n : ℝ) / ((k : ℝ) * ((n : ℝ) - (k : ℝ)))) =
          ((k : ℝ) ^ 2 + ((i : ℝ) + 1) ^ 2 * (n : ℝ)) /
            (((k : ℝ) + 1 + (i : ℝ)) * (k : ℝ) * ((n : ℝ) - (k : ℝ))) := by
      field_simp [hn_pos.ne', hk_pos.ne', hnk_pos.ne', hk1i]; ring
    have hnn : 0 ≤ ((k : ℝ) ^ 2 + ((i : ℝ) + 1) ^ 2 * (n : ℝ)) /
        (((k : ℝ) + 1 + (i : ℝ)) * (k : ℝ) * ((n : ℝ) - (k : ℝ))) := by positivity
    linarith
  · rw [hleft_prod d le_rfl]
    refine mul_le_mul_of_nonneg_left (exp_neg_pair_div_le_prod fun i hid ↦ ?_) hp_nn
    refine (exp_neg_two_mul_le_one_sub (by positivity) (hu_bound i hid)).trans ?_
    rw [show ((k - i : ℕ) : ℝ) = (k : ℝ) - (i : ℝ) by exact Nat.cast_sub (by omega),
      show ((n - k + 1 + i : ℕ) : ℝ) = (n : ℝ) - (k : ℝ) + 1 + (i : ℝ) by
        rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega)],
      binomialVariance_def, div_div_eq_mul_div]
    have hnk1i : (n : ℝ) - (k : ℝ) + 1 + (i : ℝ) ≠ 0 := by positivity
    have hdiff :
        (((k : ℝ) - (i : ℝ)) * ((n : ℝ) - (k : ℝ))) /
            (((n : ℝ) - (k : ℝ) + 1 + (i : ℝ)) * (k : ℝ)) -
          (1 - ((i : ℝ) + 1) * (n : ℝ) / ((k : ℝ) * ((n : ℝ) - (k : ℝ)))) =
          (((n : ℝ) - (k : ℝ)) ^ 2 + ((i : ℝ) + 1) ^ 2 * (n : ℝ)) /
            (((n : ℝ) - (k : ℝ) + 1 + (i : ℝ)) * (k : ℝ) * ((n : ℝ) - (k : ℝ))) := by
      field_simp [hn_pos.ne', hk_pos.ne', hnk_pos.ne', hnk1i]; ring
    have hnn : 0 ≤ (((n : ℝ) - (k : ℝ)) ^ 2 + ((i : ℝ) + 1) ^ 2 * (n : ℝ)) /
        (((n : ℝ) - (k : ℝ) + 1 + (i : ℝ)) * (k : ℝ) * ((n : ℝ) - (k : ℝ))) := by positivity
    linarith

private lemma integral_exp_sq_ge_26_div_35 :
    (26 / 35 : ℝ) ≤ ∫ t in (0 : ℝ)..(1 : ℝ), Real.exp (-t ^ 2) := by
  have h1 :
      (∫ t in (0 : ℝ)..(1 : ℝ),
        (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120 +
          t ^ 12 / 720 - t ^ 14 / 5040)) ≤
      ∫ t in (0 : ℝ)..(1 : ℝ), Real.exp (-t ^ 2) := by
    refine intervalIntegral.integral_mono_on zero_le_one
      ((by fun_prop : Continuous fun t : ℝ ↦
        1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120 +
          t ^ 12 / 720 - t ^ 14 / 5040).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable 0 1)
      fun t _ ↦ ?_
    have h := poly7_le_exp_neg (sq_nonneg t)
    linarith [show (t ^ 2) ^ 2 = t ^ 4 by ring, show (t ^ 2) ^ 3 = t ^ 6 by ring,
      show (t ^ 2) ^ 4 = t ^ 8 by ring, show (t ^ 2) ^ 5 = t ^ 10 by ring,
      show (t ^ 2) ^ 6 = t ^ 12 by ring, show (t ^ 2) ^ 7 = t ^ 14 by ring]
  have hd : ∀ t ∈ Set.uIcc (0 : ℝ) 1,
      HasDerivAt (fun x : ℝ ↦ x - x ^ 3 / 3 + x ^ 5 / 10 - x ^ 7 / 42 + x ^ 9 / 216 -
        x ^ 11 / 1320 + x ^ 13 / 9360 - x ^ 15 / 75600)
        (1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120 +
          t ^ 12 / 720 - t ^ 14 / 5040) t := by
    intro t _
    convert (((((((hasDerivAt_id t).sub ((hasDerivAt_pow 3 t).div_const 3)).add
      ((hasDerivAt_pow 5 t).div_const 10)).sub ((hasDerivAt_pow 7 t).div_const 42)).add
      ((hasDerivAt_pow 9 t).div_const 216)).sub ((hasDerivAt_pow 11 t).div_const 1320)).add
      ((hasDerivAt_pow 13 t).div_const 9360)).sub ((hasDerivAt_pow 15 t).div_const 75600) using 1
    · ext x; simp
    · norm_num; ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((by fun_prop : Continuous fun t : ℝ ↦
      1 - t ^ 2 + t ^ 4 / 2 - t ^ 6 / 6 + t ^ 8 / 24 - t ^ 10 / 120 +
        t ^ 12 / 720 - t ^ 14 / 5040).intervalIntegrable 0 1)] at h1
  norm_num at h1; linarith

private lemma riemann_exp_sq_left_bound {s : ℕ} (hs : 2 ≤ s) :
    (26 / 35 : ℝ) - 1 / (s : ℝ) ≤
      (1 / (s : ℝ)) * ∑ d ∈ Finset.Icc 1 (s - 1), Real.exp (-((d : ℝ) ^ 2) / (s : ℝ) ^ 2) := by
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsplit :
      (∫ t in (0 : ℝ)..(1 : ℝ), Real.exp (-t ^ 2)) =
        ∑ d ∈ Finset.range s,
          ∫ t in ((d : ℝ) / (s : ℝ))..(((d + 1 : ℕ) : ℝ) / (s : ℝ)), Real.exp (-t ^ 2) := by
    have h := intervalIntegral.sum_integral_adjacent_intervals (μ := volume)
      (n := s) (a := fun d : ℕ ↦ (d : ℝ) / (s : ℝ)) (f := fun t : ℝ ↦ Real.exp (-t ^ 2))
      (fun d _ ↦ (by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable _ _)
    simpa [div_self hs_pos.ne'] using h.symm
  have h0 : (∫ t in (0 : ℝ)..(1 / (s : ℝ)), Real.exp (-t ^ 2)) ≤ 1 / (s : ℝ) := by
    have hi := intervalIntegral.integral_mono_on (μ := volume)
      (by positivity : (0 : ℝ) ≤ 1 / (s : ℝ))
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable 0 (1 / (s : ℝ)))
      (continuous_const.intervalIntegrable _ _)
      (fun t _ ↦ Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg t)))
    simpa using hi
  have hterm : ∀ d ∈ Finset.Icc 1 (s - 1),
      ∫ t in ((d : ℝ) / (s : ℝ))..(((d + 1 : ℕ) : ℝ) / (s : ℝ)), Real.exp (-t ^ 2) ≤
        (1 / (s : ℝ)) * Real.exp (-((d : ℝ) ^ 2) / (s : ℝ) ^ 2) := by
    intro d hd
    have hab : (d : ℝ) / (s : ℝ) ≤ ((d + 1 : ℕ) : ℝ) / (s : ℝ) :=
      div_le_div_of_nonneg_right (by exact_mod_cast Nat.le_succ d) hs_pos.le
    have hmono : ∀ t ∈ Set.Icc ((d : ℝ) / (s : ℝ)) (((d + 1 : ℕ) : ℝ) / (s : ℝ)),
        Real.exp (-t ^ 2) ≤ Real.exp (-((d : ℝ) ^ 2) / (s : ℝ) ^ 2) := by
      intro t ht; apply Real.exp_le_exp.mpr
      have hsq : ((d : ℝ) / (s : ℝ)) ^ 2 ≤ t ^ 2 :=
        pow_le_pow_left₀ (by positivity) ht.1 2
      rw [div_pow] at hsq
      rw [neg_div]
      linarith
    have hi := intervalIntegral.integral_mono_on (μ := volume) hab
      ((by fun_prop : Continuous fun t : ℝ ↦ Real.exp (-t ^ 2)).intervalIntegrable
        ((d : ℝ) / (s : ℝ)) (((d + 1 : ℕ) : ℝ) / (s : ℝ)))
      (continuous_const.intervalIntegrable _ _) hmono
    rw [intervalIntegral.integral_const, smul_eq_mul] at hi
    have hlen : (((d + 1 : ℕ) : ℝ) / (s : ℝ)) - ((d : ℝ) / (s : ℝ)) = 1 / (s : ℝ) := by
      push_cast; field_simp [hs_pos.ne']; ring
    rw [hlen] at hi
    linarith
  have hrange_split :
      (∑ d ∈ Finset.range s,
        ∫ t in ((d : ℝ) / (s : ℝ))..(((d + 1 : ℕ) : ℝ) / (s : ℝ)), Real.exp (-t ^ 2)) =
        (∫ t in (0 : ℝ)..(1 / (s : ℝ)), Real.exp (-t ^ 2)) +
          ∑ d ∈ Finset.Icc 1 (s - 1),
            ∫ t in ((d : ℝ) / (s : ℝ))..(((d + 1 : ℕ) : ℝ) / (s : ℝ)), Real.exp (-t ^ 2) := by
    have hrc : Finset.range s = insert 0 (Finset.Icc 1 (s - 1)) := by
      ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hrc, Finset.sum_insert (by simp)]
    simp
  have hsum_le := Finset.sum_le_sum hterm
  rw [← Finset.mul_sum] at hsum_le
  linarith [integral_exp_sq_ge_26_div_35, hsplit, hrange_split, h0, hsum_le]

private lemma exp_neg_mul_succ_div_ge {v a c : ℝ} {d : ℕ} (ha : 0 ≤ a)
    (hda : (d : ℝ) * ((d : ℝ) + 1) / v ≤ a)
    (hc : c ≤ 1 - a + a ^ 2 / 2 - a ^ 3 / 6 + a ^ 4 / 24 -
      a ^ 5 / 120 + a ^ 6 / 720 - a ^ 7 / 5040) :
    c ≤ Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v) := by
  have hp := poly7_le_exp_neg ha
  have hexp : Real.exp (-a) ≤ Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v) := by
    apply Real.exp_le_exp.mpr; rw [neg_div, neg_le_neg_iff]; exact hda
  linarith

/-- Unconditional lower bound `0.38 < f_n(k)` for all `40 ≤ n`, `10 ≤ k`, `2 * k ≤ n`. -/
theorem zero_point_three_eight_lt_stdDevProb {n k : ℕ}
    (hn : 40 ≤ n) (hk10 : 10 ≤ k) (hk2 : 2 * k ≤ n) :
    (0.38 : ℝ) < stdDevProb n k (by omega) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hnk_pos : (0 : ℝ) < (n : ℝ) - (k : ℝ) := sub_pos.mpr (Nat.cast_lt.mpr (by omega))
  set v : ℝ := binomialVariance n k
  have hv_ge5 : (5 : ℝ) ≤ v := by
    rw [show v = (k : ℝ) * ((n : ℝ) - (k : ℝ)) / (n : ℝ) from rfl, le_div_iff₀ hn_pos]
    have h1 : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
    have h2 : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk2
    nlinarith
  set s : ℕ := Nat.floor (√v)
  have hs_le : (s : ℝ) ≤ √v := Nat.floor_le (Real.sqrt_nonneg _)
  have hlt_s1 : √v < (s : ℝ) + 1 := Nat.lt_floor_add_one _
  have hs_ge2 : 2 ≤ s :=
    Nat.le_floor ((Real.le_sqrt (by norm_num) (by linarith)).mpr (by norm_num; linarith))
  have hs_lt_k : s < k := by
    have hsq : (s : ℝ) ^ 2 ≤ v :=
      (pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le 2).trans_eq (Real.sq_sqrt (by linarith))
    have hlt : (s : ℝ) < (k : ℝ) := by
      have hmul : (s : ℝ) ^ 2 * (n : ℝ) ≤ (k : ℝ) * ((n : ℝ) - (k : ℝ)) :=
        (le_div_iff₀ hn_pos).mp hsq
      have hk10' : (10 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk10
      have h2kn' : 2 * (k : ℝ) ≤ (n : ℝ) := by exact_mod_cast hk2
      by_contra! hks
      have hsq_le : (k : ℝ) ^ 2 ≤ (s : ℝ) ^ 2 := by nlinarith
      have hmul_le : (k : ℝ) ^ 2 * (n : ℝ) ≤ (s : ℝ) ^ 2 * (n : ℝ) :=
        mul_le_mul_of_nonneg_right hsq_le hn_pos.le
      have h1 : (k : ℝ) ^ 2 * (n : ℝ) ≤ (k : ℝ) * (n : ℝ) - (k : ℝ) ^ 2 := by
        linarith [show (k : ℝ) * ((n : ℝ) - (k : ℝ)) = (k : ℝ) * (n : ℝ) - (k : ℝ) ^ 2 by ring]
      have h2 : (k : ℝ) ^ 2 * (n : ℝ) ≤ (k : ℝ) * (n : ℝ) := by nlinarith
      have h3 : (k : ℝ) * (n : ℝ) < (k : ℝ) ^ 2 * (n : ℝ) :=
        mul_lt_mul_of_pos_right (by nlinarith : (k : ℝ) < (k : ℝ) ^ 2) hn_pos
      linarith
    exact_mod_cast hlt
  let p : ℕ → ℝ := fun j ↦
    (n.choose j : ℝ) * ((k : ℝ) / (n : ℝ)) ^ j * (1 - (k : ℝ) / (n : ℝ)) ^ (n - j)
  have hp_nn : ∀ j : ℕ, 0 ≤ p j := fun j ↦ by
    dsimp [p]
    have h1 : 0 ≤ 1 - (k : ℝ) / (n : ℝ) :=
      sub_nonneg.mpr ((div_le_one hn_pos).mpr (Nat.cast_le.mpr (by omega)))
    positivity
  have hsum_le :
      p k + 2 * ∑ d ∈ Finset.Icc 1 s, p k * Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v) ≤
        stdDevProb n k (by omega) := by
    have hsym :
        p k + 2 * ∑ d ∈ Finset.Icc 1 s, p k * Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v) ≤
          p k + (∑ d ∈ Finset.Icc 1 s, p (k + d) + ∑ d ∈ Finset.Icc 1 s, p (k - d)) := by
      have h1 := Finset.sum_le_sum (s := Finset.Icc 1 s) fun d hd ↦
        (binom_term_ge_aux hk10 hk2 ((Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans hs_le)).1
      have h2 := Finset.sum_le_sum (s := Finset.Icc 1 s) fun d hd ↦
        (binom_term_ge_aux hk10 hk2 ((Nat.cast_le.mpr (Finset.mem_Icc.mp hd).2).trans hs_le)).2
      linarith
    let S : Finset ℕ := insert k ((Finset.Icc 1 s).image (fun d ↦ k + d) ∪
      (Finset.Icc 1 s).image (fun d ↦ k - d))
    have hdisj : Disjoint ((Finset.Icc 1 s).image (fun d ↦ k + d))
        ((Finset.Icc 1 s).image (fun d ↦ k - d)) := by
      rw [Finset.disjoint_left]; intro j hj1 hj2
      rcases Finset.mem_image.mp hj1 with ⟨d₁, hd₁, rfl⟩
      rcases Finset.mem_image.mp hj2 with ⟨d₂, hd₂, heq⟩
      have := (Finset.mem_Icc.mp hd₁).1; have := (Finset.mem_Icc.mp hd₂).1; omega
    have hnotmem : k ∉ (Finset.Icc 1 s).image (fun d ↦ k + d) ∪
        (Finset.Icc 1 s).image (fun d ↦ k - d) := by
      simp only [Finset.mem_union, Finset.mem_image, Finset.mem_Icc, not_or]
      exact ⟨fun ⟨d, ⟨hd1, _⟩, heq⟩ ↦ by omega, fun ⟨d, ⟨hd1, hds⟩, heq⟩ ↦ by omega⟩
    have hS_sum :
        ∑ j ∈ S, p j =
          p k + (∑ d ∈ Finset.Icc 1 s, p (k + d) + ∑ d ∈ Finset.Icc 1 s, p (k - d)) := by
      dsimp [S]
      rw [Finset.sum_insert hnotmem, Finset.sum_union hdisj,
        Finset.sum_image (fun a _ b _ hab ↦ by omega),
        Finset.sum_image (fun a ha b hb hab ↦ by
          have := (Finset.mem_Icc.mp ha).2; have := (Finset.mem_Icc.mp hb).2; omega)]
    rw [stdDevProb_eq_sum (by omega) (by omega)]
    have hsub : S ⊆ Finset.Iic n := by
      intro j hj
      simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hj
      rw [Finset.mem_Iic]
      rcases hj with rfl | ⟨d, ⟨_, hds⟩, rfl⟩ | ⟨d, ⟨_, hds⟩, rfl⟩ <;> omega
    have hS_le :
        ∑ j ∈ S, p j ≤
          ∑ j ∈ Finset.Iic n,
            if n * (j - k) ^ 2 + n * (k - j) ^ 2 ≤ k * (n - k) then p j else 0 := by
      refine (Finset.sum_le_sum fun j hj ↦ ?_).trans
        (Finset.sum_le_sum_of_subset_of_nonneg hsub fun j _ _ ↦ by
          split_ifs <;> [exact hp_nn j; exact le_rfl])
      have hcond : n * (j - k) ^ 2 + n * (k - j) ^ 2 ≤ k * (n - k) := by
        have hsq : (s : ℝ) ^ 2 ≤ v :=
          (pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le 2).trans_eq (Real.sq_sqrt (by linarith))
        have hsn : s ^ 2 * n ≤ k * (n - k) := by
          have hreal : (s : ℝ) ^ 2 * (n : ℝ) ≤ (k : ℝ) * ((n - k : ℕ) : ℝ) := by
            rw [Nat.cast_sub (by omega)]
            exact (le_div_iff₀ hn_pos).mp hsq
          exact_mod_cast hreal
        simp only [S, Finset.mem_insert, Finset.mem_union, Finset.mem_image, Finset.mem_Icc] at hj
        rcases hj with rfl | ⟨d, ⟨_, hds⟩, rfl⟩ | ⟨d, ⟨_, hds⟩, rfl⟩
        · simp
        · rw [show k + d - k = d by omega, show k - (k + d) = 0 by omega]
          nlinarith [Nat.pow_le_pow_left hds 2]
        · rw [show k - d - k = 0 by omega, show k - (k - d) = d by omega]
          nlinarith [Nat.pow_le_pow_left hds 2]
      simp [hcond]
    linarith [hsym, hS_sum, hS_le]
  have hpk_gt : (0.39105 : ℝ) / √v < p k := by
    dsimp [p]
    rw [central_binom_prob_eq_stirling (by omega) (by omega),
      show √(2 * v) = √2 * √v from Real.sqrt_mul zero_le_two v, ← div_div]
    exact div_lt_div_of_pos_right (stirling_ratio_gt hk10 hk2) (Real.sqrt_pos.mpr (by linarith))
  have hinner :
      (0.975 : ℝ) ≤
        (1 / √v) * (1 + 2 * ∑ d ∈ Finset.Icc 1 s, Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v)) := by
    have hsum_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 s, Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v) :=
      Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
    have hstep_s1 :
        (1 / ((s : ℝ) + 1)) *
            (1 + 2 * ∑ d ∈ Finset.Icc 1 s, Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v)) ≤
          (1 / √v) *
            (1 + 2 * ∑ d ∈ Finset.Icc 1 s, Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v)) :=
      mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_left zero_le_one (Real.sqrt_pos.mpr (by linarith)) hlt_s1.le)
        (by linarith)
    rcases eq_or_ne s 2 with hs2_eq | hs2
    · rw [hs2_eq] at hstep_s1 ⊢
      have hIcc : Finset.Icc (1 : ℕ) 2 = {1, 2} := by decide
      rw [hIcc, Finset.sum_pair (by decide)] at hstep_s1 ⊢
      have he1 := exp_neg_mul_succ_div_ge (d := 1) (by norm_num)
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hv_ge5)
        (by norm_num : (0.669 : ℝ) ≤ _)
      have he2 := exp_neg_mul_succ_div_ge (d := 2) (by norm_num)
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hv_ge5)
        (by norm_num : (0.299 : ℝ) ≤ _)
      have hlow : (0.975 : ℝ) ≤
          (1 / (((2 : ℕ) : ℝ) + 1)) *
            (1 + 2 * (Real.exp (-(((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1)) / v) +
              Real.exp (-(((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1)) / v))) := by norm_num; linarith
      exact hlow.trans hstep_s1
    rcases eq_or_ne s 3 with hs3_eq | hs3
    · have hv_ge9 : (9 : ℝ) ≤ v := by
        have h := Real.sq_sqrt (show (0 : ℝ) ≤ v by linarith)
        have : (3 : ℝ) ≤ √v := by rw [hs3_eq] at hs_le; exact_mod_cast hs_le
        nlinarith
      rw [hs3_eq] at hstep_s1 ⊢
      have hIcc : Finset.Icc (1 : ℕ) 3 = {1, 2, 3} := by decide
      rw [hIcc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3} : Finset ℕ)),
        Finset.sum_pair (by decide : (2 : ℕ) ≠ 3)] at hstep_s1 ⊢
      have he1 := exp_neg_mul_succ_div_ge (d := 1) (by norm_num)
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hv_ge9) (by norm_num : (0.8 : ℝ) ≤ _)
      have he2 := exp_neg_mul_succ_div_ge (d := 2) (by norm_num)
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hv_ge9)
        (by norm_num : (0.513 : ℝ) ≤ _)
      have he3 := exp_neg_mul_succ_div_ge (d := 3) (by norm_num)
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hv_ge9)
        (by norm_num : (0.262 : ℝ) ≤ _)
      have hlow : (0.975 : ℝ) ≤
          (1 / (((3 : ℕ) : ℝ) + 1)) *
            (1 + 2 * (Real.exp (-(((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1)) / v) +
              (Real.exp (-(((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1)) / v) +
                Real.exp (-(((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) + 1)) / v)))) := by
        norm_num; linarith
      exact hlow.trans hstep_s1
    rcases eq_or_ne s 4 with hs4_eq | hs4
    · have hv_ge16 : (16 : ℝ) ≤ v := by
        have h := Real.sq_sqrt (show (0 : ℝ) ≤ v by linarith)
        have : (4 : ℝ) ≤ √v := by rw [hs4_eq] at hs_le; exact_mod_cast hs_le
        nlinarith
      rw [hs4_eq] at hstep_s1 ⊢
      have hIcc : Finset.Icc (1 : ℕ) 4 = {1, 2, 3, 4} := by decide
      rw [hIcc, Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2, 3, 4} : Finset ℕ)),
        Finset.sum_insert (by decide : (2 : ℕ) ∉ ({3, 4} : Finset ℕ)),
        Finset.sum_pair (by decide : (3 : ℕ) ≠ 4)] at hstep_s1 ⊢
      have he1 := exp_neg_mul_succ_div_ge (d := 1) (by norm_num)
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hv_ge16)
        (by norm_num : (0.882 : ℝ) ≤ _)
      have he2 := exp_neg_mul_succ_div_ge (d := 2) (by norm_num)
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hv_ge16)
        (by norm_num : (0.687 : ℝ) ≤ _)
      have he3 := exp_neg_mul_succ_div_ge (d := 3) (by norm_num)
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hv_ge16)
        (by norm_num : (0.472 : ℝ) ≤ _)
      have he4 := exp_neg_mul_succ_div_ge (d := 4) (by norm_num)
        (div_le_div_of_nonneg_left (by norm_num) (by norm_num) hv_ge16)
        (by norm_num : (0.286 : ℝ) ≤ _)
      have hlow : (0.975 : ℝ) ≤
          (1 / (((4 : ℕ) : ℝ) + 1)) *
            (1 + 2 * (Real.exp (-(((1 : ℕ) : ℝ) * (((1 : ℕ) : ℝ) + 1)) / v) +
              (Real.exp (-(((2 : ℕ) : ℝ) * (((2 : ℕ) : ℝ) + 1)) / v) +
                (Real.exp (-(((3 : ℕ) : ℝ) * (((3 : ℕ) : ℝ) + 1)) / v) +
                  Real.exp (-(((4 : ℕ) : ℝ) * (((4 : ℕ) : ℝ) + 1)) / v))))) := by
        norm_num; linarith
      exact hlow.trans hstep_s1
    · have hs5 : 5 ≤ s := by omega
      have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr (by omega)
      have hs5_r : (5 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs5
      have hv_ge_s2 : (s : ℝ) ^ 2 ≤ v :=
        (pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le 2).trans_eq (Real.sq_sqrt (by linarith))
      have hinv_s : 1 / (s : ℝ) ≤ 1 / 5 :=
        div_le_div_of_nonneg_left zero_le_one (by norm_num) hs5_r
      have hexp_1s : (0.818 : ℝ) ≤ Real.exp (-1 / (s : ℝ)) := by
        have hp := poly7_le_exp_neg (show (0 : ℝ) ≤ 1 / 5 by norm_num)
        have hlexp : Real.exp (-(1 / 5 : ℝ)) ≤ Real.exp (-1 / (s : ℝ)) := by
          apply Real.exp_le_exp.mpr
          rw [neg_div, neg_le_neg_iff]
          exact hinv_s
        have hnum : (0.818 : ℝ) ≤ 1 - (1 / 5 : ℝ) + (1 / 5) ^ 2 / 2 - (1 / 5) ^ 3 / 6 +
            (1 / 5) ^ 4 / 24 - (1 / 5) ^ 5 / 120 + (1 / 5) ^ 6 / 720 - (1 / 5) ^ 7 / 5040 := by
          norm_num
        linarith
      have hexp_11s : (0.301 : ℝ) ≤ Real.exp (-((s : ℝ) * ((s : ℝ) + 1)) / v) := by
        have hp := poly7_le_exp_neg (show (0 : ℝ) ≤ 6 / 5 by norm_num)
        have hle_65 : (s : ℝ) * ((s : ℝ) + 1) / v ≤ 6 / 5 := by
          calc
            (s : ℝ) * ((s : ℝ) + 1) / v
              ≤ (s : ℝ) * ((s : ℝ) + 1) / (s : ℝ) ^ 2 :=
                div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hs_pos) hv_ge_s2
            _ = 1 + 1 / (s : ℝ) := by field_simp [hs_pos.ne']
            _ ≤ 1 + 1 / 5 := by linarith
            _ = 6 / 5 := by norm_num
        have hlexp : Real.exp (-(6 / 5 : ℝ)) ≤ Real.exp (-((s : ℝ) * ((s : ℝ) + 1)) / v) := by
          apply Real.exp_le_exp.mpr; rw [neg_div, neg_le_neg_iff]; exact hle_65
        have hnum : (0.301 : ℝ) ≤ 1 - (6 / 5 : ℝ) + (6 / 5) ^ 2 / 2 - (6 / 5) ^ 3 / 6 +
            (6 / 5) ^ 4 / 24 - (6 / 5) ^ 5 / 120 + (6 / 5) ^ 6 / 720 - (6 / 5) ^ 7 / 5040 := by
          norm_num
        linarith
      have hterm_shift : ∀ d ∈ Finset.Icc 1 (s - 1),
          Real.exp (-1 / (s : ℝ)) * Real.exp (-((d : ℝ) ^ 2) / (s : ℝ) ^ 2) ≤
            Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v) := fun d hd ↦ by
        rw [← Real.exp_add]
        apply Real.exp_le_exp.mpr
        have hd_le : (d : ℝ) ≤ (s : ℝ) := by
          exact_mod_cast le_trans (Finset.mem_Icc.mp hd).2 (Nat.sub_le s 1)
        have h1 : (d : ℝ) * ((d : ℝ) + 1) / v ≤ (d : ℝ) * ((d : ℝ) + 1) / (s : ℝ) ^ 2 :=
          div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hs_pos) hv_ge_s2
        have h2 : (d : ℝ) * ((d : ℝ) + 1) / (s : ℝ) ^ 2 ≤
            (d : ℝ) ^ 2 / (s : ℝ) ^ 2 + 1 / (s : ℝ) := by
          have hnum : (d : ℝ) * ((d : ℝ) + 1) ≤ (d : ℝ) ^ 2 + (s : ℝ) := by nlinarith
          have hnum2 : (d : ℝ) * ((d : ℝ) + 1) / (s : ℝ) ^ 2 ≤
              ((d : ℝ) ^ 2 + (s : ℝ)) / (s : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right hnum (by positivity)
          have hadd : ((d : ℝ) ^ 2 + (s : ℝ)) / (s : ℝ) ^ 2 =
              (d : ℝ) ^ 2 / (s : ℝ) ^ 2 + 1 / (s : ℝ) := by
            field_simp [hs_pos.ne']
          linarith
        rw [neg_div, neg_div, neg_div]
        linarith
      have hsplit_sum :
          ∑ d ∈ Finset.Icc 1 s, Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v) =
            (∑ d ∈ Finset.Icc 1 (s - 1), Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v)) +
              Real.exp (-((s : ℝ) * ((s : ℝ) + 1)) / v) := by
        have hIcc_eq : Finset.Icc 1 s = insert s (Finset.Icc 1 (s - 1)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc_eq, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega), add_comm]
      have hleft_riem := riemann_exp_sq_left_bound (by omega : 2 ≤ s)
      have hsub_ge :
          (0.818 : ℝ) * (26 / 35 - 1 / (s : ℝ)) ≤
            (1 / (s : ℝ)) *
              ∑ d ∈ Finset.Icc 1 (s - 1), Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v) := by
        have hsum_nn : 0 ≤ ∑ d ∈ Finset.Icc 1 (s - 1), Real.exp (-((d : ℝ) ^ 2) / (s : ℝ) ^ 2) :=
          Finset.sum_nonneg fun _ _ ↦ (Real.exp_pos _).le
        have hmul1 :
            (0.818 : ℝ) * (26 / 35 - 1 / (s : ℝ)) ≤
              Real.exp (-1 / (s : ℝ)) *
                ((1 / (s : ℝ)) *
                  ∑ d ∈ Finset.Icc 1 (s - 1), Real.exp (-((d : ℝ) ^ 2) / (s : ℝ) ^ 2)) := by
          by_cases hpos : 0 ≤ (26 / 35 : ℝ) - 1 / (s : ℝ)
          · exact mul_le_mul hexp_1s hleft_riem hpos (Real.exp_pos _).le
          · linarith [mul_nonneg (Real.exp_pos (-1 / (s : ℝ))).le
              (mul_nonneg (by positivity : 0 ≤ 1 / (s : ℝ)) hsum_nn)]
        have hmul2 :
            Real.exp (-1 / (s : ℝ)) *
                ((1 / (s : ℝ)) *
                  ∑ d ∈ Finset.Icc 1 (s - 1), Real.exp (-((d : ℝ) ^ 2) / (s : ℝ) ^ 2)) ≤
              (1 / (s : ℝ)) *
                ∑ d ∈ Finset.Icc 1 (s - 1), Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v) := by
          rw [mul_left_comm, Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum hterm_shift) (by positivity)
        exact hmul1.trans hmul2
      have hS_ge_half :
          (1 / 2 : ℝ) ≤
            (1 / (s : ℝ)) * ∑ d ∈ Finset.Icc 1 s, Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v) := by
        rw [hsplit_sum, mul_add]
        have hlast_ge : (0.301 : ℝ) * (1 / (s : ℝ)) ≤
            (1 / (s : ℝ)) * Real.exp (-((s : ℝ) * ((s : ℝ) + 1)) / v) := by
          rw [mul_comm (0.301 : ℝ)]
          exact mul_le_mul_of_nonneg_left hexp_11s (by positivity)
        linarith [hsub_ge, hlast_ge, hinv_s]
      have hsum_ge_s2 :
          (s : ℝ) / 2 ≤ ∑ d ∈ Finset.Icc 1 s, Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v) := by
        have := mul_le_mul_of_nonneg_left hS_ge_half hs_pos.le
        rw [← mul_assoc, mul_one_div_cancel hs_pos.ne', one_mul] at this
        linarith
      have hge1 :
          (0.975 : ℝ) ≤
            (1 / ((s : ℝ) + 1)) *
              (1 + 2 * ∑ d ∈ Finset.Icc 1 s, Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v)) := by
        have h1 : (1 : ℝ) + (s : ℝ) ≤
            1 + 2 * ∑ d ∈ Finset.Icc 1 s, Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v) := by
          linarith
        have h2 : (1 : ℝ) ≤ (1 / ((s : ℝ) + 1)) *
            (1 + 2 * ∑ d ∈ Finset.Icc 1 s, Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v)) := by
          calc
            (1 : ℝ) = (1 / ((s : ℝ) + 1)) * ((s : ℝ) + 1) := by
                field_simp [show (s : ℝ) + 1 ≠ 0 by linarith]
            _ ≤ (1 / ((s : ℝ) + 1)) *
                (1 + 2 * ∑ d ∈ Finset.Icc 1 s, Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v)) :=
                mul_le_mul_of_nonneg_left (by linarith) (by positivity)
        linarith
      exact hge1.trans hstep_s1
  have hfactor :
      p k + 2 * ∑ d ∈ Finset.Icc 1 s, p k * Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v) =
        p k * (1 + 2 * ∑ d ∈ Finset.Icc 1 s, Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v)) := by
    rw [← Finset.mul_sum]; ring
  have h1 :
      (0.39105 : ℝ) * (0.975 : ℝ) ≤
        (0.39105 : ℝ) * ((1 / √v) *
          (1 + 2 * ∑ d ∈ Finset.Icc 1 s, Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v))) :=
    mul_le_mul_of_nonneg_left hinner (by norm_num)
  have h2 :
      (0.39105 : ℝ) * ((1 / √v) *
          (1 + 2 * ∑ d ∈ Finset.Icc 1 s, Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v))) <
        p k * (1 + 2 * ∑ d ∈ Finset.Icc 1 s, Real.exp (-((d : ℝ) * ((d : ℝ) + 1)) / v)) := by
    rw [← mul_assoc, mul_one_div]; exact mul_lt_mul_of_pos_right hpk_gt (by positivity)
  linarith [hsum_le, hfactor, h1, h2]

/-- **Subsection 2.2** (`main.tex` lines 126–192): for all `n ≥ 40`
and `10 ≤ k ≤ n / 2`, `f_n(1) ≤ f_n(k)`. -/
theorem stdDevProb_one_le_of_forty_le_of_ten_le {n k : ℕ}
    (hn : 40 ≤ n) (hk10 : 10 ≤ k) (hk2 : 2 * k ≤ n) :
    stdDevProb n 1 (by omega) ≤ stdDevProb n k (by omega) := by
  have h1 := (stdDevProb_one_antitone hn).trans_lt stdDevProb_forty_one_lt
  have h2 := zero_point_three_eight_lt_stdDevProb hn hk10 hk2
  linarith

end Papers.arxiv_2503_15899
