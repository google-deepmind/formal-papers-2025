module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, June Duvivier, Pedro
   Espinosa, Michael Lucas, Steven J. Miller, Tiancheng Pan, Arman Rysmakhanov, Iana Vranesko,
   Ren Watson, Steven Zanetti, "Properties of Multidimensional Vector Zeckendorf
   Representations", arXiv:2510.15923, https://arxiv.org/abs/2510.15923. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.MeasureTheory.Measure.CharacteristicFunction.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Papers.arxiv_2510_15923.SummandMoments

import PaperLib.Analysis.Polynomial.RootLocation
import Mathlib.Analysis.Analytic.Polynomial
import Mathlib.Analysis.Complex.Exponential
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.MeasureTheory.Measure.LevyConvergence
import Mathlib.Probability.ProbabilityMassFunction.Integrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2510_15923.PerturbedCharPoly
import TauCeti.Analysis.Complex.Conformal.Rouche

/-!
# Gaussian Central Limit Theorem for $k$-bonacci Vector Summand Counts

This module completes the proof of Theorem 1.23 of
`main.tex` under standard Lean axioms, establishing weak convergence
of the standardized summand-count random variables $(K_n - \mu_n) / \sigma_n$ on
$D_n \setminus D_{n-1}$ (and $(X_n - \mu_n) / \sigma_n$ on $W_{n,k}$) to the standard normal
distribution `ProbabilityTheory.gaussianReal 0 1`, and packaging all parts of Theorem 1.23.

## Main declarations

- **Standardized random variables and laws**: `standardizedShellRV`, `standardizedWordRV`,
  `standardizedShellLaw`, `standardizedWordLaw`, `standardizedShellLaw_eq_standardizedWordLaw`.
- **Characteristic-function and weak convergence**: `tendsto_charFun_standardizedShellLaw`,
  `tendsto_charFun_standardizedWordLaw`, `tendsto_standardizedShellLaw_gaussianReal`,
  `tendsto_standardizedWordLaw_gaussianReal`, `tendstoInDistribution_standardizedShellRV`,
  `tendstoInDistribution_standardizedWordRV`.
- **Packaged Theorem 1.23**: `theorem_number_of_summands`.

## Source correspondence

Corresponds to Theorem 1.23 and Subsection 3.2 of `main.tex`.

## Formalization notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2510_15923

open Filter Asymptotics MeasureTheory ProbabilityTheory Metric Polynomial
open scoped Topology ENNReal NNReal Complex

/-! ### 1. Standardized Random Variables, Laws, and Polynomial Generating Sums -/

/-- Standardized summand-count random variable `(K_n(v) - \mu_n) / \sqrt{\sigma_n^2}` on the vector
shell `D_n \setminus D_{n-1}`. -/
def standardizedShellRV (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (v : ShellVec k hk n) : ℝ :=
  (shellSummandRV k hk n v - summandMean k hk n) / Real.sqrt (summandVar k hk n)

theorem standardizedShellRV_def (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (v : ShellVec k hk n) :
    standardizedShellRV k hk n v =
      (shellSummandRV k hk n v - summandMean k hk n) / Real.sqrt (summandVar k hk n) := by rfl

/-- Standardized ones-count random variable `(X_n(w) - \mu_n) / \sqrt{\sigma_n^2}` on `W_{n,k}`. -/
def standardizedWordRV (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (w : ValidWord n k) : ℝ :=
  (wordOnesRV n k w - summandMean k hk n) / Real.sqrt (summandVar k hk n)

theorem standardizedWordRV_def (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (w : ValidWord n k) :
    standardizedWordRV k hk n w =
      (wordOnesRV n k w - summandMean k hk n) / Real.sqrt (summandVar k hk n) := by rfl

@[simp] theorem standardizedWordRV_comp_wordEquiv {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    standardizedWordRV k hk n ∘ wordEquiv hk hn = standardizedShellRV k hk n := by
  ext v; simp [standardizedWordRV_def, standardizedShellRV_def, onesCount_wordEquiv]

private lemma measurable_standardizedShellRV (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    Measurable (standardizedShellRV k hk n) := Measurable.of_discrete

private lemma measurable_standardizedWordRV (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    Measurable (standardizedWordRV k hk n) := Measurable.of_discrete

/-- Pushforward probability law of `(K_n - \mu_n) / \sqrt{\sigma_n^2}` on `ℝ`. -/
def standardizedShellLaw (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : 1 ≤ n) : ProbabilityMeasure ℝ :=
  (shellProbMeasure k hk n hn).toProbabilityMeasure.map (standardizedShellRV k hk n)

theorem standardizedShellLaw_toMeasure {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (standardizedShellLaw k hk n hn : Measure ℝ) =
      (shellProbMeasure k hk n hn).map (standardizedShellRV k hk n) := by rfl

/-- Pushforward probability law of `(X_n - \mu_n) / \sqrt{\sigma_n^2}` on `ℝ`. -/
def standardizedWordLaw (k : ℕ) (hk : 2 ≤ k) (n : ℕ) (hn : 1 ≤ n) : ProbabilityMeasure ℝ :=
  (wordProbMeasure k hk n hn).toProbabilityMeasure.map (standardizedWordRV k hk n)

theorem standardizedWordLaw_toMeasure {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (standardizedWordLaw k hk n hn : Measure ℝ) =
      (wordProbMeasure k hk n hn).map (standardizedWordRV k hk n) := by rfl

/-- Exact equality of standardized laws between shell summand counts and valid-word weights. -/
@[simp] theorem standardizedShellLaw_eq_standardizedWordLaw {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    standardizedShellLaw k hk n hn = standardizedWordLaw k hk n hn := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [standardizedShellLaw_toMeasure, standardizedWordLaw_toMeasure,
    ← map_wordEquiv_shellProbMeasure hk hn,
    Measure.map_map (measurable_standardizedWordRV k hk n) Measurable.of_discrete,
    standardizedWordRV_comp_wordEquiv hk hn]

private def evalYC (u : ℂ) : PowerSeries (Polynomial ℝ) →+* PowerSeries ℂ :=
  PowerSeries.map ((Polynomial.aeval u).toRingHom)

private lemma evalYC_bivarX (u : ℂ) : evalYC u bivarX = PowerSeries.X := by
  simp [evalYC, bivarX_def]

private lemma evalYC_bivarY (u : ℂ) : evalYC u bivarY = PowerSeries.C u := by
  ext n; cases n <;> simp [evalYC, bivarY_def]

private def wordGenSum (k n : ℕ) (u : ℂ) : ℂ :=
  ∑ w : ValidWord n k, u ^ w.onesCount

private def deltaSeriesC (k : ℕ) (u : ℂ) : PowerSeries ℂ :=
  1 - ∑ j ∈ Finset.Icc 1 k, PowerSeries.C (u ^ (j - 1)) * PowerSeries.X ^ j

private def numPolyC (k : ℕ) (u : ℂ) : ℂ[X] :=
  ∑ j ∈ Finset.Icc 1 (k - 1), C (u ^ j) * X ^ j

private lemma coe_sum_polyC {ι : Type*} (s : Finset ι) (f : ι → ℂ[X]) :
    ((∑ i ∈ s, f i : ℂ[X]) : PowerSeries ℂ) = ∑ i ∈ s, (f i : PowerSeries ℂ) :=
  map_sum Polynomial.coeToPowerSeries.ringHom f s

private lemma evalYC_deltaBivar (k : ℕ) (u : ℂ) :
    evalYC u (DeltaBivar k) = deltaSeriesC k u := by
  rw [DeltaBivar_def, deltaSeriesC, map_sub, map_one, map_sum]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_mul, map_pow, map_pow, evalYC_bivarX, evalYC_bivarY, ← map_pow, mul_comm]

private lemma evalYC_runSum (k : ℕ) (u : ℂ) :
    evalYC u (∑ j ∈ Finset.Icc 1 (k - 1), (bivarX * bivarY) ^ j) =
      (numPolyC k u : PowerSeries ℂ) := by
  rw [numPolyC, map_sum, coe_sum_polyC]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [mul_pow, map_mul, map_pow, map_pow, evalYC_bivarX, evalYC_bivarY, ← map_pow, mul_comm,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X]

private lemma coeff_evalYC_fixedFirstGF (k n : ℕ) (u : ℂ) :
    PowerSeries.coeff n (evalYC u (fixedFirstGF k)) = wordGenSum k n u := by
  classical
  simp only [evalYC, PowerSeries.coeff_map, fixedFirstGF_def, PowerSeries.coeff_mk, map_sum]
  have hpart : ∀ m ∈ Finset.Icc 1 n,
      (Polynomial.aeval u).toRingHom (Polynomial.monomial m (fixedWordCount k n m : ℝ)) =
        ∑ w ∈ Finset.univ.filter (fun w : ValidWord n k ↦ w.onesCount = m), u ^ w.onesCount := by
    intro m _; change aeval u (Polynomial.monomial m (fixedWordCount k n m : ℝ)) = _
    rw [aeval_monomial, map_natCast, Finset.sum_congr rfl fun w hw ↦ by
      rw [(Finset.mem_filter.mp hw).2], Finset.sum_const, nsmul_eq_mul]; congr 1
    exact_mod_cast (by rw [fixedWordCount_def, Nat.card_eq_fintype_card, Fintype.card_subtype] :
      fixedWordCount k n m = (Finset.univ.filter fun w : ValidWord n k ↦ w.onesCount = m).card)
  rw [Finset.sum_congr rfl hpart, ← Finset.sum_biUnion
    (fun m₁ _ m₂ _ hne ↦ Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ hne (h1.symm.trans h2))]
  have hunion : (Finset.Icc 1 n).biUnion
      (fun m ↦ Finset.univ.filter fun w : ValidWord n k ↦ w.onesCount = m) = Finset.univ := by
    ext w; simp only [Finset.mem_biUnion, Finset.mem_Icc, Finset.mem_filter, Finset.mem_univ,
      true_and, iff_true]; refine ⟨w.onesCount, ⟨?_, ?_⟩, rfl⟩
    · obtain ⟨⟨h0, hw0⟩, _⟩ := isValidWord_iff.mp w.2; rw [ValidWord.onesCount_def]
      have hge := Finset.single_le_sum (f := fun i : Fin n ↦ (w.1 i).1)
        (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ (⟨0, h0⟩ : Fin n))
      simpa [hw0] using hge
    · rw [ValidWord.onesCount_def]
      simpa using (Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
        (by have := (w.1 i).2; omega : (w.1 i).1 ≤ 1))
  rw [hunion, wordGenSum]

private lemma wordGenSum_one (k n : ℕ) :
    wordGenSum k n 1 = ((PowerSeries.coeff (R := ℝ) n (seriesAk k) : ℝ) : ℂ) := by
  rw [wordGenSum, Finset.sum_congr rfl fun _ _ ↦ one_pow _, Finset.sum_const, Finset.card_univ,
    nsmul_eq_mul, mul_one, coeff_seriesAk_eq_card]; exact_mod_cast rfl

private lemma constantCoeff_deltaSeriesC (k : ℕ) (u : ℂ) :
    PowerSeries.constantCoeff (deltaSeriesC k u) = 1 := by
  rw [deltaSeriesC, map_sub, map_one, map_sum, Finset.sum_eq_zero fun j hj ↦ by
    have := (Finset.mem_Icc.mp hj).1
    rw [show j = (j - 1) + 1 by omega, pow_succ, ← mul_assoc, map_mul,
      PowerSeries.constantCoeff_X, mul_zero], sub_zero]

private lemma wordGenSum_eq_coeff_mul_inv {k : ℕ} (hk : 1 ≤ k) (n : ℕ) (u : ℂ) :
    wordGenSum k n u =
      PowerSeries.coeff n ((numPolyC k u : PowerSeries ℂ) * (deltaSeriesC k u)⁻¹) := by
  rw [← coeff_evalYC_fixedFirstGF]
  have h := congrArg (evalYC u) (fixedFirstGF_mul_deltaBivar hk)
  rw [map_mul, evalYC_deltaBivar, evalYC_runSum] at h
  have hinv := PowerSeries.mul_inv_cancel (deltaSeriesC k u)
    (by rw [constantCoeff_deltaSeriesC]; exact one_ne_zero)
  rw [show evalYC u (fixedFirstGF k) = (numPolyC k u : PowerSeries ℂ) * (deltaSeriesC k u)⁻¹ by
    linear_combination (deltaSeriesC k u)⁻¹ * h - evalYC u (fixedFirstGF k) * hinv]

private lemma charFun_standardizedWordLaw_eq {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (hvar : 0 < summandVar k hk n) (t : ℝ) :
    let θ := t / Real.sqrt (summandVar k hk n)
    charFun (standardizedWordLaw k hk n hn : Measure ℝ) t =
      Complex.exp (-(θ : ℂ) * (summandMean k hk n : ℂ) * Complex.I) *
        wordGenSum k n (Complex.exp ((θ : ℂ) * Complex.I)) / wordGenSum k n 1 := by
  intro θ
  have hσ : 0 < Real.sqrt (summandVar k hk n) := Real.sqrt_pos.mpr hvar
  have hcard_ne : (Fintype.card (ValidWord n k) : ℂ) ≠ 0 := by
    exact_mod_cast (show 0 < Fintype.card (ValidWord n k) by
      rw [card_validWord hk hn]; exact sub_kbonacciNat_pos hk hn).ne'
  rw [standardizedWordLaw_toMeasure, charFun_apply_real,
    integral_map (measurable_standardizedWordRV k hk n).aemeasurable (by fun_prop),
    integral_fintype .of_finite]
  have hterm : ∀ w : ValidWord n k,
      ((wordProbMeasure k hk n hn).real {w}) •
        Complex.exp ((t : ℂ) * (standardizedWordRV k hk n w : ℂ) * Complex.I) =
      ((Fintype.card (ValidWord n k) : ℂ)⁻¹ *
        Complex.exp (-(θ : ℂ) * (summandMean k hk n : ℂ) * Complex.I)) *
        (Complex.exp ((θ : ℂ) * Complex.I)) ^ w.onesCount := fun w ↦ by
    rw [wordProbMeasure_real_apply, Nat.card_unique, Nat.cast_one, one_div, Complex.real_smul,
      Complex.ofReal_inv, Complex.ofReal_natCast, standardizedWordRV_def, wordOnesRV_def,
      ← Complex.exp_nat_mul]; push_cast
    rw [mul_assoc ((Fintype.card (ValidWord n k) : ℂ)⁻¹), ← Complex.exp_add]; congr 2
    have hθ : (t : ℂ) / (Real.sqrt (summandVar k hk n) : ℂ) = (θ : ℂ) := by
      dsimp [θ]; push_cast; rfl
    have hsc : (Real.sqrt (summandVar k hk n) : ℂ) ≠ 0 := by exact_mod_cast hσ.ne'
    calc (t : ℂ) * (((w.onesCount : ℂ) - (summandMean k hk n : ℂ)) /
            (Real.sqrt (summandVar k hk n) : ℂ)) * Complex.I
        = ((t : ℂ) / (Real.sqrt (summandVar k hk n) : ℂ)) *
            ((w.onesCount : ℂ) - (summandMean k hk n : ℂ)) * Complex.I := by field_simp [hsc]
      _ = -(θ : ℂ) * (summandMean k hk n : ℂ) * Complex.I +
            (w.onesCount : ℂ) * ((θ : ℂ) * Complex.I) := by rw [hθ]; ring
  rw [Finset.sum_congr rfl fun w _ ↦ hterm w, ← Finset.mul_sum, ← wordGenSum,
    wordGenSum_one, coeff_seriesAk_eq_card, Complex.ofReal_natCast]
  field_simp [hcard_ne]

/-! ### 2. Rouché Subdominant Root Separation and Quasi-Powers Asymptotics -/

private lemma continuousAt_finset_sum_aux {ι : Type*} (s : Finset ι) {f : ι → ℂ → ℂ} {a : ℂ}
    (hf : ∀ i ∈ s, ContinuousAt (f i) a) : ContinuousAt (fun u ↦ ∑ i ∈ s, f i u) a := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert i s hi ih =>
    simp_rw [Finset.sum_insert hi]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma tendsto_poly_mul_pow_zero (d : ℕ) (shift : ℕ) {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    Tendsto (fun n : ℕ ↦ ((n + shift : ℕ) : ℝ) ^ d * r ^ n) atTop (nhds 0) := by
  have h1 := ((tendsto_pow_const_mul_const_pow_of_lt_one d hr0.le hr1).comp
    (tendsto_add_atTop_nat shift)).div_const (r ^ shift)
  rw [zero_div] at h1
  refine h1.congr fun n ↦ ?_
  simp only [Function.comp_apply, pow_add, mul_div_assoc]
  rw [div_self (pow_ne_zero shift hr0.ne'), mul_one]

private lemma subdom_root_norm_le {k : ℕ} (hk : 2 ≤ k) {z : ℂ}
    (hz : aeval z (kbonacciCharPoly k) = 0) (hne : z ≠ (kbonacciDomRoot k : ℂ)) :
    ‖z‖ ≤ subdomModulus hk := by
  have hord := kbonacciOrderedRoots_spec hk
  obtain ⟨h0_eq, _, _⟩ := orderedRoots_dom_and_subdom hk hord.1 hord.2.1 hord.2.2
  have himg : Finset.univ.image (kbonacciOrderedRoots hk) =
      ((kbonacciCharPoly k).aroots ℂ).toFinset := Finset.eq_of_subset_of_card_le
    (fun w hw ↦ by
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
      exact Multiset.mem_toFinset.mpr (mem_aroots.mpr
        ⟨(monic_kbonacciCharPoly k).ne_zero, hord.2.1 i⟩))
    (by rw [Finset.card_image_of_injective _ hord.1, Finset.card_fin,
      card_aroots_toFinset_kbonacciCharPoly hk])
  obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (himg ▸ Multiset.mem_toFinset.mpr
    (mem_aroots.mpr ⟨(monic_kbonacciCharPoly k).ne_zero, hz⟩))
  have hi1 : (⟨1, hk⟩ : Fin k) ≤ i := by
    by_contra hlt
    have hlt' : i.val < 1 := by simpa [Fin.le_iff_val_le_val] using hlt
    have hi0 : i = ⟨0, by omega⟩ := Fin.ext (Nat.lt_one_iff.mp hlt')
    exact hne (by rw [← hi, hi0, h0_eq])
  rw [subdomModulus_def, ← hi]; exact hord.2.2 ⟨1, hk⟩ i hi1

private def prodLinearPS (M : Multiset ℂ) : PowerSeries ℂ :=
  (M.map fun α ↦ 1 - PowerSeries.C α * PowerSeries.X).prod

private lemma constantCoeff_prodLinearPS (M : Multiset ℂ) :
    PowerSeries.constantCoeff (prodLinearPS M) = 1 := by
  induction M using Multiset.induction_on with
  | empty => simp [prodLinearPS]
  | cons a M ih =>
    have hps : prodLinearPS (a ::ₘ M) =
        (1 - PowerSeries.C a * PowerSeries.X) * prodLinearPS M := by
      simp [prodLinearPS]
    rw [hps]; simp [ih]

private lemma coeff_prodLinearPS_eq_coeff_poly (M : Multiset ℂ) :
    ∀ n : ℕ, PowerSeries.coeff n (prodLinearPS M) =
      if n ≤ M.card then ((M.map fun α ↦ X - C α).prod).coeff (M.card - n) else 0 := by
  induction M using Multiset.induction_on with
  | empty => intro n; cases n <;> simp [prodLinearPS]
  | cons a M ih =>
    intro n; set q : ℂ[X] := (M.map fun α ↦ X - C α).prod
    have hps : prodLinearPS (a ::ₘ M) =
        (1 - PowerSeries.C a * PowerSeries.X) * prodLinearPS M := by
      simp [prodLinearPS]
    have hpoly : ((a ::ₘ M).map fun α ↦ X - C α).prod = (X - C a) * q := by simp [q]
    have hcard : (a ::ₘ M).card = M.card + 1 := Multiset.card_cons a M
    rw [hps, sub_mul, one_mul, map_sub, hpoly, hcard]
    rcases n with _ | n
    · have hq_monic : q.Monic := monic_multiset_prod_of_monic M (fun α ↦ X - C α)
        (fun α _ ↦ monic_X_sub_C α)
      have hm : ((X - C a) * q).Monic := (monic_X_sub_C a).mul hq_monic
      have hdeg : ((X - C a) * q).natDegree = M.card + 1 := by
        rw [(monic_X_sub_C a).natDegree_mul hq_monic, natDegree_X_sub_C,
          natDegree_multiset_prod_of_monic _ (fun p hp ↦ by
            obtain ⟨α, _, rfl⟩ := Multiset.mem_map.mp hp; exact monic_X_sub_C α)]
        simp [add_comm]
      simp only [Nat.zero_le, ↓reduceIte, Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff,
        map_mul, PowerSeries.constantCoeff_X, mul_zero, constantCoeff_prodLinearPS]
      rw [← hdeg, ← hm.coeff_natDegree]; ring
    · rw [mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul, ih (n + 1), ih n]
      by_cases hle : n + 1 ≤ M.card + 1
      · rw [ite_eq_left hle, show M.card + 1 - (n + 1) = M.card - n by omega,
          sub_mul, coeff_sub, coeff_C_mul]
        by_cases hle' : n + 1 ≤ M.card
        · rw [ite_eq_left hle', ite_eq_left (by omega : n ≤ M.card),
            show M.card - n = (M.card - (n + 1)) + 1 by omega, coeff_X_mul]
        · have heq : n = M.card := by omega
          subst heq
          rw [ite_eq_right (by omega), ite_eq_left le_rfl, Nat.sub_self, coeff_X_mul_zero, zero_sub]
      · rw [ite_eq_right hle, ite_eq_right (by omega), ite_eq_right (by omega), mul_zero, sub_zero]

private lemma deltaSeriesC_eq_prodLinearPS (k : ℕ) (u : ℂ) :
    deltaSeriesC k u = prodLinearPS (charPolyC k u).roots := by
  have hcard : (charPolyC k u).roots.card = k := by
    rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_charPolyC]
  have hprod : charPolyC k u = ((charPolyC k u).roots.map fun α ↦ X - C α).prod :=
    (IsAlgClosed.splits (charPolyC k u)).eq_prod_roots_of_monic (monic_charPolyC k u)
  ext n; rw [coeff_prodLinearPS_eq_coeff_poly, ← hprod, hcard]
  rcases n with _ | n
  · rw [ite_eq_left (Nat.zero_le k), Nat.sub_zero, PowerSeries.coeff_zero_eq_constantCoeff,
      constantCoeff_deltaSeriesC]
    have hc := (monic_charPolyC k u).coeff_natDegree
    rw [natDegree_charPolyC] at hc; exact hc.symm
  · by_cases hle : n + 1 ≤ k
    · rw [ite_eq_left hle, deltaSeriesC, map_sub, PowerSeries.coeff_one,
        ite_eq_right (by omega), zero_sub, map_sum, charPolyC_def, coeff_sub, coeff_X_pow,
        ite_eq_right (by omega), zero_sub]
      have hsum_coeff : (∑ j ∈ Finset.range k, C (u ^ j) * (X : ℂ[X]) ^ (k - 1 - j)).coeff
          (k - (n + 1)) = ∑ j ∈ Finset.range k,
            (C (u ^ j) * (X : ℂ[X]) ^ (k - 1 - j)).coeff (k - (n + 1)) :=
        map_sum (Polynomial.lcoeff ℂ (k - (n + 1))) _ _
      rw [hsum_coeff]; congr 1
      have hL : ∑ j ∈ Finset.Icc 1 k, PowerSeries.coeff (n + 1)
          (PowerSeries.C (u ^ (j - 1)) * PowerSeries.X ^ j) = u ^ n := by
        rw [Finset.sum_eq_single (n + 1) (fun j _ hne ↦ by
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right hne.symm, mul_zero])
          (fun h ↦ absurd (Finset.mem_Icc.mpr ⟨by omega, hle⟩) h)]
        rw [Nat.add_sub_cancel, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow,
          ite_eq_left rfl, mul_one]
      have hR : ∑ j ∈ Finset.range k,
          (C (u ^ j) * (X : ℂ[X]) ^ (k - 1 - j)).coeff (k - (n + 1)) = u ^ n := by
        rw [Finset.sum_eq_single n (fun j hj hne ↦ by
          have := Finset.mem_range.mp hj
          rw [coeff_C_mul, coeff_X_pow, ite_eq_right (by omega), mul_zero])
          (fun h ↦ absurd (Finset.mem_range.mpr (by omega)) h)]
        rw [coeff_C_mul, coeff_X_pow, ite_eq_left (by omega), mul_one]
      rw [hL, hR]
    · rw [ite_eq_right hle, deltaSeriesC, map_sub, PowerSeries.coeff_one,
        ite_eq_right (by omega), zero_sub, map_sum, Finset.sum_eq_zero fun j hj ↦ by
          have := (Finset.mem_Icc.mp hj).2
          rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow, ite_eq_right (by omega), mul_zero],
        neg_zero]

private lemma inv_one_sub_C_mul_X (α : ℂ) :
    (1 - PowerSeries.C α * PowerSeries.X)⁻¹ = PowerSeries.mk fun j ↦ α ^ j := by
  have h1 : (1 - PowerSeries.C α * PowerSeries.X) * PowerSeries.mk (fun j ↦ α ^ j) = 1 := by
    ext n; rcases n with _ | n
    · simp
    · rw [sub_mul, one_mul, map_sub, mul_assoc, PowerSeries.coeff_C_mul,
        PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_mk, PowerSeries.coeff_mk,
        PowerSeries.coeff_one, ite_eq_right (by omega), pow_succ', sub_self]
  have hinv := PowerSeries.mul_inv_cancel (1 - PowerSeries.C α * PowerSeries.X) (by simp)
  linear_combination (1 - PowerSeries.C α * PowerSeries.X)⁻¹ * h1.symm +
    PowerSeries.mk (fun j ↦ α ^ j) * hinv

private lemma norm_coeff_inv_prodLinearPS_le {ρ₀ : ℝ} (hρ₀ : 0 ≤ ρ₀) :
    ∀ S : Multiset ℂ, (∀ α ∈ S, ‖α‖ ≤ ρ₀) → ∀ m : ℕ,
      ‖PowerSeries.coeff m (prodLinearPS S)⁻¹‖ ≤ ((m : ℝ) + 1) ^ S.card * ρ₀ ^ m := by
  intro S; induction S using Multiset.induction_on with
  | empty =>
    intro _ m; simp only [prodLinearPS, Multiset.map_zero, Multiset.prod_zero, inv_one,
      Multiset.card_zero, pow_zero, one_mul, PowerSeries.coeff_one]
    split_ifs with h
    · subst h; simp
    · simp [pow_nonneg hρ₀ m]
  | cons a S ih =>
    intro hS m
    have ha : ‖a‖ ≤ ρ₀ := hS a (Multiset.mem_cons_self a S)
    have hS' : ∀ α ∈ S, ‖α‖ ≤ ρ₀ := fun α hα ↦ hS α (Multiset.mem_cons_of_mem hα)
    have hinv_eq : (prodLinearPS (a ::ₘ S))⁻¹ =
        (1 - PowerSeries.C a * PowerSeries.X)⁻¹ * (prodLinearPS S)⁻¹ := by
      have h1 := PowerSeries.mul_inv_cancel (1 - PowerSeries.C a * PowerSeries.X) (by simp)
      have h2 := PowerSeries.mul_inv_cancel (prodLinearPS S)
        (by rw [constantCoeff_prodLinearPS]; exact one_ne_zero)
      have h3 := PowerSeries.mul_inv_cancel (prodLinearPS (a ::ₘ S))
        (by rw [constantCoeff_prodLinearPS]; exact one_ne_zero)
      have hmul : prodLinearPS (a ::ₘ S) =
          (1 - PowerSeries.C a * PowerSeries.X) * prodLinearPS S := by
        simp [prodLinearPS]
      have hprod : prodLinearPS (a ::ₘ S) *
          ((1 - PowerSeries.C a * PowerSeries.X)⁻¹ * (prodLinearPS S)⁻¹) = 1 := by
        rw [hmul]; linear_combination (prodLinearPS S * (prodLinearPS S)⁻¹) * h1 + h2
      linear_combination (prodLinearPS (a ::ₘ S))⁻¹ * hprod.symm +
        ((1 - PowerSeries.C a * PowerSeries.X)⁻¹ * (prodLinearPS S)⁻¹) * h3
    rw [hinv_eq, inv_one_sub_C_mul_X, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (PowerSeries.mk fun l ↦ a ^ l) *
          PowerSeries.coeff j (prodLinearPS S)⁻¹), Multiset.card_cons]
    simp_rw [PowerSeries.coeff_mk]
    calc ‖∑ i ∈ Finset.range (m + 1), a ^ i * PowerSeries.coeff (m - i) (prodLinearPS S)⁻¹‖
        ≤ ∑ i ∈ Finset.range (m + 1), ‖a‖ ^ i * ‖PowerSeries.coeff (m - i) (prodLinearPS S)⁻¹‖ :=
          (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by rw [norm_mul, norm_pow])
      _ ≤ ∑ i ∈ Finset.range (m + 1), ρ₀ ^ i * (((m - i : ℕ) : ℝ) + 1) ^ S.card * ρ₀ ^ (m - i) :=
          Finset.sum_le_sum fun i _ ↦ by
            rw [mul_assoc]
            exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) ha i) (ih hS' (m - i))
              (norm_nonneg _) (pow_nonneg hρ₀ i)
      _ ≤ ∑ _i ∈ Finset.range (m + 1), ((m : ℝ) + 1) ^ S.card * ρ₀ ^ m :=
          Finset.sum_le_sum fun i hi ↦ by
            have hi_le : i ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
            have hmi : ((m - i : ℕ) : ℝ) + 1 ≤ (m : ℝ) + 1 := by
              have : ((m - i : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m i
              linarith
            have hp : ρ₀ ^ i * ρ₀ ^ (m - i) = ρ₀ ^ m := by rw [← pow_add, Nat.add_sub_of_le hi_le]
            calc ρ₀ ^ i * (((m - i : ℕ) : ℝ) + 1) ^ S.card * ρ₀ ^ (m - i)
                = (((m - i : ℕ) : ℝ) + 1) ^ S.card * (ρ₀ ^ i * ρ₀ ^ (m - i)) := by ring
              _ ≤ ((m : ℝ) + 1) ^ S.card * ρ₀ ^ m := by rw [hp]; gcongr
      _ = ((m : ℝ) + 1) ^ (S.card + 1) * ρ₀ ^ m := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one,
            pow_succ']; ring

private lemma exists_subdom_root_bound {k : ℕ} (hk : 2 ≤ k) :
    let ρ₀ : ℝ := (1 + subdomModulus hk) / 2
    ∃ δ_r > 0, δ_r ≤ domRootDelta hk ∧
      ∀ u ∈ closedBall (1 : ℂ) δ_r,
        ∀ α ∈ (charPolyC k u).roots.erase (domRootPerturbed k hk u), ‖α‖ < ρ₀ := by
  intro ρ₀; obtain ⟨hρ_pos, hρ_lt1⟩ := subdomModulus_mem_Ioo hk
  have hρ₀_gt : subdomModulus hk < ρ₀ := by dsimp [ρ₀]; linarith
  have hρ₀_lt1 : ρ₀ < 1 := by dsimp [ρ₀]; linarith
  have hρ₀_pos : 0 < ρ₀ := hρ_pos.trans hρ₀_gt
  have hno_root_sph : ∀ z ∈ sphere (0 : ℂ) ρ₀, (charPolyC k 1).eval z ≠ 0 := fun z hz h0 ↦ by
    have hnz : ‖z‖ = ρ₀ := mem_sphere_zero_iff_norm.mp hz
    rw [charPolyC_one, eval_map, ← aeval_def] at h0
    by_cases hdom : z = (kbonacciDomRoot k : ℂ)
    · rw [hdom, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (kbonacciDomRoot_pos hk)] at hnz
      linarith [one_lt_kbonacciDomRoot hk]
    · linarith [subdom_root_norm_le hk h0 hdom]
  obtain ⟨z₀, hz₀, hmin⟩ := (isCompact_sphere (0 : ℂ) ρ₀).exists_isMinOn
    (NormedSpace.sphere_nonempty.mpr hρ₀_pos.le) ((charPolyC k 1).continuous.norm.continuousOn)
  set m₀ : ℝ := ‖(charPolyC k 1).eval z₀‖
  have hm₀_pos : 0 < m₀ := norm_pos_iff.mpr (hno_root_sph z₀ hz₀)
  set δ_r : ℝ := min (domRootDelta hk) (m₀ / (2 * (k : ℝ) * (3 : ℝ) ^ k + 1))
  refine ⟨δ_r, lt_min (domRootDelta_pos hk) (by positivity), min_le_left _ _, fun u hu α hα ↦ ?_⟩
  have hu_delta : u ∈ closedBall (1 : ℂ) (domRootDelta hk) :=
    closedBall_subset_closedBall (min_le_left _ _) hu
  have hu_dist : ‖u - 1‖ ≤ δ_r := by simpa [dist_eq_norm] using mem_closedBall.mp hu
  have hu_le1 : ‖u - 1‖ ≤ 1 := hu_dist.trans ((min_le_left _ _).trans (domRootDelta_le_one hk))
  have hrouche : (∑ᶠ z ∈ ball (0 : ℂ) ρ₀, analyticOrderNatAt (fun w ↦ (charPolyC k 1).eval w) z) =
      ∑ᶠ z ∈ ball (0 : ℂ) ρ₀, analyticOrderNatAt (fun w ↦ (charPolyC k u).eval w) z := by
    have hf : AnalyticOnNhd ℂ (fun w ↦ (charPolyC k 1).eval w) (closedBall 0 ρ₀) :=
      (AnalyticOnNhd.eval_polynomial (charPolyC k 1)).mono (Set.subset_univ _)
    have hg : AnalyticOnNhd ℂ (fun w ↦ (charPolyC k u - charPolyC k 1).eval w) (closedBall 0 ρ₀) :=
      (AnalyticOnNhd.eval_polynomial _).mono (Set.subset_univ _)
    have hfg : (fun w ↦ (charPolyC k 1).eval w + (charPolyC k u - charPolyC k 1).eval w) =
        fun w ↦ (charPolyC k u).eval w := by funext w; simp
    rw [← hfg]; refine TauCeti.rouche_add hf hg fun z hz ↦ ?_
    have hnz : ‖z‖ = ρ₀ := mem_sphere_zero_iff_norm.mp hz
    have hsub : (charPolyC k u - charPolyC k 1).eval z =
        ∑ j ∈ Finset.range k, (1 - u ^ j) * z ^ (k - 1 - j) := by
      simp only [eval_sub, eval_charPolyC, one_pow, one_mul]
      rw [show z ^ k - ∑ j ∈ Finset.range k, u ^ j * z ^ (k - 1 - j) -
        (z ^ k - ∑ j ∈ Finset.range k, z ^ (k - 1 - j)) =
        (∑ j ∈ Finset.range k, z ^ (k - 1 - j)) -
          ∑ j ∈ Finset.range k, u ^ j * z ^ (k - 1 - j) by ring,
        ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hle_m : ‖(charPolyC k u - charPolyC k 1).eval z‖ < m₀ := by
      rw [hsub]
      calc ‖∑ j ∈ Finset.range k, (1 - u ^ j) * z ^ (k - 1 - j)‖
          ≤ ∑ j ∈ Finset.range k, ‖u ^ j - 1‖ * ‖z‖ ^ (k - 1 - j) :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun _ _ ↦ by
              rw [norm_mul, norm_sub_rev, norm_pow])
        _ ≤ ∑ _j ∈ Finset.range k, ((3 : ℝ) ^ k * ‖u - 1‖) * 1 :=
            Finset.sum_le_sum fun j hj ↦ mul_le_mul
              ((norm_pow_sub_one_le hu_le1 j).trans (mul_le_mul_of_nonneg_right
                (pow_le_pow_right₀ (by norm_num) (Finset.mem_range.mp hj).le) (norm_nonneg _)))
              (by rw [hnz]; exact pow_le_one₀ hρ₀_pos.le hρ₀_lt1.le) (by positivity) (by positivity)
        _ = (k : ℝ) * (3 : ℝ) ^ k * ‖u - 1‖ := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ (k : ℝ) * (3 : ℝ) ^ k * (m₀ / (2 * (k : ℝ) * (3 : ℝ) ^ k + 1)) :=
            mul_le_mul_of_nonneg_left (hu_dist.trans (min_le_right _ _)) (by positivity)
        _ < m₀ := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith [show (0 : ℝ) < (k : ℝ) * (3 : ℝ) ^ k by positivity]
    exact hle_m.trans_le (hmin hz)
  rw [Polynomial.finsum_analyticOrderNatAt_eval_ball (charPolyC_ne_zero k 1) 0 ρ₀,
    Polynomial.finsum_analyticOrderNatAt_eval_ball (charPolyC_ne_zero k u) 0 ρ₀] at hrouche
  have h1_card : ((charPolyC k 1).roots.filter fun z ↦ dist z 0 < ρ₀).card = k - 1 := by
    have htot : (charPolyC k 1).roots.card = k := by
      rw [IsAlgClosed.card_roots_eq_natDegree, natDegree_charPolyC]
    have hlam_mem : (kbonacciDomRoot k : ℂ) ∈ (charPolyC k 1).roots :=
      (mem_roots (charPolyC_ne_zero k 1)).mpr (eval_charPolyC_one_domRoot hk)
    have herase : ((charPolyC k 1).roots.erase (kbonacciDomRoot k : ℂ)).filter
        (fun z ↦ dist z 0 < ρ₀) = (charPolyC k 1).roots.erase (kbonacciDomRoot k : ℂ) := by
      refine Multiset.filter_eq_self.mpr fun z hz ↦ ?_
      rw [dist_zero_right]
      have hz_root : aeval z (kbonacciCharPoly k) = 0 := by
        have h := (mem_roots (charPolyC_ne_zero k 1)).mp (Multiset.mem_of_mem_erase hz)
        rw [IsRoot.def, charPolyC_one, eval_map, ← aeval_def] at h; exact h
      have hnodup : (charPolyC k 1).roots.Nodup := by
        simpa [charPolyC_one, aroots_def] using nodup_aroots_kbonacciCharPoly hk
      have hne : z ≠ (kbonacciDomRoot k : ℂ) := fun heq ↦
        (Multiset.nodup_iff_count_le_one.mp hnodup (kbonacciDomRoot k : ℂ)).not_gt (by
          have h1 := Multiset.count_pos.mpr (heq ▸ hz)
          rw [Multiset.count_erase_self] at h1; omega)
      exact (subdom_root_norm_le hk hz_root hne).trans_lt hρ₀_gt
    have hsplit : (charPolyC k 1).roots = (kbonacciDomRoot k : ℂ) ::ₘ
        (charPolyC k 1).roots.erase (kbonacciDomRoot k : ℂ) := (Multiset.cons_erase hlam_mem).symm
    have hnot : ¬ dist (kbonacciDomRoot k : ℂ) (0 : ℂ) < ρ₀ := by
      rw [dist_zero_right, Complex.norm_real, Real.norm_eq_abs,
        abs_of_pos (kbonacciDomRoot_pos hk)]; linarith [one_lt_kbonacciDomRoot hk]
    rw [hsplit, Multiset.filter_cons, ite_eq_right hnot, zero_add, herase,
      Multiset.card_erase_of_mem hlam_mem, htot, Nat.pred_eq_sub_one]
  obtain ⟨hr_eval, _, hr_gt1⟩ := domRootPerturbed_spec hk hu_delta
  have hr_mem : domRootPerturbed k hk u ∈ (charPolyC k u).roots :=
    (mem_roots (charPolyC_ne_zero k u)).mpr hr_eval
  set Su := (charPolyC k u).roots.erase (domRootPerturbed k hk u)
  have hSu_card : Su.card = k - 1 := by
    dsimp [Su]
    rw [Multiset.card_erase_of_mem hr_mem, IsAlgClosed.card_roots_eq_natDegree,
      natDegree_charPolyC, Nat.pred_eq_sub_one]
  have hfilt_Su : (Su.filter fun z ↦ dist z 0 < ρ₀).card = Su.card := by
    have hsplit : (charPolyC k u).roots = domRootPerturbed k hk u ::ₘ Su :=
      (Multiset.cons_erase hr_mem).symm
    have hnot : ¬ dist (domRootPerturbed k hk u) (0 : ℂ) < ρ₀ := by
      rw [dist_zero_right]; linarith
    have hfilt := hrouche.symm.trans h1_card
    rw [hsplit, Multiset.filter_cons, ite_eq_right hnot, zero_add] at hfilt
    rw [hfilt, hSu_card]
  have hSu_eq : Su.filter (fun z ↦ dist z 0 < ρ₀) = Su :=
    Multiset.eq_of_le_of_card_le (Multiset.filter_le _ _) hfilt_Su.ge
  have hmem : α ∈ Su.filter (fun z ↦ dist z 0 < ρ₀) := by rw [hSu_eq]; exact hα
  simpa [dist_zero_right] using (Multiset.mem_filter.mp hmem).2

private lemma exists_quasiPowers_approx {k : ℕ} (hk : 2 ≤ k) :
    let ρ₀ : ℝ := (1 + subdomModulus hk) / 2
    let A₀ : ℝ := kbonacciBinetCoeff k * (kbonacciDomRoot k - 1)
    ∃ δ₄ M_qp : ℝ, 0 < δ₄ ∧ δ₄ ≤ domRootDelta hk ∧ 0 < M_qp ∧
      ∃ c_u : ℂ → ℂ, ContinuousAt c_u 1 ∧ c_u 1 = (A₀ : ℂ) ∧
        ∀ u ∈ closedBall (1 : ℂ) δ₄, ∀ n : ℕ,
          ‖wordGenSum k n u - c_u u * (domRootPerturbed k hk u) ^ n‖ ≤
            M_qp * ((n : ℝ) + 1) ^ k * ρ₀ ^ n := by
  intro ρ₀ A₀
  obtain ⟨hρ_pos, hρ_lt1⟩ := subdomModulus_mem_Ioo hk
  have hρ₀_pos : 0 < ρ₀ := by dsimp [ρ₀]; linarith
  have hρ₀_lt1 : ρ₀ < 1 := by dsimp [ρ₀]; linarith
  obtain ⟨δ_r, hδ_r_pos, hδ_r_le, hsubdom⟩ := exists_subdom_root_bound hk
  have hδ_r_le1 : δ_r ≤ 1 := hδ_r_le.trans (domRootDelta_le_one hk)
  let Q : ℂ → PowerSeries ℂ := fun u ↦
    (deltaSeriesC k u)⁻¹ * (1 - PowerSeries.C (domRootPerturbed k hk u) * PowerSeries.X)
  let F : ℂ → PowerSeries ℂ := fun u ↦ (numPolyC k u : PowerSeries ℂ) * Q u
  let c_u : ℂ → ℂ := fun u ↦ ∑' i : ℕ, PowerSeries.coeff i (F u) * ((domRootPerturbed k hk u)⁻¹) ^ i
  have hQ_eq : ∀ u ∈ closedBall (1 : ℂ) δ_r,
      Q u = (prodLinearPS ((charPolyC k u).roots.erase (domRootPerturbed k hk u)))⁻¹ := by
    intro u hu
    have hu_d : u ∈ closedBall (1 : ℂ) (domRootDelta hk) := closedBall_subset_closedBall hδ_r_le hu
    have hr_mem : domRootPerturbed k hk u ∈ (charPolyC k u).roots :=
      (mem_roots (charPolyC_ne_zero k u)).mpr (domRootPerturbed_spec hk hu_d).1
    set Su := (charPolyC k u).roots.erase (domRootPerturbed k hk u)
    have hfac : deltaSeriesC k u =
        (1 - PowerSeries.C (domRootPerturbed k hk u) * PowerSeries.X) * prodLinearPS Su := by
      rw [deltaSeriesC_eq_prodLinearPS, prodLinearPS, ← Multiset.cons_erase hr_mem,
        Multiset.map_cons, Multiset.prod_cons]; rfl
    have h1 := PowerSeries.mul_inv_cancel (deltaSeriesC k u)
      (by rw [constantCoeff_deltaSeriesC]; exact one_ne_zero)
    have h2 := PowerSeries.mul_inv_cancel (prodLinearPS Su)
      (by rw [constantCoeff_prodLinearPS]; exact one_ne_zero)
    dsimp [Q]
    have h1' : (1 - PowerSeries.C (domRootPerturbed k hk u) * PowerSeries.X) * prodLinearPS Su *
        (deltaSeriesC k u)⁻¹ = 1 := by rw [← hfac]; exact h1
    linear_combination (prodLinearPS Su)⁻¹ * h1' -
      (deltaSeriesC k u)⁻¹ * (1 - PowerSeries.C (domRootPerturbed k hk u) * PowerSeries.X) * h2
  have hQ_bound : ∀ u ∈ closedBall (1 : ℂ) δ_r, ∀ m : ℕ,
      ‖PowerSeries.coeff m (Q u)‖ ≤ ((m : ℝ) + 1) ^ (k - 1) * ρ₀ ^ m := by
    intro u hu m
    have hu_d : u ∈ closedBall (1 : ℂ) (domRootDelta hk) := closedBall_subset_closedBall hδ_r_le hu
    have hr_mem : domRootPerturbed k hk u ∈ (charPolyC k u).roots :=
      (mem_roots (charPolyC_ne_zero k u)).mpr (domRootPerturbed_spec hk hu_d).1
    rw [hQ_eq u hu]
    have hcard : ((charPolyC k u).roots.erase (domRootPerturbed k hk u)).card = k - 1 := by
      rw [Multiset.card_erase_of_mem hr_mem, IsAlgClosed.card_roots_eq_natDegree,
        natDegree_charPolyC, Nat.pred_eq_sub_one]
    have hbd := norm_coeff_inv_prodLinearPS_le hρ₀_pos.le _
      (fun α hα ↦ (hsubdom u hu α hα).le) m
    rwa [hcard] at hbd
  set B_F : ℝ := (k : ℝ) * (2 : ℝ) ^ k * (ρ₀⁻¹) ^ k
  have hF_bound : ∀ u ∈ closedBall (1 : ℂ) δ_r, ∀ m : ℕ,
      ‖PowerSeries.coeff m (F u)‖ ≤ B_F * ((m : ℝ) + 1) ^ (k - 1) * ρ₀ ^ m := by
    intro u hu m
    have hu_norm : ‖u‖ ≤ 2 := by
      have : ‖u - 1‖ ≤ 1 :=
        (by simpa [dist_eq_norm] using mem_closedBall.mp hu : ‖u - 1‖ ≤ δ_r).trans hδ_r_le1
      linarith [norm_sub_norm_le u 1, (by simp : ‖(1 : ℂ)‖ = 1)]
    dsimp [F]; rw [numPolyC, coe_sum_polyC, Finset.sum_mul, map_sum]
    have hsum : ‖∑ j ∈ Finset.Icc 1 (k - 1), PowerSeries.coeff m
        (((C (u ^ j) * X ^ j : ℂ[X]) : PowerSeries ℂ) * Q u)‖ ≤
        ∑ _j ∈ Finset.Icc 1 (k - 1),
          ((2 : ℝ) ^ k * (ρ₀⁻¹) ^ k) * ((m : ℝ) + 1) ^ (k - 1) * ρ₀ ^ m := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j hj ↦ ?_)
      have hj_le : j ≤ k - 1 := (Finset.mem_Icc.mp hj).2
      rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      split_ifs with hjm
      · rw [norm_mul, norm_pow]
        have hm_sub : ((m - j : ℕ) : ℝ) + 1 ≤ (m : ℝ) + 1 := by
          have : ((m - j : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast Nat.sub_le m j
          linarith
        have hρ_sub : ρ₀ ^ (m - j) = (ρ₀⁻¹) ^ j * ρ₀ ^ m := by
          have h1 : ρ₀ ^ j * ρ₀ ^ (m - j) = ρ₀ ^ m := by rw [← pow_add, Nat.add_sub_of_le hjm]
          rw [← h1, ← mul_assoc, ← mul_pow, inv_mul_cancel₀ hρ₀_pos.ne', one_pow, one_mul]
        have hρ_inv_ge1 : 1 ≤ ρ₀⁻¹ := (one_le_inv₀ hρ₀_pos).mpr hρ₀_lt1.le
        calc ‖u‖ ^ j * ‖PowerSeries.coeff (m - j) (Q u)‖
            ≤ (2 : ℝ) ^ k * ((((m - j : ℕ) : ℝ) + 1) ^ (k - 1) * ρ₀ ^ (m - j)) :=
              mul_le_mul ((pow_le_pow_left₀ (norm_nonneg _) hu_norm j).trans
                (pow_le_pow_right₀ (by norm_num) (by omega))) (hQ_bound u hu (m - j))
                (norm_nonneg _) (by positivity)
          _ ≤ (2 : ℝ) ^ k * (((m : ℝ) + 1) ^ (k - 1) * ((ρ₀⁻¹) ^ k * ρ₀ ^ m)) := by
              rw [hρ_sub]
              have : (ρ₀⁻¹) ^ j ≤ (ρ₀⁻¹) ^ k := pow_le_pow_right₀ hρ_inv_ge1 (by omega)
              gcongr
          _ = ((2 : ℝ) ^ k * (ρ₀⁻¹) ^ k) * ((m : ℝ) + 1) ^ (k - 1) * ρ₀ ^ m := by ring
      · rw [mul_zero, norm_zero]; positivity
    refine hsum.trans ?_
    rw [Finset.sum_const, Nat.card_Icc, nsmul_eq_mul]
    have hcard_le : ((k - 1 + 1 - 1 : ℕ) : ℝ) ≤ k := by
      exact_mod_cast (by omega : k - 1 + 1 - 1 ≤ k)
    calc ((k - 1 + 1 - 1 : ℕ) : ℝ) * (((2 : ℝ) ^ k * (ρ₀⁻¹) ^ k) * ((m : ℝ) + 1) ^ (k - 1) * ρ₀ ^ m)
        ≤ (k : ℝ) * (((2 : ℝ) ^ k * (ρ₀⁻¹) ^ k) * ((m : ℝ) + 1) ^ (k - 1) * ρ₀ ^ m) := by gcongr
      _ = B_F * ((m : ℝ) + 1) ^ (k - 1) * ρ₀ ^ m := by dsimp [B_F]; ring
  have hsum_bound : Summable fun m : ℕ ↦ B_F * ((m : ℝ) + 1) ^ (k - 1) * ρ₀ ^ m := by
    have hrat : (ρ₀ + 1) / 2 < 1 := by linarith
    have hpos : 0 < (ρ₀ + 1) / 2 := by linarith
    have hlim := tendsto_poly_mul_pow_zero (k - 1) 1 (div_pos hρ₀_pos hpos)
      ((div_lt_one hpos).mpr (by linarith))
    obtain ⟨N, hN⟩ := eventually_atTop.mp ((tendsto_order.mp hlim).2 1 zero_lt_one)
    have htail : Summable fun m : ℕ ↦ ((m : ℝ) + 1) ^ (k - 1) * ρ₀ ^ m := by
      refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (f := fun m : ℕ ↦
        if m < N then ((m : ℝ) + 1) ^ (k - 1) * ρ₀ ^ m else ((ρ₀ + 1) / 2) ^ m)
        (fun m ↦ by
          split_ifs with hm
          · exact le_rfl
          · have h := (hN m (not_lt.mp hm)).le
            rw [Nat.cast_add, Nat.cast_one, div_pow, ← mul_div_assoc,
              div_le_one (pow_pos hpos m)] at h; exact h)
        ((summable_geometric_of_lt_one hpos.le hrat).congr_cofinite (by
          rw [Filter.EventuallyEq, Filter.eventually_cofinite]
          refine (Set.finite_lt_nat N).subset fun m hm ↦ ?_
          by_contra hge
          have hge' : ¬ m < N := hge
          exact hm (ite_eq_right hge').symm))
    simpa [mul_assoc] using htail.mul_left B_F
  have hword_sum : ∀ u ∈ closedBall (1 : ℂ) δ_r, ∀ n : ℕ,
      wordGenSum k n u = ∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i (F u) * (domRootPerturbed k hk u) ^ (n - i) := by
    intro u hu n
    rw [wordGenSum_eq_coeff_mul_inv (by omega : 1 ≤ k) n u]
    have hsplit : (numPolyC k u : PowerSeries ℂ) * (deltaSeriesC k u)⁻¹ =
        F u * (1 - PowerSeries.C (domRootPerturbed k hk u) * PowerSeries.X)⁻¹ := by
      have h1 := PowerSeries.mul_inv_cancel
        (1 - PowerSeries.C (domRootPerturbed k hk u) * PowerSeries.X) (by simp)
      dsimp [F, Q]
      linear_combination -((numPolyC k u : PowerSeries ℂ) * (deltaSeriesC k u)⁻¹) * h1
    rw [hsplit, inv_one_sub_C_mul_X, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j ↦ PowerSeries.coeff i (F u) *
          PowerSeries.coeff j (PowerSeries.mk fun l ↦ (domRootPerturbed k hk u) ^ l))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [PowerSeries.coeff_mk]
  have happrox : ∀ u ∈ closedBall (1 : ℂ) δ_r, ∀ n : ℕ,
      ‖wordGenSum k n u - c_u u * (domRootPerturbed k hk u) ^ n‖ ≤
        (∑' j : ℕ, B_F * (((j + (n + 1) : ℕ) : ℝ) + 1) ^ (k - 1) * ρ₀ ^ (j + (n + 1))) := by
    intro u hu n
    have hu_d : u ∈ closedBall (1 : ℂ) (domRootDelta hk) := closedBall_subset_closedBall hδ_r_le hu
    have hr_gt1 : 1 < ‖domRootPerturbed k hk u‖ := (domRootPerturbed_spec hk hu_d).2.2
    have hr_ne : domRootPerturbed k hk u ≠ 0 := norm_pos_iff.mp (zero_lt_one.trans hr_gt1)
    have hinv_le1 : ‖(domRootPerturbed k hk u)⁻¹‖ ≤ 1 := by
      rw [norm_inv]; exact (inv_le_one₀ (zero_lt_one.trans hr_gt1)).mpr hr_gt1.le
    have hterm_le : ∀ i : ℕ, ‖PowerSeries.coeff i (F u) * ((domRootPerturbed k hk u)⁻¹) ^ i‖ ≤
        B_F * ((i : ℝ) + 1) ^ (k - 1) * ρ₀ ^ i := fun i ↦ by
      rw [norm_mul, norm_pow]
      exact (mul_le_mul (hF_bound u hu i) (pow_le_one₀ (norm_nonneg _) hinv_le1)
        (pow_nonneg (norm_nonneg _) i) (by positivity)).trans_eq (mul_one _)
    have hsumm : Summable fun i : ℕ ↦
        PowerSeries.coeff i (F u) * ((domRootPerturbed k hk u)⁻¹) ^ i :=
      hsum_bound.of_norm_bounded hterm_le
    have hhead : (∑ i ∈ Finset.range (n + 1),
        PowerSeries.coeff i (F u) * ((domRootPerturbed k hk u)⁻¹) ^ i) *
        (domRootPerturbed k hk u) ^ n = wordGenSum k n u := by
      rw [hword_sum u hu n, Finset.sum_mul]; refine Finset.sum_congr rfl fun i hi ↦ ?_
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [mul_assoc, inv_pow, show (domRootPerturbed k hk u) ^ n =
        (domRootPerturbed k hk u) ^ i * (domRootPerturbed k hk u) ^ (n - i) by
          rw [← pow_add, Nat.add_sub_of_le hi_le],
        ← mul_assoc ((domRootPerturbed k hk u ^ i)⁻¹),
        inv_mul_cancel₀ (pow_ne_zero i hr_ne), one_mul]
    have hsplit_tsum := hsumm.sum_add_tsum_nat_add (n + 1)
    have hsub_eq : wordGenSum k n u - c_u u * (domRootPerturbed k hk u) ^ n =
        -(∑' j : ℕ, PowerSeries.coeff (j + (n + 1)) (F u) *
          ((domRootPerturbed k hk u)⁻¹) ^ (j + (n + 1)) * (domRootPerturbed k hk u) ^ n) := by
      rw [tsum_mul_right]; dsimp [c_u]; rw [← hsplit_tsum, add_mul, hhead]; ring
    rw [hsub_eq, norm_neg]
    have hshift_summ : Summable fun j : ℕ ↦ B_F * (((j + (n + 1) : ℕ) : ℝ) + 1) ^ (k - 1) *
        ρ₀ ^ (j + (n + 1)) := hsum_bound.comp_injective (add_left_injective (n + 1))
    have hnorm_j : ∀ j : ℕ, ‖PowerSeries.coeff (j + (n + 1)) (F u) *
        ((domRootPerturbed k hk u)⁻¹) ^ (j + (n + 1)) * (domRootPerturbed k hk u) ^ n‖ ≤
        B_F * (((j + (n + 1) : ℕ) : ℝ) + 1) ^ (k - 1) * ρ₀ ^ (j + (n + 1)) := fun j ↦ by
      have hp : ((domRootPerturbed k hk u)⁻¹) ^ (j + (n + 1)) * (domRootPerturbed k hk u) ^ n =
          ((domRootPerturbed k hk u)⁻¹) ^ (j + 1) := by
        rw [show j + (n + 1) = (j + 1) + n by omega, pow_add, mul_assoc, ← mul_pow,
          inv_mul_cancel₀ hr_ne, one_pow, mul_one]
      rw [mul_assoc, hp, norm_mul, norm_pow]
      exact (mul_le_mul (hF_bound u hu (j + (n + 1))) (pow_le_one₀ (norm_nonneg _) hinv_le1)
        (pow_nonneg (norm_nonneg _) _) (by positivity)).trans_eq (mul_one _)
    exact (norm_tsum_le_tsum_norm (hshift_summ.of_norm_bounded hnorm_j).norm).trans
      ((hshift_summ.of_norm_bounded hnorm_j).norm.tsum_le_tsum hnorm_j hshift_summ)
  set S_tail : ℝ := ∑' j : ℕ, ((j : ℝ) + 2) ^ (k - 1) * ρ₀ ^ (j + 1)
  have hS_tail_summ : Summable fun j : ℕ ↦ ((j : ℝ) + 2) ^ (k - 1) * ρ₀ ^ (j + 1) := by
    have h1 := (hsum_bound.comp_injective (add_left_injective 1)).mul_left B_F⁻¹
    refine h1.congr fun j ↦ ?_
    have hB : B_F ≠ 0 := by positivity
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]
    field_simp [hB]; ring
  have htail_le : ∀ n : ℕ, (∑' j : ℕ, B_F * (((j + (n + 1) : ℕ) : ℝ) + 1) ^ (k - 1) *
      ρ₀ ^ (j + (n + 1))) ≤ (B_F * S_tail + 1) * ((n : ℝ) + 1) ^ k * ρ₀ ^ n := fun n ↦ by
    have hshift_summ : Summable fun j : ℕ ↦ B_F * (((j + (n + 1) : ℕ) : ℝ) + 1) ^ (k - 1) *
        ρ₀ ^ (j + (n + 1)) := hsum_bound.comp_injective (add_left_injective (n + 1))
    have hle_term : ∀ j : ℕ, B_F * (((j + (n + 1) : ℕ) : ℝ) + 1) ^ (k - 1) * ρ₀ ^ (j + (n + 1)) ≤
        (B_F * ((n : ℝ) + 1) ^ (k - 1) * ρ₀ ^ n) *
          (((j : ℝ) + 2) ^ (k - 1) * ρ₀ ^ (j + 1)) := fun j ↦ by
      have hadd : ((j + (n + 1) : ℕ) : ℝ) + 1 ≤ ((n : ℝ) + 1) * ((j : ℝ) + 2) := by
        push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) j, Nat.cast_nonneg (α := ℝ) n]
      have hpow : ρ₀ ^ (j + (n + 1)) = ρ₀ ^ n * ρ₀ ^ (j + 1) := by
        rw [← pow_add]; congr 1; omega
      rw [hpow]
      calc B_F * (((j + (n + 1) : ℕ) : ℝ) + 1) ^ (k - 1) * (ρ₀ ^ n * ρ₀ ^ (j + 1))
          ≤ B_F * (((n : ℝ) + 1) * ((j : ℝ) + 2)) ^ (k - 1) * (ρ₀ ^ n * ρ₀ ^ (j + 1)) := by gcongr
        _ = (B_F * ((n : ℝ) + 1) ^ (k - 1) * ρ₀ ^ n) *
            (((j : ℝ) + 2) ^ (k - 1) * ρ₀ ^ (j + 1)) := by
            rw [mul_pow]; ring
    have hsum1 := hshift_summ.tsum_le_tsum hle_term (hS_tail_summ.mul_left _)
    rw [tsum_mul_left] at hsum1
    have hpow_le : ((n : ℝ) + 1) ^ (k - 1) ≤ ((n : ℝ) + 1) ^ k :=
      pow_le_pow_right₀ (by linarith [Nat.cast_nonneg (α := ℝ) n]) (by omega)
    have hS_nn : 0 ≤ S_tail := tsum_nonneg fun _ ↦ by positivity
    calc _ ≤ (B_F * ((n : ℝ) + 1) ^ (k - 1) * ρ₀ ^ n) * S_tail := hsum1
      _ = (B_F * S_tail) * ((n : ℝ) + 1) ^ (k - 1) * ρ₀ ^ n := by ring
      _ ≤ (B_F * S_tail + 1) * ((n : ℝ) + 1) ^ k * ρ₀ ^ n := by
          have : 0 ≤ ρ₀ ^ n := by positivity
          have : 0 ≤ ((n : ℝ) + 1) ^ k := by positivity
          nlinarith [mul_le_mul_of_nonneg_left hpow_le (show 0 ≤ B_F * S_tail by positivity)]
  have hcont_F : ∀ i : ℕ, ContinuousAt (fun u ↦ PowerSeries.coeff i (F u)) 1 := by
    have hcont_d : ∀ j : ℕ,
        ContinuousAt (fun u ↦ PowerSeries.coeff j (deltaSeriesC k u)) 1 := fun j ↦ by
      dsimp [deltaSeriesC]
      have : (fun u ↦ PowerSeries.coeff j (1 - ∑ r ∈ Finset.Icc 1 k,
          PowerSeries.C (u ^ (r - 1)) * PowerSeries.X ^ r)) = fun u ↦
          (if j = 0 then (1 : ℂ) else 0) - ∑ r ∈ Finset.Icc 1 k,
            if j = r then u ^ (r - 1) else 0 := by
        funext u; rw [map_sub, PowerSeries.coeff_one, map_sum]; congr 1
        refine Finset.sum_congr rfl fun r _ ↦ ?_
        rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]; split_ifs <;> simp
      rw [this]
      refine continuousAt_const.sub (continuousAt_finset_sum_aux _ fun r _ ↦ ?_)
      by_cases h : j = r
      · simp only [h, ↓reduceIte]; fun_prop
      · simp only [h, ↓reduceIte]; exact continuousAt_const
    have hcont_inv : ∀ j : ℕ,
        ContinuousAt (fun u ↦ PowerSeries.coeff j (deltaSeriesC k u)⁻¹) 1 := by
      intro j; induction j using Nat.strong_induction_on with
      | ind j ih =>
        rcases j with _ | j
        · have : (fun u ↦ PowerSeries.coeff 0 (deltaSeriesC k u)⁻¹) = fun _ ↦ (1 : ℂ) := by
            funext u
            have h1 := congrArg (PowerSeries.coeff 0) (PowerSeries.mul_inv_cancel (deltaSeriesC k u)
              (by rw [constantCoeff_deltaSeriesC]; exact one_ne_zero))
            simp only [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, constantCoeff_deltaSeriesC,
              one_mul, map_one] at h1
            rw [PowerSeries.coeff_zero_eq_constantCoeff]; exact h1
          rw [this]; exact continuousAt_const
        · have hrec : ∀ u : ℂ, PowerSeries.coeff (j + 1) (deltaSeriesC k u)⁻¹ =
              -∑ m ∈ Finset.range (j + 1), PowerSeries.coeff (j + 1 - m) (deltaSeriesC k u) *
                PowerSeries.coeff m (deltaSeriesC k u)⁻¹ := fun u ↦ by
            have h1 := congrArg (PowerSeries.coeff (j + 1))
              (PowerSeries.mul_inv_cancel (deltaSeriesC k u)
              (by rw [constantCoeff_deltaSeriesC]; exact one_ne_zero))
            rw [PowerSeries.coeff_one, ite_eq_right (by omega), PowerSeries.coeff_mul,
              Finset.Nat.sum_antidiagonal_eq_sum_range_succ
                (fun a b ↦ PowerSeries.coeff a (deltaSeriesC k u) *
                  PowerSeries.coeff b (deltaSeriesC k u)⁻¹),
              Finset.sum_range_succ'] at h1
            have h0 : PowerSeries.coeff 0 (deltaSeriesC k u) = 1 := by
              rw [PowerSeries.coeff_zero_eq_constantCoeff, constantCoeff_deltaSeriesC]
            rw [Nat.sub_zero, h0, one_mul] at h1
            have hflip : ∑ m ∈ Finset.range (j + 1),
                PowerSeries.coeff (m + 1) (deltaSeriesC k u) *
                  PowerSeries.coeff (j + 1 - (m + 1)) (deltaSeriesC k u)⁻¹ =
                ∑ m ∈ Finset.range (j + 1),
                  PowerSeries.coeff (j + 1 - m) (deltaSeriesC k u) *
                    PowerSeries.coeff m (deltaSeriesC k u)⁻¹ := by
              refine Finset.sum_nbij' (fun m ↦ j - m) (fun m ↦ j - m)
                (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
                (fun m hm ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hm; omega))
                (fun m hm ↦ by have := Finset.mem_range.mp hm; omega)
                (fun m hm ↦ by have := Finset.mem_range.mp hm; omega) fun m hm ↦ ?_
              have := Finset.mem_range.mp hm
              rw [show j + 1 - (m + 1) = j - m by omega, show j + 1 - (j - m) = m + 1 by omega]
            rw [hflip] at h1; linear_combination h1
          simp_rw [hrec]
          exact (continuousAt_finset_sum_aux _ fun m hm ↦
            (hcont_d _).mul (ih m (Finset.mem_range.mp hm))).neg
    intro i
    have hcont_Q : ∀ m : ℕ, ContinuousAt (fun u ↦ PowerSeries.coeff m (Q u)) 1 := fun m ↦ by
      rcases m with _ | m
      · have : (fun u ↦ PowerSeries.coeff 0 (Q u)) =
            fun u ↦ PowerSeries.coeff 0 (deltaSeriesC k u)⁻¹ := by
          funext u; dsimp [Q]; simp
        rw [this]; exact hcont_inv 0
      · have : (fun u ↦ PowerSeries.coeff (m + 1) (Q u)) = fun u ↦
            PowerSeries.coeff (m + 1) (deltaSeriesC k u)⁻¹ -
              domRootPerturbed k hk u * PowerSeries.coeff m (deltaSeriesC k u)⁻¹ := by
          funext u; dsimp [Q]; rw [mul_sub, mul_one, map_sub, mul_comm (deltaSeriesC k u)⁻¹,
            mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_succ_X_mul]
        rw [this]
        exact (hcont_inv (m + 1)).sub ((continuousAt_domRootPerturbed_one hk).mul (hcont_inv m))
    have hF_eq : ∀ u : ℂ, PowerSeries.coeff i (F u) = ∑ j ∈ Finset.Icc 1 (k - 1),
        if j ≤ i then u ^ j * PowerSeries.coeff (i - j) (Q u) else 0 := fun u ↦ by
      dsimp [F]; rw [numPolyC, coe_sum_polyC, Finset.sum_mul, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_pow, Polynomial.coe_X, mul_assoc,
        PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
      split_ifs <;> simp
    simp_rw [hF_eq]
    refine continuousAt_finset_sum_aux _ fun j _ ↦ ?_
    by_cases hji : j ≤ i
    · simp only [hji, ↓reduceIte]; exact (continuousAt_id.pow j).mul (hcont_Q (i - j))
    · simp only [hji, ↓reduceIte]; exact continuousAt_const
  have hcont_cu : ContinuousAt c_u 1 := by
    rw [ContinuousAt]
    refine tendsto_tsum_of_dominated_convergence hsum_bound (fun i ↦ ?_) ?_
    · have hr1_ne : domRootPerturbed k hk 1 ≠ 0 := by
        rw [domRootPerturbed_one hk]; exact Complex.ofReal_ne_zero.mpr (kbonacciDomRoot_pos hk).ne'
      exact (hcont_F i).mul (((continuousAt_domRootPerturbed_one hk).inv₀ hr1_ne).pow i)
    · filter_upwards [closedBall_mem_nhds (1 : ℂ) hδ_r_pos] with u hu i
      have hu_d : u ∈ closedBall (1 : ℂ) (domRootDelta hk) :=
        closedBall_subset_closedBall hδ_r_le hu
      have hr_gt1 : 1 < ‖domRootPerturbed k hk u‖ := (domRootPerturbed_spec hk hu_d).2.2
      rw [norm_mul, norm_pow, norm_inv]
      exact (mul_le_mul (hF_bound u hu i)
        (pow_le_one₀ (inv_nonneg.mpr (zero_lt_one.trans hr_gt1).le)
          ((inv_le_one₀ (zero_lt_one.trans hr_gt1)).mpr hr_gt1.le))
        (pow_nonneg (inv_nonneg.mpr (zero_lt_one.trans hr_gt1).le) i)
        (by positivity)).trans_eq (mul_one _)
  have hcu1 : c_u 1 = (A₀ : ℂ) := by
    have hlam_pos := kbonacciDomRoot_pos hk; have hlam1 := one_lt_kbonacciDomRoot hk
    obtain ⟨CA, hCA_pos, hCA⟩ := coeff_seriesAk_asymptotic hk
    have hdiff : Tendsto (fun n : ℕ ↦ wordGenSum k n 1 / ((kbonacciDomRoot k : ℂ)) ^ n) atTop
        (nhds (c_u 1)) := by
      have h0 : Tendsto (fun n : ℕ ↦ wordGenSum k n 1 / ((kbonacciDomRoot k : ℂ)) ^ n - c_u 1)
          atTop (nhds 0) := by
        have hlim : Tendsto (fun n : ℕ ↦ (B_F * S_tail + 1) * ((n : ℝ) + 1) ^ k *
            (ρ₀ / kbonacciDomRoot k) ^ n) atTop (nhds 0) := by
          have h := (tendsto_poly_mul_pow_zero k 1 (div_pos hρ₀_pos hlam_pos)
            ((div_lt_one hlam_pos).mpr (hρ₀_lt1.trans hlam1))).const_mul (B_F * S_tail + 1)
          rw [mul_zero] at h
          exact h.congr fun n ↦ by push_cast; ring
        refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_) hlim
        have hln : ((kbonacciDomRoot k : ℂ)) ^ n ≠ 0 :=
          pow_ne_zero n (Complex.ofReal_ne_zero.mpr hlam_pos.ne')
        rw [show wordGenSum k n 1 / ((kbonacciDomRoot k : ℂ)) ^ n - c_u 1 =
            (wordGenSum k n 1 - c_u 1 * (domRootPerturbed k hk 1) ^ n) /
              ((kbonacciDomRoot k : ℂ)) ^ n by
          rw [domRootPerturbed_one hk]; field_simp [hln], norm_div, norm_pow,
          Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
        exact (div_le_div_of_nonneg_right
          ((happrox 1 (mem_closedBall_self hδ_r_pos.le) n).trans (htail_le n))
          (pow_nonneg hlam_pos.le n)).trans_eq (by
            rw [mul_div_assoc, ← div_pow])
      simpa using h0.add_const (c_u 1)
    have hdiffA : Tendsto (fun n : ℕ ↦ wordGenSum k n 1 / ((kbonacciDomRoot k : ℂ)) ^ n) atTop
        (nhds (A₀ : ℂ)) := by
      have h0 : Tendsto (fun n : ℕ ↦ wordGenSum k n 1 / ((kbonacciDomRoot k : ℂ)) ^ n - (A₀ : ℂ))
          atTop (nhds 0) := by
        have hlim : Tendsto (fun n : ℕ ↦ CA * (subdomModulus hk / kbonacciDomRoot k) ^ n) atTop
            (nhds 0) := by
          simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one
            (div_nonneg hρ_pos.le hlam_pos.le)
            ((div_lt_one hlam_pos).mpr (hρ_lt1.trans hlam1))).const_mul CA
        refine squeeze_zero_norm' (Eventually.of_forall fun n ↦ ?_) hlim
        have hln : (kbonacciDomRoot k) ^ n ≠ 0 := pow_ne_zero n hlam_pos.ne'
        rw [wordGenSum_one, ← Complex.ofReal_pow, ← Complex.ofReal_div, ← Complex.ofReal_sub,
          Complex.norm_real, Real.norm_eq_abs,
          show PowerSeries.coeff n (seriesAk k) / (kbonacciDomRoot k) ^ n - A₀ =
            (PowerSeries.coeff n (seriesAk k) - A₀ * (kbonacciDomRoot k) ^ n) /
              (kbonacciDomRoot k) ^ n by field_simp [hln],
          abs_div, abs_of_pos (pow_pos hlam_pos n)]
        exact (div_le_div_of_nonneg_right (hCA n) (pow_nonneg hlam_pos.le n)).trans_eq
          (by rw [div_pow, mul_div_assoc])
      simpa using h0.add_const (A₀ : ℂ)
    exact tendsto_nhds_unique hdiff hdiffA
  have hS_nn : 0 ≤ S_tail := tsum_nonneg fun _ ↦ by positivity
  exact ⟨δ_r, B_F * S_tail + 1, hδ_r_pos, hδ_r_le, by positivity,
    c_u, hcont_cu, hcu1, fun u hu n ↦ (happrox u hu n).trans (htail_le n)⟩

/-! ### 3. Characteristic-Function Convergence, Weak Convergence, and Theorem 1.23 -/

private lemma norm_pow_sub_pow_le_mul {a b : ℂ} {B : ℝ} (hB : 0 ≤ B) (ha : ‖a‖ ≤ B)
    (hb : ‖b‖ ≤ B) (n : ℕ) : ‖a ^ n - b ^ n‖ ≤ (n : ℝ) * B ^ (n - 1) * ‖a - b‖ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show a ^ (n + 1) - b ^ (n + 1) = a * (a ^ n - b ^ n) + (a - b) * b ^ n by ring,
      Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one]
    calc ‖a * (a ^ n - b ^ n) + (a - b) * b ^ n‖
        ≤ ‖a‖ * ‖a ^ n - b ^ n‖ + ‖a - b‖ * ‖b‖ ^ n :=
          (norm_add_le _ _).trans (add_le_add (norm_mul _ _).le (by rw [norm_mul, norm_pow]))
      _ ≤ B * ((n : ℝ) * B ^ (n - 1) * ‖a - b‖) + ‖a - b‖ * B ^ n :=
          add_le_add (mul_le_mul ha ih (norm_nonneg _) hB)
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb n) (norm_nonneg _))
      _ = ((n : ℝ) + 1) * B ^ n * ‖a - b‖ := by
          rcases n with _ | n
          · simp
          · simp only [Nat.add_sub_cancel, pow_succ']; ring

/-- Pointwise characteristic-function convergence of `(X_n - \mu_n) / \sqrt{\sigma_n^2}` on
`W_{n,k}` to `ProbabilityTheory.gaussianReal 0 1` (`2 ≤ k`). -/
theorem tendsto_charFun_standardizedWordLaw {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (standardizedWordLaw k hk (n + 1) (Nat.succ_pos n) : Measure ℝ) t)
      atTop (nhds (charFun (gaussianReal 0 1) t)) := by
  set lam := kbonacciDomRoot k; set C_Lek := kbonacciLekkerkerkerConst k
  set C_var := kbonacciVarConst k; set A₀ := kbonacciBinetCoeff k * (lam - 1)
  set ρ₀ : ℝ := (1 + subdomModulus hk) / 2
  have hlam_pos := kbonacciDomRoot_pos hk; have hlam1 := one_lt_kbonacciDomRoot hk
  have hC_var_pos := kbonacciVarConst_pos hk
  have hA₀_pos : 0 < A₀ := mul_pos (kbonacciBinetCoeff_mem_Ioo hk).1 (by linarith)
  obtain ⟨hρ_pos, hρ_lt1⟩ := subdomModulus_mem_Ioo hk
  have hρ₀_pos : 0 < ρ₀ := by dsimp [ρ₀]; linarith
  have hρ₀_lt1 : ρ₀ < 1 := by dsimp [ρ₀]; linarith
  obtain ⟨δ₃, C₃, hδ₃_pos, _, hC₃_pos, hdom_exp⟩ := domRootPerturbed_exp_taylor hk
  obtain ⟨δ₄, M_qp, hδ₄_pos, _, hM_qp_pos, c_u, hcont_cu, hcu1, hqp⟩ := exists_quasiPowers_approx hk
  obtain ⟨M_m, hM_m_pos, hM_m⟩ := summandMean_linear_bound hk
  have hvar_div : Tendsto (fun m : ℕ ↦ summandVar k hk (m + 1) / ((m + 1 : ℕ) : ℝ)) atTop
      (nhds C_var) := (tendsto_summandVar_div_nat hk).comp (tendsto_add_atTop_nat 1)
  let θ : ℕ → ℝ := fun n ↦ t / Real.sqrt (summandVar k hk (n + 1))
  have hvar_pos : ∀ᶠ n in atTop, 0 < summandVar k hk (n + 1) :=
    (tendsto_add_atTop_nat 1).eventually (eventually_summandVar_pos hk)
  have hnsq_θ : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (θ n) ^ 2) atTop
      (nhds (t ^ 2 / C_var)) := by
    have h1 : Tendsto (fun n : ℕ ↦ t ^ 2 / (summandVar k hk (n + 1) / ((n + 1 : ℕ) : ℝ))) atTop
        (nhds (t ^ 2 / C_var)) := tendsto_const_nhds.div hvar_div hC_var_pos.ne'
    refine h1.congr' ?_
    filter_upwards [hvar_pos] with n hn
    have hsq : Real.sqrt (summandVar k hk (n + 1)) ^ 2 = summandVar k hk (n + 1) :=
      Real.sq_sqrt hn.le
    dsimp [θ]; rw [div_pow, hsq]; field_simp [hn.ne', (Nat.cast_pos.mpr (Nat.succ_pos n)).ne']
  have hθ_zero : Tendsto θ atTop (nhds 0) := by
    have h1 : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (θ n) ^ 2 / ((n + 1 : ℕ) : ℝ)) atTop
        (nhds 0) := by
      have hinv := (tendsto_const_div_atTop_nhds_zero_nat (1 : ℝ)).comp (tendsto_add_atTop_nat 1)
      have hmul := hnsq_θ.mul hinv
      rw [mul_zero] at hmul
      exact hmul.congr fun n ↦ by simp [div_eq_mul_inv]
    have hsq0 : Tendsto (fun n : ℕ ↦ (θ n) ^ 2) atTop (nhds 0) :=
      h1.congr' (Eventually.of_forall fun n ↦ by
        rw [mul_div_cancel_left₀ _ (Nat.cast_pos.mpr (Nat.succ_pos n)).ne'])
    have habs0 : Tendsto (fun n : ℕ ↦ |θ n|) atTop (nhds 0) := by
      simpa [Real.sqrt_sq_eq_abs] using hsq0.sqrt
    exact squeeze_zero_norm (fun n ↦ by rw [Real.norm_eq_abs]) habs0
  have hθ_abs_zero : Tendsto (fun n : ℕ ↦ |θ n|) atTop (nhds 0) := by
    simpa using hθ_zero.abs
  have hn_θ3_zero : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * |θ n| ^ 3) atTop (nhds 0) := by
    have h := hnsq_θ.mul hθ_abs_zero
    rw [mul_zero] at h
    exact h.congr fun n ↦ by rw [show |θ n| ^ 3 = (θ n) ^ 2 * |θ n| by rw [← sq_abs]; ring]; ring
  have hu_tendsto : Tendsto (fun n : ℕ ↦ Complex.exp ((θ n : ℂ) * Complex.I)) atTop (nhds 1) := by
    have h0 : Tendsto (fun n : ℕ ↦ (θ n : ℂ) * Complex.I) atTop (nhds 0) := by
      simpa using ((Complex.continuous_ofReal.tendsto 0).comp hθ_zero).mul
        (tendsto_const_nhds (x := Complex.I))
    have h1 := (Complex.continuous_exp.tendsto 0).comp h0
    rw [Complex.exp_zero] at h1; exact h1
  have hcu_tendsto : Tendsto (fun n : ℕ ↦ c_u (Complex.exp ((θ n : ℂ) * Complex.I))) atTop
      (nhds (A₀ : ℂ)) := by rw [← hcu1]; exact hcont_cu.tendsto.comp hu_tendsto
  have hrem_zero : ∀ u_seq : ℕ → ℂ, (∀ᶠ n in atTop, u_seq n ∈ closedBall (1 : ℂ) δ₄) →
      Tendsto (fun n : ℕ ↦ (wordGenSum k (n + 1) (u_seq n) -
        c_u (u_seq n) * (domRootPerturbed k hk (u_seq n)) ^ (n + 1)) / (lam : ℂ) ^ (n + 1))
        atTop (nhds 0) := by
    intro u_seq hu_ev
    have hlim : Tendsto (fun n : ℕ ↦ M_qp * (((n + 1 : ℕ) : ℝ) + 1) ^ k * (ρ₀ / lam) ^ (n + 1))
        atTop (nhds 0) := by
      have h1 := (tendsto_poly_mul_pow_zero k 2 (div_pos hρ₀_pos hlam_pos)
        ((div_lt_one hlam_pos).mpr (hρ₀_lt1.trans hlam1))).const_mul (M_qp * (ρ₀ / lam))
      rw [mul_zero] at h1
      exact h1.congr fun n ↦ by rw [pow_succ]; push_cast; ring
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [hu_ev] with n hn
    rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hlam_pos]
    exact (div_le_div_of_nonneg_right (hqp (u_seq n) hn (n + 1))
      (pow_nonneg hlam_pos.le _)).trans_eq (by rw [mul_div_assoc, ← div_pow])
  have hden_tendsto : Tendsto (fun n : ℕ ↦ wordGenSum k (n + 1) 1 / (lam : ℂ) ^ (n + 1)) atTop
      (nhds (A₀ : ℂ)) := by
    have h1 : Tendsto (fun n : ℕ ↦ (wordGenSum k (n + 1) 1 -
        c_u 1 * (domRootPerturbed k hk 1) ^ (n + 1)) / (lam : ℂ) ^ (n + 1) + (A₀ : ℂ))
        atTop (nhds (A₀ : ℂ)) := by
      simpa using (hrem_zero (fun _ ↦ 1)
        (Eventually.of_forall fun _ ↦ mem_closedBall_self hδ₄_pos.le)).add_const (A₀ : ℂ)
    refine h1.congr fun n ↦ ?_
    have hln : (lam : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hlam_pos.ne')
    rw [domRootPerturbed_one hk, hcu1]; field_simp [hln]; ring
  let z_exp : ℕ → ℂ := fun n ↦ (C_Lek : ℂ) * (θ n : ℂ) * Complex.I -
    ((C_var : ℂ) / 2) * (θ n : ℂ) ^ 2
  have hz_re : ∀ n : ℕ, (z_exp n).re = -(C_var / 2) * (θ n) ^ 2 := fun n ↦ by
    dsimp [z_exp]
    have hre1 : ((C_Lek : ℂ) * (θ n : ℂ) * Complex.I).re = 0 := by simp
    have hre2 : (((C_var : ℂ) / 2) * (θ n : ℂ) ^ 2).re = (C_var / 2) * (θ n) ^ 2 := by
      have heq : ((C_var : ℂ) / 2) * (θ n : ℂ) ^ 2 = (((C_var / 2) * (θ n) ^ 2 : ℝ) : ℂ) := by
        push_cast; rfl
      rw [heq, Complex.ofReal_re]
    rw [hre1, hre2]; ring
  have hpow_diff : Tendsto (fun n : ℕ ↦
      (domRootPerturbed k hk (Complex.exp ((θ n : ℂ) * Complex.I)) / (lam : ℂ)) ^ (n + 1) -
        Complex.exp (((n + 1 : ℕ) : ℂ) * z_exp n)) atTop (nhds 0) := by
    have hB_ev : ∀ᶠ n in atTop,
        ‖domRootPerturbed k hk (Complex.exp ((θ n : ℂ) * Complex.I)) / (lam : ℂ)‖ ≤
          Real.exp (C₃ * |θ n| ^ 3) := by
      filter_upwards [(tendsto_order.mp hθ_abs_zero).2 δ₃ hδ₃_pos] with n hn
      have h1 := hdom_exp (θ n) hn.le
      have hexp_le1 : ‖Complex.exp (z_exp n)‖ ≤ 1 := by
        rw [Complex.norm_exp, hz_re]; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg (θ n)])
      have htri : ‖domRootPerturbed k hk (Complex.exp ((θ n : ℂ) * Complex.I)) / (lam : ℂ)‖ ≤
          1 + C₃ * |θ n| ^ 3 := by
        linarith [norm_sub_norm_le
          (domRootPerturbed k hk (Complex.exp ((θ n : ℂ) * Complex.I)) / (lam : ℂ))
          (Complex.exp (z_exp n))]
      exact htri.trans (by linarith [Real.add_one_le_exp (C₃ * |θ n| ^ 3)])
    have hlim : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) *
        Real.exp (((n + 1 : ℕ) : ℝ) * (C₃ * |θ n| ^ 3)) * (C₃ * |θ n| ^ 3)) atTop (nhds 0) := by
      have hprod : Tendsto (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * (C₃ * |θ n| ^ 3)) atTop (nhds 0) := by
        have h := hn_θ3_zero.const_mul C₃
        rw [mul_zero] at h
        exact h.congr fun n ↦ by ring
      have hexp1 : Tendsto (fun n : ℕ ↦ Real.exp (((n + 1 : ℕ) : ℝ) * (C₃ * |θ n| ^ 3))) atTop
          (nhds 1) := by
        have h := (Real.continuous_exp.tendsto 0).comp hprod
        rw [Real.exp_zero] at h; exact h
      have hmul := hexp1.mul hprod
      rw [mul_zero] at hmul
      exact hmul.congr fun n ↦ by ring
    refine squeeze_zero_norm' ?_ hlim
    filter_upwards [(tendsto_order.mp hθ_abs_zero).2 δ₃ hδ₃_pos, hB_ev] with n hn hB
    rw [Complex.exp_nat_mul]
    have hBe : ‖Complex.exp (z_exp n)‖ ≤ Real.exp (C₃ * |θ n| ^ 3) := by
      rw [Complex.norm_exp, hz_re]
      exact Real.exp_le_exp.mpr (by nlinarith [sq_nonneg (θ n), pow_nonneg (abs_nonneg (θ n)) 3])
    have hpow_le := norm_pow_sub_pow_le_mul (Real.exp_pos _).le hB hBe (n + 1)
    have hpow_exp : (Real.exp (C₃ * |θ n| ^ 3)) ^ ((n + 1) - 1) ≤
        Real.exp (((n + 1 : ℕ) : ℝ) * (C₃ * |θ n| ^ 3)) := by
      rw [← Real.exp_nat_mul]; apply Real.exp_le_exp.mpr
      have hle : (((n + 1 - 1 : ℕ) : ℝ)) ≤ ((n + 1 : ℕ) : ℝ) := by
        exact_mod_cast Nat.sub_le (n + 1) 1
      exact mul_le_mul_of_nonneg_right hle (by positivity)
    exact hpow_le.trans (mul_le_mul (mul_le_mul_of_nonneg_left hpow_exp (by positivity))
      (hdom_exp (θ n) hn.le) (norm_nonneg _) (by positivity))
  have hshift_tendsto : Tendsto (fun n : ℕ ↦
      Complex.exp (-(θ n : ℂ) * (summandMean k hk (n + 1) : ℂ) * Complex.I) *
        Complex.exp (((n + 1 : ℕ) : ℂ) * z_exp n)) atTop
      (nhds (Complex.exp (-(t : ℂ) ^ 2 / 2))) := by
    have harg : Tendsto (fun n : ℕ ↦
        -(θ n : ℂ) * (summandMean k hk (n + 1) : ℂ) * Complex.I +
          ((n + 1 : ℕ) : ℂ) * z_exp n) atTop (nhds (-(t : ℂ) ^ 2 / 2)) := by
      have hmean_err : Tendsto (fun n : ℕ ↦
          -((θ n : ℂ) *
            ((summandMean k hk (n + 1) - C_Lek * ((n + 1 : ℕ) : ℝ) : ℝ) : ℂ) * Complex.I))
          atTop (nhds 0) := by
        have hlim : Tendsto (fun n : ℕ ↦ M_m * |θ n|) atTop (nhds 0) := by
          simpa using hθ_abs_zero.const_mul M_m
        refine squeeze_zero_norm (fun n ↦ ?_) hlim
        rw [norm_neg, norm_mul, norm_mul, Complex.norm_I, mul_one, Complex.norm_real,
          Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
        exact (mul_le_mul_of_nonneg_left (hM_m (n + 1) (Nat.succ_pos n)) (abs_nonneg _)).trans_eq
          (mul_comm _ _)
      have hquad : Tendsto (fun n : ℕ ↦
          -(((C_var : ℂ) / 2) * (((((n + 1 : ℕ) : ℝ) * (θ n) ^ 2 : ℝ) : ℂ)))) atTop
          (nhds (-(t : ℂ) ^ 2 / 2)) := by
        have h1 := (((Complex.continuous_ofReal.tendsto _).comp hnsq_θ).const_mul
          ((C_var : ℂ) / 2)).neg
        have hCv : (C_var : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC_var_pos.ne'
        have heq : -((C_var : ℂ) / 2 * ((t ^ 2 / C_var : ℝ) : ℂ)) = -(t : ℂ) ^ 2 / 2 := by
          push_cast; field_simp [hCv]
        rw [heq] at h1; exact h1
      simpa using (hmean_err.add hquad).congr fun n ↦ by dsimp [z_exp]; push_cast; ring
    exact ((Complex.continuous_exp.tendsto _).comp harg).congr fun n ↦ Complex.exp_add _ _
  have hmain : Tendsto (fun n : ℕ ↦
      Complex.exp (-(θ n : ℂ) * (summandMean k hk (n + 1) : ℂ) * Complex.I) *
        (wordGenSum k (n + 1) (Complex.exp ((θ n : ℂ) * Complex.I)) / (lam : ℂ) ^ (n + 1)) /
        (wordGenSum k (n + 1) 1 / (lam : ℂ) ^ (n + 1))) atTop
      (nhds (Complex.exp (-(t : ℂ) ^ 2 / 2))) := by
    have hrem_u : Tendsto (fun n : ℕ ↦
        (wordGenSum k (n + 1) (Complex.exp ((θ n : ℂ) * Complex.I)) -
          c_u (Complex.exp ((θ n : ℂ) * Complex.I)) *
            (domRootPerturbed k hk (Complex.exp ((θ n : ℂ) * Complex.I))) ^ (n + 1)) /
          (lam : ℂ) ^ (n + 1)) atTop (nhds 0) :=
      hrem_zero _ (hu_tendsto.eventually (closedBall_mem_nhds 1 hδ₄_pos))
    have hphase_norm : ∀ n : ℕ,
        ‖Complex.exp (-(θ n : ℂ) * (summandMean k hk (n + 1) : ℂ) * Complex.I)‖ = 1 := fun n ↦ by
      rw [Complex.norm_exp]
      have hre : (-(θ n : ℂ) * (summandMean k hk (n + 1) : ℂ) * Complex.I).re = 0 := by simp
      rw [hre, Real.exp_zero]
    have hrem_phase : Tendsto (fun n : ℕ ↦
        Complex.exp (-(θ n : ℂ) * (summandMean k hk (n + 1) : ℂ) * Complex.I) *
          ((wordGenSum k (n + 1) (Complex.exp ((θ n : ℂ) * Complex.I)) -
            c_u (Complex.exp ((θ n : ℂ) * Complex.I)) *
              (domRootPerturbed k hk (Complex.exp ((θ n : ℂ) * Complex.I))) ^ (n + 1)) /
            (lam : ℂ) ^ (n + 1))) atTop (nhds 0) :=
      squeeze_zero_norm (fun n ↦ by rw [norm_mul, hphase_norm, one_mul])
        (by simpa using hrem_u.norm)
    have hpow_phase : Tendsto (fun n : ℕ ↦
        Complex.exp (-(θ n : ℂ) * (summandMean k hk (n + 1) : ℂ) * Complex.I) *
          ((domRootPerturbed k hk (Complex.exp ((θ n : ℂ) * Complex.I)) / (lam : ℂ)) ^ (n + 1) -
            Complex.exp (((n + 1 : ℕ) : ℂ) * z_exp n))) atTop (nhds 0) :=
      squeeze_zero_norm (fun n ↦ by rw [norm_mul, hphase_norm, one_mul])
        (by simpa using hpow_diff.norm)
    have hnum : Tendsto (fun n : ℕ ↦
        Complex.exp (-(θ n : ℂ) * (summandMean k hk (n + 1) : ℂ) * Complex.I) *
          (wordGenSum k (n + 1) (Complex.exp ((θ n : ℂ) * Complex.I)) / (lam : ℂ) ^ (n + 1)))
        atTop (nhds ((A₀ : ℂ) * Complex.exp (-(t : ℂ) ^ 2 / 2))) := by
      have h1 := (hcu_tendsto.mul hshift_tendsto).add ((hcu_tendsto.mul hpow_phase).add hrem_phase)
      rw [mul_zero, add_zero, add_zero] at h1
      refine h1.congr fun n ↦ ?_
      rw [div_pow]; ring
    have hdiv := hnum.div hden_tendsto (Complex.ofReal_ne_zero.mpr hA₀_pos.ne')
    rwa [mul_div_cancel_left₀ _ (Complex.ofReal_ne_zero.mpr hA₀_pos.ne')] at hdiv
  have hgauss : charFun (gaussianReal 0 1) t = Complex.exp (-(t : ℂ) ^ 2 / 2) := by
    rw [charFun_gaussianReal]; simp [neg_div]
  rw [hgauss]
  refine hmain.congr' ?_
  filter_upwards [hvar_pos] with n hn
  rw [charFun_standardizedWordLaw_eq hk (Nat.succ_pos n) hn t]
  have hln : (lam : ℂ) ^ (n + 1) ≠ 0 := pow_ne_zero _ (Complex.ofReal_ne_zero.mpr hlam_pos.ne')
  dsimp [θ]; field_simp [hln]

/-- Pointwise characteristic-function convergence of `(K_n - \mu_n) / \sqrt{\sigma_n^2}` on
`D_n \setminus D_{n-1}` to `ProbabilityTheory.gaussianReal 0 1` (`2 ≤ k`). -/
theorem tendsto_charFun_standardizedShellLaw {k : ℕ} (hk : 2 ≤ k) (t : ℝ) :
    Tendsto (fun n : ℕ ↦ charFun (standardizedShellLaw k hk (n + 1) (Nat.succ_pos n) : Measure ℝ) t)
      atTop (nhds (charFun (gaussianReal 0 1) t)) := by
  simpa [standardizedShellLaw_eq_standardizedWordLaw] using tendsto_charFun_standardizedWordLaw hk t

/-- Weak convergence of the standardized valid-word weight laws to `N(0, 1)` (`2 ≤ k`). -/
theorem tendsto_standardizedWordLaw_gaussianReal {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ standardizedWordLaw k hk (n + 1) (Nat.succ_pos n)) atTop
      (nhds (gaussianReal 0 1).toProbabilityMeasure) :=
  ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ by
    simpa using tendsto_charFun_standardizedWordLaw hk t

/-- Weak convergence of the standardized shell summand-count laws `(K_n - \mu_n) / \sigma_n` to
`N(0, 1)` (`2 ≤ k`, Theorem 1.23). -/
theorem tendsto_standardizedShellLaw_gaussianReal {k : ℕ} (hk : 2 ≤ k) :
    Tendsto (fun n : ℕ ↦ standardizedShellLaw k hk (n + 1) (Nat.succ_pos n)) atTop
      (nhds (gaussianReal 0 1).toProbabilityMeasure) :=
  ProbabilityMeasure.tendsto_of_tendsto_charFun fun t ↦ by
    simpa using tendsto_charFun_standardizedShellLaw hk t

/-- Convergence in distribution of standardized valid-word ones counts `(X_n - \mu_n) / \sigma_n`
to the standard normal law `gaussianReal 0 1` (`2 ≤ k`). -/
theorem tendstoInDistribution_standardizedWordRV {k : ℕ} (hk : 2 ≤ k) :
    TendstoInDistribution (fun n : ℕ ↦ standardizedWordRV k hk (n + 1)) atTop
      (id : ℝ → ℝ) (fun n : ℕ ↦ wordProbMeasure k hk (n + 1) (Nat.succ_pos n))
      (gaussianReal 0 1) :=
  (tendstoInDistribution_iff_tendsto_charFun
    (fun n ↦ (measurable_standardizedWordRV k hk _).aemeasurable)
    aemeasurable_id).mpr fun t ↦ by
      simpa [standardizedWordLaw_toMeasure] using tendsto_charFun_standardizedWordLaw hk t

/-- Convergence in distribution of standardized shell summand counts `(K_n - \mu_n) / \sigma_n`
to the standard normal law `gaussianReal 0 1` (`2 ≤ k`, Theorem 1.23). -/
theorem tendstoInDistribution_standardizedShellRV {k : ℕ} (hk : 2 ≤ k) :
    TendstoInDistribution (fun n : ℕ ↦ standardizedShellRV k hk (n + 1)) atTop
      (id : ℝ → ℝ) (fun n : ℕ ↦ shellProbMeasure k hk (n + 1) (Nat.succ_pos n))
      (gaussianReal 0 1) :=
  (tendstoInDistribution_iff_tendsto_charFun
    (fun n ↦ (measurable_standardizedShellRV k hk _).aemeasurable)
    aemeasurable_id).mpr fun t ↦ by
      simpa only [Measure.map_id, ← standardizedShellLaw_toMeasure] using
        tendsto_charFun_standardizedShellLaw hk t

/-- **Theorem 1.23** (`arXiv:2510.15923`):
for every `k ≥ 2`, the summand-count random variable `K_n` on `D_n \setminus D_{n-1}` satisfies:
1. Lekkerkerker asymptotic mean expansion `\mu_n = C_{\mathrm{Lek}} n + d + o(\gamma_1^n)` with
   `C_{\mathrm{Lek}} > 0` and `\gamma_1 ∈ (0, 1)`;
2. linear growth of mean `\mu_n / n → C_{\mathrm{Lek}} > 0` and variance
   `\sigma_n^2 / n → C_{\mathrm{var}} > 0` with `O(1)` remainders;
3. weak convergence of `(K_n - \mu_n) / \sigma_n` to the standard normal `N(0, 1)`. -/
theorem theorem_number_of_summands {k : ℕ} (hk : 2 ≤ k) :
    (0 < kbonacciLekkerkerkerConst k ∧ 0 < kbonacciVarConst k) ∧
    (∃ d : ℝ, ∃ γ₁ ∈ Set.Ioo (0 : ℝ) 1,
      (fun n : ℕ ↦ summandMean k hk n - (kbonacciLekkerkerkerConst k * (n : ℝ) + d))
        =o[atTop] (fun n : ℕ ↦ γ₁ ^ n)) ∧
    (Tendsto (fun n : ℕ ↦ summandMean k hk n / (n : ℝ)) atTop
        (nhds (kbonacciLekkerkerkerConst k)) ∧
      Tendsto (fun n : ℕ ↦ summandVar k hk n / (n : ℝ)) atTop (nhds (kbonacciVarConst k)) ∧
      (∃ M > 0, ∀ n : ℕ, 1 ≤ n →
        |summandMean k hk n - kbonacciLekkerkerkerConst k * (n : ℝ)| ≤ M) ∧
      (∃ M > 0, ∀ n : ℕ, 1 ≤ n →
        |summandVar k hk n - kbonacciVarConst k * (n : ℝ)| ≤ M)) ∧
    Tendsto (fun n : ℕ ↦ standardizedShellLaw k hk (n + 1) (Nat.succ_pos n)) atTop
      (nhds (gaussianReal 0 1).toProbabilityMeasure) :=
  ⟨⟨(kbonacciLekkerkerkerConst_mem_Ioo hk).1, kbonacciVarConst_pos hk⟩,
    summandMean_expansion hk,
    ⟨tendsto_summandMean_div_nat hk, tendsto_summandVar_div_nat hk,
      summandMean_linear_bound hk, summandVar_linear_bound hk⟩,
    tendsto_standardizedShellLaw_gaussianReal hk⟩

end Papers.arxiv_2510_15923
end
