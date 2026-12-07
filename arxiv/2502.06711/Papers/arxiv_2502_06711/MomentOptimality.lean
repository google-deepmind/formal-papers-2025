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

public import Mathlib.Probability.IdentDistrib
public import Papers.arxiv_2502_06711.Defs

import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Probability.Independence.InfinitePi
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Pareto.Basic

/-!
# Optimality of the Fourth-Moment Hypothesis for Products of Two Random Matrices

This module establishes the optimality of the fourth-moment hypothesis on the left factor in the
law of large numbers for the $\ell^\infty \to \ell^\infty$ operator norm of products of independent
random matrices with independent and identically distributed centered entries.

For every sufficiently small $\varepsilon > 0$, we construct a probability space carrying two
independent infinite arrays $A = (A_{ij})$ and $B = (B_{jk})$ of independent and identically
distributed centered real random variables such that $B_{0,0}$ has finite moments of every order,
$A_{0,0}$ belongs to $L^{4 - 10 \varepsilon}$, and the probability that the operator norm of the
product of their $n \times n$ top-left submatrices is at most $n^{3 / 2 + \varepsilon}$ converges
to $0$ as $n \to \infty$.

## Main declarations

* `exists_iid_centered_matrices_moment_four_sub_ten_mul_norm_mul_tendsto_zero`:
  existence, for all $\varepsilon \in (0, \varepsilon_0)$, of independent i.i.d. centered arrays
  $A, B$ with $B_{0,0} \in \bigcap_{q \ge 0} L^q$ and $A_{0,0} \in L^{4 - 10 \varepsilon}$ whose
  $n \times n$ product operator norm exceeds $n^{3 / 2 + \varepsilon}$ with real probability
  tending to $1$.
* `exists_iid_centered_matrices_moment_four_sub_ten_mul_measure_tendsto_zero`:
  the corresponding `ℝ≥0∞`-valued measure convergence to `0`.

## Source correspondence

Formalizes the moment-optimality counterexample in Section 3 (`\label{s.centered}`) of
Jean-Christophe Mourrat, *Operator $\ell^\infty \to \ell^\infty$ norm of products of random
matrices with iid entries* (`arXiv:2502.06711`), `matrix_norms.tex` lines 1088--1124:

* Optimality of the moment assumption, `\label{p.optim.moment}` (lines 1089--1123):
  `exists_iid_centered_matrices_moment_four_sub_ten_mul_norm_mul_tendsto_zero`
  and
  `exists_iid_centered_matrices_moment_four_sub_ten_mul_measure_tendsto_zero`.
-/

public section

noncomputable section

open Filter MeasureTheory Real Set ProbabilityTheory
open scoped ENNReal NNReal Matrix Topology

namespace Papers.arxiv_2502_06711

open scoped Matrix.Norms.Operator

/-! ### Symmetric Pareto Entry Distribution -/

section SymPareto

private def symPareto (β : ℝ) : Measure ℝ :=
  (2⁻¹ : ℝ≥0∞) • paretoMeasure 1 β + (2⁻¹ : ℝ≥0∞) • (paretoMeasure 1 β).map Neg.neg

private lemma isProbabilityMeasure_symPareto {β : ℝ} (hβ : 1 < β) :
    IsProbabilityMeasure (symPareto β) := by
  have hν : IsProbabilityMeasure (paretoMeasure 1 β) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one (zero_lt_one.trans hβ)
  constructor
  simp only [symPareto, add_apply, smul_apply, smul_eq_mul]
  rw [Measure.map_apply measurable_neg MeasurableSet.univ, preimage_univ, measure_univ, mul_one,
    ENNReal.inv_two_add_inv_two]

private lemma integral_id_symPareto {β : ℝ} (hβ : 1 < β) :
    ∫ x, x ∂symPareto β = 0 := by
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hint : Integrable id (paretoMeasure 1 β) :=
    (TauCeti.Probability.integrable_id_paretoMeasure_iff zero_lt_one hβ₀).mpr hβ
  have hint_neg : Integrable id ((paretoMeasure 1 β).map Neg.neg) := by
    rw [integrable_map_measure aestronglyMeasurable_id measurable_neg.aemeasurable]
    exact hint.neg
  have h1 : Integrable id ((2⁻¹ : ℝ≥0∞) • paretoMeasure 1 β) :=
    hint.smul_measure (by simp)
  have h2 : Integrable id ((2⁻¹ : ℝ≥0∞) • (paretoMeasure 1 β).map Neg.neg) :=
    hint_neg.smul_measure (by simp)
  change ∫ x, id x ∂symPareto β = 0
  rw [symPareto, integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure,
    integral_map measurable_neg.aemeasurable aestronglyMeasurable_id]
  simp only [id_eq, smul_eq_mul]
  rw [integral_neg]
  ring

private lemma memLp_id_symPareto {β p : ℝ} (hβ : 1 < β) (hp : 0 < p) (hpβ : p < β) :
    MemLp id (ENNReal.ofReal p) (symPareto β) := by
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hp_ne_zero : ENNReal.ofReal p ≠ 0 := by simp [hp]
  have hp_ne_top : ENNReal.ofReal p ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [← integrable_norm_rpow_iff aestronglyMeasurable_id hp_ne_zero hp_ne_top,
    ENNReal.toReal_ofReal hp.le]
  have hint_rpow : Integrable (fun x : ℝ ↦ x ^ p) (paretoMeasure 1 β) :=
    (TauCeti.Probability.integrable_rpow_paretoMeasure_iff zero_lt_one hβ₀ p).mpr hpβ
  have hint_norm : Integrable (fun x : ℝ ↦ ‖id x‖ ^ p) (paretoMeasure 1 β) := by
    refine hint_rpow.congr ?_
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 β] with x hx
    have hx0 : 0 ≤ x := zero_le_one.trans hx
    simp [Real.norm_eq_abs, abs_of_nonneg hx0]
  have hint_neg : Integrable (fun x : ℝ ↦ ‖id x‖ ^ p) ((paretoMeasure 1 β).map Neg.neg) := by
    rw [integrable_map_measure (by fun_prop) measurable_neg.aemeasurable]
    simpa [Function.comp_def, norm_neg] using hint_norm
  exact (hint_norm.smul_measure (by simp)).add_measure (hint_neg.smul_measure (by simp))

private lemma symPareto_abs_lt {β x : ℝ} (hβ : 1 < β) (hx : 1 ≤ x) :
    symPareto β {t : ℝ | |t| < x} = ENNReal.ofReal (1 - x ^ (-β)) := by
  have hβ₀ : 0 < β := zero_lt_one.trans hβ
  have hν : IsProbabilityMeasure (paretoMeasure 1 β) :=
    isProbabilityMeasure_paretoMeasure zero_lt_one hβ₀
  have hmeas : MeasurableSet {t : ℝ | |t| < x} :=
    (isOpen_lt continuous_abs continuous_const).measurableSet
  have hmap : ((paretoMeasure 1 β).map Neg.neg) {t : ℝ | |t| < x} =
      paretoMeasure 1 β {t : ℝ | |t| < x} := by
    rw [Measure.map_apply measurable_neg hmeas]
    congr 1 with t
    simp [abs_neg]
  have hsym : symPareto β {t : ℝ | |t| < x} = paretoMeasure 1 β {t : ℝ | |t| < x} := by
    simp only [symPareto, add_apply, smul_apply, smul_eq_mul, hmap]
    rw [← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  have hsing : paretoMeasure 1 β {x} = 0 :=
    withDensity_absolutelyContinuous volume (paretoPDF 1 β) Real.volume_singleton
  have hae_ne : ∀ᵐ t ∂paretoMeasure 1 β, t ≠ x := by
    rw [ae_iff]
    simpa only [Classical.not_not, Set.ofPred_eq_eq_singleton] using hsing
  have hcongr : paretoMeasure 1 β {t : ℝ | |t| < x} = paretoMeasure 1 β (Iic x) := by
    refine measure_congr ?_
    filter_upwards [TauCeti.Probability.ae_paretoMeasure_mem_Ici 1 β, hae_ne] with t ht1 htx
    have ht0 : 0 ≤ t := zero_le_one.trans ht1
    simp only [mem_Iic, abs_of_nonneg ht0]
    exact ⟨le_of_lt, fun hle ↦ lt_of_le_of_ne hle htx⟩
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hpow : (1 / x) ^ β = x ^ (-β) := by
    rw [one_div, Real.inv_rpow hx0.le, ← Real.rpow_neg hx0.le]
  rw [hsym, hcongr, ← ENNReal.ofReal_toReal (measure_ne_top (paretoMeasure 1 β) (Iic x)),
    ← measureReal_def, ← cdf_eq_real, TauCeti.Probability.cdf_paretoMeasure_eq zero_lt_one hβ₀ x,
    ite_eq_right (not_lt.mpr hx), hpow]

end SymPareto

/-! ### Maximum Entry Tail Bound for the Infinite Pareto Array -/

section MaxEntryBound

private def paretoArrayMeasure (β : ℝ) : Measure (ℕ × ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ × ℕ ↦ symPareto β

private def smallEntriesEvent (θ : ℝ) (n : ℕ) : Set (ℕ × ℕ → ℝ) :=
  {ω₁ | ∀ (i : Fin n) (j : Fin n), |ω₁ (i.1, j.1)| < (n : ℝ) ^ θ}

private lemma smallEntriesEvent_eq_pi (θ : ℝ) (n : ℕ) :
    smallEntriesEvent θ n =
      ((Finset.range n ×ˢ Finset.range n : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).pi
        (fun _ ↦ {t : ℝ | |t| < (n : ℝ) ^ θ}) := by
  ext ω₁
  simp only [smallEntriesEvent, mem_ofPred_eq, Set.mem_pi, Finset.mem_coe, Finset.mem_product,
    Finset.mem_range, Prod.forall]
  constructor
  · exact fun h i j hij ↦ h ⟨i, hij.1⟩ ⟨j, hij.2⟩
  · exact fun h i j ↦ h i.1 j.1 ⟨i.2, j.2⟩

private lemma measurableSet_smallEntriesEvent (θ : ℝ) (n : ℕ) :
    MeasurableSet (smallEntriesEvent θ n) := by
  rw [smallEntriesEvent_eq_pi]
  exact MeasurableSet.pi (Finset.countable_toSet _) fun _ _ ↦
    (isOpen_lt continuous_abs continuous_const).measurableSet

private lemma paretoArrayMeasure_smallEntriesEvent_le {β θ : ℝ} (hβ : 1 < β) (hθ : 0 < θ)
    {n : ℕ} (hn : 1 ≤ n) :
    paretoArrayMeasure β (smallEntriesEvent θ n) ≤
      ENNReal.ofReal (Real.exp (-(n : ℝ) ^ (2 - θ * β))) := by
  have _ : IsProbabilityMeasure (symPareto β) := isProbabilityMeasure_symPareto hβ
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := Nat.one_le_cast.mpr hn
  have hn0 : 0 < (n : ℝ) := zero_lt_one.trans_le hn1
  have hx1 : 1 ≤ (n : ℝ) ^ θ := Real.one_le_rpow hn1 hθ.le
  have hβ0 : 0 < β := zero_lt_one.trans hβ
  rw [paretoArrayMeasure, smallEntriesEvent_eq_pi,
    Measure.infinitePi_pi _ fun _ _ ↦ (isOpen_lt continuous_abs continuous_const).measurableSet]
  simp only [Finset.prod_const, Finset.card_product, Finset.card_range,
    symPareto_abs_lt hβ hx1]
  have hrpow_mul : ((n : ℝ) ^ θ) ^ (-β) = (n : ℝ) ^ (-(θ * β)) := by
    rw [← Real.rpow_mul hn0.le, mul_neg]
  have hu_le_one : (n : ℝ) ^ (-(θ * β)) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos hn1 (neg_nonpos.mpr (mul_pos hθ hβ0).le)
  have hu_nonneg : 0 ≤ 1 - (n : ℝ) ^ (-(θ * β)) := sub_nonneg.mpr hu_le_one
  rw [hrpow_mul, ← ENNReal.ofReal_pow hu_nonneg]
  refine ENNReal.ofReal_le_ofReal ?_
  have hexp1 : 1 - (n : ℝ) ^ (-(θ * β)) ≤ Real.exp (-(n : ℝ) ^ (-(θ * β))) := by
    linarith [Real.add_one_le_exp (-(n : ℝ) ^ (-(θ * β)))]
  calc
    (1 - (n : ℝ) ^ (-(θ * β))) ^ (n * n)
      ≤ (Real.exp (-(n : ℝ) ^ (-(θ * β)))) ^ (n * n) :=
        pow_le_pow_left₀ hu_nonneg hexp1 (n * n)
    _ = Real.exp (↑(n * n) * (-(n : ℝ) ^ (-(θ * β)))) :=
        (Real.exp_nat_mul _ (n * n)).symm
    _ = Real.exp (-(n : ℝ) ^ (2 - θ * β)) := by
        congr 1
        have h2 : (↑(n * n) : ℝ) = (n : ℝ) ^ (2 : ℝ) := by
          rw [Nat.cast_mul, ← sq, ← Real.rpow_natCast]
          norm_num
        rw [h2, mul_neg, ← Real.rpow_add hn0, sub_eq_add_neg]

private lemma tendsto_paretoArrayMeasure_smallEntriesEvent {β θ : ℝ} (hβ : 1 < β) (hθ : 0 < θ)
    (hγ : 0 < 2 - θ * β) :
    Filter.Tendsto (fun n ↦ paretoArrayMeasure β (smallEntriesEvent θ n))
      Filter.atTop (nhds 0) := by
  have hexp_real : Filter.Tendsto (fun n : ℕ ↦ Real.exp (-(n : ℝ) ^ (2 - θ * β)))
      Filter.atTop (nhds 0) :=
    Real.tendsto_exp_atBot.comp
      (Filter.tendsto_neg_atTop_atBot.comp
        ((tendsto_rpow_atTop hγ).comp tendsto_natCast_atTop_atTop))
  have hexp : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (Real.exp (-(n : ℝ) ^ (2 - θ * β))))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hexp_real
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hexp
    (Eventually.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact paretoArrayMeasure_smallEntriesEvent_le hβ hθ hn

end MaxEntryBound

/-! ### Uniform Chebyshev Bound for Independent Gaussian Columns -/

section GaussianRowBound

private def stdGaussianColMeasure : Measure (ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ gaussianReal 0 1

private def stdGaussianArrayMeasure : Measure (ℕ → ℕ → ℝ) :=
  Measure.infinitePi fun _ : ℕ ↦ stdGaussianColMeasure

private instance : IsProbabilityMeasure stdGaussianColMeasure := by
  unfold stdGaussianColMeasure
  infer_instance

private instance : IsProbabilityMeasure stdGaussianArrayMeasure := by
  unfold stdGaussianArrayMeasure
  infer_instance

private lemma hasLaw_finsetSum_mul_stdGaussianColMeasure {n : ℕ} (c : Fin n → ℝ)
    (s : Finset (Fin n)) :
    HasLaw (∑ j ∈ s, fun col : ℕ → ℝ ↦ c j * col j.1)
      (gaussianReal 0 (∑ j ∈ s, NNReal.mk ((c j) ^ 2) (sq_nonneg _))) stdGaussianColMeasure := by
  classical
  have hcoord : iIndepFun (fun i (col : ℕ → ℝ) ↦ col i) stdGaussianColMeasure :=
    iIndepFun_infinitePi (P := fun _ : ℕ ↦ gaussianReal 0 1) (X := fun _ x ↦ x)
      (fun _ ↦ measurable_id)
  have hf_indep : iIndepFun (fun j : Fin n ↦ fun col : ℕ → ℝ ↦ c j * col j.1)
      stdGaussianColMeasure :=
    (hcoord.precomp Fin.val_injective).comp (g := fun j x ↦ c j * x) (fun _ ↦ by fun_prop)
  induction s using Finset.induction with
  | empty =>
      simp only [Finset.sum_empty, gaussianReal_zero_var]
      exact hasLaw_dirac_of_ae_eq Filter.EventuallyEq.rfl
  | insert j₀ s hj₀ ih =>
      have hterm : HasLaw (fun col : ℕ → ℝ ↦ c j₀ * col j₀.1)
          (gaussianReal 0 (NNReal.mk ((c j₀) ^ 2) (sq_nonneg _))) stdGaussianColMeasure := by
        simpa only [stdGaussianColMeasure, Function.eval, mul_zero, mul_one] using
          gaussianReal_const_mul
            ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) j₀.1).hasLaw)
            (c j₀)
      have hind : IndepFun (fun col : ℕ → ℝ ↦ c j₀ * col j₀.1)
          (∑ j ∈ s, fun col : ℕ → ℝ ↦ c j * col j.1) stdGaussianColMeasure :=
        (hf_indep.indepFun_finsetSum_of_notMem (fun _ ↦ by fun_prop) hj₀).symm
      rw [Finset.sum_insert hj₀, Finset.sum_insert hj₀]
      have hadd := hind.hasLaw_add hterm ih
      rwa [gaussianReal_conv_gaussianReal, zero_add] at hadd

private lemma hasLaw_normalizedLinear_stdGaussianColMeasure {n : ℕ} (c : Fin n → ℝ) {σ : ℝ}
    (hσ : 0 < σ) (hσ_sq : ∑ j : Fin n, (c j) ^ 2 = σ ^ 2) :
    HasLaw (fun col : ℕ → ℝ ↦ σ⁻¹ * ∑ j : Fin n, c j * col j.1)
      (gaussianReal 0 1) stdGaussianColMeasure := by
  have hsum := hasLaw_finsetSum_mul_stdGaussianColMeasure c Finset.univ
  have hmul := gaussianReal_const_mul hsum σ⁻¹
  have hv : NNReal.mk ((σ⁻¹) ^ 2) (sq_nonneg _) *
      (∑ j : Fin n, NNReal.mk ((c j) ^ 2) (sq_nonneg _)) = 1 := by
    ext
    push_cast
    rw [hσ_sq, inv_pow]
    exact inv_mul_cancel₀ (pow_ne_zero 2 hσ.ne')
  rw [mul_zero, hv] at hmul
  refine hmul.congr (ae_of_all _ fun col ↦ ?_)
  simp [Finset.sum_apply]

private lemma one_half_lt_sqrt_two_div_pi : (1 / 2 : ℝ) < Real.sqrt (2 / Real.pi) := by
  rw [Real.lt_sqrt (by norm_num)]
  rw [lt_div_iff₀ Real.pi_pos]
  linarith [Real.pi_lt_four]

private lemma stdGaussianArrayMeasure_sum_abs_le {n : ℕ} (hn : 1 ≤ n) (c : Fin n → ℝ) {σ : ℝ}
    (hσ : 0 < σ) (hσ_sq : ∑ j : Fin n, (c j) ^ 2 = σ ^ 2) :
    stdGaussianArrayMeasure
      {ω₂ | ∑ k : Fin n, |σ⁻¹ * ∑ j : Fin n, c j * ω₂ k.1 j.1| ≤ (n : ℝ) / 4} ≤
        ENNReal.ofReal (16 / (n : ℝ)) := by
  let L : (ℕ → ℝ) → ℝ := fun col ↦ σ⁻¹ * ∑ j : Fin n, c j * col j.1
  have hL_meas : Measurable L := by
    unfold L
    fun_prop
  have hL_law : HasLaw L (gaussianReal 0 1) stdGaussianColMeasure :=
    hasLaw_normalizedLinear_stdGaussianColMeasure c hσ hσ_sq
  let Y : Fin n → (ℕ → ℕ → ℝ) → ℝ := fun k ω₂ ↦ |L (ω₂ k.1)|
  have hY_indep : iIndepFun Y stdGaussianArrayMeasure := by
    have hnat : iIndepFun (fun i : ℕ ↦ fun ω₂ : ℕ → ℕ → ℝ ↦ |L (ω₂ i)|)
        stdGaussianArrayMeasure :=
      iIndepFun_infinitePi (P := fun _ : ℕ ↦ stdGaussianColMeasure)
        (X := fun _ col ↦ |L col|) (fun _ ↦ continuous_abs.measurable.comp hL_meas)
    exact hnat.precomp Fin.val_injective
  have hZ_law (k : Fin n) :
      HasLaw (fun ω₂ : ℕ → ℕ → ℝ ↦ L (ω₂ k.1)) (gaussianReal 0 1) stdGaussianArrayMeasure :=
    hL_law.fun_comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stdGaussianColMeasure) k.1).hasLaw
  have hY_memLp (k : Fin n) : MemLp (Y k) 2 stdGaussianArrayMeasure :=
    (hZ_law k).memLp_fun_comp (memLp_id_gaussianReal 2).abs
  have hY_mean (k : Fin n) :
      stdGaussianArrayMeasure[Y k] = Real.sqrt (2 / Real.pi) := by
    have h := (hZ_law k).integral_comp
      (TauCeti.Probability.integrable_abs_gaussianReal 0 1).aestronglyMeasurable
    simpa only [Y, Function.comp_def, TauCeti.Probability.integral_abs_gaussianReal,
      NNReal.coe_one, mul_one] using h
  have hY_var (k : Fin n) : Var[Y k; stdGaussianArrayMeasure] ≤ 1 := by
    refine (variance_le_expectation_sq (hY_memLp k).aestronglyMeasurable).trans_eq ?_
    have hsq : stdGaussianArrayMeasure[Y k ^ 2] = ∫ x, x ^ 2 ∂gaussianReal 0 1 := by
      have h := (hZ_law k).integral_comp (f := fun x : ℝ ↦ x ^ 2)
        ((memLp_id_gaussianReal 2).integrable_sq.aestronglyMeasurable)
      simpa only [Y, Pi.pow_apply, Function.comp_def, sq_abs] using h
    rw [hsq, TauCeti.Probability.integral_sq_gaussianReal]
    norm_num
  let S : (ℕ → ℕ → ℝ) → ℝ := ∑ k : Fin n, Y k
  have hS_memLp : MemLp S 2 stdGaussianArrayMeasure :=
    memLp_finsetSum' Finset.univ fun k _ ↦ hY_memLp k
  have hS_mean : stdGaussianArrayMeasure[S] = (n : ℝ) * Real.sqrt (2 / Real.pi) := by
    have hsum_apply : stdGaussianArrayMeasure[S] =
        ∫ ω₂, ∑ k ∈ Finset.univ, Y k ω₂ ∂stdGaussianArrayMeasure := by
      simp [S, Finset.sum_apply]
    rw [hsum_apply, integral_finsetSum Finset.univ fun k _ ↦ (hY_memLp k).integrable one_le_two]
    simp [hY_mean]
  have hS_var : Var[S; stdGaussianArrayMeasure] ≤ (n : ℝ) := by
    unfold S
    rw [IndepFun.variance_sum (fun k _ ↦ hY_memLp k)
      (fun i _ j _ hij ↦ hY_indep.indepFun hij)]
    calc
      ∑ k : Fin n, Var[Y k; stdGaussianArrayMeasure] ≤ ∑ _k : Fin n, (1 : ℝ) :=
        Finset.sum_le_sum fun k _ ↦ hY_var k
      _ = (n : ℝ) := by simp
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hmean_gt : (n : ℝ) / 2 < stdGaussianArrayMeasure[S] := by
    rw [hS_mean, div_eq_mul_one_div]
    exact mul_lt_mul_of_pos_left one_half_lt_sqrt_two_div_pi hn_pos
  have hsub : {ω₂ : ℕ → ℕ → ℝ | ∑ k : Fin n, |σ⁻¹ * ∑ j : Fin n, c j * ω₂ k.1 j.1| ≤ (n : ℝ) / 4}
      ⊆ {ω₂ : ℕ → ℕ → ℝ | (n : ℝ) / 4 ≤ |S ω₂ - stdGaussianArrayMeasure[S]|} := by
    intro ω₂ hω₂
    simp only [mem_ofPred_eq] at hω₂ ⊢
    have hSω : S ω₂ ≤ (n : ℝ) / 4 := by
      simpa only [S, Y, L, Finset.sum_apply] using hω₂
    have hdiff : (n : ℝ) / 4 ≤ stdGaussianArrayMeasure[S] - S ω₂ := by linarith
    exact hdiff.trans
      ((le_abs_self (stdGaussianArrayMeasure[S] - S ω₂)).trans_eq (abs_sub_comm _ _))
  calc
    stdGaussianArrayMeasure
        {ω₂ | ∑ k : Fin n, |σ⁻¹ * ∑ j : Fin n, c j * ω₂ k.1 j.1| ≤ (n : ℝ) / 4}
      ≤ stdGaussianArrayMeasure {ω₂ | (n : ℝ) / 4 ≤ |S ω₂ - stdGaussianArrayMeasure[S]|} :=
        measure_mono hsub
    _ ≤ ENNReal.ofReal (Var[S; stdGaussianArrayMeasure] / ((n : ℝ) / 4) ^ 2) :=
        meas_ge_le_variance_div_sq hS_memLp (by positivity)
    _ ≤ ENNReal.ofReal (16 / (n : ℝ)) := by
        refine ENNReal.ofReal_le_ofReal ?_
        calc
          Var[S; stdGaussianArrayMeasure] / ((n : ℝ) / 4) ^ 2
            ≤ (n : ℝ) / ((n : ℝ) / 4) ^ 2 :=
              div_le_div_of_nonneg_right hS_var (sq_nonneg _)
          _ = 16 / (n : ℝ) := by
              field_simp [hn_pos.ne']
              ring

end GaussianRowBound

/-! ### Joint Product Space Assembly and Proof of Moment Optimality -/

section ProductSpaceConstruction

private lemma iIndepFun_comp_hasLaw {ι Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {proj : Ω → Ω'} (hproj_meas : Measurable proj) (hproj_law : HasLaw proj Q P)
    {X : ι → Ω' → ℝ} (hX_meas : ∀ i, Measurable (X i)) (hX : iIndepFun X Q) :
    iIndepFun (fun i ω ↦ X i (proj ω)) P := by
  rw [iIndepFun_iff_map_fun_eq_infinitePi_map (X := fun i ω ↦ X i (proj ω))
    (fun i ↦ (hX_meas i).comp hproj_meas)]
  have hcomp : (fun ω i ↦ X i (proj ω)) = (fun ω' i ↦ X i ω') ∘ proj := by rfl
  rw [hcomp, ← Measure.map_map (measurable_pi_iff.mpr hX_meas) hproj_meas, hproj_law.map_eq,
    (iIndepFun_iff_map_fun_eq_infinitePi_map hX_meas).mp hX]
  congr 1 with i
  rw [← Function.comp_def, ← Measure.map_map (hX_meas i) hproj_meas, hproj_law.map_eq]

private lemma measurableSet_opNorm_mul_submatrixFin_le (n : ℕ) {r : ℝ} (hr : 0 ≤ r) :
    MeasurableSet
      {ω : (ℕ × ℕ → ℝ) × (ℕ → ℕ → ℝ) |
        ‖submatrixFin (fun i j ↦ ω.1 (i, j)) n n *
          submatrixFin (fun j k ↦ ω.2 k j) n n‖ ≤ r} := by
  have hset :
      {ω : (ℕ × ℕ → ℝ) × (ℕ → ℕ → ℝ) |
        ‖submatrixFin (fun i j ↦ ω.1 (i, j)) n n *
          submatrixFin (fun j k ↦ ω.2 k j) n n‖ ≤ r} =
      ⋂ i : Fin n, {ω : (ℕ × ℕ → ℝ) × (ℕ → ℕ → ℝ) |
        ∑ k : Fin n, |∑ j : Fin n, ω.1 (i.1, j.1) * ω.2 k.1 j.1| ≤ r} := by
    ext ω
    simp only [mem_ofPred_eq, mem_iInter, linfty_opNorm_le_iff_of_nonneg hr,
      Matrix.mul_apply, submatrixFin_apply]
  rw [hset]
  refine MeasurableSet.iInter fun i ↦ measurableSet_le ?_ measurable_const
  fun_prop

private lemma stdGaussianArrayMeasure_fiber_le {n : ℕ} (hn : 1 ≤ n) {θ r : ℝ}
    (hr : r < (n : ℝ) ^ θ * ((n : ℝ) / 4)) {ω₁ : ℕ × ℕ → ℝ}
    (hω₁ : ω₁ ∉ smallEntriesEvent θ n) :
    stdGaussianArrayMeasure
      {ω₂ : ℕ → ℕ → ℝ |
        ‖submatrixFin (fun i j ↦ ω₁ (i, j)) n n *
          submatrixFin (fun j k ↦ ω₂ k j) n n‖ ≤ r} ≤
        ENNReal.ofReal (16 / (n : ℝ)) := by
  simp only [smallEntriesEvent, mem_ofPred_eq] at hω₁
  push Not at hω₁
  obtain ⟨i₀, j₀, hij₀⟩ := hω₁
  let c : Fin n → ℝ := fun j ↦ ω₁ (i₀.1, j.1)
  let σ : ℝ := Real.sqrt (∑ j : Fin n, (c j) ^ 2)
  have hsq_le : (c j₀) ^ 2 ≤ ∑ j : Fin n, (c j) ^ 2 :=
    Finset.single_le_sum (fun j _ ↦ sq_nonneg (c j)) (Finset.mem_univ j₀)
  have hσ_ge : (n : ℝ) ^ θ ≤ σ := by
    calc
      (n : ℝ) ^ θ ≤ |c j₀| := hij₀
      _ = Real.sqrt ((c j₀) ^ 2) := (Real.sqrt_sq_eq_abs (c j₀)).symm
      _ ≤ σ := Real.sqrt_le_sqrt hsq_le
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hσ_pos : 0 < σ := (Real.rpow_pos_of_pos hn_pos θ).trans_le hσ_ge
  have hσ_sq : ∑ j : Fin n, (c j) ^ 2 = σ ^ 2 :=
    (Real.sq_sqrt (Finset.sum_nonneg fun j _ ↦ sq_nonneg (c j))).symm
  refine (measure_mono ?_).trans (stdGaussianArrayMeasure_sum_abs_le hn c hσ_pos hσ_sq)
  intro ω₂ hω₂
  simp only [mem_ofPred_eq] at hω₂ ⊢
  have hrow_le :
      ∑ k : Fin n,
        |(submatrixFin (fun i j ↦ ω₁ (i, j)) n n *
            submatrixFin (fun j k ↦ ω₂ k j) n n) i₀ k| ≤ r :=
    (sum_abs_le_linfty_opNorm _ i₀).trans hω₂
  have hrow_eq :
      ∑ k : Fin n,
        |(submatrixFin (fun i j ↦ ω₁ (i, j)) n n *
            submatrixFin (fun j k ↦ ω₂ k j) n n) i₀ k| =
        σ * ∑ k : Fin n, |σ⁻¹ * ∑ j : Fin n, c j * ω₂ k.1 j.1| := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [Matrix.mul_apply, submatrixFin_apply, c]
    calc
      |∑ j : Fin n, ω₁ (i₀.1, j.1) * ω₂ k.1 j.1|
        = |σ * (σ⁻¹ * ∑ j : Fin n, ω₁ (i₀.1, j.1) * ω₂ k.1 j.1)| := by
            rw [mul_inv_cancel_left₀ hσ_pos.ne']
      _ = σ * |σ⁻¹ * ∑ j : Fin n, ω₁ (i₀.1, j.1) * ω₂ k.1 j.1| := by
            rw [abs_mul, abs_of_pos hσ_pos]
  have hlt : σ * ∑ k : Fin n, |σ⁻¹ * ∑ j : Fin n, c j * ω₂ k.1 j.1| < σ * ((n : ℝ) / 4) := by
    calc
      σ * ∑ k : Fin n, |σ⁻¹ * ∑ j : Fin n, c j * ω₂ k.1 j.1| ≤ r := hrow_eq ▸ hrow_le
      _ < (n : ℝ) ^ θ * ((n : ℝ) / 4) := hr
      _ ≤ σ * ((n : ℝ) / 4) :=
          mul_le_mul_of_nonneg_right hσ_ge (by positivity)
  exact (lt_of_mul_lt_mul_left hlt hσ_pos.le).le

/-- Optimality of the fourth-moment hypothesis for the $\ell^\infty \to \ell^\infty$ operator norm
of a product of two independent i.i.d. centered random matrices: there exists $\varepsilon_0 > 0$
such that for every $\varepsilon \in (0, \varepsilon_0)$, one can construct a probability space
`(Ω, P)` and two independent infinite i.i.d. centered arrays `A, B : ℕ → ℕ → Ω → ℝ` for which
`B 0 0` has finite moments of every order, `A 0 0` belongs to `L^{4 - 10 ε}`, and the real
probability that the product of their `n × n` top-left submatrices has operator norm at most
`n ^ (3 / 2 + ε)` tends to `0` as `n → ∞`. -/
theorem exists_iid_centered_matrices_moment_four_sub_ten_mul_norm_mul_tendsto_zero :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (A B : ℕ → ℕ → Ω → ℝ),
        IndepFun (fun ω (ij : ℕ × ℕ) ↦ A ij.1 ij.2 ω)
          (fun ω (jk : ℕ × ℕ) ↦ B jk.1 jk.2 ω) P ∧
        iIndepFun (Function.uncurry A) P ∧
        iIndepFun (Function.uncurry B) P ∧
        (∀ i j, IdentDistrib (A i j) (A 0 0) P P) ∧
        (∀ j k, IdentDistrib (B j k) (B 0 0) P P) ∧
        ∫ ω, A 0 0 ω ∂P = 0 ∧
        ∫ ω, B 0 0 ω ∂P = 0 ∧
        (∀ q : ℝ≥0, MemLp (B 0 0) (q : ℝ≥0∞) P) ∧
        MemLp (A 0 0) (ENNReal.ofReal (4 - 10 * ε)) P ∧
        Filter.Tendsto
          (fun n : ℕ ↦ P.real {ω |
            ‖submatrixFin (fun i j ↦ A i j ω) n n *
              submatrixFin (fun j k ↦ B j k ω) n n‖ ≤
                (n : ℝ) ^ ((3 : ℝ) / 2 + ε)})
          Filter.atTop (nhds 0) := by
  refine ⟨1 / 36, by norm_num, fun ε hε ↦ ?_⟩
  rcases hε with ⟨hε_pos, hε_lt⟩
  let β : ℝ := 4 - 9 * ε
  let p : ℝ := 4 - 10 * ε
  let θ : ℝ := 1 / 2 + 17 / 16 * ε
  have hβ : 1 < β := by linarith
  have hp_pos : 0 < p := by linarith
  have hpβ : p < β := by linarith
  have hθ_pos : 0 < θ := by positivity
  have hγ_pos : 0 < 2 - θ * β := by
    have hid : 2 - θ * β = ε / 4 + 153 / 16 * ε ^ 2 := by
      unfold θ β
      ring
    rw [hid]
    positivity
  have _ : IsProbabilityMeasure (symPareto β) := isProbabilityMeasure_symPareto hβ
  have _ : IsProbabilityMeasure (paretoArrayMeasure β) := by
    unfold paretoArrayMeasure
    infer_instance
  let Ω : Type := (ℕ × ℕ → ℝ) × (ℕ → ℕ → ℝ)
  let P : Measure Ω := (paretoArrayMeasure β).prod stdGaussianArrayMeasure
  let A : ℕ → ℕ → Ω → ℝ := fun i j ω ↦ ω.1 (i, j)
  let B : ℕ → ℕ → Ω → ℝ := fun j k ω ↦ ω.2 k j
  refine ⟨Ω, inferInstance, P, inferInstance, A, B, ?_⟩
  have hfst_law : HasLaw Prod.fst (paretoArrayMeasure β) P := measurePreserving_fst.hasLaw
  have hsnd_law : HasLaw Prod.snd stdGaussianArrayMeasure P := measurePreserving_snd.hasLaw
  have hA_law (i j : ℕ) : HasLaw (A i j) (symPareto β) P :=
    (measurePreserving_eval_infinitePi (fun _ : ℕ × ℕ ↦ symPareto β) (i, j)).hasLaw.comp hfst_law
  have hB_law (j k : ℕ) : HasLaw (B j k) (gaussianReal 0 1) P :=
    ((measurePreserving_eval_infinitePi (fun _ : ℕ ↦ gaussianReal 0 1) j).hasLaw.comp
      (measurePreserving_eval_infinitePi (fun _ : ℕ ↦ stdGaussianColMeasure) k).hasLaw).comp
      hsnd_law
  have hindep_AB :
      IndepFun (fun ω (ij : ℕ × ℕ) ↦ A ij.1 ij.2 ω)
        (fun ω (jk : ℕ × ℕ) ↦ B jk.1 jk.2 ω) P := by
    have hfst_snd : IndepFun (Prod.fst : Ω → ℕ × ℕ → ℝ) Prod.snd P :=
      (indepFun_iff_hasLaw_prodMk_prod hfst_law hsnd_law).mpr .id
    exact hfst_snd.comp (φ := fun ω₁ (ij : ℕ × ℕ) ↦ ω₁ (ij.1, ij.2))
      (ψ := fun ω₂ (jk : ℕ × ℕ) ↦ ω₂ jk.2 jk.1) (by fun_prop) (by fun_prop)
  have hiIndep_A : iIndepFun (Function.uncurry A) P := by
    have hPA : iIndepFun (fun (ij : ℕ × ℕ) (ω₁ : ℕ × ℕ → ℝ) ↦ ω₁ ij) (paretoArrayMeasure β) :=
      iIndepFun_infinitePi (P := fun _ : ℕ × ℕ ↦ symPareto β) (X := fun _ x ↦ x)
        (fun _ ↦ measurable_id)
    exact iIndepFun_comp_hasLaw measurable_fst hfst_law (fun _ ↦ by fun_prop) hPA
  have hiIndep_B : iIndepFun (Function.uncurry B) P := by
    have hPB₀ : iIndepFun (fun (kj : ℕ × ℕ) (ω₂ : ℕ → ℕ → ℝ) ↦ ω₂ kj.1 kj.2)
        stdGaussianArrayMeasure :=
      iIndepFun_uncurry_infinitePi' (fun _ _ ↦ gaussianReal 0 1) (fun _ _ ↦ measurable_id)
    have hPB : iIndepFun (fun (jk : ℕ × ℕ) (ω₂ : ℕ → ℕ → ℝ) ↦ ω₂ jk.2 jk.1)
        stdGaussianArrayMeasure :=
      hPB₀.precomp (Equiv.prodComm ℕ ℕ).injective
    exact iIndepFun_comp_hasLaw measurable_snd hsnd_law (fun _ ↦ by fun_prop) hPB
  have hident_A (i j : ℕ) : IdentDistrib (A i j) (A 0 0) P P :=
    ⟨(hA_law i j).aemeasurable, (hA_law 0 0).aemeasurable,
      (hA_law i j).map_eq.trans (hA_law 0 0).map_eq.symm⟩
  have hident_B (j k : ℕ) : IdentDistrib (B j k) (B 0 0) P P :=
    ⟨(hB_law j k).aemeasurable, (hB_law 0 0).aemeasurable,
      (hB_law j k).map_eq.trans (hB_law 0 0).map_eq.symm⟩
  have hmean_A : ∫ ω, A 0 0 ω ∂P = 0 :=
    (hA_law 0 0).integral_eq.trans (integral_id_symPareto hβ)
  have hmean_B : ∫ ω, B 0 0 ω ∂P = 0 :=
    (hB_law 0 0).integral_eq.trans integral_id_gaussianReal
  have hmemLp_B (q : ℝ≥0) : MemLp (B 0 0) (q : ℝ≥0∞) P :=
    (hB_law 0 0).memLp (memLp_id_gaussianReal q)
  have hmemLp_A : MemLp (A 0 0) (ENNReal.ofReal (4 - 10 * ε)) P :=
    (hA_law 0 0).memLp (memLp_id_symPareto hβ hp_pos hpβ)
  refine ⟨hindep_AB, hiIndep_A, hiIndep_B, hident_A, hident_B, hmean_A, hmean_B,
    hmemLp_B, hmemLp_A, ?_⟩
  let E : ℕ → Set Ω := fun n ↦
    {ω | ‖submatrixFin (fun i j ↦ A i j ω) n n *
      submatrixFin (fun j k ↦ B j k ω) n n‖ ≤ (n : ℝ) ^ ((3 : ℝ) / 2 + ε)}
  have hgrowth : ∀ᶠ n : ℕ in Filter.atTop,
      (n : ℝ) ^ ((3 : ℝ) / 2 + ε) < (n : ℝ) ^ θ * ((n : ℝ) / 4) := by
    have hexp_pos : 0 < (1 / 16 : ℝ) * ε := by positivity
    have h4 : ∀ᶠ n : ℕ in Filter.atTop, (4 : ℝ) < (n : ℝ) ^ ((1 / 16 : ℝ) * ε) :=
      (((tendsto_rpow_atTop hexp_pos).comp tendsto_natCast_atTop_atTop).eventually_gt_atTop 4)
    filter_upwards [eventually_ge_atTop 1, h4] with n hn hn4
    have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
    have hrpow_pos : 0 < (n : ℝ) ^ ((3 : ℝ) / 2 + ε) := Real.rpow_pos_of_pos hn_pos _
    have hsplit : (n : ℝ) ^ θ * ((n : ℝ) / 4) =
        (n : ℝ) ^ ((3 : ℝ) / 2 + ε) * ((n : ℝ) ^ ((1 / 16 : ℝ) * ε) / 4) := by
      have hexp_eq : θ + 1 = ((3 : ℝ) / 2 + ε) + (1 / 16 : ℝ) * ε := by
        unfold θ
        ring
      calc
        (n : ℝ) ^ θ * ((n : ℝ) / 4) = ((n : ℝ) ^ θ * (n : ℝ) ^ (1 : ℝ)) / 4 := by
          rw [Real.rpow_one, mul_div_assoc]
        _ = (n : ℝ) ^ (θ + 1) / 4 := by
          rw [← Real.rpow_add hn_pos]
        _ = ((n : ℝ) ^ ((3 : ℝ) / 2 + ε) * (n : ℝ) ^ ((1 / 16 : ℝ) * ε)) / 4 := by
          rw [hexp_eq, Real.rpow_add hn_pos]
        _ = (n : ℝ) ^ ((3 : ℝ) / 2 + ε) * ((n : ℝ) ^ ((1 / 16 : ℝ) * ε) / 4) :=
          mul_div_assoc _ _ _
    rw [hsplit]
    exact lt_mul_of_one_lt_right hrpow_pos ((one_lt_div (by norm_num)).mpr hn4)
  have hE_bound : ∀ᶠ n : ℕ in Filter.atTop,
      P (E n) ≤ paretoArrayMeasure β (smallEntriesEvent θ n) + ENNReal.ofReal (16 / (n : ℝ)) := by
    filter_upwards [eventually_ge_atTop 1, hgrowth] with n hn hr
    have hE_meas : MeasurableSet (E n) :=
      measurableSet_opNorm_mul_submatrixFin_le n (Real.rpow_nonneg (Nat.cast_nonneg n) _)
    rw [show P = (paretoArrayMeasure β).prod stdGaussianArrayMeasure from rfl,
      Measure.prod_apply hE_meas]
    have hpoint (ω₁ : ℕ × ℕ → ℝ) :
        stdGaussianArrayMeasure (Prod.mk ω₁ ⁻¹' E n) ≤
          (smallEntriesEvent θ n).indicator 1 ω₁ +
            ENNReal.ofReal (16 / (n : ℝ)) := by
      by_cases hω₁ : ω₁ ∈ smallEntriesEvent θ n
      · rw [indicator_of_mem hω₁, Pi.one_apply]
        exact prob_le_one.trans le_self_add
      · rw [indicator_of_notMem hω₁, zero_add]
        exact stdGaussianArrayMeasure_fiber_le hn hr hω₁
    calc
      ∫⁻ ω₁, stdGaussianArrayMeasure (Prod.mk ω₁ ⁻¹' E n) ∂paretoArrayMeasure β
        ≤ ∫⁻ ω₁, ((smallEntriesEvent θ n).indicator 1 ω₁ +
            ENNReal.ofReal (16 / (n : ℝ))) ∂paretoArrayMeasure β :=
          lintegral_mono hpoint
      _ = (∫⁻ ω₁, (smallEntriesEvent θ n).indicator 1 ω₁
            ∂paretoArrayMeasure β) + ENNReal.ofReal (16 / (n : ℝ)) := by
          rw [lintegral_add_right _ measurable_const, lintegral_const, measure_univ, mul_one]
      _ = paretoArrayMeasure β (smallEntriesEvent θ n) + ENNReal.ofReal (16 / (n : ℝ)) := by
          rw [lintegral_indicator_one (measurableSet_smallEntriesEvent θ n)]
  have h16 : Filter.Tendsto (fun n : ℕ ↦ ENNReal.ofReal (16 / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    have hreal : Filter.Tendsto (fun n : ℕ ↦ 16 / (n : ℝ)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp hreal
  have hsum_zero : Filter.Tendsto
      (fun n : ℕ ↦ paretoArrayMeasure β (smallEntriesEvent θ n) + ENNReal.ofReal (16 / (n : ℝ)))
      Filter.atTop (nhds 0) := by
    simpa only [add_zero] using
      (tendsto_paretoArrayMeasure_smallEntriesEvent hβ hθ_pos hγ_pos).add h16
  have hP_zero : Filter.Tendsto (fun n : ℕ ↦ P (E n)) Filter.atTop (nhds 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hsum_zero
      (Eventually.of_forall fun _ ↦ zero_le) hE_bound
  have hreal_zero : Filter.Tendsto (fun n : ℕ ↦ (P (E n)).toReal) Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hP_zero
  simpa only [measureReal_def] using hreal_zero

/-- `ℝ≥0∞`-valued measure formulation of
`exists_iid_centered_matrices_moment_four_sub_ten_mul_norm_mul_tendsto_zero`: for all
$\varepsilon \in (0, \varepsilon_0)$, there exist two independent i.i.d. centered arrays
`A, B : ℕ → ℕ → Ω → ℝ` with `B 0 0` having finite moments of every order and `A 0 0` belonging to
`L^{4 - 10 ε}` such that `P {ω | ‖A_n ω * B_n ω‖ ≤ n ^ (3 / 2 + ε)} → 0` as `n → ∞`. -/
theorem exists_iid_centered_matrices_moment_four_sub_ten_mul_measure_tendsto_zero :
    ∃ ε₀ > (0 : ℝ), ∀ ε ∈ Set.Ioo (0 : ℝ) ε₀,
      ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
        (A B : ℕ → ℕ → Ω → ℝ),
        IndepFun (fun ω (ij : ℕ × ℕ) ↦ A ij.1 ij.2 ω)
          (fun ω (jk : ℕ × ℕ) ↦ B jk.1 jk.2 ω) P ∧
        iIndepFun (Function.uncurry A) P ∧
        iIndepFun (Function.uncurry B) P ∧
        (∀ i j, IdentDistrib (A i j) (A 0 0) P P) ∧
        (∀ j k, IdentDistrib (B j k) (B 0 0) P P) ∧
        ∫ ω, A 0 0 ω ∂P = 0 ∧
        ∫ ω, B 0 0 ω ∂P = 0 ∧
        (∀ q : ℝ≥0, MemLp (B 0 0) (q : ℝ≥0∞) P) ∧
        MemLp (A 0 0) (ENNReal.ofReal (4 - 10 * ε)) P ∧
        Filter.Tendsto
          (fun n : ℕ ↦ P {ω |
            ‖submatrixFin (fun i j ↦ A i j ω) n n *
              submatrixFin (fun j k ↦ B j k ω) n n‖ ≤
                (n : ℝ) ^ ((3 : ℝ) / 2 + ε)})
          Filter.atTop (nhds 0) := by
  obtain ⟨ε₀, hε₀, h⟩ := exists_iid_centered_matrices_moment_four_sub_ten_mul_norm_mul_tendsto_zero
  refine ⟨ε₀, hε₀, fun ε hε ↦ ?_⟩
  obtain ⟨Ω, mΩ, P, hP, A, B, hindAB, hiA, hiB, hidA, hidB, hmA, hmB, hLpB, hLpA, htend⟩ :=
    h ε hε
  refine ⟨Ω, mΩ, P, hP, A, B, hindAB, hiA, hiB, hidA, hidB, hmA, hmB, hLpB, hLpA, ?_⟩
  have hofReal : Filter.Tendsto
      (fun n : ℕ ↦ ENNReal.ofReal (P.real {ω |
        ‖submatrixFin (fun i j ↦ A i j ω) n n *
          submatrixFin (fun j k ↦ B j k ω) n n‖ ≤ (n : ℝ) ^ ((3 : ℝ) / 2 + ε)}))
      Filter.atTop (nhds 0) := by
    simpa only [Function.comp_def, ENNReal.ofReal_zero] using
      (ENNReal.continuous_ofReal.tendsto 0).comp htend
  refine hofReal.congr fun n ↦ ?_
  rw [measureReal_def, ENNReal.ofReal_toReal (measure_ne_top P _)]

end ProductSpaceConstruction

end Papers.arxiv_2502_06711
