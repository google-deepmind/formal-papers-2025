module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "A Fresh Look at Bivariate
   Binomial Distributions", arXiv:2512.04132v4, https://arxiv.org/abs/2512.04132, DOI:
   https://doi.org/10.46298/entics.17042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04132.Defs
public import Papers.arxiv_2512_04132.BivBinomialDefs

import Mathlib.Data.Fintype.BigOperators
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Binomial.ConvolutionPower
import TauCeti.Probability.Distributions.Multinomial.Moments
import TauCeti.Probability.Distributions.Multinomial.Sampling
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Binomial and Multinomial Preliminary Lemmas

Formalization of Section 2.4 (Lemma 2.1 and Lemma 2.2) of Bart Jacobs, *A Fresh Look at Bivariate
Binomial Distributions* (`arXiv:2512.04132v4`), built on `TauCeti.Probability` and `Mathlib`
carriers under standard Lean axioms.

## Main declarations

- `binomialNatPMF_eq_pmfConvPow`, `pmfConv_binomialNatPMF`: binomial distributions as iterated
  convolutions of coin flips and closure under convolution.
- `validity_binomialNatPMF`, `validity_binomialPMF`, `pmfVar_binomialNatPMF`,
  `pmfVar_binomialPMF`: mean `K * r` and repaired variance `K * r * (1 - r)` of the binomial
  distribution.
- `binomialLem_var_counterexample_one`, `binomialLem_var_counterexample_two`,
  `binomialNatLem_var_counterexample_one`, `binomialNatLem_var_counterexample_two`,
  `not_forall_pmfVar_binomial_eq_erratum`, `not_forall_ge_two_pmfVar_binomial_eq_erratum`,
  `not_forall_pmfVar_binomialNat_eq_erratum`: explicit counterexamples and universal refutations
  of the source's variance formula `K * (K - 1) * r`.
- `binCountEquiv`, `map_binCountEquiv_binomialPMF`,
  `map_binCountEquiv_symm_multinomialSubPMF`: identification of binomial distributions with
  two-color multinomial distributions.
- `pmfConv_multinomialPMF`, `pmfConv_multinomialFinSuppPMF`: closure of multinomial distributions
  under convolution (for finite types and finite-support distributions on arbitrary carriers).
- `sum_multinomialPMF_mul_count`, `sum_multinomialPMF_mul_count_mul_count`,
  `sum_multinomialPMF_mul_count_sq`, `tsum_multinomialFinSuppPMF_mul_count`,
  `tsum_multinomialFinSuppPMF_mul_count_mul_count`, `tsum_multinomialFinSuppPMF_mul_count_sq`:
  first, cross-second, and second moments of multinomial cell counts.

## Source correspondence

- `bivariate-binomial.tex` (`arXiv:2512.04132v4`):
  - Lemma 2.1(1): `binomialNatPMF_eq_pmfConvPow`, `pmfConv_binomialNatPMF`.
  - Lemma 2.1(2): `validity_binomialNatPMF`, `validity_binomialPMF`, `pmfVar_binomialNatPMF`,
    `pmfVar_binomialPMF` (repairing the source's `K * (K - 1) * r`).
  - Lemma 2.2(1): `binCountEquiv`, `map_binCountEquiv_binomialPMF`,
    `map_binCountEquiv_symm_multinomialSubPMF`.
  - Lemma 2.2(2): `pmfConv_multinomialPMF`, `pmfConv_multinomialFinSuppPMF`.
  - Lemma 2.2(3): `sum_multinomialPMF_mul_count`, `sum_multinomialPMF_mul_count_mul_count`,
    `sum_multinomialPMF_mul_count_sq`, `tsum_multinomialFinSuppPMF_mul_count`,
    `tsum_multinomialFinSuppPMF_mul_count_mul_count`, `tsum_multinomialFinSuppPMF_mul_count_sq`.

## Formalization Notes

- Lemma 2.1(2) (`bivariate-binomial.tex:1106-1108`) states
  `var(binomial[K](r)) = K * (K - 1) * r`. This is false: the true variance is
  `K * r * (1 - r)` (`pmfVar_binomialPMF`, `pmfVar_binomialNatPMF`), refuted at `K = 1, r = 1/2`
  and `K = 2, r = 1/2` and universally by `not_forall_pmfVar_binomial_eq_erratum` and
  `not_forall_ge_two_pmfVar_binomial_eq_erratum`. See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2512_04132

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal ProbabilityTheory

/-! ### Binomial convolution and moments (`BinomialLem`) -/

/-- A binomial distribution on `ℕ` is the `K`-fold iterated convolution of the coin-flip
distribution. -/
theorem binomialNatPMF_eq_pmfConvPow (K : ℕ) (r : unitInterval) :
    binomialNatPMF K r = pmfConvPow K (flipNatPMF r) := by
  apply PMF.toMeasure_injective
  rw [toMeasure_binomialNatPMF, toMeasure_pmfConvPow, toMeasure_flipNatPMF]
  exact (TauCeti.Probability.bernoulliMeasure_convolutionPower r K).symm

/-- Binomial distributions on `ℕ` with the same coin bias are closed under convolution. -/
theorem pmfConv_binomialNatPMF (K L : ℕ) (r : unitInterval) :
    pmfConv (binomialNatPMF K r) (binomialNatPMF L r) = binomialNatPMF (K + L) r := by
  apply PMF.toMeasure_injective
  rw [toMeasure_pmfConv, toMeasure_binomialNatPMF, toMeasure_binomialNatPMF,
    toMeasure_binomialNatPMF]
  exact TauCeti.Probability.binomial_conv_binomial K L r

private lemma hasLaw_natCast_binomialNatPMF (K : ℕ) (r : unitInterval) :
    HasLaw (Nat.cast : ℕ → ℝ) Bin(ℝ, K, r) (binomialNatPMF K r).toMeasure := by
  refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  rw [toMeasure_binomialNatPMF]

private lemma hasLaw_finVal_binomialPMF (K : ℕ) (r : unitInterval) :
    HasLaw (fun n : Fin (K + 1) ↦ (n.1 : ℝ)) Bin(ℝ, K, r) (binomialPMF K r).toMeasure := by
  refine ⟨Measurable.of_discrete.aemeasurable, ?_⟩
  have hmap : ((binomialPMF K r).toMeasure).map (fun n : Fin (K + 1) ↦ (n.1 : ℝ)) =
      (((binomialPMF K r).toMeasure).map Fin.val).map (Nat.cast : ℕ → ℝ) := by
    rw [Measure.map_map Measurable.of_discrete Measurable.of_discrete]
    rfl
  rw [hmap, PMF.toMeasure_map _ _ Measurable.of_discrete, ← binomialNatPMF_def,
    toMeasure_binomialNatPMF]

private lemma validity_eq_integral_of_integrable {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (ω : PMF X) (p : X → ℝ) (hp : Integrable p ω.toMeasure) :
    validity ω p = ∫ x, p x ∂ω.toMeasure := by
  rw [validity_def, PMF.integral_eq_tsum ω p hp]
  simp [smul_eq_mul]

/-- Expected value (validity) of `binomialNatPMF K r` is `K * r`. -/
theorem validity_binomialNatPMF (K : ℕ) (r : unitInterval) :
    validity (binomialNatPMF K r) Nat.cast = (K : ℝ) * (r : ℝ) := by
  have hint : Integrable (Nat.cast : ℕ → ℝ) (binomialNatPMF K r).toMeasure := by
    rw [toMeasure_binomialNatPMF]
    exact ProbabilityTheory.integrable_binomial _
  rw [validity_eq_integral_of_integrable _ _ hint,
    ProbabilityTheory.integral_of_hasLaw_binomial (hasLaw_natCast_binomialNatPMF K r)]
  ring

/-- Expected value (validity) of `binomialPMF K r` is `K * r`. -/
theorem validity_binomialPMF (K : ℕ) (r : unitInterval) :
    validity (binomialPMF K r) (fun n ↦ (n.1 : ℝ)) = (K : ℝ) * (r : ℝ) := by
  rw [validity_eq_integral]
  rw [ProbabilityTheory.integral_of_hasLaw_binomial (hasLaw_finVal_binomialPMF K r)]
  ring

/-- Repaired variance of `binomialNatPMF K r` is `K * r * (1 - r)`. -/
theorem pmfVar_binomialNatPMF (K : ℕ) (r : unitInterval) :
    pmfVar (binomialNatPMF K r) Nat.cast = (K : ℝ) * (r : ℝ) * (1 - (r : ℝ)) := by
  have hcast : Integrable (Nat.cast : ℕ → ℝ) (binomialNatPMF K r).toMeasure := by
    rw [toMeasure_binomialNatPMF]
    exact ProbabilityTheory.integrable_binomial _
  have hsq : Integrable (fun k : ℕ ↦ (k : ℝ) * (k : ℝ)) (binomialNatPMF K r).toMeasure := by
    rw [toMeasure_binomialNatPMF]
    exact ProbabilityTheory.integrable_binomial _
  have hmem : MemLp (Nat.cast : ℕ → ℝ) 2 (binomialNatPMF K r).toMeasure := by
    rw [memLp_two_iff_integrable_sq (by fun_prop)]
    simpa only [sq] using hsq
  have hvar := ProbabilityTheory.variance_eq_sub hmem
  simp only [Pi.pow_apply] at hvar
  rw [pmfVar_def, validity_eq_integral_of_integrable _ _ hsq,
    validity_eq_integral_of_integrable _ _ hcast]
  have hsq_eq : (∫ k, (k : ℝ) * (k : ℝ) ∂(binomialNatPMF K r).toMeasure) =
      ∫ k, (k : ℝ) ^ 2 ∂(binomialNatPMF K r).toMeasure := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    ring
  rw [hsq_eq, ← hvar, (hasLaw_natCast_binomialNatPMF K r).variance_eq,
    TauCeti.Probability.variance_id_map_cast_binomial]
  ring

/-- Repaired variance of `binomialPMF K r` is `K * r * (1 - r)`. -/
theorem pmfVar_binomialPMF (K : ℕ) (r : unitInterval) :
    pmfVar (binomialPMF K r) (fun n ↦ (n.1 : ℝ)) = (K : ℝ) * (r : ℝ) * (1 - (r : ℝ)) := by
  rw [pmfVar_eq_variance, (hasLaw_finVal_binomialPMF K r).variance_eq,
    TauCeti.Probability.variance_id_map_cast_binomial]
  ring

/-- Concrete counterexample at `K = 1, r = 1/2` to the source's binomial variance formula
`K * (K - 1) * r` for `binomialPMF`. -/
theorem binomialLem_var_counterexample_one :
    let r : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    pmfVar (binomialPMF 1 r) (fun n ↦ (n.1 : ℝ)) ≠
      (1 : ℝ) * ((1 : ℝ) - 1) * (r : ℝ) := by
  intro r
  rw [pmfVar_binomialPMF]
  have hr : (r : ℝ) = 1 / 2 := rfl
  rw [hr]
  norm_num

/-- Concrete counterexample at `K = 2, r = 1/2` to the source's binomial variance formula
`K * (K - 1) * r` for `binomialPMF`. -/
theorem binomialLem_var_counterexample_two :
    let r : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    pmfVar (binomialPMF 2 r) (fun n ↦ (n.1 : ℝ)) ≠
      (2 : ℝ) * ((2 : ℝ) - 1) * (r : ℝ) := by
  intro r
  rw [pmfVar_binomialPMF]
  have hr : (r : ℝ) = 1 / 2 := rfl
  rw [hr]
  norm_num

/-- Concrete counterexample at `K = 1, r = 1/2` to the source's binomial variance formula
`K * (K - 1) * r` for `binomialNatPMF`. -/
theorem binomialNatLem_var_counterexample_one :
    let r : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    pmfVar (binomialNatPMF 1 r) Nat.cast ≠
      (1 : ℝ) * ((1 : ℝ) - 1) * (r : ℝ) := by
  intro r
  rw [pmfVar_binomialNatPMF]
  have hr : (r : ℝ) = 1 / 2 := rfl
  rw [hr]
  norm_num

/-- Concrete counterexample at `K = 2, r = 1/2` to the source's binomial variance formula
`K * (K - 1) * r` for `binomialNatPMF`. -/
theorem binomialNatLem_var_counterexample_two :
    let r : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
    pmfVar (binomialNatPMF 2 r) Nat.cast ≠
      (2 : ℝ) * ((2 : ℝ) - 1) * (r : ℝ) := by
  intro r
  rw [pmfVar_binomialNatPMF]
  have hr : (r : ℝ) = 1 / 2 := rfl
  rw [hr]
  norm_num

/-- Universal refutation of the source's binomial variance formula `K * (K - 1) * r` for
`binomialPMF`. -/
theorem not_forall_pmfVar_binomial_eq_erratum :
    ¬ (∀ (K : ℕ) (r : unitInterval),
      pmfVar (binomialPMF K r) (fun n ↦ (n.1 : ℝ)) = (K : ℝ) * ((K : ℝ) - 1) * (r : ℝ)) := by
  intro h
  have h1 := h 1 ⟨1 / 2, by norm_num, by norm_num⟩
  push_cast at h1
  exact binomialLem_var_counterexample_one h1

/-- Universal refutation of the source's binomial variance formula even restricted to `2 ≤ K`. -/
theorem not_forall_ge_two_pmfVar_binomial_eq_erratum :
    ¬ (∀ (K : ℕ) (_ : 2 ≤ K) (r : unitInterval),
      pmfVar (binomialPMF K r) (fun n ↦ (n.1 : ℝ)) = (K : ℝ) * ((K : ℝ) - 1) * (r : ℝ)) := by
  intro h
  have h2 := h 2 le_rfl ⟨1 / 2, by norm_num, by norm_num⟩
  push_cast at h2
  exact binomialLem_var_counterexample_two h2

/-- Universal refutation of the source's binomial variance formula `K * (K - 1) * r` for
`binomialNatPMF`. -/
theorem not_forall_pmfVar_binomialNat_eq_erratum :
    ¬ (∀ (K : ℕ) (r : unitInterval),
      pmfVar (binomialNatPMF K r) Nat.cast = (K : ℝ) * ((K : ℝ) - 1) * (r : ℝ)) := by
  intro h
  have h1 := h 1 ⟨1 / 2, by norm_num, by norm_num⟩
  push_cast at h1
  exact binomialNatLem_var_counterexample_one h1

/-! ### Multinomial identification, convolution, and moments (`MultinomialLem`) -/

/-- Canonical bijection `Fin (K + 1) ≃ {φ : Multiset (Fin 2) // φ.card = K}` sending
`n ↦ n • {1} + (K - n) • {0}`. -/
def binCountEquiv (K : ℕ) : Fin (K + 1) ≃ {φ : Multiset (Fin 2) // φ.card = K} where
  toFun n :=
    ⟨n.1 • ({1} : Multiset (Fin 2)) + (K - n.1) • ({0} : Multiset (Fin 2)), by
      have hn : n.1 ≤ K := Nat.lt_succ_iff.mp n.2
      simp only [Multiset.card_add, Multiset.card_nsmul, Multiset.card_singleton, mul_one]
      omega⟩
  invFun φ :=
    ⟨φ.1.count 1, Nat.lt_succ_of_le ((Multiset.count_le_card 1 φ.1).trans_eq φ.2)⟩
  left_inv n := by
    ext
    simp
  right_inv φ := by
    ext : 1
    apply Multiset.ext.mpr
    intro b
    have hcard : φ.1.count 0 + φ.1.count 1 = K := by
      have h := card_eq_sum_count φ.1
      rw [Fin.sum_univ_two, φ.2] at h
      exact h.symm
    fin_cases b
    · simp
      omega
    · simp

/-- Definitional equation for `binCountEquiv`. -/
lemma binCountEquiv_def (K : ℕ) (n : Fin (K + 1)) :
    (binCountEquiv K n).1 =
      n.1 • ({1} : Multiset (Fin 2)) + (K - n.1) • ({0} : Multiset (Fin 2)) := by rfl

/-- Underlying multiset of `binCountEquiv K n`. -/
@[simp]
lemma binCountEquiv_apply (K : ℕ) (n : Fin (K + 1)) :
    (binCountEquiv K n).1 =
      n.1 • ({1} : Multiset (Fin 2)) + (K - n.1) • ({0} : Multiset (Fin 2)) := by rfl

/-- Inverse application of `binCountEquiv`. -/
@[simp]
lemma binCountEquiv_symm_apply (K : ℕ) (φ : {φ : Multiset (Fin 2) // φ.card = K}) :
    (binCountEquiv K).symm φ =
      ⟨φ.1.count 1, Nat.lt_succ_of_le ((Multiset.count_le_card 1 φ.1).trans_eq φ.2)⟩ := by rfl

/-- Multiplicity of `1` in `binCountEquiv K n` equals `n`. -/
lemma count_one_binCountEquiv (K : ℕ) (n : Fin (K + 1)) :
    (binCountEquiv K n).1.count 1 = n.1 := by
  rw [binCountEquiv_apply]
  simp

/-- Multiplicity of `0` in `binCountEquiv K n` equals `K - n`. -/
lemma count_zero_binCountEquiv (K : ℕ) (n : Fin (K + 1)) :
    (binCountEquiv K n).1.count 0 = K - n.1 := by
  have h := card_eq_sum_count (binCountEquiv K n).1
  rw [Fin.sum_univ_two, (binCountEquiv K n).2, count_one_binCountEquiv] at h
  omega

/-- Identification of the binomial distribution with the two-color multinomial distribution. -/
theorem map_binCountEquiv_binomialPMF (K : ℕ) (r : unitInterval) :
    (binomialPMF K r).map (binCountEquiv K) = multinomialSubPMF K (flipEquiv r) := by
  ext φ
  rw [PMF.map_apply, multinomialSubPMF_apply, multinomialPMF_apply, ite_eq_left φ.2]
  let n : Fin (K + 1) := (binCountEquiv K).symm φ
  have hn_eq : binCountEquiv K n = φ := (binCountEquiv K).apply_symm_apply φ
  rw [tsum_eq_single n]
  · simp only [hn_eq, ↓reduceIte, binomialPMF_apply, flipEquiv_apply]
    have hcount1 : φ.1.count 1 = n.1 := rfl
    have hcount0 : φ.1.count 0 = K - n.1 := by
      have h := card_eq_sum_count φ.1
      rw [Fin.sum_univ_two, φ.2, hcount1] at h
      omega
    have hprod : ∏ x : Fin 2, flipPMF r x ^ φ.1.count x =
        ENNReal.ofReal (r : ℝ) ^ n.1 * ENNReal.ofReal (1 - (r : ℝ)) ^ (K - n.1) := by
      rw [Fin.prod_univ_two, flipPMF_zero, flipPMF_one, hcount0, hcount1, mul_comm]
    have hcoeff : multisetCoeff φ.1 = K.choose n.1 := by
      have h1 := prod_factorial_mul_multisetCoeff φ.1
      rw [Fin.prod_univ_two, φ.2, hcount0, hcount1] at h1
      have h2 : (K - n.1).factorial * n.1.factorial * K.choose n.1 = K.factorial := by
        have hle : n.1 ≤ K := Nat.lt_succ_iff.mp n.2
        have hc := Nat.choose_mul_factorial_mul_factorial hle
        nlinarith
      have hpos : 0 < (K - n.1).factorial * n.1.factorial :=
        Nat.mul_pos (Nat.factorial_pos _) (Nat.factorial_pos _)
      exact Nat.eq_of_mul_eq_mul_left hpos (h1.trans h2.symm)
    have h1r : 0 ≤ 1 - (r : ℝ) := sub_nonneg.mpr r.2.2
    rw [hprod, hcoeff, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_pow r.2.1,
      ← ENNReal.ofReal_pow h1r, ← ENNReal.ofReal_mul (pow_nonneg r.2.1 _),
      ← ENNReal.ofReal_mul (Nat.cast_nonneg _), mul_assoc]
  · intro m hm
    have hne : φ ≠ binCountEquiv K m := fun h ↦ hm ((binCountEquiv K).symm_apply_eq.mpr h).symm
    simp [hne]

/-- Inverse form of the binomial-multinomial square: pushing `multinomialSubPMF K ω` back along
`(binCountEquiv K).symm` recovers `binomialPMF K (flipEquiv.symm ω)`. -/
theorem map_binCountEquiv_symm_multinomialSubPMF (K : ℕ) (ω : PMF (Fin 2)) :
    (multinomialSubPMF K ω).map (binCountEquiv K).symm = binomialPMF K (flipEquiv.symm ω) := by
  have h := map_binCountEquiv_binomialPMF K (flipEquiv.symm ω)
  rw [Equiv.apply_symm_apply] at h
  rw [← h, PMF.map_comp]
  have hid : (⇑(binCountEquiv K).symm ∘ ⇑(binCountEquiv K)) = id :=
    funext (binCountEquiv K).symm_apply_apply
  rw [hid, PMF.map_id]

private lemma toMeasure_pmfConv_fun {X : Type*} [Finite X] (μ ν : PMF (X → ℕ)) :
    (pmfConv μ ν).toMeasure = μ.toMeasure ∗ ν.toMeasure := by
  let _ : MeasurableSpace (X → ℕ) := MeasurableSpace.pi
  let _ : DiscreteMeasurableSpace (X → ℕ) :=
    ⟨fun s ↦ by
      have : MeasurableSingletonClass (X → ℕ) := inferInstance
      exact Set.Countable.measurableSet (Set.to_countable s)⟩
  exact toMeasure_pmfConv μ ν

/-- Multinomial distributions on a finite type are closed under convolution. -/
theorem pmfConv_multinomialPMF {X : Type*} [Fintype X] [DecidableEq X] (K L : ℕ) (ω : PMF X) :
    pmfConv (multinomialPMF K ω) (multinomialPMF L ω) = multinomialPMF (K + L) ω := by
  have hmap : (pmfConv (multinomialPMF K ω) (multinomialPMF L ω)).map (multisetEquivFun X) =
      (multinomialPMF (K + L) ω).map (multisetEquivFun X) := by
    change (pmfConv (multinomialPMF K ω) (multinomialPMF L ω)).map
        (multisetEquivFun X).toAddMonoidHom =
      (multinomialPMF (K + L) ω).map (multisetEquivFun X)
    rw [map_pmfConv (multisetEquivFun X).toAddMonoidHom]
    apply PMF.toMeasure_injective
    simp only [AddEquiv.coe_toAddMonoidHom]
    rw [toMeasure_pmfConv_fun, toMeasure_map_multisetEquivFun_multinomialPMF,
      toMeasure_map_multisetEquivFun_multinomialPMF,
      toMeasure_map_multisetEquivFun_multinomialPMF,
      ← TauCeti.Probability.convolutionPower_multinomialMeasure_one K (pmfToStdSimplex ω),
      ← TauCeti.Probability.convolutionPower_multinomialMeasure_one L (pmfToStdSimplex ω),
      ← TauCeti.Probability.convolutionPower_multinomialMeasure_one (K + L) (pmfToStdSimplex ω),
      Measure.convolutionPower_add]
  have hcomp := congrArg (PMF.map (multisetEquivFun X).symm) hmap
  simp only [PMF.map_comp] at hcomp
  have hid : (⇑(multisetEquivFun X).symm ∘ ⇑(multisetEquivFun X)) = id :=
    funext (multisetEquivFun X).symm_apply_apply
  simpa only [hid, PMF.map_id] using hcomp

private lemma sum_multinomialPMF_mul_eq_integral {X : Type*} [Fintype X] [DecidableEq X]
    (K : ℕ) (ω : PMF X) (f : (X → ℕ) → ℝ) :
    ∑ φ ∈ multisetCardFinset X K, (multinomialPMF K ω φ).toReal * f (fun x ↦ φ.count x) =
      ∫ k : X → ℕ, f k ∂TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ω) := by
  rw [TauCeti.Probability.integral_multinomialMeasure, multisetCardFinset_def, Finset.sum_map]
  simp only [Equiv.coe_toEmbedding]
  refine Finset.sum_congr (by congr! 1) fun k hk ↦ ?_
  have hk_sum : ∑ x : X, k x = K := (Finset.mem_piAntidiag.mp (by convert hk)).1
  have hcard : ((multisetEquivFun X).symm k).card = K :=
    (card_multisetEquivFun_symm k).trans hk_sum
  have hprob : (multinomialPMF K ω ((multisetEquivFun X).symm k)).toReal =
      TauCeti.Probability.multinomialWeightReal (pmfToStdSimplex ω).weights k := by
    rw [toReal_multinomialPMF_apply, ite_eq_left hcard,
      TauCeti.Probability.multinomialWeightReal_def, multisetCoeff_eq_natMultinomial]
    congr 1
    · congr 1
      refine Nat.multinomial_congr fun x _ ↦ ?_
      exact count_multisetEquivFun_symm k x
    · refine Finset.prod_congr rfl fun x _ ↦ ?_
      rw [count_multisetEquivFun_symm k x, coe_pmfToStdSimplex_weights]
  have hfun : (fun x ↦ ((multisetEquivFun X).symm k).count x) = k := by
    funext x
    exact count_multisetEquivFun_symm k x
  change ((multinomialPMF K ω ((multisetEquivFun X).symm k)).toReal *
      f (fun x ↦ ((multisetEquivFun X).symm k).count x)) =
    TauCeti.Probability.multinomialWeightReal (pmfToStdSimplex ω).weights k • f k
  rw [hprob, hfun, smul_eq_mul]

/-- First moment of a multinomial cell count: `∑ φ, mn[K](ω)(φ) * φ(y) = K * ω(y)`. -/
theorem sum_multinomialPMF_mul_count {X : Type*} [Fintype X] [DecidableEq X]
    (K : ℕ) (ω : PMF X) (y : X) :
    ∑ φ ∈ multisetCardFinset X K, (multinomialPMF K ω φ).toReal * (φ.count y : ℝ) =
      (K : ℝ) * (ω y).toReal := by
  rw [sum_multinomialPMF_mul_eq_integral K ω (fun k ↦ (k y : ℝ)),
    TauCeti.Probability.integral_cast_apply_multinomialMeasure, coe_pmfToStdSimplex_weights]

private lemma memLp_cast_apply_multinomialMeasure {X : Type*} [Fintype X]
    (K : ℕ) (ω : PMF X) (y : X) :
    MemLp (fun k : X → ℕ ↦ (k y : ℝ)) 2
      (TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ω)) := by
  rw [memLp_two_iff_integrable_sq (Measurable.of_discrete.aestronglyMeasurable)]
  exact TauCeti.Probability.integrable_multinomialMeasure _ K (pmfToStdSimplex ω)

/-- Cross second moment of distinct multinomial cell counts:
`∑ φ, mn[K](ω)(φ) * φ(y) * φ(z) = K * (K - 1) * ω(y) * ω(z)` for `y ≠ z`. -/
theorem sum_multinomialPMF_mul_count_mul_count {X : Type*} [Fintype X] [DecidableEq X]
    (K : ℕ) (ω : PMF X) {y z : X} (hyz : y ≠ z) :
    ∑ φ ∈ multisetCardFinset X K,
      (multinomialPMF K ω φ).toReal * (φ.count y : ℝ) * (φ.count z : ℝ) =
      (K : ℝ) * ((K : ℝ) - 1) * (ω y).toReal * (ω z).toReal := by
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ω)) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure K (pmfToStdSimplex ω)
  have hsum : ∑ φ ∈ multisetCardFinset X K,
      (multinomialPMF K ω φ).toReal * (φ.count y : ℝ) * (φ.count z : ℝ) =
      ∑ φ ∈ multisetCardFinset X K,
        (multinomialPMF K ω φ).toReal * ((φ.count y : ℝ) * (φ.count z : ℝ)) :=
    Finset.sum_congr rfl fun _ _ ↦ mul_assoc _ _ _
  rw [hsum, sum_multinomialPMF_mul_eq_integral K ω (fun k ↦ (k y : ℝ) * (k z : ℝ))]
  have hcov :=
    TauCeti.Probability.covariance_cast_apply_multinomialMeasure K (pmfToStdSimplex ω) y z
  have hy := memLp_cast_apply_multinomialMeasure K ω y
  have hz := memLp_cast_apply_multinomialMeasure K ω z
  rw [ProbabilityTheory.covariance_eq_sub hy hz,
    TauCeti.Probability.integral_cast_apply_multinomialMeasure,
    TauCeti.Probability.integral_cast_apply_multinomialMeasure,
    ite_eq_right hyz, coe_pmfToStdSimplex_weights, coe_pmfToStdSimplex_weights] at hcov
  simp only [Pi.mul_apply] at hcov
  linarith

/-- Second moment of a multinomial cell count:
`∑ φ, mn[K](ω)(φ) * φ(y)^2 = K * (K - 1) * ω(y)^2 + K * ω(y)`. -/
theorem sum_multinomialPMF_mul_count_sq {X : Type*} [Fintype X] [DecidableEq X]
    (K : ℕ) (ω : PMF X) (y : X) :
    ∑ φ ∈ multisetCardFinset X K, (multinomialPMF K ω φ).toReal * (φ.count y : ℝ) ^ 2 =
      (K : ℝ) * ((K : ℝ) - 1) * (ω y).toReal ^ 2 + (K : ℝ) * (ω y).toReal := by
  let _ : IsProbabilityMeasure
      (TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ω)) :=
    TauCeti.Probability.isProbabilityMeasure_multinomialMeasure K (pmfToStdSimplex ω)
  rw [sum_multinomialPMF_mul_eq_integral K ω (fun k ↦ (k y : ℝ) ^ 2)]
  have hcov :=
    TauCeti.Probability.covariance_cast_apply_multinomialMeasure K (pmfToStdSimplex ω) y y
  have hy := memLp_cast_apply_multinomialMeasure K ω y
  rw [ProbabilityTheory.covariance_eq_sub hy hy,
    TauCeti.Probability.integral_cast_apply_multinomialMeasure,
    ite_eq_left rfl, coe_pmfToStdSimplex_weights] at hcov
  simp only [Pi.mul_apply] at hcov
  have hsq : ∫ k : X → ℕ, (k y : ℝ) ^ 2 ∂
      TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ω) =
      ∫ k : X → ℕ, (k y : ℝ) * (k y : ℝ) ∂
        TauCeti.Probability.multinomialMeasure K (pmfToStdSimplex ω) := by
    refine integral_congr_ae (Filter.Eventually.of_forall fun k ↦ ?_)
    ring
  rw [hsq]
  linarith

/-- Finite-support multinomial distributions on an arbitrary carrier `X` are closed under
convolution. -/
theorem pmfConv_multinomialFinSuppPMF {X : Type*} [DecidableEq X]
    (K L : ℕ) (ω : PMF X) (hω : ω.support.Finite) :
    pmfConv (multinomialFinSuppPMF K ω hω) (multinomialFinSuppPMF L ω hω) =
      multinomialFinSuppPMF (K + L) ω hω := by
  let f : Multiset hω.toFinset →+ Multiset X :=
    { toFun := Multiset.map Subtype.val
      map_zero' := Multiset.map_zero _
      map_add' := fun φ ψ ↦ Multiset.map_add _ φ ψ }
  have hdef (n : ℕ) :
      multinomialFinSuppPMF n ω hω = (multinomialPMF n (restrictSupportPMF ω hω)).map f := by
    rw [multinomialFinSuppPMF_def, multinomialPMF_def]
    rfl
  rw [hdef K, hdef L, hdef (K + L), ← map_pmfConv f, pmfConv_multinomialPMF]

private lemma multinomialFinSuppPMF_map_val {X : Type*} [DecidableEq X]
    (K : ℕ) (ω : PMF X) (hω : ω.support.Finite) (ψ : Multiset hω.toFinset) :
    multinomialFinSuppPMF K ω hω (ψ.map Subtype.val) =
      multinomialPMF K (restrictSupportPMF ω hω) ψ := by
  rw [multinomialFinSuppPMF_def, ← multinomialPMF_def, PMF.map_apply, tsum_eq_single ψ]
  · simp
  · intro χ hχ
    have hne : ψ.map Subtype.val ≠ χ.map Subtype.val :=
      fun h ↦ hχ (Multiset.map_injective Subtype.val_injective h.symm)
    simp [hne]

private lemma tsum_multinomialFinSuppPMF_mul_eq_sum {X : Type*} [DecidableEq X]
    (K : ℕ) (ω : PMF X) (hω : ω.support.Finite) (g : Multiset X → ℝ) :
    ∑' φ : Multiset X, (multinomialFinSuppPMF K ω hω φ).toReal * g φ =
      ∑ ψ ∈ multisetCardFinset hω.toFinset K,
        (multinomialPMF K (restrictSupportPMF ω hω) ψ).toReal * g (ψ.map Subtype.val) := by
  let S : Finset (Multiset X) := (multisetCardFinset hω.toFinset K).image (Multiset.map Subtype.val)
  rw [tsum_eq_sum (s := S)]
  · rw [Finset.sum_image]
    · refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [multinomialFinSuppPMF_map_val]
    · intro ψ₁ _ ψ₂ _ h
      exact Multiset.map_injective Subtype.val_injective h
  · intro φ hφ
    have h0 : multinomialFinSuppPMF K ω hω φ = 0 := by
      rw [multinomialFinSuppPMF_apply]
      split_ifs with h
      · exfalso
        apply hφ
        rw [Finset.mem_image]
        let ψ : Multiset hω.toFinset := φ.pmap (fun x hx ↦ ⟨x, hx⟩) h.2
        refine ⟨ψ, mem_multisetCardFinset.mpr ?_, ?_⟩
        · rw [Multiset.card_pmap, h.1]
        · rw [Multiset.map_pmap]
          exact (Multiset.pmap_eq_map (p := fun x ↦ x ∈ hω.toFinset) (fun x ↦ x) φ h.2).trans
            (Multiset.map_id' φ)
      · rfl
    simp [h0]

private lemma count_map_val_eq_zero_of_notMem_support {X : Type*} [DecidableEq X]
    {ω : PMF X} {hω : ω.support.Finite} {y : X} (hy : y ∉ ω.support)
    (ψ : Multiset hω.toFinset) :
    (ψ.map Subtype.val).count y = 0 :=
  Multiset.count_eq_zero_of_notMem fun hmem ↦ hy (by
    rw [Multiset.mem_map] at hmem
    rcases hmem with ⟨x, _, rfl⟩
    exact hω.mem_toFinset.mp x.2)

/-- First moment of a multinomial cell count for a finite-support distribution on an arbitrary
carrier `X`: `∑' φ, mn[K](ω)(φ) * φ(y) = K * ω(y)`. -/
theorem tsum_multinomialFinSuppPMF_mul_count {X : Type*} [DecidableEq X]
    (K : ℕ) (ω : PMF X) (hω : ω.support.Finite) (y : X) :
    ∑' φ : Multiset X, (multinomialFinSuppPMF K ω hω φ).toReal * (φ.count y : ℝ) =
      (K : ℝ) * (ω y).toReal := by
  rw [tsum_multinomialFinSuppPMF_mul_eq_sum]
  by_cases hy : y ∈ ω.support
  · let yS : hω.toFinset := ⟨y, hω.mem_toFinset.mpr hy⟩
    have hsum : ∑ ψ ∈ multisetCardFinset hω.toFinset K,
        (multinomialPMF K (restrictSupportPMF ω hω) ψ).toReal *
          ((ψ.map Subtype.val).count y : ℝ) =
        ∑ ψ ∈ multisetCardFinset hω.toFinset K,
          (multinomialPMF K (restrictSupportPMF ω hω) ψ).toReal * (ψ.count yS : ℝ) := by
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [Multiset.count_map_eq_count' Subtype.val ψ Subtype.val_injective yS]
    rw [hsum, sum_multinomialPMF_mul_count K (restrictSupportPMF ω hω) yS, restrictSupportPMF_apply]
  · have hy0 : ω y = 0 := (PMF.mem_support_iff _ _).not_left.mp hy
    have hsum0 : ∑ ψ ∈ multisetCardFinset hω.toFinset K,
        (multinomialPMF K (restrictSupportPMF ω hω) ψ).toReal *
          ((ψ.map Subtype.val).count y : ℝ) = 0 :=
      Finset.sum_eq_zero fun ψ _ ↦ by
        rw [count_map_val_eq_zero_of_notMem_support hy ψ]; simp
    rw [hsum0, hy0]; simp

/-- Cross second moment of distinct multinomial cell counts for a finite-support distribution on an
arbitrary carrier `X`: `∑' φ, mn[K](ω)(φ) * φ(y) * φ(z) = K * (K - 1) * ω(y) * ω(z)` for
`y ≠ z`. -/
theorem tsum_multinomialFinSuppPMF_mul_count_mul_count {X : Type*} [DecidableEq X]
    (K : ℕ) (ω : PMF X) (hω : ω.support.Finite) {y z : X} (hyz : y ≠ z) :
    ∑' φ : Multiset X,
      (multinomialFinSuppPMF K ω hω φ).toReal * (φ.count y : ℝ) * (φ.count z : ℝ) =
      (K : ℝ) * ((K : ℝ) - 1) * (ω y).toReal * (ω z).toReal := by
  have hassoc : (∑' φ : Multiset X,
        (multinomialFinSuppPMF K ω hω φ).toReal * (φ.count y : ℝ) * (φ.count z : ℝ)) =
      ∑' φ : Multiset X,
        (multinomialFinSuppPMF K ω hω φ).toReal * ((φ.count y : ℝ) * (φ.count z : ℝ)) := by
    refine tsum_congr fun φ ↦ mul_assoc _ _ _
  rw [hassoc, tsum_multinomialFinSuppPMF_mul_eq_sum]
  by_cases hy : y ∈ ω.support
  · by_cases hz : z ∈ ω.support
    · let yS : hω.toFinset := ⟨y, hω.mem_toFinset.mpr hy⟩
      let zS : hω.toFinset := ⟨z, hω.mem_toFinset.mpr hz⟩
      have hyzS : yS ≠ zS := fun h ↦ hyz (congrArg Subtype.val h)
      have hsum : ∑ ψ ∈ multisetCardFinset hω.toFinset K,
          (multinomialPMF K (restrictSupportPMF ω hω) ψ).toReal *
            (((ψ.map Subtype.val).count y : ℝ) * ((ψ.map Subtype.val).count z : ℝ)) =
          ∑ ψ ∈ multisetCardFinset hω.toFinset K,
            (multinomialPMF K (restrictSupportPMF ω hω) ψ).toReal *
              (ψ.count yS : ℝ) * (ψ.count zS : ℝ) := by
        refine Finset.sum_congr rfl fun ψ _ ↦ ?_
        rw [Multiset.count_map_eq_count' Subtype.val ψ Subtype.val_injective yS,
          Multiset.count_map_eq_count' Subtype.val ψ Subtype.val_injective zS, mul_assoc]
      rw [hsum, sum_multinomialPMF_mul_count_mul_count K (restrictSupportPMF ω hω) hyzS,
        restrictSupportPMF_apply, restrictSupportPMF_apply]
    · have hz0 : ω z = 0 := (PMF.mem_support_iff _ _).not_left.mp hz
      have hsum0 : ∑ ψ ∈ multisetCardFinset hω.toFinset K,
          (multinomialPMF K (restrictSupportPMF ω hω) ψ).toReal *
            (((ψ.map Subtype.val).count y : ℝ) * ((ψ.map Subtype.val).count z : ℝ)) = 0 :=
        Finset.sum_eq_zero fun ψ _ ↦ by
          rw [count_map_val_eq_zero_of_notMem_support hz ψ]; simp
      rw [hsum0, hz0]; simp
  · have hy0 : ω y = 0 := (PMF.mem_support_iff _ _).not_left.mp hy
    have hsum0 : ∑ ψ ∈ multisetCardFinset hω.toFinset K,
        (multinomialPMF K (restrictSupportPMF ω hω) ψ).toReal *
          (((ψ.map Subtype.val).count y : ℝ) * ((ψ.map Subtype.val).count z : ℝ)) = 0 :=
      Finset.sum_eq_zero fun ψ _ ↦ by
        rw [count_map_val_eq_zero_of_notMem_support hy ψ]; simp
    rw [hsum0, hy0]; simp

/-- Second moment of a multinomial cell count for a finite-support distribution on an arbitrary
carrier `X`: `∑' φ, mn[K](ω)(φ) * φ(y)^2 = K * (K - 1) * ω(y)^2 + K * ω(y)`. -/
theorem tsum_multinomialFinSuppPMF_mul_count_sq {X : Type*} [DecidableEq X]
    (K : ℕ) (ω : PMF X) (hω : ω.support.Finite) (y : X) :
    ∑' φ : Multiset X, (multinomialFinSuppPMF K ω hω φ).toReal * (φ.count y : ℝ) ^ 2 =
      (K : ℝ) * ((K : ℝ) - 1) * (ω y).toReal ^ 2 + (K : ℝ) * (ω y).toReal := by
  rw [tsum_multinomialFinSuppPMF_mul_eq_sum]
  by_cases hy : y ∈ ω.support
  · let yS : hω.toFinset := ⟨y, hω.mem_toFinset.mpr hy⟩
    have hsum : ∑ ψ ∈ multisetCardFinset hω.toFinset K,
        (multinomialPMF K (restrictSupportPMF ω hω) ψ).toReal *
          ((ψ.map Subtype.val).count y : ℝ) ^ 2 =
        ∑ ψ ∈ multisetCardFinset hω.toFinset K,
          (multinomialPMF K (restrictSupportPMF ω hω) ψ).toReal * (ψ.count yS : ℝ) ^ 2 := by
      refine Finset.sum_congr rfl fun ψ _ ↦ ?_
      rw [Multiset.count_map_eq_count' Subtype.val ψ Subtype.val_injective yS]
    rw [hsum, sum_multinomialPMF_mul_count_sq K (restrictSupportPMF ω hω) yS,
      restrictSupportPMF_apply]
  · have hy0 : ω y = 0 := (PMF.mem_support_iff _ _).not_left.mp hy
    have hsum0 : ∑ ψ ∈ multisetCardFinset hω.toFinset K,
        (multinomialPMF K (restrictSupportPMF ω hω) ψ).toReal *
          ((ψ.map Subtype.val).count y : ℝ) ^ 2 = 0 :=
      Finset.sum_eq_zero fun ψ _ ↦ by
        rw [count_map_val_eq_zero_of_notMem_support hy ψ]; simp
    rw [hsum0, hy0]; simp

end Papers.arxiv_2512_04132
