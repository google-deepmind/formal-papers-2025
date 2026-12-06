module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bart Jacobs, "A Fresh Look at Bivariate
   Binomial Distributions", arXiv:2512.04132, https://arxiv.org/abs/2512.04132, DOI:
   https://doi.org/10.46298/entics.17042. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_04132.Defs
public import Papers.arxiv_2512_04132.BivBinomialDefs
public import Mathlib.Probability.Distributions.Poisson.Basic

import Mathlib.Data.Fintype.BigOperators
import TauCeti.Probability.Distributions.Poisson.Basic

/-!
# Laplace's Rule of Succession for Binomial and Bivariate Binomial Channels with Poisson Priors

Formalization of Section 5 (Equation (18) and Proposition 5.4) of Bart Jacobs, *A Fresh Look at
Bivariate Binomial Distributions* (`arXiv:2512.04132`), under standard Lean axioms.

## Main declarations

- `poissonPMF`, `poissonPMF_apply`, `toMeasure_poissonPMF`, `validity_poissonPMF_cast`: canonical
  `PMF ℕ` wrapper for `ProbabilityTheory.poissonMeasure`, with expectation bridged to
  `TauCeti.Probability.integral_natCast_poissonMeasure`.
- `bind_poissonPMF_binomialNatPMF`, `pmfDaggerAt_binomial_poisson`,
  `validity_pmfDaggerAt_binomial_poisson`: Equation (18) (`PoissonLaplaceEqn`), showing that a
  binomial thinning of a Poisson prior pushes forward to `poissonPMF (r * lam)`, has shifted
  Poisson posterior `(poissonPMF ((1 - r) * lam)).map (· + n)`, and posterior mean
  `n + (1 - r) * lam`.
- `pppTerm`, `hasSum_poisson_mul_bivBinomial`, `toReal_bind_poissonPMF_bivBinomialNatPMF`,
  `hasSum_poisson_mul_bivBinomial_mul_cast`, `validity_pmfDaggerAt_bivBinomialNatPMF_poisson`,
  `exists_bivBinomialNatPMF_poisson_nonvacuity`, `bind_poissonPMF_binomialNatPMF_ne_zero`,
  `bind_poissonPMF_bivBinomialNatPMF_ne_zero_of_full_support`: Proposition 5.4
  (`BivBinPoissonProp`), giving the exact pushforward sum, moment identity, posterior expectation
  for `n₁ ≤ n₂` under dagger positivity, and general full-support positivity / non-vacuity.

## Source correspondence

- `bivariate-binomial.tex` (`arXiv:2512.04132`):
  - `\label{PoissonLaplaceEqn}`: `bind_poissonPMF_binomialNatPMF`,
    `pmfDaggerAt_binomial_poisson`, `validity_pmfDaggerAt_binomial_poisson`.
  - `\label{BivBinPoissonProp}`: `pppTerm`, `hasSum_poisson_mul_bivBinomial`,
    `toReal_bind_poissonPMF_bivBinomialNatPMF`, `hasSum_poisson_mul_bivBinomial_mul_cast`,
    `validity_pmfDaggerAt_bivBinomialNatPMF_poisson`,
    `exists_bivBinomialNatPMF_poisson_nonvacuity`.

## Formalization Notes

None in the statements formalized in this module.
-/

public section

namespace Papers.arxiv_2512_04132

open MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal

/-! ### Canonical Poisson `PMF` bridge -/

/-- Canonical Poisson distribution `poissonPMF lam : PMF ℕ`, defined as
`(ProbabilityTheory.poissonMeasure lam).toPMF`. -/
noncomputable def poissonPMF (lam : ℝ≥0) : PMF ℕ :=
  (ProbabilityTheory.poissonMeasure lam).toPMF

/-- Definitional equation for `poissonPMF`. -/
lemma poissonPMF_def (lam : ℝ≥0) :
    poissonPMF lam = (ProbabilityTheory.poissonMeasure lam).toPMF := by rfl

/-- Pointwise `ℝ≥0∞` evaluation of `poissonPMF`. -/
@[simp]
lemma poissonPMF_apply (lam : ℝ≥0) (n : ℕ) :
    poissonPMF lam n =
      ENNReal.ofReal (Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ)) := by
  rw [poissonPMF_def, Measure.toPMF_apply, ProbabilityTheory.poissonMeasure_singleton]

/-- Pointwise real evaluation of `poissonPMF`. -/
lemma toReal_poissonPMF_apply (lam : ℝ≥0) (n : ℕ) :
    (poissonPMF lam n).toReal =
      Real.exp (-(lam : ℝ)) * (lam : ℝ) ^ n / (n.factorial : ℝ) := by
  rw [poissonPMF_apply, ENNReal.toReal_ofReal (by positivity)]

/-- Measure bridge: `(poissonPMF lam).toMeasure = ProbabilityTheory.poissonMeasure lam`. -/
theorem toMeasure_poissonPMF (lam : ℝ≥0) :
    (poissonPMF lam).toMeasure = ProbabilityTheory.poissonMeasure lam := by
  rw [poissonPMF_def, Measure.toPMF_toMeasure]

/-- Bridge between `validity` and Bochner integration on countable discrete spaces when the
observable is integrable. -/
theorem validity_eq_integral_of_integrable {X : Type*} [MeasurableSpace X]
    [MeasurableSingletonClass X] (ω : PMF X) (p : X → ℝ) (hp : Integrable p ω.toMeasure) :
    validity ω p = ∫ x, p x ∂ω.toMeasure := by
  rw [validity_def, PMF.integral_eq_tsum ω p hp]
  simp [smul_eq_mul]

/-- The expected value of `Nat.cast` under `poissonPMF lam` equals `(lam : ℝ)`. -/
theorem validity_poissonPMF_cast (lam : ℝ≥0) :
    validity (poissonPMF lam) Nat.cast = (lam : ℝ) := by
  have hint : Integrable (Nat.cast : ℕ → ℝ) (poissonPMF lam).toMeasure := by
    rw [toMeasure_poissonPMF]
    simpa only [Real.rpow_one] using
      TauCeti.Probability.integrable_natCast_rpow_poissonMeasure lam zero_le_one
  rw [validity_eq_integral_of_integrable _ _ hint, toMeasure_poissonPMF]
  exact TauCeti.Probability.integral_natCast_poissonMeasure lam

private lemma hasSum_one_toReal_poissonPMF (lam : ℝ≥0) :
    HasSum (fun k : ℕ ↦ (poissonPMF lam k).toReal) 1 := by
  simpa only [← toReal_poissonPMF_apply] using ProbabilityTheory.hasSum_one_poissonMeasure lam

private lemma hasSum_mul_cast_toReal_poissonPMF (lam : ℝ≥0) :
    HasSum (fun k : ℕ ↦ (poissonPMF lam k).toReal * (k : ℝ)) (lam : ℝ) := by
  have h := TauCeti.Probability.hasSum_descFactorial_poissonMeasure lam 1
  simpa only [Nat.descFactorial_one, pow_one, ← toReal_poissonPMF_apply] using h

private lemma toReal_binomialNatPMF_apply (K : ℕ) (r : unitInterval) (n : ℕ) :
    (binomialNatPMF K r n).toReal =
      (K.choose n : ℝ) * (r : ℝ) ^ n * (1 - (r : ℝ)) ^ (K - n) := by
  rw [binomialNatPMF_apply, ENNReal.toReal_ofReal]
  have h1 : 0 ≤ 1 - (r : ℝ) := sub_nonneg.mpr r.2.2
  positivity [r.2.1]

/-! ### Equation (18): Binomial thinning and Laplace rule for Poisson priors -/

private lemma toReal_poissonPMF_mul_binomialNatPMF (lam : ℝ≥0) (r : unitInterval) (n m : ℕ) :
    (poissonPMF lam (m + n)).toReal * (binomialNatPMF (m + n) r n).toReal =
      (poissonPMF (unitInterval.toNNReal r * lam) n).toReal *
        (poissonPMF (unitInterval.toNNReal (unitInterval.symm r) * lam) m).toReal := by
  rw [toReal_poissonPMF_apply, toReal_binomialNatPMF_apply, toReal_poissonPMF_apply,
    toReal_poissonPMF_apply]
  have hr : (unitInterval.toNNReal r : ℝ) = (r : ℝ) := rfl
  have hsr : (unitInterval.toNNReal (unitInterval.symm r) : ℝ) = 1 - (r : ℝ) := rfl
  have hchoose : (((m + n).choose n : ℝ) * (n.factorial : ℝ) * (m.factorial : ℝ)) =
      ((m + n).factorial : ℝ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_left n m)
    rw [Nat.add_sub_cancel] at hnat
    exact_mod_cast hnat
  have hmn : ((m + n).factorial : ℝ) ≠ 0 := by positivity
  have hn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hm : (m.factorial : ℝ) ≠ 0 := by positivity
  have hexp : Real.exp (-(lam : ℝ)) =
      Real.exp (-((unitInterval.toNNReal r * lam : ℝ≥0) : ℝ)) *
        Real.exp (-((unitInterval.toNNReal (unitInterval.symm r) * lam : ℝ≥0) : ℝ)) := by
    rw [← Real.exp_add]
    congr 1
    push_cast [hr, hsr]
    ring
  have hch : (((m + n).choose n : ℝ)) ≠ 0 := by
    exact_mod_cast (Nat.choose_pos (Nat.le_add_left n m)).ne'
  rw [Nat.add_sub_cancel, pow_add, hexp]
  push_cast [hr, hsr]
  simp only [mul_pow]
  rw [← hchoose]
  field_simp

private lemma hasSum_poisson_mul_binomial (lam : ℝ≥0) (r : unitInterval) (n : ℕ) :
    HasSum (fun K : ℕ ↦ (poissonPMF lam K).toReal * (binomialNatPMF K r n).toReal)
      (poissonPMF (unitInterval.toNNReal r * lam) n).toReal := by
  rw [← hasSum_nat_add_iff' n]
  have hlow : ∑ K ∈ Finset.range n,
      (poissonPMF lam K).toReal * (binomialNatPMF K r n).toReal = 0 := by
    refine Finset.sum_eq_zero fun K hK ↦ ?_
    rw [toReal_binomialNatPMF_apply, Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hK)]
    simp
  rw [hlow, sub_zero]
  have hsum := (hasSum_one_toReal_poissonPMF
    (unitInterval.toNNReal (unitInterval.symm r) * lam)).mul_left
    (poissonPMF (unitInterval.toNNReal r * lam) n).toReal
  rw [mul_one] at hsum
  refine hsum.congr_fun fun m ↦ ?_
  exact toReal_poissonPMF_mul_binomialNatPMF lam r n m

/-- Poisson–binomial pushforward: passing a Poisson prior through the binomial channel with
parameter `r` yields a Poisson distribution with rate `r * lam`. -/
theorem bind_poissonPMF_binomialNatPMF (lam : ℝ≥0) (r : unitInterval) :
    (poissonPMF lam).bind (fun K ↦ binomialNatPMF K r) =
      poissonPMF (unitInterval.toNNReal r * lam) := by
  ext n
  rw [PMF.bind_apply]
  have hhs := hasSum_poisson_mul_binomial lam r n
  have hnn : ∀ K : ℕ, 0 ≤ (poissonPMF lam K).toReal * (binomialNatPMF K r n).toReal := fun K ↦
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hofReal : ∀ K : ℕ,
      poissonPMF lam K * binomialNatPMF K r n =
        ENNReal.ofReal ((poissonPMF lam K).toReal * (binomialNatPMF K r n).toReal) := fun K ↦ by
    rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal ((poissonPMF lam).apply_ne_top K),
      ENNReal.ofReal_toReal ((binomialNatPMF K r).apply_ne_top n)]
  simp_rw [hofReal]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hhs.summable, hhs.tsum_eq,
    ENNReal.ofReal_toReal ((poissonPMF (unitInterval.toNNReal r * lam)).apply_ne_top n)]

/-- Poisson–binomial posterior: updating `poissonPMF lam` along `binomialNatPMF` at observation
`n` yields the shifted Poisson distribution `(poissonPMF ((1 - r) * lam)).map (· + n)`. -/
theorem pmfDaggerAt_binomial_poisson (lam : ℝ≥0) (r : unitInterval) (n : ℕ)
    (hn : ((poissonPMF lam).bind (fun K ↦ binomialNatPMF K r)) n ≠ 0) :
    pmfDaggerAt (fun K ↦ binomialNatPMF K r) (poissonPMF lam) n hn =
      (poissonPMF (unitInterval.toNNReal (unitInterval.symm r) * lam)).map (· + n) := by
  ext K
  have hbind : ((poissonPMF lam).bind (fun K ↦ binomialNatPMF K r)) n =
      poissonPMF (unitInterval.toNNReal r * lam) n := by
    rw [bind_poissonPMF_binomialNatPMF]
  have hpos_nu : (poissonPMF (unitInterval.toNNReal r * lam) n).toReal ≠ 0 := by
    rw [← hbind]
    exact (ENNReal.toReal_pos hn ((poissonPMF lam).bind (fun K ↦ binomialNatPMF K r) |>.apply_ne_top
      n)).ne'
  by_cases hKn : n ≤ K
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hKn
    have hmap : ((poissonPMF (unitInterval.toNNReal (unitInterval.symm r) * lam)).map (· + n))
        (m + n) = poissonPMF (unitInterval.toNNReal (unitInterval.symm r) * lam) m := by
      rw [PMF.map_apply, tsum_eq_single m]
      · simp
      · intro m' hm'
        simp [hm'.symm]
    rw [hmap]
    refine (ENNReal.toReal_eq_toReal_iff'
      ((pmfDaggerAt (fun K ↦ binomialNatPMF K r) (poissonPMF lam) n hn).apply_ne_top _)
      ((poissonPMF _).apply_ne_top _)).mp ?_
    rw [toReal_pmfDaggerAt_apply, hbind, toReal_poissonPMF_mul_binomialNatPMF]
    exact mul_div_cancel_left₀ _ hpos_nu
  · have hlt : K < n := Nat.lt_of_not_ge hKn
    have hmap : ((poissonPMF (unitInterval.toNNReal (unitInterval.symm r) * lam)).map (· + n))
        K = 0 := by
      rw [PMF.map_apply]
      refine tsum_eq_zero_iff.mpr fun m ↦ ?_
      have hne : K ≠ m + n := by omega
      simp [hne]
    have hbin : binomialNatPMF K r n = 0 := by
      rw [binomialNatPMF_apply, Nat.choose_eq_zero_of_lt hlt]
      simp
    rw [pmfDaggerAt_apply, hbin, mul_zero, ENNReal.zero_div, hmap]

/-- Expectation of `Nat.cast` under a shifted Poisson distribution `(poissonPMF μ).map (· + n)`
equals `n + μ`. -/
theorem validity_map_add_poissonPMF (μ : ℝ≥0) (n : ℕ) :
    validity ((poissonPMF μ).map (· + n)) Nat.cast = (n : ℝ) + (μ : ℝ) := by
  rw [validity_def]
  have hsum : HasSum (fun k : ℕ ↦ (((poissonPMF μ).map (· + n)) k).toReal * (k : ℝ))
      ((n : ℝ) + (μ : ℝ)) := by
    rw [← hasSum_nat_add_iff' n]
    have hlow : ∑ k ∈ Finset.range n,
        (((poissonPMF μ).map (· + n)) k).toReal * (k : ℝ) = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hlt : k < n := Finset.mem_range.mp hk
      have h0 : ((poissonPMF μ).map (· + n)) k = 0 := by
        rw [PMF.map_apply]
        refine tsum_eq_zero_iff.mpr fun m ↦ ?_
        have hne : k ≠ m + n := by omega
        simp [hne]
      rw [h0, ENNReal.toReal_zero, zero_mul]
    rw [hlow, sub_zero]
    have h1 := hasSum_mul_cast_toReal_poissonPMF μ
    have h2 := (hasSum_one_toReal_poissonPMF μ).mul_right (n : ℝ)
    rw [one_mul] at h2
    have h12 := h2.add h1
    refine h12.congr_fun fun m ↦ ?_
    have hmap : ((poissonPMF μ).map (· + n)) (m + n) = poissonPMF μ m := by
      rw [PMF.map_apply, tsum_eq_single m]
      · simp
      · intro m' hm'
        simp [hm'.symm]
    rw [hmap, Nat.cast_add]
    ring
  exact hsum.tsum_eq

/-- Laplace's rule of succession for a Poisson prior updated by a binomial channel, yielding
posterior mean `n + (1 - r) * lam`. -/
theorem validity_pmfDaggerAt_binomial_poisson (lam : ℝ≥0) (r : unitInterval) (n : ℕ)
    (hn : ((poissonPMF lam).bind (fun K ↦ binomialNatPMF K r)) n ≠ 0) :
    validity (pmfDaggerAt (fun K ↦ binomialNatPMF K r) (poissonPMF lam) n hn) Nat.cast =
      (n : ℝ) + (1 - (r : ℝ)) * (lam : ℝ) := by
  rw [pmfDaggerAt_binomial_poisson, validity_map_add_poissonPMF]
  rfl

/-! ### Proposition 5.4: Bivariate binomial channel with Poisson prior -/

/-- Auxiliary product of three Poisson probabilities at `(n₁, n₂)` and index `i`:
`ppp(i) = pois[γ(0,1)·λ](n₂ - n₁ + i) · pois[γ(1,0)·λ](i) · pois[γ(1,1)·λ](n₁ - i)`. -/
noncomputable def pppTerm (lam : ℝ≥0) (γ : PMF (Fin 2 × Fin 2)) (n₁ n₂ i : ℕ) : ℝ :=
  ((poissonPMF (⟨(γ (0, 1)).toReal, ENNReal.toReal_nonneg⟩ * lam)) (n₂ - n₁ + i)).toReal *
    ((poissonPMF (⟨(γ (1, 0)).toReal, ENNReal.toReal_nonneg⟩ * lam)) i).toReal *
    ((poissonPMF (⟨(γ (1, 1)).toReal, ENNReal.toReal_nonneg⟩ * lam)) (n₁ - i)).toReal

/-- Definitional equation for `pppTerm`. -/
lemma pppTerm_def (lam : ℝ≥0) (γ : PMF (Fin 2 × Fin 2)) (n₁ n₂ i : ℕ) :
    pppTerm lam γ n₁ n₂ i =
      ((poissonPMF (⟨(γ (0, 1)).toReal, ENNReal.toReal_nonneg⟩ * lam)) (n₂ - n₁ + i)).toReal *
        ((poissonPMF (⟨(γ (1, 0)).toReal, ENNReal.toReal_nonneg⟩ * lam)) i).toReal *
        ((poissonPMF (⟨(γ (1, 1)).toReal, ENNReal.toReal_nonneg⟩ * lam)) (n₁ - i)).toReal := by
  rfl

/-- Nonnegativity of `pppTerm`. -/
lemma pppTerm_nonneg (lam : ℝ≥0) (γ : PMF (Fin 2 × Fin 2)) (n₁ n₂ i : ℕ) :
    0 ≤ pppTerm lam γ n₁ n₂ i := by
  rw [pppTerm_def]
  exact mul_nonneg (mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg)
    ENNReal.toReal_nonneg

private noncomputable def coordRate (lam : ℝ≥0) (γ : PMF (Fin 2 × Fin 2))
    (x : Fin 2 × Fin 2) : ℝ≥0 :=
  ⟨(γ x).toReal, ENNReal.toReal_nonneg⟩ * lam

private lemma coe_coordRate (lam : ℝ≥0) (γ : PMF (Fin 2 × Fin 2)) (x : Fin 2 × Fin 2) :
    (coordRate lam γ x : ℝ) = (γ x).toReal * (lam : ℝ) := rfl

private lemma coordRate_eq (lam : ℝ≥0) (γ : PMF (Fin 2 × Fin 2)) (x : Fin 2 × Fin 2) :
    coordRate lam γ x = ⟨(γ x).toReal, ENNReal.toReal_nonneg⟩ * lam := rfl

private def bivCountsFun (n₁ n₂ K i : ℕ) : Fin 2 × Fin 2 → ℕ
  | (0, 0) => K - n₂ - i
  | (0, 1) => n₂ - n₁ + i
  | (1, 0) => i
  | (1, 1) => n₁ - i

private noncomputable def fiberMultiset (n₁ n₂ K i : ℕ) : Multiset (Fin 2 × Fin 2) :=
  (multisetEquivFun (Fin 2 × Fin 2)).symm (bivCountsFun n₁ n₂ K i)

private lemma count_fiberMultiset (n₁ n₂ K i : ℕ) (x : Fin 2 × Fin 2) :
    (fiberMultiset n₁ n₂ K i).count x = bivCountsFun n₁ n₂ K i x :=
  count_multisetEquivFun_symm (bivCountsFun n₁ n₂ K i) x

private lemma card_fiberMultiset {n₁ n₂ K i : ℕ} (h12 : n₁ ≤ n₂) (h2K : n₂ ≤ K)
    (hi1 : i ≤ n₁) (hiK : i ≤ K - n₂) :
    (fiberMultiset n₁ n₂ K i).card = K := by
  rw [fiberMultiset, card_multisetEquivFun_symm, Fintype.sum_prod_type]
  simp only [Fin.sum_univ_two, bivCountsFun, Fin.isValue]
  omega

private lemma marginalHeads_fiberMultiset {n₁ n₂ K i : ℕ} (h12 : n₁ ≤ n₂) (hi1 : i ≤ n₁) :
    marginalHeads (fiberMultiset n₁ n₂ K i) = (n₁, n₂) := by
  rw [marginalHeads_eq_counts]
  simp only [count_fiberMultiset, bivCountsFun, Fin.isValue]
  ext <;> dsimp <;> omega

private lemma fiberMultiset_injective (n₁ n₂ K : ℕ) :
    Function.Injective (fiberMultiset n₁ n₂ K) := by
  intro i j hij
  have h := congrArg (fun φ : Multiset (Fin 2 × Fin 2) ↦ φ.count (1, 0)) hij
  simpa only [count_fiberMultiset, bivCountsFun] using h

private lemma filter_multisetCardFinset_eq_image {n₁ n₂ K : ℕ} (h12 : n₁ ≤ n₂) (h2K : n₂ ≤ K) :
    (multisetCardFinset (Fin 2 × Fin 2) K).filter (fun φ ↦ marginalHeads φ = (n₁, n₂)) =
      (Finset.range (min n₁ (K - n₂) + 1)).image (fiberMultiset n₁ n₂ K) := by
  ext φ
  simp only [Finset.mem_filter, mem_multisetCardFinset, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨hcard, hheads⟩
    rw [marginalHeads_eq_counts] at hheads
    have hcard_sum : φ.count (0, 0) + φ.count (0, 1) + φ.count (1, 0) + φ.count (1, 1) = K := by
      have hs := card_eq_sum_count φ
      simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at hs
      omega
    have h1 : φ.count (1, 0) + φ.count (1, 1) = n₁ := congrArg Prod.fst hheads
    have h2 : φ.count (0, 1) + φ.count (1, 1) = n₂ := congrArg Prod.snd hheads
    refine ⟨φ.count (1, 0), ?_, ?_⟩
    · omega
    · apply (multisetEquivFun (Fin 2 × Fin 2)).injective
      ext x
      simp only [multisetEquivFun_apply, count_fiberMultiset]
      fin_cases x <;> simp [bivCountsFun] <;> omega
  · rintro ⟨i, hi, rfl⟩
    have hi1 : i ≤ n₁ := by omega
    have hiK : i ≤ K - n₂ := by omega
    exact ⟨card_fiberMultiset h12 h2K hi1 hiK, marginalHeads_fiberMultiset h12 hi1⟩

private lemma fiber_algebra {e0 e1 e2 e3 L0 L1 L2 L3 g0 g1 g2 g3 f0 f1 f2 f3 mC : ℝ}
    (hmC : mC ≠ 0) :
    (e0 * e1 * e2 * e3 * (L0 * L1 * L2 * L3) / (f0 * f1 * f2 * f3 * mC)) *
        (mC * (g0 * g1 * g2 * g3)) =
      (e0 * (g0 * L0) / f0) *
        ((e1 * (g1 * L1) / f1) * (e2 * (g2 * L2) / f2) * (e3 * (g3 * L3) / f3)) := by
  have hmc : mC / (f0 * f1 * f2 * f3 * mC) = f0⁻¹ * f1⁻¹ * f2⁻¹ * f3⁻¹ := by
    calc mC / (f0 * f1 * f2 * f3 * mC)
        = (1 * mC) / ((f0 * f1 * f2 * f3) * mC) := by rw [one_mul]
      _ = 1 / (f0 * f1 * f2 * f3) := mul_div_mul_right 1 (f0 * f1 * f2 * f3) hmC
      _ = (f0 * f1 * f2 * f3)⁻¹ := one_div _
      _ = f0⁻¹ * f1⁻¹ * f2⁻¹ * f3⁻¹ := by simp only [mul_inv]
  calc (e0 * e1 * e2 * e3 * (L0 * L1 * L2 * L3) / (f0 * f1 * f2 * f3 * mC)) *
          (mC * (g0 * g1 * g2 * g3))
      = (e0 * (g0 * L0)) * (e1 * (g1 * L1)) * (e2 * (g2 * L2)) * (e3 * (g3 * L3)) *
          (mC / (f0 * f1 * f2 * f3 * mC)) := by ring
    _ = (e0 * (g0 * L0)) * (e1 * (g1 * L1)) * (e2 * (g2 * L2)) * (e3 * (g3 * L3)) *
          (f0⁻¹ * f1⁻¹ * f2⁻¹ * f3⁻¹) := by rw [hmc]
    _ = (e0 * (g0 * L0) / f0) *
          ((e1 * (g1 * L1) / f1) * (e2 * (g2 * L2) / f2) * (e3 * (g3 * L3) / f3)) := by
        simp only [div_eq_mul_inv]
        ring

private lemma toReal_poissonPMF_mul_multinomialPMF_fiber (lam : ℝ≥0)
    (γ : PMF (Fin 2 × Fin 2)) {n₁ n₂ K i : ℕ} (h12 : n₁ ≤ n₂) (h2K : n₂ ≤ K)
    (hi : i < min n₁ (K - n₂) + 1) :
    (poissonPMF lam K).toReal * (multinomialPMF K γ (fiberMultiset n₁ n₂ K i)).toReal =
      (poissonPMF (coordRate lam γ (0, 0)) (K - n₂ - i)).toReal *
        pppTerm lam γ n₁ n₂ i := by
  have hi1 : i ≤ n₁ := by omega
  have hiK : i ≤ K - n₂ := by omega
  set φ := fiberMultiset n₁ n₂ K i
  have hcard : φ.card = K := card_fiberMultiset h12 h2K hi1 hiK
  rw [toReal_multinomialPMF_apply, ite_eq_left hcard, toReal_poissonPMF_apply, pppTerm_def]
  have hfac_eq := prod_factorial_mul_multisetCoeff φ
  rw [hcard, Fintype.prod_prod_type] at hfac_eq
  simp only [Fin.prod_univ_two, φ, count_fiberMultiset, bivCountsFun, Fin.isValue,
    ← mul_assoc] at hfac_eq
  have hfacR : ((K - n₂ - i).factorial : ℝ) * ((n₂ - n₁ + i).factorial : ℝ) *
      (i.factorial : ℝ) * ((n₁ - i).factorial : ℝ) * (multisetCoeff φ : ℝ) =
      (K.factorial : ℝ) := by
    dsimp only [φ]
    exact_mod_cast hfac_eq
  have hprod_gamma : ∏ x : Fin 2 × Fin 2, (γ x).toReal ^ φ.count x =
      (γ (0, 0)).toReal ^ (K - n₂ - i) * (γ (0, 1)).toReal ^ (n₂ - n₁ + i) *
        (γ (1, 0)).toReal ^ i * (γ (1, 1)).toReal ^ (n₁ - i) := by
    rw [Fintype.prod_prod_type]
    simp only [Fin.prod_univ_two, φ, count_fiberMultiset, bivCountsFun, Fin.isValue]
    ring
  have hsum_gamma :
      (γ (0, 0)).toReal + (γ (0, 1)).toReal + (γ (1, 0)).toReal + (γ (1, 1)).toReal = 1 := by
    have htsum : ∑ x : Fin 2 × Fin 2, γ x = 1 := by
      rw [← γ.tsum_coe, tsum_fintype]
    have h : ∑ x : Fin 2 × Fin 2, (γ x).toReal = 1 := by
      rw [← ENNReal.toReal_sum (fun x _ ↦ γ.apply_ne_top x), htsum, ENNReal.toReal_one]
    simp only [Fintype.sum_prod_type, Fin.sum_univ_two] at h
    linarith
  have hsum_rates : ((coordRate lam γ (0, 0) : ℝ≥0) : ℝ) + (coordRate lam γ (0, 1) : ℝ) +
      (coordRate lam γ (1, 0) : ℝ) + (coordRate lam γ (1, 1) : ℝ) = (lam : ℝ) := by
    calc ((coordRate lam γ (0, 0) : ℝ≥0) : ℝ) + (coordRate lam γ (0, 1) : ℝ) +
          (coordRate lam γ (1, 0) : ℝ) + (coordRate lam γ (1, 1) : ℝ)
        = ((γ (0, 0)).toReal + (γ (0, 1)).toReal + (γ (1, 0)).toReal + (γ (1, 1)).toReal) *
            (lam : ℝ) := by
          simp only [coe_coordRate]
          ring
      _ = 1 * (lam : ℝ) := by rw [hsum_gamma]
      _ = (lam : ℝ) := one_mul _
  have hexp : Real.exp (-(lam : ℝ)) =
      Real.exp (-(coordRate lam γ (0, 0) : ℝ)) * Real.exp (-(coordRate lam γ (0, 1) : ℝ)) *
        Real.exp (-(coordRate lam γ (1, 0) : ℝ)) * Real.exp (-(coordRate lam γ (1, 1) : ℝ)) := by
    rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    congr 1
    linarith
  have hpowK : (lam : ℝ) ^ K = (lam : ℝ) ^ (K - n₂ - i) * (lam : ℝ) ^ (n₂ - n₁ + i) *
      (lam : ℝ) ^ i * (lam : ℝ) ^ (n₁ - i) := by
    rw [← pow_add, ← pow_add, ← pow_add]
    congr 1
    omega
  rw [hprod_gamma, ← coordRate_eq lam γ (0, 1), ← coordRate_eq lam γ (1, 0),
    ← coordRate_eq lam γ (1, 1)]
  simp_rw [toReal_poissonPMF_apply]
  have hK : (K.factorial : ℝ) ≠ 0 := by positivity
  have hmC : (multisetCoeff φ : ℝ) ≠ 0 := right_ne_zero_of_mul (hfacR.symm ▸ hK)
  rw [hexp, hpowK, ← hfacR]
  simp only [coe_coordRate, mul_pow]
  exact fiber_algebra hmC

private lemma toReal_poissonPMF_mul_bivBinomialNatPMF (lam : ℝ≥0)
    (γ : PMF (Fin 2 × Fin 2)) {n₁ n₂ : ℕ} (h12 : n₁ ≤ n₂) (K : ℕ) (g : ℕ → ℝ) :
    (poissonPMF lam K).toReal * (bivBinomialNatPMF K γ (n₁, n₂)).toReal * g K =
      ∑ i : Fin (n₁ + 1), if n₂ + i.1 ≤ K then
        (poissonPMF (coordRate lam γ (0, 0)) (K - n₂ - i.1)).toReal *
          pppTerm lam γ n₁ n₂ i.1 * g K else 0 := by
  by_cases h2K : n₂ ≤ K
  · have h1K : n₁ ≤ K := h12.trans h2K
    rw [bivBinomialNatPMF_apply_of_le K γ h1K h2K, toReal_bivBinomialPMF_apply]
    dsimp only
    rw [filter_multisetCardFinset_eq_image h12 h2K,
      Finset.sum_image (fun i _ j _ hij ↦ fiberMultiset_injective n₁ n₂ K hij)]
    rw [Finset.mul_sum, Finset.sum_mul]
    rw [Fin.sum_univ_eq_sum_range (fun i ↦
      if n₂ + i ≤ K then
        (poissonPMF (coordRate lam γ (0, 0)) (K - n₂ - i)).toReal *
          pppTerm lam γ n₁ n₂ i * g K else 0) (n₁ + 1)]
    have hmin : min n₁ (K - n₂) + 1 ≤ n₁ + 1 := Nat.succ_le_succ (min_le_left _ _)
    rw [← Finset.sum_subset (Finset.range_mono hmin)]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      have hle : n₂ + i ≤ K := by omega
      simp only [hle, ↓reduceIte]
      rw [toReal_poissonPMF_mul_multinomialPMF_fiber lam γ h12 h2K hi]
    · intro i hi1 hi2
      simp only [Finset.mem_range] at hi1 hi2
      have hnot : ¬ (n₂ + i ≤ K) := by omega
      simp only [hnot, ↓reduceIte]
  · have hgt : K < n₂ := Nat.lt_of_not_ge h2K
    rw [bivBinomialNatPMF_apply_of_gt K γ (Or.inr hgt), ENNReal.toReal_zero, mul_zero, zero_mul]
    refine (Finset.sum_eq_zero fun i _ ↦ ?_).symm
    have hnot : ¬ (n₂ + i.1 ≤ K) := by omega
    simp [hnot]

/-- `HasSum` decomposition of the Poisson-bivariate binomial pushforward weights at `(n₁, n₂)`
when `n₁ ≤ n₂`. -/
theorem hasSum_poisson_mul_bivBinomial (lam : ℝ≥0) (γ : PMF (Fin 2 × Fin 2))
    {n₁ n₂ : ℕ} (h12 : n₁ ≤ n₂) :
    HasSum (fun K : ℕ ↦ (poissonPMF lam K).toReal * (bivBinomialNatPMF K γ (n₁, n₂)).toReal)
      (∑ i : Fin (n₁ + 1), pppTerm lam γ n₁ n₂ i.1) := by
  have hterm : ∀ i : Fin (n₁ + 1),
      HasSum (fun K : ℕ ↦ if n₂ + i.1 ≤ K then
          (poissonPMF (coordRate lam γ (0, 0)) (K - n₂ - i.1)).toReal *
            pppTerm lam γ n₁ n₂ i.1 else 0)
        (pppTerm lam γ n₁ n₂ i.1) := by
    intro i
    rw [← hasSum_nat_add_iff' (n₂ + i.1)]
    have hlow : ∑ K ∈ Finset.range (n₂ + i.1),
        (if n₂ + i.1 ≤ K then
          (poissonPMF (coordRate lam γ (0, 0)) (K - n₂ - i.1)).toReal *
            pppTerm lam γ n₁ n₂ i.1 else 0) = 0 := by
      refine Finset.sum_eq_zero fun K hK ↦ ?_
      have hnot : ¬ (n₂ + i.1 ≤ K) := by
        rw [Finset.mem_range] at hK
        omega
      simp only [hnot, ↓reduceIte]
    rw [hlow, sub_zero]
    have hsum := (hasSum_one_toReal_poissonPMF (coordRate lam γ (0, 0))).mul_right
      (pppTerm lam γ n₁ n₂ i.1)
    rw [one_mul] at hsum
    refine hsum.congr_fun fun K ↦ ?_
    have hle : n₂ + i.1 ≤ K + (n₂ + i.1) := Nat.le_add_left _ _
    have hsub : K + (n₂ + i.1) - n₂ - i.1 = K := by omega
    simp only [hle, ↓reduceIte, hsub]
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin (n₁ + 1)))) fun i _ ↦ hterm i
  refine hsum.congr_fun fun K ↦ ?_
  simpa only [mul_one] using toReal_poissonPMF_mul_bivBinomialNatPMF lam γ h12 K (fun _ ↦ 1)

/-- Exact pushforward probability mass of a Poisson prior through the bivariate binomial
channel at `(n₁, n₂)` when `n₁ ≤ n₂`. -/
theorem toReal_bind_poissonPMF_bivBinomialNatPMF (lam : ℝ≥0) (γ : PMF (Fin 2 × Fin 2))
    {n₁ n₂ : ℕ} (h12 : n₁ ≤ n₂) :
    (((poissonPMF lam).bind (fun K ↦ bivBinomialNatPMF K γ)) (n₁, n₂)).toReal =
      ∑ i : Fin (n₁ + 1), pppTerm lam γ n₁ n₂ i.1 := by
  rw [PMF.bind_apply]
  have hhs := hasSum_poisson_mul_bivBinomial lam γ h12
  have hnn : ∀ K : ℕ,
      0 ≤ (poissonPMF lam K).toReal * (bivBinomialNatPMF K γ (n₁, n₂)).toReal := fun K ↦
    mul_nonneg ENNReal.toReal_nonneg ENNReal.toReal_nonneg
  have hofReal : ∀ K : ℕ,
      poissonPMF lam K * bivBinomialNatPMF K γ (n₁, n₂) =
        ENNReal.ofReal ((poissonPMF lam K).toReal * (bivBinomialNatPMF K γ (n₁, n₂)).toReal) :=
    fun K ↦ by
      rw [ENNReal.ofReal_mul ENNReal.toReal_nonneg,
        ENNReal.ofReal_toReal ((poissonPMF lam).apply_ne_top K),
        ENNReal.ofReal_toReal ((bivBinomialNatPMF K γ).apply_ne_top (n₁, n₂))]
  simp_rw [hofReal]
  rw [← ENNReal.ofReal_tsum_of_nonneg hnn hhs.summable, hhs.tsum_eq, ENNReal.toReal_ofReal]
  exact Finset.sum_nonneg fun i _ ↦ pppTerm_nonneg lam γ n₁ n₂ i.1

/-- `HasSum` formula for the unnormalized first moment of `K` under the Poisson-bivariate
binomial joint weights at `(n₁, n₂)` when `n₁ ≤ n₂`. -/
theorem hasSum_poisson_mul_bivBinomial_mul_cast (lam : ℝ≥0) (γ : PMF (Fin 2 × Fin 2))
    {n₁ n₂ : ℕ} (h12 : n₁ ≤ n₂) :
    HasSum (fun K : ℕ ↦
        (poissonPMF lam K).toReal * (bivBinomialNatPMF K γ (n₁, n₂)).toReal * (K : ℝ))
      (((n₂ : ℝ) + (γ (0, 0)).toReal * (lam : ℝ)) *
          (∑ i : Fin (n₁ + 1), pppTerm lam γ n₁ n₂ i.1) +
        ∑ i : Fin (n₁ + 1), pppTerm lam γ n₁ n₂ i.1 * (i.1 : ℝ)) := by
  have hterm : ∀ i : Fin (n₁ + 1),
      HasSum (fun K : ℕ ↦ if n₂ + i.1 ≤ K then
          (poissonPMF (coordRate lam γ (0, 0)) (K - n₂ - i.1)).toReal *
            pppTerm lam γ n₁ n₂ i.1 * (K : ℝ) else 0)
        (((n₂ : ℝ) + (γ (0, 0)).toReal * (lam : ℝ)) * pppTerm lam γ n₁ n₂ i.1 +
          pppTerm lam γ n₁ n₂ i.1 * (i.1 : ℝ)) := by
    intro i
    rw [← hasSum_nat_add_iff' (n₂ + i.1)]
    have hlow : ∑ K ∈ Finset.range (n₂ + i.1),
        (if n₂ + i.1 ≤ K then
          (poissonPMF (coordRate lam γ (0, 0)) (K - n₂ - i.1)).toReal *
            pppTerm lam γ n₁ n₂ i.1 * (K : ℝ) else 0) = 0 := by
      refine Finset.sum_eq_zero fun K hK ↦ ?_
      have hnot : ¬ (n₂ + i.1 ≤ K) := by
        rw [Finset.mem_range] at hK
        omega
      simp only [hnot, ↓reduceIte]
    rw [hlow, sub_zero]
    have hA := (hasSum_mul_cast_toReal_poissonPMF (coordRate lam γ (0, 0))).mul_right
      (pppTerm lam γ n₁ n₂ i.1)
    have hB := (hasSum_one_toReal_poissonPMF (coordRate lam γ (0, 0))).mul_right
      ((n₂ : ℝ) * pppTerm lam γ n₁ n₂ i.1)
    have hC := (hasSum_one_toReal_poissonPMF (coordRate lam γ (0, 0))).mul_right
      (pppTerm lam γ n₁ n₂ i.1 * (i.1 : ℝ))
    rw [one_mul] at hB hC
    have hABC := (hB.add hA).add hC
    have hlim : (n₂ : ℝ) * pppTerm lam γ n₁ n₂ i.1 +
          (coordRate lam γ (0, 0) : ℝ) * pppTerm lam γ n₁ n₂ i.1 +
          pppTerm lam γ n₁ n₂ i.1 * (i.1 : ℝ) =
        ((n₂ : ℝ) + (γ (0, 0)).toReal * (lam : ℝ)) * pppTerm lam γ n₁ n₂ i.1 +
          pppTerm lam γ n₁ n₂ i.1 * (i.1 : ℝ) := by
      rw [coe_coordRate]
      ring
    rw [hlim] at hABC
    refine hABC.congr_fun fun K ↦ ?_
    have hle : n₂ + i.1 ≤ K + (n₂ + i.1) := Nat.le_add_left _ _
    have hsub : K + (n₂ + i.1) - n₂ - i.1 = K := by omega
    simp only [hle, ↓reduceIte, hsub, Nat.cast_add]
    ring
  have hsum := hasSum_sum (s := (Finset.univ : Finset (Fin (n₁ + 1)))) fun i _ ↦ hterm i
  have hsum_eq : ∑ i : Fin (n₁ + 1),
        (((n₂ : ℝ) + (γ (0, 0)).toReal * (lam : ℝ)) * pppTerm lam γ n₁ n₂ i.1 +
          pppTerm lam γ n₁ n₂ i.1 * (i.1 : ℝ)) =
      ((n₂ : ℝ) + (γ (0, 0)).toReal * (lam : ℝ)) *
          (∑ i : Fin (n₁ + 1), pppTerm lam γ n₁ n₂ i.1) +
        ∑ i : Fin (n₁ + 1), pppTerm lam γ n₁ n₂ i.1 * (i.1 : ℝ) := by
    rw [Finset.sum_add_distrib, Finset.mul_sum]
  rw [hsum_eq] at hsum
  refine hsum.congr_fun fun K ↦ ?_
  exact toReal_poissonPMF_mul_bivBinomialNatPMF lam γ h12 K Nat.cast

/-- Laplace's rule of succession for a Poisson prior updated along the bivariate binomial
channel at observation `(n₁, n₂)` with `n₁ ≤ n₂`. -/
theorem validity_pmfDaggerAt_bivBinomialNatPMF_poisson (lam : ℝ≥0)
    (γ : PMF (Fin 2 × Fin 2)) {n₁ n₂ : ℕ} (h12 : n₁ ≤ n₂)
    (hn : ((poissonPMF lam).bind (fun K ↦ bivBinomialNatPMF K γ)) (n₁, n₂) ≠ 0) :
    validity (pmfDaggerAt (fun K ↦ bivBinomialNatPMF K γ) (poissonPMF lam) (n₁, n₂) hn)
        Nat.cast =
      (n₂ : ℝ) + (γ (0, 0)).toReal * (lam : ℝ) +
        (∑ i : Fin (n₁ + 1), pppTerm lam γ n₁ n₂ i.1 * (i.1 : ℝ)) /
          (∑ i : Fin (n₁ + 1), pppTerm lam γ n₁ n₂ i.1) := by
  set S : ℝ := ∑ i : Fin (n₁ + 1), pppTerm lam γ n₁ n₂ i.1
  have hbind :
      (((poissonPMF lam).bind (fun K ↦ bivBinomialNatPMF K γ)) (n₁, n₂)).toReal = S :=
    toReal_bind_poissonPMF_bivBinomialNatPMF lam γ h12
  have hS_pos : 0 < S := by
    rw [← hbind]
    exact ENNReal.toReal_pos hn
      (((poissonPMF lam).bind (fun K ↦ bivBinomialNatPMF K γ)).apply_ne_top (n₁, n₂))
  have hS_ne : S ≠ 0 := hS_pos.ne'
  have hsum := (hasSum_poisson_mul_bivBinomial_mul_cast lam γ h12).mul_right S⁻¹
  have hcongr :
      HasSum (fun K : ℕ ↦
          (pmfDaggerAt (fun K ↦ bivBinomialNatPMF K γ) (poissonPMF lam) (n₁, n₂) hn K).toReal *
            (K : ℝ))
        ((((n₂ : ℝ) + (γ (0, 0)).toReal * (lam : ℝ)) * S +
            ∑ i : Fin (n₁ + 1), pppTerm lam γ n₁ n₂ i.1 * (i.1 : ℝ)) * S⁻¹) := by
    refine hsum.congr_fun fun K ↦ ?_
    rw [toReal_pmfDaggerAt_apply, hbind, div_eq_mul_inv]
    ring
  rw [validity_def, hcongr.tsum_eq, ← div_eq_mul_inv]
  field_simp

/-- Concrete non-vacuity witness for Poisson–bivariate-binomial inversion: on the entwined
two-coin distribution `3/8|00⟩ + 5/12|01⟩ + 1/12|10⟩ + 1/8|11⟩`, `lam = 1`, `n₁ = 1`, `n₂ = 2`,
the dagger positivity hypothesis holds. -/
theorem exists_bivBinomialNatPMF_poisson_nonvacuity :
    ∃ γ : PMF (Fin 2 × Fin 2), ¬ IsNonEntwined γ ∧
      ((poissonPMF 1).bind (fun K ↦ bivBinomialNatPMF K γ)) (1, 2) ≠ 0 := by
  let w : Fin 2 × Fin 2 → ℝ≥0∞
    | (0, 0) => ENNReal.ofReal (3 / 8)
    | (0, 1) => ENNReal.ofReal (5 / 12)
    | (1, 0) => ENNReal.ofReal (1 / 12)
    | (1, 1) => ENNReal.ofReal (1 / 8)
  let γ : PMF (Fin 2 × Fin 2) := PMF.ofFintype w (by
    rw [Fintype.sum_prod_type]
    simp only [Fin.sum_univ_two, Fin.isValue, w]
    rw [← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num),
      ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num)
  have h00 : (γ (0, 0)).toReal = 3 / 8 := by
    change (ENNReal.ofReal (3 / 8)).toReal = 3 / 8
    exact ENNReal.toReal_ofReal (by norm_num)
  have h01 : (γ (0, 1)).toReal = 5 / 12 := by
    change (ENNReal.ofReal (5 / 12)).toReal = 5 / 12
    exact ENNReal.toReal_ofReal (by norm_num)
  have h10 : (γ (1, 0)).toReal = 1 / 12 := by
    change (ENNReal.ofReal (1 / 12)).toReal = 1 / 12
    exact ENNReal.toReal_ofReal (by norm_num)
  have h11 : (γ (1, 1)).toReal = 1 / 8 := by
    change (ENNReal.ofReal (1 / 8)).toReal = 1 / 8
    exact ENNReal.toReal_ofReal (by norm_num)
  refine ⟨γ, ?_, ?_⟩
  · rw [isNonEntwined_fin2_iff, h00, h01, h10, h11]
    norm_num
  · have hpos0 : 0 < pppTerm 1 γ 1 2 0 := by
      rw [pppTerm_def, toReal_poissonPMF_apply, toReal_poissonPMF_apply, toReal_poissonPMF_apply]
      have hc01 : ((⟨(γ (0, 1)).toReal, ENNReal.toReal_nonneg⟩ * (1 : ℝ≥0) : ℝ≥0) : ℝ) = 5 / 12 :=
        by
          change (coordRate 1 γ (0, 1) : ℝ) = 5 / 12
          rw [coe_coordRate, h01]
          norm_num
      have hc10 : ((⟨(γ (1, 0)).toReal, ENNReal.toReal_nonneg⟩ * (1 : ℝ≥0) : ℝ≥0) : ℝ) = 1 / 12 :=
        by
          change (coordRate 1 γ (1, 0) : ℝ) = 1 / 12
          rw [coe_coordRate, h10]
          norm_num
      have hc11 : ((⟨(γ (1, 1)).toReal, ENNReal.toReal_nonneg⟩ * (1 : ℝ≥0) : ℝ≥0) : ℝ) = 1 / 8 :=
        by
          change (coordRate 1 γ (1, 1) : ℝ) = 1 / 8
          rw [coe_coordRate, h11]
          norm_num
      rw [hc01, hc10, hc11]
      positivity
    have hnonneg1 : 0 ≤ pppTerm 1 γ 1 2 1 := pppTerm_nonneg 1 γ 1 2 1
    have hbind_pos :
        0 < (((poissonPMF 1).bind (fun K ↦ bivBinomialNatPMF K γ)) (1, 2)).toReal := by
      rw [toReal_bind_poissonPMF_bivBinomialNatPMF 1 γ (by decide : (1 : ℕ) ≤ 2),
        Fin.sum_univ_two]
      simp only [Fin.val_zero, Fin.val_one]
      linarith
    intro hzero
    rw [hzero, ENNReal.toReal_zero] at hbind_pos
    exact lt_irrefl 0 hbind_pos

/-- Nonzero pushforward condition for Poisson–binomial inversion: whenever `0 < lam` and
`0 < r`, the Poisson-binomial pushforward assigns strictly positive probability to `n`. -/
theorem bind_poissonPMF_binomialNatPMF_ne_zero {lam : ℝ≥0} (hlam : 0 < (lam : ℝ))
    {r : unitInterval} (hr : 0 < (r : ℝ)) (n : ℕ) :
    ((poissonPMF lam).bind (fun K ↦ binomialNatPMF K r)) n ≠ 0 := by
  rw [bind_poissonPMF_binomialNatPMF]
  intro hzero
  have hreal : (poissonPMF (unitInterval.toNNReal r * lam) n).toReal = 0 := by
    rw [hzero, ENNReal.toReal_zero]
  rw [toReal_poissonPMF_apply] at hreal
  have hmu : 0 < ((unitInterval.toNNReal r * lam : ℝ≥0) : ℝ) := mul_pos hr hlam
  have hpos : 0 < Real.exp (-((unitInterval.toNNReal r * lam : ℝ≥0) : ℝ)) *
      ((unitInterval.toNNReal r * lam : ℝ≥0) : ℝ) ^ n / (n.factorial : ℝ) := by
    positivity
  linarith

/-- Nonzero pushforward condition for Poisson–bivariate-binomial inversion: whenever `0 < lam`,
`γ` has full support on `Fin 2 × Fin 2`, and `n₁ ≤ n₂`, the Poisson-bivariate-binomial
pushforward at `(n₁, n₂)` is strictly positive. -/
theorem bind_poissonPMF_bivBinomialNatPMF_ne_zero_of_full_support {lam : ℝ≥0}
    (hlam : 0 < (lam : ℝ)) {γ : PMF (Fin 2 × Fin 2)} (hγ : ∀ b, γ b ≠ 0)
    {n₁ n₂ : ℕ} (h12 : n₁ ≤ n₂) :
    ((poissonPMF lam).bind (fun K ↦ bivBinomialNatPMF K γ)) (n₁, n₂) ≠ 0 := by
  have hrate : ∀ b, 0 < (coordRate lam γ b : ℝ) := fun b ↦ by
    rw [coe_coordRate]
    exact mul_pos (ENNReal.toReal_pos (hγ b) (γ.apply_ne_top b)) hlam
  have hpos0 : 0 < pppTerm lam γ n₁ n₂ 0 := by
    rw [pppTerm_def, ← coordRate_eq lam γ (0, 1), ← coordRate_eq lam γ (1, 0),
      ← coordRate_eq lam γ (1, 1), toReal_poissonPMF_apply, toReal_poissonPMF_apply,
      toReal_poissonPMF_apply]
    have h01 := hrate (0, 1)
    have h10 := hrate (1, 0)
    have h11 := hrate (1, 1)
    positivity
  have hbind_pos :
      0 < (((poissonPMF lam).bind (fun K ↦ bivBinomialNatPMF K γ)) (n₁, n₂)).toReal := by
    rw [toReal_bind_poissonPMF_bivBinomialNatPMF lam γ h12]
    have hle : pppTerm lam γ n₁ n₂ (0 : Fin (n₁ + 1)).1 ≤
        ∑ i : Fin (n₁ + 1), pppTerm lam γ n₁ n₂ i.1 :=
      Finset.single_le_sum (f := fun i : Fin (n₁ + 1) ↦ pppTerm lam γ n₁ n₂ i.1)
        (fun i _ ↦ pppTerm_nonneg lam γ n₁ n₂ i.1) (Finset.mem_univ (0 : Fin (n₁ + 1)))
    exact lt_of_lt_of_le hpos0 hle
  intro hzero
  rw [hzero, ENNReal.toReal_zero] at hbind_pos
  exact lt_irrefl 0 hbind_pos

end Papers.arxiv_2512_04132
