module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rong Jiang, Cong Ma, "The Adaptivity
   Barrier in Batched Nonparametric Bandits: Sharp Characterization of the Price of Unknown
   Margin", arXiv:2511.03708, https://arxiv.org/abs/2511.03708. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03708.CoinModel.Laws

import Mathlib.MeasureTheory.Integral.Pi
import TauCeti.MeasureTheory.Measure.Decomposition.Lebesgue
import TauCeti.Probability.Distributions.Binomial.Basic
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Coin-Model Likelihood Factors, Moments, and Exact Likelihood Ratios

Defines the signed and symmetrized per-coin likelihood ratio factors (`coinFactor`,
`symCoinFactor`) and mixing growth function (`coinMixFactor`), establishes their first and second
binomial moments, and derives the exact singleton likelihood ratios
and Radon–Nikodym derivative of `coinAltLaw` versus `coinNullLaw` (`Section 5.3.1` and
`Section 8.3` of `arXiv:2511.03708v2`).

## Main declarations

- `Papers.arxiv_2511_03708.coinFactor`, `Papers.arxiv_2511_03708.symCoinFactor`,
  `Papers.arxiv_2511_03708.coinMixFactor`
- `Papers.arxiv_2511_03708.monotone_coinMixFactor`,
  `Papers.arxiv_2511_03708.one_le_coinMixFactor`
- `Papers.arxiv_2511_03708.integral_symCoinFactor_binomial`,
  `Papers.arxiv_2511_03708.integral_sq_symCoinFactor_binomial`,
  `Papers.arxiv_2511_03708.integral_symCoinFactor_pi_bernoulli`,
  `Papers.arxiv_2511_03708.integral_sq_symCoinFactor_pi_bernoulli`
- `Papers.arxiv_2511_03708.coinParamLaw_real_singleton_div_coinNullLaw`,
  `Papers.arxiv_2511_03708.coinAltLaw_real_singleton_div_coinNullLaw`,
  `Papers.arxiv_2511_03708.rnDeriv_coinAltLaw_coinNullLaw_toReal`

## Source correspondence

From `main.tex` (`arXiv:2511.03708v2`):

- Section 5.3.3 & Section 8.3: `coinFactor`, `symCoinFactor`,
  `coinMixFactor`, `integral_symCoinFactor_binomial`, `integral_sq_symCoinFactor_binomial`,
  `integral_symCoinFactor_pi_bernoulli`, `integral_sq_symCoinFactor_pi_bernoulli`.
- Section 5.3.3: exact likelihood ratios
  `coinParamLaw_real_singleton_div_coinNullLaw` and `coinAltLaw_real_singleton_div_coinNullLaw`.

## Formalization Notes

None.
-/

public section

open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal NNReal ProbabilityTheory

namespace Papers.arxiv_2511_03708

/-! ### Likelihood-ratio factors, mixing growth function, and binomial moments -/

section FactorsAndMoments

/-- Per-coin likelihood ratio factor `r(σ) = (1 + 2 σ δ)^r (1 - 2 σ δ)^(N - r)` for `r` heads
out of `N` tosses, perturbation `δ`, and sign `s ∈ {true (+1), false (-1)}`. -/
def coinFactor (r N : ℕ) (δ : ℝ) (s : Bool) : ℝ :=
  (1 + 2 * (if s then (1 : ℝ) else -1) * δ) ^ r *
    (1 - 2 * (if s then (1 : ℝ) else -1) * δ) ^ (N - r)

/-- Definitional formula for `coinFactor`. -/
theorem coinFactor_def (r N : ℕ) (δ : ℝ) (s : Bool) :
    coinFactor r N δ s =
      (1 + 2 * (if s then (1 : ℝ) else -1) * δ) ^ r *
        (1 - 2 * (if s then (1 : ℝ) else -1) * δ) ^ (N - r) := by rfl

@[simp, grind =]
theorem coinFactor_true (r N : ℕ) (δ : ℝ) :
    coinFactor r N δ true = (1 + 2 * δ) ^ r * (1 - 2 * δ) ^ (N - r) := by
  simp [coinFactor_def]

@[simp, grind =]
theorem coinFactor_false (r N : ℕ) (δ : ℝ) :
    coinFactor r N δ false = (1 - 2 * δ) ^ r * (1 + 2 * δ) ^ (N - r) := by
  rw [coinFactor_def]
  simp only [Bool.false_eq_true, ↓reduceIte]
  congr 2 <;> ring

/-- Symmetrized per-coin likelihood ratio factor `m = (r(+1) + r(-1)) / 2`. -/
noncomputable def symCoinFactor (r N : ℕ) (δ : ℝ) : ℝ :=
  (coinFactor r N δ true + coinFactor r N δ false) / 2

/-- Definitional formula for `symCoinFactor`. -/
theorem symCoinFactor_def (r N : ℕ) (δ : ℝ) :
    symCoinFactor r N δ = (coinFactor r N δ true + coinFactor r N δ false) / 2 := by rfl

/-- Mixing second-moment growth function `g_b(a) = ((1 + 4 b²)ᵃ + (1 - 4 b²)ᵃ) / 2`. -/
noncomputable def coinMixFactor (b : ℝ) (a : ℕ) : ℝ :=
  ((1 + 4 * b ^ 2) ^ a + (1 - 4 * b ^ 2) ^ a) / 2

/-- Definitional formula for `coinMixFactor`. -/
theorem coinMixFactor_def (b : ℝ) (a : ℕ) :
    coinMixFactor b a = ((1 + 4 * b ^ 2) ^ a + (1 - 4 * b ^ 2) ^ a) / 2 := by rfl

@[simp, grind =]
theorem coinMixFactor_zero (b : ℝ) : coinMixFactor b 0 = 1 := by
  simp [coinMixFactor_def]

@[simp, grind =]
theorem coinMixFactor_one (b : ℝ) : coinMixFactor b 1 = 1 := by
  simp [coinMixFactor_def]

/-- Nonnegativity of `coinFactor` for `0 ≤ δ < 1 / 2`. -/
theorem coinFactor_nonneg (r N : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (s : Bool) :
    0 ≤ coinFactor r N δ s := by
  cases s
  · rw [coinFactor_false]
    exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)
  · rw [coinFactor_true]
    exact mul_nonneg (pow_nonneg (by linarith) _) (pow_nonneg (by linarith) _)

/-- Nonnegativity of `symCoinFactor` for `0 ≤ δ < 1 / 2`. -/
theorem symCoinFactor_nonneg (r N : ℕ) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) :
    0 ≤ symCoinFactor r N δ := by
  rw [symCoinFactor_def]
  exact div_nonneg (add_nonneg (coinFactor_nonneg r N hδ0 hδ1 true)
    (coinFactor_nonneg r N hδ0 hδ1 false)) (by norm_num)

/-- When `r ≤ N`, the cross-product `coinFactor r N δ true * coinFactor r N δ false` simplifies to
`(1 - 4 δ²) ^ N`, independent of `r`. -/
theorem coinFactor_true_mul_false {r N : ℕ} (hrN : r ≤ N) (δ : ℝ) :
    coinFactor r N δ true * coinFactor r N δ false = (1 - 4 * δ ^ 2) ^ N := by
  rw [coinFactor_true, coinFactor_false]
  calc (1 + 2 * δ) ^ r * (1 - 2 * δ) ^ (N - r) * ((1 - 2 * δ) ^ r * (1 + 2 * δ) ^ (N - r))
      = ((1 + 2 * δ) ^ r * (1 - 2 * δ) ^ r) *
          ((1 - 2 * δ) ^ (N - r) * (1 + 2 * δ) ^ (N - r)) := by ring
    _ = ((1 + 2 * δ) * (1 - 2 * δ)) ^ r * ((1 - 2 * δ) * (1 + 2 * δ)) ^ (N - r) := by
        rw [← mul_pow, ← mul_pow]
    _ = (1 - 4 * δ ^ 2) ^ r * (1 - 4 * δ ^ 2) ^ (N - r) := by
        rw [show (1 + 2 * δ) * (1 - 2 * δ) = 1 - 4 * δ ^ 2 by ring,
          show (1 - 2 * δ) * (1 + 2 * δ) = 1 - 4 * δ ^ 2 by ring]
    _ = (1 - 4 * δ ^ 2) ^ (r + (N - r)) := (pow_add _ _ _).symm
    _ = (1 - 4 * δ ^ 2) ^ N := by rw [Nat.add_sub_of_le hrN]

/-- For `0 ≤ b < 1 / 2`, `coinMixFactor b a ≥ 0` for every `a : ℕ`. -/
theorem coinMixFactor_nonneg {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1 / 2) (a : ℕ) :
    0 ≤ coinMixFactor b a := by
  have hb2 : 4 * b ^ 2 ≤ 1 := by nlinarith
  rw [coinMixFactor_def]
  exact div_nonneg (add_nonneg (pow_nonneg (by positivity) _)
    (pow_nonneg (sub_nonneg.mpr hb2) _)) (by norm_num)

/-- For `0 ≤ b < 1 / 2`, `coinMixFactor b` is monotone nondecreasing on `ℕ`. -/
theorem monotone_coinMixFactor {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1 / 2) :
    Monotone (coinMixFactor b) := by
  refine monotone_nat_of_le_succ fun a ↦ ?_
  have hb2_le : 4 * b ^ 2 ≤ 1 := by nlinarith
  have hsub : 0 ≤ 1 - 4 * b ^ 2 := sub_nonneg.mpr hb2_le
  have hle : (1 - 4 * b ^ 2) ^ a ≤ (1 + 4 * b ^ 2) ^ a :=
    pow_le_pow_left₀ hsub (by nlinarith) a
  have hdiff : coinMixFactor b (a + 1) - coinMixFactor b a =
      2 * b ^ 2 * ((1 + 4 * b ^ 2) ^ a - (1 - 4 * b ^ 2) ^ a) := by
    rw [coinMixFactor_def, coinMixFactor_def, pow_succ, pow_succ]
    ring
  have hdiff_nn : 0 ≤ coinMixFactor b (a + 1) - coinMixFactor b a := by
    rw [hdiff]
    exact mul_nonneg (by positivity) (sub_nonneg.mpr hle)
  linarith

/-- For `0 ≤ b < 1 / 2`, `1 ≤ coinMixFactor b a` for every `a : ℕ`. -/
theorem one_le_coinMixFactor {b : ℝ} (hb0 : 0 ≤ b) (hb1 : b < 1 / 2) (a : ℕ) :
    1 ≤ coinMixFactor b a :=
  (coinMixFactor_zero b).symm.trans_le (monotone_coinMixFactor hb0 hb1 (Nat.zero_le a))

private lemma integral_pow_mul_pow_binomial (N : ℕ) (a b : ℝ) :
    ∫ r, a ^ r * b ^ (N - r) ∂Bin(N, ⟨1 / 2, by norm_num, by norm_num⟩) = ((a + b) / 2) ^ N := by
  rw [integral_binomial]
  have hhalf (k : ℕ) (hk : k ≤ N) :
      ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ) ^ k *
        (1 - (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) ^ (N - k) = (2 : ℝ)⁻¹ ^ N := by
    have h1 : ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ) = (2 : ℝ)⁻¹ := by norm_num
    have h2 : (1 - (2 : ℝ)⁻¹) = (2 : ℝ)⁻¹ := by norm_num
    rw [h1, h2, ← pow_add, Nat.add_sub_of_le hk]
  have hsum : ∑ k ∈ Finset.Iic N,
      (↑(N.choose k) * ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ) ^ k *
        (1 - (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) ^ (N - k)) •
        (a ^ k * b ^ (N - k)) =
      (2 : ℝ)⁻¹ ^ N * ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * a ^ k * b ^ (N - k) := by
    rw [Nat.range_succ_eq_Iic, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    calc (↑(N.choose k) * ((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ) ^ k *
            (1 - (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) ^ (N - k)) •
            (a ^ k * b ^ (N - k))
        = (((⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) : ℝ) ^ k *
            (1 - (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval)) ^ (N - k)) *
            ((N.choose k : ℝ) * a ^ k * b ^ (N - k)) := by rw [smul_eq_mul]; ring
      _ = (2 : ℝ)⁻¹ ^ N * ((N.choose k : ℝ) * a ^ k * b ^ (N - k)) := by
          rw [hhalf k (Finset.mem_Iic.mp hk)]
  have hbin : ∑ k ∈ Finset.range (N + 1), (N.choose k : ℝ) * a ^ k * b ^ (N - k) = (a + b) ^ N := by
    rw [add_pow a b N]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  rw [hsum, hbin, ← mul_pow]
  congr 1
  ring

/-- Each signed coin-factor has expectation `1` under `Bin(N, 1/2)`. -/
theorem integral_coinFactor_binomial (N : ℕ) (δ : ℝ) (s : Bool) :
    ∫ r, coinFactor r N δ s ∂Bin(N, ⟨1 / 2, by norm_num, by norm_num⟩) = 1 := by
  let ε : ℝ := if s then 1 else -1
  have hfn : (fun r ↦ coinFactor r N δ s) =
      fun r ↦ (1 + 2 * ε * δ) ^ r * (1 - 2 * ε * δ) ^ (N - r) := by
    ext r; rw [coinFactor_def]
  rw [hfn, integral_pow_mul_pow_binomial,
    show ((1 + 2 * ε * δ + (1 - 2 * ε * δ)) / 2 : ℝ) = 1 by ring, one_pow]

/-- **First moment of `symCoinFactor`**: under `Bin(N, 1/2)`,
`E[symCoinFactor R N δ] = 1`. -/
theorem integral_symCoinFactor_binomial (N : ℕ) (δ : ℝ) :
    ∫ r, symCoinFactor r N δ ∂Bin(N, ⟨1 / 2, by norm_num, by norm_num⟩) = 1 := by
  simp_rw [symCoinFactor_def, integral_div,
    integral_add (integrable_binomial _) (integrable_binomial _),
    integral_coinFactor_binomial]
  norm_num

private lemma integral_sq_coinFactor_binomial (N : ℕ) (δ : ℝ) (s : Bool) :
    ∫ r, coinFactor r N δ s ^ 2 ∂Bin(N, ⟨1 / 2, by norm_num, by norm_num⟩) =
      (1 + 4 * δ ^ 2) ^ N := by
  let ε : ℝ := if s then 1 else -1
  have hε2 : ε ^ 2 = 1 := by cases s <;> simp [ε]
  have hfn : (fun r ↦ coinFactor r N δ s ^ 2) =
      fun r ↦ ((1 + 2 * ε * δ) ^ 2) ^ r * ((1 - 2 * ε * δ) ^ 2) ^ (N - r) := by
    ext r
    rw [coinFactor_def, mul_pow, ← pow_mul, ← pow_mul, mul_comm r 2, mul_comm (N - r) 2,
      pow_mul, pow_mul]
  rw [hfn, integral_pow_mul_pow_binomial]
  congr 1
  linear_combination 4 * δ ^ 2 * hε2

/-- **Second moment of `symCoinFactor`**: under `Bin(N, 1/2)`,
`E[(symCoinFactor R N δ)²] = coinMixFactor δ N`. -/
theorem integral_sq_symCoinFactor_binomial (N : ℕ) (δ : ℝ) :
    ∫ r, symCoinFactor r N δ ^ 2 ∂Bin(N, ⟨1 / 2, by norm_num, by norm_num⟩) =
      coinMixFactor δ N := by
  let μ := Bin(N, ⟨1 / 2, by norm_num, by norm_num⟩)
  have hcross : ∫ r, coinFactor r N δ true * coinFactor r N δ false ∂μ = (1 - 4 * δ ^ 2) ^ N := by
    have hae : (fun r ↦ coinFactor r N δ true * coinFactor r N δ false) =ᵐ[μ]
        fun _ ↦ (1 - 4 * δ ^ 2) ^ N := by
      filter_upwards [ae_le_of_hasLaw_binomial (HasLaw.id (μ := μ))] with r hr
      exact coinFactor_true_mul_false hr δ
    rw [integral_congr_ae hae, integral_const, probReal_univ, one_smul]
  have hexp : (fun r ↦ symCoinFactor r N δ ^ 2) = fun r ↦
      (coinFactor r N δ true ^ 2 +
        2 * (coinFactor r N δ true * coinFactor r N δ false) +
        coinFactor r N δ false ^ 2) / 4 := by
    ext r; rw [symCoinFactor_def]; ring
  have h1 : Integrable (fun r ↦ coinFactor r N δ true ^ 2) μ := integrable_binomial _
  have h2 : Integrable (fun r ↦ 2 * (coinFactor r N δ true * coinFactor r N δ false)) μ :=
    integrable_binomial _
  have h3 : Integrable (fun r ↦ coinFactor r N δ false ^ 2) μ := integrable_binomial _
  have hadd1 := integral_add (h1.add h2) h3
  have hadd2 := integral_add h1 h2
  simp only [Pi.add_apply] at hadd1 hadd2
  rw [hexp, integral_div, hadd1, hadd2, integral_const_mul,
    integral_sq_coinFactor_binomial, integral_sq_coinFactor_binomial,
    hcross, coinMixFactor_def]
  ring

private lemma hasLaw_card_filter_pi_bernoulli {ι : Type*} [Fintype ι] :
    HasLaw (fun y : ι → Bool ↦ (Finset.univ.filter fun t : ι ↦ y t = true).card)
      Bin(Fintype.card ι, ⟨1 / 2, by norm_num, by norm_num⟩)
      (Measure.pi fun _ : ι ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) := by
  let ν := bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  let φ : Bool → ℕ := fun b ↦ if b = true then 1 else 0
  have hind : iIndepFun (fun (t : ι) (y : ι → Bool) ↦ φ (y t)) (Measure.pi fun _ : ι ↦ ν) :=
    iIndepFun_pi (fun _ ↦ Measurable.of_discrete.aemeasurable)
  have hcoord (t : ι) : HasLaw (fun y : ι → Bool ↦ φ (y t))
      Ber((1 : ℕ), 0, ⟨1 / 2, by norm_num, by norm_num⟩) (Measure.pi fun _ : ι ↦ ν) := by
    have hφ : HasLaw φ Ber((1 : ℕ), 0, ⟨1 / 2, by norm_num, by norm_num⟩) ν :=
      ⟨Measurable.of_discrete.aemeasurable, by
        dsimp [ν]
        rw [map_bernoulliMeasure]
        simp [φ]⟩
    exact hφ.comp (measurePreserving_eval (fun _ : ι ↦ ν) t).hasLaw
  have hsum := TauCeti.Probability.iIndepFun.hasLaw_sum_bernoulli hind hcoord
  refine hsum.congr (Filter.Eventually.of_forall fun y ↦ ?_)
  simp only [φ, Finset.sum_boole]
  rw [Finset.card_filter]
  simp

private lemma integral_pi_bernoulli_eq_binomial (N : ℕ) (f : ℕ → ℝ) :
    ∫ y : Fin N → Bool, f (Finset.univ.filter fun t : Fin N ↦ y t = true).card
        ∂(Measure.pi fun _ : Fin N ↦
          bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) =
      ∫ r : ℕ, f r ∂Bin(N, ⟨1 / 2, by norm_num, by norm_num⟩) := by
  have hlaw := hasLaw_card_filter_pi_bernoulli (ι := Fin N)
  have hint := (integral_map (f := f) hlaw.aemeasurable
    Measurable.of_discrete.aestronglyMeasurable).symm
  rwa [hlaw.map_eq, Fintype.card_fin] at hint

/-- **First moment of `symCoinFactor` under i.i.d. fair Bernoulli flips**: for `R(y) = #{t | y t
= true}` under `(Ber(1/2))^N`,
`E[symCoinFactor R N δ] = 1`. -/
theorem integral_symCoinFactor_pi_bernoulli (N : ℕ) (δ : ℝ) :
    ∫ y : Fin N → Bool,
        symCoinFactor (Finset.univ.filter fun t : Fin N ↦ y t = true).card N δ
        ∂(Measure.pi fun _ : Fin N ↦
          bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) = 1 := by
  rw [integral_pi_bernoulli_eq_binomial N (fun r ↦ symCoinFactor r N δ),
    integral_symCoinFactor_binomial]

/-- **Second moment of `symCoinFactor` under i.i.d. fair Bernoulli flips**: for `R(y) = #{t | y
t = true}` under `(Ber(1/2))^N`,
`E[(symCoinFactor R N δ)²] = coinMixFactor δ N`. -/
theorem integral_sq_symCoinFactor_pi_bernoulli (N : ℕ) (δ : ℝ) :
    ∫ y : Fin N → Bool,
        symCoinFactor (Finset.univ.filter fun t : Fin N ↦ y t = true).card N δ ^ 2
        ∂(Measure.pi fun _ : Fin N ↦
          bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩) = coinMixFactor δ N := by
  rw [integral_pi_bernoulli_eq_binomial N (fun r ↦ symCoinFactor r N δ ^ 2),
    integral_sq_symCoinFactor_binomial]

end FactorsAndMoments

/-! ### Exact likelihood ratios and Radon–Nikodym derivative -/

section LikelihoodRatios

private lemma half_unit_singleton_local (y : Bool) :
    bernoulliMeasure true false (⟨1 / 2, by norm_num, by norm_num⟩ : unitInterval) {y} =
      (2 : ℝ≥0∞)⁻¹ := by
  refine (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (by simp)).mp ?_
  rw [← measureReal_def, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  cases y
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) rfl]
    norm_num
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      rfl (by simp)]
    norm_num

private lemma uniformOn_univ_fin_singleton_local {z : ℕ} (_hz : 1 ≤ z) (i : Fin z) :
    (uniformOn (Set.univ : Set (Fin z))) {i} = (z : ℝ≥0∞)⁻¹ := by
  rw [← Finset.coe_univ, Finset.uniformOn_coe_finset_apply_singleton]
  simp

private lemma coinNullRound_singleton_local {z : ℕ} (hz : 1 ≤ z) (p : Fin z × Bool) :
    ((uniformOn (Set.univ : Set (Fin z))).prod
      (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)) {p} =
      (z : ℝ≥0∞)⁻¹ * (2 : ℝ≥0∞)⁻¹ := by
  rw [← Set.singleton_prod_singleton, Measure.prod_prod, uniformOn_univ_fin_singleton_local hz,
    half_unit_singleton_local]

private lemma coinParamRound_singleton {z : ℕ} (hz : 1 ≤ z) (S : Finset (Fin z))
    (σ : Fin z → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (p : Fin z × Bool) :
    coinParamRound z S σ δ hδ0 hδ1 {p} =
      (z : ℝ≥0∞)⁻¹ * bernoulliMeasure true false (coinBias S σ hδ0 hδ1 p.1) {p.2} := by
  rcases p with ⟨i, y⟩
  rw [coinParamRound_def, Measure.bind_apply (measurableSet_singleton (i, y))
    Measurable.of_discrete.aemeasurable, lintegral_fintype, Finset.sum_eq_single i]
  · rw [Measure.map_apply (Measurable.of_discrete (f := Prod.mk i)) (measurableSet_singleton _)]
    have hpre : Prod.mk i ⁻¹' {(i, y)} = {y} := by ext b; simp
    rw [hpre, uniformOn_univ_fin_singleton_local hz, mul_comm]
  · intro j _ hji
    rw [Measure.map_apply (Measurable.of_discrete (f := Prod.mk j)) (measurableSet_singleton _)]
    have hpre : Prod.mk j ⁻¹' {(i, y)} = ∅ := by ext b; simp [hji]
    rw [hpre, measure_empty, zero_mul]
  · simp

private lemma coinParamRound_real_singleton_div {z : ℕ} (hz : 1 ≤ z) (S : Finset (Fin z))
    (σ : Fin z → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (p : Fin z × Bool) :
    (coinParamRound z S σ δ hδ0 hδ1).real {p} /
      ((uniformOn (Set.univ : Set (Fin z))).prod
        (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)).real {p} =
      if p.1 ∈ S then
        if p.2 = true then 1 + 2 * (if σ p.1 then (1 : ℝ) else -1) * δ
        else 1 - 2 * (if σ p.1 then (1 : ℝ) else -1) * δ
      else 1 := by
  have hz_pos : (0 : ℝ) < z := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (by omega))
  have hnum : (coinParamRound z S σ δ hδ0 hδ1).real {p} =
      (z : ℝ)⁻¹ * (bernoulliMeasure true false (coinBias S σ hδ0 hδ1 p.1)).real {p.2} := by
    rw [measureReal_def, coinParamRound_singleton hz, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, measureReal_def]
  have hden : ((uniformOn (Set.univ : Set (Fin z))).prod
      (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)).real {p} =
      (z : ℝ)⁻¹ * (2 : ℝ)⁻¹ := by
    rw [measureReal_def, coinNullRound_singleton_local hz, ENNReal.toReal_mul, ENNReal.toReal_inv,
      ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_ofNat]
  rw [hnum, hden, mul_div_mul_left _ _ (inv_ne_zero hz_pos.ne')]
  rcases p with ⟨i, y⟩
  dsimp only
  cases y
  · rw [bernoulliMeasure_real_apply_of_notMem_of_mem _ (measurableSet_singleton false)
      (by simp) rfl]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, Bool.false_eq_true, coinBias_of_mem _ hδ0 hδ1 hi]
      cases σ i <;> simp <;> ring
    · simp only [hi, ↓reduceIte, coinBias_of_notMem _ hδ0 hδ1 hi]
      norm_num
  · rw [bernoulliMeasure_real_apply_of_mem_of_notMem _ (measurableSet_singleton true)
      rfl (by simp)]
    by_cases hi : i ∈ S
    · simp only [hi, ↓reduceIte, coinBias_of_mem _ hδ0 hδ1 hi]
      cases σ i <;> simp <;> ring
    · simp only [hi, ↓reduceIte, coinBias_of_notMem _ hδ0 hδ1 hi]
      norm_num

/-- Exact likelihood ratio of `coinParamLaw` versus `coinNullLaw` at sample `ω`. -/
theorem coinParamLaw_real_singleton_div_coinNullLaw {z : ℕ} (hz : 1 ≤ z) (n : ℕ)
    (S : Finset (Fin z)) (σ : Fin z → Bool) {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2)
    (ω : Fin n → Fin z × Bool) :
    (coinParamLaw z n S σ δ hδ0 hδ1).real {ω} / (coinNullLaw z n).real {ω} =
      ∏ i ∈ S, coinFactor (coinHeads ω i) (coinCount ω i) δ (σ i) := by
  have : Nonempty (Fin z) := ⟨⟨0, hz⟩⟩
  have : IsProbabilityMeasure (coinParamRound z S σ δ hδ0 hδ1) :=
    isProbabilityMeasure_coinParamRound hz S σ hδ0 hδ1
  let round₀ : Measure (Fin z × Bool) :=
    (uniformOn (Set.univ : Set (Fin z))).prod
      (bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
  have hnum : (coinParamLaw z n S σ δ hδ0 hδ1).real {ω} =
      ∏ t : Fin n, (coinParamRound z S σ δ hδ0 hδ1).real {ω t} := by
    rw [measureReal_def, coinParamLaw_def, Measure.pi_singleton, ENNReal.toReal_prod]
    rfl
  have hden : (coinNullLaw z n).real {ω} = ∏ t : Fin n, round₀.real {ω t} := by
    rw [measureReal_def, coinNullLaw_def, Measure.pi_singleton, ENNReal.toReal_prod]
    rfl
  rw [hnum, hden, ← Finset.prod_div_distrib]
  dsimp only [round₀]
  simp_rw [coinParamRound_real_singleton_div hz S σ hδ0 hδ1]
  rw [← Finset.prod_fiberwise Finset.univ (fun t : Fin n ↦ (ω t).1)]
  calc ∏ i : Fin z, ∏ t ∈ Finset.univ with (ω t).1 = i,
        (if (ω t).1 ∈ S then
          if (ω t).2 = true then 1 + 2 * (if σ (ω t).1 then (1 : ℝ) else -1) * δ
          else 1 - 2 * (if σ (ω t).1 then (1 : ℝ) else -1) * δ else 1)
      = ∏ i : Fin z,
          if i ∈ S then coinFactor (coinHeads ω i) (coinCount ω i) δ (σ i) else 1 := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte]
          let u : ℝ := 1 + 2 * (if σ i then (1 : ℝ) else -1) * δ
          let v : ℝ := 1 - 2 * (if σ i then (1 : ℝ) else -1) * δ
          let A : Finset (Fin n) := Finset.univ.filter fun t : Fin n ↦ (ω t).1 = i
          have hcongr : ∏ t ∈ A, (if (ω t).1 ∈ S then
                if (ω t).2 = true then 1 + 2 * (if σ (ω t).1 then (1 : ℝ) else -1) * δ
                else 1 - 2 * (if σ (ω t).1 then (1 : ℝ) else -1) * δ else 1) =
              ∏ t ∈ A, if (ω t).2 = true then u else v := by
            refine Finset.prod_congr rfl fun t ht ↦ ?_
            have hti : (ω t).1 = i := (Finset.mem_filter.mp ht).2
            simp [hti, hi, u, v]
          have hT : ∏ t ∈ A.filter (fun t ↦ (ω t).2 = true),
              (if (ω t).2 = true then u else v) = u ^ coinHeads ω i := by
            have hc : ∏ t ∈ A.filter (fun t ↦ (ω t).2 = true),
                (if (ω t).2 = true then u else v) =
                ∏ _t ∈ A.filter (fun t ↦ (ω t).2 = true), u :=
              Finset.prod_congr rfl fun t ht ↦ ite_eq_left (Finset.mem_filter.mp ht).2
            rw [hc, Finset.prod_const, Finset.filter_filter, ← coinHeads_def]
          have hF : ∏ t ∈ A.filter (fun t ↦ ¬ (ω t).2 = true),
              (if (ω t).2 = true then u else v) = v ^ (coinCount ω i - coinHeads ω i) := by
            have hc : ∏ t ∈ A.filter (fun t ↦ ¬ (ω t).2 = true),
                (if (ω t).2 = true then u else v) =
                ∏ _t ∈ A.filter (fun t ↦ ¬ (ω t).2 = true), v :=
              Finset.prod_congr rfl fun t ht ↦ ite_eq_right (Finset.mem_filter.mp ht).2
            have hcard : (A.filter fun t ↦ ¬ (ω t).2 = true).card =
                coinCount ω i - coinHeads ω i := by
              have hdisj : Disjoint (A.filter fun t ↦ (ω t).2 = true)
                  (A.filter fun t ↦ ¬ (ω t).2 = true) :=
                Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ h2 h1
              have hunion : A.filter (fun t ↦ (ω t).2 = true) ∪
                  A.filter (fun t ↦ ¬ (ω t).2 = true) = A := by
                ext t; simp only [Finset.mem_union, Finset.mem_filter]; tauto
              have hadd := congrArg Finset.card hunion
              rw [Finset.card_union_of_disjoint hdisj, Finset.filter_filter,
                ← coinHeads_def, ← coinCount_def] at hadd
              omega
            rw [hc, Finset.prod_const, hcard]
          rw [hcongr, ← Finset.prod_filter_mul_prod_filter_not A (fun t ↦ (ω t).2 = true),
            hT, hF, coinFactor_def]
        · simp only [hi, ↓reduceIte]
          refine Finset.prod_eq_one fun t ht ↦ ?_
          simp [(Finset.mem_filter.mp ht).2, hi]
    _ = ∏ i ∈ S, coinFactor (coinHeads ω i) (coinCount ω i) δ (σ i) := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]

private lemma toReal_lintegral_fintype {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ≥0∞} (hf : ∀ x, f x ≠ ∞) :
    (∫⁻ x, f x ∂μ).toReal = ∫ x, (f x).toReal ∂μ := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [lintegral_fintype,
    ENNReal.toReal_sum fun x _ ↦ ENNReal.mul_ne_top (hf x) (measure_ne_top μ _),
    integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun x _ ↦ ?_
  rw [ENNReal.toReal_mul, smul_eq_mul, measureReal_def, mul_comm]

private lemma lintegral_fintype_ne_top {α : Type*} [Finite α] [MeasurableSpace α]
    [MeasurableSingletonClass α] (μ : Measure α) [IsFiniteMeasure μ]
    {f : α → ℝ≥0∞} (hf : ∀ x, f x ≠ ∞) :
    (∫⁻ x, f x ∂μ) ≠ ∞ := by
  let _ : Fintype α := Fintype.ofFinite α
  rw [lintegral_fintype]
  exact ENNReal.sum_ne_top.mpr fun x _ ↦ ENNReal.mul_ne_top (hf x) (measure_ne_top μ {x})

private lemma isFiniteMeasure_uniformPowersetCardMeasure (z s : ℕ) :
    IsFiniteMeasure (ProbabilityTheory.uniformPowersetCardMeasure z s) := by
  rcases le_or_gt s z with hs | hs
  · have := ProbabilityTheory.isProbabilityMeasure_uniformPowersetCardMeasure hs
    infer_instance
  · rw [ProbabilityTheory.uniformPowersetCardMeasure_eq_zero_of_lt hs]
    infer_instance

/-- Exact likelihood ratio of `coinAltLaw` versus `coinNullLaw` at sample `ω`:
`Λ(ω) = E_S[∏_{i ∈ S} symCoinFactor (Rᵢ(ω)) (Nᵢ(ω)) δ]`. -/
theorem coinAltLaw_real_singleton_div_coinNullLaw {z : ℕ} (hz : 1 ≤ z) (s n : ℕ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (ω : Fin n → Fin z × Bool) :
    (coinAltLaw z s n δ hδ0 hδ1).real {ω} / (coinNullLaw z n).real {ω} =
      ∫ S, (∏ i ∈ S, symCoinFactor (coinHeads ω i) (coinCount ω i) δ)
        ∂(ProbabilityTheory.uniformPowersetCardMeasure z s) := by
  have : IsFiniteMeasure (ProbabilityTheory.uniformPowersetCardMeasure z s) :=
    isFiniteMeasure_uniformPowersetCardMeasure z s
  let μS := ProbabilityTheory.uniformPowersetCardMeasure z s
  let μσ : Measure (Fin z → Bool) :=
    Measure.pi fun _ : Fin z ↦ bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩
  have hprobParam (S : Finset (Fin z)) (σ : Fin z → Bool) :
      IsProbabilityMeasure (coinParamLaw z n S σ δ hδ0 hδ1) :=
    isProbabilityMeasure_coinParamLaw hz n S σ hδ0 hδ1
  have hQ_eq : (coinAltLaw z s n δ hδ0 hδ1).real {ω} =
      ∫ S, (∫ σ, (coinParamLaw z n S σ δ hδ0 hδ1).real {ω} ∂μσ) ∂μS := by
    rw [measureReal_def, coinAltLaw_def,
      Measure.bind_apply (measurableSet_singleton ω) Measurable.of_discrete.aemeasurable]
    have hinner_eq (S : Finset (Fin z)) :
        ((μσ.bind fun σ ↦ coinParamLaw z n S σ δ hδ0 hδ1) {ω}).toReal =
          ∫ σ, (coinParamLaw z n S σ δ hδ0 hδ1).real {ω} ∂μσ := by
      rw [Measure.bind_apply (measurableSet_singleton ω) Measurable.of_discrete.aemeasurable,
        toReal_lintegral_fintype μσ fun σ ↦ by
          have := hprobParam S σ
          exact measure_ne_top _ _]
      rfl
    have hinner_fin (S : Finset (Fin z)) :
        (μσ.bind fun σ ↦ coinParamLaw z n S σ δ hδ0 hδ1) {ω} ≠ ∞ := by
      rw [Measure.bind_apply (measurableSet_singleton ω) Measurable.of_discrete.aemeasurable]
      exact lintegral_fintype_ne_top μσ fun σ ↦ by
        have := hprobParam S σ
        exact measure_ne_top _ _
    rw [toReal_lintegral_fintype μS hinner_fin]
    exact integral_congr_ae (Filter.Eventually.of_forall hinner_eq)
  rw [hQ_eq, ← integral_div]
  refine integral_congr_ae (Filter.Eventually.of_forall fun S ↦ ?_)
  dsimp only
  rw [← integral_div]
  have hσ_integrand : (fun σ : Fin z → Bool ↦
      (coinParamLaw z n S σ δ hδ0 hδ1).real {ω} / (coinNullLaw z n).real {ω}) =
      fun σ ↦ ∏ i : Fin z,
        (if i ∈ S then coinFactor (coinHeads ω i) (coinCount ω i) δ (σ i) else 1) := by
    ext σ
    rw [coinParamLaw_real_singleton_div_coinNullLaw hz n S σ hδ0 hδ1 ω]
    exact ((Finset.prod_ite_mem Finset.univ S _).trans (by rw [Finset.univ_inter])).symm
  dsimp only [μσ]
  rw [hσ_integrand, MeasureTheory.integral_fintype_prod_eq_prod
    (fun i b ↦ if i ∈ S then coinFactor (coinHeads ω i) (coinCount ω i) δ b else 1)]
  calc ∏ i : Fin z, ∫ b : Bool,
        (if i ∈ S then coinFactor (coinHeads ω i) (coinCount ω i) δ b else 1)
          ∂(bernoulliMeasure true false ⟨1 / 2, by norm_num, by norm_num⟩)
      = ∏ i : Fin z, if i ∈ S then symCoinFactor (coinHeads ω i) (coinCount ω i) δ else 1 := by
        refine Finset.prod_congr rfl fun i _ ↦ ?_
        by_cases hi : i ∈ S
        · simp only [hi, ↓reduceIte, integral_bernoulliMeasure, symCoinFactor_def]
          norm_num; ring
        · simp only [hi, ↓reduceIte, integral_const, probReal_univ, one_smul]
    _ = ∏ i ∈ S, symCoinFactor (coinHeads ω i) (coinCount ω i) δ := by
        rw [Finset.prod_ite_mem, Finset.univ_inter]

/-- Exact Radon–Nikodym derivative of `coinAltLaw` with respect to `coinNullLaw`. -/
theorem rnDeriv_coinAltLaw_coinNullLaw_toReal {z : ℕ} (hz : 1 ≤ z) (s n : ℕ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ1 : δ < 1 / 2) (ω : Fin n → Fin z × Bool) :
    ((coinAltLaw z s n δ hδ0 hδ1).rnDeriv (coinNullLaw z n) ω).toReal =
      ∫ S, (∏ i ∈ S, symCoinFactor (coinHeads ω i) (coinCount ω i) δ)
        ∂(ProbabilityTheory.uniformPowersetCardMeasure z s) := by
  have : IsProbabilityMeasure (coinNullLaw z n) := isProbabilityMeasure_coinNullLaw hz n
  rw [Measure.rnDeriv_eq_measure_singleton_div (coinNullLaw_singleton_ne_zero hz n ω)
    (measure_ne_top _ _), ENNReal.toReal_div, ← measureReal_def, ← measureReal_def,
    coinAltLaw_real_singleton_div_coinNullLaw hz s n hδ0 hδ1 ω]

end LikelihoodRatios

end Papers.arxiv_2511_03708
