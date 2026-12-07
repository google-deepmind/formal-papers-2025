module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Allen Lobo, Saravanan Arumugam, "On the
   dynamical evolution of randomness Part A: Random experiments as dynamical systems",
   arXiv:2502.13978 (v2), https://arxiv.org/abs/2502.13978v2. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.MeanInequalities

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Definitions and Finite-Sample Bounds for Λ-Entropy

This module formalizes the core definitions and algebraic / finite-sample properties introduced
in Section 2 and Section 4 of Lobo and Arumugam (`arXiv:2502.13978v2`): empirical outcome
probabilities `Pᵢ^ε = fᵢ / n`, the `Λ`-entropy `Λ_σ = ∏ᵢ Pᵢ^ε`, its theoretical counterpart
`Λ_σ^0 = ∏ᵢ Pᵢ`, the empirical randomness deviation `σ_ε = |Λ_σ - Λ_σ^0|`, the sign indicator
`δ ∈ {-1, 0, 1}`, the Malthusian growth rate `h(f, n)`, and the two-outcome probability
vector field. It establishes the normalization sum, small-sample pigeonhole vanishing (`n < m`),
and the AM-GM upper bound `Λ_σ ≤ (1 / m)^m` with equality characterization at uniformity.

## Main declarations

* `Papers.arxiv_2502_13978.empiricalProb`: empirical probability `Pᵢ^ε = fᵢ / n`.
* `Papers.arxiv_2502_13978.lambdaEntropy`: empirical `Λ`-entropy `Λ_σ = ∏ᵢ (fᵢ / n)`.
* `Papers.arxiv_2502_13978.theoreticalLambdaEntropy`: theoretical `Λ`-entropy `Λ_σ^0 = ∏ᵢ Pᵢ`.
* `Papers.arxiv_2502_13978.empiricalRandomnessParam`: deviation `σ_ε = |Λ_σ - Λ_σ^0|`.
* `Papers.arxiv_2502_13978.lambdaEntropySign`: sign `δ ∈ {-1, 0, 1}` of `Λ_σ - Λ_σ^0`.
* `Papers.arxiv_2502_13978.malthusianGrowthRate`: growth rate `h(f, t) = ∑ᵢ fᵢ'(t)/fᵢ(t) - m/t`.
* `Papers.arxiv_2502_13978.twoOutcomeProbVectorField`: vector field `h · p(1 - p)/(1 - 2p)`.
* `Papers.arxiv_2502_13978.lambdaEntropy_eq_zero_of_sum_nat_lt`: pigeonhole vanishing (`n < m`).
* `Papers.arxiv_2502_13978.lambdaEntropy_le_inv_card_pow`: sharp AM-GM upper bound `(1 / m)^m`.
* `Papers.arxiv_2502_13978.lambdaEntropy_eq_inv_card_pow_iff`: uniformity equality criterion.

## Source correspondence

* `empiricalProb`: equation (4) (`main.tex:76`).
* `lambdaEntropy`: equation (5) (`main.tex:81`).
* `theoreticalLambdaEntropy`: equation (6) (`main.tex:86`).
* `empiricalRandomnessParam`: equation (9) (`main.tex:101`).
* `lambdaEntropySign`, `lambdaEntropy_eq_theoretical_add_sign_mul`: equation (13)
  (`main.tex:128-133`).
* `lambdaEntropy_eq_zero_of_sum_nat_lt`: small-sample remark (`main.tex:120`).
* `lambdaEntropy_le_inv_card_pow`, `lambdaEntropy_eq_inv_card_pow_iff`: `main.tex:95, 137`.
* `malthusianGrowthRate`: equation (24) (`main.tex:271`).
* `twoOutcomeProbVectorField`: equation (27) (`main.tex:275`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2502_13978

noncomputable section

/-- Empirical probability `Pᵢ^ε = fᵢ / n` of outcome `i` after `n` repetitions (`main.tex:76`). -/
def empiricalProb {ι : Type*} (f : ι → ℝ) (n : ℝ) (i : ι) : ℝ :=
  f i / n

theorem empiricalProb_def {ι : Type*} (f : ι → ℝ) (n : ℝ) :
    empiricalProb f n = fun i ↦ f i / n := by
  delta empiricalProb
  rfl

@[simp]
theorem empiricalProb_apply {ι : Type*} (f : ι → ℝ) (n : ℝ) (i : ι) :
    empiricalProb f n i = f i / n := by
  delta empiricalProb
  rfl

/-- Empirical `Λ`-entropy `Λ_σ = ∏ᵢ Pᵢ^ε = ∏ᵢ (fᵢ / n)` of an experiment (`main.tex:81`). -/
def lambdaEntropy {ι : Type*} [Fintype ι] (f : ι → ℝ) (n : ℝ) : ℝ :=
  ∏ i : ι, empiricalProb f n i

theorem lambdaEntropy_def {ι : Type*} [Fintype ι] (f : ι → ℝ) (n : ℝ) :
    lambdaEntropy f n = ∏ i : ι, empiricalProb f n i := by
  delta lambdaEntropy
  rfl

/-- Theoretical `Λ`-entropy `Λ_σ^0 = ∏ᵢ Pᵢ` for theoretical probabilities `P` (`main.tex:86`). -/
def theoreticalLambdaEntropy {ι : Type*} [Fintype ι] (P : ι → ℝ) : ℝ :=
  ∏ i : ι, P i

theorem theoreticalLambdaEntropy_def {ι : Type*} [Fintype ι] (P : ι → ℝ) :
    theoreticalLambdaEntropy P = ∏ i : ι, P i := by
  delta theoreticalLambdaEntropy
  rfl

/-- Empirical randomness parameter `σ_ε = |Λ_σ - Λ_σ^0|` (`main.tex:101`). -/
def empiricalRandomnessParam {ι : Type*} [Fintype ι] (f P : ι → ℝ) (n : ℝ) : ℝ :=
  |lambdaEntropy f n - theoreticalLambdaEntropy P|

theorem empiricalRandomnessParam_def {ι : Type*} [Fintype ι] (f P : ι → ℝ) (n : ℝ) :
    empiricalRandomnessParam f P n = |lambdaEntropy f n - theoreticalLambdaEntropy P| := by
  delta empiricalRandomnessParam
  rfl

/-- Sign indicator `δ ∈ {-1, 0, 1}` of `Λ_σ - Λ_σ^0` (`main.tex:129-133`). -/
def lambdaEntropySign {ι : Type*} [Fintype ι] (f P : ι → ℝ) (n : ℝ) : ℝ :=
  if theoreticalLambdaEntropy P < lambdaEntropy f n then 1
  else if lambdaEntropy f n < theoreticalLambdaEntropy P then -1
  else 0

/-- Malthusian growth rate `h(f, t) = (∑ᵢ fᵢ'(t) / fᵢ(t)) - m / t` of `Λ`-entropy
(`main.tex:271`). -/
def malthusianGrowthRate {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (t : ℝ) : ℝ :=
  (∑ i : ι, deriv (f i) t / f i t) - (Fintype.card ι : ℝ) / t

theorem malthusianGrowthRate_def {ι : Type*} [Fintype ι] (f : ι → ℝ → ℝ) (t : ℝ) :
    malthusianGrowthRate f t = (∑ i : ι, deriv (f i) t / f i t) - (Fintype.card ι : ℝ) / t := by
  delta malthusianGrowthRate
  rfl

/-- Vector field `p ↦ h · p(1 - p) / (1 - 2p)` of the two-outcome nonlinear probability evolution
equation (`main.tex:275`). -/
def twoOutcomeProbVectorField (h p : ℝ) : ℝ :=
  h * (p * (1 - p) / (1 - 2 * p))

theorem twoOutcomeProbVectorField_def (h : ℝ) :
    twoOutcomeProbVectorField h = fun p ↦ h * (p * (1 - p) / (1 - 2 * p)) := by
  delta twoOutcomeProbVectorField
  rfl

@[simp]
theorem twoOutcomeProbVectorField_apply (h p : ℝ) :
    twoOutcomeProbVectorField h p = h * (p * (1 - p) / (1 - 2 * p)) := by
  delta twoOutcomeProbVectorField
  rfl

/-- When outcome frequencies sum to `n ≠ 0`, the empirical probabilities sum to `1`
(`main.tex:52`). -/
theorem sum_empiricalProb_eq_one {ι : Type*} [Fintype ι] {f : ι → ℝ} {n : ℝ}
    (hsum : ∑ i : ι, f i = n) (hn : n ≠ 0) :
    ∑ i : ι, empiricalProb f n i = 1 := by
  simp only [empiricalProb_apply, ← Finset.sum_div, hsum, div_self hn]

/-- Product-over-power form `Λ_σ = (∏ᵢ fᵢ) / n^m` (`main.tex:81`). -/
theorem lambdaEntropy_eq_prod_div_pow {ι : Type*} [Fintype ι] (f : ι → ℝ) (n : ℝ) :
    lambdaEntropy f n = (∏ i : ι, f i) / n ^ Fintype.card ι := by
  rw [lambdaEntropy_def]
  simp only [empiricalProb_apply, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ]

/-- For an unbiased experiment with `Pᵢ = 1 / m`, `Λ_σ^0 = (1 / m)^m` (`main.tex:72, 86`). -/
theorem theoreticalLambdaEntropy_uniform {ι : Type*} [Fintype ι] :
    theoreticalLambdaEntropy (fun _ : ι ↦ (1 : ℝ) / Fintype.card ι) =
      ((1 : ℝ) / Fintype.card ι) ^ Fintype.card ι := by
  rw [theoreticalLambdaEntropy_def, Finset.prod_const, Finset.card_univ]

/-- Nonnegativity of `σ_ε` (`main.tex:101`). -/
theorem empiricalRandomnessParam_nonneg {ι : Type*} [Fintype ι] (f P : ι → ℝ) (n : ℝ) :
    0 ≤ empiricalRandomnessParam f P n := by
  rw [empiricalRandomnessParam_def]
  exact abs_nonneg _

/-- Vanishing of `σ_ε` characterizes `Λ_σ = Λ_σ^0` (`main.tex:106`). -/
theorem empiricalRandomnessParam_eq_zero_iff {ι : Type*} [Fintype ι] (f P : ι → ℝ) (n : ℝ) :
    empiricalRandomnessParam f P n = 0 ↔ lambdaEntropy f n = theoreticalLambdaEntropy P := by
  rw [empiricalRandomnessParam_def, abs_eq_zero, sub_eq_zero]

/-- Decomposition `Λ_σ = Λ_σ^0 + δ · σ_ε` (`main.tex:128-133`). -/
theorem lambdaEntropy_eq_theoretical_add_sign_mul {ι : Type*} [Fintype ι] (f P : ι → ℝ) (n : ℝ) :
    lambdaEntropy f n =
      theoreticalLambdaEntropy P + lambdaEntropySign f P n * empiricalRandomnessParam f P n := by
  rw [lambdaEntropySign, empiricalRandomnessParam_def]
  split_ifs with h1 h2
  · rw [abs_of_pos (sub_pos.mpr h1)]
    ring
  · rw [abs_of_neg (sub_neg.mpr h2)]
    ring
  · have heq : lambdaEntropy f n = theoreticalLambdaEntropy P :=
      le_antisymm (le_of_not_gt h1) (le_of_not_gt h2)
    simp [heq]

/-- The sign indicator `δ` takes values strictly in `{-1, 0, 1}` (`main.tex:129-133`). -/
theorem lambdaEntropySign_mem {ι : Type*} [Fintype ι] (f P : ι → ℝ) (n : ℝ) :
    lambdaEntropySign f P n = 1 ∨ lambdaEntropySign f P n = -1 ∨ lambdaEntropySign f P n = 0 := by
  rw [lambdaEntropySign]
  split_ifs <;> simp

/-- Pigeonhole small-sample vanishing: when natural-number outcome counts `c : ι → ℕ` sum to
`N < Fintype.card ι`, at least one outcome has frequency `0` (`main.tex:120`). -/
theorem exists_count_eq_zero_of_sum_lt {ι : Type*} [Fintype ι] (c : ι → ℕ)
    (hlt : ∑ i : ι, c i < Fintype.card ι) :
    ∃ i : ι, c i = 0 := by
  by_contra! hpos
  have hle : Fintype.card ι ≤ ∑ i : ι, c i := by
    calc
      Fintype.card ι = ∑ _ : ι, 1 := by simp
      _ ≤ ∑ i : ι, c i := Finset.sum_le_sum fun i _ ↦ Nat.one_le_iff_ne_zero.mpr (hpos i)
  omega

/-- For natural-number counts summing to `N < m`, `Λ_σ = 0` (`main.tex:120`). -/
theorem lambdaEntropy_eq_zero_of_sum_nat_lt {ι : Type*} [Fintype ι] (c : ι → ℕ) (n : ℝ)
    (hlt : ∑ i : ι, c i < Fintype.card ι) :
    lambdaEntropy (fun i ↦ (c i : ℝ)) n = 0 := by
  obtain ⟨i₀, hi₀⟩ := exists_count_eq_zero_of_sum_lt c hlt
  rw [lambdaEntropy_def]
  exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [empiricalProb_apply, hi₀])

/-- Nonnegativity of `Λ_σ` when frequencies are nonnegative and `0 ≤ n` (`main.tex:81`). -/
theorem lambdaEntropy_nonneg {ι : Type*} [Fintype ι] {f : ι → ℝ} {n : ℝ}
    (hf : ∀ i : ι, 0 ≤ f i) (hn : 0 ≤ n) :
    0 ≤ lambdaEntropy f n := by
  rw [lambdaEntropy_def]
  exact Finset.prod_nonneg fun i _ ↦ div_nonneg (hf i) hn

/-- AM-GM upper bound: for `m ≥ 1` outcomes with nonnegative frequencies summing to `n > 0`,
`Λ_σ ≤ (1 / m)^m` (`main.tex:95, 137`). -/
theorem lambdaEntropy_le_inv_card_pow {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ} {n : ℝ} (hf : ∀ i : ι, 0 ≤ f i) (hsum : ∑ i : ι, f i = n) (hn : 0 < n) :
    lambdaEntropy f n ≤ ((1 : ℝ) / Fintype.card ι) ^ Fintype.card ι := by
  set m : ℕ := Fintype.card ι
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr Fintype.card_pos
  have hw_sum : ∑ _ : ι, (m : ℝ)⁻¹ = 1 := by simp [m]
  have hgm := Real.geom_mean_le_arith_mean_weighted (Finset.univ : Finset ι)
    (fun _ ↦ (m : ℝ)⁻¹) (fun i ↦ empiricalProb f n i)
    (fun _ _ ↦ inv_nonneg.mpr hm_pos.le) hw_sum
    (fun i _ ↦ div_nonneg (hf i) hn.le)
  have hsum_prob : ∑ i : ι, empiricalProb f n i = 1 := sum_empiricalProb_eq_one hsum hn.ne'
  have hrhs : ∑ i : ι, (m : ℝ)⁻¹ * empiricalProb f n i = (m : ℝ)⁻¹ := by
    rw [← Finset.mul_sum, hsum_prob, mul_one]
  have hnonneg : 0 ≤ ∏ i : ι, empiricalProb f n i :=
    Finset.prod_nonneg fun i _ ↦ div_nonneg (hf i) hn.le
  have hlhs : ∏ i : ι, empiricalProb f n i ^ ((m : ℝ)⁻¹) =
      (∏ i : ι, empiricalProb f n i) ^ ((m : ℝ)⁻¹) :=
    Real.finsetProd_rpow Finset.univ (fun i ↦ empiricalProb f n i)
      (fun i _ ↦ div_nonneg (hf i) hn.le) ((m : ℝ)⁻¹)
  rw [hlhs, hrhs] at hgm
  have hpow := pow_le_pow_left₀ (Real.rpow_nonneg hnonneg _) hgm m
  rw [← Real.rpow_natCast, ← Real.rpow_mul hnonneg, inv_mul_cancel₀ hm_pos.ne',
    Real.rpow_one, ← one_div] at hpow
  simpa only [lambdaEntropy_def, m] using hpow

/-- Equality characterization in the AM-GM bound: for `m ≥ 1` outcomes with nonnegative
frequencies summing to `n > 0`, `Λ_σ = (1 / m)^m` if and only if every outcome has equal
frequency `fᵢ = n / m` (`main.tex:95, 137`). -/
theorem lambdaEntropy_eq_inv_card_pow_iff {ι : Type*} [Fintype ι] [Nonempty ι]
    {f : ι → ℝ} {n : ℝ} (hf : ∀ i : ι, 0 ≤ f i) (hsum : ∑ i : ι, f i = n) (hn : 0 < n) :
    lambdaEntropy f n = ((1 : ℝ) / Fintype.card ι) ^ Fintype.card ι ↔
      ∀ i : ι, f i = n / Fintype.card ι := by
  set m : ℕ := Fintype.card ι
  have hm_pos : (0 : ℝ) < m := Nat.cast_pos.mpr Fintype.card_pos
  have hw_sum : ∑ _ : ι, (m : ℝ)⁻¹ = 1 := by
    simp [m]
  have hsum_prob : ∑ i : ι, empiricalProb f n i = 1 := sum_empiricalProb_eq_one hsum hn.ne'
  have hrhs : ∑ i : ι, (m : ℝ)⁻¹ * empiricalProb f n i = (m : ℝ)⁻¹ := by
    rw [← Finset.mul_sum, hsum_prob, mul_one]
  have hnonneg : 0 ≤ ∏ i : ι, empiricalProb f n i :=
    Finset.prod_nonneg fun i _ ↦ div_nonneg (hf i) hn.le
  have hlhs : ∏ i : ι, empiricalProb f n i ^ ((m : ℝ)⁻¹) =
      (∏ i : ι, empiricalProb f n i) ^ ((m : ℝ)⁻¹) :=
    Real.finsetProd_rpow Finset.univ (fun i ↦ empiricalProb f n i)
      (fun i _ ↦ div_nonneg (hf i) hn.le) ((m : ℝ)⁻¹)
  constructor
  · intro heq
    have hgm_iff := Real.geom_mean_eq_arith_mean_weighted_iff_of_pos (Finset.univ : Finset ι)
      (fun _ ↦ (m : ℝ)⁻¹) (fun i ↦ empiricalProb f n i)
      (fun _ _ ↦ inv_pos.mpr hm_pos) hw_sum
      (fun i _ ↦ div_nonneg (hf i) hn.le)
    rw [hlhs, hrhs] at hgm_iff
    have hroot : (∏ i : ι, empiricalProb f n i) ^ ((m : ℝ)⁻¹) = (m : ℝ)⁻¹ := by
      calc
        (∏ i : ι, empiricalProb f n i) ^ ((m : ℝ)⁻¹)
            = (lambdaEntropy f n) ^ ((m : ℝ)⁻¹) := by rw [lambdaEntropy_def]
        _ = (((1 : ℝ) / m) ^ m) ^ ((m : ℝ)⁻¹) := by rw [heq]
        _ = (((m : ℝ)⁻¹) ^ (m : ℝ)) ^ ((m : ℝ)⁻¹) := by
              rw [one_div, Real.rpow_natCast]
        _ = (m : ℝ)⁻¹ := by
              rw [← Real.rpow_mul (inv_nonneg.mpr hm_pos.le), mul_inv_cancel₀ hm_pos.ne',
                Real.rpow_one]
    have hall := hgm_iff.mp hroot
    intro i
    have hconst : ∀ j : ι, empiricalProb f n j = (m : ℝ)⁻¹ := by
      intro j
      have hj : ∑ k : ι, (m : ℝ)⁻¹ * empiricalProb f n k =
          ∑ k : ι, (m : ℝ)⁻¹ * empiricalProb f n j := by
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [hall k (Finset.mem_univ k) j (Finset.mem_univ j)]
      rw [hrhs, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, ← mul_assoc,
        mul_inv_cancel₀ hm_pos.ne', one_mul] at hj
      exact hj.symm
    have hi := hconst i
    simp only [empiricalProb_apply] at hi
    rw [div_eq_iff hn.ne', inv_mul_eq_div] at hi
    exact hi
  · intro hunif
    rw [lambdaEntropy_def]
    have hp : ∀ i : ι, empiricalProb f n i = (1 : ℝ) / m := by
      intro i
      rw [empiricalProb_apply, hunif i, div_div, mul_comm, ← div_div, div_self hn.ne']
    simp only [hp, Finset.prod_const, Finset.card_univ, m]

end

end Papers.arxiv_2502_13978
