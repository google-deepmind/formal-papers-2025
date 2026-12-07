module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohamed Mouzaia, Bakir Farhi, "A polynomial
   approach to Carlitz's $q$-Bernoulli numbers", arXiv:2507.20384v1,
   https://arxiv.org/abs/2507.20384v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.BernoulliPolynomial.QGenocchi
public import PaperLib.RingTheory.HabiroRing.QAnalogue
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.NumberTheory.Bernoulli
public import Mathlib.NumberTheory.BernoulliPolynomials
public import Mathlib.NumberTheory.ZetaValues
public import Mathlib.Topology.Basic

import PaperLib.Analysis.QCalculus.Basic
import PaperLib.NumberTheory.BernoulliPolynomial.EulerPolynomial
import PaperLib.NumberTheory.BernoulliPolynomial.GeneratingKernel
import Mathlib.Algebra.Group.ForwardDiff
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Carlitz $q$-Bernoulli Polynomials, Power Sums, Derivatives, and $q \to 1$ Limits

This module formalizes Carlitz's $q$-polynomial sequences $(\eta_{n,q}(X))_{n \in \mathbb{N}_0}$
and $(\beta_{n,q}(X))_{n \in \mathbb{N}_0}$, the associated Carlitz $q$-Bernoulli numbers
$\eta_{n,q}$ and $\beta_{n,q}$, their binomial expansions in terms of $[X]_q$ and $q^X$, explicit
low-order evaluations, the $q$-power sum identity, the differentiation formula for $\eta_{n,q}$,
and the limits $\lim_{q \to 1} \beta_{n,q} = B_n$ and $\lim_{q \to 1} \beta_{n,q}(X) = B_n(X)$
under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2507_20384.etaQ`, `Papers.arxiv_2507_20384.betaQ`,
  `Papers.arxiv_2507_20384.etaQNum`, `Papers.arxiv_2507_20384.betaQNum`:
  Carlitz's $q$-polynomial functions $\eta_{n,q}(x)$, $\beta_{n,q}(x)$ and Carlitz $q$-Bernoulli
  numbers $\eta_{n,q}$, $\beta_{n,q}$.
- `Papers.arxiv_2507_20384.etaQ_eq_sum`, `Papers.arxiv_2507_20384.betaQ_eq_sum`:
  binomial shift expansions in terms of $q^{kx} [x]_q^{n-k}$.
- `Papers.arxiv_2507_20384.betaQNum_zero`, `Papers.arxiv_2507_20384.betaQNum_one`,
  `Papers.arxiv_2507_20384.betaQNum_two`, `Papers.arxiv_2507_20384.betaQNum_three`:
  explicit formulas for $\beta_{0,q}, \beta_{1,q}, \beta_{2,q}, \beta_{3,q}$.
- `Papers.arxiv_2507_20384.sum_qPow_mul_qInt_pow`:
  evaluation of $\sum_{k=0}^{N-1} q^k [k]_q^{n-1}$ via $\eta_{n,q}(N) - \eta_{n,q}$.
- `Papers.arxiv_2507_20384.hasDerivAt_etaQ`, `Papers.arxiv_2507_20384.deriv_etaQ`:
  derivative of $\eta_{n,q}(x)$ in terms of $\beta_{n-1,q}(x)$.
- `Papers.arxiv_2507_20384.tendsto_betaQNum_one`, `Papers.arxiv_2507_20384.tendsto_betaQ_one`:
  convergence as $q \to 1$ ($q \ne 1$) to classical Bernoulli numbers and polynomials.

## Source correspondence

From `A-new-apprach-Carlitz-q-Bernoulli.tex`:
- Section 1, Eqs. (1.3) and (1.4):
  `etaQ`, `betaQ`, `etaQNum`, `betaQNum`, `etaQ_def`, `betaQ_def`, `etaQNum_def`, `betaQNum_def`,
  `etaQNum_eq_sum`, `betaQNum_eq_sum`.
- Section 1, Eqs. (1.5) and (1.6): `etaQ_eq_sum`, `betaQ_eq_sum`.
- Section 1, Eq. (1.7): `betaQNum_zero`, `betaQNum_one`, `betaQNum_two`, `betaQNum_three`.
- Section 2, Proposition 2.5: `sum_qPow_mul_qInt_pow`, `sum_qPow_mul_qInt_pow_pos`.
- Section 2, Proposition 2.6: `hasDerivAt_etaQ`, `deriv_etaQ`.
- Section 1, Carlitz $q \to 1$ limits: `tendsto_betaQNum_one`, `tendsto_betaQ_one`.
-/

public section

namespace Papers.arxiv_2507_20384

section Definitions

/-- Carlitz's first $q$-polynomial sequence
$\eta_{n,q}(x) = (q - 1)^{-n} \sum_{k=0}^n (-1)^{n-k} \binom{n}{k} \frac{k}{[k]_q} q^{k x}$,
with the convention $\frac{k}{[k]_q} = 1$ at $k = 0$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def etaQ (q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (q - 1)⁻¹ ^ n *
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) *
        (if k = 0 then 1 else (k : ℝ) / QAnalogue.qInt q k) * q ^ ((k : ℝ) * x)

/-- Carlitz's second $q$-polynomial sequence (Carlitz $q$-Bernoulli polynomials)
$\beta_{n,q}(x) = (q - 1)^{-n} \sum_{k=0}^n (-1)^{n-k} \binom{n}{k} \frac{k+1}{[k+1]_q} q^{k x}$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def betaQ (q : ℝ) (n : ℕ) (x : ℝ) : ℝ :=
  (q - 1)⁻¹ ^ n *
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * ((k + 1 : ℝ) / QAnalogue.qInt q (k + 1)) *
        q ^ ((k : ℝ) * x)

/-- The Carlitz $q$-number $\eta_{n,q} := \eta_{n,q}(0)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def etaQNum (q : ℝ) (n : ℕ) : ℝ := etaQ q n 0

/-- The Carlitz $q$-Bernoulli number $\beta_{n,q} := \beta_{n,q}(0)$. -/
@[expose, nolint defsWithUnderscore]
noncomputable def betaQNum (q : ℝ) (n : ℕ) : ℝ := betaQ q n 0

/-- Unfolding formula for `etaQ`. -/
theorem etaQ_def (q : ℝ) (n : ℕ) (x : ℝ) :
    etaQ q n x =
      (q - 1)⁻¹ ^ n *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) *
            (if k = 0 then 1 else (k : ℝ) / QAnalogue.qInt q k) * q ^ ((k : ℝ) * x) :=
  rfl

/-- Unfolding formula for `betaQ`. -/
theorem betaQ_def (q : ℝ) (n : ℕ) (x : ℝ) :
    betaQ q n x =
      (q - 1)⁻¹ ^ n *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * ((k + 1 : ℝ) / QAnalogue.qInt q (k + 1)) *
            q ^ ((k : ℝ) * x) :=
  rfl

/-- Unfolding formula for `etaQNum` as evaluation at $0$. -/
theorem etaQNum_def (q : ℝ) (n : ℕ) : etaQNum q n = etaQ q n 0 := rfl

/-- Unfolding formula for `betaQNum` as evaluation at $0$. -/
theorem betaQNum_def (q : ℝ) (n : ℕ) : betaQNum q n = betaQ q n 0 := rfl

/-- Explicit sum representation for `etaQNum`. -/
theorem etaQNum_eq_sum (q : ℝ) (n : ℕ) :
    etaQNum q n =
      (q - 1)⁻¹ ^ n *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) *
            (if k = 0 then 1 else (k : ℝ) / QAnalogue.qInt q k) := by
  rw [etaQNum_def, etaQ_def]
  simp [Real.rpow_zero]

/-- Explicit sum representation for `betaQNum`. -/
theorem betaQNum_eq_sum (q : ℝ) (n : ℕ) :
    betaQNum q n =
      (q - 1)⁻¹ ^ n *
        ∑ k ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * ((k + 1 : ℝ) / QAnalogue.qInt q (k + 1)) := by
  rw [betaQNum_def, betaQ_def]
  simp [Real.rpow_zero]

end Definitions

section BinomialExpansions

private lemma qPoly_eq_sum {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (a : ℕ → ℝ) (n : ℕ) (x : ℝ) :
    (q - 1)⁻¹ ^ n *
        ∑ j ∈ Finset.range (n + 1),
          (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) * a j * q ^ ((j : ℝ) * x) =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) *
          ((q - 1)⁻¹ ^ k *
            ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * a j) *
          q ^ ((k : ℝ) * x) * (Real.qBracket q x) ^ (n - k) := by
  have hqb : Real.qBracket q x = (q ^ x - 1) * (q - 1)⁻¹ := by
    rw [Real.qBracket_def, ite_eq_right hq1]
    have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
    field_simp
    ring
  have hrpow : ∀ k : ℕ, q ^ ((k : ℝ) * x) = (q ^ x) ^ k := fun k ↦ by
    rw [mul_comm (k : ℝ) x, Real.rpow_mul hq.le, Real.rpow_natCast]
  rw [hqb]
  have hrhs :
      ∑ k ∈ Finset.range (n + 1),
          (n.choose k : ℝ) *
            ((q - 1)⁻¹ ^ k *
              ∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * a j) *
            q ^ ((k : ℝ) * x) * ((q ^ x - 1) * (q - 1)⁻¹) ^ (n - k) =
        (q - 1)⁻¹ ^ n *
          ∑ k ∈ Finset.range (n + 1),
            ∑ j ∈ Finset.range (k + 1),
              (n.choose k : ℝ) * (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * a j * (q ^ x) ^ k *
                (q ^ x - 1) ^ (n - k) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    rw [mul_pow, hrpow k]
    simp_rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hpow : (q - 1)⁻¹ ^ k * (q - 1)⁻¹ ^ (n - k) = (q - 1)⁻¹ ^ n := by
      rw [← pow_add, Nat.add_sub_of_le hkn]
    calc
      (n.choose k : ℝ) * ((q - 1)⁻¹ ^ k * ((-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * a j)) *
          (q ^ x) ^ k * ((q ^ x - 1) ^ (n - k) * (q - 1)⁻¹ ^ (n - k))
        = ((q - 1)⁻¹ ^ k * (q - 1)⁻¹ ^ (n - k)) *
            ((n.choose k : ℝ) * (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * a j * (q ^ x) ^ k *
              (q ^ x - 1) ^ (n - k)) := by ring
      _ = (q - 1)⁻¹ ^ n *
            ((n.choose k : ℝ) * (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * a j * (q ^ x) ^ k *
              (q ^ x - 1) ^ (n - k)) := by rw [hpow]
  rw [hrhs]
  congr 1
  let F : ℕ → ℕ → ℝ := fun k j ↦
    (n.choose k : ℝ) * (-1 : ℝ) ^ (k - j) * (k.choose j : ℝ) * a j * (q ^ x) ^ k *
      (q ^ x - 1) ^ (n - k)
  have hfilter :
      ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (k + 1), F k j =
        ∑ k ∈ Finset.range (n + 1), ∑ j ∈ Finset.range (n + 1), if j ≤ k then F k j else 0 := by
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hkn : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hsub : Finset.range (k + 1) = (Finset.range (n + 1)).filter (· ≤ k) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_filter]
      omega
    rw [hsub, Finset.sum_filter]
  rw [hfilter, Finset.sum_comm]
  symm
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  have hjn : j ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  have hadd : n + 1 = j + (n - j + 1) := by omega
  rw [hadd, Finset.sum_range_add]
  have hlow : ∑ k ∈ Finset.range j, (if j ≤ k then F k j else 0) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by
      have hlt : k < j := Finset.mem_range.mp hk
      rw [ite_eq_right (Nat.not_le.mpr hlt)]
  rw [hlow, zero_add]
  have hhigh :
      ∑ m ∈ Finset.range (n - j + 1), (if j ≤ j + m then F (j + m) j else 0) =
        ∑ m ∈ Finset.range (n - j + 1),
          ((n.choose j : ℝ) * a j * (q ^ x) ^ j) *
            (((n - j).choose m : ℝ) * (-(q ^ x)) ^ m * (q ^ x - 1) ^ ((n - j) - m)) := by
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [ite_eq_left (Nat.le_add_right j m)]
    dsimp only [F]
    have hch : (n.choose (j + m) : ℝ) * ((j + m).choose j : ℝ) =
        (n.choose j : ℝ) * ((n - j).choose m : ℝ) := by
      have hnat := Nat.choose_mul (n := n) (k := j + m) (s := j) (Nat.le_add_right j m)
      rw [Nat.add_sub_cancel_left] at hnat
      exact_mod_cast hnat
    have hsub1 : j + m - j = m := Nat.add_sub_cancel_left j m
    have hsub2 : n - (j + m) = (n - j) - m := by omega
    rw [hsub1, hsub2, pow_add (q ^ x) j m, neg_pow (q ^ x) m]
    calc
      (n.choose (j + m) : ℝ) * (-1 : ℝ) ^ m * ((j + m).choose j : ℝ) * a j *
          ((q ^ x) ^ j * (q ^ x) ^ m) * (q ^ x - 1) ^ ((n - j) - m)
        = ((n.choose (j + m) : ℝ) * ((j + m).choose j : ℝ)) * a j * (q ^ x) ^ j *
            ((-1 : ℝ) ^ m * (q ^ x) ^ m * (q ^ x - 1) ^ ((n - j) - m)) := by ring
      _ = ((n.choose j : ℝ) * a j * (q ^ x) ^ j) *
            (((n - j).choose m : ℝ) * ((-1 : ℝ) ^ m * (q ^ x) ^ m) *
              (q ^ x - 1) ^ ((n - j) - m)) := by rw [hch]; ring
  rw [hhigh, ← Finset.mul_sum]
  have hbinom :
      ∑ m ∈ Finset.range (n - j + 1),
          ((n - j).choose m : ℝ) * (-(q ^ x)) ^ m * (q ^ x - 1) ^ ((n - j) - m) =
        (-1 : ℝ) ^ (n - j) := by
    have hp := add_pow (-(q ^ x)) (q ^ x - 1) (n - j)
    rw [show -(q ^ x) + (q ^ x - 1) = (-1 : ℝ) by ring] at hp
    rw [hp]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  rw [hbinom, hrpow j]
  ring

/-- Binomial shift expansion of $\eta_{n,q}(x)$ in terms of $\eta_{k,q}$ and $[x]_q^{n-k}$. -/
theorem etaQ_eq_sum {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (n : ℕ) (x : ℝ) :
    etaQ q n x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * etaQNum q k * q ^ ((k : ℝ) * x) * (Real.qBracket q x) ^ (n - k) := by
  rw [etaQ_def]
  simp_rw [etaQNum_eq_sum]
  exact qPoly_eq_sum hq hq1 (fun k ↦ if k = 0 then 1 else (k : ℝ) / QAnalogue.qInt q k) n x

/-- Binomial shift expansion of $\beta_{n,q}(x)$ in terms of $\beta_{k,q}$ and $[x]_q^{n-k}$. -/
theorem betaQ_eq_sum {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) (n : ℕ) (x : ℝ) :
    betaQ q n x =
      ∑ k ∈ Finset.range (n + 1),
        (n.choose k : ℝ) * betaQNum q k * q ^ ((k : ℝ) * x) * (Real.qBracket q x) ^ (n - k) := by
  rw [betaQ_def]
  simp_rw [betaQNum_eq_sum]
  exact qPoly_eq_sum hq hq1 (fun k ↦ (k + 1 : ℝ) / QAnalogue.qInt q (k + 1)) n x

end BinomialExpansions

section ExplicitValues

private lemma qInt_two_real (q : ℝ) : QAnalogue.qInt q 2 = 1 + q := by
  rw [QAnalogue.qInt_succ', QAnalogue.qInt_one_right, mul_one]

private lemma qInt_three_real (q : ℝ) : QAnalogue.qInt q 3 = 1 + q + q ^ 2 := by
  rw [QAnalogue.qInt_succ, qInt_two_real]

private lemma qInt_four_real (q : ℝ) : QAnalogue.qInt q 4 = 1 + q + q ^ 2 + q ^ 3 := by
  rw [QAnalogue.qInt_succ, qInt_three_real]

/-- Zeroth Carlitz $q$-Bernoulli number $\beta_{0,q} = 1$. -/
@[simp, grind =]
theorem betaQNum_zero (q : ℝ) : betaQNum q 0 = 1 := by
  rw [betaQNum_eq_sum]
  simp

/-- First Carlitz $q$-Bernoulli number $\beta_{1,q} = -1 / [2]_q$. -/
theorem betaQNum_one {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    betaQNum q 1 = -(1 / QAnalogue.qInt q 2) := by
  have h2 : QAnalogue.qInt q 2 ≠ 0 := (QCalculus.qInt_pos hq.le (by positivity)).ne'
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [betaQNum_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_one, Nat.sub_zero,
    Nat.sub_self, pow_zero, Nat.choose_zero_right, Nat.choose_self, Nat.cast_zero, Nat.cast_one,
    QAnalogue.qInt_one_right]
  rw [qInt_two_real] at h2 ⊢
  field_simp
  ring

/-- Second Carlitz $q$-Bernoulli number $\beta_{2,q} = q / ([2]_q [3]_q)$. -/
theorem betaQNum_two {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    betaQNum q 2 = q / (QAnalogue.qInt q 2 * QAnalogue.qInt q 3) := by
  have h2 : QAnalogue.qInt q 2 ≠ 0 := (QCalculus.qInt_pos hq.le (by positivity)).ne'
  have h3 : QAnalogue.qInt q 3 ≠ 0 := (QCalculus.qInt_pos hq.le (by positivity)).ne'
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [betaQNum_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, QAnalogue.qInt_one_right]
  norm_num [Nat.choose]
  rw [qInt_two_real] at h2
  rw [qInt_three_real] at h3
  rw [qInt_two_real, qInt_three_real]
  field_simp
  ring

/-- Third Carlitz $q$-Bernoulli number $\beta_{3,q} = -q (q - 1) / ([3]_q [4]_q)$. -/
theorem betaQNum_three {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) :
    betaQNum q 3 = -(q * (q - 1) / (QAnalogue.qInt q 3 * QAnalogue.qInt q 4)) := by
  have h2 : QAnalogue.qInt q 2 ≠ 0 := (QCalculus.qInt_pos hq.le (by positivity)).ne'
  have h3 : QAnalogue.qInt q 3 ≠ 0 := (QCalculus.qInt_pos hq.le (by positivity)).ne'
  have h4 : QAnalogue.qInt q 4 ≠ 0 := (QCalculus.qInt_pos hq.le (by positivity)).ne'
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [betaQNum_eq_sum]
  simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, QAnalogue.qInt_one_right]
  norm_num [Nat.choose]
  rw [qInt_two_real] at h2
  rw [qInt_three_real] at h3
  rw [qInt_four_real] at h4
  rw [qInt_two_real, qInt_three_real, qInt_four_real]
  field_simp
  ring

end ExplicitValues

section PowerSumAndDeriv

/-- Evaluation of the $q$-power sum $\sum_{k=0}^{N-1} q^k [k]_q^{n-1}$ in terms of $\eta_{n,q}$. -/
theorem sum_qPow_mul_qInt_pow {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {n : ℕ} (hn : 0 < n) (N : ℕ) :
    ∑ k ∈ Finset.range N, q ^ k * (QAnalogue.qInt q k) ^ (n - 1) =
      (etaQ q n (N : ℝ) - etaQNum q n) / (n : ℝ) := by
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hqInt : ∀ k : ℕ, QAnalogue.qInt q k = (q ^ k - 1) * (q - 1)⁻¹ := fun k ↦ by
    rw [QCalculus.qInt_eq_one_sub_pow_div hq1]
    have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr hq1.symm
    field_simp
    ring
  have hbin : ∀ k : ℕ,
      (QAnalogue.qInt q k) ^ (n - 1) =
        (q - 1)⁻¹ ^ (n - 1) *
          ∑ i ∈ Finset.range n,
            (-1 : ℝ) ^ (n - 1 - i) * ((n - 1).choose i : ℝ) * (q ^ k) ^ i := fun k ↦ by
    rw [hqInt k, mul_pow, mul_comm ((q ^ k - 1) ^ (n - 1))]
    congr 1
    have hp := add_pow (q ^ k) (-1 : ℝ) (n - 1)
    rw [show q ^ k + (-1 : ℝ) = q ^ k - 1 by ring, Nat.sub_add_cancel hn] at hp
    rw [hp]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hstep1 :
      ∑ k ∈ Finset.range N, q ^ k * (QAnalogue.qInt q k) ^ (n - 1) =
        (q - 1)⁻¹ ^ (n - 1) *
          ∑ i ∈ Finset.range n,
            (-1 : ℝ) ^ (n - 1 - i) * ((n - 1).choose i : ℝ) *
              ∑ k ∈ Finset.range N, (q ^ (i + 1)) ^ k := by
    calc
      ∑ k ∈ Finset.range N, q ^ k * (QAnalogue.qInt q k) ^ (n - 1)
        = ∑ k ∈ Finset.range N,
            (q - 1)⁻¹ ^ (n - 1) *
              ∑ i ∈ Finset.range n,
                (-1 : ℝ) ^ (n - 1 - i) * ((n - 1).choose i : ℝ) * (q ^ (i + 1)) ^ k := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [hbin k, mul_left_comm, Finset.mul_sum]
            congr 1
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← pow_mul, pow_succ q i, mul_pow, pow_mul]
            ring
      _ = (q - 1)⁻¹ ^ (n - 1) *
            ∑ k ∈ Finset.range N,
              ∑ i ∈ Finset.range n,
                (-1 : ℝ) ^ (n - 1 - i) * ((n - 1).choose i : ℝ) * (q ^ (i + 1)) ^ k := by
            rw [← Finset.mul_sum]
      _ = (q - 1)⁻¹ ^ (n - 1) *
            ∑ i ∈ Finset.range n,
              (-1 : ℝ) ^ (n - 1 - i) * ((n - 1).choose i : ℝ) *
                ∑ k ∈ Finset.range N, (q ^ (i + 1)) ^ k := by
            congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [← Finset.mul_sum]
  have hgeom : ∀ i : ℕ,
      ∑ k ∈ Finset.range N, (q ^ (i + 1)) ^ k =
        (q ^ (((i + 1 : ℕ) : ℝ) * (N : ℝ)) - 1) / (QAnalogue.qInt q (i + 1) * (q - 1)) := by
    intro i
    have hqi : QAnalogue.qInt q (i + 1) ≠ 0 := (QCalculus.qInt_pos hq.le (Nat.succ_pos i)).ne'
    have hm := geom_sum_mul (q ^ (i + 1)) N
    rw [← QAnalogue.qInt_mul_sub_one q (i + 1)] at hm
    have hmul_den : QAnalogue.qInt q (i + 1) * (q - 1) ≠ 0 := mul_ne_zero hqi hq1'
    refine eq_div_of_mul_eq hmul_den ?_
    rw [hm, ← pow_mul, ← Real.rpow_natCast q ((i + 1) * N), Nat.cast_mul]
  rw [hstep1]
  simp_rw [hgeom]
  have hreindex :
      (q - 1)⁻¹ ^ (n - 1) *
          ∑ i ∈ Finset.range n,
            (-1 : ℝ) ^ (n - 1 - i) * ((n - 1).choose i : ℝ) *
              ((q ^ (((i + 1 : ℕ) : ℝ) * (N : ℝ)) - 1) /
                (QAnalogue.qInt q (i + 1) * (q - 1))) =
        ((q - 1)⁻¹ ^ n *
          ∑ j ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (n - j) * (n.choose j : ℝ) *
              (if j = 0 then 1 else (j : ℝ) / QAnalogue.qInt q j) *
              (q ^ ((j : ℝ) * (N : ℝ)) - 1)) / (n : ℝ) := by
    have hpow_n : (q - 1)⁻¹ ^ n = (q - 1)⁻¹ ^ (n - 1) * (q - 1)⁻¹ := by
      conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ]
    rw [hpow_n, mul_div_assoc, mul_assoc ((q - 1)⁻¹ ^ (n - 1))]
    congr 1
    rw [Finset.sum_range_succ' _ n]
    simp only [Nat.cast_zero, zero_mul, Real.rpow_zero, sub_self, mul_zero, add_zero]
    rw [← mul_div_assoc, Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hsub : n - (i + 1) = n - 1 - i := by omega
    have hch : (n : ℝ) * ((n - 1).choose i : ℝ) = (n.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) := by
      have hnat := Nat.add_one_mul_choose_eq (n - 1) i
      rw [Nat.sub_add_cancel hn] at hnat
      exact_mod_cast hnat
    have hqi : QAnalogue.qInt q (i + 1) ≠ 0 := (QCalculus.qInt_pos hq.le (Nat.succ_pos i)).ne'
    rw [hsub, ite_eq_right (Nat.succ_ne_zero i)]
    have hch' : ((n - 1).choose i : ℝ) =
        (n.choose (i + 1) : ℝ) * ((i + 1 : ℕ) : ℝ) / (n : ℝ) := by
      rw [← hch]
      field_simp
    rw [hch']
    push_cast
    field_simp [hq1', hn0, hqi]
  rw [hreindex, etaQ_def, etaQNum_eq_sum]
  congr 1
  simp_rw [mul_sub, mul_one, Finset.sum_sub_distrib, mul_sub]

/-- Positive-$N$ specialization of the $q$-power sum identity. -/
theorem sum_qPow_mul_qInt_pow_pos {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {n N : ℕ} (hn : 0 < n)
    (hN : 0 < N) :
    ∑ k ∈ Finset.range N, q ^ k * (QAnalogue.qInt q k) ^ (n - 1) =
      (etaQ q n (N : ℝ) - etaQNum q n) / (n : ℝ) := by
  obtain ⟨M, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hN.ne'
  exact sum_qPow_mul_qInt_pow hq hq1 hn (M + 1)

/-- Derivative of $\eta_{n,q}$ at $x \in \mathbb{R}$ for $n > 0$. -/
theorem hasDerivAt_etaQ {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    HasDerivAt (etaQ q n)
      ((n : ℝ) * (Real.log q / (q - 1)) * q ^ x * betaQ q (n - 1) x) x := by
  have hterm : ∀ k ∈ Finset.range (n + 1),
      HasDerivAt
        (fun y : ℝ ↦
          (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) *
            (if k = 0 then 1 else (k : ℝ) / QAnalogue.qInt q k) * q ^ ((k : ℝ) * y))
        ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) *
          (if k = 0 then 1 else (k : ℝ) / QAnalogue.qInt q k) *
          (Real.log q * (k : ℝ) * q ^ ((k : ℝ) * x))) x := by
    intro k _
    have hlin : HasDerivAt (fun y : ℝ ↦ (k : ℝ) * y) (k : ℝ) x := by
      convert (hasDerivAt_id x).const_mul (k : ℝ) using 1 <;> simp
    convert (hlin.const_rpow hq).const_mul
      ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) *
        (if k = 0 then 1 else (k : ℝ) / QAnalogue.qInt q k)) using 1
  have hsum :
      HasDerivAt (etaQ q n)
        ((q - 1)⁻¹ ^ n *
          ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) *
              (if k = 0 then 1 else (k : ℝ) / QAnalogue.qInt q k) *
              (Real.log q * (k : ℝ) * q ^ ((k : ℝ) * x))) x := by
    have hs := (HasDerivAt.fun_sum hterm).const_mul ((q - 1)⁻¹ ^ n)
    convert hs using 1
    exact funext fun y ↦ etaQ_def q n y
  refine hsum.congr_deriv ?_
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  rw [Finset.sum_range_succ' _ n]
  simp only [Nat.cast_zero, mul_zero, zero_mul, add_zero]
  rw [betaQ_def, Nat.sub_add_cancel hn]
  have hsum_eq :
      ∑ k ∈ Finset.range n,
          (-1 : ℝ) ^ (n - (k + 1)) * (n.choose (k + 1) : ℝ) *
            (if k + 1 = 0 then 1 else ((k + 1 : ℕ) : ℝ) / QAnalogue.qInt q (k + 1)) *
            (Real.log q * ((k + 1 : ℕ) : ℝ) * q ^ (((k + 1 : ℕ) : ℝ) * x)) =
        ((n : ℝ) * Real.log q * q ^ x) *
          ∑ k ∈ Finset.range n,
            (-1 : ℝ) ^ (n - 1 - k) * ((n - 1).choose k : ℝ) *
              ((k + 1 : ℝ) / QAnalogue.qInt q (k + 1)) * q ^ ((k : ℝ) * x) := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hsub : n - (k + 1) = n - 1 - k := by omega
    have hch : (n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ) = (n : ℝ) * ((n - 1).choose k : ℝ) := by
      have hnat := Nat.add_one_mul_choose_eq (n - 1) k
      rw [Nat.sub_add_cancel hn] at hnat
      exact_mod_cast hnat.symm
    have hrpow : q ^ (((k + 1 : ℕ) : ℝ) * x) = q ^ x * q ^ ((k : ℝ) * x) := by
      rw [Nat.cast_succ, add_mul, one_mul, Real.rpow_add hq, mul_comm (q ^ ((k : ℝ) * x))]
    rw [hsub, ite_eq_right (Nat.succ_ne_zero k), hrpow]
    calc
      (-1 : ℝ) ^ (n - 1 - k) * (n.choose (k + 1) : ℝ) *
          (((k + 1 : ℕ) : ℝ) / QAnalogue.qInt q (k + 1)) *
          (Real.log q * ((k + 1 : ℕ) : ℝ) * (q ^ x * q ^ ((k : ℝ) * x)))
        = (-1 : ℝ) ^ (n - 1 - k) * ((n.choose (k + 1) : ℝ) * ((k + 1 : ℕ) : ℝ)) *
            (((k + 1 : ℕ) : ℝ) / QAnalogue.qInt q (k + 1)) * Real.log q *
            (q ^ x * q ^ ((k : ℝ) * x)) := by ring
      _ = (n : ℝ) * Real.log q * q ^ x *
            ((-1 : ℝ) ^ (n - 1 - k) * ((n - 1).choose k : ℝ) *
              ((k + 1 : ℝ) / QAnalogue.qInt q (k + 1)) * q ^ ((k : ℝ) * x)) := by
          rw [hch]; push_cast; ring
  have hpow_n : (q - 1) ^ n = (q - 1) * (q - 1) ^ (n - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hn, pow_succ']
  rw [hsum_eq, inv_pow, inv_pow]
  field_simp [hq1']
  rw [hpow_n]
  simp only [mul_comm x]
  ring

/-- `deriv` form of the differentiation formula for $\eta_{n,q}$ when $n > 0$. -/
theorem deriv_etaQ {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1) {n : ℕ} (hn : 0 < n) (x : ℝ) :
    deriv (etaQ q n) x = (n : ℝ) * (Real.log q / (q - 1)) * q ^ x * betaQ q (n - 1) x :=
  (hasDerivAt_etaQ hq hq1 hn x).deriv

end PowerSumAndDeriv

section Limits

private lemma fwdDiff_iter_add_one_pow_zero (n m : ℕ) :
    (fwdDiff (1 : ℝ))^[n] (fun x : ℝ ↦ (x + 1) ^ m) 0 =
      ∑ k ∈ Finset.range (n + 1),
        (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ m := by
  rw [fwdDiff_iter_eq_sum_shift]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [zsmul_eq_mul]
  push_cast
  simp only [nsmul_eq_mul, mul_one, zero_add]

private lemma abs_fwdDiff_iter_add_one_pow_zero_le (n m : ℕ) :
    |(fwdDiff (1 : ℝ))^[n] (fun x : ℝ ↦ (x + 1) ^ m) 0| ≤ 2 ^ n * ((n + 1 : ℕ) : ℝ) ^ m := by
  rw [fwdDiff_iter_add_one_pow_zero]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    ∑ k ∈ Finset.range (n + 1),
        |(-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ m|
      = ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((k + 1 : ℕ) : ℝ) ^ m := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg (Nat.cast_nonneg _) _)]
    _ ≤ ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * ((n + 1 : ℕ) : ℝ) ^ m := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkn : k + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact pow_le_pow_left₀ (Nat.cast_nonneg _) (Nat.cast_le.mpr hkn) m
    _ = (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) * ((n + 1 : ℕ) : ℝ) ^ m := by
          rw [← Finset.sum_mul]
    _ = 2 ^ n * ((n + 1 : ℕ) : ℝ) ^ m := by
          have hch : (∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ)) = (2 : ℝ) ^ n := by
            exact_mod_cast Nat.sum_range_choose n
          rw [hch]

private lemma fwdDiff_iter_add_one_pow_eq_zero_of_lt {n m : ℕ} (hm : m < n) :
    (fwdDiff (1 : ℝ))^[n] (fun x : ℝ ↦ (x + 1) ^ m) 0 = 0 := by
  rw [fwdDiff_iter_comp_add (1 : ℝ) (fun r : ℝ ↦ r ^ m) 1 n 0,
    fwdDiff_iter_pow_eq_zero_of_lt hm]
  rfl

private lemma fwdDiff_iter_add_one_pow_self (n : ℕ) :
    (fwdDiff (1 : ℝ))^[n] (fun x : ℝ ↦ (x + 1) ^ n) 0 = (n.factorial : ℝ) := by
  rw [fwdDiff_iter_comp_add (1 : ℝ) (fun r : ℝ ↦ r ^ n) 1 n 0, fwdDiff_iter_eq_factorial]
  rfl

private lemma betaQNum_tail_bound {n : ℕ} {q : ℝ} (hq : 0 < q) (hq1 : q ≠ 1)
    (hlog : |Real.log q| * ((n + 1 : ℕ) : ℝ) < Real.pi) :
    let u := Real.log q
    let S := ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) *
        ((((k + 1 : ℕ) : ℝ) * u) / (Real.exp (((k + 1 : ℕ) : ℝ) * u) - 1))
    betaQNum q n = ((q - 1) / u) * (u / (q - 1)) ^ n * (S / u ^ n) ∧
      |S / u ^ n - (_root_.bernoulli n : ℝ)| ≤
        (8 * 2 ^ n * ((n + 1 : ℕ) : ℝ) ^ (n + 1) / (2 * Real.pi) ^ (n + 1)) * |u| := by
  intro u S
  have hu0 : u ≠ 0 := Real.log_ne_zero_of_pos_of_ne_one hq hq1
  have hq1' : q - 1 ≠ 0 := sub_ne_zero.mpr hq1
  have hfactor : ∀ k ∈ Finset.range (n + 1),
      ((k + 1 : ℝ) / QAnalogue.qInt q (k + 1)) =
        ((q - 1) / u) *
          ((((k + 1 : ℕ) : ℝ) * u) / (Real.exp (((k + 1 : ℕ) : ℝ) * u) - 1)) := by
    intro k _
    have hqi : QAnalogue.qInt q (k + 1) ≠ 0 := (QCalculus.qInt_pos hq.le (Nat.succ_pos k)).ne'
    have hexp : Real.exp (((k + 1 : ℕ) : ℝ) * u) = q ^ (k + 1) := by
      rw [Real.exp_nat_mul, Real.exp_log hq]
    have hexp_ne : Real.exp (((k + 1 : ℕ) : ℝ) * u) - 1 ≠ 0 := by
      rw [hexp, ← QAnalogue.qInt_mul_sub_one q (k + 1)]
      exact mul_ne_zero hqi hq1'
    have hqInt_eq : QAnalogue.qInt q (k + 1) = (q ^ (k + 1) - 1) / (q - 1) := by
      rw [QCalculus.qInt_eq_one_sub_pow_div hq1]
      have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr hq1.symm
      field_simp
      ring
    rw [hqInt_eq, ← hexp]
    have hk1 : ((k + 1 : ℕ) : ℝ) = (k + 1 : ℝ) := by push_cast; rfl
    rw [hk1]
    field_simp [hu0, hq1', hexp_ne]
  have hbeta : betaQNum q n = ((q - 1) / u) * (u / (q - 1)) ^ n * (S / u ^ n) := by
    rw [betaQNum_eq_sum]
    have hsum_eq :
        ∑ k ∈ Finset.range (n + 1),
            (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) * ((k + 1 : ℝ) / QAnalogue.qInt q (k + 1)) =
          ((q - 1) / u) * S := by
      dsimp only [S]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk ↦ ?_
      rw [hfactor k hk]
      ring
    rw [hsum_eq]
    have hun : u ^ n ≠ 0 := pow_ne_zero n hu0
    rw [div_pow, inv_pow]
    field_simp [hq1', hu0, hun]
  refine ⟨hbeta, ?_⟩
  have hhasSum_k : ∀ k ∈ Finset.range (n + 1),
      HasSum
        (fun m : ℕ ↦ (_root_.bernoulli m : ℝ) / (m.factorial : ℝ) * (((k + 1 : ℕ) : ℝ) * u) ^ m)
        ((((k + 1 : ℕ) : ℝ) * u) / (Real.exp (((k + 1 : ℕ) : ℝ) * u) - 1)) := by
    intro k hk
    have hkn : k + 1 ≤ n + 1 := Nat.succ_le_succ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    let r : ℝ := ((k + 1 : ℕ) : ℝ) * u
    let z : ℂ := (r : ℂ)
    have hz_norm : ‖z‖ < 2 * Real.pi := by
      rw [Complex.norm_real, Real.norm_eq_abs]
      have habs : |r| ≤ |u| * ((n + 1 : ℕ) : ℝ) := by
        dsimp only [r]
        rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _), mul_comm]
        exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hkn) (abs_nonneg u)
      linarith [Real.pi_pos]
    have hz_ne : z ≠ 0 := by
      dsimp only [z, r]
      exact Complex.ofReal_ne_zero.mpr (mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.succ_ne_zero k)) hu0)
    have hs := Complex.hasSum_re (Bernoulli.hasSum_aeval_bernoulli_mul_pow_div_factorial 0 hz_norm)
    have hre_ker : (Bernoulli.bernoulliGenKernel 0 z).re = r / (Real.exp r - 1) := by
      rw [Bernoulli.bernoulliGenKernel_of_ne_zero 0 hz_ne, zero_mul, Complex.exp_zero, mul_one]
      have hdiv : z / (Complex.exp z - 1) = ((r / (Real.exp r - 1) : ℝ) : ℂ) := by
        dsimp only [z]
        rw [← Complex.ofReal_exp]
        push_cast
        rfl
      rw [hdiv, Complex.ofReal_re]
    rw [hre_ker] at hs
    refine hs.congr_fun fun m ↦ ?_
    have hbern : Polynomial.aeval (0 : ℂ) (Polynomial.bernoulli m) =
        (((_root_.bernoulli m : ℚ) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_zero, ← ofReal_bernoulliFun_eq_aeval m 0, bernoulliFun_eval_zero]
    rw [hbern]
    have hterm : (((_root_.bernoulli m : ℚ) : ℝ) : ℂ) * z ^ m / (m.factorial : ℂ) =
        (((_root_.bernoulli m : ℝ) / (m.factorial : ℝ) * r ^ m : ℝ) : ℂ) := by
      dsimp only [z]
      push_cast
      ring
    rw [hterm, Complex.ofReal_re]
  let a : ℕ → ℝ := fun m ↦
    (_root_.bernoulli m : ℝ) / (m.factorial : ℝ) * u ^ m *
      (fwdDiff (1 : ℝ))^[n] (fun x : ℝ ↦ (x + 1) ^ m) 0
  have ha_sum : HasSum a S := by
    have hsum_f := hasSum_sum fun k hk ↦
      (hhasSum_k k hk).mul_left ((-1 : ℝ) ^ (n - k) * (n.choose k : ℝ))
    refine hsum_f.congr_fun fun m ↦ ?_
    dsimp only [a]
    rw [fwdDiff_iter_add_one_pow_zero, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [mul_pow]
    ring
  have ha_lt : ∀ m ∈ Finset.range n, a m = 0 := fun m hm ↦ by
    dsimp only [a]
    rw [fwdDiff_iter_add_one_pow_eq_zero_of_lt (Finset.mem_range.mp hm), mul_zero]
  have ha_eq : a n = (_root_.bernoulli n : ℝ) * u ^ n := by
    dsimp only [a]
    rw [fwdDiff_iter_add_one_pow_self]
    have hfac : (n.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)
    field_simp [hfac]
  have hsplit := ha_sum.summable.sum_add_tsum_nat_add (n + 1)
  rw [ha_sum.tsum_eq, Finset.sum_range_succ, Finset.sum_eq_zero ha_lt, zero_add, ha_eq] at hsplit
  have hdiff : S / u ^ n - (_root_.bernoulli n : ℝ) = ∑' j : ℕ, a (j + (n + 1)) / u ^ n := by
    have hun : u ^ n ≠ 0 := pow_ne_zero n hu0
    have hts : (∑' j : ℕ, a (j + (n + 1))) / u ^ n = ∑' j : ℕ, a (j + (n + 1)) / u ^ n := by
      simp_rw [div_eq_mul_inv]
      exact tsum_mul_right.symm
    rw [← hts, ← hsplit]
    field_simp [hun]
    ring
  rw [hdiff]
  let M : ℝ := (4 * 2 ^ n * ((n + 1 : ℕ) : ℝ) ^ (n + 1) / (2 * Real.pi) ^ (n + 1)) * |u|
  have hM_nonneg : 0 ≤ M := by
    dsimp only [M]
    positivity
  have hterm_le : ∀ j : ℕ, |a (j + (n + 1)) / u ^ n| ≤ (M * (1 / 2 : ℝ) ^ j) := by
    intro j
    let m : ℕ := j + (n + 1)
    have hbern_le : |(_root_.bernoulli m : ℝ) / (m.factorial : ℝ)| ≤ 4 / (2 * Real.pi) ^ m := by
      rw [← bernoulliFun_eval_zero m]
      exact Bernoulli.abs_bernoulliFun_div_factorial_le_of_mem_Icc m ⟨le_rfl, zero_le_one⟩
    have hfwd_le : |(fwdDiff (1 : ℝ))^[n] (fun x : ℝ ↦ (x + 1) ^ m) 0| ≤
        2 ^ n * ((n + 1 : ℕ) : ℝ) ^ m := abs_fwdDiff_iter_add_one_pow_zero_le n m
    have hpow_u : |u ^ m / u ^ n| = |u| * |u| ^ j := by
      dsimp only [m]
      rw [abs_div, abs_pow, abs_pow, add_comm j (n + 1), pow_add, pow_add, pow_one]
      have hun_abs : |u| ^ n ≠ 0 := pow_ne_zero n (abs_ne_zero.mpr hu0)
      field_simp [hun_abs]
    have hr_le : |u| * ((n + 1 : ℕ) : ℝ) / (2 * Real.pi) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith
    have hr_pow_le : (|u| * ((n + 1 : ℕ) : ℝ) / (2 * Real.pi)) ^ j ≤ (1 / 2 : ℝ) ^ j :=
      pow_le_pow_left₀ (by positivity) hr_le j
    have ha_abs : |a m / u ^ n| =
        |(_root_.bernoulli m : ℝ) / (m.factorial : ℝ)| * |u ^ m / u ^ n| *
          |(fwdDiff (1 : ℝ))^[n] (fun x : ℝ ↦ (x + 1) ^ m) 0| := by
      dsimp only [a]
      rw [mul_div_right_comm, mul_div_assoc, abs_mul, abs_mul]
    rw [ha_abs, hpow_u]
    calc
      |(_root_.bernoulli m : ℝ) / (m.factorial : ℝ)| * (|u| * |u| ^ j) *
          |(fwdDiff (1 : ℝ))^[n] (fun x : ℝ ↦ (x + 1) ^ m) 0|
        ≤ (4 / (2 * Real.pi) ^ m) * (|u| * |u| ^ j) * (2 ^ n * ((n + 1 : ℕ) : ℝ) ^ m) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_right hbern_le (by positivity))
              hfwd_le (abs_nonneg _) (by positivity)
      _ = M * (|u| * ((n + 1 : ℕ) : ℝ) / (2 * Real.pi)) ^ j := by
            dsimp only [M, m]
            rw [div_pow, mul_pow, pow_add _ j (n + 1), pow_add _ j (n + 1)]
            ring
      _ ≤ M * (1 / 2 : ℝ) ^ j := mul_le_mul_of_nonneg_left hr_pow_le hM_nonneg
  have hgeom_half : Summable (fun j : ℕ ↦ M * (1 / 2 : ℝ) ^ j) :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left M
  have hnorm_sum : Summable (fun j : ℕ ↦ ‖a (j + (n + 1)) / u ^ n‖) :=
    Summable.of_nonneg_of_le (fun _ ↦ norm_nonneg _)
      (fun j ↦ by simpa only [Real.norm_eq_abs] using hterm_le j) hgeom_half
  calc
    |∑' j : ℕ, a (j + (n + 1)) / u ^ n|
      = ‖∑' j : ℕ, a (j + (n + 1)) / u ^ n‖ := (Real.norm_eq_abs _).symm
    _ ≤ ∑' j : ℕ, ‖a (j + (n + 1)) / u ^ n‖ := norm_tsum_le_tsum_norm hnorm_sum
    _ ≤ ∑' j : ℕ, M * (1 / 2 : ℝ) ^ j :=
        hnorm_sum.tsum_le_tsum (fun j ↦ by simpa only [Real.norm_eq_abs] using hterm_le j)
          hgeom_half
    _ = M * ∑' j : ℕ, (1 / 2 : ℝ) ^ j := tsum_mul_left
    _ = M * 2 := by rw [tsum_geometric_two]
    _ = (8 * 2 ^ n * ((n + 1 : ℕ) : ℝ) ^ (n + 1) / (2 * Real.pi) ^ (n + 1)) * |u| := by
        dsimp only [M]; ring

private lemma tendsto_log_div_sub_one :
    Filter.Tendsto (fun q : ℝ ↦ Real.log q / (q - 1)) (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
  have hd := (Real.hasDerivAt_log one_ne_zero).tendsto_slope
  rw [inv_one] at hd
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q hq
  simp only [slope_def_field, Real.log_one, sub_zero]

private lemma tendsto_qBracket_one (x : ℝ) :
    Filter.Tendsto (fun q : ℝ ↦ Real.qBracket q x) (nhdsWithin 1 {1}ᶜ) (nhds x) := by
  have hd := (Real.hasDerivAt_rpow_const (p := x) (x := 1) (Or.inl one_ne_zero)).tendsto_slope
  rw [Real.one_rpow, mul_one] at hd
  refine hd.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with q (hq : q ≠ 1)
  rw [slope_def_field, Real.one_rpow, Real.qBracket_def, ite_eq_right hq]
  have h1q : (1 : ℝ) - q ≠ 0 := sub_ne_zero.mpr hq.symm
  have hq1 : q - 1 ≠ 0 := sub_ne_zero.mpr hq
  field_simp
  ring

/-- Carlitz $q$-Bernoulli numbers converge to classical Bernoulli numbers as $q \to 1$:
$\lim_{q \to 1} \beta_{n,q} = B_n$. -/
theorem tendsto_betaQNum_one (n : ℕ) :
    Filter.Tendsto (fun q : ℝ ↦ betaQNum q n) (nhdsWithin 1 {1}ᶜ)
      (nhds (_root_.bernoulli n : ℝ)) := by
  let S : Set ℝ := {q : ℝ | 0 < q ∧ q ≠ 1 ∧ |Real.log q| * ((n + 1 : ℕ) : ℝ) < Real.pi}
  have hS_mem : S ∈ nhdsWithin (1 : ℝ) {1}ᶜ := by
    have hpos : {q : ℝ | 0 < q} ∈ nhds (1 : ℝ) := Ioi_mem_nhds zero_lt_one
    have hcont : ContinuousAt (fun q : ℝ ↦ |Real.log q| * ((n + 1 : ℕ) : ℝ)) 1 :=
      (Real.continuousAt_log one_ne_zero).abs.mul continuousAt_const
    have hlt : |Real.log 1| * ((n + 1 : ℕ) : ℝ) < Real.pi := by simp [Real.pi_pos]
    have hpi : {q : ℝ | |Real.log q| * ((n + 1 : ℕ) : ℝ) < Real.pi} ∈ nhds (1 : ℝ) :=
      hcont.eventually (Iio_mem_nhds hlt)
    have hnhds : {q : ℝ | 0 < q ∧ |Real.log q| * ((n + 1 : ℕ) : ℝ) < Real.pi} ∈
        nhdsWithin (1 : ℝ) {1}ᶜ :=
      nhdsWithin_le_nhds (Filter.inter_mem hpos hpi)
    filter_upwards [hnhds, self_mem_nhdsWithin] with q hq1 hq2
    exact ⟨hq1.1, hq2, hq1.2⟩
  let S_sum : ℝ → ℝ := fun q ↦
    ∑ k ∈ Finset.range (n + 1),
      (-1 : ℝ) ^ (n - k) * (n.choose k : ℝ) *
        ((((k + 1 : ℕ) : ℝ) * Real.log q) / (Real.exp (((k + 1 : ℕ) : ℝ) * Real.log q) - 1))
  have hlim_ratio1 :
      Filter.Tendsto (fun q : ℝ ↦ (q - 1) / Real.log q) (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
    have hinv := tendsto_log_div_sub_one.inv₀ one_ne_zero
    rw [inv_one] at hinv
    refine hinv.congr fun q ↦ ?_
    rw [inv_div]
  have hlim_ratio2 :
      Filter.Tendsto (fun q : ℝ ↦ (Real.log q / (q - 1)) ^ n) (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
    simpa only [one_pow] using tendsto_log_div_sub_one.pow n
  let C : ℝ := 8 * 2 ^ n * ((n + 1 : ℕ) : ℝ) ^ (n + 1) / (2 * Real.pi) ^ (n + 1)
  have hlim_tail :
      Filter.Tendsto (fun q : ℝ ↦ S_sum q / (Real.log q) ^ n) (nhdsWithin 1 {1}ᶜ)
        (nhds (_root_.bernoulli n : ℝ)) := by
    rw [tendsto_iff_norm_sub_tendsto_zero]
    have hC_lim : Filter.Tendsto (fun q : ℝ ↦ C * |Real.log q|) (nhdsWithin 1 {1}ᶜ) (nhds 0) := by
      have hlog1 : Filter.Tendsto (fun q : ℝ ↦ C * |Real.log q|) (nhds (1 : ℝ)) (nhds 0) := by
        simpa only [Real.log_one, abs_zero, mul_zero] using
          tendsto_const_nhds.mul (Real.continuousAt_log one_ne_zero).abs.tendsto
      exact hlog1.mono_left nhdsWithin_le_nhds
    refine squeeze_zero' (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ hC_lim
    filter_upwards [hS_mem] with q hq
    rw [Real.norm_eq_abs]
    exact (betaQNum_tail_bound hq.1 hq.2.1 hq.2.2).2
  have hprod :
      Filter.Tendsto
        (fun q : ℝ ↦ ((q - 1) / Real.log q) * (Real.log q / (q - 1)) ^ n *
          (S_sum q / (Real.log q) ^ n))
        (nhdsWithin 1 {1}ᶜ) (nhds (_root_.bernoulli n : ℝ)) := by
    simpa only [one_mul] using (hlim_ratio1.mul hlim_ratio2).mul hlim_tail
  refine hprod.congr' ?_
  filter_upwards [hS_mem] with q hq
  exact ((betaQNum_tail_bound hq.1 hq.2.1 hq.2.2).1).symm

/-- Carlitz $q$-Bernoulli polynomials converge pointwise to classical Bernoulli polynomials as
$q \to 1$: $\lim_{q \to 1} \beta_{n,q}(x) = B_n(x)$. -/
theorem tendsto_betaQ_one (n : ℕ) (x : ℝ) :
    Filter.Tendsto (fun q : ℝ ↦ betaQ q n x) (nhdsWithin 1 {1}ᶜ) (nhds (bernoulliFun n x)) := by
  have hS_mem : {q : ℝ | 0 < q ∧ q ≠ 1} ∈ nhdsWithin (1 : ℝ) {1}ᶜ := by
    have hpos : {q : ℝ | 0 < q} ∈ nhds (1 : ℝ) := Ioi_mem_nhds zero_lt_one
    filter_upwards [nhdsWithin_le_nhds hpos, self_mem_nhdsWithin] with q h1 h2
    exact ⟨h1, h2⟩
  have hlim_sum :
      Filter.Tendsto
        (fun q : ℝ ↦
          ∑ k ∈ Finset.range (n + 1),
            (n.choose k : ℝ) * betaQNum q k * q ^ ((k : ℝ) * x) * (Real.qBracket q x) ^ (n - k))
        (nhdsWithin 1 {1}ᶜ)
        (nhds (bernoulliFun n x)) := by
    rw [bernoulliFun_eq_sum_bernoulli]
    refine tendsto_finsetSum _ fun k _ ↦ ?_
    have hpow_lim :
        Filter.Tendsto (fun q : ℝ ↦ q ^ ((k : ℝ) * x)) (nhdsWithin 1 {1}ᶜ) (nhds 1) := by
      have hd := (Real.hasDerivAt_rpow_const (p := (k : ℝ) * x) (x := 1)
        (Or.inl one_ne_zero)).continuousAt.tendsto.mono_left (nhdsWithin_le_nhds (s := {1}ᶜ))
      simpa only [Real.one_rpow] using hd
    have hterm_lim :=
      (((tendsto_const_nhds (x := (n.choose k : ℝ))).mul (tendsto_betaQNum_one k)).mul
        hpow_lim).mul ((tendsto_qBracket_one x).pow (n - k))
    simpa only [mul_one] using hterm_lim
  refine hlim_sum.congr' ?_
  filter_upwards [hS_mem] with q hq
  exact (betaQ_eq_sum hq.1 hq.2 n x).symm

end Limits

end Papers.arxiv_2507_20384
