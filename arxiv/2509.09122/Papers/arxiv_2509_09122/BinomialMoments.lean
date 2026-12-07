module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntao Lu, Yunxin Zhang, "Approximation
   Error of the Burst Approximation for a Stochastic Gene Expression Model", arXiv:2509.09122
   (v3), https://arxiv.org/abs/2509.09122. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09122.Model

import Mathlib.Data.Nat.Choose.Bounds
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Two-Dimensional Binomial Moments, Raw-Moment Equivalence, and PMF Reconstruction

Formalization of Sections 3.1–3.2 (moment definitions, raw-moment equivalence, generating-function
expansion at `(1, 1)`, and alternating binomial PMF reconstruction) of Yuntao Lu and Yunxin Zhang,
*Approximation Error of the Burst Approximation for a Stochastic Gene Expression Model*
(`arXiv:2509.09122v3`), proved under standard Lean axioms:

1. **Matrix binomial and raw moments (`binomialMoment`, `rawMoment`,
   `exists_nat_coeff_pow_eq_sum_choose`, `rawMoment_eq_sum_binomialMoment`,
   `binomialMoment_eq_sum_rawMoment`, `summable_rawMoment_iff_summable_binomialMoment`,
   `summable_all_rawMoments_iff_summable_all_binomialMoments`)**: definitions of the `(p, q)`-th
   matrix binomial moment `𝓑_{p,q}` and raw moment `⟨M₁^p M₂^q⟩`, explicit triangular change of
   basis between `{m^a}` and `{\binom{m}{a}}`, and equivalence of raw-moment and binomial-moment
   summability.
2. **Generating function Taylor expansion (`genFun_eq_binomialMoment_series`)**: proof that
   `𝒢(z, w; t)` expands around `(z, w) = (1, 1)` with coefficients `𝓑_{p,q}(t)`.
3. **PMF reconstruction (`genFun_binomial_expansion_from_moments`,
   `pmf_eq_alternating_binomialMoment_series`)**: alternating binomial inversion reconstructing
   `ℙ(m, n)` from `{𝓑_{p,q}}` on `[-1, 1]^2`.

## Main declarations

* `Papers.arxiv_2509_09122.binomialMoment`, `Papers.arxiv_2509_09122.binomialMoment_def`,
  `Papers.arxiv_2509_09122.binomialMoment_zero_zero`: matrix-valued binomial moments.
* `Papers.arxiv_2509_09122.rawMoment`, `Papers.arxiv_2509_09122.rawMoment_def`,
  `Papers.arxiv_2509_09122.exists_nat_coeff_pow_eq_sum_choose`,
  `Papers.arxiv_2509_09122.rawMoment_eq_sum_binomialMoment`,
  `Papers.arxiv_2509_09122.binomialMoment_eq_sum_rawMoment`,
  `Papers.arxiv_2509_09122.summable_rawMoment_iff_summable_binomialMoment`,
  `Papers.arxiv_2509_09122.summable_all_rawMoments_iff_summable_all_binomialMoments`:
  matrix-valued raw moments and their equivalence with binomial moments.
* `Papers.arxiv_2509_09122.genFun_eq_binomialMoment_series`: generating function expansion at
  `(1, 1)`.
* `Papers.arxiv_2509_09122.genFun_binomial_expansion_from_moments`,
  `Papers.arxiv_2509_09122.pmf_eq_alternating_binomialMoment_series`: PMF reconstruction.

## Formalization notes

None (see `Papers/arxiv_2509_09122/HierarchicalSolver.lean` and `Papers/arxiv_2509_09122/README.md`
under `## Formalization Notes` for the `(0, 0)` steady-state recurrence boundary note).
-/

@[expose] public section

open Filter Finset Topology
open scoped BigOperators

namespace Papers.arxiv_2509_09122

/-! ### Matrix binomial moments and raw-moment equivalence -/

section Moments

variable {S : Type*}

/-- The `(p, q)`-th matrix-valued binomial moment
`𝓑_{p,q} = ∑'_{m, n} \binom{m}{p} \binom{n}{q} P(m, n)`. -/
noncomputable def binomialMoment (P : ℕ → ℕ → Matrix S S ℝ) (p q : ℕ) : Matrix S S ℝ :=
  ∑' k : ℕ × ℕ, ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) • P k.1 k.2

/-- Unfolding lemma for `binomialMoment`. -/
theorem binomialMoment_def (P : ℕ → ℕ → Matrix S S ℝ) (p q : ℕ) :
    binomialMoment P p q =
      ∑' k : ℕ × ℕ, ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) • P k.1 k.2 := rfl

/-- The `(0, 0)`-th binomial moment equals the total probability matrix `∑'_{m, n} P(m, n)`. -/
theorem binomialMoment_zero_zero (P : ℕ → ℕ → Matrix S S ℝ) :
    binomialMoment P 0 0 = ∑' k : ℕ × ℕ, P k.1 k.2 := by
  simp [binomialMoment]

/-- The `(p, q)`-th matrix-valued raw moment
`⟨M₁^p M₂^q⟩ = ∑'_{m, n} m^p n^q P(m, n)`. -/
noncomputable def rawMoment (P : ℕ → ℕ → Matrix S S ℝ) (p q : ℕ) : Matrix S S ℝ :=
  ∑' k : ℕ × ℕ, ((k.1 : ℝ) ^ p * (k.2 : ℝ) ^ q) • P k.1 k.2

/-- Unfolding lemma for `rawMoment`. -/
theorem rawMoment_def (P : ℕ → ℕ → Matrix S S ℝ) (p q : ℕ) :
    rawMoment P p q = ∑' k : ℕ × ℕ, ((k.1 : ℝ) ^ p * (k.2 : ℝ) ^ q) • P k.1 k.2 := rfl

private lemma mul_choose_eq_succ_add (m p : ℕ) :
    m * Nat.choose m p = (p + 1) * Nat.choose m (p + 1) + p * Nat.choose m p := by
  have h1 : (m + 1) * Nat.choose m p = (p + 1) * Nat.choose (m + 1) (p + 1) :=
    (Nat.add_one_mul_choose_eq m p).trans (Nat.mul_comm _ _)
  rw [Nat.choose_succ_succ] at h1; linarith

/-- Explicit natural-number coefficients `a! S(p, a)` expressing `m ^ p` as a finite linear
combination of binomial coefficients `Nat.choose m a` (`0 ≤ a ≤ p`). -/
def powChooseCoeff : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | p + 1, a + 1 => (a + 1) * (powChooseCoeff p a + powChooseCoeff p (a + 1))

private lemma powChooseCoeff_eq_zero_of_lt : ∀ {p a : ℕ}, p < a → powChooseCoeff p a = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | p + 1, a + 1, h => by
    have h1 : p < a := Nat.lt_of_succ_lt_succ h
    have h2 : p < a + 1 := Nat.lt_succ_of_lt h1
    simp [powChooseCoeff, powChooseCoeff_eq_zero_of_lt h1, powChooseCoeff_eq_zero_of_lt h2]

private lemma pow_eq_sum_powChooseCoeff_nat (p m : ℕ) :
    m ^ p = ∑ a ∈ Finset.range (p + 1), powChooseCoeff p a * Nat.choose m a := by
  induction p with
  | zero => simp [powChooseCoeff]
  | succ p ih =>
    calc m ^ (p + 1) = m * m ^ p := by rw [pow_succ']
      _ = ∑ a ∈ Finset.range (p + 1), powChooseCoeff p a * (m * Nat.choose m a) := by
          rw [ih, Finset.mul_sum]
          refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
      _ = (∑ a ∈ Finset.range (p + 1),
            (a + 1) * powChooseCoeff p a * Nat.choose m (a + 1)) +
          ∑ a ∈ Finset.range (p + 1), a * powChooseCoeff p a * Nat.choose m a := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [mul_choose_eq_succ_add]; ring
      _ = (∑ a ∈ Finset.range (p + 1),
            (a + 1) * powChooseCoeff p a * Nat.choose m (a + 1)) +
          ∑ a ∈ Finset.range (p + 1),
            (a + 1) * powChooseCoeff p (a + 1) * Nat.choose m (a + 1) := by
          congr 1
          have hpad : ∑ a ∈ Finset.range (p + 1), a * powChooseCoeff p a * Nat.choose m a =
              ∑ a ∈ Finset.range (p + 2), a * powChooseCoeff p a * Nat.choose m a := by
            symm
            rw [Finset.sum_range_succ, powChooseCoeff_eq_zero_of_lt (Nat.lt_succ_self p)]
            simp
          rw [hpad, Finset.sum_range_succ']; simp
      _ = ∑ a ∈ Finset.range (p + 1), powChooseCoeff (p + 1) (a + 1) * Nat.choose m (a + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          simp only [powChooseCoeff]; ring
      _ = ∑ a ∈ Finset.range (p + 2), powChooseCoeff (p + 1) a * Nat.choose m a := by
          symm
          rw [Finset.sum_range_succ']; simp [powChooseCoeff]

/-- Real-valued expansion of `m ^ p` in the binomial basis `\binom{m}{a}` (`a ≤ p`). -/
theorem pow_eq_sum_powChooseCoeff (p m : ℕ) :
    (m : ℝ) ^ p =
      ∑ a ∈ Finset.range (p + 1), (powChooseCoeff p a : ℝ) * (Nat.choose m a : ℝ) := by
  exact_mod_cast pow_eq_sum_powChooseCoeff_nat p m

/-- Every monomial `m ^ p` is a nonnegative integer linear combination of binomial coefficients
`\binom{m}{a}` for `a ≤ p`. -/
theorem exists_nat_coeff_pow_eq_sum_choose (p : ℕ) :
    ∃ c : ℕ → ℕ, ∀ m : ℕ,
      (m : ℝ) ^ p = ∑ a ∈ Finset.range (p + 1), (c a : ℝ) * (Nat.choose m a : ℝ) :=
  ⟨powChooseCoeff p, pow_eq_sum_powChooseCoeff p⟩

/-- Explicit real coefficients expressing `(Nat.choose m p : ℝ)` as a polynomial in `(m : ℝ)` of
degree at most `p`. -/
noncomputable def choosePowCoeff : ℕ → ℕ → ℝ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | _ + 1, 0 => 0
  | p + 1, a + 1 =>
    (choosePowCoeff p a - (p : ℝ) * choosePowCoeff p (a + 1)) / ((p + 1 : ℕ) : ℝ)

private lemma choosePowCoeff_eq_zero_of_lt : ∀ {p a : ℕ}, p < a → choosePowCoeff p a = 0
  | 0, 0, h => by omega
  | 0, _ + 1, _ => rfl
  | _ + 1, 0, h => by omega
  | p + 1, a + 1, h => by
    have h1 : p < a := Nat.lt_of_succ_lt_succ h
    have h2 : p < a + 1 := Nat.lt_succ_of_lt h1
    simp [choosePowCoeff, choosePowCoeff_eq_zero_of_lt h1, choosePowCoeff_eq_zero_of_lt h2]

private lemma mul_choosePowCoeff_zero (p : ℕ) : (p : ℝ) * choosePowCoeff p 0 = 0 := by
  cases p <;> simp [choosePowCoeff]

/-- Polynomial expansion of `(Nat.choose m p : ℝ)` in the monomial basis `(m : ℝ) ^ a` (`a ≤ p`). -/
theorem choose_eq_sum_choosePowCoeff (p m : ℕ) :
    (Nat.choose m p : ℝ) = ∑ a ∈ Finset.range (p + 1), choosePowCoeff p a * (m : ℝ) ^ a := by
  induction p with
  | zero => simp [choosePowCoeff]
  | succ p ih =>
    have hmul : ((p + 1 : ℕ) : ℝ) * (Nat.choose m (p + 1) : ℝ) =
        ((m : ℝ) - (p : ℝ)) * (Nat.choose m p : ℝ) := by
      have h : (m : ℝ) * (Nat.choose m p : ℝ) =
          ((p + 1 : ℕ) : ℝ) * (Nat.choose m (p + 1) : ℝ) + (p : ℝ) * (Nat.choose m p : ℝ) := by
        exact_mod_cast mul_choose_eq_succ_add m p
      linarith
    have hp1 : ((p + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    have hshift :
        ∑ a ∈ Finset.range (p + 1), (p : ℝ) * choosePowCoeff p a * (m : ℝ) ^ a =
          ∑ a ∈ Finset.range (p + 1),
            (p : ℝ) * choosePowCoeff p (a + 1) * (m : ℝ) ^ (a + 1) := by
      have hpad :
          ∑ a ∈ Finset.range (p + 1), (p : ℝ) * choosePowCoeff p a * (m : ℝ) ^ a =
            ∑ a ∈ Finset.range (p + 2), (p : ℝ) * choosePowCoeff p a * (m : ℝ) ^ a := by
        symm
        rw [Finset.sum_range_succ, choosePowCoeff_eq_zero_of_lt (Nat.lt_succ_self p)]
        simp
      rw [hpad, Finset.sum_range_succ', mul_choosePowCoeff_zero]; simp
    have hnum : ((m : ℝ) - (p : ℝ)) * (Nat.choose m p : ℝ) =
        ∑ a ∈ Finset.range (p + 1),
          (choosePowCoeff p a - (p : ℝ) * choosePowCoeff p (a + 1)) * (m : ℝ) ^ (a + 1) := by
      rw [ih, sub_mul, Finset.mul_sum, Finset.mul_sum]
      have h1 : (∑ a ∈ Finset.range (p + 1), (m : ℝ) * (choosePowCoeff p a * (m : ℝ) ^ a)) =
          ∑ a ∈ Finset.range (p + 1), choosePowCoeff p a * (m : ℝ) ^ (a + 1) :=
        Finset.sum_congr rfl fun a _ ↦ by rw [pow_succ']; ring
      have h2 : (∑ a ∈ Finset.range (p + 1), (p : ℝ) * (choosePowCoeff p a * (m : ℝ) ^ a)) =
          ∑ a ∈ Finset.range (p + 1), (p : ℝ) * choosePowCoeff p a * (m : ℝ) ^ a :=
        Finset.sum_congr rfl fun a _ ↦ by ring
      rw [h1, h2, hshift, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun a _ ↦ ?_; ring
    have hdiv : (Nat.choose m (p + 1) : ℝ) =
        ∑ a ∈ Finset.range (p + 1), choosePowCoeff (p + 1) (a + 1) * (m : ℝ) ^ (a + 1) := by
      calc (Nat.choose m (p + 1) : ℝ)
          = (((m : ℝ) - (p : ℝ)) * (Nat.choose m p : ℝ)) / ((p + 1 : ℕ) : ℝ) :=
            eq_div_of_mul_eq hp1 (by rw [mul_comm]; exact hmul)
        _ = (∑ a ∈ Finset.range (p + 1),
              (choosePowCoeff p a - (p : ℝ) * choosePowCoeff p (a + 1)) * (m : ℝ) ^ (a + 1)) /
            ((p + 1 : ℕ) : ℝ) := by rw [hnum]
        _ = ∑ a ∈ Finset.range (p + 1), choosePowCoeff (p + 1) (a + 1) * (m : ℝ) ^ (a + 1) := by
            rw [Finset.sum_div]
            refine Finset.sum_congr rfl fun a _ ↦ ?_
            simp only [choosePowCoeff]; ring
    rw [hdiv]
    symm
    rw [Finset.sum_range_succ']; simp [choosePowCoeff]

private lemma rawTerm_eq_sum_binomialTerm (P : ℕ → ℕ → Matrix S S ℝ) (p q : ℕ) (k : ℕ × ℕ) :
    ((k.1 : ℝ) ^ p * (k.2 : ℝ) ^ q) • P k.1 k.2 =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        ((powChooseCoeff p a * powChooseCoeff q b : ℕ) : ℝ) •
          (((Nat.choose k.1 a * Nat.choose k.2 b : ℕ) : ℝ) • P k.1 k.2) := by
  rw [pow_eq_sum_powChooseCoeff p k.1, pow_eq_sum_powChooseCoeff q k.2]
  simp_rw [smul_smul, ← Finset.sum_smul]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  push_cast; ring

private lemma binomialTerm_eq_sum_rawTerm (P : ℕ → ℕ → Matrix S S ℝ) (p q : ℕ) (k : ℕ × ℕ) :
    ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) • P k.1 k.2 =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (choosePowCoeff p a * choosePowCoeff q b) •
          (((k.1 : ℝ) ^ a * (k.2 : ℝ) ^ b) • P k.1 k.2) := by
  push_cast
  rw [choose_eq_sum_choosePowCoeff p k.1, choose_eq_sum_choosePowCoeff q k.2]
  simp_rw [smul_smul, ← Finset.sum_smul]
  congr 1
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  ring

/-- Each matrix raw moment `rawMoment P p q` is an explicit nonnegative integer linear combination
of the binomial moments `binomialMoment P a b` (`a ≤ p`, `b ≤ q`). -/
theorem rawMoment_eq_sum_binomialMoment (P : ℕ → ℕ → Matrix S S ℝ) (p q : ℕ)
    (hsumm : ∀ a ≤ p, ∀ b ≤ q,
      Summable fun k : ℕ × ℕ ↦ ((Nat.choose k.1 a * Nat.choose k.2 b : ℕ) : ℝ) • P k.1 k.2) :
    rawMoment P p q =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        ((powChooseCoeff p a * powChooseCoeff q b : ℕ) : ℝ) • binomialMoment P a b := by
  have hinner : ∀ a ∈ Finset.range (p + 1), ∀ b ∈ Finset.range (q + 1),
      Summable fun k : ℕ × ℕ ↦
        ((powChooseCoeff p a * powChooseCoeff q b : ℕ) : ℝ) •
          (((Nat.choose k.1 a * Nat.choose k.2 b : ℕ) : ℝ) • P k.1 k.2) := fun a ha b hb ↦
    (hsumm a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
      b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))).const_smul _
  rw [rawMoment_def, tsum_congr (rawTerm_eq_sum_binomialTerm P p q),
    Summable.tsum_finsetSum fun a ha ↦ summable_sum fun b hb ↦ hinner a ha b hb]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Summable.tsum_finsetSum fun b hb ↦ hinner a ha b hb]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [(hsumm a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))).tsum_const_smul, binomialMoment_def]

/-- Each matrix binomial moment `binomialMoment P p q` is an explicit real linear combination of
the raw moments `rawMoment P a b` (`a ≤ p`, `b ≤ q`). -/
theorem binomialMoment_eq_sum_rawMoment (P : ℕ → ℕ → Matrix S S ℝ) (p q : ℕ)
    (hsumm : ∀ a ≤ p, ∀ b ≤ q,
      Summable fun k : ℕ × ℕ ↦ ((k.1 : ℝ) ^ a * (k.2 : ℝ) ^ b) • P k.1 k.2) :
    binomialMoment P p q =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (choosePowCoeff p a * choosePowCoeff q b) • rawMoment P a b := by
  have hinner : ∀ a ∈ Finset.range (p + 1), ∀ b ∈ Finset.range (q + 1),
      Summable fun k : ℕ × ℕ ↦
        (choosePowCoeff p a * choosePowCoeff q b) •
          (((k.1 : ℝ) ^ a * (k.2 : ℝ) ^ b) • P k.1 k.2) := fun a ha b hb ↦
    (hsumm a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
      b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))).const_smul _
  rw [binomialMoment_def, tsum_congr (binomialTerm_eq_sum_rawTerm P p q),
    Summable.tsum_finsetSum fun a ha ↦ summable_sum fun b hb ↦ hinner a ha b hb]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [Summable.tsum_finsetSum fun b hb ↦ hinner a ha b hb]
  refine Finset.sum_congr rfl fun b hb ↦ ?_
  rw [(hsumm a (Nat.lt_succ_iff.mp (Finset.mem_range.mp ha))
    b (Nat.lt_succ_iff.mp (Finset.mem_range.mp hb))).tsum_const_smul, rawMoment_def]

/-- For an entrywise nonnegative matrix PMF, summability of a single `(p, q)`-th raw moment already
implies summability of the `(p, q)`-th binomial moment via `\binom{m}{p} \le m^p`. -/
theorem summable_binomialMoment_of_summable_rawMoment_nonneg (P : ℕ → ℕ → Matrix S S ℝ)
    (hP : ∀ m n i j, 0 ≤ P m n i j) {p q : ℕ}
    (hsumm : Summable fun k : ℕ × ℕ ↦ ((k.1 : ℝ) ^ p * (k.2 : ℝ) ^ q) • P k.1 k.2) :
    Summable fun k : ℕ × ℕ ↦ ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) • P k.1 k.2 := by
  refine Pi.summable.mpr fun i ↦ Pi.summable.mpr fun j ↦ ?_
  have hij : Summable fun k : ℕ × ℕ ↦ (((k.1 : ℝ) ^ p * (k.2 : ℝ) ^ q) • P k.1 k.2) i j :=
    Pi.summable.mp (Pi.summable.mp hsumm i) j
  refine Summable.of_nonneg_of_le (fun ⟨m, n⟩ ↦ ?_) (fun ⟨m, n⟩ ↦ ?_) hij
  · simp only [Matrix.smul_apply, smul_eq_mul]
    exact mul_nonneg (Nat.cast_nonneg _) (hP m n i j)
  · simp only [Matrix.smul_apply, smul_eq_mul, Nat.cast_mul]
    have hm : (Nat.choose m p : ℝ) ≤ (m : ℝ) ^ p := by exact_mod_cast Nat.choose_le_pow m p
    have hn : (Nat.choose n q : ℝ) ≤ (n : ℝ) ^ q := by exact_mod_cast Nat.choose_le_pow n q
    exact mul_le_mul_of_nonneg_right
      (mul_le_mul hm hn (Nat.cast_nonneg _) (by positivity)) (hP m n i j)

/-- **Raw-Moment / Binomial-Moment Equivalence (Fixed Order)**: raw moments of all orders
`a ≤ p, b ≤ q` are summable if and only if binomial moments of all orders `a ≤ p, b ≤ q` are
summable. -/
theorem summable_rawMoment_iff_summable_binomialMoment (P : ℕ → ℕ → Matrix S S ℝ) (p q : ℕ) :
    (∀ a ≤ p, ∀ b ≤ q,
      Summable fun k : ℕ × ℕ ↦ ((k.1 : ℝ) ^ a * (k.2 : ℝ) ^ b) • P k.1 k.2) ↔
    (∀ a ≤ p, ∀ b ≤ q,
      Summable fun k : ℕ × ℕ ↦ ((Nat.choose k.1 a * Nat.choose k.2 b : ℕ) : ℝ) • P k.1 k.2) := by
  constructor
  · intro h a ha b hb
    rw [show (fun k : ℕ × ℕ ↦ ((Nat.choose k.1 a * Nat.choose k.2 b : ℕ) : ℝ) • P k.1 k.2) = _
      from funext (binomialTerm_eq_sum_rawTerm P a b)]
    refine summable_sum fun i hi ↦ summable_sum fun j hj ↦ ?_
    exact (h i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans ha)
      j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hb)).const_smul _
  · intro h a ha b hb
    rw [show (fun k : ℕ × ℕ ↦ ((k.1 : ℝ) ^ a * (k.2 : ℝ) ^ b) • P k.1 k.2) = _
      from funext (rawTerm_eq_sum_binomialTerm P a b)]
    refine summable_sum fun i hi ↦ summable_sum fun j hj ↦ ?_
    exact (h i ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)).trans ha)
      j ((Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)).trans hb)).const_smul _

/-- **Raw-Moment / Binomial-Moment Equivalence (All Orders)**: matrix binomial moments of all
orders are summable if and only if raw moments of all orders are summable. -/
theorem summable_all_rawMoments_iff_summable_all_binomialMoments (P : ℕ → ℕ → Matrix S S ℝ) :
    (∀ p q : ℕ, Summable fun k : ℕ × ℕ ↦ ((k.1 : ℝ) ^ p * (k.2 : ℝ) ^ q) • P k.1 k.2) ↔
    (∀ p q : ℕ, Summable fun k : ℕ × ℕ ↦
      ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) • P k.1 k.2) := by
  constructor
  · intro h p q
    exact (summable_rawMoment_iff_summable_binomialMoment P p q).mp (fun a _ b _ ↦ h a b)
      p le_rfl q le_rfl
  · intro h p q
    exact (summable_rawMoment_iff_summable_binomialMoment P p q).mpr (fun a _ b _ ↦ h a b)
      p le_rfl q le_rfl

end Moments

/-! ### Generating function Taylor expansion and PMF reconstruction -/

section GeneratingFunctionAndReconstruction

open scoped Matrix.Norms.Operator

variable {S : Type*} [Fintype S] [DecidableEq S]

private lemma choose_le_two_pow (p m : ℕ) : (Nat.choose p m : ℝ) ≤ (2 : ℝ) ^ p := by
  exact_mod_cast Nat.choose_le_two_pow p m

private lemma tsum_choose_neg_one_pow_eq_sub_one_pow (x : ℝ) (p : ℕ) :
    (∑' m : ℕ, (x ^ m * (-1 : ℝ) ^ (p + m) * (Nat.choose p m : ℝ))) = (x - 1) ^ p := by
  rw [tsum_eq_sum (s := Finset.range (p + 1)) fun m hm ↦ by
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge (by simpa using hm))]]
  rw [sub_eq_add_neg, add_pow]
  refine Finset.sum_congr rfl fun m hm ↦ ?_
  have hmp : m ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hsign : (-1 : ℝ) ^ (p + m) = (-1 : ℝ) ^ (p - m) := by
    calc (-1 : ℝ) ^ (p + m) = (-1 : ℝ) ^ ((p - m) + 2 * m) := by congr 1; omega
      _ = (-1 : ℝ) ^ (p - m) := by rw [pow_add, pow_mul]; norm_num
  rw [hsign]

private lemma tsum_prod_choose_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (s r : ℝ) (m n : ℕ) (v : E) :
    (∑' pq : ℕ × ℕ,
      ((s ^ pq.1 * r ^ pq.2) * (Nat.choose m pq.1 * Nat.choose n pq.2 : ℕ)) • v) =
      ((s + 1) ^ m * (r + 1) ^ n) • v := by
  rw [tsum_eq_sum (s := Finset.range (m + 1) ×ˢ Finset.range (n + 1)) fun pq hpq ↦ by
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hpq
    rcases hpq with hm | hn <;> simp [Nat.choose_eq_zero_of_lt ‹_›]]
  rw [Finset.sum_product]; simp_rw [← Finset.sum_smul]; congr 1
  calc ∑ p ∈ Finset.range (m + 1), ∑ q ∈ Finset.range (n + 1),
        (s ^ p * r ^ q) * ((Nat.choose m p * Nat.choose n q : ℕ) : ℝ)
      = (∑ p ∈ Finset.range (m + 1), s ^ p * (Nat.choose m p : ℝ)) *
          ∑ q ∈ Finset.range (n + 1), r ^ q * (Nat.choose n q : ℝ) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun p _ ↦ ?_
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun q _ ↦ ?_; push_cast; ring
    _ = (s + 1) ^ m * (r + 1) ^ n := by rw [add_pow s 1 m, add_pow r 1 n]; simp

private lemma tsum_prod_choose_pow_norm (s r : ℝ) (m n : ℕ) (c : ℝ) :
    (∑' pq : ℕ × ℕ,
      |s| ^ pq.1 * |r| ^ pq.2 * ((Nat.choose m pq.1 * Nat.choose n pq.2 : ℕ) : ℝ) * c) =
      (|s| + 1) ^ m * (|r| + 1) ^ n * c := by
  simpa [smul_eq_mul] using tsum_prod_choose_pow_smul |s| |r| m n c

private lemma summable_prod_choose_pow_norm (s r : ℝ) (m n : ℕ) (c : ℝ) :
    Summable fun pq : ℕ × ℕ ↦
      |s| ^ pq.1 * |r| ^ pq.2 * ((Nat.choose m pq.1 * Nat.choose n pq.2 : ℕ) : ℝ) * c := by
  refine summable_of_ne_finset_zero (s := Finset.range (m + 1) ×ˢ Finset.range (n + 1))
    fun pq hpq ↦ ?_
  simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hpq
  rcases hpq with hm | hn <;> simp [Nat.choose_eq_zero_of_lt ‹_›]

/-- **Generating Function Taylor Expansion at `(1, 1)`**: under absolute convergence on the
polydisc of radii `|z - 1| + 1` and `|w - 1| + 1`, `𝒢(z, w; t)` equals the Taylor series
`∑'_{p, q} (z - 1)^p (w - 1)^q 𝓑_{p,q}(t)`. -/
theorem genFun_eq_binomialMoment_series (P : ℝ → ℕ → ℕ → Matrix S S ℝ) (t z w : ℝ)
    (hsumm : Summable fun k : ℕ × ℕ ↦
      ((|z - 1| + 1) ^ k.1 * (|w - 1| + 1) ^ k.2) * ‖P t k.1 k.2‖) :
    matrixGenFun P t z w =
      ∑' pq : ℕ × ℕ, ((z - 1) ^ pq.1 * (w - 1) ^ pq.2) • binomialMoment (P t) pq.1 pq.2 := by
  let F : (ℕ × ℕ) × (ℕ × ℕ) → Matrix S S ℝ := fun x ↦
    (((z - 1) ^ x.2.1 * (w - 1) ^ x.2.2) *
      ((Nat.choose x.1.1 x.2.1 * Nat.choose x.1.2 x.2.2 : ℕ) : ℝ)) • P t x.1.1 x.1.2
  have hF_norm : Summable fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ ‖F x‖ := by
    have h1 : Summable fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
        |z - 1| ^ x.2.1 * |w - 1| ^ x.2.2 *
          ((Nat.choose x.1.1 x.2.1 * Nat.choose x.1.2 x.2.2 : ℕ) : ℝ) * ‖P t x.1.1 x.1.2‖ := by
      refine (summable_prod_of_nonneg fun _ ↦ by positivity).2 ⟨?_, ?_⟩
      · intro k; exact summable_prod_choose_pow_norm (z - 1) (w - 1) k.1 k.2 ‖P t k.1 k.2‖
      · simpa only [tsum_prod_choose_pow_norm] using hsumm
    exact h1.congr fun ⟨⟨m, n⟩, ⟨p, q⟩⟩ ↦ by
      simp only [F, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast]
  have hF_summ : Summable F := hF_norm.of_norm
  have hterm : ∀ k : ℕ × ℕ, (z ^ k.1 * w ^ k.2) • P t k.1 k.2 = ∑' pq : ℕ × ℕ, F (k, pq) := by
    intro ⟨m, n⟩
    have h := tsum_prod_choose_pow_smul (z - 1) (w - 1) m n (P t m n)
    rwa [sub_add_cancel, sub_add_cancel, eq_comm] at h
  have hcol : ∀ pq : ℕ × ℕ,
      (∑' k : ℕ × ℕ, F (k, pq)) =
        ((z - 1) ^ pq.1 * (w - 1) ^ pq.2) • binomialMoment (P t) pq.1 pq.2 := by
    intro ⟨p, q⟩; dsimp only
    by_cases hc : (z - 1) ^ p * (w - 1) ^ q = 0
    · simp [F, hc]
    · have hF_col : Summable fun k : ℕ × ℕ ↦ F (k, (p, q)) :=
        hF_summ.comp_injective fun _ _ h ↦ (Prod.mk.inj h).1
      have hbm_summ : Summable fun k : ℕ × ℕ ↦
          ((Nat.choose k.1 p * Nat.choose k.2 q : ℕ) : ℝ) • P t k.1 k.2 := by
        simpa only [F, smul_smul, inv_mul_cancel_left₀ hc] using
          hF_col.const_smul ((z - 1) ^ p * (w - 1) ^ q)⁻¹
      rw [binomialMoment_def, ← hbm_summ.tsum_const_smul ((z - 1) ^ p * (w - 1) ^ q)]
      exact tsum_congr fun ⟨m, n⟩ ↦ by simp only [F, smul_smul]
  rw [matrixGenFun_def, tsum_congr hterm, hF_summ.prod_symm.tsum_comm]
  exact tsum_congr hcol

private lemma tsum_prod_choose_alt_pow_smul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (z w : ℝ) (p q : ℕ) (v : E) :
    (∑' mn : ℕ × ℕ,
      ((z ^ mn.1 * w ^ mn.2) *
        ((-1 : ℝ) ^ (p + q + mn.1 + mn.2) *
          (Nat.choose p mn.1 * Nat.choose q mn.2 : ℕ))) • v) =
      ((z - 1) ^ p * (w - 1) ^ q) • v := by
  rw [tsum_eq_sum (s := Finset.range (p + 1) ×ˢ Finset.range (q + 1)) fun mn hmn ↦ by
    simp only [Finset.mem_product, Finset.mem_range, not_and_or, not_lt] at hmn
    rcases hmn with hp | hq <;> simp [Nat.choose_eq_zero_of_lt ‹_›]]
  rw [Finset.sum_product]; simp_rw [← Finset.sum_smul]; congr 1
  have h1 := tsum_choose_neg_one_pow_eq_sub_one_pow z p
  rw [tsum_eq_sum (s := Finset.range (p + 1)) fun m hm ↦ by
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge (by simpa using hm))]] at h1
  have h2 := tsum_choose_neg_one_pow_eq_sub_one_pow w q
  rw [tsum_eq_sum (s := Finset.range (q + 1)) fun n hn ↦ by
    simp [Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge (by simpa using hn))]] at h2
  rw [← h1, ← h2, Finset.sum_mul]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun n _ ↦ ?_
  have hpow : (-1 : ℝ) ^ (p + q + m + n) = (-1 : ℝ) ^ (p + m) * (-1 : ℝ) ^ (q + n) := by
    rw [← pow_add]; congr 1; omega
  rw [hpow]; push_cast; ring

/-- **Alternating Binomial Series Expansion**: on the unit square `|z| ≤ 1, |w| ≤ 1`, the
binomial moment generating series rearranges into the power series with alternating binomial
inversion coefficients. -/
theorem genFun_binomial_expansion_from_moments (B : ℕ → ℕ → Matrix S S ℝ) {z w : ℝ}
    (hz : |z| ≤ 1) (hw : |w| ≤ 1)
    (hB : Summable fun pq : ℕ × ℕ ↦ ((2 : ℝ) ^ pq.1 * (2 : ℝ) ^ pq.2) * ‖B pq.1 pq.2‖) :
    (∑' pq : ℕ × ℕ, ((z - 1) ^ pq.1 * (w - 1) ^ pq.2) • B pq.1 pq.2) =
      ∑' mn : ℕ × ℕ, (z ^ mn.1 * w ^ mn.2) •
        ∑' pq : ℕ × ℕ,
          ((-1 : ℝ) ^ (pq.1 + pq.2 + mn.1 + mn.2) *
            (Nat.choose pq.1 mn.1 * Nat.choose pq.2 mn.2 : ℕ)) • B pq.1 pq.2 := by
  let G : (ℕ × ℕ) × (ℕ × ℕ) → Matrix S S ℝ := fun x ↦
    ((z ^ x.2.1 * w ^ x.2.2) *
      ((-1 : ℝ) ^ (x.1.1 + x.1.2 + x.2.1 + x.2.2) *
        (Nat.choose x.1.1 x.2.1 * Nat.choose x.1.2 x.2.2 : ℕ))) • B x.1.1 x.1.2
  have hG_norm : Summable fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ ‖G x‖ := by
    have h1 : Summable fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦
        |z| ^ x.2.1 * |w| ^ x.2.2 *
          ((Nat.choose x.1.1 x.2.1 * Nat.choose x.1.2 x.2.2 : ℕ) : ℝ) * ‖B x.1.1 x.1.2‖ := by
      refine (summable_prod_of_nonneg fun _ ↦ by positivity).2 ⟨?_, ?_⟩
      · intro pq; exact summable_prod_choose_pow_norm z w pq.1 pq.2 ‖B pq.1 pq.2‖
      · refine Summable.of_nonneg_of_le (fun _ ↦ tsum_nonneg fun _ ↦ by positivity) (fun pq ↦ ?_) hB
        dsimp only; rw [tsum_prod_choose_pow_norm]
        exact mul_le_mul_of_nonneg_right
          (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith) _)
            (pow_le_pow_left₀ (by positivity) (by linarith) _) (by positivity) (by positivity))
          (norm_nonneg _)
    exact h1.congr fun ⟨⟨p, q⟩, ⟨m, n⟩⟩ ↦ by
      simp only [G, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, Nat.abs_cast, abs_neg, abs_one,
        one_pow, one_mul]
  have hG_summ : Summable G := hG_norm.of_norm
  have hrow : ∀ pq : ℕ × ℕ,
      ((z - 1) ^ pq.1 * (w - 1) ^ pq.2) • B pq.1 pq.2 = ∑' mn : ℕ × ℕ, G (pq, mn) :=
    fun ⟨p, q⟩ ↦ (tsum_prod_choose_alt_pow_smul z w p q (B p q)).symm
  have hcol : ∀ mn : ℕ × ℕ,
      (∑' pq : ℕ × ℕ, G (pq, mn)) =
        (z ^ mn.1 * w ^ mn.2) •
          ∑' pq : ℕ × ℕ,
            ((-1 : ℝ) ^ (pq.1 + pq.2 + mn.1 + mn.2) *
              (Nat.choose pq.1 mn.1 * Nat.choose pq.2 mn.2 : ℕ)) • B pq.1 pq.2 := by
    intro ⟨m, n⟩; dsimp only
    have hc_norm : Summable fun pq : ℕ × ℕ ↦
        ‖((-1 : ℝ) ^ (pq.1 + pq.2 + m + n) *
          (Nat.choose pq.1 m * Nat.choose pq.2 n : ℕ)) • B pq.1 pq.2‖ := by
      refine Summable.of_norm_bounded hB fun ⟨p, q⟩ ↦ ?_
      rw [norm_norm, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, Nat.abs_cast]
      push_cast
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (choose_le_two_pow p m) (choose_le_two_pow q n) (by positivity) (by positivity))
        (norm_nonneg _)
    have hc_summ : Summable fun pq : ℕ × ℕ ↦
        ((-1 : ℝ) ^ (pq.1 + pq.2 + m + n) *
          (Nat.choose pq.1 m * Nat.choose pq.2 n : ℕ)) • B pq.1 pq.2 := hc_norm.of_norm
    rw [← hc_summ.tsum_const_smul (z ^ m * w ^ n)]
    exact tsum_congr fun ⟨p, q⟩ ↦ by simp only [G, smul_smul]
  rw [tsum_congr hrow, hG_summ.prod_symm.tsum_comm]
  exact tsum_congr hcol

/-- **PMF Reconstruction from Binomial Moments**: if `P` and `B` satisfy
`∑'_{m, n} z^m w^n P(m, n) = ∑'_{p, q} (z - 1)^p (w - 1)^q B(p, q)` on `[-1, 1]^2` with
`∑_{m, n} ‖P(m, n)‖ < ∞` and `∑_{p, q} 2^{p+q} ‖B(p, q)‖ < ∞`, then `P(m, n)` is uniquely
reconstructed by `∑'_{p, q} (-1)^{p+q+m+n} \binom{p}{m} \binom{q}{n} B(p, q)`. -/
theorem pmf_eq_alternating_binomialMoment_series (P B : ℕ → ℕ → Matrix S S ℝ)
    (hB : Summable fun pq : ℕ × ℕ ↦ ((2 : ℝ) ^ pq.1 * (2 : ℝ) ^ pq.2) * ‖B pq.1 pq.2‖)
    (hP : Summable fun k : ℕ × ℕ ↦ ‖P k.1 k.2‖)
    (hgen : ∀ z w : ℝ, |z| ≤ 1 → |w| ≤ 1 →
      (∑' k : ℕ × ℕ, (z ^ k.1 * w ^ k.2) • P k.1 k.2) =
        ∑' pq : ℕ × ℕ, ((z - 1) ^ pq.1 * (w - 1) ^ pq.2) • B pq.1 pq.2) (m n : ℕ) :
    P m n =
      ∑' pq : ℕ × ℕ,
        ((-1 : ℝ) ^ (pq.1 + pq.2 + m + n) *
          (Nat.choose pq.1 m * Nat.choose pq.2 n : ℕ)) • B pq.1 pq.2 := by
  let C : ℕ → ℕ → Matrix S S ℝ := fun a b ↦
    ∑' pq : ℕ × ℕ,
      ((-1 : ℝ) ^ (pq.1 + pq.2 + a + b) *
        (Nat.choose pq.1 a * Nat.choose pq.2 b : ℕ)) • B pq.1 pq.2
  let A : ℕ → ℕ → Matrix S S ℝ := fun a b ↦ P a b - C a b
  let MP : ℝ := ∑' k : ℕ × ℕ, ‖P k.1 k.2‖
  let MB : ℝ := ∑' pq : ℕ × ℕ, ((2 : ℝ) ^ pq.1 * (2 : ℝ) ^ pq.2) * ‖B pq.1 pq.2‖
  have hC_le : ∀ a b, ‖C a b‖ ≤ MB := by
    intro a b
    have hc_norm : Summable fun pq : ℕ × ℕ ↦
        ‖((-1 : ℝ) ^ (pq.1 + pq.2 + a + b) *
          (Nat.choose pq.1 a * Nat.choose pq.2 b : ℕ)) • B pq.1 pq.2‖ := by
      refine Summable.of_norm_bounded hB fun ⟨p, q⟩ ↦ ?_
      rw [norm_norm, norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
        one_mul, Nat.abs_cast]
      push_cast
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (choose_le_two_pow p a) (choose_le_two_pow q b) (by positivity) (by positivity))
        (norm_nonneg _)
    exact (norm_tsum_le_tsum_norm hc_norm).trans (hc_norm.tsum_le_tsum (fun ⟨p, q⟩ ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        Nat.abs_cast]
      push_cast
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul (choose_le_two_pow p a) (choose_le_two_pow q b) (by positivity) (by positivity))
        (norm_nonneg _)) hB)
  have hA_bound : ∀ a b, ‖A a b‖ ≤ MP + MB := fun a b ↦
    (norm_sub_le _ _).trans
      (add_le_add (Summable.le_tsum hP (a, b) fun _ _ ↦ norm_nonneg _) (hC_le a b))
  have hM_nonneg : 0 ≤ MP + MB :=
    add_nonneg (tsum_nonneg fun _ ↦ norm_nonneg _) (tsum_nonneg fun _ ↦ by positivity)
  have hA_series : ∀ z w : ℝ, 0 < z → z < 1 / 2 → 0 < w → w < 1 / 2 →
      (∑' b : ℕ, w ^ b • ∑' a : ℕ, z ^ a • A a b) = 0 := by
    intro z w hz0 hz1 hw0 hw1
    have hz_abs : |z| ≤ 1 := by rw [abs_of_pos hz0]; linarith
    have hw_abs : |w| ≤ 1 := by rw [abs_of_pos hw0]; linarith
    have hgeom : Summable fun k : ℕ × ℕ ↦ z ^ k.1 * w ^ k.2 * (MP + MB) :=
      ((summable_geometric_of_lt_one hz0.le (by linarith)).mul_of_nonneg
        (summable_geometric_of_lt_one hw0.le (by linarith))
        (fun _ ↦ pow_nonneg hz0.le _) (fun _ ↦ pow_nonneg hw0.le _)).mul_right (MP + MB)
    have hA_summ : Summable fun k : ℕ × ℕ ↦ (z ^ k.1 * w ^ k.2) • A k.1 k.2 := by
      refine Summable.of_norm_bounded hgeom fun ⟨a, b⟩ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_pos hz0, abs_of_pos hw0]
      exact mul_le_mul_of_nonneg_left (hA_bound a b) (by positivity)
    have hP_summ : Summable fun k : ℕ × ℕ ↦ (z ^ k.1 * w ^ k.2) • P k.1 k.2 := by
      refine Summable.of_norm_bounded hP fun ⟨a, b⟩ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
      calc |z| ^ a * |w| ^ b * ‖P a b‖ ≤ 1 ^ a * 1 ^ b * ‖P a b‖ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) hz_abs _)
                (pow_le_pow_left₀ (abs_nonneg _) hw_abs _) (by positivity) (by positivity))
              (norm_nonneg _)
        _ = ‖P a b‖ := by ring
    have hC_summ : Summable fun k : ℕ × ℕ ↦ (z ^ k.1 * w ^ k.2) • C k.1 k.2 := by
      refine Summable.of_norm_bounded hgeom fun ⟨a, b⟩ ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow, abs_of_pos hz0, abs_of_pos hw0]
      exact mul_le_mul_of_nonneg_left ((hC_le a b).trans (le_add_of_nonneg_left
        (tsum_nonneg fun _ ↦ norm_nonneg _))) (by positivity)
    have hdiff : (∑' k : ℕ × ℕ, (z ^ k.1 * w ^ k.2) • A k.1 k.2) = 0 := by
      have hsub : (fun k : ℕ × ℕ ↦ (z ^ k.1 * w ^ k.2) • A k.1 k.2) =
          fun k ↦ (z ^ k.1 * w ^ k.2) • P k.1 k.2 - (z ^ k.1 * w ^ k.2) • C k.1 k.2 := by
        funext ⟨a, b⟩; exact smul_sub _ _ _
      rw [hsub, hP_summ.tsum_sub hC_summ, hgen z w hz_abs hw_abs,
        genFun_binomial_expansion_from_moments B hz_abs hw_abs hB, sub_self]
    rw [hA_summ.tsum_prod, ← hA_summ.tsum_comm] at hdiff
    rw [← hdiff]; refine tsum_congr fun b ↦ ?_
    have hb_summ : Summable fun a : ℕ ↦ z ^ a • A a b := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one hz0.le (by linarith)).mul_right (MP + MB)) fun a ↦ ?_
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hz0]
      exact mul_le_mul_of_nonneg_left (hA_bound a b) (by positivity)
    rw [← hb_summ.tsum_const_smul (w ^ b)]
    exact tsum_congr fun a ↦ by simp only [smul_smul, mul_comm (w ^ b)]
  have hrow_zero : ∀ z : ℝ, 0 < z → z < 1 / 2 → (∑' a : ℕ, z ^ a • A a n) = 0 := by
    intro z hz0 hz1
    refine eq_zero_of_tsum_pow_smul_eq_zero (M := 2 * (MP + MB)) (ρ := 1 / 2)
      (by positivity) (by norm_num) (fun b ↦ ?_)
      (fun w hw0 hw1 ↦ hA_series z w hz0 hz1 hw0 hw1) n
    have hb_norm : Summable fun a : ℕ ↦ ‖z ^ a • A a b‖ := by
      refine Summable.of_norm_bounded
        ((summable_geometric_of_lt_one hz0.le (by linarith)).mul_right (MP + MB)) fun a ↦ ?_
      rw [norm_norm, norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hz0]
      exact mul_le_mul_of_nonneg_left (hA_bound a b) (by positivity)
    have h1z : (1 - z)⁻¹ ≤ 2 := by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith
    calc ‖∑' a : ℕ, z ^ a • A a b‖ ≤ ∑' a : ℕ, ‖z ^ a • A a b‖ := norm_tsum_le_tsum_norm hb_norm
      _ ≤ ∑' a : ℕ, z ^ a * (MP + MB) := hb_norm.tsum_le_tsum (fun a ↦ by
          rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hz0]
          exact mul_le_mul_of_nonneg_left (hA_bound a b) (by positivity))
          ((summable_geometric_of_lt_one hz0.le (by linarith)).mul_right (MP + MB))
      _ = (1 - z)⁻¹ * (MP + MB) := by
          rw [tsum_mul_right, tsum_geometric_of_lt_one hz0.le (by linarith)]
      _ ≤ 2 * (MP + MB) := mul_le_mul_of_nonneg_right h1z hM_nonneg
  exact sub_eq_zero.mp
    (eq_zero_of_tsum_pow_smul_eq_zero (ρ := 1 / 2) hM_nonneg (by norm_num)
      (fun a ↦ hA_bound a n) hrow_zero m)

end GeneratingFunctionAndReconstruction

end Papers.arxiv_2509_09122
