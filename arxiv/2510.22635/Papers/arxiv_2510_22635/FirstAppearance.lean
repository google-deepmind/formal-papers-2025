module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paul Alexander Bilokon, "A Sieve on
   Rational Imbalances and the First Appearance of Denominators", arXiv:2510.22635 (v2),
   https://arxiv.org/abs/2510.22635. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_22635.Basic
public import Mathlib.Order.Lattice.Nat

/-!
# Earliest Occurrence of a Denominator and the First Appearance Theorem

Formalization of Sections 4 and 5 (and the sample table in Appendix A) of Paul Alexander
Bilokon, *A Sieve on Rational Imbalances and the First Appearance of Denominators*
(`arXiv:2510.22635v2`), establishing the closed-form first-appearance indices $I(d)$,
the unit-fraction realization $1/d$ at the unique earliest occurrence, and the exact
ordering of distinct denominators $3, 2, 5, 7, 4, 9, 11, 6, \dots$ as a permutation
of $\mathbb{Z}_{\ge 2}$.

## Main declarations

* `Papers.arxiv_2510_22635.denominatorIndices`: the set of iteration indices $i(p,q)$
  at which reduced denominator $d$ appears.
* `Papers.arxiv_2510_22635.firstAppearanceIndex`: the first appearance index
  $I(d) = \inf \{i(p,q) : d(p,q) = d\}$.
* `Papers.arxiv_2510_22635.oddFirstIndex`, `Papers.arxiv_2510_22635.evenFirstIndex`:
  closed-form quadratic index expressions $(d^2 - 9)/8$ and $d(d+1)/2 - 2$.
* `Papers.arxiv_2510_22635.firstAppearance_unitFraction`:
  Theorem `\ref{thm:main}(1)`, proving that the earliest occurrence of $d \ge 2$ is uniquely
  realized by the unit fraction $1/d$.
* `Papers.arxiv_2510_22635.firstAppearanceIndex_eq`:
  Theorem `\ref{thm:main}(2)`, proving $I(d) = (d^2-9)/8$ for odd $d \ge 3$ and
  $I(d) = d(d+1)/2 - 2$ for even $d \ge 2$.
* `Papers.arxiv_2510_22635.firstAppearanceSeq`,
  `Papers.arxiv_2510_22635.firstAppearanceSeq_bijOn`:
  Theorem `\ref{thm:main}(3)`, realizing the ordered sequence of distinct denominators as a
  bijection $\mathbb{N} \to \{d \in \mathbb{N} : 2 \le d\}$.
* `Papers.arxiv_2510_22635.appendixA_sample_table`:
  verification of the 15-row sample table (`i = 0 .. 14`) in Appendix A.

## Source correspondence

* Section 4, Definition (First appearance index), `main__8_.tex:123-128`.
* Section 4.1–4.2, Odd and even denominators, `main__8_.tex:134-166`.
* Section 5, Theorem `\ref{thm:main}` (First Appearance of Denominators), `main__8_.tex:170-188`.
* Appendix A, Sample Table of the Imbalance Sieve, `main__8_.tex:297-327`.

## Formalization notes

* Theorem `\ref{thm:main}(3)` (`main__8_.tex:182-186`) states "As $d$ increases through
  $\mathbb{Z}_{>0}$, ... every positive integer occurs exactly once", whereas the theorem header
  (`d \ge 2`) and the displayed sequence `3, 2, 5, 7, 4, ...` exclude $d = 1$. Since
  $0 < \delta(p,q) < 1$ for all $p > q > 0$, we prove `no_denominator_eq_one` ($d(p,q) \ne 1$)
  and establish the bijection onto $\{d \in \mathbb{N} : 2 \le d\}$.
-/

public section

namespace Papers.arxiv_2510_22635

/-- The set of iteration indices $i(p,q)$ ($2 \le p$, $1 \le q < p$) whose reduced denominator
equals $d$. -/
def denominatorIndices (d : ℕ) : Set ℕ :=
  {n : ℕ | ∃ p q : ℕ, 2 ≤ p ∧ 1 ≤ q ∧ q < p ∧
    iterationIndex p q = n ∧ reducedDenominator (p : ℤ) (q : ℤ) = d}

theorem mem_denominatorIndices_iff {d n : ℕ} :
    n ∈ denominatorIndices d ↔
      ∃ p q : ℕ, 2 ≤ p ∧ 1 ≤ q ∧ q < p ∧
        iterationIndex p q = n ∧ reducedDenominator (p : ℤ) (q : ℤ) = d := by
  unfold denominatorIndices; rfl

/-- The first appearance index $I(d) = \inf \{i(p,q) : d(p,q) = d\}$. -/
noncomputable def firstAppearanceIndex (d : ℕ) : ℕ :=
  sInf (denominatorIndices d)

theorem firstAppearanceIndex_def (d : ℕ) :
    firstAppearanceIndex d = sInf (denominatorIndices d) := by
  unfold firstAppearanceIndex; rfl

/-- Upper bound $I(d) \le i(p,q)$ whenever $(p,q)$ is an admissible pair with reduced
denominator $d$. -/
theorem firstAppearanceIndex_le {d p q : ℕ} (hp : 2 ≤ p) (hq : 1 ≤ q) (hqp : q < p)
    (hden : reducedDenominator (p : ℤ) (q : ℤ) = d) :
    firstAppearanceIndex d ≤ iterationIndex p q := by
  rw [firstAppearanceIndex_def]
  exact Nat.sInf_le ⟨p, q, hp, hq, hqp, rfl, hden⟩

/-- Closed-form first appearance index $I_{\mathrm{odd}}(d) = (d^2 - 9)/8$ for odd $d$. -/
def oddFirstIndex (d : ℕ) : ℕ :=
  (d ^ 2 - 9) / 8

theorem oddFirstIndex_def (d : ℕ) : oddFirstIndex d = (d ^ 2 - 9) / 8 := by
  unfold oddFirstIndex; rfl

/-- Closed-form first appearance index $I_{\mathrm{even}}(d) = d(d+1)/2 - 2$ for even $d$. -/
def evenFirstIndex (d : ℕ) : ℕ :=
  d * (d + 1) / 2 - 2

theorem evenFirstIndex_def (d : ℕ) : evenFirstIndex d = d * (d + 1) / 2 - 2 := by
  unfold evenFirstIndex; rfl

/-- Canonical witness pair $((d+1)/2, (d-1)/2)$ for an odd denominator $d \ge 3$. -/
def oddWitnessPair (d : ℕ) : ℕ × ℕ :=
  ((d + 1) / 2, (d - 1) / 2)

theorem oddWitnessPair_def (d : ℕ) : oddWitnessPair d = ((d + 1) / 2, (d - 1) / 2) := by
  unfold oddWitnessPair; rfl

/-- Canonical witness pair $(d+1, d-1)$ for an even denominator $d \ge 2$. -/
def evenWitnessPair (d : ℕ) : ℕ × ℕ :=
  (d + 1, d - 1)

theorem evenWitnessPair_def (d : ℕ) : evenWitnessPair d = (d + 1, d - 1) := by
  unfold evenWitnessPair; rfl

/-- Canonical earliest-occurrence pair $(p_0(d), q_0(d))$ for $d \ge 2$. -/
def firstWitnessPair (d : ℕ) : ℕ × ℕ :=
  if Odd d then oddWitnessPair d else evenWitnessPair d

theorem firstWitnessPair_def (d : ℕ) :
    firstWitnessPair d = if Odd d then oddWitnessPair d else evenWitnessPair d := by
  unfold firstWitnessPair; rfl

/-- Divisibility $8 \mid d^2 - 9$ for every odd $d \ge 3$. -/
theorem eight_dvd_sq_sub_nine {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    8 ∣ d ^ 2 - 9 := by
  rcases hodd with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  refine ⟨k * (k + 1) / 2 - 1, ?_⟩
  have h2 : 2 ∣ k * (k + 1) := by
    rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · exact ⟨m * (2 * m + 1), by ring⟩
    · exact ⟨(2 * m + 1) * (m + 1), by ring⟩
  have hk2 : 2 ≤ k * (k + 1) := by
    have : 1 * 2 ≤ k * (k + 1) := Nat.mul_le_mul hk (by omega)
    omega
  have hsq : (2 * k + 1) ^ 2 - 9 = 4 * (k * (k + 1) - 2) := by
    zify [show 9 ≤ (2 * k + 1) ^ 2 by nlinarith, hk2]
    ring
  omega

/-- Factorization $I_{\mathrm{odd}}(d) = (p - 2)(p + 1)/2$ where $p = (d + 1)/2$ for odd
$d \ge 3$. -/
theorem oddFirstIndex_factorization {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    let p := (d + 1) / 2
    oddFirstIndex d = (p - 2) * (p + 1) / 2 := by
  dsimp only
  rw [oddFirstIndex_def]
  rcases hodd with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have hp : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  rw [hp]
  have hs1 : k + 1 - 2 = k - 1 := by omega
  have hs2 : k + 1 + 1 = k + 2 := by omega
  rw [hs1, hs2]
  rcases eight_dvd_sq_sub_nine hd ⟨k, rfl⟩ with ⟨q, hq⟩
  have halg : (2 * k + 1) ^ 2 - 9 = 4 * ((k - 1) * (k + 2)) := by
    zify [hk, show 9 ≤ (2 * k + 1) ^ 2 by nlinarith]
    ring
  omega

/-- Reduced denominator of a unit fraction `1 / (d : ℚ)` is `d` for `0 < d`. -/
theorem reducedDenominator_one_div {p q : ℤ} {d : ℕ} (hd : 0 < d)
    (himb : imbalance p q = 1 / (d : ℚ)) :
    reducedDenominator p q = d := by
  rw [reducedDenominator_def]
  have h1 : (1 : ℚ) / (d : ℚ) = ((1 : ℤ) : ℚ) / ((d : ℤ) : ℚ) := by push_cast; rfl
  rw [himb, h1]
  have hden := Rat.den_div_eq_of_coprime (a := 1) (b := (d : ℤ))
    (by exact_mod_cast hd) (by simp)
  exact_mod_cast hden

/-- Properties of the canonical odd witness pair $((d+1)/2, (d-1)/2)$ for odd $d \ge 3$. -/
theorem oddWitnessPair_spec {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    let pq := oddWitnessPair d
    2 ≤ pq.1 ∧ 1 ≤ pq.2 ∧ pq.2 < pq.1 ∧
      imbalance (pq.1 : ℤ) (pq.2 : ℤ) = 1 / (d : ℚ) ∧
      reducedDenominator (pq.1 : ℤ) (pq.2 : ℤ) = d ∧
      iterationIndex pq.1 pq.2 = oddFirstIndex d := by
  rw [oddWitnessPair_def]
  dsimp only
  rcases hodd with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have hp : (2 * k + 1 + 1) / 2 = k + 1 := by omega
  have hq : (2 * k + 1 - 1) / 2 = k := by omega
  rw [hp, hq]
  have himb : imbalance ((k + 1 : ℕ) : ℤ) (k : ℤ) = 1 / ((2 * k + 1 : ℕ) : ℚ) := by
    rw [imbalance_def]
    push_cast
    have hnum : (k : ℚ) + 1 - (k : ℚ) = 1 := by ring
    have hden : (k : ℚ) + 1 + (k : ℚ) = 2 * (k : ℚ) + 1 := by ring
    rw [hnum, hden]
  have hden : reducedDenominator ((k + 1 : ℕ) : ℤ) (k : ℤ) = 2 * k + 1 :=
    reducedDenominator_one_div (by omega) himb
  have hidx : iterationIndex (k + 1) k = oddFirstIndex (2 * k + 1) := by
    rw [iterationIndex_def, oddFirstIndex_def]
    have hs1 : k + 1 - 2 = k - 1 := by omega
    have hs2 : k + 1 - 1 = k := by omega
    rw [hs1, hs2]
    have hdvd2 := two_dvd_sub_two_mul_sub_one (k + 1)
    rw [hs1, hs2] at hdvd2
    have hdvd8 := eight_dvd_sq_sub_nine hd ⟨k, rfl⟩
    have halg : 4 * ((k - 1) * k) + 8 * (k - 1) = (2 * k + 1) ^ 2 - 9 := by
      zify [hk, show 9 ≤ (2 * k + 1) ^ 2 by nlinarith]
      ring
    omega
  exact ⟨by omega, hk, by omega, himb, hden, hidx⟩

/-- Properties of the canonical even witness pair $(d+1, d-1)$ for even $d \ge 2$. -/
theorem evenWitnessPair_spec {d : ℕ} (hd : 2 ≤ d) (heven : Even d) :
    let pq := evenWitnessPair d
    2 ≤ pq.1 ∧ 1 ≤ pq.2 ∧ pq.2 < pq.1 ∧
      imbalance (pq.1 : ℤ) (pq.2 : ℤ) = 1 / (d : ℚ) ∧
      reducedDenominator (pq.1 : ℤ) (pq.2 : ℤ) = d ∧
      iterationIndex pq.1 pq.2 = evenFirstIndex d := by
  rw [evenWitnessPair_def]
  dsimp only
  rcases heven with ⟨k, rfl⟩
  have hk : 1 ≤ k := by omega
  have himb : imbalance ((k + k + 1 : ℕ) : ℤ) ((k + k - 1 : ℕ) : ℤ) =
      1 / ((k + k : ℕ) : ℚ) := by
    rw [imbalance_def]
    have hsub : (((k + k + 1 : ℕ) : ℤ) - ((k + k - 1 : ℕ) : ℤ)) = 2 := by omega
    have hadd : (((k + k + 1 : ℕ) : ℤ) + ((k + k - 1 : ℕ) : ℤ)) = 2 * ((k + k : ℕ) : ℤ) := by
      omega
    rw [hsub, hadd]
    push_cast
    have hne : (2 : ℚ) ≠ 0 := by norm_num
    rw [div_eq_div_iff (by positivity) (by positivity)]
    ring
  have hden : reducedDenominator ((k + k + 1 : ℕ) : ℤ) ((k + k - 1 : ℕ) : ℤ) = k + k :=
    reducedDenominator_one_div (by omega) himb
  have hidx : iterationIndex (k + k + 1) (k + k - 1) = evenFirstIndex (k + k) := by
    rw [iterationIndex_def, evenFirstIndex_def]
    have hs1 : k + k + 1 - 2 = k + k - 1 := by omega
    have hs2 : k + k + 1 - 1 = k + k := by omega
    have hs3 : k + k - 1 - 1 = k + k - 2 := by omega
    rw [hs1, hs2, hs3]
    have hdvd₁ := two_dvd_sub_two_mul_sub_one (k + k + 1)
    rw [hs1, hs2] at hdvd₁
    have hdvd₂ : 2 ∣ (k + k) * (k + k + 1) := ⟨k * (k + k + 1), by ring⟩
    have halg1 : (k + k - 1) * (k + k) + 2 * (k + k - 2) + 4 = (k + k) * (k + k + 1) := by
      zify [show 1 ≤ k + k by omega, show 2 ≤ k + k by omega]
      ring
    omega
  exact ⟨by omega, by omega, by omega, himb, hden, hidx⟩

/-- **Unique minimality of `firstWitnessPair d`**: Among all admissible pairs `(p, q)` with
`reducedDenominator p q = d` (`d ≥ 2`), `firstWitnessPair d` uniquely minimizes `iterationIndex`. -/
theorem firstWitnessPair_unique_minimal {d p q : ℕ} (hd : 2 ≤ d)
    (hp : 2 ≤ p) (hq : 1 ≤ q) (hqp : q < p)
    (hden : reducedDenominator (p : ℤ) (q : ℤ) = d) :
    iterationIndex (firstWitnessPair d).1 (firstWitnessPair d).2 ≤ iterationIndex p q ∧
      (iterationIndex (firstWitnessPair d).1 (firstWitnessPair d).2 = iterationIndex p q ↔
        (p, q) = firstWitnessPair d) := by
  have hq_z : (0 : ℤ) < (q : ℤ) := by omega
  have hqp_z : (q : ℤ) < (p : ℤ) := by omega
  set g : ℕ := Int.gcd ((p : ℤ) + (q : ℤ)) ((p : ℤ) - (q : ℤ))
  set a : ℤ := reducedNumerator (p : ℤ) (q : ℤ)
  have ha_pos : 1 ≤ a := reducedNumerator_pos hq_z hqp_z
  have hcop_ad : Nat.Coprime a.natAbs d := by
    simpa [a, hden] using reducedNumerator_coprime_reducedDenominator (p : ℤ) (q : ℤ)
  have hg_sub : (g : ℤ) * a = (p : ℤ) - (q : ℤ) := gcd_mul_reducedNumerator hq_z hqp_z
  have hg_sum : (g : ℤ) * (d : ℤ) = (p : ℤ) + (q : ℤ) := by
    simpa [hden] using gcd_mul_reducedDenominator hq_z hqp_z
  have hg_pos : 1 ≤ g := by
    by_contra h0
    have hg0 : (g : ℤ) = 0 := by omega
    rw [hg0, zero_mul] at hg_sum
    omega
  have h2p : 2 * (p : ℤ) = (g : ℤ) * ((d : ℤ) + a) := by
    have : 2 * (p : ℤ) = ((p : ℤ) + (q : ℤ)) + ((p : ℤ) - (q : ℤ)) := by ring
    rw [this, ← hg_sum, ← hg_sub]
    ring
  have h2q : 2 * (q : ℤ) = (g : ℤ) * ((d : ℤ) - a) := by
    have : 2 * (q : ℤ) = ((p : ℤ) + (q : ℤ)) - ((p : ℤ) - (q : ℤ)) := by ring
    rw [this, ← hg_sum, ← hg_sub]
    ring
  rw [firstWitnessPair_def]
  rcases Nat.even_or_odd d with heven | hodd
  · rw [ite_eq_right (Nat.not_odd_iff_even.mpr heven)]
    have hg_ge2 : 2 ≤ g := by
      by_contra hlt2
      have hg1 : g = 1 := by omega
      have hg1z : (g : ℤ) = 1 := by exact_mod_cast hg1
      rw [hg1z, one_mul] at h2p
      rcases heven with ⟨k, rfl⟩
      have ha_even : 2 ∣ a.natAbs := by omega
      have hd_even : 2 ∣ (k + k) := ⟨k, by ring⟩
      have hdvd_gcd : 2 ∣ Nat.gcd a.natAbs (k + k) := Nat.dvd_gcd ha_even hd_even
      rw [hcop_ad.gcd_eq_one] at hdvd_gcd
      omega
    have hp0_le : d + 1 ≤ p := by
      have : 2 * ((d : ℤ) + 1) ≤ (g : ℤ) * ((d : ℤ) + a) := by nlinarith
      omega
    have hspec := evenWitnessPair_spec hd heven
    rw [evenWitnessPair_def] at hspec ⊢
    dsimp only at hspec ⊢
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le hp0_le with rfl | hp_gt
      · have hga : (g : ℤ) * ((d : ℤ) + a) = 2 * ((d : ℤ) + 1) := by omega
        have hg2 : g = 2 := by nlinarith
        have ha1 : a = 1 := by nlinarith
        have hg2z : (g : ℤ) = 2 := by exact_mod_cast hg2
        rw [hg2z] at hg_sum
        have hq_eq : q = d - 1 := by omega
        rw [hq_eq]
      · exact le_of_lt (iterationIndex_strictMono (by omega) (by omega) hq hqp (Or.inl hp_gt))
    · constructor
      · intro hidx_eq
        have heq_pair := iterationIndex_inj (by omega) (by omega) hq hqp hidx_eq
        exact Prod.ext heq_pair.1.symm heq_pair.2.symm
      · intro hpq_eq
        cases hpq_eq
        rfl
  · rw [ite_eq_left hodd]
    have hp0_le : (d + 1) / 2 ≤ p := by
      have : (d : ℤ) + 1 ≤ (g : ℤ) * ((d : ℤ) + a) := by nlinarith
      omega
    rcases hodd with ⟨k, rfl⟩
    have hd3 : 3 ≤ 2 * k + 1 := by omega
    have hspec := oddWitnessPair_spec hd3 ⟨k, rfl⟩
    rw [oddWitnessPair_def] at hspec ⊢
    dsimp only at hspec ⊢
    have hp_val : (2 * k + 1 + 1) / 2 = k + 1 := by omega
    have hq_val : (2 * k + 1 - 1) / 2 = k := by omega
    rw [hp_val, hq_val] at hspec ⊢
    refine ⟨?_, ?_⟩
    · rcases eq_or_lt_of_le (show k + 1 ≤ p by omega) with rfl | hp_gt
      · have hga : (g : ℤ) * ((2 * k + 1 : ℕ) + a) = 2 * ((k + 1 : ℕ) : ℤ) := by omega
        push_cast at hga
        have hg1 : g = 1 := by nlinarith
        have ha1 : a = 1 := by nlinarith
        have hg1z : (g : ℤ) = 1 := by exact_mod_cast hg1
        rw [hg1z] at hg_sum
        have hq_eq : q = k := by omega
        rw [hq_eq]
      · exact le_of_lt (iterationIndex_strictMono (by omega) (by omega) hq hqp (Or.inl hp_gt))
    · constructor
      · intro hidx_eq
        have heq_pair := iterationIndex_inj (by omega) (by omega) hq hqp hidx_eq
        exact Prod.ext heq_pair.1.symm heq_pair.2.symm
      · intro hpq_eq
        cases hpq_eq
        rfl

/-- Summary of admissibility, unit-fraction value `1 / d`, reduced denominator `d`, and
index formula for `firstWitnessPair d` (`d ≥ 2`). -/
theorem firstWitnessPair_spec {d : ℕ} (hd : 2 ≤ d) :
    let pq := firstWitnessPair d
    2 ≤ pq.1 ∧ 1 ≤ pq.2 ∧ pq.2 < pq.1 ∧
      imbalance (pq.1 : ℤ) (pq.2 : ℤ) = 1 / (d : ℚ) ∧
      reducedDenominator (pq.1 : ℤ) (pq.2 : ℤ) = d ∧
      iterationIndex pq.1 pq.2 = if Odd d then oddFirstIndex d else evenFirstIndex d := by
  rw [firstWitnessPair_def]
  rcases Nat.even_or_odd d with heven | hodd
  · have hno : ¬ Odd d := Nat.not_odd_iff_even.mpr heven
    rw [ite_eq_right hno, ite_eq_right hno]
    exact evenWitnessPair_spec hd heven
  · rw [ite_eq_left hodd, ite_eq_left hodd]
    have hd3 : 3 ≤ d := by
      rcases hodd with ⟨k, rfl⟩
      omega
    exact oddWitnessPair_spec hd3 hodd

theorem firstWitnessPair_mem_denominatorIndices {d : ℕ} (hd : 2 ≤ d) :
    iterationIndex (firstWitnessPair d).1 (firstWitnessPair d).2 ∈ denominatorIndices d := by
  have hspec := firstWitnessPair_spec hd
  exact ⟨(firstWitnessPair d).1, (firstWitnessPair d).2,
    hspec.1, hspec.2.1, hspec.2.2.1, rfl, hspec.2.2.2.2.1⟩

/-- **Theorem (`\ref{thm:main}`, part 2)**: For every integer $d \ge 2$,
$I(d) = (d^2 - 9)/8$ if $d$ is odd and $I(d) = d(d+1)/2 - 2$ if $d$ is even. -/
theorem firstAppearanceIndex_eq {d : ℕ} (hd : 2 ≤ d) :
    firstAppearanceIndex d =
      if Odd d then (d ^ 2 - 9) / 8 else d * (d + 1) / 2 - 2 := by
  have hmem := firstWitnessPair_mem_denominatorIndices hd
  have hspec := firstWitnessPair_spec hd
  have hle : firstAppearanceIndex d ≤
      iterationIndex (firstWitnessPair d).1 (firstWitnessPair d).2 :=
    Nat.sInf_le hmem
  have hge : iterationIndex (firstWitnessPair d).1 (firstWitnessPair d).2 ≤
      firstAppearanceIndex d := by
    refine le_csInf ⟨_, hmem⟩ ?_
    rintro n ⟨p, q, hp, hq, hqp, rfl, hden⟩
    exact (firstWitnessPair_unique_minimal hd hp hq hqp hden).1
  have heq : firstAppearanceIndex d =
      iterationIndex (firstWitnessPair d).1 (firstWitnessPair d).2 :=
    le_antisymm hle hge
  rw [heq, hspec.2.2.2.2.2, oddFirstIndex_def, evenFirstIndex_def]

theorem firstAppearanceIndex_of_odd {d : ℕ} (hd : 3 ≤ d) (hodd : Odd d) :
    firstAppearanceIndex d = (d ^ 2 - 9) / 8 := by
  rw [firstAppearanceIndex_eq (by omega), ite_eq_left hodd]

theorem firstAppearanceIndex_of_even {d : ℕ} (hd : 2 ≤ d) (heven : Even d) :
    firstAppearanceIndex d = d * (d + 1) / 2 - 2 := by
  rw [firstAppearanceIndex_eq hd, ite_eq_right (Nat.not_odd_iff_even.mpr heven)]

/-- **Theorem (`\ref{thm:main}`, part 1)**: For every integer $d \ge 2$, the earliest pair
with reduced denominator $d$ is uniquely `firstWitnessPair d`, and its imbalance is the unit
fraction $1/d$. -/
theorem firstAppearance_unitFraction {d : ℕ} (hd : 2 ≤ d) :
    firstAppearanceIndex d ∈ denominatorIndices d ∧
      imbalance ((firstWitnessPair d).1 : ℤ) ((firstWitnessPair d).2 : ℤ) = 1 / (d : ℚ) ∧
      ∀ p q : ℕ, 2 ≤ p → 1 ≤ q → q < p →
        reducedDenominator (p : ℤ) (q : ℤ) = d →
        iterationIndex p q = firstAppearanceIndex d →
        (p, q) = firstWitnessPair d ∧ imbalance (p : ℤ) (q : ℤ) = 1 / (d : ℚ) := by
  have hspec := firstWitnessPair_spec hd
  have hidx : firstAppearanceIndex d =
      iterationIndex (firstWitnessPair d).1 (firstWitnessPair d).2 := by
    rw [firstAppearanceIndex_eq hd, hspec.2.2.2.2.2, oddFirstIndex_def, evenFirstIndex_def]
  refine ⟨?_, hspec.2.2.2.1, ?_⟩
  · rw [hidx]
    exact firstWitnessPair_mem_denominatorIndices hd
  · intro p q hp hq hqp hden hiter
    rw [hidx] at hiter
    have hpq := (firstWitnessPair_unique_minimal hd hp hq hqp hden).2.mp hiter.symm
    have hp1 : p = (firstWitnessPair d).1 := congrArg Prod.fst hpq
    have hq1 : q = (firstWitnessPair d).2 := congrArg Prod.snd hpq
    refine ⟨hpq, ?_⟩
    rw [hp1, hq1]
    exact hspec.2.2.2.1

/-- `firstAppearanceIndex d` is the least element (`IsLeast`) of `denominatorIndices d`
for every `d ≥ 2`. -/
theorem isLeast_denominatorIndices_firstAppearanceIndex {d : ℕ} (hd : 2 ≤ d) :
    IsLeast (denominatorIndices d) (firstAppearanceIndex d) := by
  refine ⟨(firstAppearance_unitFraction hd).1, ?_⟩
  rintro n ⟨p, q, hp, hq, hqp, rfl, hden⟩
  exact firstAppearanceIndex_le hp hq hqp hden

/-- `1` never occurs as a reduced denominator for any $p > q > 0$. -/
theorem no_denominator_eq_one {p q : ℤ} (hq : 0 < q) (hqp : q < p) :
    reducedDenominator p q ≠ 1 := by
  have h := two_le_reducedDenominator hq hqp
  omega

/-- The ordered sequence of distinct reduced denominators as they first appear in the sieve:
`3, 2, 5, 7, 4, 9, 11, 6, 13, 15, 8, 17, 19, 10, 21, 23, 12, ...`. -/
def firstAppearanceSeq : ℕ → ℕ
  | 0 => 3
  | n + 1 =>
    match n % 3 with
    | 0 => 2 * (n / 3 + 1)
    | 1 => 4 * (n / 3) + 5
    | _ => 4 * (n / 3) + 7

theorem firstAppearanceSeq_zero : firstAppearanceSeq 0 = 3 := by
  unfold firstAppearanceSeq; rfl

theorem firstAppearanceSeq_three_mul_add_one (m : ℕ) :
    firstAppearanceSeq (3 * m + 1) = 2 * (m + 1) := by
  unfold firstAppearanceSeq
  have hmod : (3 * m) % 3 = 0 := by omega
  have hdiv : (3 * m) / 3 = m := by omega
  simp [hmod, hdiv]

theorem firstAppearanceSeq_three_mul_add_two (m : ℕ) :
    firstAppearanceSeq (3 * m + 2) = 4 * m + 5 := by
  unfold firstAppearanceSeq
  have hmod : (3 * m + 1) % 3 = 1 := by omega
  have hdiv : (3 * m + 1) / 3 = m := by omega
  simp [hmod, hdiv]

theorem firstAppearanceSeq_three_mul_add_three (m : ℕ) :
    firstAppearanceSeq (3 * m + 3) = 4 * m + 7 := by
  unfold firstAppearanceSeq
  have hmod : (3 * m + 2) % 3 = 2 := by omega
  have hdiv : (3 * m + 2) / 3 = m := by omega
  simp [hmod, hdiv]

theorem two_le_firstAppearanceSeq (n : ℕ) : 2 ≤ firstAppearanceSeq n := by
  cases n with
  | zero =>
    rw [firstAppearanceSeq_zero]
    omega
  | succ k =>
    obtain ⟨m, rfl | rfl | rfl⟩ : ∃ m, k = 3 * m ∨ k = 3 * m + 1 ∨ k = 3 * m + 2 :=
      ⟨k / 3, by omega⟩
    · rw [firstAppearanceSeq_three_mul_add_one]; omega
    · rw [show 3 * m + 1 + 1 = 3 * m + 2 by ring, firstAppearanceSeq_three_mul_add_two]; omega
    · rw [show 3 * m + 2 + 1 = 3 * m + 3 by ring, firstAppearanceSeq_three_mul_add_three]; omega

/-- Quadratic formula for `firstAppearanceIndex` on each residue class modulo `3` of
`firstAppearanceSeq`. -/
theorem firstAppearanceIndex_firstAppearanceSeq_blocks (m : ℕ) :
    firstAppearanceIndex 3 = 0 ∧
      firstAppearanceIndex (2 * (m + 1)) = 2 * m ^ 2 + 5 * m + 1 ∧
      firstAppearanceIndex (4 * m + 5) = 2 * m ^ 2 + 5 * m + 2 ∧
      firstAppearanceIndex (4 * m + 7) = 2 * m ^ 2 + 7 * m + 5 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [firstAppearanceIndex_of_odd (by omega) ⟨1, by ring⟩]
    norm_num
  · rw [firstAppearanceIndex_of_even (by omega) ⟨m + 1, by ring⟩]
    have hdvd : 2 ∣ (2 * (m + 1)) * (2 * (m + 1) + 1) := ⟨(m + 1) * (2 * (m + 1) + 1), by ring⟩
    have halg : (2 * (m + 1)) * (2 * (m + 1) + 1) = 2 * (2 * m ^ 2 + 5 * m + 3) := by ring
    omega
  · rw [firstAppearanceIndex_of_odd (by omega) ⟨2 * m + 2, by ring⟩]
    have hge9 : 9 ≤ (4 * m + 5) ^ 2 := by
      have hm : 0 ≤ m := Nat.zero_le m
      nlinarith
    have halg : (4 * m + 5) ^ 2 - 9 = 8 * (2 * m ^ 2 + 5 * m + 2) := by
      zify [hge9]
      ring
    omega
  · rw [firstAppearanceIndex_of_odd (by omega) ⟨2 * m + 3, by ring⟩]
    have hge9 : 9 ≤ (4 * m + 7) ^ 2 := by
      have hm : 0 ≤ m := Nat.zero_le m
      nlinarith
    have halg : (4 * m + 7) ^ 2 - 9 = 8 * (2 * m ^ 2 + 7 * m + 5) := by
      zify [hge9]
      ring
    omega

/-- **Theorem (`\ref{thm:main}`, part 3a)**: `firstAppearanceSeq` is strictly increasing with
respect to `firstAppearanceIndex`, i.e., it lists the denominators in exact order of their
first appearance in the sieve. -/
theorem firstAppearanceSeq_strictMono_index :
    StrictMono (fun n ↦ firstAppearanceIndex (firstAppearanceSeq n)) := by
  refine strictMono_nat_of_lt_succ ?_
  intro n
  cases n with
  | zero =>
    have h0 := (firstAppearanceIndex_firstAppearanceSeq_blocks 0).1
    have h1 := (firstAppearanceIndex_firstAppearanceSeq_blocks 0).2.1
    rw [firstAppearanceSeq_zero, show (0 + 1 : ℕ) = 3 * 0 + 1 by rfl,
      firstAppearanceSeq_three_mul_add_one]
    omega
  | succ k =>
    obtain ⟨m, rfl | rfl | rfl⟩ : ∃ m, k = 3 * m ∨ k = 3 * m + 1 ∨ k = 3 * m + 2 :=
      ⟨k / 3, by omega⟩
    · have hb := firstAppearanceIndex_firstAppearanceSeq_blocks m
      rw [firstAppearanceSeq_three_mul_add_one,
        show 3 * m + 1 + 1 = 3 * m + 2 by ring, firstAppearanceSeq_three_mul_add_two]
      omega
    · have hb := firstAppearanceIndex_firstAppearanceSeq_blocks m
      rw [show 3 * m + 1 + 1 = 3 * m + 2 by ring, firstAppearanceSeq_three_mul_add_two,
        show 3 * m + 2 + 1 = 3 * m + 3 by ring, firstAppearanceSeq_three_mul_add_three]
      omega
    · have hb := firstAppearanceIndex_firstAppearanceSeq_blocks m
      have hb' := firstAppearanceIndex_firstAppearanceSeq_blocks (m + 1)
      rw [show 3 * m + 2 + 1 = 3 * m + 3 by ring, firstAppearanceSeq_three_mul_add_three,
        show 3 * m + 3 + 1 = 3 * (m + 1) + 1 by ring, firstAppearanceSeq_three_mul_add_one]
      have halg : 2 * (m + 1) ^ 2 + 5 * (m + 1) + 1 = 2 * m ^ 2 + 9 * m + 8 := by ring
      omega

/-- **Theorem (`\ref{thm:main}`, part 3b)**: `firstAppearanceSeq` is a bijection from `ℕ` onto
`{d : ℕ | 2 ≤ d}`, so every integer $d \ge 2$ occurs as a reduced denominator and appears
in `firstAppearanceSeq` exactly once. -/
theorem firstAppearanceSeq_bijOn :
    Set.BijOn firstAppearanceSeq Set.univ {d : ℕ | 2 ≤ d} := by
  refine ⟨fun n _ ↦ two_le_firstAppearanceSeq n, ?_, ?_⟩
  · intro n₁ _ n₂ _ heq
    by_contra hne
    rcases lt_trichotomy n₁ n₂ with hlt | rfl | hgt
    · exact Nat.ne_of_lt (firstAppearanceSeq_strictMono_index hlt)
        (congrArg firstAppearanceIndex heq)
    · exact hne rfl
    · exact Nat.ne_of_gt (firstAppearanceSeq_strictMono_index hgt)
        (congrArg firstAppearanceIndex heq)
  · intro d hd
    rw [Set.mem_ofPred_eq] at hd
    rcases Nat.even_or_odd d with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · refine ⟨3 * (k - 1) + 1, Set.mem_univ _, ?_⟩
      rw [firstAppearanceSeq_three_mul_add_one]
      omega
    · rcases eq_or_lt_of_le (show 1 ≤ k by omega) with rfl | hk2
      · exact ⟨0, Set.mem_univ _, firstAppearanceSeq_zero⟩
      · rcases Nat.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
        · refine ⟨3 * (m - 1) + 2, Set.mem_univ _, ?_⟩
          rw [firstAppearanceSeq_three_mul_add_two]
          omega
        · refine ⟨3 * (m - 1) + 3, Set.mem_univ _, ?_⟩
          rw [firstAppearanceSeq_three_mul_add_three]
          omega

/-- Explicit refutation of the `d ∈ ℤ_{>0}` phrasing in Theorem `\ref{thm:main}`(3)
(`main__8_.tex:182-186`): `firstAppearanceSeq` is not a bijection onto `{d : ℕ | 0 < d}`
because `1` never occurs (`2 ≤ firstAppearanceSeq n` for all `n`). -/
theorem not_bijOn_firstAppearanceSeq_pos :
    ¬ Set.BijOn firstAppearanceSeq Set.univ {d : ℕ | 0 < d} := by
  intro hbij
  rcases hbij.surjOn (by decide : (1 : ℕ) ∈ {d : ℕ | 0 < d}) with ⟨n, -, hn⟩
  have h2 := two_le_firstAppearanceSeq n
  omega

/-- No enumeration of admissible pairs `(p, q)` (`2 ≤ p`, `1 ≤ q < p`) can surject onto
`{d : ℕ | 0 < d}` via `reducedDenominator`, since `1` never occurs. -/
theorem not_exists_surj_admissible_denominators_pos :
    ¬ ∃ seq : ℕ → ℕ × ℕ,
      (∀ n, 2 ≤ (seq n).1 ∧ 1 ≤ (seq n).2 ∧ (seq n).2 < (seq n).1) ∧
      Set.SurjOn (fun n ↦ reducedDenominator ((seq n).1 : ℤ) ((seq n).2 : ℤ))
        Set.univ {d : ℕ | 0 < d} := by
  rintro ⟨seq, hadm, hsurj⟩
  rcases hsurj (by decide : (1 : ℕ) ∈ {d : ℕ | 0 < d}) with ⟨n, -, hn⟩
  exact no_denominator_eq_one (by exact_mod_cast (hadm n).2.1)
    (by exact_mod_cast (hadm n).2.2) hn

/-- Verification of the first 17 terms of the first-appearance denominator sequence
(`main__8_.tex:184` and `main__8_.tex:325`). -/
theorem firstAppearanceSeq_prefix :
    (List.range 17).map firstAppearanceSeq =
      [3, 2, 5, 7, 4, 9, 11, 6, 13, 15, 8, 17, 19, 10, 21, 23, 12] := by
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append]
  rw [firstAppearanceSeq_zero,
    show (1 : ℕ) = 3 * 0 + 1 by rfl, firstAppearanceSeq_three_mul_add_one,
    show (2 : ℕ) = 3 * 0 + 2 by rfl, firstAppearanceSeq_three_mul_add_two,
    show (3 : ℕ) = 3 * 0 + 3 by rfl, firstAppearanceSeq_three_mul_add_three,
    show (4 : ℕ) = 3 * 1 + 1 by rfl, firstAppearanceSeq_three_mul_add_one,
    show (5 : ℕ) = 3 * 1 + 2 by rfl, firstAppearanceSeq_three_mul_add_two,
    show (6 : ℕ) = 3 * 1 + 3 by rfl, firstAppearanceSeq_three_mul_add_three,
    show (7 : ℕ) = 3 * 2 + 1 by rfl, firstAppearanceSeq_three_mul_add_one,
    show (8 : ℕ) = 3 * 2 + 2 by rfl, firstAppearanceSeq_three_mul_add_two,
    show (9 : ℕ) = 3 * 2 + 3 by rfl, firstAppearanceSeq_three_mul_add_three,
    show (10 : ℕ) = 3 * 3 + 1 by rfl, firstAppearanceSeq_three_mul_add_one,
    show (11 : ℕ) = 3 * 3 + 2 by rfl, firstAppearanceSeq_three_mul_add_two,
    show (12 : ℕ) = 3 * 3 + 3 by rfl, firstAppearanceSeq_three_mul_add_three,
    show (13 : ℕ) = 3 * 4 + 1 by rfl, firstAppearanceSeq_three_mul_add_one,
    show (14 : ℕ) = 3 * 4 + 2 by rfl, firstAppearanceSeq_three_mul_add_two,
    show (15 : ℕ) = 3 * 4 + 3 by rfl, firstAppearanceSeq_three_mul_add_three,
    show (16 : ℕ) = 3 * 5 + 1 by rfl, firstAppearanceSeq_three_mul_add_one]

/-- Verification of the 15 rows (`i = 0 .. 14`) in Appendix A (`main__8_.tex:303-317`). -/
theorem appendixA_sample_table :
    (List.range 15).map (fun i ↦
      let pq := sievePairOfIndex i
      (i, pq.1, pq.2, imbalance (pq.1 : ℤ) (pq.2 : ℤ),
        reducedDenominator (pq.1 : ℤ) (pq.2 : ℤ))) =
    [ (0, 2, 1, 1 / 3, 3),
      (1, 3, 1, 1 / 2, 2),
      (2, 3, 2, 1 / 5, 5),
      (3, 4, 1, 3 / 5, 5),
      (4, 4, 2, 1 / 3, 3),
      (5, 4, 3, 1 / 7, 7),
      (6, 5, 1, 2 / 3, 3),
      (7, 5, 2, 3 / 7, 7),
      (8, 5, 3, 1 / 4, 4),
      (9, 5, 4, 1 / 9, 9),
      (10, 6, 1, 5 / 7, 7),
      (11, 6, 2, 1 / 2, 2),
      (12, 6, 3, 1 / 3, 3),
      (13, 6, 4, 1 / 5, 5),
      (14, 6, 5, 1 / 11, 11) ] := by
  simp only [List.range_succ, List.range_zero, List.map_cons, List.map_nil,
    List.nil_append, List.cons_append, sievePairOfIndex_zero, sievePairOfIndex_succ]
  norm_num [imbalance_apply, reducedDenominator_eq_div_gcd]
  decide

end Papers.arxiv_2510_22635
