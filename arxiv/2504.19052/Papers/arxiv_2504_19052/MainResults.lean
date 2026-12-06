module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, "On the Largest Prime factor
   of the $k$-generalized Pell numbers", arXiv:2504.19052 (v1), https://arxiv.org/abs/2504.19052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Int.KPell
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Papers.arxiv_2504_19052.KPellIdentities

import Papers.arxiv_2504_19052.FiniteSearch
import Papers.arxiv_2504_19052.LargeKReduction
import Papers.arxiv_2504_19052.Section3Bounds
import Papers.arxiv_2504_19052.SmallKReductionPart1
import Papers.arxiv_2504_19052.SmallKReductionPart2
import Papers.arxiv_2504_19052.SmallKReductionPart3
import Papers.arxiv_2504_19052.SmallKReductionPart4
import Papers.arxiv_2504_19052.SmallKReductionPart5
import Papers.arxiv_2504_19052.SmallKReductionPart6
import Papers.arxiv_2504_19052.SmallKReductionPart7
import Papers.arxiv_2504_19052.SmoothFibonacci

/-!
# Main Theorems (Theorems 1.1 and 1.2) for $k$-Generalized Pell Numbers

Assembles the full proof of Theorem 1.2 (`\label{1.2p}`, `\eqref{eq1.1p}`), the power-of-two
elimination corollary for $n \ge 4$ (eliminating the external `\cite{Bach}` citation), and
Theorem 1.1 (`\label{1.1p}`) of Herbert Batte, *"On the Largest Prime factor of the $k$-generalized
Pell numbers"* (`arXiv:2504.19052v1`), proved under standard Lean axioms together with the
`PaperLib` megatheorem `PaperLib.NumberField.matveev_reducedDegree_linearForm_log` (invoked via
`PaperLib.Real.satisfiesMatveevBound_of_ne_zero`).

## Main declarations

- `theorem_1_2`, `theorem_1_2_iff`, `theorem_1_2_of_isKPellSequence`,
  `maxPrimeFacConv_kPellStdSeq_le_seven_iff`: complete classification of $\{2, 3, 5, 7\}$-smooth
  $k$-generalized Pell numbers $P_n^{(k)} = 2^a \cdot 3^b \cdot 5^c \cdot 7^d$ with $k \ge 2$ and
  $n \ge 4$, showing the only solutions are $P_4^{(2)} = 12$, $P_6^{(2)} = 70$, $P_6^{(3)} = 84$,
  and $P_{10}^{(5)} = 4116$.
- `kPellStdSeq_ne_two_pow`, `two_lt_maxPrimeFacConv_kPellStdSeq`: no $k$-generalized Pell number
  with $k \ge 2$ and $n \ge 4$ is a power of $2$, hence $\mathcal{P}(P_n^{(k)}) > 2$.
- `theorem_1_1`, `theorem_1_1_of_isKPellSequence`: prime-factor lower bound
  $\mathcal{P}(P_n^{(k)}) > \frac{1}{104} \log \log n$ for all $k \ge 2$ and $n \ge 4$.

## Source correspondence

From `main.tex` (`arXiv:2504.19052v1`):
- Theorem 1.1 (lines 80–86): `theorem_1_1`, `theorem_1_1_of_isKPellSequence`.
- Theorem 1.2 and equation (1.1) (lines 88–97): `theorem_1_2`, `theorem_1_2_iff`,
  `theorem_1_2_of_isKPellSequence`, `maxPrimeFacConv_kPellStdSeq_le_seven_iff`.

## Formalization notes

None (the unused variable `, e` in the statement of Theorem 1.2 at `main.tex:93` and the
floor-versus-round discrepancy in Lemma 2.2 at `main.tex:269–282` are documented in
`README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2504_19052

open Int

section Theorem12

private theorem le_sixty_of_sevenSmooth {k n a b c d : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n)
    (hprod : kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    k ≤ 60 ∧ n ≤ 60 := by
  have hk1100 : k ≤ 1100 := le_1100_of_sevenSmooth hn hprod
  have hn60 : n ≤ 60 := by
    by_cases h1 : k ≤ 100
    · exact le_60_of_sevenSmooth_2_100 hk h1 hn hprod
    · by_cases h2 : k ≤ 250
      · exact le_60_of_sevenSmooth_101_250 (by omega) h2 hn hprod
      · by_cases h3 : k ≤ 400
        · exact le_60_of_sevenSmooth_251_400 (by omega) h3 hn hprod
        · by_cases h4 : k ≤ 478
          · exact le_60_of_sevenSmooth_401_478 (by omega) h4 hn hprod
          · by_cases h5 : k ≤ 540
            · exact False.elim (no_sevenSmooth_479_540 (by omega) h5 hn hprod)
            · by_cases h6 : k ≤ 725
              · exact False.elim (no_sevenSmooth_541_725 (by omega) h6 hn hprod)
              · by_cases h7 : k ≤ 910
                · exact False.elim (no_sevenSmooth_726_910 (by omega) h7 hn hprod)
                · exact False.elim (no_sevenSmooth_911_1100 (by omega) hk1100 hn hprod)
  have hkn : k + 1 < n := add_one_lt_of_kPellStdSeq_eq_sevenSmooth hn hprod
  exact ⟨by omega, hn60⟩

/-- **Theorem 1.2** (`\label{1.2p}`, `\eqref{eq1.1p}`): if $k \ge 2$, $n \ge 4$, and
$P_n^{(k)} = 2^a \cdot 3^b \cdot 5^c \cdot 7^d$ with $a, b, c, d \in \mathbb{N}$, then
$(k, n, a, b, c, d)$ is one of $(2, 4, 2, 1, 0, 0)$ ($P_4^{(2)} = 12$),
$(2, 6, 1, 0, 1, 1)$ ($P_6^{(2)} = 70$), $(3, 6, 2, 1, 0, 1)$ ($P_6^{(3)} = 84$), or
$(5, 10, 2, 1, 0, 3)$ ($P_{10}^{(5)} = 4116$). -/
theorem theorem_1_2 {k n a b c d : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n)
    (hprod : kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    (k = 2 ∧ n = 4 ∧ a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
    (k = 2 ∧ n = 6 ∧ a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨
    (k = 3 ∧ n = 6 ∧ a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨
    (k = 5 ∧ n = 10 ∧ a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 3) := by
  obtain ⟨hk60, hn60⟩ := le_sixty_of_sevenSmooth hk hn hprod
  exact kPellStdSeq_eq_sevenSmooth_of_le_sixty hk hk60 hn hn60 hprod

/-- Biconditional form of **Theorem 1.2** (`\label{1.2p}`): for all $k \ge 2$ and $n \ge 4$,
$P_n^{(k)} = 2^a \cdot 3^b \cdot 5^c \cdot 7^d$ if and only if $(k, n, a, b, c, d)$ is one of the
four solutions corresponding to $P_4^{(2)} = 12$, $P_6^{(2)} = 70$, $P_6^{(3)} = 84$, and
$P_{10}^{(5)} = 4116$. -/
theorem theorem_1_2_iff {k n a b c d : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n) :
    kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d ↔
      (k = 2 ∧ n = 4 ∧ a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
      (k = 2 ∧ n = 6 ∧ a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨
      (k = 3 ∧ n = 6 ∧ a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨
      (k = 5 ∧ n = 10 ∧ a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 3) := by
  refine ⟨theorem_1_2 hk hn, ?_⟩
  rintro (⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) <;>
    simp [kPellStdSeq_two_four, kPellStdSeq_two_six, kPellStdSeq_three_six, kPellStdSeq_five_ten]

/-- **Theorem 1.2** stated for any `IsKPellSequence k P` predicate: for all $k \ge 2$ and $n \ge 4$,
$P(n) = 2^a \cdot 3^b \cdot 5^c \cdot 7^d$ if and only if $(k, n, a, b, c, d)$ is one of the four
solutions $P_4^{(2)} = 12$, $P_6^{(2)} = 70$, $P_6^{(3)} = 84$, and $P_{10}^{(5)} = 4116$. -/
theorem theorem_1_2_of_isKPellSequence {k n a b c d : ℕ} {P : ℤ → ℤ}
    (hP : IsKPellSequence k P) (hk : 2 ≤ k) (hn : 4 ≤ n) :
    P n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d ↔
      (k = 2 ∧ n = 4 ∧ a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 0) ∨
      (k = 2 ∧ n = 6 ∧ a = 1 ∧ b = 0 ∧ c = 1 ∧ d = 1) ∨
      (k = 3 ∧ n = 6 ∧ a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 1) ∨
      (k = 5 ∧ n = 10 ∧ a = 2 ∧ b = 1 ∧ c = 0 ∧ d = 3) := by
  rw [hP.eq_kPellStdSeq n]
  exact theorem_1_2_iff hk hn

/-- Greatest-prime-factor characterization from **Theorem 1.2**: for all $k \ge 2$ and $n \ge 4$,
$\mathcal{P}(P_n^{(k)}) \le 7$ if and only if $(k, n) \in \{(2, 4), (2, 6), (3, 6), (5, 10)\}$. -/
theorem maxPrimeFacConv_kPellStdSeq_le_seven_iff {k n : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n) :
    maxPrimeFacConv (kPellStdSeq k n) ≤ 7 ↔
      (k = 2 ∧ n = 4) ∨ (k = 2 ∧ n = 6) ∨ (k = 3 ∧ n = 6) ∨ (k = 5 ∧ n = 10) := by
  have hpos : 1 ≤ kPellStdSeq k n := kPellStdSeq_pos (by omega)
  rw [maxPrimeFacConv_le_seven_iff_exists_sevenSmooth hpos]
  constructor
  · rintro ⟨a, b, c, d, hprod⟩
    rcases theorem_1_2 hk hn hprod with
      ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩ | ⟨rfl, rfl, _⟩
    · exact Or.inl ⟨rfl, rfl⟩
    · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
    · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))
  · rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    · exact ⟨2, 1, 0, 0, by simp [kPellStdSeq_two_four]⟩
    · exact ⟨1, 0, 1, 1, by simp [kPellStdSeq_two_six]⟩
    · exact ⟨2, 1, 0, 1, by simp [kPellStdSeq_three_six]⟩
    · exact ⟨2, 1, 0, 3, by simp [kPellStdSeq_five_ten]⟩

end Theorem12

section PowerOfTwoAndTheorem11

/-- No $k$-generalized Pell number $P_n^{(k)}$ with $k \ge 2$ and $n \ge 4$ is a power of $2$. -/
theorem kPellStdSeq_ne_two_pow {k n : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n) (a : ℕ) :
    kPellStdSeq k n ≠ (2 : ℤ) ^ a := by
  intro h
  have h7 : kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ 0 * 5 ^ 0 * 7 ^ 0 := by simpa using h
  rcases theorem_1_2 hk hn h7 with
    ⟨_, _, _, hb, _, _⟩ | ⟨_, _, _, _, hc, _⟩ | ⟨_, _, _, hb, _, _⟩ | ⟨_, _, _, hb, _, _⟩ <;>
    omega

/-- For all $k \ge 2$ and $n \ge 4$, the greatest prime factor of $P_n^{(k)}$ exceeds $2$. -/
theorem two_lt_maxPrimeFacConv_kPellStdSeq {k n : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n) :
    2 < maxPrimeFacConv (kPellStdSeq k n) := by
  by_contra! hle
  have hpos : 1 ≤ kPellStdSeq k n := kPellStdSeq_pos (by omega)
  obtain ⟨a, b, c, d, hprod⟩ :=
    (maxPrimeFacConv_le_seven_iff_exists_sevenSmooth hpos).mp (hle.trans (by decide))
  have hne : kPellStdSeq k n ≠ 0 := by omega
  have hb0 : b = 0 := by
    by_contra hb
    have h3 : (3 : ℤ) ∣ kPellStdSeq k n := by
      rw [hprod]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_left
        (dvd_mul_of_dvd_right (dvd_pow_self (3 : ℤ) hb) _) _) _
    have := le_maxPrimeFacConv hne Nat.prime_three h3; omega
  have hc0 : c = 0 := by
    by_contra hc
    have h5 : (5 : ℤ) ∣ kPellStdSeq k n := by
      rw [hprod]
      exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right (dvd_pow_self (5 : ℤ) hc) _) _
    have := le_maxPrimeFacConv hne Nat.prime_five h5; omega
  have hd0 : d = 0 := by
    by_contra hd
    have h7 : (7 : ℤ) ∣ kPellStdSeq k n := by
      rw [hprod]
      exact dvd_mul_of_dvd_right (dvd_pow_self (7 : ℤ) hd) _
    have := le_maxPrimeFacConv hne (by decide : Nat.Prime 7) h7; omega
  subst hb0; subst hc0; subst hd0
  exact kPellStdSeq_ne_two_pow hk hn a (by simpa using hprod)

/-- **Theorem 1.1** (`\label{1.1p}`): for all $k \ge 2$ and $n \ge 4$,
$\mathcal{P}(P_n^{(k)}) > \frac{1}{104} \log \log n$. -/
theorem theorem_1_1 {k n : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n) :
    (1 / 104 : ℝ) * Real.log (Real.log (n : ℝ)) <
      (maxPrimeFacConv (kPellStdSeq k n) : ℝ) :=
  theorem_1_1_of_two_lt_maxPrimeFacConv hk hn (two_lt_maxPrimeFacConv_kPellStdSeq hk hn)

/-- **Theorem 1.1** stated for any `IsKPellSequence k P` predicate: for all $k \ge 2$ and $n \ge 4$,
$\mathcal{P}(P(n)) > \frac{1}{104} \log \log n$. -/
theorem theorem_1_1_of_isKPellSequence {k n : ℕ} {P : ℤ → ℤ}
    (hP : IsKPellSequence k P) (hk : 2 ≤ k) (hn : 4 ≤ n) :
    (1 / 104 : ℝ) * Real.log (Real.log (n : ℝ)) < (maxPrimeFacConv (P n) : ℝ) := by
  rw [hP.eq_kPellStdSeq n]
  exact theorem_1_1 hk hn

end PowerOfTwoAndTheorem11

end Papers.arxiv_2504_19052
