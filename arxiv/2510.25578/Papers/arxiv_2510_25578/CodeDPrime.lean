module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mrinal Kanti Bose, Abhay Kumar Singh,
   "Weight distributions of two classes of linear codes with few weights derived from Weil
   sums", arXiv:2510.25578 (v2), https://arxiv.org/abs/2510.25578. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25578.CodeDPrimeBase
public import Papers.arxiv_2510_25578.CodeDPrimeModOne
public import Papers.arxiv_2510_25578.CodeDPrimeModNeOne

import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2510_25578.Partitions

/-!
# Code `C_{D'}` Weight Distribution for `ℓ ≢ 1 (mod p)` and `p ≡ 3 (mod 4)` (`Th2(4)`)

This module formalizes Theorem `Th2(4)` and Table `5` of
`main.tex` (Section 4, lines 1320–1343) for the regime
$\ell \not\equiv 1 \pmod p$ and $p \equiv 3 \pmod 4$, and re-exports `CodeDPrimeBase`,
`CodeDPrimeModOne`, and `CodeDPrimeModNeOne`:

1. **Table 5 Weights and Frequencies**: `case4Weight`, `case4Freq`, `case4Length` (in `ℤ` and `ℕ`),
   together with verbatim `ℂ` / `Real.sqrt` companion identities (`case4Length_div`,
   `case4Weight_div`, `case4Freq_div`) matching every cell of Table 5.
2. **Positivity and Distinctness**: `case4Weight_pos` (unconditional for all $k \ge 1$),
   `case4Freq_pos` ($2 \le k$), and `weights_distinct_definingSetD2_case4` ($2 \le k$).
3. **Codeword Weights and Distribution (`Th2(4)`)**:
   `hammingNorm_tracePairMap_definingSetD2_case4`, `weightDistribution_definingSetD2_case4`,
   `weightPolynomial_definingSetD2_case4`, `weightEnumerator_definingSetD2_case4`, and
   `nonzeroWeightCount_definingSetD2_case4` ($\le 6$ nonzero weights, valid unconditionally for
   all $k \ge 1$ and all parities of $s = (p^{e/2} + 1)/(2\ell^k)$), together with the $2 \le k$
   exact companion `nonzeroWeightCount_definingSetD2_case4_of_two_le_k` ($6$ nonzero weights).

## Source correspondence

* `main.tex`: Section 4 (Theorem 2 part `(4)`, lines 1320–1343).

## Formalization notes

* Theorem `Th2(4)` (`main.tex:1320`) states *at most* 6 nonzero weights in Table 5, whereas the
  Abstract, Introduction, Table 7, and Concluding remarks give exact 6-weight summary wording;
  when $k = 1$, $\ell^{k - 1} - 1 = 0$, so `case4Freq p ℓ 1 ε 2 = 0` (leaving at most 5 nonzero
  weights, and additionally `m₁ - 1 = 0` when $\ell = 3, k = 1, \varepsilon = 1$). For $2 \le k$,
  all 6 weights are pairwise distinct and all frequencies are strictly positive, yielding the
  exact 6-weight count (`nonzeroWeightCount_definingSetD2_case4_of_two_le_k`). Notice that
  `weightDistribution`, `weightPolynomial`, `weightEnumerator`, and the $\le 6$ weight-count bound
  `nonzeroWeightCount_definingSetD2_case4` hold unconditionally for all $k \ge 1$ regardless of
  the parity of `sParam p ℓ k`, because $(-1)^s$ merely permutes equal-size quadratic-character
  fibers.
-/

public section

namespace Papers.arxiv_2510_25578

open Finset

/-! ### 1. Table 5 Definitions (`case4Length`, `case4Weight`, `case4Freq`) -/

section Definitions

/-- Integer weight for $f^*(\gamma) = 0, \delta \neq 0$ in Table 5 (`c = 1` for `i_δ ∈ Q₂`,
`c = 0` else). Here `spsDivP p ℓ k = (-1)^{e/2} p^{e/2 - 1}` when $p \equiv 3 \pmod 4$. -/
def case4FStarZeroWeight (p ℓ k : ℕ) (ε c : ℤ) : ℤ :=
  baseWeightD2 p ℓ k + ε * spsDivP p ℓ k * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) *
    ((p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) + c * (p : ℤ) - 2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (p : ℤ))

/-- Unfolding lemma for `case4FStarZeroWeight`. -/
theorem case4FStarZeroWeight_def (p ℓ k : ℕ) (ε c : ℤ) :
    case4FStarZeroWeight p ℓ k ε c =
      baseWeightD2 p ℓ k + ε * spsDivP p ℓ k * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) *
        ((p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) + c * (p : ℤ) -
          2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (p : ℤ)) := (rfl)

/-- Integer weight for $f^*(\gamma) \neq 0, \delta = 0$ in Table 5. -/
def case4DeltaZeroWeight (p ℓ k : ℕ) (ε : ℤ) : ℤ :=
  baseWeightD2 p ℓ k + ε * spsDivP p ℓ k *
    ((p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) - 2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ))

/-- Unfolding lemma for `case4DeltaZeroWeight`. -/
theorem case4DeltaZeroWeight_def (p ℓ k : ℕ) (ε : ℤ) :
    case4DeltaZeroWeight p ℓ k ε = baseWeightD2 p ℓ k + ε * spsDivP p ℓ k *
      ((p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) - 2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ)) := (rfl)

/-- Integer weight for $f^*(\gamma) \neq 0, \delta \neq 0$ in Table 5 (`c = 2` or `c = 0`). -/
def case4NonzeroWeight (p ℓ k : ℕ) (ε c : ℤ) : ℤ :=
  baseWeightD2 p ℓ k + ε * spsDivP p ℓ k *
    ((p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) ^ 2 - c * (p : ℤ) ^ eHalf ℓ k -
      2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * ((p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) - (p : ℤ)))

/-- Unfolding lemma for `case4NonzeroWeight`. -/
theorem case4NonzeroWeight_def (p ℓ k : ℕ) (ε c : ℤ) :
    case4NonzeroWeight p ℓ k ε c = baseWeightD2 p ℓ k + ε * spsDivP p ℓ k *
      ((p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) ^ 2 - c * (p : ℤ) ^ eHalf ℓ k -
        2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * ((p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) - (p : ℤ))) :=
  (rfl)

/-- Integer table of the 6 nonzero weights in Table 5 ($\ell \not\equiv 1 \pmod p$,
$p \equiv 3 \pmod 4$). -/
def case4WeightInt (p ℓ k : ℕ) (ε : ℤ) : Fin 6 → ℤ
  | 0 => baseWeightD2 p ℓ k
  | 1 => case4FStarZeroWeight p ℓ k ε 1
  | 2 => case4FStarZeroWeight p ℓ k ε 0
  | 3 => case4DeltaZeroWeight p ℓ k ε
  | 4 => case4NonzeroWeight p ℓ k ε 2
  | 5 => case4NonzeroWeight p ℓ k ε 0

/-- Applied unfolding lemma for `case4WeightInt`. -/
theorem case4WeightInt_apply (p ℓ k : ℕ) (ε : ℤ) (i : Fin 6) :
    case4WeightInt p ℓ k ε i =
      if i = 0 then baseWeightD2 p ℓ k
      else if i = 1 then case4FStarZeroWeight p ℓ k ε 1
      else if i = 2 then case4FStarZeroWeight p ℓ k ε 0
      else if i = 3 then case4DeltaZeroWeight p ℓ k ε
      else if i = 4 then case4NonzeroWeight p ℓ k ε 2
      else case4NonzeroWeight p ℓ k ε 0 := by fin_cases i <;> rfl

/-- Natural-number nonzero weights in Table 5 ($\ell \not\equiv 1 \pmod p$,
$p \equiv 3 \pmod 4$). -/
def case4Weight (p ℓ k : ℕ) (ε : ℤ) (i : Fin 6) : ℕ := (case4WeightInt p ℓ k ε i).toNat

/-- Unfolding lemma for `case4Weight`. -/
theorem case4Weight_def (p ℓ k : ℕ) (ε : ℤ) :
    case4Weight p ℓ k ε = fun i : Fin 6 ↦ (case4WeightInt p ℓ k ε i).toNat := (rfl)

/-- Applied unfolding lemma for `case4Weight`. -/
@[simp]
theorem case4Weight_apply (p ℓ k : ℕ) (ε : ℤ) (i : Fin 6) :
    case4Weight p ℓ k ε i = (case4WeightInt p ℓ k ε i).toNat := (rfl)

/-- Integer table of the 6 nonzero-weight frequencies in Table 5. -/
def case4FreqInt (p ℓ k : ℕ) (ε : ℤ) : Fin 6 → ℤ
  | 0 => case3M1 p ℓ k ε - 1
  | 1 => 2 * (ℓ : ℤ) * (expN p ℓ k : ℤ) * case3M1 p ℓ k ε
  | 2 => 2 * ((ℓ : ℤ) ^ k - (ℓ : ℤ)) * (expN p ℓ k : ℤ) * case3M1 p ℓ k ε
  | 3 => ((p : ℤ) - 1) * case3M2 p ℓ k ε
  | 4 => ((p : ℤ) - 1) * (ℓ : ℤ) * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε
  | 5 => ((p : ℤ) - 1) * (2 * (ℓ : ℤ) ^ k - (ℓ : ℤ)) * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε

/-- Applied unfolding lemma for `case4FreqInt`. -/
theorem case4FreqInt_apply (p ℓ k : ℕ) (ε : ℤ) (i : Fin 6) :
    case4FreqInt p ℓ k ε i =
      if i = 0 then case3M1 p ℓ k ε - 1
      else if i = 1 then 2 * (ℓ : ℤ) * (expN p ℓ k : ℤ) * case3M1 p ℓ k ε
      else if i = 2 then 2 * ((ℓ : ℤ) ^ k - (ℓ : ℤ)) * (expN p ℓ k : ℤ) * case3M1 p ℓ k ε
      else if i = 3 then ((p : ℤ) - 1) * case3M2 p ℓ k ε
      else if i = 4 then ((p : ℤ) - 1) * (ℓ : ℤ) * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε
      else ((p : ℤ) - 1) * (2 * (ℓ : ℤ) ^ k - (ℓ : ℤ)) * (expN p ℓ k : ℤ) *
        case3M2 p ℓ k ε := by fin_cases i <;> rfl

/-- Natural-number frequencies in Table 5 ($\ell \not\equiv 1 \pmod p$,
$p \equiv 3 \pmod 4$). -/
def case4Freq (p ℓ k : ℕ) (ε : ℤ) (i : Fin 6) : ℕ := (case4FreqInt p ℓ k ε i).toNat

/-- Unfolding lemma for `case4Freq`. -/
theorem case4Freq_def (p ℓ k : ℕ) (ε : ℤ) :
    case4Freq p ℓ k ε = fun i : Fin 6 ↦ (case4FreqInt p ℓ k ε i).toNat := (rfl)

/-- Applied unfolding lemma for `case4Freq`. -/
@[simp]
theorem case4Freq_apply (p ℓ k : ℕ) (ε : ℤ) (i : Fin 6) :
    case4Freq p ℓ k ε i = (case4FreqInt p ℓ k ε i).toNat := (rfl)

/-- Code length $n_2$ of $\mathcal{C}_{D'}$ when $\ell \not\equiv 1 \pmod p$ and
$p \equiv 3 \pmod 4$. -/
def case4Length (p ℓ k : ℕ) (ε : ℤ) : ℕ := case3Length p ℓ k ε

/-- Unfolding lemma for `case4Length`. -/
theorem case4Length_def (p ℓ k : ℕ) (ε : ℤ) :
    case4Length p ℓ k ε = ((p : ℤ) ^ (2 * eTot ℓ k - 1) - 1 + ε * spsDivP p ℓ k *
      ((p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) -
        2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ))).toNat := by
  rw [case4Length, case3Length_def]

end Definitions

/-! ### 2. Positivity, Cast Bridges, and Verbatim `ℂ`/`Real.sqrt` Companion Formulas -/

section ArithmeticAndCompanions

private lemma abs_spsDivP_case4 (p ℓ k : ℕ) :
    |spsDivP p ℓ k| = (p : ℤ) ^ (eHalf ℓ k - 1) := by
  rw [spsDivP_def, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
    abs_of_nonneg (by positivity)]

private lemma case4_pos_of_abs_lt {p ℓ k : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) {ε X : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hX : |X| < (p : ℤ) ^ (3 * eHalf ℓ k - 1) * ((p : ℤ) - 1)) :
    0 < baseWeightD2 p ℓ k + ε * spsDivP p ℓ k * X := by
  have hr := eHalf_pos hℓ hℓ2 hk; have he := (two_mul_eHalf hℓ hℓ2 hk).symm
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> decide
  have hmul : (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) ^ (3 * eHalf ℓ k - 1) * ((p : ℤ) - 1)) =
      baseWeightD2 p ℓ k := by rw [baseWeightD2_def, ← mul_assoc, ← pow_add]; congr 2; omega
  have hlt := (mul_lt_mul_of_pos_left hX (pow_pos hp0 (eHalf ℓ k - 1))).trans_eq hmul
  rw [show (p : ℤ) ^ (eHalf ℓ k - 1) * |X| = |ε * spsDivP p ℓ k * X| by
    rw [abs_mul, abs_mul, hε_abs, one_mul, abs_spsDivP_case4]] at hlt
  linarith [neg_abs_le (ε * spsDivP p ℓ k * X)]

private lemma case4FStarZeroWeight_pos {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (c : ℤ) (hc : c = 0 ∨ c = 1) : 0 < case4FStarZeroWeight p ℓ k ε c := by
  have hr := eHalf_pos hℓ hℓ2 hk; have he := (two_mul_eHalf hℓ hℓ2 hk).symm
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  have hℓ3 : (3 : ℤ) ≤ ℓ := by have := hℓ.two_le; omega
  have hs1 : (1 : ℤ) ≤ sParam p ℓ k := by exact_mod_cast sParam_pos hp hp2 hℓ hℓ2 hpℓ hk hord
  have h2ℓs := (case3_int_params hp hp2 hℓ hℓ2 hpℓ hk hord).2.2.2.2.1
  set r : ℤ := (p : ℤ) ^ eHalf ℓ k
  have hrp : (p : ℤ) ≤ r := (pow_one (p : ℤ)).symm.le.trans (pow_le_pow_right₀ (by omega) hr)
  set Y : ℤ := r * ((p : ℤ) - 1) + c * (p : ℤ) - 2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (p : ℤ)
  have hc0 : 0 ≤ c ∧ c ≤ 1 := by rcases hc with rfl | rfl <;> omega
  have h6 : (6 : ℤ) ≤ 2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) := by nlinarith
  have hY_abs : |Y| < r * (p : ℤ) := by rw [abs_lt]; constructor <;> nlinarith
  have hpe_pos : (0 : ℤ) < (p : ℤ) ^ (eHalf ℓ k - 1) := pow_pos hp0 _
  have hpow : (p : ℤ) ^ (eHalf ℓ k - 1) * (r * (p : ℤ)) ≤ (p : ℤ) ^ (3 * eHalf ℓ k - 1) := by
    dsimp only [r]; rw [← pow_succ, ← pow_add]; exact pow_le_pow_right₀ (by omega) (by omega)
  have hX_abs : |(p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) * Y| <
      (p : ℤ) ^ (3 * eHalf ℓ k - 1) * ((p : ℤ) - 1) := by
    rw [abs_mul, abs_mul, abs_of_nonneg hpe_pos.le, abs_of_nonneg (by omega)]
    nlinarith [mul_pos hpe_pos (by omega : (0 : ℤ) < (p : ℤ) - 1)]
  rw [case4FStarZeroWeight_def,
    show baseWeightD2 p ℓ k + ε * spsDivP p ℓ k * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) * Y =
      baseWeightD2 p ℓ k + ε * spsDivP p ℓ k * ((p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) * Y)
      by ring]
  exact case4_pos_of_abs_lt hp hℓ hℓ2 hk hε hX_abs

private lemma case4DeltaZeroWeight_pos {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    0 < case4DeltaZeroWeight p ℓ k ε := by
  have hr := eHalf_pos hℓ hℓ2 hk; have he := (two_mul_eHalf hℓ hℓ2 hk).symm
  have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  have hℓ3 : (3 : ℤ) ≤ ℓ := by have := hℓ.two_le; omega
  obtain ⟨hNp, _, _, _, _, h2ℓN⟩ := case3_int_params hp hp2 hℓ hℓ2 hpℓ hk hord
  have hN1 : (1 : ℤ) ≤ expN p ℓ k := by exact_mod_cast hNp
  set q : ℤ := (p : ℤ) ^ eTot ℓ k
  have hq9 : (9 : ℤ) ≤ q := (by norm_num : (9 : ℤ) = 3 ^ 2).trans_le
    ((pow_le_pow_left₀ (by omega) hp3 2).trans (pow_le_pow_right₀ (by omega) (by omega)))
  have hq_le : q ≤ (p : ℤ) ^ (3 * eHalf ℓ k - 1) := pow_le_pow_right₀ (by omega) (by omega)
  have h6 : (6 : ℤ) ≤ 2 * (ℓ : ℤ) * (expN p ℓ k : ℤ) := by nlinarith only [hℓ3, hN1]
  have hlo : 6 * (p : ℤ) ≤ 2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ) := by
    nlinarith only [hp3, h6]
  have hhi : 2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ) ≤ (p : ℤ) * (q - 1) := by
    nlinarith only [hp3, h2ℓN]
  rw [case4DeltaZeroWeight_def]; refine case4_pos_of_abs_lt hp hℓ hℓ2 hk hε ?_
  rw [abs_lt]; constructor <;> nlinarith only [hlo, hhi, hq9, hq_le, hp3]

private lemma case4NonzeroWeight_pos {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (c : ℤ) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) : 0 < case4NonzeroWeight p ℓ k ε c := by
  have hr := eHalf_pos hℓ hℓ2 hk; have he := (two_mul_eHalf hℓ hℓ2 hk).symm
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  obtain ⟨_, _, h2ℓs_eq, _, h2ℓs_le, _⟩ := case3_int_params hp hp2 hℓ hℓ2 hpℓ hk hord
  set r : ℤ := (p : ℤ) ^ eHalf ℓ k; set q : ℤ := (p : ℤ) ^ eTot ℓ k
  set X : ℤ := (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) ^ 2 - c * r -
    2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (r * ((p : ℤ) - 1) - (p : ℤ))
  have hs0 : (0 : ℤ) ≤ sParam p ℓ k := Int.natCast_nonneg _
  have hX_abs : |X| < (p : ℤ) ^ (3 * eHalf ℓ k - 1) * ((p : ℤ) - 1) := by
    rcases (by omega : eHalf ℓ k = 1 ∨ 2 ≤ eHalf ℓ k) with hr1 | hr2
    · have hk1 : k = 1 := by
        by_contra hk2; have := four_le_eTot_of_two_le_k hℓ hℓ2 (k := k) (by omega); omega
      have hℓ_eq : ℓ = 3 := by
        have htot := eTot_eq hℓ hk; rw [he, hr1, hk1, Nat.sub_self, pow_zero, mul_one] at htot
        omega
      have hp5 : (5 : ℤ) ≤ p := by
        have := hp.two_le
        rcases (by omega : p = 2 ∨ p = 3 ∨ p = 4 ∨ 5 ≤ p) with rfl | rfl | rfl | hp5
        · exact absurd rfl hp2
        · exact absurd hℓ_eq.symm hpℓ
        · exact absurd hp (by decide)
        · exact_mod_cast hp5
      have h2s_val : 2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) = (p : ℤ) + 1 := by
        rw [show (ℓ : ℤ) ^ k = (ℓ : ℤ) by rw [hk1, pow_one]] at h2ℓs_eq
        simpa [r, hr1] using h2ℓs_eq
      have hX1 : X = (p : ℤ) * (3 - (p : ℤ) - c) := by
        dsimp only [X, r]; rw [show eTot ℓ k - 1 = 1 by omega, hr1, pow_one]
        linear_combination -(p * (p - 1) - p) * h2s_val
      rw [hX1, hr1, show 3 * 1 - 1 = 2 by rfl, abs_lt]
      constructor <;> nlinarith only [hp5, hc0, hc2]
    · have hr9 : (9 : ℤ) ≤ r := (by norm_num : (9 : ℤ) = 3 ^ 2).trans_le
        ((pow_le_pow_left₀ (by omega) hp3 2).trans (pow_le_pow_right₀ (by omega) hr2))
      have hq_sq : q = r * r := by dsimp only [q, r]; rw [← pow_add, ← two_mul, ← he]
      have hq_sp : q = (p : ℤ) ^ (eTot ℓ k - 1) * (p : ℤ) := by
        dsimp only [q]; rw [← pow_succ]; congr 1; omega
      have ht1_0 : 0 ≤ (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) ^ 2 := by positivity
      have ht1_hi : (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) ^ 2 ≤ q * ((p : ℤ) - 1) := by
        have hp_sq : ((p : ℤ) - 1) ^ 2 ≤ (p : ℤ) * ((p : ℤ) - 1) := by nlinarith only [hp3]
        nlinarith only [hq_sp, hp_sq, show (0 : ℤ) ≤ (p : ℤ) ^ (eTot ℓ k - 1) by positivity]
      have hpr_ge : (p : ℤ) ≤ r := (pow_one (p : ℤ)).symm.le.trans (pow_le_pow_right₀ (by omega) hr)
      have hpr_sub : 0 ≤ r * ((p : ℤ) - 1) - (p : ℤ) := by nlinarith only [hp3, hpr_ge]
      have ht3_0 : 0 ≤ 2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (r * ((p : ℤ) - 1) - (p : ℤ)) := by
        exact mul_nonneg (by positivity) hpr_sub
      have ht3_hi : 2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (r * ((p : ℤ) - 1) - (p : ℤ)) ≤
          (r + 1) * r * ((p : ℤ) - 1) := by
        have h2ls0 : 0 ≤ 2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) := by positivity
        have hsub : r * ((p : ℤ) - 1) - (p : ℤ) ≤ r * ((p : ℤ) - 1) := by linarith only [hp3]
        nlinarith only [h2ls0, h2ℓs_le, hsub, hpr_sub, hp3, hr9]
      have hr2q : (r + 1) * r * ((p : ℤ) - 1) ≤ (q + r) * ((p : ℤ) - 1) := by
        nlinarith only [hq_sq, hp3]
      have hcr : c * r ≤ 2 * r := by nlinarith only [hc2, hr9]
      have hcr0 : 0 ≤ c * r := by nlinarith only [hc0, hr9]
      have hpow : (3 : ℤ) * q * ((p : ℤ) - 1) ≤ (p : ℤ) ^ (3 * eHalf ℓ k - 1) * ((p : ℤ) - 1) := by
        have hle : (p : ℤ) * q ≤ (p : ℤ) ^ (3 * eHalf ℓ k - 1) := by
          dsimp only [q]; rw [← pow_succ']; exact pow_le_pow_right₀ (by omega) (by omega)
        have h3p : (3 : ℤ) * q ≤ (p : ℤ) * q := by nlinarith only [hp3, hq_sq, hr9]
        nlinarith only [h3p, hle, hp3]
      rw [abs_lt]; dsimp only [X]; constructor <;>
        nlinarith only [hp3, hr9, hq_sq, ht1_0, ht1_hi, ht3_0, ht3_hi, hr2q, hcr, hcr0, hpow]
  rw [case4NonzeroWeight_def]; exact case4_pos_of_abs_lt hp hℓ hℓ2 hk hε hX_abs

/-- Positivity of every integer weight in Table 5 for all $k \ge 1$. -/
theorem case4WeightInt_pos {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (i : Fin 6) : 0 < case4WeightInt p ℓ k ε i := by
  have hp : p.Prime := Fact.out
  fin_cases i <;> dsimp only [case4WeightInt]
  · rw [baseWeightD2_def]
    exact mul_pos (pow_pos (by exact_mod_cast hp.pos) _) (by have := hp.two_le; omega)
  · exact case4FStarZeroWeight_pos hp hp2 hℓ hℓ2 hpℓ hk hord hε _ (.inr rfl)
  · exact case4FStarZeroWeight_pos hp hp2 hℓ hℓ2 hpℓ hk hord hε _ (.inl rfl)
  · exact case4DeltaZeroWeight_pos hp hp2 hℓ hℓ2 hpℓ hk hord hε
  · exact case4NonzeroWeight_pos hp hp2 hℓ hℓ2 hpℓ hk hord hε 2 (by omega) (by omega)
  · exact case4NonzeroWeight_pos hp hp2 hℓ hℓ2 hpℓ hk hord hε 0 (by omega) (by omega)

/-- Integer cast `(case4Weight p ℓ k ε i : ℤ) = case4WeightInt p ℓ k ε i`. -/
theorem case4Weight_coe {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (i : Fin 6) : (case4Weight p ℓ k ε i : ℤ) = case4WeightInt p ℓ k ε i :=
  Int.toNat_of_nonneg (case4WeightInt_pos hp2 hℓ hℓ2 hpℓ hk hord hε i).le

/-- Strict positivity of every Table 5 weight `case4Weight p ℓ k ε i` for all $k \ge 1$. -/
theorem case4Weight_pos {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (i : Fin 6) : 0 < case4Weight p ℓ k ε i := by
  exact_mod_cast (case4Weight_coe hp2 hℓ hℓ2 hpℓ hk hord hε i ▸
    case4WeightInt_pos hp2 hℓ hℓ2 hpℓ hk hord hε i)

/-- Nonnegativity of every integer frequency in Table 5 for all $k \ge 1$. -/
theorem case4FreqInt_nonneg {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (i : Fin 6) :
    0 ≤ case4FreqInt p ℓ k ε i := by
  have hp : p.Prime := Fact.out
  have h := case3FreqInt_nonneg_aux hp hp2 hℓ hℓ2 hk hε
  have h2lk : (0 : ℤ) ≤ 2 * (ℓ : ℤ) ^ k - (ℓ : ℤ) := by nlinarith only [h.2.2.2.1, h.2.2.2.2.1]
  fin_cases i <;> dsimp [case4FreqInt] <;> (repeat' apply mul_nonneg) <;>
    first | exact Int.natCast_nonneg _ | linarith

/-- Integer cast `(case4Freq p ℓ k ε i : ℤ) = case4FreqInt p ℓ k ε i`. -/
theorem case4Freq_coe {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (i : Fin 6) :
    (case4Freq p ℓ k ε i : ℤ) = case4FreqInt p ℓ k ε i :=
  Int.toNat_of_nonneg (case4FreqInt_nonneg hp2 hℓ hℓ2 hk hε i)

/-- Strict positivity of every Table 5 frequency `case4Freq p ℓ k ε i` when $2 \le k$. -/
theorem case4Freq_pos {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk2 : 2 ≤ k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (i : Fin 6) : 0 < case4Freq p ℓ k ε i := by
  have hp : p.Prime := Fact.out; have hk : 0 < k := by omega
  have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  have hℓ3 : (3 : ℤ) ≤ ℓ := by have := hℓ.two_le; omega
  have hm1_sub := add_mul_spsDivP_sub_one_pos_of_two_le_k hp hp2 hℓ hℓ2 hk2 hε
  have hm1 := add_mul_spsDivP_pos hp hp2 hℓ hℓ2 hk hε
  have hm2 := sub_mul_spsDivP_pos hp hp2 hℓ hℓ2 hk hε
  have hN : (0 : ℤ) < expN p ℓ k := by
    exact_mod_cast (case3_int_params hp hp2 hℓ hℓ2 hpℓ hk hord).1
  have hℓpow : (ℓ : ℤ) ^ 2 ≤ (ℓ : ℤ) ^ k := by exact_mod_cast Nat.pow_le_pow_right hℓ.pos hk2
  have hℓk_gt : (ℓ : ℤ) < (ℓ : ℤ) ^ k := by nlinarith
  rw [← case3M1_def] at hm1 hm1_sub; rw [← case3M2_def] at hm2
  rw [← Int.natCast_pos, case4Freq_coe hp2 hℓ hℓ2 hk hε i]
  fin_cases i <;> dsimp [case4FreqInt] <;> (repeat' refine mul_pos ?_ ?_) <;>
    first | positivity | omega

/-- Cardinality of $D'$ equals `case4Length p ℓ k ε` when $\ell \not\equiv 1 \pmod p$. -/
theorem case4Length_eq_card {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hmod : ℓ % p ≠ 1) :
    (definingSetD2 p ℓ k (Fq := Fq) f).card = case4Length p ℓ k ε :=
  case3Length_eq_card hp2 hℓ hℓ2 hpℓ hk hord hcard hf hmod

private lemma case4_complex_eqs {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) :
    let r : ℂ := (p : ℂ) ^ eHalf ℓ k; let sps : ℂ := sqrtPStar p ^ eTot ℓ k
    (p : ℂ) ^ eTot ℓ k = r ^ 2 ∧ (p : ℂ) ^ (2 * eTot ℓ k - 2) = r ^ 4 / (p : ℂ) ^ 2 ∧
      (p : ℂ) ^ (eTot ℓ k - 1) = r ^ 2 / (p : ℂ) ∧
      (p : ℂ) ^ (eHalf ℓ k - 1) = r / (p : ℂ) ∧
      (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) = r ∧ (spsDivP p ℓ k : ℂ) = sps / (p : ℂ) ∧
      (expN p ℓ k : ℂ) = (r ^ 2 - 1) / (2 * (ℓ : ℂ) ^ k) ∧
      (sParam p ℓ k : ℂ) = (r + 1) / (2 * (ℓ : ℂ) ^ k) ∧
      (ℓ : ℂ) ^ k = (ℓ : ℂ) * (ℓ : ℂ) ^ (k - 1) := by
  intro r sps; have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h2ℓk : (2 : ℂ) * (ℓ : ℂ) ^ k ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero))
  have hr := eHalf_pos hℓ hℓ2 hk; have he := (two_mul_eHalf hℓ hℓ2 hk).symm
  have hdiv : ∀ a b, a ≤ b → (p : ℂ) ^ (b - a) = (p : ℂ) ^ b / (p : ℂ) ^ a := fun a b hab ↦ by
    rw [eq_div_iff (pow_ne_zero _ hp_ne), ← pow_add, Nat.sub_add_cancel hab]
  have hq : (p : ℂ) ^ eTot ℓ k = r ^ 2 := by dsimp only [r]; rw [← pow_mul, mul_comm, ← he]
  have hsps : (spsDivP p ℓ k : ℂ) = sps / (p : ℂ) := by
    rw [eq_div_iff hp_ne]; dsimp only [sps]
    rw [sqrtPStar_even_pow (even_eTot hℓ hℓ2 hk), ← eHalf_def, ← p_mul_spsDivP hℓ hℓ2 hk]
    push_cast; ring
  obtain ⟨_, h2N, h2s, _, _, _⟩ := case3_int_params hp hp2 hℓ hℓ2 hpℓ hk hord
  refine ⟨hq, ?_, by rw [hdiv 1 _ (by omega), hq, pow_one], by simpa [r] using hdiv 1 _ hr, ?_,
    hsps, ?_, ?_, ?_⟩
  · rw [hdiv 2 (2 * eTot ℓ k) (by omega), show (p : ℂ) ^ (2 * eTot ℓ k) = ((p : ℂ) ^ eTot ℓ k) ^ 2
      by rw [← pow_mul, mul_comm], hq]; ring
  · rw [← two_mul_eHalf hℓ hℓ2 hk, mul_comm 2, pow_mul, Real.sqrt_sq (by positivity),
      Complex.ofReal_pow, Complex.ofReal_natCast]
  · rw [eq_div_iff h2ℓk, ← hq]
    exact_mod_cast (by linarith only [h2N] :
      (expN p ℓ k : ℤ) * (2 * (ℓ : ℤ) ^ k) = (p : ℤ) ^ eTot ℓ k - 1)
  · rw [eq_div_iff h2ℓk]; dsimp only [r]
    exact_mod_cast (by linarith only [h2s] :
      (sParam p ℓ k : ℤ) * (2 * (ℓ : ℤ) ^ k) = (p : ℤ) ^ eHalf ℓ k + 1)
  · exact_mod_cast (show ℓ ^ k = ℓ * ℓ ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk])

private lemma case4_c_ne_zero {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (k : ℕ) :
    (p : ℂ) ≠ 0 ∧ (ℓ : ℂ) ≠ 0 ∧ (ℓ : ℂ) ^ (k - 1) ≠ 0 :=
  have hℓ_ne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  ⟨Nat.cast_ne_zero.mpr hp.ne_zero, hℓ_ne, pow_ne_zero _ hℓ_ne⟩

/-- Verbatim `ℂ` code-length formula matching Theorem `Th2(4)` (`main.tex:1320`) when
$\ell \not\equiv 1 \pmod p$ and $p \equiv 3 \pmod 4$. -/
theorem case4Length_div {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k
    (case4Length p ℓ k ε : ℂ) = q ^ 2 / p + (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
        (q * ((p : ℂ) - 1) / p - (q - 1) / (ℓ : ℂ) ^ (k - 1)) - 1 := by
  have hp : p.Prime := Fact.out; have hr := eHalf_pos hℓ hℓ2 hk
  have he := (two_mul_eHalf hℓ hℓ2 hk).symm; have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> decide
  set qZ : ℤ := (p : ℤ) ^ eTot ℓ k
  set B : ℤ := qZ * ((p : ℤ) - 1) - 2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ)
  have hB_abs : |B| ≤ qZ * ((p : ℤ) - 1) := by
    have h2ℓN := (case3_int_params hp hp2 hℓ hℓ2 hpℓ hk hord).2.2.2.2.2
    have hqZ : (p : ℤ) ≤ qZ :=
      (pow_one (p : ℤ)).symm.le.trans (pow_le_pow_right₀ (by omega) (by omega))
    have : 0 ≤ 2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ) := by positivity
    rw [abs_le]; constructor <;> nlinarith [show (0 : ℤ) ≤ qZ by positivity]
  have h_abs_lt : |ε * spsDivP p ℓ k * B| < (p : ℤ) ^ (2 * eTot ℓ k - 1) - 1 := by
    have hpe : (p : ℤ) ^ (eHalf ℓ k - 1) * qZ = (p : ℤ) ^ (3 * eHalf ℓ k - 1) := by
      dsimp only [qZ]; rw [← pow_add]; congr 1; omega
    have hmul : |ε * spsDivP p ℓ k * B| ≤ (p : ℤ) ^ (3 * eHalf ℓ k - 1) * ((p : ℤ) - 1) := by
      rw [abs_mul, abs_mul, hε_abs, one_mul, abs_spsDivP_case4, ← hpe, mul_assoc]
      exact mul_le_mul_of_nonneg_left hB_abs (by positivity)
    have hpow1 : (p : ℤ) ^ (3 * eHalf ℓ k - 1) * (p : ℤ) ≤ (p : ℤ) ^ (2 * eTot ℓ k - 1) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by omega) (by omega)
    have h9 : (9 : ℤ) ≤ (p : ℤ) ^ (3 * eHalf ℓ k - 1) := (by norm_num : (9 : ℤ) = 3 ^ 2).trans_le
      ((pow_le_pow_left₀ (by omega) hp3 2).trans (pow_le_pow_right₀ (by omega) (by omega)))
    linarith
  have hcoe : (case4Length p ℓ k ε : ℤ) =
      (p : ℤ) ^ (2 * eTot ℓ k - 1) - 1 + ε * spsDivP p ℓ k * B := by
    rw [case4Length_def]
    exact Int.toNat_of_nonneg (by linarith [neg_abs_le (ε * spsDivP p ℓ k * B)])
  obtain ⟨hq, _, he1, _, _, hsps, hexpN, _, hℓk⟩ :=
    case4_complex_eqs hp hp2 hℓ hℓ2 hpℓ hk hord
  obtain ⟨hp_ne, hℓ_ne, hℓk_ne⟩ := case4_c_ne_zero hp hℓ k
  have h2e1 : (p : ℂ) ^ (2 * eTot ℓ k - 1) = (p : ℂ) ^ eTot ℓ k * (p : ℂ) ^ (eTot ℓ k - 1) := by
    rw [← pow_add]; congr 1; omega
  have hC := congrArg (Int.cast (R := ℂ)) hcoe
  rw [Int.cast_natCast] at hC; dsimp only [B, qZ] at hC; push_cast at hC; dsimp only
  rw [hC, h2e1, hq, he1, hsps, hexpN, hℓk]; field_simp [hp_ne, hℓ_ne, hℓk_ne]; ring

/-- Verbatim `ℂ` / `Real.sqrt` companion formulas matching every weight cell of Table 5
(`main.tex:1334–1339`). -/
theorem case4Weight_div {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (i : Fin 6) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k; let sqq : ℂ := (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ)
    let sps : ℂ := sqrtPStar p ^ eTot ℓ k
    (case4Weight p ℓ k ε i : ℂ) = match i with
      | 0 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1)
      | 1 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 + sqq * ((p : ℂ) - 1) / p -
            (q + sqq) * ((p : ℂ) - 1) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1)))
      | 2 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 -
            (q + sqq) * ((p : ℂ) - 1) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1)))
      | 3 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / p * ((p : ℂ) - 1) - (q - 1) / (ℓ : ℂ) ^ (k - 1))
      | 4 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 - 2 * sqq / p -
            (sqq + 1) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1)) * (sqq * ((p : ℂ) - 1) - p))
      | 5 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 -
            (sqq + 1) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1)) * (sqq * ((p : ℂ) - 1) - p)) := by
  have hp : p.Prime := Fact.out
  have hcoe := congrArg (Int.cast (R := ℂ)) (case4Weight_coe hp2 hℓ hℓ2 hpℓ hk hord hε i)
  rw [Int.cast_natCast] at hcoe
  obtain ⟨hq, hq2, he1, hr1, hsqq, hsps, hexpN, hsParam, hℓk⟩ :=
    case4_complex_eqs hp hp2 hℓ hℓ2 hpℓ hk hord
  obtain ⟨hp_ne, hℓ_ne, hℓk_ne⟩ := case4_c_ne_zero hp hℓ k; dsimp only; rw [hcoe]
  rcases (by decide : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) i with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [case4WeightInt, case4FStarZeroWeight, case4DeltaZeroWeight, case4NonzeroWeight] <;>
    rw [baseWeightD2_def] <;> push_cast
  · rw [hq, hq2]; field_simp [hp_ne]
  · rw [hq, hq2, hr1, hsqq, hsps, hsParam, hℓk]; field_simp [hp_ne, hℓ_ne, hℓk_ne]
  · rw [hq, hq2, hr1, hsqq, hsps, hsParam, hℓk]; field_simp [hp_ne, hℓ_ne, hℓk_ne]; ring
  · rw [hq, hq2, hsps, hexpN, hℓk]; field_simp [hp_ne, hℓ_ne, hℓk_ne]
  · rw [hq, hq2, he1, hsqq, hsps, hsParam, hℓk]; field_simp [hp_ne, hℓ_ne, hℓk_ne]
  · rw [hq, hq2, he1, hsqq, hsps, hsParam, hℓk]; field_simp [hp_ne, hℓ_ne, hℓk_ne]; ring

/-- Verbatim `ℂ` / `Real.sqrt` companion formulas matching every frequency cell of Table 5
(`main.tex:1334–1339`). -/
theorem case4Freq_div {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (i : Fin 6) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k
    let m₁ : ℂ :=
      (p : ℂ) ^ (eTot ℓ k - 1) + (ε : ℂ) * ((p : ℂ) - 1) * (sqrtPStar p ^ eTot ℓ k / p)
    let m₂ : ℂ := (p : ℂ) ^ (eTot ℓ k - 1) - (ε : ℂ) * (sqrtPStar p ^ eTot ℓ k / p)
    (case4Freq p ℓ k ε i : ℂ) = match i with
      | 0 => m₁ - 1 | 1 => (q - 1) / (ℓ : ℂ) ^ (k - 1) * m₁
      | 2 => (q - 1) * ((ℓ : ℂ) ^ (k - 1) - 1) / (ℓ : ℂ) ^ (k - 1) * m₁
      | 3 => ((p : ℂ) - 1) * m₂
      | 4 => (q - 1) * ((p : ℂ) - 1) / (2 * (ℓ : ℂ) ^ (k - 1)) * m₂
      | 5 => (q - 1) * ((p : ℂ) - 1) * (2 * (ℓ : ℂ) ^ (k - 1) - 1) /
          (2 * (ℓ : ℂ) ^ (k - 1)) * m₂ := by
  have hp : p.Prime := Fact.out
  have hcoe := congrArg (Int.cast (R := ℂ)) (case4Freq_coe hp2 hℓ hℓ2 hk hε i)
  rw [Int.cast_natCast] at hcoe
  obtain ⟨hq, _, he1, _, _, hsps, hexpN, _, hℓk⟩ := case4_complex_eqs hp hp2 hℓ hℓ2 hpℓ hk hord
  obtain ⟨hp_ne, hℓ_ne, hℓk_ne⟩ := case4_c_ne_zero hp hℓ k; dsimp only; rw [hcoe]
  rcases (by decide : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) i with
    rfl | rfl | rfl | rfl | rfl | rfl <;>
    dsimp only [case4FreqInt]
  · rw [case3M1_def]; push_cast; rw [he1, hsps]
  · rw [case3M1_def]; push_cast; rw [hq, he1, hsps, hexpN, hℓk]
    field_simp [hp_ne, hℓ_ne, hℓk_ne]
  · rw [case3M1_def]; push_cast; rw [hq, he1, hsps, hexpN, hℓk]
    field_simp [hp_ne, hℓ_ne, hℓk_ne]
  · rw [case3M2_def]; push_cast; rw [he1, hsps]
  · rw [case3M2_def]; push_cast; rw [hq, he1, hsps, hexpN, hℓk]
    field_simp [hp_ne, hℓ_ne, hℓk_ne]
  · rw [case3M2_def]; push_cast; rw [hq, he1, hsps, hexpN, hℓk]
    field_simp [hp_ne, hℓ_ne, hℓk_ne]

end ArithmeticAndCompanions

/-! ### 3. Pairwise Distinctness of All Six Weights for $2 \le k$ -/

section Distinctness

private lemma case4_diff_bounds {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk2 : 2 ≤ k) :
    3 ≤ eHalf ℓ k ∧ (p : ℤ) ^ 2 ≤ (p : ℤ) ^ (eHalf ℓ k - 1) ∧
      (3 : ℤ) ≤ (ℓ : ℤ) ^ (k - 1) ∧ (3 : ℤ) ≤ p := by
  have hk : 0 < k := by omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hℓ_odd : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
  have heh_eq : eHalf ℓ k = ((ℓ - 1) / 2) * ℓ ^ (k - 1) :=
    Nat.eq_of_mul_eq_mul_left two_pos <| by
      conv_lhs => rw [two_mul_eHalf hℓ hℓ2 hk, eTot_eq hℓ hk,
        show ℓ - 1 = 2 * ((ℓ - 1) / 2) by omega, mul_assoc]
  have hℓpow : ℓ ≤ ℓ ^ (k - 1) :=
    (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos (by omega))
  have hr3 : 3 ≤ eHalf ℓ k := by
    rw [heh_eq]; rcases eq_or_ne ℓ 3 with rfl | _
    · simpa using hℓpow
    · have : 2 ≤ (ℓ - 1) / 2 := by omega
      nlinarith
  have hp2_le : p ^ 2 ≤ p ^ (eHalf ℓ k - 1) := Nat.pow_le_pow_right hp.pos (by omega)
  exact ⟨hr3, by exact_mod_cast hp2_le, by exact_mod_cast hℓ3.trans hℓpow, by exact_mod_cast hp3⟩

/-- All six nonzero weights in Table 5 (`case4Weight`) are pairwise distinct when
$2 \le k$, $\ell \not\equiv 1 \pmod p$, and $p \equiv 3 \pmod 4$. -/
theorem weights_distinct_definingSetD2_case4 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk2 : 2 ≤ k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    Function.Injective (case4Weight p ℓ k ε) := by
  have hp : p.Prime := Fact.out; have hk : 0 < k := by omega
  have hr := eHalf_pos hℓ hℓ2 hk; have he := (two_mul_eHalf hℓ hℓ2 hk).symm
  obtain ⟨hr3, hp2_pr1, hL1_3, hp3⟩ := case4_diff_bounds hp hp2 hℓ hℓ2 hk2
  obtain ⟨_, h2N, h2s, _, _, _⟩ := case3_int_params hp hp2 hℓ hℓ2 hpℓ hk hord
  let V : Fin 6 → ℤ
    | 0 => 0
    | 1 => (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) *
        ((p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) + (p : ℤ) - 2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (p : ℤ))
    | 2 => (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) *
        ((p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) - 2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (p : ℤ))
    | 3 => (p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) - 2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ)
    | 4 => (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) ^ 2 - 2 * (p : ℤ) ^ eHalf ℓ k -
        2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * ((p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) - (p : ℤ))
    | 5 => (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) ^ 2 -
        2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * ((p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) - (p : ℤ))
  have hfac : ε * spsDivP p ℓ k ≠ 0 := by
    have : spsDivP p ℓ k ≠ 0 := by
      rw [← abs_pos, abs_spsDivP_case4]; exact pow_pos (by omega) _
    exact mul_ne_zero (by rcases hε with rfl | rfl <;> decide) this
  have hL_split : (ℓ : ℤ) ^ k = (ℓ : ℤ) * (ℓ : ℤ) ^ (k - 1) := by
    exact_mod_cast (show ℓ ^ k = ℓ * ℓ ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk])
  rw [hL_split] at h2N h2s
  have hpr_p : (p : ℤ) ^ eHalf ℓ k = (p : ℤ) * (p : ℤ) ^ (eHalf ℓ k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpe_sq : (p : ℤ) ^ eTot ℓ k = (p : ℤ) ^ eHalf ℓ k * (p : ℤ) ^ eHalf ℓ k := by
    rw [← pow_add, ← two_mul, ← he]
  have hpe1 : (p : ℤ) ^ (eTot ℓ k - 1) = (p : ℤ) ^ (eHalf ℓ k - 1) * (p : ℤ) ^ eHalf ℓ k := by
    rw [← pow_add]; congr 1; omega
  have hpr_pos : (0 : ℤ) < (p : ℤ) ^ eHalf ℓ k := pow_pos (by omega) _
  have hpr1_pos : (0 : ℤ) < (p : ℤ) ^ (eHalf ℓ k - 1) := pow_pos (by omega) _
  have hL1_pos : (0 : ℤ) < (ℓ : ℤ) ^ (k - 1) := by linarith
  have hpr_27 : (27 : ℤ) ≤ (p : ℤ) ^ eHalf ℓ k := by
    calc (27 : ℤ) = 3 ^ 3 := by norm_num
      _ ≤ (p : ℤ) ^ 3 := pow_le_pow_left₀ (by omega) hp3 3
      _ ≤ (p : ℤ) ^ eHalf ℓ k := pow_le_pow_right₀ (by omega) hr3
  set L1 : ℤ := (ℓ : ℤ) ^ (k - 1)
  have hV_ordA : V 0 < V 2 ∧ V 2 < V 1 := by
    have h12 : V 1 - V 2 = (p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) := by
      dsimp only [V]; rw [hpr_p]; ring
    have h02 : 0 < L1 * V 2 := by
      have hV2_eq : L1 * V 2 = (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) *
          ((p : ℤ) ^ eHalf ℓ k * (L1 * ((p : ℤ) - 1) - (p : ℤ)) - (p : ℤ)) := by
        dsimp only [V, L1]; linear_combination -(p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) *
          (p : ℤ) * h2s
      have h3p : 3 ≤ L1 * ((p : ℤ) - 1) - (p : ℤ) := by nlinarith only [hL1_3, hp3]
      have hp_lt_pr : (p : ℤ) < (p : ℤ) ^ eHalf ℓ k := by nlinarith only [hpr_p, hp2_pr1, hp3]
      rw [hV2_eq]; exact mul_pos (mul_pos hpr1_pos (by omega)) (by nlinarith only [h3p, hp_lt_pr])
    have hV2_pos : 0 < V 2 := by nlinarith only [hL1_pos, h02]
    exact ⟨hV2_pos, by nlinarith only [h12, hpr_pos, hp3]⟩
  have hV_ordB : V 4 < V 5 ∧ V 5 < V 3 := by
    have h45 : V 5 - V 4 = 2 * (p : ℤ) ^ eHalf ℓ k := by dsimp only [V]; ring
    have h35 : L1 * (V 3 - V 5) = (p : ℤ) ^ eHalf ℓ k *
        (L1 * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) - (p : ℤ) ^ eHalf ℓ k - 1) := by
      dsimp only [V, L1]; rw [hpe_sq] at h2N; rw [hpe_sq, hpe1]
      linear_combination -(p : ℤ) * h2N + ((p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) - (p : ℤ)) * h2s +
        L1 * (p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) * hpr_p
    have hlin : 2 * (p : ℤ) ≤ L1 * ((p : ℤ) - 1) := by nlinarith only [hL1_3, hp3]
    have hdiff_pos : 0 < L1 * (V 3 - V 5) := by
      rw [h35]; refine mul_pos hpr_pos ?_
      have : 2 * (p : ℤ) ^ eHalf ℓ k ≤ L1 * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) := by
        nlinarith only [hpr_p, hpr1_pos, hlin]
      linarith only [this, hpr_27]
    exact ⟨by linarith only [h45, hpr_pos], by nlinarith only [hL1_pos, hdiff_pos]⟩
  have hdivA : ∀ i ∈ ({0, 1, 2} : Finset (Fin 6)), (p : ℤ) ^ 2 ∣ L1 * V i := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    obtain ⟨t, ht⟩ := Nat.pow_dvd_pow p (show 2 ≤ eHalf ℓ k - 1 by omega)
    have htZ : (p : ℤ) ^ (eHalf ℓ k - 1) = (p : ℤ) ^ 2 * (t : ℤ) := by exact_mod_cast ht
    rcases hi with rfl | rfl | rfl
    · simp [V]
    · exact dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨(t : ℤ), htZ⟩ _) _) L1
    · exact dvd_mul_of_dvd_right
        (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left ⟨(t : ℤ), htZ⟩ _) _) L1
  have hmodB : ∀ i ∈ ({3, 4, 5} : Finset (Fin 6)), (p : ℤ) ^ 2 ∣ L1 * V i - (p : ℤ) := by
    intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
    obtain ⟨t, ht⟩ := Nat.pow_dvd_pow p (show 2 ≤ eHalf ℓ k by omega)
    have htZ : (p : ℤ) ^ eHalf ℓ k = (p : ℤ) ^ 2 * (t : ℤ) := by exact_mod_cast ht
    rcases hi with rfl | rfl | rfl
    · have h3 : L1 * V 3 - (p : ℤ) =
          (p : ℤ) ^ eHalf ℓ k * ((p : ℤ) ^ eHalf ℓ k * (L1 * ((p : ℤ) - 1) - (p : ℤ))) := by
        have h2N' := h2N; rw [hpe_sq] at h2N'
        dsimp only [V, L1]; rw [hpe_sq]; linear_combination -(p : ℤ) * h2N'
      rw [h3]; nth_rw 1 [htZ]
      exact ⟨(t : ℤ) * ((p : ℤ) ^ eHalf ℓ k * (L1 * ((p : ℤ) - 1) - (p : ℤ))), by ring⟩
    · have h4 : L1 * V 4 - (p : ℤ) = (p : ℤ) ^ eHalf ℓ k *
          (L1 * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) ^ 2 -
            (p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) - 2 * L1 + 1) := by
        dsimp only [V, L1]; rw [hpe1]
        linear_combination -((p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) - (p : ℤ)) * h2s
      rw [h4]; nth_rw 1 [htZ]
      exact ⟨(t : ℤ) * (L1 * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) ^ 2 -
        (p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) - 2 * L1 + 1), by ring⟩
    · have h5 : L1 * V 5 - (p : ℤ) = (p : ℤ) ^ eHalf ℓ k *
          (L1 * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) ^ 2 -
            (p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) + 1) := by
        dsimp only [V, L1]; rw [hpe1]
        linear_combination -((p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) - (p : ℤ)) * h2s
      rw [h5]; nth_rw 1 [htZ]
      exact ⟨(t : ℤ) * (L1 * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) ^ 2 -
        (p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) + 1), by ring⟩
  have hp_ndvd : ¬ (p : ℤ) ^ 2 ∣ (p : ℤ) := fun hdvd ↦ by
    have := Int.le_of_dvd (by omega) hdvd; nlinarith only [this, hp3]
  have hV_inj : Function.Injective V := by
    intro i j hij
    have hAB : ∀ a ∈ ({0, 1, 2} : Finset (Fin 6)), ∀ b ∈ ({3, 4, 5} : Finset (Fin 6)),
        V a ≠ V b := fun a ha b hb h ↦ by
      have hd1 := hdivA a ha; have hd2 := hmodB b hb; rw [← h] at hd2
      exact hp_ndvd (by simpa using dvd_sub hd1 hd2)
    rcases hV_ordA with ⟨h02, h21⟩; rcases hV_ordB with ⟨h45, h53⟩
    have hpart : ∀ x : Fin 6,
        x ∈ ({0, 1, 2} : Finset (Fin 6)) ∨ x ∈ ({3, 4, 5} : Finset (Fin 6)) := by decide
    have hA : ∀ x ∈ ({0, 1, 2} : Finset (Fin 6)), x = 0 ∨ x = 1 ∨ x = 2 := by decide
    have hB : ∀ x ∈ ({3, 4, 5} : Finset (Fin 6)), x = 3 ∨ x = 4 ∨ x = 5 := by decide
    rcases hpart i with hiA | hiB <;> rcases hpart j with hjA | hjB
    · rcases hA i hiA with rfl | rfl | rfl <;> rcases hA j hjA with rfl | rfl | rfl <;>
        first | rfl | omega
    · exact absurd hij (hAB i hiA j hjB)
    · exact absurd hij.symm (hAB j hjA i hiB)
    · rcases hB i hiB with rfl | rfl | rfl <;> rcases hB j hjB with rfl | rfl | rfl <;>
        first | rfl | omega
  intro i j hij
  have hcoe := case4Weight_coe (p := p) (ℓ := ℓ) (k := k) hp2 hℓ hℓ2 hpℓ hk hord hε
  have hwi : ∀ t : Fin 6, case4WeightInt p ℓ k ε t = baseWeightD2 p ℓ k + ε * spsDivP p ℓ k * V t :=
    fun t ↦ by fin_cases t <;> dsimp [case4WeightInt, V, case4FStarZeroWeight,
      case4DeltaZeroWeight, case4NonzeroWeight] <;> ring
  have hVeq : V i = V j := mul_left_cancel₀ hfac (by
    have := congrArg (Nat.cast (R := ℤ)) hij
    rw [hcoe i, hcoe j, hwi i, hwi j] at this; linarith)
  exact hV_inj hVeq

end Distinctness

/-! ### 4. Codeword Weights, Weight Distribution, Polynomial, Enumerator, and Count (`Th2(4)`) -/

section WeightDistribution

/-- Sign $\sigma_\delta \in \{1, -1\}$ selecting the Case-4 weight row for
$f^*(\gamma) \neq 0, \delta \neq 0$ (`Table 5`, `LX2(4)`). -/
noncomputable def case4Sign {p : ℕ} [Fact p.Prime] (ℓ k : ℕ) {Fq : Type*} [Field Fq]
    (α : Fqˣ) (δ : Fq) : ℤ :=
  let i := negIndMod ℓ k α δ
  let σs := (-1 : ℤ) ^ sParam p ℓ k
  let χ1 := quadraticChar (ZMod p) (eTot ℓ k : ZMod p)
  let χ2 := quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)
  if i = 0 then -σs * χ1
  else if i = ℓ ^ k then σs * χ1
  else if i ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then σs * χ2
  else -σs * χ2

/-- Unfolding lemma for `case4Sign`. -/
theorem case4Sign_def {p : ℕ} [Fact p.Prime] (ℓ k : ℕ) {Fq : Type*} [Field Fq]
    (α : Fqˣ) (δ : Fq) :
    case4Sign (p := p) ℓ k α δ =
      let i := negIndMod ℓ k α δ
      let σs := (-1 : ℤ) ^ sParam p ℓ k
      let χ1 := quadraticChar (ZMod p) (eTot ℓ k : ZMod p)
      let χ2 := quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)
      if i = 0 then -σs * χ1
      else if i = ℓ ^ k then σs * χ1
      else if i ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k then σs * χ2
      else -σs * χ2 := (rfl)

private lemma case4Sign_dichotomy {p ℓ k : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ)
    (hk : 0 < k) (hmod : ℓ % p ≠ 1) {Fq : Type*} [Field Fq] (α : Fqˣ) (δ : Fq) :
    case4Sign (p := p) ℓ k α δ = 1 ∨ case4Sign (p := p) ℓ k α δ = -1 := by
  obtain ⟨h1, h2, _⟩ := case3Eta_dichotomy (p := p) hℓ hpℓ hk hmod
  rw [case3Eta1_def] at h1; rw [case3Eta2_def] at h2
  have hs : (-1 : ℤ) ^ sParam p ℓ k = 1 ∨ (-1 : ℤ) ^ sParam p ℓ k = -1 := by
    rcases Nat.even_or_odd (sParam p ℓ k) with h | h
    · exact .inl h.neg_one_pow
    · exact .inr h.neg_one_pow
  dsimp only [case4Sign]
  split_ifs
  · rcases hs with hs | hs <;> rcases h1 with h | h <;> rw [hs, h] <;> norm_num
  · rcases hs with hs | hs <;> rcases h1 with h | h <;> rw [hs, h] <;> norm_num
  · rcases hs with hs | hs <;> rcases h2 with h | h <;> rw [hs, h] <;> norm_num
  · rcases hs with hs | hs <;> rcases h2 with h | h <;> rw [hs, h] <;> norm_num

private lemma case4_Q2_mem_iff (ℓ k x : ℕ) :
    x ∈ {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k ↔
      x = 0 ∨ x = ℓ ^ k ∨ x ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k ∨ x ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k := by
  simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto

/-- Exact Hamming weight of `tracePairMap p (definingSetD2 p ℓ k f) (γ, δ)` for all
$(\gamma, \delta) \neq (0, 0)$ in Case 4 ($\ell \not\equiv 1 \pmod p$, $p \equiv 3 \pmod 4$,
`Table 5`), valid unconditionally for all $k \ge 1$ and all parities of `sParam p ℓ k`. -/
theorem hammingNorm_tracePairMap_definingSetD2_case4 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hfq : IsQuadraticDual p fStar) (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 3) {γ δ : Fq}
    (hgd : (γ, δ) ≠ (0, 0)) :
    hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) (γ, δ)) =
      if fStar γ = 0 then
        if δ = 0 then case4Weight p ℓ k ε 0
        else if negIndMod ℓ k α δ ∈
            {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          case4Weight p ℓ k ε 1
        else case4Weight p ℓ k ε 2
      else if δ = 0 then case4Weight p ℓ k ε 3
      else if negIndMod ℓ k α δ ∈
            {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k ∧
          quadraticChar (ZMod p) (fStar γ) = case4Sign (p := p) ℓ k α δ then
        case4Weight p ℓ k ε 4
      else case4Weight p ℓ k ε 5 := by
  have : CharP Fq p := (Algebra.charP_iff (ZMod p) Fq p).mp inferInstance
  have hp : p.Prime := Fact.out; have hr := eHalf_pos hℓ hℓ2 hk
  have he := (two_mul_eHalf hℓ hℓ2 hk).symm
  have hε := ((isWeaklyRegularBent_def p f fStar ε).mp hf.isWeaklyRegularBent).1
  have hle := (countCodewordZero2_lt_card hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hgd).le
  rw [← Int.natCast_inj, hammingNorm_tracePairMap_eq_card_sub, ← countCodewordZero2_def,
    Nat.cast_sub hle]
  have hD := card_definingSetD2 hp2 hℓ hℓ2 hpℓ hk hord hcard hf; rw [ite_eq_right hmod] at hD
  have hcoe := case4Weight_coe (p := p) (ℓ := ℓ) (k := k) hp2 hℓ hℓ2 hpℓ hk hord hε
  have hpe_sub : (p : ℤ) ^ (2 * eTot ℓ k - 1) =
      baseWeightD2 p ℓ k + (p : ℤ) ^ (2 * eTot ℓ k - 2) := by
    rw [baseWeightD2_def, show 2 * eTot ℓ k - 1 = (2 * eTot ℓ k - 2) + 1 by omega, pow_succ]; ring
  have hpe_s1 : (p : ℤ) ^ eTot ℓ k = (p : ℤ) * (p : ℤ) ^ (eTot ℓ k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpr_s : (p : ℤ) ^ eHalf ℓ k = (p : ℤ) * (p : ℤ) ^ (eHalf ℓ k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpe1_s : (p : ℤ) ^ (eTot ℓ k - 1) =
      (p : ℤ) ^ (eHalf ℓ k - 1) * (p : ℤ) ^ eHalf ℓ k := by rw [← pow_add]; congr 1; omega
  have hN_eq := (case3_int_params hp hp2 hℓ hℓ2 hpℓ hk hord).2.2.2.1; rw [hpe_sub] at hD
  by_cases hfγ : fStar γ = 0
  · rw [ite_eq_left hfγ]; by_cases hδ : δ = 0
    · subst hδ
      have hN := countCodewordZero2_fStar_zero_delta_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq
        (fun h ↦ hgd (Prod.ext h rfl)) hfγ
      rw [ite_eq_right hmod] at hN; rw [ite_eq_left rfl, hcoe 0,
        case4WeightInt_apply, hD, hN]; simp only [ite_true]; ring
    · have hN := countCodewordZero2_fStar_zero_delta_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hf hfq
        hfγ hδ
      rw [ite_eq_right hmod] at hN; rw [ite_eq_right hδ, hD, hN]
      split_ifs <;> simp only [hcoe, case4WeightInt_apply, Fin.reduceEq, ite_true, ite_false,
        case4FStarZeroWeight_def] <;> simp only [hpe_s1, hpe1_s, hpr_s, hN_eq] <;> ring
  · rw [ite_eq_right hfγ]; by_cases hδ : δ = 0
    · subst hδ
      have hN := countCodewordZero2_fStar_ne_zero_delta_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hfγ
      rw [ite_eq_right (fun h : ℓ % p = 1 ∧ p % 4 = 1 ↦ hmod h.1),
        ite_eq_right (fun h : ℓ % p ≠ 1 ∧ p % 4 = 1 ↦ by omega)] at hN
      rw [ite_eq_left rfl, hcoe 3, case4WeightInt_apply, hD, hN]
      simp only [Fin.reduceEq, ite_true, ite_false, case4DeltaZeroWeight_def]; ring
    · rw [ite_eq_right hδ]
      have hN := countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_ne_one_mod_four_three
        hp2 hℓ hℓ2 hpℓ hk hord hcard hα hf hfq hfγ hδ hmod hp4
      have hqγ := quadraticChar_dichotomy hfγ
      have hσ := case4Sign_dichotomy (p := p) hℓ hpℓ hk hmod α δ
      have hQ := case4_Q2_mem_iff ℓ k (negIndMod ℓ k α δ)
      have hiff_eq : ∀ s : ℤ, (s = 1 ∨ s = -1) →
          (if quadraticChar (ZMod p) (fStar γ) = s then
            case4WeightInt p ℓ k ε 4 else case4WeightInt p ℓ k ε 5) =
          baseWeightD2 p ℓ k + ε * spsDivP p ℓ k *
            ((p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) ^ 2 -
              (1 + s * quadraticChar (ZMod p) (fStar γ)) * (p : ℤ) ^ eHalf ℓ k -
              2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) *
                ((p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) - (p : ℤ))) := fun s hs ↦ by
        rcases hs with rfl | rfl <;> rcases hqγ with hq | hq <;>
          simp only [hq, (by decide : (-1 : ℤ) ≠ 1), (by decide : (1 : ℤ) ≠ -1),
            ite_true, ite_false, case4WeightInt, case4NonzeroWeight_def] <;> ring
      simp only [apply_ite (Nat.cast (R := ℤ)), hcoe]
      by_cases h0 : negIndMod ℓ k α δ = 0
      · have hmem : negIndMod ℓ k α δ ∈
            {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k :=
          hQ.mpr (.inl h0)
        have hsig : case4Sign (p := p) ℓ k α δ =
            -(-1 : ℤ) ^ sParam p ℓ k * quadraticChar (ZMod p) (eTot ℓ k : ZMod p) := by
          rw [case4Sign_def]; dsimp only; rw [ite_eq_left h0]
        rw [ite_eq_left h0] at hN; rw [hD, hN]
        have heq := hiff_eq (case4Sign (p := p) ℓ k α δ) hσ
        split_ifs with hcond
        · simp only [hmem, true_and] at hcond; rw [ite_eq_left hcond] at heq
          rw [heq, hsig, hpe_s1, hN_eq]; ring
        · simp only [hmem, true_and] at hcond; rw [ite_eq_right hcond] at heq
          rw [heq, hsig, hpe_s1, hN_eq]; ring
      · by_cases hlk : negIndMod ℓ k α δ = ℓ ^ k
        · have hmem : negIndMod ℓ k α δ ∈
              {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k :=
            hQ.mpr (.inr (.inl hlk))
          have hsig : case4Sign (p := p) ℓ k α δ =
              (-1 : ℤ) ^ sParam p ℓ k * quadraticChar (ZMod p) (eTot ℓ k : ZMod p) := by
            rw [case4Sign_def]; dsimp only; rw [ite_eq_right h0, ite_eq_left hlk]
          rw [ite_eq_right h0, ite_eq_left hlk] at hN; rw [hD, hN]
          have heq := hiff_eq (case4Sign (p := p) ℓ k α δ) hσ
          split_ifs with hcond
          · simp only [hmem, true_and] at hcond; rw [ite_eq_left hcond] at heq
            rw [heq, hsig, hpe_s1, hN_eq]; ring
          · simp only [hmem, true_and] at hcond; rw [ite_eq_right hcond] at heq
            rw [heq, hsig, hpe_s1, hN_eq]; ring
        · by_cases h3 : negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k
          · have hmem : negIndMod ℓ k α δ ∈
                {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k :=
              hQ.mpr (.inr (.inr (.inl h3)))
            have hsig : case4Sign (p := p) ℓ k α δ =
                (-1 : ℤ) ^ sParam p ℓ k *
                  quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p) := by
              rw [case4Sign_def]; dsimp only; rw [ite_eq_right h0, ite_eq_right hlk, ite_eq_left h3]
            rw [ite_eq_right h0, ite_eq_right hlk, ite_eq_left h3] at hN; rw [hD, hN]
            have heq := hiff_eq (case4Sign (p := p) ℓ k α δ) hσ
            split_ifs with hcond
            · simp only [hmem, true_and] at hcond; rw [ite_eq_left hcond] at heq
              rw [heq, hsig, hpe_s1, hN_eq]; ring
            · simp only [hmem, true_and] at hcond; rw [ite_eq_right hcond] at heq
              rw [heq, hsig, hpe_s1, hN_eq]; ring
          · by_cases h2 : negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k
            · have hmem : negIndMod ℓ k α δ ∈
                  {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k :=
                hQ.mpr (.inr (.inr (.inr h2)))
              have hsig : case4Sign (p := p) ℓ k α δ =
                  -(-1 : ℤ) ^ sParam p ℓ k *
                    quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p) := by
                rw [case4Sign_def]; dsimp only
                rw [ite_eq_right h0, ite_eq_right hlk, ite_eq_right h3]
              rw [ite_eq_right h0, ite_eq_right hlk, ite_eq_right h3, ite_eq_left h2] at hN
              rw [hD, hN]
              have heq := hiff_eq (case4Sign (p := p) ℓ k α δ) hσ
              split_ifs with hcond
              · simp only [hmem, true_and] at hcond; rw [ite_eq_left hcond] at heq
                rw [heq, hsig, hpe_s1, hN_eq]; ring
              · simp only [hmem, true_and] at hcond; rw [ite_eq_right hcond] at heq
                rw [heq, hsig, hpe_s1, hN_eq]; ring
            · have hnmem : negIndMod ℓ k α δ ∉
                  {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k := by
                rw [hQ]; tauto
              rw [ite_eq_right h0, ite_eq_right hlk, ite_eq_right h3, ite_eq_right h2] at hN
              rw [ite_eq_right (fun h : _ ∧ _ ↦ hnmem h.1), hD, hN, case4WeightInt_apply]
              simp only [Fin.reduceEq, ite_false, case4NonzeroWeight_def, hpe_s1, hN_eq]; ring

private lemma weightDistribution_case4_of_cls {p ℓ k n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (cls : Fq × Fq → Option (Fin n)) (wFun fFun : Fin n → ℕ)
    (hnone : ∀ gd, cls gd = none ↔ gd = (0, 0))
    (hwt : ∀ gd i, cls gd = some i →
      hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) gd) = wFun i)
    (hcard_i : ∀ i : Fin n, #{gd : Fq × Fq | cls gd = some i} = fFun i) (w : ℕ) :
    (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) + ∑ i : Fin n, if w = wFun i then fFun i else 0 := by
  have hinj : ∀ γ δ : Fq, (γ, δ) ≠ (0, 0) →
      tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) (γ, δ) ≠ 0 := fun _ _ hgd ↦
    tracePairMap_definingSetD2_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hgd
  have h00 : hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) (0, 0)) = 0 := by
    change hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) 0) = 0
    rw [map_zero, hammingNorm_zero]
  rw [weightDistribution_tracePairCode_eq _ hinj w,
    Finset.card_eq_sum_card_fiberwise (f := cls) (t := (Finset.univ : Finset (Option (Fin n))))
      (fun _ _ ↦ Finset.mem_coe.mpr (Finset.mem_univ _)), Fintype.sum_option]
  congr 1
  · have h0 : (Finset.univ.filter fun gd : Fq × Fq ↦
        hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) gd) = w).filter
        (fun gd ↦ cls gd = none) = if w = 0 then {(0, 0)} else ∅ := by
      ext gd; split_ifs with hw0 <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      · exact ⟨fun h ↦ (hnone gd).mp h.2, by rintro rfl; exact ⟨hw0 ▸ h00, (hnone _).mpr rfl⟩⟩
      · exact fun hw hcl ↦ hw0 (by rw [(hnone gd).mp hcl, h00] at hw; exact hw.symm)
    rw [h0]; split_ifs <;> simp
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hi : (Finset.univ.filter fun gd : Fq × Fq ↦
        hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) gd) = w).filter
        (fun gd ↦ cls gd = some i) =
        if w = wFun i then Finset.univ.filter (fun gd ↦ cls gd = some i) else ∅ := by
      ext gd; split_ifs with hwi <;> simp only [Finset.mem_filter, Finset.mem_univ, true_and,
        Finset.notMem_empty, iff_false, not_and]
      · exact ⟨fun h ↦ h.2, fun h ↦ ⟨(hwt gd i h).trans hwi.symm, h⟩⟩
      · exact fun hw hcl ↦ hwi (hw.symm.trans (hwt gd i hcl))
    rw [hi]; split_ifs <;> simp [hcard_i i]

private lemma card_prod_ne_zero_case4 {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    (A B : Fq → Prop) [DecidablePred A] [DecidablePred B]
    (h0 : (∀ γ, A γ → γ ≠ 0) ∨ (∀ δ, B δ → δ ≠ 0)) :
    #{gd : Fq × Fq | gd ≠ (0, 0) ∧ A gd.1 ∧ B gd.2} = #{γ : Fq | A γ} * #{δ : Fq | B δ} := by
  classical
  rw [show (Finset.univ.filter fun gd : Fq × Fq ↦ gd ≠ (0, 0) ∧ A gd.1 ∧ B gd.2) =
      Finset.univ.filter fun gd : Fq × Fq ↦ A gd.1 ∧ B gd.2 by
    ext ⟨γ, δ⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Prod.mk.injEq]
    rcases h0 with hA | hB
    · exact ⟨fun ⟨_, ha, hb⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨fun h ↦ hA γ ha h.1, ha, hb⟩⟩
    · exact ⟨fun ⟨_, ha, hb⟩ ↦ ⟨ha, hb⟩, fun ⟨ha, hb⟩ ↦ ⟨fun h ↦ hB δ hb h.2, ha, hb⟩⟩,
    card_prod_filter_eq A B]

private lemma card_case4_sign_fiber {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {f fStar : Fq → ZMod p}
    {ε : ℤ} (hf : IsRF p f fStar ε) (S : Finset Fq) (σ : Fq → ℤ)
    (hσ : ∀ δ ∈ S, σ δ = 1 ∨ σ δ = -1) :
    (#{gd : Fq × Fq | fStar gd.1 ≠ 0 ∧ gd.2 ∈ S ∧
        quadraticChar (ZMod p) (fStar gd.1) = σ gd.2} : ℤ) =
      (S.card : ℤ) * ((((p - 1) / 2 : ℕ) : ℤ) * case3M2 p ℓ k ε) := by
  classical
  set F : Finset (Fq × Fq) := Finset.univ.filter fun gd ↦
    fStar gd.1 ≠ 0 ∧ gd.2 ∈ S ∧ quadraticChar (ZMod p) (fStar gd.1) = σ gd.2
  have hmaps : Set.MapsTo Prod.snd (F : Set (Fq × Fq)) (S : Set Fq) := fun gd hgd ↦ by
    simp only [F, Finset.mem_coe, Finset.mem_filter] at hgd
    exact Finset.mem_coe.mpr hgd.2.2.1
  rw [Finset.card_eq_sum_card_fiberwise hmaps, Nat.cast_sum]
  have hconst : ∀ δ ∈ S, ((#{gd ∈ F | gd.2 = δ} : ℕ) : ℤ) =
      (((p - 1) / 2 : ℕ) : ℤ) * case3M2 p ℓ k ε := fun δ hδ ↦ by
    have hbij : #{gd ∈ F | gd.2 = δ} =
        #{γ : Fq | fStar γ ≠ 0 ∧ quadraticChar (ZMod p) (fStar γ) = σ δ} := by
      refine Finset.card_bij (fun gd _ ↦ gd.1) (fun ⟨γ, δ'⟩ h ↦ ?_)
        (fun ⟨γ₁, δ₁⟩ h₁ ⟨γ₂, δ₂⟩ h₂ h ↦ ?_) (fun γ hγ ↦ ?_)
      · simp only [F, Finset.mem_filter, Finset.mem_univ, true_and] at h ⊢
        exact ⟨h.1.1, h.2 ▸ h.1.2.2⟩
      · simp only [Finset.mem_filter] at h₁ h₂
        exact Prod.ext h (h₁.2.trans h₂.2.symm)
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hγ
        exact ⟨(γ, δ), Finset.mem_filter.mpr
          ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hγ.1, hδ, hγ.2⟩, rfl⟩, rfl⟩
    rw [hbij, case3M2_def]
    rcases hσ δ hδ with h1 | h1 <;> rw [h1]
    · exact card_filter_fStar_quadraticChar_eq_one hp2 hℓ hℓ2 hk hcard hf
    · exact card_filter_fStar_quadraticChar_eq_neg_one hp2 hℓ hℓ2 hk hcard hf
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

/-- Theorem `Th2(4)` (`Table 5`): exact `Set.weightDistribution` of $\mathcal{C}_{D'}$ in
Case 4 ($\ell \not\equiv 1 \pmod p$, $p \equiv 3 \pmod 4$), valid unconditionally for all
$k \ge 1$ and all parities of $s = (p^{e/2} + 1)/(2\ell^k)$. -/
theorem weightDistribution_definingSetD2_case4 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 3) (w : ℕ) :
    (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) +
        ∑ i : Fin 6, if w = case4Weight p ℓ k ε i then case4Freq p ℓ k ε i else 0 := by
  classical
  have hp : p.Prime := Fact.out
  have hε := ((isWeaklyRegularBent_def p f fStar ε).mp hf.isWeaklyRegularBent).1
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hα : Subgroup.zpowers α = ⊤ := eq_top_iff.mpr fun x _ ↦ hα_gen x
  let Q₂ : Finset ℕ := {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k
  let S_in : Finset Fq := Finset.univ.filter fun δ ↦ δ ≠ 0 ∧ negIndMod ℓ k α δ ∈ Q₂
  let S_out : Finset Fq := Finset.univ.filter fun δ ↦ δ ≠ 0 ∧ negIndMod ℓ k α δ ∉ Q₂
  have hQ₂_sub : Q₂ ⊆ PSet ℓ k := by
    have h0_lt : 0 < 2 * ℓ ^ k := Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)
    have hlk_lt : ℓ ^ k < 2 * ℓ ^ k := by omega
    have hQ₀_sub : ({0, ℓ ^ k} : Finset ℕ) ⊆ PSet ℓ k := fun i hi ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rw [mem_PSet_iff]; rcases hi with rfl | rfl <;> assumption
    rw [show Q₂ = {0, ℓ ^ k} ∪ ((P1Part2 ℓ k ∪ P3Part2 ℓ k) ∪ (P1Part3 ℓ k ∪ P3Part3 ℓ k)) by
      dsimp [Q₂]; ac_rfl]
    exact Finset.union_subset hQ₀_sub (Finset.union_subset
      (P1Part2_union_P3Part2_subset hℓ hℓ2 hk) (P1Part3_union_P3Part3_subset hℓ hℓ2 hk))
  have hQ₂_diff : (PSet ℓ k \ Q₂).card = 2 * (ℓ ^ k - ℓ) := by
    rw [show Q₂ = {0, ℓ ^ k} ∪ ((P1Part2 ℓ k ∪ P3Part2 ℓ k) ∪ (P1Part3 ℓ k ∪ P3Part3 ℓ k)) by
      dsimp [Q₂]; ac_rfl, card_sdiff_zero_lk_P1234 hℓ hℓ2 hk]; omega
  have hQ₂_card : Q₂.card = 2 * ℓ := by
    have hsum := Finset.card_sdiff_add_card_eq_card hQ₂_sub
    rw [hQ₂_diff, card_PSet] at hsum
    have hℓ_le : ℓ ≤ ℓ ^ k := (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos hk); omega
  have hS_in : S_in.card = 2 * (ℓ * expN p ℓ k) := by
    rw [show S_in.card = #{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∈ Q₂} by rfl,
      card_filter_negIndMod_mem hp hp2 hℓ hℓ2 hpℓ hk hord hcard hα hQ₂_sub, hQ₂_card, mul_assoc]
  have hS_out : S_out.card = 2 * ((ℓ ^ k - ℓ) * expN p ℓ k) := by
    rw [show S_out = Finset.univ.filter fun d : Fq ↦ d ≠ 0 ∧ negIndMod ℓ k α d ∈ PSet ℓ k \ Q₂ by
        ext d; simp only [S_out, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
        exact ⟨fun ⟨hd, hn⟩ ↦ ⟨hd, negIndMod_mem_PSet hℓ α d, hn⟩, fun ⟨hd, h⟩ ↦ ⟨hd, h.2⟩⟩,
      card_filter_negIndMod_mem hp hp2 hℓ hℓ2 hpℓ hk hord hcard hα Finset.sdiff_subset,
      hQ₂_diff, mul_assoc]
  let cls : Fq × Fq → Option (Fin 6) := fun gd ↦
    if gd = (0, 0) then none
    else if fStar gd.1 = 0 then
      if gd.2 = 0 then some 0 else if negIndMod ℓ k α gd.2 ∈ Q₂ then some 1 else some 2
    else if gd.2 = 0 then some 3
    else if negIndMod ℓ k α gd.2 ∈ Q₂ ∧
        quadraticChar (ZMod p) (fStar gd.1) = case4Sign (p := p) ℓ k α gd.2 then some 4
    else some 5
  refine weightDistribution_case4_of_cls hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq cls
    (case4Weight p ℓ k ε) (case4Freq p ℓ k ε) (fun gd ↦ ?_) (fun gd i hcl ↦ ?_) (fun i ↦ ?_) w
  · dsimp only [cls]; split_ifs with h0 <;> constructor <;> intro h <;>
      first | rfl | exact h0 | exact absurd h h0 | cases h
  · have hgd : gd ≠ (0, 0) := fun h ↦ by
      rw [h] at hcl; dsimp only [cls] at hcl; rw [ite_eq_left rfl] at hcl; cases hcl
    rw [hammingNorm_tracePairMap_definingSetD2_case4 hp2 hℓ hℓ2 hpℓ hk hord hcard hα hf hfq
      hmod hp4 hgd]
    dsimp only [cls, Q₂] at hcl; split_ifs at hcl with h00 hfγ hδ1 hQ1 hδ2 hQ2 <;> cases hcl
    · rw [ite_eq_left hfγ, ite_eq_left hδ1]
    · rw [ite_eq_left hfγ, ite_eq_right hδ1, ite_eq_left hQ1]
    · rw [ite_eq_left hfγ, ite_eq_right hδ1, ite_eq_right hQ1]
    · rw [ite_eq_right hfγ, ite_eq_left hδ2]
    · rw [ite_eq_right hfγ, ite_eq_right hδ2, ite_eq_left hQ2]
    · rw [ite_eq_right hfγ, ite_eq_right hδ2, ite_eq_right hQ2]
  · have h0 : fStar 0 = 0 := fStar_zero_eq_zero hp2 hf
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have h2half : 2 * (((p - 1) / 2 : ℕ) : ℤ) = (p : ℤ) - 1 := by zify [hp.pos]; omega
    have hℓ_le : ℓ ≤ ℓ ^ k := (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos hk)
    have hsubk : ((ℓ ^ k - ℓ : ℕ) : ℤ) = (ℓ : ℤ) ^ k - ℓ := Int.ofNat_sub hℓ_le
    rw [← Int.natCast_inj, case4Freq_coe hp2 hℓ hℓ2 hk hε i]
    have hσ_dich : ∀ δ : Fq, case4Sign (p := p) ℓ k α δ = 1 ∨ case4Sign (p := p) ℓ k α δ = -1 :=
      fun δ ↦ case4Sign_dichotomy hℓ hpℓ hk hmod α δ
    have hσ_neg : ∀ δ ∈ S_in, -case4Sign (p := p) ℓ k α δ = 1 ∨
        -case4Sign (p := p) ℓ k α δ = -1 := fun δ _ ↦ by
      rcases hσ_dich δ with h | h <;> [right; left] <;> omega
    have hf4 : #{gd : Fq × Fq | cls gd = some 4} =
        #{gd : Fq × Fq | fStar gd.1 ≠ 0 ∧ gd.2 ∈ S_in ∧
          quadraticChar (ZMod p) (fStar gd.1) = case4Sign (p := p) ℓ k α gd.2} := by
      congr 1; ext ⟨γ, δ⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cls, S_in]
      by_cases hfγ : fStar γ = 0
      · by_cases hδ : δ = 0
        · simp [hfγ, hδ]
        · by_cases hQ : negIndMod ℓ k α δ ∈ Q₂ <;> simp [hfγ, hδ, hQ]
      · by_cases hδ : δ = 0 <;> simp [hfγ, hδ]
    have hf5_disj : Disjoint
        (Finset.univ.filter fun gd : Fq × Fq ↦ fStar gd.1 ≠ 0 ∧ gd.2 ∈ S_in ∧
          quadraticChar (ZMod p) (fStar gd.1) = -case4Sign (p := p) ℓ k α gd.2)
        (Finset.univ.filter fun gd : Fq × Fq ↦ fStar gd.1 ≠ 0 ∧ gd.2 ∈ S_out) := by
      rw [Finset.disjoint_left]; intro ⟨γ, δ⟩ h1 h2
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_in, S_out] at h1 h2
      exact h2.2.2 h1.2.1.2
    have hf5 : Finset.univ.filter (fun gd : Fq × Fq ↦ cls gd = some 5) =
        (Finset.univ.filter fun gd : Fq × Fq ↦ fStar gd.1 ≠ 0 ∧ gd.2 ∈ S_in ∧
          quadraticChar (ZMod p) (fStar gd.1) = -case4Sign (p := p) ℓ k α gd.2) ∪
        (Finset.univ.filter fun gd : Fq × Fq ↦ fStar gd.1 ≠ 0 ∧ gd.2 ∈ S_out) := by
      ext ⟨γ, δ⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        cls, S_in, S_out]
      by_cases hfγ : fStar γ = 0
      · by_cases hδ : δ = 0
        · simp [hfγ, hδ]
        · by_cases hQ : negIndMod ℓ k α δ ∈ Q₂ <;> simp [hfγ, hδ, hQ]
      · by_cases hδ : δ = 0
        · simp [hfγ, hδ]
        · have hq := quadraticChar_dichotomy hfγ
          have hs := hσ_dich δ
          have hne_q : quadraticChar (ZMod p) (fStar γ) = -case4Sign (p := p) ℓ k α δ ↔
              quadraticChar (ZMod p) (fStar γ) ≠ case4Sign (p := p) ℓ k α δ := by
            rcases hq with hq | hq <;> rcases hs with hs | hs <;> rw [hq, hs] <;> decide
          by_cases hQ : negIndMod ℓ k α δ ∈ Q₂
          · rw [hne_q]
            by_cases heq : quadraticChar (ZMod p) (fStar γ) = case4Sign (p := p) ℓ k α δ <;>
              simp [hfγ, hδ, hQ, heq]
          · simp [hfγ, hδ, hQ]
    rcases (by decide : ∀ x : Fin 6, x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3 ∨ x = 4 ∨ x = 5) i with
      rfl | rfl | rfl | rfl | rfl | rfl
    · have hc0 : (Finset.univ.filter fun gd : Fq × Fq ↦ cls gd = some 0) =
          Finset.univ.filter fun gd : Fq × Fq ↦
            gd ≠ (0, 0) ∧ (gd.1 ≠ 0 ∧ fStar gd.1 = 0) ∧ gd.2 = 0 := by
        ext ⟨γ, δ⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cls]
        by_cases h00 : (γ, δ) = (0, 0)
        · rcases Prod.ext_iff.mp h00 with ⟨rfl, rfl⟩; simp [h0]
        · by_cases hfγ : fStar γ = 0
          · by_cases hδ : δ = 0
            · have hγ0 : γ ≠ 0 := fun h ↦ h00 (Prod.ext h hδ)
              simp [hfγ, hδ, hγ0]
            · by_cases hQ : negIndMod ℓ k α δ ∈ Q₂ <;> simp [h00, hfγ, hδ, hQ]
          · by_cases hδ : δ = 0
            · simp [hfγ, hδ]
            · split_ifs <;> simp [h00, hfγ, hδ]
      rw [hc0, card_prod_ne_zero_case4 (fun γ ↦ γ ≠ 0 ∧ fStar γ = 0) (fun δ ↦ δ = 0)
          (.inl fun _ h ↦ h.1), show #{d : Fq | d = 0} = 1 by simp [Finset.filter_eq'], mul_one,
        card_filter_fStar_eq_zero_ne_zero hp2 hℓ hℓ2 hk hcard hf]
      dsimp only [case4FreqInt]; rw [case3M1_def]
    · have hc1 : (Finset.univ.filter fun gd : Fq × Fq ↦ cls gd = some 1) =
          Finset.univ.filter fun gd : Fq × Fq ↦ gd ≠ (0, 0) ∧ fStar gd.1 = 0 ∧ gd.2 ∈ S_in := by
        ext ⟨γ, δ⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cls, S_in]
        by_cases h00 : (γ, δ) = (0, 0)
        · rcases Prod.ext_iff.mp h00 with ⟨rfl, rfl⟩; simp
        · by_cases hfγ : fStar γ = 0
          · by_cases hδ : δ = 0
            · simp [hfγ, hδ]
            · by_cases hQ : negIndMod ℓ k α δ ∈ Q₂ <;> simp [h00, hfγ, hδ, hQ]
          · by_cases hδ : δ = 0
            · simp [hfγ, hδ]
            · split_ifs <;> simp [h00, hfγ, hδ]
      rw [hc1, card_prod_ne_zero_case4 (fun γ ↦ fStar γ = 0) (fun δ ↦ δ ∈ S_in)
          (.inr fun _ h ↦ (Finset.mem_filter.mp h).2.1),
        show #{δ : Fq | δ ∈ S_in} = S_in.card by simp, hS_in, Nat.cast_mul,
        card_filter_fStar_eq_zero hp2 hℓ hℓ2 hk hcard hf]
      dsimp only [case4FreqInt]; rw [case3M1_def]; push_cast; ring
    · have hc2 : (Finset.univ.filter fun gd : Fq × Fq ↦ cls gd = some 2) =
          Finset.univ.filter fun gd : Fq × Fq ↦ gd ≠ (0, 0) ∧ fStar gd.1 = 0 ∧ gd.2 ∈ S_out := by
        ext ⟨γ, δ⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cls, S_out]
        by_cases h00 : (γ, δ) = (0, 0)
        · rcases Prod.ext_iff.mp h00 with ⟨rfl, rfl⟩; simp
        · by_cases hfγ : fStar γ = 0
          · by_cases hδ : δ = 0
            · simp [hfγ, hδ]
            · by_cases hQ : negIndMod ℓ k α δ ∈ Q₂ <;> simp [h00, hfγ, hδ, hQ]
          · by_cases hδ : δ = 0
            · simp [hfγ, hδ]
            · split_ifs <;> simp [h00, hfγ, hδ]
      rw [hc2, card_prod_ne_zero_case4 (fun γ ↦ fStar γ = 0) (fun δ ↦ δ ∈ S_out)
          (.inr fun _ h ↦ (Finset.mem_filter.mp h).2.1),
        show #{δ : Fq | δ ∈ S_out} = S_out.card by simp, hS_out, Nat.cast_mul,
        card_filter_fStar_eq_zero hp2 hℓ hℓ2 hk hcard hf]
      dsimp only [case4FreqInt]; rw [case3M1_def]; push_cast; rw [hsubk]; ring
    · have hc3 : (Finset.univ.filter fun gd : Fq × Fq ↦ cls gd = some 3) =
          Finset.univ.filter fun gd : Fq × Fq ↦ gd ≠ (0, 0) ∧ fStar gd.1 ≠ 0 ∧ gd.2 = 0 := by
        ext ⟨γ, δ⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, cls]
        by_cases h00 : (γ, δ) = (0, 0)
        · rcases Prod.ext_iff.mp h00 with ⟨rfl, rfl⟩; simp [h0]
        · by_cases hfγ : fStar γ = 0
          · by_cases hδ : δ = 0
            · simp [hfγ, hδ]
            · by_cases hQ : negIndMod ℓ k α δ ∈ Q₂ <;> simp [h00, hfγ, hδ, hQ]
          · by_cases hδ : δ = 0
            · simp [hfγ, hδ]
            · split_ifs <;> simp [h00, hfγ, hδ]
      rw [hc3, card_prod_ne_zero_case4 (fun γ ↦ fStar γ ≠ 0) (fun δ ↦ δ = 0)
          (.inl fun _ h hγ ↦ h (hγ ▸ h0)), show #{d : Fq | d = 0} = 1 by simp [Finset.filter_eq'],
        mul_one, card_filter_fStar_ne_zero hp2 hℓ hℓ2 hk hcard hf]
      dsimp only [case4FreqInt]; rw [case3M2_def]
    · rw [hf4, card_case4_sign_fiber hp2 hℓ hℓ2 hk hcard hf S_in (case4Sign (p := p) ℓ k α)
        (fun δ _ ↦ hσ_dich δ), hS_in]
      dsimp only [case4FreqInt]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      linear_combination ((ℓ : ℤ) * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε) * h2half
    · rw [hf5, Finset.card_union_of_disjoint hf5_disj, Nat.cast_add,
        card_case4_sign_fiber hp2 hℓ hℓ2 hk hcard hf S_in (fun δ ↦ -case4Sign (p := p) ℓ k α δ)
          hσ_neg, hS_in]
      have hout : (#{gd : Fq × Fq | fStar gd.1 ≠ 0 ∧ gd.2 ∈ S_out} : ℤ) =
          ((p : ℤ) - 1) * (2 * ((ℓ : ℤ) ^ k - ℓ) * (expN p ℓ k : ℤ)) * case3M2 p ℓ k ε := by
        rw [show (Finset.univ.filter fun gd : Fq × Fq ↦ fStar gd.1 ≠ 0 ∧ gd.2 ∈ S_out) =
            Finset.univ.filter fun gd : Fq × Fq ↦
              gd ≠ (0, 0) ∧ fStar gd.1 ≠ 0 ∧ gd.2 ∈ S_out by
          ext ⟨γ, δ⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, S_out]
          exact ⟨fun ⟨h1, h2⟩ ↦ ⟨fun h ↦ h2.1 (congrArg Prod.snd h), h1, h2⟩, fun ⟨_, h⟩ ↦ h⟩,
          card_prod_ne_zero_case4 (fun γ ↦ fStar γ ≠ 0) (fun δ ↦ δ ∈ S_out)
            (.inl fun _ h hγ ↦ h (hγ ▸ h0)),
          show #{δ : Fq | δ ∈ S_out} = S_out.card by simp, hS_out, Nat.cast_mul,
          card_filter_fStar_ne_zero hp2 hℓ hℓ2 hk hcard hf, ← case3M2_def]
        push_cast; rw [hsubk]; ring
      rw [hout]; dsimp only [case4FreqInt]
      simp only [Nat.cast_mul, Nat.cast_ofNat]
      linear_combination ((ℓ : ℤ) * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε) * h2half

/-- Theorem `Th2(4)`: closed-form one-variable `Set.weightPolynomial` of $\mathcal{C}_{D'}$
in Case 4 ($\ell \not\equiv 1 \pmod p$, $p \equiv 3 \pmod 4$, `Table 5`), valid unconditionally for
all $k \ge 1$. -/
theorem weightPolynomial_definingSetD2_case4 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 3) :
    (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightPolynomial =
      1 + ∑ i : Fin 6, (case4Freq p ℓ k ε i) • Polynomial.X ^ case4Weight p ℓ k ε i :=
  weightPolynomial_of_weightDistribution _ Finset.univ _ _
    (weightDistribution_definingSetD2_case4 hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hmod hp4)

/-- Theorem `Th2(4)`: closed-form homogeneous `Set.weightEnumerator` of $\mathcal{C}_{D'}$ in
Case 4 ($\ell \not\equiv 1 \pmod p$, $p \equiv 3 \pmod 4$, `Table 5`), valid unconditionally for
all $k \ge 1$. -/
theorem weightEnumerator_definingSetD2_case4 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 3) :
    let n := case4Length p ℓ k ε
    (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightEnumerator =
      MvPolynomial.X 0 ^ n +
        ∑ i : Fin 6, (case4Freq p ℓ k ε i) •
          (MvPolynomial.X 0 ^ (n - case4Weight p ℓ k ε i) *
            MvPolynomial.X 1 ^ case4Weight p ℓ k ε i) := by
  have hn : Fintype.card ↥(definingSetD2 p ℓ k (Fq := Fq) f) = case4Length p ℓ k ε := by
    rw [Fintype.card_coe, case4Length_eq_card hp2 hℓ hℓ2 hpℓ hk hord hcard hf hmod]
  simpa only [hn] using weightEnumerator_of_weightPolynomial _ Finset.univ _ _
    (weightPolynomial_definingSetD2_case4 hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hmod hp4)

/-- Theorem `Th2(4)`: $\mathcal{C}_{D'}$ is an at-most-$6$-weight linear code in Case 4
($\ell \not\equiv 1 \pmod p$, $p \equiv 3 \pmod 4$, `Table 5`), valid unconditionally for all
$k \ge 1$. -/
theorem nonzeroWeightCount_definingSetD2_case4 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 3) :
    #{w ∈ Finset.Icc 1 (case4Length p ℓ k ε) |
        (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
          Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w ≠ 0} ≤ 6 :=
  (card_nonzero_weights_le _ (case4Length p ℓ k ε) (Finset.univ : Finset (Fin 6)) _ _
    (weightDistribution_definingSetD2_case4 hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hmod
      hp4)).trans (by simp)

/-- Theorem `Th2(4)`: when $2 \le k$, $\mathcal{C}_{D'}$ has exactly $6$ distinct nonzero
weights in Case 4 ($\ell \not\equiv 1 \pmod p$, $p \equiv 3 \pmod 4$, `Table 5`). -/
theorem nonzeroWeightCount_definingSetD2_case4_of_two_le_k {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk2 : 2 ≤ k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 3) :
    #{w ∈ Finset.Icc 1 (case4Length p ℓ k ε) |
        (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
          Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w ≠ 0} = 6 := by
  have hε := ((isWeaklyRegularBent_def p f fStar ε).mp hf.isWeaklyRegularBent).1
  have hk : 0 < k := by omega
  have hdist := weightDistribution_definingSetD2_case4 hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq
    hmod hp4
  have hfp := case4Freq_pos hp2 hℓ hℓ2 hpℓ hk2 hord hε
  have hle : ∀ i : Fin 6, case4Weight p ℓ k ε i ≤ case4Length p ℓ k ε := fun i ↦ by
    rw [← case4Length_eq_card hp2 hℓ hℓ2 hpℓ hk hord hcard hf hmod, ← Fintype.card_coe]
    by_contra! hgt
    have h0 := Set.weightDistribution_eq_zero_of_card_lt
      (C := (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p))) hgt
    rw [hdist (case4Weight p ℓ k ε i)] at h0
    have hsum : case4Freq p ℓ k ε i ≤ ∑ j : Fin 6,
        if case4Weight p ℓ k ε i = case4Weight p ℓ k ε j then case4Freq p ℓ k ε j else 0 :=
      (Finset.single_le_sum (fun j _ ↦ by split_ifs <;> omega) (Finset.mem_univ i)).trans'
        (by simp)
    have := hfp i; omega
  exact (card_nonzero_weights_of_distinct _ (case4Length p ℓ k ε) Finset.univ _ _ hdist
    (fun i _ ↦ case4Weight_pos hp2 hℓ hℓ2 hpℓ hk hord hε i) (fun i _ ↦ hle i) (fun i _ ↦ hfp i)
    (fun _ _ _ _ h ↦ weights_distinct_definingSetD2_case4 hp2 hℓ hℓ2 hpℓ hk2 hord hε h)).trans
    (by simp)

end WeightDistribution

end Papers.arxiv_2510_25578
