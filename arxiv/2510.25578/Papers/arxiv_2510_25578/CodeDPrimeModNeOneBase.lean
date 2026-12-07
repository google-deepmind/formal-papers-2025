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

import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2510_25578.Partitions

/-!
# Table Definitions and Distinctness for `C_{D'}` (`ℓ ≢ 1 (mod p)`, `p ≡ 1 (mod 4)`)

Defines Table 3 (`case3EqWeight`, `case3EqFreq`) and Table 4 (`case3NegWeight`, `case3NegFreq`)
parameters, proves positivity (`*_pos`), `ℂ`/`Real.sqrt` companion identities (`*_div`), and
pairwise weight distinctness (`weights_distinct_definingSetD2_case3_{eq,neg}`) for $2 \le k$.

## Source correspondence

* `main.tex`: Section 4 (Theorem 2 part `(3)`, lines 1263–1316).
-/

public section

namespace Papers.arxiv_2510_25578

open Finset

/-! ### 1. Arithmetic Parameters, `ℤ` / `ℕ` Table Weights and Frequencies -/

section Definitions

/-- Character-sum quantity $T = \eta_1(t_1) + (\ell - 1)\eta_1(t_2)$ with
$t_1 = \phi(\ell^k) \pmod p$ and $t_2 = \ell^{k - 1} \pmod p$. -/
def case3T (p ℓ k : ℕ) [Fact p.Prime] : ℤ :=
  quadraticChar (ZMod p) (eTot ℓ k : ZMod p) +
    ((ℓ : ℤ) - 1) * quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)

/-- Unfolding lemma for `case3T`. -/
theorem case3T_def (p ℓ k : ℕ) [Fact p.Prime] :
    case3T p ℓ k = quadraticChar (ZMod p) (eTot ℓ k : ZMod p) +
      ((ℓ : ℤ) - 1) * quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p) := (rfl)

/-- Quadratic character $\eta_1(t_1)$ with $t_1 = \phi(\ell^k) \pmod p$. -/
def case3Eta1 (p ℓ k : ℕ) [Fact p.Prime] : ℤ := quadraticChar (ZMod p) (eTot ℓ k : ZMod p)

/-- Unfolding lemma for `case3Eta1`. -/
theorem case3Eta1_def (p ℓ k : ℕ) [Fact p.Prime] :
    case3Eta1 p ℓ k = quadraticChar (ZMod p) (eTot ℓ k : ZMod p) := (rfl)

/-- Quadratic character $\eta_1(t_2)$ with $t_2 = \ell^{k - 1} \pmod p$. -/
def case3Eta2 (p ℓ k : ℕ) [Fact p.Prime] : ℤ :=
  quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)

/-- Unfolding lemma for `case3Eta2`. -/
theorem case3Eta2_def (p ℓ k : ℕ) [Fact p.Prime] :
    case3Eta2 p ℓ k = quadraticChar (ZMod p) ((ℓ ^ (k - 1) : ℕ) : ZMod p) := (rfl)

/-- Base weight $p^{2e - 2}(p - 1)$ appearing in every nonzero row of Tables 3–4. -/
def baseWeightD2 (p ℓ k : ℕ) : ℤ := (p : ℤ) ^ (2 * eTot ℓ k - 2) * ((p : ℤ) - 1)

/-- Unfolding lemma for `baseWeightD2`. -/
theorem baseWeightD2_def (p ℓ k : ℕ) :
    baseWeightD2 p ℓ k = (p : ℤ) ^ (2 * eTot ℓ k - 2) * ((p : ℤ) - 1) := (rfl)

/-- Integer weight for $f^*(\gamma) = 0, \delta \neq 0$ (`c = 1` for `i_δ ∈ Q₂`, `c = 0` else). -/
def case3FStarZeroWeight (p ℓ k : ℕ) (ε c : ℤ) : ℤ :=
  baseWeightD2 p ℓ k + ε * (p : ℤ) ^ (eTot ℓ k - 2) * ((p : ℤ) - 1) *
    ((p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) + c * (p : ℤ) -
      2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (p : ℤ))

/-- Unfolding lemma for `case3FStarZeroWeight`. -/
theorem case3FStarZeroWeight_def (p ℓ k : ℕ) (ε c : ℤ) :
    case3FStarZeroWeight p ℓ k ε c = baseWeightD2 p ℓ k + ε * (p : ℤ) ^ (eTot ℓ k - 2) *
      ((p : ℤ) - 1) * ((p : ℤ) ^ eHalf ℓ k * ((p : ℤ) - 1) + c * (p : ℤ) -
        2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) * (p : ℤ)) := (rfl)

/-- Integer weight for $f^*(\gamma) \neq 0, \delta = 0$ (`σ ∈ {1, -1}`). -/
def case3DeltaZeroWeight (p ℓ k : ℕ) [Fact p.Prime] (ε σ : ℤ) : ℤ :=
  baseWeightD2 p ℓ k + ε * (p : ℤ) ^ (eHalf ℓ k - 1) *
    ((p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) -
      2 * (expN p ℓ k : ℤ) * ((p : ℤ) * (ℓ : ℤ) + σ * case3T p ℓ k))

/-- Unfolding lemma for `case3DeltaZeroWeight`. -/
theorem case3DeltaZeroWeight_def (p ℓ k : ℕ) [Fact p.Prime] (ε σ : ℤ) :
    case3DeltaZeroWeight p ℓ k ε σ = baseWeightD2 p ℓ k + ε * (p : ℤ) ^ (eHalf ℓ k - 1) *
      ((p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) -
        2 * (expN p ℓ k : ℤ) * ((p : ℤ) * (ℓ : ℤ) + σ * case3T p ℓ k)) := (rfl)

/-- Integer weight for $f^*(\gamma) \neq 0, \delta \neq 0$ (`τ ∈ {1, -1}`, `c ∈ {0, 2}`). -/
def case3NonzeroWeight (p ℓ k : ℕ) [Fact p.Prime] (ε τ c : ℤ) : ℤ :=
  baseWeightD2 p ℓ k + ε * (p : ℤ) ^ (eHalf ℓ k - 1) *
    ((p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) ^ 2 - 2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ) +
      2 * (sParam p ℓ k : ℤ) * ((ℓ : ℤ) * (p : ℤ) ^ eHalf ℓ k + τ * case3T p ℓ k) -
      c * (p : ℤ) ^ eHalf ℓ k)

/-- Unfolding lemma for `case3NonzeroWeight`. -/
theorem case3NonzeroWeight_def (p ℓ k : ℕ) [Fact p.Prime] (ε τ c : ℤ) :
    case3NonzeroWeight p ℓ k ε τ c = baseWeightD2 p ℓ k + ε * (p : ℤ) ^ (eHalf ℓ k - 1) *
      ((p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) ^ 2 - 2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ) +
        2 * (sParam p ℓ k : ℤ) * ((ℓ : ℤ) * (p : ℤ) ^ eHalf ℓ k + τ * case3T p ℓ k) -
        c * (p : ℤ) ^ eHalf ℓ k) := (rfl)

/-- Shared frequency factor $p^{e - 1} + \varepsilon (p - 1) \sqrt{p^*}^e / p$. -/
def case3M1 (p ℓ k : ℕ) (ε : ℤ) : ℤ :=
  (p : ℤ) ^ (eTot ℓ k - 1) + ε * ((p : ℤ) - 1) * spsDivP p ℓ k

/-- Unfolding lemma for `case3M1`. -/
theorem case3M1_def (p ℓ k : ℕ) (ε : ℤ) :
    case3M1 p ℓ k ε = (p : ℤ) ^ (eTot ℓ k - 1) + ε * ((p : ℤ) - 1) * spsDivP p ℓ k := (rfl)

/-- Shared frequency factor $p^{e - 1} - \varepsilon \sqrt{p^*}^e / p$. -/
def case3M2 (p ℓ k : ℕ) (ε : ℤ) : ℤ := (p : ℤ) ^ (eTot ℓ k - 1) - ε * spsDivP p ℓ k

/-- Unfolding lemma for `case3M2`. -/
theorem case3M2_def (p ℓ k : ℕ) (ε : ℤ) :
    case3M2 p ℓ k ε = (p : ℤ) ^ (eTot ℓ k - 1) - ε * spsDivP p ℓ k := (rfl)

/-- Integer table of the 8 nonzero weights in Table 3 ($\eta_1(t_1) = \eta_1(t_2)$). -/
def case3EqWeightInt (p ℓ k : ℕ) [Fact p.Prime] (ε : ℤ) : Fin 8 → ℤ
  | 0 => baseWeightD2 p ℓ k | 1 => case3FStarZeroWeight p ℓ k ε 1
  | 2 => case3FStarZeroWeight p ℓ k ε 0 | 3 => case3DeltaZeroWeight p ℓ k ε 1
  | 4 => case3DeltaZeroWeight p ℓ k ε (-1)
  | 5 => case3NonzeroWeight p ℓ k ε (case3Eta1 p ℓ k) 2
  | 6 => case3NonzeroWeight p ℓ k ε (-case3Eta1 p ℓ k) 0
  | 7 => case3NonzeroWeight p ℓ k ε (case3Eta1 p ℓ k) 0

/-- Unfolding lemma for `case3EqWeightInt`. -/
theorem case3EqWeightInt_eq (p ℓ k : ℕ) [Fact p.Prime] (ε : ℤ) (i : Fin 8) :
    case3EqWeightInt p ℓ k ε i =
      if i = 0 then baseWeightD2 p ℓ k else if i = 1 then case3FStarZeroWeight p ℓ k ε 1
      else if i = 2 then case3FStarZeroWeight p ℓ k ε 0
      else if i = 3 then case3DeltaZeroWeight p ℓ k ε 1
      else if i = 4 then case3DeltaZeroWeight p ℓ k ε (-1)
      else if i = 5 then case3NonzeroWeight p ℓ k ε (case3Eta1 p ℓ k) 2
      else if i = 6 then case3NonzeroWeight p ℓ k ε (-case3Eta1 p ℓ k) 0
      else case3NonzeroWeight p ℓ k ε (case3Eta1 p ℓ k) 0 := by fin_cases i <;> rfl

/-- Integer table of the 8 nonzero-weight frequencies in Table 3. -/
def case3EqFreqInt (p ℓ k : ℕ) (ε : ℤ) : Fin 8 → ℤ
  | 0 => case3M1 p ℓ k ε - 1
  | 1 => 2 * (ℓ : ℤ) * (expN p ℓ k : ℤ) * case3M1 p ℓ k ε
  | 2 => (2 * (ℓ : ℤ) ^ k - 2 * (ℓ : ℤ)) * (expN p ℓ k : ℤ) * case3M1 p ℓ k ε
  | 3 | 4 => (((p - 1) / 2 : ℕ) : ℤ) * case3M2 p ℓ k ε
  | 5 => ((p : ℤ) - 1) * (ℓ : ℤ) * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε
  | 6 => ((p : ℤ) - 1) * (ℓ : ℤ) ^ k * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε
  | 7 => ((p : ℤ) - 1) * ((ℓ : ℤ) ^ k - (ℓ : ℤ)) * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε

/-- Unfolding lemma for `case3EqFreqInt`. -/
theorem case3EqFreqInt_eq (p ℓ k : ℕ) (ε : ℤ) (i : Fin 8) :
    case3EqFreqInt p ℓ k ε i =
      if i = 0 then case3M1 p ℓ k ε - 1
      else if i = 1 then 2 * (ℓ : ℤ) * (expN p ℓ k : ℤ) * case3M1 p ℓ k ε
      else if i = 2 then (2 * (ℓ : ℤ) ^ k - 2 * (ℓ : ℤ)) * (expN p ℓ k : ℤ) * case3M1 p ℓ k ε
      else if i = 3 then (((p - 1) / 2 : ℕ) : ℤ) * case3M2 p ℓ k ε
      else if i = 4 then (((p - 1) / 2 : ℕ) : ℤ) * case3M2 p ℓ k ε
      else if i = 5 then ((p : ℤ) - 1) * (ℓ : ℤ) * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε
      else if i = 6 then ((p : ℤ) - 1) * (ℓ : ℤ) ^ k * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε
      else ((p : ℤ) - 1) * ((ℓ : ℤ) ^ k - (ℓ : ℤ)) * (expN p ℓ k : ℤ) *
        case3M2 p ℓ k ε := by fin_cases i <;> rfl

/-- Natural-number nonzero weights in Table 3 ($\eta_1(t_1) = \eta_1(t_2)$). -/
def case3EqWeight (p ℓ k : ℕ) [Fact p.Prime] (ε : ℤ) (i : Fin 8) : ℕ :=
  (case3EqWeightInt p ℓ k ε i).toNat

/-- Unfolding lemma for `case3EqWeight`. -/
theorem case3EqWeight_def (p ℓ k : ℕ) [Fact p.Prime] (ε : ℤ) (i : Fin 8) :
    case3EqWeight p ℓ k ε i = (case3EqWeightInt p ℓ k ε i).toNat := (rfl)

/-- Natural-number frequencies in Table 3 ($\eta_1(t_1) = \eta_1(t_2)$). -/
def case3EqFreq (p ℓ k : ℕ) (ε : ℤ) (i : Fin 8) : ℕ := (case3EqFreqInt p ℓ k ε i).toNat

/-- Unfolding lemma for `case3EqFreq`. -/
theorem case3EqFreq_def (p ℓ k : ℕ) (ε : ℤ) (i : Fin 8) :
    case3EqFreq p ℓ k ε i = (case3EqFreqInt p ℓ k ε i).toNat := (rfl)

/-- Integer table of the 9 nonzero weights in Table 4 ($\eta_1(t_1) = -\eta_1(t_2)$). -/
def case3NegWeightInt (p ℓ k : ℕ) [Fact p.Prime] (ε : ℤ) : Fin 9 → ℤ
  | 0 => baseWeightD2 p ℓ k | 1 => case3FStarZeroWeight p ℓ k ε 1
  | 2 => case3FStarZeroWeight p ℓ k ε 0 | 3 => case3DeltaZeroWeight p ℓ k ε 1
  | 4 => case3DeltaZeroWeight p ℓ k ε (-1)
  | 5 => case3NonzeroWeight p ℓ k ε (case3Eta1 p ℓ k) 2
  | 6 => case3NonzeroWeight p ℓ k ε (case3Eta1 p ℓ k) 0
  | 7 => case3NonzeroWeight p ℓ k ε (-case3Eta1 p ℓ k) 2
  | 8 => case3NonzeroWeight p ℓ k ε (-case3Eta1 p ℓ k) 0

/-- Unfolding lemma for `case3NegWeightInt`. -/
theorem case3NegWeightInt_eq (p ℓ k : ℕ) [Fact p.Prime] (ε : ℤ) (i : Fin 9) :
    case3NegWeightInt p ℓ k ε i =
      if i = 0 then baseWeightD2 p ℓ k else if i = 1 then case3FStarZeroWeight p ℓ k ε 1
      else if i = 2 then case3FStarZeroWeight p ℓ k ε 0
      else if i = 3 then case3DeltaZeroWeight p ℓ k ε 1
      else if i = 4 then case3DeltaZeroWeight p ℓ k ε (-1)
      else if i = 5 then case3NonzeroWeight p ℓ k ε (case3Eta1 p ℓ k) 2
      else if i = 6 then case3NonzeroWeight p ℓ k ε (case3Eta1 p ℓ k) 0
      else if i = 7 then case3NonzeroWeight p ℓ k ε (-case3Eta1 p ℓ k) 2
      else case3NonzeroWeight p ℓ k ε (-case3Eta1 p ℓ k) 0 := by fin_cases i <;> rfl

/-- Integer table of the 9 nonzero-weight frequencies in Table 4. -/
def case3NegFreqInt (p ℓ k : ℕ) (ε : ℤ) : Fin 9 → ℤ
  | 0 => case3M1 p ℓ k ε - 1
  | 1 => 2 * (ℓ : ℤ) * (expN p ℓ k : ℤ) * case3M1 p ℓ k ε
  | 2 => (2 * (ℓ : ℤ) ^ k - 2 * (ℓ : ℤ)) * (expN p ℓ k : ℤ) * case3M1 p ℓ k ε
  | 3 | 4 => (((p - 1) / 2 : ℕ) : ℤ) * case3M2 p ℓ k ε
  | 5 => ((p : ℤ) - 1) * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε
  | 6 => ((p : ℤ) - 1) * ((ℓ : ℤ) ^ k - 1) * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε
  | 7 => ((p : ℤ) - 1) * ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε
  | 8 => ((p : ℤ) - 1) * ((ℓ : ℤ) ^ k - (ℓ : ℤ) + 1) * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε

/-- Unfolding lemma for `case3NegFreqInt`. -/
theorem case3NegFreqInt_eq (p ℓ k : ℕ) (ε : ℤ) (i : Fin 9) :
    case3NegFreqInt p ℓ k ε i =
      if i = 0 then case3M1 p ℓ k ε - 1
      else if i = 1 then 2 * (ℓ : ℤ) * (expN p ℓ k : ℤ) * case3M1 p ℓ k ε
      else if i = 2 then (2 * (ℓ : ℤ) ^ k - 2 * (ℓ : ℤ)) * (expN p ℓ k : ℤ) * case3M1 p ℓ k ε
      else if i = 3 then (((p - 1) / 2 : ℕ) : ℤ) * case3M2 p ℓ k ε
      else if i = 4 then (((p - 1) / 2 : ℕ) : ℤ) * case3M2 p ℓ k ε
      else if i = 5 then ((p : ℤ) - 1) * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε
      else if i = 6 then ((p : ℤ) - 1) * ((ℓ : ℤ) ^ k - 1) * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε
      else if i = 7 then ((p : ℤ) - 1) * ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε
      else ((p : ℤ) - 1) * ((ℓ : ℤ) ^ k - (ℓ : ℤ) + 1) * (expN p ℓ k : ℤ) *
        case3M2 p ℓ k ε := by fin_cases i <;> rfl

/-- Natural-number nonzero weights in Table 4 ($\eta_1(t_1) = -\eta_1(t_2)$). -/
def case3NegWeight (p ℓ k : ℕ) [Fact p.Prime] (ε : ℤ) (i : Fin 9) : ℕ :=
  (case3NegWeightInt p ℓ k ε i).toNat

/-- Unfolding lemma for `case3NegWeight`. -/
theorem case3NegWeight_def (p ℓ k : ℕ) [Fact p.Prime] (ε : ℤ) (i : Fin 9) :
    case3NegWeight p ℓ k ε i = (case3NegWeightInt p ℓ k ε i).toNat := (rfl)

/-- Natural-number frequencies in Table 4 ($\eta_1(t_1) = -\eta_1(t_2)$). -/
def case3NegFreq (p ℓ k : ℕ) (ε : ℤ) (i : Fin 9) : ℕ := (case3NegFreqInt p ℓ k ε i).toNat

/-- Unfolding lemma for `case3NegFreq`. -/
theorem case3NegFreq_def (p ℓ k : ℕ) (ε : ℤ) (i : Fin 9) :
    case3NegFreq p ℓ k ε i = (case3NegFreqInt p ℓ k ε i).toNat := (rfl)

/-- Code length $n_2$ of $\mathcal{C}_{D'}$ when $\ell \not\equiv 1 \pmod p$ and
$p \equiv 1 \pmod 4$. -/
def case3Length (p ℓ k : ℕ) (ε : ℤ) : ℕ :=
  ((p : ℤ) ^ (2 * eTot ℓ k - 1) - 1 + ε * spsDivP p ℓ k *
    ((p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) - 2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ))).toNat

/-- Unfolding lemma for `case3Length`. -/
theorem case3Length_def (p ℓ k : ℕ) (ε : ℤ) :
    case3Length p ℓ k ε = ((p : ℤ) ^ (2 * eTot ℓ k - 1) - 1 + ε * spsDivP p ℓ k *
      ((p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) -
        2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ))).toNat := (rfl)

end Definitions

/-! ### 2. Dichotomy, Positivity, Cast Bridges, and Verbatim `ℂ` Companion Formulas -/

section ArithmeticAndCompanions

private lemma abs_qChar_le_one' {p : ℕ} [Fact p.Prime] (x : ZMod p) :
    |quadraticChar (ZMod p) x| ≤ 1 := by
  by_cases hx : x = 0; · subst hx; simp
  · rcases quadraticChar_dichotomy hx with h | h <;> rw [h] <;> decide

private lemma case3T_abs_le {p ℓ k : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime) :
    |case3T p ℓ k| ≤ (ℓ : ℤ) := by
  rw [case3T_def]; refine (abs_add_le _ _).trans ?_
  have hℓ1 : (1 : ℤ) ≤ ℓ := by exact_mod_cast hℓ.one_lt.le
  rw [abs_mul, abs_of_nonneg (by omega : (0 : ℤ) ≤ (ℓ : ℤ) - 1)]
  nlinarith [abs_qChar_le_one' (p := p) (eTot ℓ k : ZMod p),
    abs_qChar_le_one' (p := p) ((ℓ ^ (k - 1) : ℕ) : ZMod p)]

private lemma case3_abs_mul_T_le {p ℓ k : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime) {s : ℤ}
    (hs : |s| ≤ 1) : -(ℓ : ℤ) ≤ s * case3T p ℓ k ∧ s * case3T p ℓ k ≤ ℓ := by
  rw [← abs_le, abs_mul]
  exact (mul_le_mul hs (case3T_abs_le (p := p) (k := k) hℓ) (abs_nonneg _) zero_le_one).trans_eq
    (one_mul _)

lemma spsDivP_eq_of_mod_four_one {p ℓ k : ℕ} (hp4 : p % 4 = 1) :
    spsDivP p ℓ k = (p : ℤ) ^ (eHalf ℓ k - 1) := by
  rw [spsDivP_def, (Even.mul_right (Nat.even_iff.mpr (by omega)) _).neg_one_pow, one_mul]

private lemma baseWeightD2_pos {p ℓ k : ℕ} (hp : p.Prime) : 0 < baseWeightD2 p ℓ k :=
  mul_pos (pow_pos (by exact_mod_cast hp.pos) _) (by have := hp.two_le; omega)

private lemma case3_pos_of_abs_lt {p ℓ k : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk : 0 < k) {ε X : ℤ} (hε : ε = 1 ∨ ε = -1)
    (hX : |X| < (p : ℤ) ^ (3 * eHalf ℓ k - 1) * ((p : ℤ) - 1)) :
    0 < baseWeightD2 p ℓ k + ε * (p : ℤ) ^ (eHalf ℓ k - 1) * X := by
  have hr := eHalf_pos hℓ hℓ2 hk; have he := (two_mul_eHalf hℓ hℓ2 hk).symm
  have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hε_abs : |ε| = 1 := by rcases hε with rfl | rfl <;> decide
  have hmul : (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) ^ (3 * eHalf ℓ k - 1) * ((p : ℤ) - 1)) =
      baseWeightD2 p ℓ k := by rw [baseWeightD2_def, ← mul_assoc, ← pow_add]; congr 2; omega
  have hlt := (mul_lt_mul_of_pos_left hX (pow_pos hp0 (eHalf ℓ k - 1))).trans_eq hmul
  rw [show (p : ℤ) ^ (eHalf ℓ k - 1) * |X| = |ε * (p : ℤ) ^ (eHalf ℓ k - 1) * X| by
    rw [abs_mul, abs_mul, hε_abs, one_mul, abs_of_nonneg (pow_pos hp0 _).le]] at hlt
  linarith [neg_abs_le (ε * (p : ℤ) ^ (eHalf ℓ k - 1) * X)]

section PrivateArith

variable {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ)
  (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)

include hp hp2 hℓ hℓ2 hpℓ hk hord

lemma case3_int_params :
    0 < expN p ℓ k ∧ 2 * (ℓ : ℤ) ^ k * (expN p ℓ k : ℤ) = (p : ℤ) ^ eTot ℓ k - 1 ∧
      2 * (ℓ : ℤ) ^ k * (sParam p ℓ k : ℤ) = (p : ℤ) ^ eHalf ℓ k + 1 ∧
      (expN p ℓ k : ℤ) = ((p : ℤ) ^ eHalf ℓ k - 1) * (sParam p ℓ k : ℤ) ∧
      2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) ≤ (p : ℤ) ^ eHalf ℓ k + 1 ∧
      2 * (ℓ : ℤ) * (expN p ℓ k : ℤ) ≤ (p : ℤ) ^ eTot ℓ k - 1 := by
  have hm := two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord
  have h2N : 2 * (ℓ : ℤ) ^ k * (expN p ℓ k : ℤ) = (p : ℤ) ^ eTot ℓ k - 1 := by
    zify [Nat.one_le_pow (eTot ℓ k) p hp.pos] at hm; exact hm
  have h2s : 2 * (ℓ : ℤ) ^ k * (sParam p ℓ k : ℤ) = (p : ℤ) ^ eHalf ℓ k + 1 := by
    exact_mod_cast two_mul_pow_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
  have hNs : (expN p ℓ k : ℤ) = ((p : ℤ) ^ eHalf ℓ k - 1) * (sParam p ℓ k : ℤ) := by
    have h := expN_eq_sub_one_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
    zify [Nat.one_le_pow (eHalf ℓ k) p hp.pos] at h; exact h
  have hNpos : 0 < expN p ℓ k := by
    have := one_lt_pow₀ hp.one_lt (eTot_pos hℓ hk).ne'
    by_contra! h0; rw [show expN p ℓ k = 0 by omega, mul_zero] at hm; omega
  have hℓk : (ℓ : ℤ) ≤ (ℓ : ℤ) ^ k :=
    by exact_mod_cast (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos hk)
  exact ⟨hNpos, h2N, h2s, hNs, by nlinarith [Int.natCast_nonneg (sParam p ℓ k)],
    by nlinarith [Int.natCast_nonneg (expN p ℓ k)]⟩

private lemma case3FStarZeroWeight_pos {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (c : ℤ)
    (hc : c = 0 ∨ c = 1) : 0 < case3FStarZeroWeight p ℓ k ε c := by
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
  have hsp : (p : ℤ) ^ (eTot ℓ k - 2) =
      (p : ℤ) ^ (eHalf ℓ k - 1) * (p : ℤ) ^ (eHalf ℓ k - 1) := by rw [← pow_add]; congr 1; omega
  rw [case3FStarZeroWeight_def, hsp,
    show ε * ((p : ℤ) ^ (eHalf ℓ k - 1) * (p : ℤ) ^ (eHalf ℓ k - 1)) * ((p : ℤ) - 1) * Y =
      ε * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) * Y) by ring]
  exact case3_pos_of_abs_lt hp hℓ hℓ2 hk hε hX_abs

private lemma complex_helper_eqs (hp4 : p % 4 = 1) :
    let r : ℂ := (p : ℂ) ^ eHalf ℓ k
    (p : ℂ) ^ eTot ℓ k = r ^ 2 ∧ (p : ℂ) ^ (2 * eTot ℓ k - 2) = r ^ 4 / (p : ℂ) ^ 2 ∧
     (p : ℂ) ^ (eTot ℓ k - 1) = r ^ 2 / (p : ℂ) ∧
     (p : ℂ) ^ (eTot ℓ k - 2) = r ^ 2 / (p : ℂ) ^ 2 ∧
     (p : ℂ) ^ (eHalf ℓ k - 1) = r / (p : ℂ) ∧
     (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) = r ∧ sqrtPStar p ^ eTot ℓ k = r ∧
     (spsDivP p ℓ k : ℂ) = r / (p : ℂ) ∧
     (expN p ℓ k : ℂ) = (r ^ 2 - 1) / (2 * (ℓ : ℂ) ^ k) ∧
     (sParam p ℓ k : ℂ) = (r + 1) / (2 * (ℓ : ℂ) ^ k) ∧
     (ℓ : ℂ) ^ k = (ℓ : ℂ) * (ℓ : ℂ) ^ (k - 1) := by
  intro r; have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h2ℓk : (2 : ℂ) * (ℓ : ℂ) ^ k ≠ 0 :=
    mul_ne_zero two_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr hℓ.ne_zero))
  have hr := eHalf_pos hℓ hℓ2 hk; have he := (two_mul_eHalf hℓ hℓ2 hk).symm
  have hdiv : ∀ a b, a ≤ b → (p : ℂ) ^ (b - a) = (p : ℂ) ^ b / (p : ℂ) ^ a := fun a b hab ↦ by
    rw [eq_div_iff (pow_ne_zero _ hp_ne), ← pow_add, Nat.sub_add_cancel hab]
  have hq : (p : ℂ) ^ eTot ℓ k = r ^ 2 := by dsimp only [r]; rw [← pow_mul, mul_comm, ← he]
  have hsqq : (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ) = r := by
    rw [← two_mul_eHalf hℓ hℓ2 hk, mul_comm 2, pow_mul, Real.sqrt_sq (by positivity),
      Complex.ofReal_pow, Complex.ofReal_natCast]
  have hsps : sqrtPStar p ^ eTot ℓ k = r := by
    rw [sqrtPStar_even_pow (even_eTot hℓ hℓ2 hk), ← eHalf_def, ← p_mul_spsDivP hℓ hℓ2 hk,
      spsDivP_eq_of_mod_four_one hp4]; push_cast
    rw [mul_comm (p : ℂ), ← pow_succ, Nat.sub_add_cancel hr]
  obtain ⟨_, h2N, h2s, _, _, _⟩ := case3_int_params hp hp2 hℓ hℓ2 hpℓ hk hord
  refine ⟨hq, ?_, by rw [hdiv 1 _ (by omega), hq, pow_one], by rw [hdiv 2 _ (by omega), hq],
    by simpa [r] using hdiv 1 _ hr, hsqq, hsps, ?_, ?_, ?_, ?_⟩
  · rw [hdiv 2 (2 * eTot ℓ k) (by omega), show (p : ℂ) ^ (2 * eTot ℓ k) = ((p : ℂ) ^ eTot ℓ k) ^ 2
      by rw [← pow_mul, mul_comm], hq]; ring
  · rw [spsDivP_eq_of_mod_four_one hp4, Int.cast_pow, Int.cast_natCast]
    simpa [r] using hdiv 1 (eHalf ℓ k) hr
  · rw [eq_div_iff h2ℓk, ← hq]
    exact_mod_cast (by linarith only [h2N] :
      (expN p ℓ k : ℤ) * (2 * (ℓ : ℤ) ^ k) = (p : ℤ) ^ eTot ℓ k - 1)
  · rw [eq_div_iff h2ℓk]; dsimp only [r]
    exact_mod_cast (by linarith only [h2s] :
      (sParam p ℓ k : ℤ) * (2 * (ℓ : ℤ) ^ k) = (p : ℤ) ^ eHalf ℓ k + 1)
  · exact_mod_cast (show ℓ ^ k = ℓ * ℓ ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk])

end PrivateArith

private lemma case3DeltaZeroWeight_pos {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (σ : ℤ) (hσ : |σ| ≤ 1) : 0 < case3DeltaZeroWeight p ℓ k ε σ := by
  have hp : p.Prime := Fact.out; have hr := eHalf_pos hℓ hℓ2 hk
  have he := (two_mul_eHalf hℓ hℓ2 hk).symm; have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  have hℓ3 : (3 : ℤ) ≤ ℓ := by have := hℓ.two_le; omega
  obtain ⟨hNp, _, _, _, _, h2ℓN⟩ := case3_int_params hp hp2 hℓ hℓ2 hpℓ hk hord
  have hN1 : (1 : ℤ) ≤ expN p ℓ k := by exact_mod_cast hNp
  have hσT := case3_abs_mul_T_le (p := p) (k := k) hℓ hσ; set q : ℤ := (p : ℤ) ^ eTot ℓ k
  have hq9 : (9 : ℤ) ≤ q := (by norm_num : (9 : ℤ) = 3 ^ 2).trans_le
    ((pow_le_pow_left₀ (by omega) hp3 2).trans (pow_le_pow_right₀ (by omega) (by omega)))
  have hq_le : q ≤ (p : ℤ) ^ (3 * eHalf ℓ k - 1) := pow_le_pow_right₀ (by omega) (by omega)
  have hlo : 4 ≤ 2 * (expN p ℓ k : ℤ) * ((p : ℤ) * (ℓ : ℤ) + σ * case3T p ℓ k) := by
    have : 6 ≤ (p : ℤ) * (ℓ : ℤ) + σ * case3T p ℓ k := by nlinarith only [hp3, hℓ3, hσT.1]
    nlinarith only [this, hN1]
  have hhi : 2 * (expN p ℓ k : ℤ) * ((p : ℤ) * (ℓ : ℤ) + σ * case3T p ℓ k) ≤
      ((p : ℤ) + 1) * (q - 1) := by
    have hN0 : (0 : ℤ) ≤ expN p ℓ k := Int.natCast_nonneg _
    nlinarith only [h2ℓN, hN0, hσT.2,
      show (p : ℤ) * ℓ + σ * case3T p ℓ k ≤ (p + 1) * ℓ by linarith only [hσT.2]]
  rw [case3DeltaZeroWeight_def]; refine case3_pos_of_abs_lt hp hℓ hℓ2 hk hε ?_
  rw [abs_lt]; constructor <;> nlinarith only [hlo, hhi, hq9, hq_le, hp3]

private lemma case3NonzeroWeight_pos {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (τ c : ℤ) (hτ : |τ| ≤ 1) (hc0 : 0 ≤ c) (hc2 : c ≤ 2) :
    0 < case3NonzeroWeight p ℓ k ε τ c := by
  have hp : p.Prime := Fact.out; have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  have hr := eHalf_pos hℓ hℓ2 hk; have he := (two_mul_eHalf hℓ hℓ2 hk).symm
  have hp3 : (3 : ℤ) ≤ p := by have := hp.two_le; omega
  obtain ⟨_, _, h2ℓs_eq, hN_eq, h2ℓs_le, h2ℓN_le⟩ := case3_int_params hp hp2 hℓ hℓ2 hpℓ hk hord
  have hτT := case3_abs_mul_T_le (p := p) (k := k) hℓ hτ
  set r : ℤ := (p : ℤ) ^ eHalf ℓ k; set q : ℤ := (p : ℤ) ^ eTot ℓ k
  set X : ℤ := (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) ^ 2 -
    2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ) +
    2 * (sParam p ℓ k : ℤ) * ((ℓ : ℤ) * r + τ * case3T p ℓ k) - c * r
  have hs0 : (0 : ℤ) ≤ sParam p ℓ k := Int.natCast_nonneg _
  have hX_abs : |X| < (p : ℤ) ^ (3 * eHalf ℓ k - 1) * ((p : ℤ) - 1) := by
    rcases (by omega : eHalf ℓ k = 1 ∨ 2 ≤ eHalf ℓ k) with hr1 | hr2
    · have hk1 : k = 1 := by
        by_contra hk2; have := four_le_eTot_of_two_le_k hℓ hℓ2 (k := k) (by omega); omega
      have hℓ_eq : ℓ = 3 := by
        have htot := eTot_eq hℓ hk; rw [he, hr1, hk1, Nat.sub_self, pow_zero, mul_one] at htot
        omega
      have hp5 : (5 : ℤ) ≤ p := by
        have := hp.two_le; have hp4' : p ≠ 4 := by rintro rfl; exact absurd hp (by decide)
        omega
      have h2s_val : 2 * (ℓ : ℤ) * (sParam p ℓ k : ℤ) = (p : ℤ) + 1 := by
        rw [show (ℓ : ℤ) ^ k = (ℓ : ℤ) by rw [hk1, pow_one]] at h2ℓs_eq
        simpa [r, hr1] using h2ℓs_eq
      have hN1 : (expN p ℓ k : ℤ) = ((p : ℤ) - 1) * (sParam p ℓ k : ℤ) := by
        simpa [r, hr1] using hN_eq
      have hX1 : X = -((p : ℤ) ^ 2) + 3 * (p : ℤ) +
          2 * (sParam p ℓ k : ℤ) * (τ * case3T p ℓ k) - c * (p : ℤ) := by
        dsimp only [X, r]; rw [hN1, show eTot ℓ k - 1 = 1 by omega, hr1]
        simp only [pow_one]; linear_combination -((p : ℤ) - 2) * (p : ℤ) * h2s_val
      have hst : |2 * (sParam p ℓ k : ℤ) * (τ * case3T p ℓ k)| ≤ (p : ℤ) + 1 := by
        rw [abs_le]; constructor <;> nlinarith only [hs0, hτT.1, hτT.2, h2s_val]
      rw [hX1, hr1, show 3 * 1 - 1 = 2 by rfl, abs_lt]
      rcases abs_le.mp hst with ⟨hs1, hs2⟩; constructor <;> nlinarith only [hp5, hc0, hc2, hs1, hs2]
    · have hr9 : (9 : ℤ) ≤ r := (by norm_num : (9 : ℤ) = 3 ^ 2).trans_le
        ((pow_le_pow_left₀ (by omega) hp3 2).trans (pow_le_pow_right₀ (by omega) hr2))
      have hq_sq : q = r * r := by dsimp only [q, r]; rw [← pow_add, ← two_mul, ← he]
      have hq_sp : q = (p : ℤ) ^ (eTot ℓ k - 1) * (p : ℤ) := by
        dsimp only [q]; rw [← pow_succ]; congr 1; omega
      have ht1_0 : 0 ≤ (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) ^ 2 := by positivity
      have ht1_hi : (p : ℤ) ^ (eTot ℓ k - 1) * ((p : ℤ) - 1) ^ 2 ≤ q * ((p : ℤ) - 1) := by
        have hp_sq : ((p : ℤ) - 1) ^ 2 ≤ (p : ℤ) * ((p : ℤ) - 1) := by nlinarith only [hp3]
        nlinarith only [hq_sp, hp_sq, show (0 : ℤ) ≤ (p : ℤ) ^ (eTot ℓ k - 1) by positivity]
      have ht2_0 : 0 ≤ 2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ) := by positivity
      have ht2_hi : 2 * (p : ℤ) * (ℓ : ℤ) * (expN p ℓ k : ℤ) ≤ (p : ℤ) * (q - 1) := by
        nlinarith only [hp0, h2ℓN_le]
      have ht3_0 : 0 ≤ 2 * (sParam p ℓ k : ℤ) * ((ℓ : ℤ) * r + τ * case3T p ℓ k) :=
        mul_nonneg (by linarith only [hs0])
          (by nlinarith only [hτT.1, hr9, show (0 : ℤ) ≤ ℓ by positivity])
      have ht3_hi : 2 * (sParam p ℓ k : ℤ) * ((ℓ : ℤ) * r + τ * case3T p ℓ k) ≤ (r + 1) ^ 2 := by
        nlinarith only [hs0, hτT.2, h2ℓs_le, hr9]
      have hr2q : (r + 1) ^ 2 < 2 * q := by nlinarith only [hr9, hq_sq]
      have hcr : c * r < q := by nlinarith only [hc2, hr9, hq_sq]
      have hcr0 : 0 ≤ c * r := by nlinarith only [hc0, hr9]
      have hpow : ((p : ℤ) + 1) * q ≤ (p : ℤ) ^ (3 * eHalf ℓ k - 1) * ((p : ℤ) - 1) := by
        have hle : (p : ℤ) * q ≤ (p : ℤ) ^ (3 * eHalf ℓ k - 1) := by
          dsimp only [q]; rw [← pow_succ']; exact pow_le_pow_right₀ (by omega) (by omega)
        have hrel : (p : ℤ) + 1 ≤ (p : ℤ) * ((p : ℤ) - 1) := by nlinarith only [hp3]
        exact (mul_le_mul_of_nonneg_right hrel (by nlinarith only [hr9, hq_sq])).trans
          (by nlinarith only [hle, hp3])
      rw [abs_lt]; dsimp only [X]; constructor <;>
        nlinarith only [hp0, ht1_0, ht1_hi, ht2_0, ht2_hi, ht3_0, ht3_hi, hr2q, hcr, hcr0, hpow]
  rw [case3NonzeroWeight_def]; exact case3_pos_of_abs_lt hp hℓ hℓ2 hk hε hX_abs

/-- For $\ell \not\equiv 1 \pmod p$, both $t_1 = \phi(\ell^k) \pmod p$ and
$t_2 = \ell^{k-1} \pmod p$ are nonzero in $\mathbb{F}_p$, so $\eta_1(t_1), \eta_1(t_2) \in
\{1, -1\}$ and hence either $\eta_1(t_1) = \eta_1(t_2)$ or $\eta_1(t_1) = -\eta_1(t_2)$. -/
theorem case3Eta_dichotomy {p ℓ k : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hmod : ℓ % p ≠ 1) :
    (case3Eta1 p ℓ k = 1 ∨ case3Eta1 p ℓ k = -1) ∧
    (case3Eta2 p ℓ k = 1 ∨ case3Eta2 p ℓ k = -1) ∧
    (case3Eta1 p ℓ k = case3Eta2 p ℓ k ∨ case3Eta1 p ℓ k = -case3Eta2 p ℓ k) := by
  have hp : p.Prime := Fact.out
  have ht2 : ((ℓ ^ (k - 1) : ℕ) : ZMod p) ≠ 0 := fun h ↦ hpℓ ((Nat.prime_dvd_prime_iff_eq hp
    hℓ).mp (hp.dvd_of_dvd_pow ((ZMod.natCast_eq_zero_iff _ _).mp h)))
  have hℓ1 : ((ℓ : ZMod p) - 1) ≠ 0 := fun h ↦ by
    obtain ⟨m, hm⟩ := (ZMod.natCast_eq_zero_iff _ _).mp
      (by rw [Nat.cast_sub hℓ.one_lt.le, Nat.cast_one, sub_eq_zero.mp h, sub_self] :
        ((ℓ - 1 : ℕ) : ZMod p) = 0)
    have : ℓ = p * m + 1 := by have := hℓ.one_lt; omega
    exact hmod (by rw [this, Nat.mul_add_mod, Nat.mod_eq_of_lt hp.one_lt])
  have ht1 : (eTot ℓ k : ZMod p) ≠ 0 := by
    rw [eTot_eq hℓ hk, Nat.cast_mul, Nat.cast_sub hℓ.one_lt.le, Nat.cast_one]
    exact mul_ne_zero hℓ1 ht2
  have h1 := quadraticChar_dichotomy ht1; have h2 := quadraticChar_dichotomy ht2
  rw [← case3Eta1_def] at h1; rw [← case3Eta2_def] at h2; refine ⟨h1, h2, ?_⟩
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> [left; right; right; left] <;> omega

/-- Positivity of every integer weight in Table 3 for all $k \ge 1$. -/
theorem case3EqWeightInt_pos {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (i : Fin 8) : 0 < case3EqWeightInt p ℓ k ε i := by
  have hη1 := abs_qChar_le_one' (p := p) (eTot ℓ k : ZMod p); rw [← case3Eta1_def] at hη1
  have hnz := case3NonzeroWeight_pos hp2 hℓ hℓ2 hpℓ hk hord hε
  fin_cases i <;> dsimp only [case3EqWeightInt]
  · exact baseWeightD2_pos Fact.out
  · exact case3FStarZeroWeight_pos Fact.out hp2 hℓ hℓ2 hpℓ hk hord hε _ (.inr rfl)
  · exact case3FStarZeroWeight_pos Fact.out hp2 hℓ hℓ2 hpℓ hk hord hε _ (.inl rfl)
  · exact case3DeltaZeroWeight_pos hp2 hℓ hℓ2 hpℓ hk hord hε _ (by norm_num)
  · exact case3DeltaZeroWeight_pos hp2 hℓ hℓ2 hpℓ hk hord hε _ (by norm_num)
  · exact hnz _ _ (by simpa using hη1) (by norm_num) (by norm_num)
  · exact hnz _ _ (by simpa using hη1) (by norm_num) (by norm_num)
  · exact hnz _ _ (by simpa using hη1) (by norm_num) (by norm_num)

/-- Positivity of every integer weight in Table 4 for all $k \ge 1$. -/
theorem case3NegWeightInt_pos {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (i : Fin 9) : 0 < case3NegWeightInt p ℓ k ε i := by
  have hη1 := abs_qChar_le_one' (p := p) (eTot ℓ k : ZMod p); rw [← case3Eta1_def] at hη1
  have hnz := case3NonzeroWeight_pos hp2 hℓ hℓ2 hpℓ hk hord hε
  fin_cases i <;> dsimp only [case3NegWeightInt]
  · exact baseWeightD2_pos Fact.out
  · exact case3FStarZeroWeight_pos Fact.out hp2 hℓ hℓ2 hpℓ hk hord hε _ (.inr rfl)
  · exact case3FStarZeroWeight_pos Fact.out hp2 hℓ hℓ2 hpℓ hk hord hε _ (.inl rfl)
  · exact case3DeltaZeroWeight_pos hp2 hℓ hℓ2 hpℓ hk hord hε _ (by norm_num)
  · exact case3DeltaZeroWeight_pos hp2 hℓ hℓ2 hpℓ hk hord hε _ (by norm_num)
  · exact hnz _ _ (by simpa using hη1) (by norm_num) (by norm_num)
  · exact hnz _ _ (by simpa using hη1) (by norm_num) (by norm_num)
  · exact hnz _ _ (by simpa using hη1) (by norm_num) (by norm_num)
  · exact hnz _ _ (by simpa using hη1) (by norm_num) (by norm_num)

lemma case3FreqInt_nonneg_aux {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    0 ≤ case3M1 p ℓ k ε - 1 ∧ 0 ≤ case3M1 p ℓ k ε ∧ 0 ≤ case3M2 p ℓ k ε ∧
      (0 : ℤ) ≤ ℓ ∧ (0 : ℤ) ≤ (ℓ : ℤ) ^ k - ℓ ∧ (0 : ℤ) ≤ (ℓ : ℤ) ^ k ∧
      (0 : ℤ) ≤ (ℓ : ℤ) ^ k - 1 ∧ (0 : ℤ) ≤ ℓ - 1 ∧ (0 : ℤ) ≤ (ℓ : ℤ) ^ k - ℓ + 1 ∧
      (0 : ℤ) ≤ expN p ℓ k ∧ (0 : ℤ) ≤ p - 1 := by
  have hℓk : (ℓ : ℤ) ≤ (ℓ : ℤ) ^ k :=
    by exact_mod_cast (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos hk)
  have hℓ1 : (1 : ℤ) ≤ ℓ := by exact_mod_cast hℓ.one_lt.le
  exact ⟨add_mul_spsDivP_sub_one_nonneg hp hp2 hℓ hℓ2 hk hε,
    (add_mul_spsDivP_pos hp hp2 hℓ hℓ2 hk hε).le, (sub_mul_spsDivP_pos hp hp2 hℓ hℓ2 hk hε).le,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    Int.natCast_nonneg _, by have := hp.pos; omega⟩

/-- Nonnegativity of every integer frequency in Table 3 for all $k \ge 1$. -/
theorem case3EqFreqInt_nonneg {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (i : Fin 8) :
    0 ≤ case3EqFreqInt p ℓ k ε i := by
  have h := case3FreqInt_nonneg_aux Fact.out hp2 hℓ hℓ2 hk hε
  fin_cases i <;> dsimp [case3EqFreqInt] <;> (repeat' apply mul_nonneg) <;>
    first | exact Int.natCast_nonneg _ | linarith

/-- Nonnegativity of every integer frequency in Table 4 for all $k \ge 1$. -/
theorem case3NegFreqInt_nonneg {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (i : Fin 9) :
    0 ≤ case3NegFreqInt p ℓ k ε i := by
  have h := case3FreqInt_nonneg_aux Fact.out hp2 hℓ hℓ2 hk hε
  fin_cases i <;> dsimp [case3NegFreqInt] <;> (repeat' apply mul_nonneg) <;>
    first | exact Int.natCast_nonneg _ | linarith

/-- Integer cast `(case3EqWeight p ℓ k ε i : ℤ) = case3EqWeightInt p ℓ k ε i`. -/
theorem case3EqWeight_coe {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (i : Fin 8) : (case3EqWeight p ℓ k ε i : ℤ) = case3EqWeightInt p ℓ k ε i :=
  Int.toNat_of_nonneg (case3EqWeightInt_pos hp2 hℓ hℓ2 hpℓ hk hord hε i).le

/-- Integer cast `(case3EqFreq p ℓ k ε i : ℤ) = case3EqFreqInt p ℓ k ε i`. -/
theorem case3EqFreq_coe {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (i : Fin 8) :
    (case3EqFreq p ℓ k ε i : ℤ) = case3EqFreqInt p ℓ k ε i :=
  Int.toNat_of_nonneg (case3EqFreqInt_nonneg hp2 hℓ hℓ2 hk hε i)

/-- Integer cast `(case3NegWeight p ℓ k ε i : ℤ) = case3NegWeightInt p ℓ k ε i`. -/
theorem case3NegWeight_coe {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (i : Fin 9) : (case3NegWeight p ℓ k ε i : ℤ) = case3NegWeightInt p ℓ k ε i :=
  Int.toNat_of_nonneg (case3NegWeightInt_pos hp2 hℓ hℓ2 hpℓ hk hord hε i).le

/-- Integer cast `(case3NegFreq p ℓ k ε i : ℤ) = case3NegFreqInt p ℓ k ε i`. -/
theorem case3NegFreq_coe {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (i : Fin 9) :
    (case3NegFreq p ℓ k ε i : ℤ) = case3NegFreqInt p ℓ k ε i :=
  Int.toNat_of_nonneg (case3NegFreqInt_nonneg hp2 hℓ hℓ2 hk hε i)

private lemma cast_half_sub_one {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    ((((p - 1) / 2 : ℕ) : ℤ) : ℂ) = ((p : ℂ) - 1) / 2 := by
  have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h2C : (2 : ℂ) * (((p - 1) / 2 : ℕ) : ℂ) = ((p - 1 : ℕ) : ℂ) := by
    exact_mod_cast (by omega : 2 * ((p - 1) / 2) = p - 1)
  rw [Nat.cast_sub hp.pos, Nat.cast_one] at h2C; rw [Int.cast_natCast]; linear_combination h2C / 2

private lemma case3_c_ne_zero {p ℓ : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (k : ℕ) :
    (p : ℂ) ≠ 0 ∧ (ℓ : ℂ) ≠ 0 ∧ (ℓ : ℂ) ^ (k - 1) ≠ 0 :=
  have hℓ_ne : (ℓ : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hℓ.ne_zero
  ⟨Nat.cast_ne_zero.mpr hp.ne_zero, hℓ_ne, pow_ne_zero _ hℓ_ne⟩

/-- Verbatim `ℂ` / `Real.sqrt` companion formulas matching every weight cell of Table 3
(`main.tex:1278–1286`). -/
theorem case3EqWeight_div {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hp4 : p % 4 = 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (i : Fin 8) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k; let sqq : ℂ := (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ)
    let T : ℂ := (case3T p ℓ k : ℂ); let η₁ : ℂ := (case3Eta1 p ℓ k : ℂ)
    let sps : ℂ := sqrtPStar p ^ eTot ℓ k
    (case3EqWeight p ℓ k ε i : ℂ) = match i with
      | 0 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1)
      | 1 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 + sqq * ((p : ℂ) - 1) / p -
            (q + sqq) * ((p : ℂ) - 1) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1)))
      | 2 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 -
            (q + sqq) * ((p : ℂ) - 1) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1)))
      | 3 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / p * ((p : ℂ) - 1) -
            (q - 1) * ((p : ℂ) * (ℓ : ℂ) + T) / ((p : ℂ) * (ℓ : ℂ) ^ k))
      | 4 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / p * ((p : ℂ) - 1) -
            (q - 1) * ((p : ℂ) * (ℓ : ℂ) - T) / ((p : ℂ) * (ℓ : ℂ) ^ k))
      | 5 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 - 2 * sqq / p - (q - 1) / (ℓ : ℂ) ^ (k - 1) +
            (sqq + 1) * ((ℓ : ℂ) * sqq + η₁ * T) / ((p : ℂ) * (ℓ : ℂ) ^ k))
      | 6 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 - (q - 1) / (ℓ : ℂ) ^ (k - 1) +
            (sqq + 1) * ((ℓ : ℂ) * sqq - η₁ * T) / ((p : ℂ) * (ℓ : ℂ) ^ k))
      | 7 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 - (q - 1) / (ℓ : ℂ) ^ (k - 1) +
            (sqq + 1) * ((ℓ : ℂ) * sqq + η₁ * T) / ((p : ℂ) * (ℓ : ℂ) ^ k)) := by
  have hp : p.Prime := Fact.out
  have hcoe := congrArg (Int.cast (R := ℂ)) (case3EqWeight_coe hp2 hℓ hℓ2 hpℓ hk hord hε i)
  rw [Int.cast_natCast] at hcoe
  obtain ⟨hq, hq2, he1, he2, hr1, hsqq, hsps, _, hexpN, hsParam, hℓk⟩ :=
    complex_helper_eqs hp hp2 hℓ hℓ2 hpℓ hk hord hp4
  obtain ⟨hp_ne, hℓ_ne, hℓk_ne⟩ := case3_c_ne_zero hp hℓ k; dsimp only; rw [hcoe]
  fin_cases i <;> simp only [case3EqWeightInt, baseWeightD2, case3FStarZeroWeight,
      case3DeltaZeroWeight, case3NonzeroWeight] <;> push_cast <;>
    simp only [hq, hq2, he1, he2, hr1, hsqq, hsps, hexpN, hsParam, hℓk] <;>
    field_simp [hp_ne, hℓ_ne, hℓk_ne] <;> ring

/-- Verbatim `ℂ` / `Real.sqrt` companion formulas matching every frequency cell of Table 3
(`main.tex:1278–1286`). -/
theorem case3EqFreq_div {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hp4 : p % 4 = 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (i : Fin 8) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k
    let m₁ : ℂ :=
      (p : ℂ) ^ (eTot ℓ k - 1) + (ε : ℂ) * ((p : ℂ) - 1) * (sqrtPStar p ^ eTot ℓ k / p)
    let m₂ : ℂ := (p : ℂ) ^ (eTot ℓ k - 1) - (ε : ℂ) * (sqrtPStar p ^ eTot ℓ k / p)
    (case3EqFreq p ℓ k ε i : ℂ) = match i with
      | 0 => m₁ - 1 | 1 => (q - 1) / (ℓ : ℂ) ^ (k - 1) * m₁
      | 2 => (q - 1) * ((ℓ : ℂ) ^ (k - 1) - 1) / (ℓ : ℂ) ^ (k - 1) * m₁
      | 3 => ((p : ℂ) - 1) / 2 * m₂ | 4 => ((p : ℂ) - 1) / 2 * m₂
      | 5 => (q - 1) * ((p : ℂ) - 1) / (2 * (ℓ : ℂ) ^ (k - 1)) * m₂
      | 6 => ((p : ℂ) - 1) * (q - 1) / 2 * m₂
      | 7 => ((p : ℂ) - 1) * (q - 1) * ((ℓ : ℂ) ^ (k - 1) - 1) /
          (2 * (ℓ : ℂ) ^ (k - 1)) * m₂ := by
  have hp : p.Prime := Fact.out
  have hcoe := congrArg (Int.cast (R := ℂ)) (case3EqFreq_coe hp2 hℓ hℓ2 hk hε i)
  rw [Int.cast_natCast] at hcoe
  obtain ⟨hq, _, he1, _, _, _, hsps, hsps_div, hexpN, _, hℓk⟩ :=
    complex_helper_eqs hp hp2 hℓ hℓ2 hpℓ hk hord hp4
  obtain ⟨hp_ne, hℓ_ne, hℓk_ne⟩ := case3_c_ne_zero hp hℓ k; dsimp only; rw [hcoe]
  fin_cases i <;> simp only [case3EqFreqInt, case3M1, case3M2] <;>
    (try rw [Int.cast_mul, cast_half_sub_one hp hp2]) <;> push_cast <;>
    simp only [hq, he1, hsps, hsps_div, hexpN, hℓk] <;> field_simp [hp_ne, hℓ_ne, hℓk_ne]

/-- Verbatim `ℂ` / `Real.sqrt` companion formulas matching every weight cell of Table 4
(`main.tex:1304–1312`). -/
theorem case3NegWeight_div {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hp4 : p % 4 = 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (i : Fin 9) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k; let sqq : ℂ := (Real.sqrt ((p : ℝ) ^ eTot ℓ k) : ℂ)
    let T : ℂ := (case3T p ℓ k : ℂ); let η₁ : ℂ := (case3Eta1 p ℓ k : ℂ)
    let sps : ℂ := sqrtPStar p ^ eTot ℓ k
    (case3NegWeight p ℓ k ε i : ℂ) = match i with
      | 0 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1)
      | 1 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 + sqq * ((p : ℂ) - 1) / p -
            (q + sqq) * ((p : ℂ) - 1) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1)))
      | 2 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 -
            (q + sqq) * ((p : ℂ) - 1) / ((p : ℂ) * (ℓ : ℂ) ^ (k - 1)))
      | 3 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / p * ((p : ℂ) - 1) -
            (q - 1) * ((p : ℂ) * (ℓ : ℂ) + T) / ((p : ℂ) * (ℓ : ℂ) ^ k))
      | 4 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / p * ((p : ℂ) - 1) -
            (q - 1) * ((p : ℂ) * (ℓ : ℂ) - T) / ((p : ℂ) * (ℓ : ℂ) ^ k))
      | 5 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 - 2 * sqq / p - (q - 1) / (ℓ : ℂ) ^ (k - 1) +
            (sqq + 1) * ((ℓ : ℂ) * sqq + η₁ * T) / ((p : ℂ) * (ℓ : ℂ) ^ k))
      | 6 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 - (q - 1) / (ℓ : ℂ) ^ (k - 1) +
            (sqq + 1) * ((ℓ : ℂ) * sqq + η₁ * T) / ((p : ℂ) * (ℓ : ℂ) ^ k))
      | 7 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 - 2 * sqq / p - (q - 1) / (ℓ : ℂ) ^ (k - 1) +
            (sqq + 1) * ((ℓ : ℂ) * sqq - η₁ * T) / ((p : ℂ) * (ℓ : ℂ) ^ k))
      | 8 => q ^ 2 / (p : ℂ) ^ 2 * ((p : ℂ) - 1) + (ε : ℂ) * sps *
          (q / (p : ℂ) ^ 2 * ((p : ℂ) - 1) ^ 2 - (q - 1) / (ℓ : ℂ) ^ (k - 1) +
            (sqq + 1) * ((ℓ : ℂ) * sqq - η₁ * T) / ((p : ℂ) * (ℓ : ℂ) ^ k)) := by
  have hp : p.Prime := Fact.out
  have hcoe := congrArg (Int.cast (R := ℂ)) (case3NegWeight_coe hp2 hℓ hℓ2 hpℓ hk hord hε i)
  rw [Int.cast_natCast] at hcoe
  obtain ⟨hq, hq2, he1, he2, hr1, hsqq, hsps, _, hexpN, hsParam, hℓk⟩ :=
    complex_helper_eqs hp hp2 hℓ hℓ2 hpℓ hk hord hp4
  obtain ⟨hp_ne, hℓ_ne, hℓk_ne⟩ := case3_c_ne_zero hp hℓ k; dsimp only; rw [hcoe]
  fin_cases i <;> simp only [case3NegWeightInt, baseWeightD2, case3FStarZeroWeight,
      case3DeltaZeroWeight, case3NonzeroWeight] <;> push_cast <;>
    simp only [hq, hq2, he1, he2, hr1, hsqq, hsps, hexpN, hsParam, hℓk] <;>
    field_simp [hp_ne, hℓ_ne, hℓk_ne] <;> ring

/-- Verbatim `ℂ` / `Real.sqrt` companion formulas matching every frequency cell of Table 4
(`main.tex:1304–1312`). -/
theorem case3NegFreq_div {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hp4 : p % 4 = 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (i : Fin 9) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k
    let m₁ : ℂ :=
      (p : ℂ) ^ (eTot ℓ k - 1) + (ε : ℂ) * ((p : ℂ) - 1) * (sqrtPStar p ^ eTot ℓ k / p)
    let m₂ : ℂ := (p : ℂ) ^ (eTot ℓ k - 1) - (ε : ℂ) * (sqrtPStar p ^ eTot ℓ k / p)
    (case3NegFreq p ℓ k ε i : ℂ) = match i with
      | 0 => m₁ - 1 | 1 => (q - 1) / (ℓ : ℂ) ^ (k - 1) * m₁
      | 2 => (q - 1) * ((ℓ : ℂ) ^ (k - 1) - 1) / (ℓ : ℂ) ^ (k - 1) * m₁
      | 3 => ((p : ℂ) - 1) / 2 * m₂ | 4 => ((p : ℂ) - 1) / 2 * m₂
      | 5 => (q - 1) * ((p : ℂ) - 1) / (2 * (ℓ : ℂ) ^ k) * m₂
      | 6 => (q - 1) * ((p : ℂ) - 1) * ((ℓ : ℂ) ^ k - 1) / (2 * (ℓ : ℂ) ^ k) * m₂
      | 7 => (q - 1) * ((p : ℂ) - 1) * ((ℓ : ℂ) - 1) / (2 * (ℓ : ℂ) ^ k) * m₂
      | 8 => (q - 1) * ((p : ℂ) - 1) * ((ℓ : ℂ) ^ k - (ℓ : ℂ) + 1) / (2 * (ℓ : ℂ) ^ k) * m₂ := by
  have hp : p.Prime := Fact.out
  have hcoe := congrArg (Int.cast (R := ℂ)) (case3NegFreq_coe hp2 hℓ hℓ2 hk hε i)
  rw [Int.cast_natCast] at hcoe
  obtain ⟨hq, _, he1, _, _, _, hsps, hsps_div, hexpN, _, hℓk⟩ :=
    complex_helper_eqs hp hp2 hℓ hℓ2 hpℓ hk hord hp4
  obtain ⟨hp_ne, hℓ_ne, hℓk_ne⟩ := case3_c_ne_zero hp hℓ k; dsimp only; rw [hcoe]
  fin_cases i <;> simp only [case3NegFreqInt, case3M1, case3M2] <;>
    (try rw [Int.cast_mul, cast_half_sub_one hp hp2]) <;> push_cast <;>
    simp only [hq, he1, hsps, hsps_div, hexpN, hℓk] <;> field_simp [hp_ne, hℓ_ne, hℓk_ne]

/-- Positivity of every nonzero weight `case3EqWeight` for all $k \ge 1$. -/
theorem case3EqWeight_pos {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (i : Fin 8) : 0 < case3EqWeight p ℓ k ε i := by
  exact_mod_cast (case3EqWeight_coe hp2 hℓ hℓ2 hpℓ hk hord hε i ▸
    case3EqWeightInt_pos hp2 hℓ hℓ2 hpℓ hk hord hε i)

/-- Positivity of every nonzero weight `case3NegWeight` for all $k \ge 1$. -/
theorem case3NegWeight_pos {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (i : Fin 9) : 0 < case3NegWeight p ℓ k ε i := by
  exact_mod_cast (case3NegWeight_coe hp2 hℓ hℓ2 hpℓ hk hord hε i ▸
    case3NegWeightInt_pos hp2 hℓ hℓ2 hpℓ hk hord hε i)

/-- Cardinality of $D'$ equals `case3Length p ℓ k ε` when $\ell \not\equiv 1 \pmod p$. -/
theorem case3Length_eq_card {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hmod : ℓ % p ≠ 1) :
    (definingSetD2 p ℓ k (Fq := Fq) f).card = case3Length p ℓ k ε := by
  have : CharP Fq p := (Algebra.charP_iff (ZMod p) Fq p).mp inferInstance
  have hZ := card_definingSetD2 hp2 hℓ hℓ2 hpℓ hk hord hcard hf
  rw [ite_eq_right hmod] at hZ; rw [case3Length_def, ← hZ, Int.toNat_natCast]

/-- Verbatim `ℂ` code-length formula matching Theorem `Th2(3)` (`main.tex:1263`) when
$\ell \not\equiv 1 \pmod p$ and $p \equiv 1 \pmod 4$. -/
theorem case3Length_div {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hp4 : p % 4 = 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) :
    let q : ℂ := (p : ℂ) ^ eTot ℓ k
    (case3Length p ℓ k ε : ℂ) = q ^ 2 / p + (ε : ℂ) * sqrtPStar p ^ eTot ℓ k *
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
      rw [abs_mul, abs_mul, hε_abs, one_mul, spsDivP_eq_of_mod_four_one hp4,
        abs_of_nonneg (by positivity), ← hpe, mul_assoc]
      exact mul_le_mul_of_nonneg_left hB_abs (by positivity)
    have hpow1 : (p : ℤ) ^ (3 * eHalf ℓ k - 1) * (p : ℤ) ≤ (p : ℤ) ^ (2 * eTot ℓ k - 1) := by
      rw [← pow_succ]; exact pow_le_pow_right₀ (by omega) (by omega)
    have h9 : (9 : ℤ) ≤ (p : ℤ) ^ (3 * eHalf ℓ k - 1) := (by norm_num : (9 : ℤ) = 3 ^ 2).trans_le
      ((pow_le_pow_left₀ (by omega) hp3 2).trans (pow_le_pow_right₀ (by omega) (by omega)))
    linarith
  have hcoe : (case3Length p ℓ k ε : ℤ) =
      (p : ℤ) ^ (2 * eTot ℓ k - 1) - 1 + ε * spsDivP p ℓ k * B := by
    rw [case3Length_def]
    exact Int.toNat_of_nonneg (by linarith [neg_abs_le (ε * spsDivP p ℓ k * B)])
  obtain ⟨hq, _, he1, _, _, _, hsps, hsps_div, hexpN, _, hℓk⟩ :=
    complex_helper_eqs hp hp2 hℓ hℓ2 hpℓ hk hord hp4
  obtain ⟨hp_ne, hℓ_ne, hℓk_ne⟩ := case3_c_ne_zero hp hℓ k
  have h2e1 : (p : ℂ) ^ (2 * eTot ℓ k - 1) = (p : ℂ) ^ eTot ℓ k * (p : ℂ) ^ (eTot ℓ k - 1) := by
    rw [← pow_add]; congr 1; omega
  have hC := congrArg (Int.cast (R := ℂ)) hcoe
  rw [Int.cast_natCast] at hC; dsimp only [B, qZ] at hC; push_cast at hC; dsimp only
  rw [hC, h2e1, hq, he1, hsps, hsps_div, hexpN, hℓk]; field_simp [hp_ne, hℓ_ne, hℓk_ne]; ring

end ArithmeticAndCompanions

/-! ### 3. Frequency Positivity and Pairwise Distinctness for $2 \le k$ -/

section Distinctness

private lemma two_mul_lt_five_pow_sub_one : ∀ m : ℕ, 3 ≤ m → 2 * m < 5 ^ (m - 1)
  | 0, hm | 1, hm | 2, hm => by omega
  | 3, _ => by norm_num
  | m + 4, _ => by
      have ih := two_mul_lt_five_pow_sub_one (m + 3) (by omega)
      rw [show m + 4 - 1 = (m + 3 - 1) + 1 by omega, pow_succ']; omega

private lemma case3_two_le_k_bounds {p ℓ k : ℕ} (hp : p.Prime) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hk2 : 2 ≤ k) (hp4 : p % 4 = 1) :
    (5 : ℤ) ≤ p ∧ 3 ≤ eHalf ℓ k ∧ (25 : ℤ) ≤ (p : ℤ) ^ (eHalf ℓ k - 1) ∧
      3 * (ℓ : ℤ) ≤ (ℓ : ℤ) ^ k ∧ ((p : ℤ) + 1) * (ℓ : ℤ) < (p : ℤ) ^ eHalf ℓ k := by
  have hk : 0 < k := by omega
  have hp5 : 5 ≤ p := by have := hp.two_le; omega
  have hℓ3 : 3 ≤ ℓ := by have := hℓ.two_le; omega
  have hℓ_odd : ℓ % 2 = 1 := Nat.odd_iff.mp (hℓ.odd_of_ne_two hℓ2)
  have heh_eq : eHalf ℓ k = ((ℓ - 1) / 2) * ℓ ^ (k - 1) :=
    Nat.eq_of_mul_eq_mul_left two_pos <| by
      conv_lhs => rw [two_mul_eHalf hℓ hℓ2 hk, eTot_eq hℓ hk,
        show ℓ - 1 = 2 * ((ℓ - 1) / 2) by omega, mul_assoc]
  have hℓpow : ℓ ≤ ℓ ^ (k - 1) :=
    (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos (by omega))
  have hℓ_le_eh : ℓ ≤ eHalf ℓ k := by
    rw [heh_eq]; rcases eq_or_ne ℓ 3 with rfl | _
    · simpa using hℓpow
    · have : 2 ≤ (ℓ - 1) / 2 := by omega
      nlinarith
  have h2ℓ := two_mul_lt_five_pow_sub_one ℓ hℓ3
  have h5p : 5 ^ (ℓ - 1) ≤ p ^ (ℓ - 1) := Nat.pow_le_pow_left hp5 _
  have hpe_lt : (p + 1) * ℓ < p ^ eHalf ℓ k := by
    have h3 : p * p ^ (ℓ - 1) = p ^ ℓ := by rw [← pow_succ', Nat.sub_add_cancel hℓ.pos]
    have h4 : p ^ ℓ ≤ p ^ eHalf ℓ k := Nat.pow_le_pow_right hp.pos hℓ_le_eh
    nlinarith
  have h25 : 25 ≤ p ^ (eHalf ℓ k - 1) :=
    (by nlinarith : 25 ≤ p ^ 2).trans (Nat.pow_le_pow_right hp.pos (by omega))
  have h3L : 3 * ℓ ≤ ℓ ^ k := by
    rw [show ℓ ^ k = ℓ * ℓ ^ (k - 1) by rw [← pow_succ', Nat.sub_add_cancel hk]]; nlinarith
  exact ⟨by exact_mod_cast hp5, by omega, by exact_mod_cast h25,
    by exact_mod_cast h3L, by exact_mod_cast hpe_lt⟩

private lemma case3T_ne_zero {p ℓ k : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
    (hpℓ : p ≠ ℓ) (hk : 0 < k) (hmod : ℓ % p ≠ 1) : case3T p ℓ k ≠ 0 := by
  obtain ⟨h1, h2, _⟩ := case3Eta_dichotomy hℓ hpℓ hk hmod
  have hℓ3 : (3 : ℤ) ≤ ℓ := by have := hℓ.two_le; omega
  rw [case3T_def, ← case3Eta1_def, ← case3Eta2_def]
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] <;> omega

private def classRem (p ℓ k : ℕ) [Fact p.Prime] : Fin 3 → ℤ
  | 0 => 0 | 1 => (p : ℤ) * (ℓ : ℤ) + case3T p ℓ k | 2 => (p : ℤ) * (ℓ : ℤ) - case3T p ℓ k

private def classQuo (p ℓ k : ℕ) [Fact p.Prime] (t s : Fin 3) : ℤ :=
  let r := (p : ℤ) ^ eHalf ℓ k; let pr1 := (p : ℤ) ^ (eHalf ℓ k - 1)
  let L := (ℓ : ℤ) ^ k; let T := case3T p ℓ k
  if t = 0 then match s with
    | 0 => 0
    | 1 => ((p : ℤ) - 1) * (L * pr1 * ((p : ℤ) - 1) + L - (ℓ : ℤ) * (r + 1))
    | 2 => ((p : ℤ) - 1) * (L * pr1 * ((p : ℤ) - 1) - (ℓ : ℤ) * (r + 1))
  else let σ : ℤ := if t = 1 then 1 else -1; match s with
    | 0 => r * (L * ((p : ℤ) - 1) - ((p : ℤ) * (ℓ : ℤ) + σ * T))
    | 1 => L * pr1 * ((p : ℤ) - 1) ^ 2 - (ℓ : ℤ) * ((p : ℤ) - 1) * r + (ℓ : ℤ) + σ * T
    | 2 => L * pr1 * ((p : ℤ) - 1) ^ 2 - (ℓ : ℤ) * ((p : ℤ) - 1) * r + (ℓ : ℤ) + σ * T - 2 * L

private def classVal (p ℓ k : ℕ) [Fact p.Prime] (t s : Fin 3) : ℤ :=
  (p : ℤ) ^ eHalf ℓ k * classQuo p ℓ k t s + classRem p ℓ k t

private lemma mod_class_pair_eq' {r q₁ q₂ c₁ c₂ : ℤ} (hr : 0 < r) (hc1 : 0 ≤ c₁) (hc2 : 0 ≤ c₂)
    (hc1r : c₁ < r) (hc2r : c₂ < r) (h : r * q₁ + c₁ = r * q₂ + c₂) : c₁ = c₂ ∧ q₁ = q₂ := by
  have hc : c₁ = c₂ := by
    by_contra hne; have hdiv : r * (q₁ - q₂) = c₂ - c₁ := by linarith
    rcases (by omega : q₁ - q₂ ≤ -1 ∨ q₁ - q₂ = 0 ∨ 1 ≤ q₁ - q₂) with hm | hm | hm <;>
      [nlinarith; (rw [hm, mul_zero] at hdiv; omega); nlinarith]
  exact ⟨hc, by nlinarith⟩

private lemma classQuo_sigma_strict {p ℓ k : ℕ} [Fact p.Prime] (hp : p.Prime) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk2 : 2 ≤ k) (hp4 : p % 4 = 1) (σ : ℤ) (hσ : |σ| ≤ 1) :
    let r := (p : ℤ) ^ eHalf ℓ k; let pr1 := (p : ℤ) ^ (eHalf ℓ k - 1)
    let L := (ℓ : ℤ) ^ k; let T := case3T p ℓ k
    L * pr1 * ((p : ℤ) - 1) ^ 2 - (ℓ : ℤ) * ((p : ℤ) - 1) * r + (ℓ : ℤ) + σ * T - 2 * L <
      L * pr1 * ((p : ℤ) - 1) ^ 2 - (ℓ : ℤ) * ((p : ℤ) - 1) * r + (ℓ : ℤ) + σ * T ∧
    L * pr1 * ((p : ℤ) - 1) ^ 2 - (ℓ : ℤ) * ((p : ℤ) - 1) * r + (ℓ : ℤ) + σ * T <
      r * (L * ((p : ℤ) - 1) - ((p : ℤ) * (ℓ : ℤ) + σ * T)) := by
  obtain ⟨hp5, hr3, h25, h3L, _⟩ := case3_two_le_k_bounds hp hℓ hℓ2 hk2 hp4
  have hσT := case3_abs_mul_T_le (p := p) (k := k) hℓ hσ
  have hr_split : (p : ℤ) ^ eHalf ℓ k = (p : ℤ) * (p : ℤ) ^ (eHalf ℓ k - 1) := by
    rw [← pow_succ']; congr 1; omega
  set pr1 := (p : ℤ) ^ (eHalf ℓ k - 1); set L := (ℓ : ℤ) ^ k; set S := (ℓ : ℤ) + σ * case3T p ℓ k
  have hdiff :
      (p : ℤ) ^ eHalf ℓ k * (L * ((p : ℤ) - 1) - ((p : ℤ) * (ℓ : ℤ) + σ * case3T p ℓ k)) -
        (L * pr1 * ((p : ℤ) - 1) ^ 2 - (ℓ : ℤ) * ((p : ℤ) - 1) * (p : ℤ) ^ eHalf ℓ k +
          (ℓ : ℤ) + σ * case3T p ℓ k) = pr1 * (L * ((p : ℤ) - 1) - (p : ℤ) * S) - S := by
    rw [hr_split]; dsimp only [S]; ring
  have hℓ0 : (0 : ℤ) < ℓ := by exact_mod_cast hℓ.pos
  have hS : S ≤ 2 * (ℓ : ℤ) := by dsimp only [S]; linarith only [hσT.2]
  have hLS : 2 * (ℓ : ℤ) ≤ L * ((p : ℤ) - 1) - (p : ℤ) * S := by nlinarith only [hp5, h3L, hS, hℓ0]
  have hL0 : (0 : ℤ) < L := pow_pos hℓ0 _
  refine ⟨by omega, ?_⟩; rw [← sub_pos, hdiff]; nlinarith only [h25, hS, hLS, hℓ0]

private lemma classVal_inj {p ℓ k : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ)
    (hk2 : 2 ≤ k) (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 1) :
    Function.Injective (fun ts : Fin 3 × Fin 3 ↦ classVal p ℓ k ts.1 ts.2) := by
  have hp : p.Prime := Fact.out; have hp0 : (0 : ℤ) < p := by exact_mod_cast hp.pos
  obtain ⟨hp5, hr3, h25, h3L, hpe_lt⟩ := case3_two_le_k_bounds hp hℓ hℓ2 hk2 hp4
  have hT := abs_le.mp (case3T_abs_le (p := p) (k := k) hℓ)
  have hT0 := case3T_ne_zero (k := k) hℓ hℓ2 hpℓ (by omega) hmod
  have hℓ3 : (3 : ℤ) ≤ ℓ := by have := hℓ.two_le; omega
  have hr_pos : (0 : ℤ) < (p : ℤ) ^ eHalf ℓ k := pow_pos hp0 _
  have hrem_bd : ∀ t : Fin 3, 0 ≤ classRem p ℓ k t ∧ classRem p ℓ k t < (p : ℤ) ^ eHalf ℓ k :=
    fun t ↦ by fin_cases t <;> dsimp [classRem] <;> exact ⟨by nlinarith, by linarith⟩
  have hrem_inj : ∀ t₁ t₂ : Fin 3, classRem p ℓ k t₁ = classRem p ℓ k t₂ → t₁ = t₂ :=
    fun t₁ t₂ h ↦ by fin_cases t₁ <;> fin_cases t₂ <;> dsimp [classRem] at h <;>
      first | rfl | nlinarith | omega
  have hr_split : (p : ℤ) ^ eHalf ℓ k = (p : ℤ) * (p : ℤ) ^ (eHalf ℓ k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hq00 : classQuo p ℓ k 0 0 = 0 := rfl
  have hq2_pos : 0 < classQuo p ℓ k 0 2 := by
    dsimp [classQuo]; rw [hr_split]
    have hL : (ℓ : ℤ) ^ k * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) -
        (ℓ : ℤ) * ((p : ℤ) * (p : ℤ) ^ (eHalf ℓ k - 1) + 1) =
        (p : ℤ) ^ (eHalf ℓ k - 1) * ((ℓ : ℤ) ^ k * ((p : ℤ) - 1) - (ℓ : ℤ) * (p : ℤ)) -
          (ℓ : ℤ) := by ring
    have h7 : 7 * (ℓ : ℤ) ≤ (ℓ : ℤ) ^ k * ((p : ℤ) - 1) - (ℓ : ℤ) * (p : ℤ) := by nlinarith
    rw [hL]; exact mul_pos (by omega) (by nlinarith only [h25, hℓ3, h7])
  have hq1_gt : classQuo p ℓ k 0 2 < classQuo p ℓ k 0 1 := by
    rw [← sub_pos, show classQuo p ℓ k 0 1 - classQuo p ℓ k 0 2 =
      ((p : ℤ) - 1) * (ℓ : ℤ) ^ k by dsimp [classQuo]; ring]
    exact mul_pos (by omega) (pow_pos (by omega) _)
  have hsig1 : classQuo p ℓ k 1 2 < classQuo p ℓ k 1 1 ∧
      classQuo p ℓ k 1 1 < classQuo p ℓ k 1 0 := by
    simpa [classQuo] using classQuo_sigma_strict hp hℓ hℓ2 hk2 hp4 1 (by decide)
  have hsig2 : classQuo p ℓ k 2 2 < classQuo p ℓ k 2 1 ∧
      classQuo p ℓ k 2 1 < classQuo p ℓ k 2 0 := by
    simpa [classQuo] using classQuo_sigma_strict hp hℓ hℓ2 hk2 hp4 (-1) (by decide)
  rintro ⟨t₁, s₁⟩ ⟨t₂, s₂⟩ heq
  obtain ⟨hrem, hquo⟩ := mod_class_pair_eq' hr_pos (hrem_bd t₁).1 (hrem_bd t₂).1
    (hrem_bd t₁).2 (hrem_bd t₂).2 heq
  obtain rfl := hrem_inj t₁ t₂ hrem; refine Prod.ext rfl ?_; dsimp only at hquo
  have hF : ∀ x : Fin 3, x = 0 ∨ x = 1 ∨ x = 2 := by decide
  rcases hF t₁ with rfl | rfl | rfl <;> rcases hF s₁ with rfl | rfl | rfl <;>
    rcases hF s₂ with rfl | rfl | rfl <;> first | rfl | omega

section PrivateSubBase

variable {p ℓ k : ℕ} [Fact p.Prime] (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2)
  (hpℓ : p ≠ ℓ) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)

include hp hp2 hℓ hℓ2 hpℓ hk hord

private lemma ell_pow_mul_fStarZero_sub_base (ε c : ℤ) (hc : c = 0 ∨ c = 1) :
    (ℓ : ℤ) ^ k * (case3FStarZeroWeight p ℓ k ε c - baseWeightD2 p ℓ k) =
      ε * (p : ℤ) ^ (eHalf ℓ k - 1) * classVal p ℓ k 0 (if c = 1 then 1 else 2) := by
  have he := (two_mul_eHalf hℓ hℓ2 hk).symm; have hr := eHalf_pos hℓ hℓ2 hk
  have h2s := (case3_int_params hp hp2 hℓ hℓ2 hpℓ hk hord).2.2.1
  have hsplit : (p : ℤ) ^ (eTot ℓ k - 2) =
      (p : ℤ) ^ (eHalf ℓ k - 1) * (p : ℤ) ^ (eHalf ℓ k - 1) := by rw [← pow_add]; congr 1; omega
  have hr_split : (p : ℤ) ^ eHalf ℓ k = (p : ℤ) * (p : ℤ) ^ (eHalf ℓ k - 1) := by
    rw [← pow_succ']; congr 1; omega
  rw [case3FStarZeroWeight_def, add_sub_cancel_left, hsplit]
  rcases hc with rfl | rfl <;> [rw [ite_eq_right (by decide)]; rw [ite_eq_left rfl]] <;>
    · simp only [classVal, classQuo, classRem, ite_true, add_zero]; rw [hr_split] at h2s ⊢
      generalize (p : ℤ) ^ (eHalf ℓ k - 1) = pr1 at h2s ⊢
      linear_combination -ε * pr1 ^ 2 * (p : ℤ) * ((p : ℤ) - 1) * (ℓ : ℤ) * h2s

private lemma ell_pow_mul_deltaZero_sub_base (ε σ : ℤ) (hσ : σ = 1 ∨ σ = -1) :
    (ℓ : ℤ) ^ k * (case3DeltaZeroWeight p ℓ k ε σ - baseWeightD2 p ℓ k) =
      ε * (p : ℤ) ^ (eHalf ℓ k - 1) * classVal p ℓ k (if σ = 1 then 1 else 2) 0 := by
  have he := (two_mul_eHalf hℓ hℓ2 hk).symm
  have h2N := (case3_int_params hp hp2 hℓ hℓ2 hpℓ hk hord).2.1
  have hpe_sq : (p : ℤ) ^ eTot ℓ k = (p : ℤ) ^ eHalf ℓ k * (p : ℤ) ^ eHalf ℓ k := by
    rw [← pow_add, ← two_mul, ← he]
  rw [case3DeltaZeroWeight_def, add_sub_cancel_left]
  have hcv : classVal p ℓ k (if σ = 1 then 1 else 2) 0 =
      (p : ℤ) ^ eHalf ℓ k * ((p : ℤ) ^ eHalf ℓ k * ((ℓ : ℤ) ^ k * ((p : ℤ) - 1) -
        ((p : ℤ) * (ℓ : ℤ) + σ * case3T p ℓ k))) + ((p : ℤ) * (ℓ : ℤ) + σ * case3T p ℓ k) := by
    rcases hσ with rfl | rfl <;> [rw [ite_eq_left rfl]; rw [ite_eq_right (by decide)]] <;>
      · dsimp [classVal, classQuo, classRem]; ring
  rw [hcv]
  linear_combination -ε * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) * (ℓ : ℤ) + σ * case3T p ℓ k) *
      h2N + ε * (p : ℤ) ^ (eHalf ℓ k - 1) *
      ((ℓ : ℤ) ^ k * ((p : ℤ) - 1) - ((p : ℤ) * (ℓ : ℤ) + σ * case3T p ℓ k)) * hpe_sq

private lemma ell_pow_mul_eta_sub_base (ε : ℤ) {η₁ : ℤ} (hη1 : η₁ = 1 ∨ η₁ = -1)
    (s c : ℤ) (hs : s = 1 ∨ s = -1) (hc : c = 0 ∨ c = 2) :
    (ℓ : ℤ) ^ k * (case3NonzeroWeight p ℓ k ε (s * η₁) c - baseWeightD2 p ℓ k) =
      ε * (p : ℤ) ^ (eHalf ℓ k - 1) * classVal p ℓ k
        (if s = 1 then (if η₁ = 1 then 1 else 2) else (if η₁ = 1 then 2 else 1))
        (if c = 0 then 1 else 2) := by
  have he := (two_mul_eHalf hℓ hℓ2 hk).symm; have hr := eHalf_pos hℓ hℓ2 hk
  obtain ⟨_, h2N, h2s, _, _, _⟩ := case3_int_params hp hp2 hℓ hℓ2 hpℓ hk hord
  have hpe_sq : (p : ℤ) ^ eTot ℓ k = (p : ℤ) ^ eHalf ℓ k * (p : ℤ) ^ eHalf ℓ k := by
    rw [← pow_add, ← two_mul, ← he]
  have hpe1 : (p : ℤ) ^ (eTot ℓ k - 1) = (p : ℤ) ^ (eHalf ℓ k - 1) * (p : ℤ) ^ eHalf ℓ k := by
    rw [← pow_add]; congr 1; omega
  have haux : ∀ τ : ℤ, τ = 1 ∨ τ = -1 →
      (ℓ : ℤ) ^ k * (case3NonzeroWeight p ℓ k ε τ c - baseWeightD2 p ℓ k) =
        ε * (p : ℤ) ^ (eHalf ℓ k - 1) *
          classVal p ℓ k (if τ = 1 then 1 else 2) (if c = 0 then 1 else 2) := fun τ hτ ↦ by
    have hcv : classVal p ℓ k (if τ = 1 then 1 else 2) (if c = 0 then 1 else 2) =
        (p : ℤ) ^ eHalf ℓ k * ((ℓ : ℤ) ^ k * (p : ℤ) ^ (eHalf ℓ k - 1) * ((p : ℤ) - 1) ^ 2 -
          (ℓ : ℤ) * ((p : ℤ) - 1) * (p : ℤ) ^ eHalf ℓ k + (ℓ : ℤ) + τ * case3T p ℓ k -
          c * (ℓ : ℤ) ^ k) + ((p : ℤ) * (ℓ : ℤ) + τ * case3T p ℓ k) := by
      rcases hτ with rfl | rfl <;> rcases hc with rfl | rfl <;>
        · dsimp [classVal, classQuo, classRem]; ring
    rw [case3NonzeroWeight_def, add_sub_cancel_left, hcv]
    linear_combination -ε * (p : ℤ) ^ (eHalf ℓ k - 1) * (p : ℤ) * (ℓ : ℤ) * h2N +
      ε * (p : ℤ) ^ (eHalf ℓ k - 1) *
        ((ℓ : ℤ) * (p : ℤ) ^ eHalf ℓ k + τ * case3T p ℓ k) * h2s -
      ε * (p : ℤ) ^ (eHalf ℓ k - 1) * (p : ℤ) * (ℓ : ℤ) * hpe_sq +
      ε * (p : ℤ) ^ (eHalf ℓ k - 1) * (ℓ : ℤ) ^ k * ((p : ℤ) - 1) ^ 2 * hpe1
  rcases hs with rfl | rfl <;> rcases hη1 with rfl | rfl
  · simpa [one_mul] using haux 1 (Or.inl rfl)
  · simpa [one_mul, neg_one_mul, (by decide : (-1 : ℤ) ≠ 1)] using haux (-1) (Or.inr rfl)
  · simpa [neg_one_mul, (by decide : (-1 : ℤ) ≠ 1)] using haux (-1) (Or.inr rfl)
  · simpa [neg_one_mul, neg_neg, (by decide : (-1 : ℤ) ≠ 1)] using haux 1 (Or.inl rfl)

end PrivateSubBase

private def eqIdxMap (b : Bool) : Fin 8 → Fin 3 × Fin 3
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2) | 3 => (1, 0) | 4 => (2, 0)
  | 5 => (if b then 1 else 2, 2) | 6 => (if b then 2 else 1, 1) | 7 => (if b then 1 else 2, 1)

private def negIdxMap (b : Bool) : Fin 9 → Fin 3 × Fin 3
  | 0 => (0, 0) | 1 => (0, 1) | 2 => (0, 2) | 3 => (1, 0) | 4 => (2, 0)
  | 5 => (if b then 1 else 2, 2) | 6 => (if b then 1 else 2, 1)
  | 7 => (if b then 2 else 1, 2) | 8 => (if b then 2 else 1, 1)

private lemma case3Freq_factors_pos_of_two_le_k {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk2 : 2 ≤ k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) :
    0 < case3M1 p ℓ k ε - 1 ∧ 0 < case3M1 p ℓ k ε ∧ 0 < case3M2 p ℓ k ε ∧
      0 < (((p - 1) / 2 : ℕ) : ℤ) ∧ 0 < (p : ℤ) - 1 ∧ 0 < (expN p ℓ k : ℤ) ∧
      0 < (ℓ : ℤ) ∧ 0 < (ℓ : ℤ) ^ k ∧ 0 < (ℓ : ℤ) ^ k - (ℓ : ℤ) ∧
      0 < (ℓ : ℤ) ^ k - 1 ∧ 0 < (ℓ : ℤ) - 1 ∧ 0 < (ℓ : ℤ) ^ k - (ℓ : ℤ) + 1 := by
  have hk : 0 < k := by omega
  have hp3 : 3 ≤ p := by have := hp.two_le; omega
  have hℓ3 : (3 : ℤ) ≤ ℓ := by have := hℓ.two_le; omega
  have hℓpow : (ℓ : ℤ) ^ 2 ≤ (ℓ : ℤ) ^ k := by exact_mod_cast Nat.pow_le_pow_right hℓ.pos hk2
  have hℓk_gt : (ℓ : ℤ) < (ℓ : ℤ) ^ k := by nlinarith
  exact ⟨add_mul_spsDivP_sub_one_pos_of_two_le_k hp hp2 hℓ hℓ2 hk2 hε,
    add_mul_spsDivP_pos hp hp2 hℓ hℓ2 hk hε, sub_mul_spsDivP_pos hp hp2 hℓ hℓ2 hk hε,
    by exact_mod_cast (by omega : 0 < (p - 1) / 2), by omega,
    by exact_mod_cast (case3_int_params hp hp2 hℓ hℓ2 hpℓ hk hord).1,
    by omega, by nlinarith, by omega, by omega, by omega, by omega⟩

/-- Strict positivity of every Table 3 frequency `case3EqFreq` when $2 \le k$. -/
theorem case3EqFreq_pos {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk2 : 2 ≤ k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (i : Fin 8) : 0 < case3EqFreq p ℓ k ε i := by
  rcases case3Freq_factors_pos_of_two_le_k Fact.out hp2 hℓ hℓ2 hpℓ hk2 hord hε with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  rw [← Int.natCast_pos, case3EqFreq_coe hp2 hℓ hℓ2 (by omega) hε i]
  fin_cases i <;> dsimp [case3EqFreqInt] <;> (repeat' refine mul_pos ?_ ?_) <;>
    first | positivity | assumption | linarith only [h9]

/-- Strict positivity of every Table 4 frequency `case3NegFreq` when $2 \le k$. -/
theorem case3NegFreq_pos {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk2 : 2 ≤ k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1)
    (i : Fin 9) : 0 < case3NegFreq p ℓ k ε i := by
  rcases case3Freq_factors_pos_of_two_le_k Fact.out hp2 hℓ hℓ2 hpℓ hk2 hord hε with
    ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12⟩
  rw [← Int.natCast_pos, case3NegFreq_coe hp2 hℓ hℓ2 (by omega) hε i]
  fin_cases i <;> dsimp [case3NegFreqInt] <;> (repeat' refine mul_pos ?_ ?_) <;>
    first | positivity | assumption | linarith only [h9]

private lemma weights_distinct_case3_aux {p ℓ k n : ℕ} [Fact p.Prime] (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk2 : 2 ≤ k) (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 1) {ε : ℤ}
    (hε : ε = 1 ∨ ε = -1) (wFun : Fin n → ℕ) (wInt : Fin n → ℤ) (idx : Fin n → Fin 3 × Fin 3)
    (hcoe : ∀ i, (wFun i : ℤ) = wInt i) (hidx : Function.Injective idx)
    (hmap : ∀ i, (ℓ : ℤ) ^ k * (wInt i - baseWeightD2 p ℓ k) =
      ε * (p : ℤ) ^ (eHalf ℓ k - 1) * classVal p ℓ k (idx i).1 (idx i).2) :
    Function.Injective wFun := by
  have hp : p.Prime := Fact.out
  have hfac : ε * (p : ℤ) ^ (eHalf ℓ k - 1) ≠ 0 := mul_ne_zero
    (by rcases hε with rfl | rfl <;> decide) (pow_ne_zero _ (by exact_mod_cast hp.ne_zero))
  exact fun i j hij ↦ hidx (classVal_inj hℓ hℓ2 hpℓ hk2 hmod hp4 (mul_left_cancel₀ hfac
    (by rw [← hmap i, ← hmap j, ← hcoe i, ← hcoe j, hij])))

/-- All eight nonzero weights in Table 3 (`case3EqWeight`) are pairwise distinct when
$2 \le k$, $\ell \not\equiv 1 \pmod p$, and $p \equiv 1 \pmod 4$. -/
theorem weights_distinct_definingSetD2_case3_eq {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk2 : 2 ≤ k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 1)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : Function.Injective (case3EqWeight p ℓ k ε) := by
  have hp : p.Prime := Fact.out; have hk : 0 < k := by omega
  obtain ⟨hη1, _, _⟩ := case3Eta_dichotomy hℓ hpℓ hk hmod
  have hF := ell_pow_mul_fStarZero_sub_base hp hp2 hℓ hℓ2 hpℓ hk hord ε
  have hD := ell_pow_mul_deltaZero_sub_base hp hp2 hℓ hℓ2 hpℓ hk hord ε
  have hE := ell_pow_mul_eta_sub_base hp hp2 hℓ hℓ2 hpℓ hk hord ε hη1
  refine weights_distinct_case3_aux hℓ hℓ2 hpℓ hk2 hmod hp4 hε _ (case3EqWeightInt p ℓ k ε)
    (eqIdxMap (decide (case3Eta1 p ℓ k = 1))) (case3EqWeight_coe hp2 hℓ hℓ2 hpℓ hk hord hε)
    (by generalize decide (case3Eta1 p ℓ k = 1) = b; cases b <;> decide) fun i ↦ ?_
  fin_cases i <;> simp only [case3EqWeightInt, eqIdxMap, decide_eq_true_eq]
  · simp [classVal, classQuo, classRem]
  · simpa using hF 1 (.inr rfl)
  · simpa using hF 0 (.inl rfl)
  · simpa using hD 1 (.inl rfl)
  · simpa using hD (-1) (.inr rfl)
  · simpa using hE 1 2 (.inl rfl) (.inr rfl)
  · simpa using hE (-1) 0 (.inr rfl) (.inl rfl)
  · simpa using hE 1 0 (.inl rfl) (.inl rfl)

/-- All nine nonzero weights in Table 4 (`case3NegWeight`) are pairwise distinct when
$2 \le k$, $\ell \not\equiv 1 \pmod p$, and $p \equiv 1 \pmod 4$. -/
theorem weights_distinct_definingSetD2_case3_neg {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk2 : 2 ≤ k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 1)
    {ε : ℤ} (hε : ε = 1 ∨ ε = -1) : Function.Injective (case3NegWeight p ℓ k ε) := by
  have hp : p.Prime := Fact.out; have hk : 0 < k := by omega
  obtain ⟨hη1, _, _⟩ := case3Eta_dichotomy hℓ hpℓ hk hmod
  have hF := ell_pow_mul_fStarZero_sub_base hp hp2 hℓ hℓ2 hpℓ hk hord ε
  have hD := ell_pow_mul_deltaZero_sub_base hp hp2 hℓ hℓ2 hpℓ hk hord ε
  have hE := ell_pow_mul_eta_sub_base hp hp2 hℓ hℓ2 hpℓ hk hord ε hη1
  refine weights_distinct_case3_aux hℓ hℓ2 hpℓ hk2 hmod hp4 hε _ (case3NegWeightInt p ℓ k ε)
    (negIdxMap (decide (case3Eta1 p ℓ k = 1))) (case3NegWeight_coe hp2 hℓ hℓ2 hpℓ hk hord hε)
    (by generalize decide (case3Eta1 p ℓ k = 1) = b; cases b <;> decide) fun i ↦ ?_
  fin_cases i <;> simp only [case3NegWeightInt, negIdxMap, decide_eq_true_eq]
  · simp [classVal, classQuo, classRem]
  · simpa using hF 1 (.inr rfl)
  · simpa using hF 0 (.inl rfl)
  · simpa using hD 1 (.inl rfl)
  · simpa using hD (-1) (.inr rfl)
  · simpa using hE 1 2 (.inl rfl) (.inr rfl)
  · simpa using hE 1 0 (.inl rfl) (.inl rfl)
  · simpa using hE (-1) 2 (.inr rfl) (.inr rfl)
  · simpa using hE (-1) 0 (.inr rfl) (.inl rfl)

end Distinctness

end Papers.arxiv_2510_25578
