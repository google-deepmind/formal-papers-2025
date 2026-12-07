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

public import Papers.arxiv_2510_25578.CodeDPrimeModNeOneBase

import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2510_25578.Partitions

/-!
# Code `C_{D'}` Weight Distributions for `ℓ ≢ 1 (mod p)` and `p ≡ 1 (mod 4)` (`Th2(3)`)

This module formalizes Theorem `Th2(3)` and Tables `3`–`4` of
`main.tex` (Section 4, lines 1263–1316) for the regime
$\ell \not\equiv 1 \pmod p$ and $p \equiv 1 \pmod 4$:

1. **Table Weights and Frequencies (`Tables 3–4`)**: `case3T`, `case3Eta1`, `case3Eta2`,
   `case3EqWeight`, `case3EqFreq`, `case3NegWeight`, `case3NegFreq` (in `ℤ` and `ℕ`), together
   with verbatim `ℂ` / `Real.sqrt` companion identities (`*_div`) matching every cell of
   Tables 3 and 4.
2. **Codeword Weights (`hammingNorm_tracePairMap_definingSetD2_case3_eq`, `*_neg`)**: exact
   Hamming weights across all $(\gamma, \delta) \neq (0, 0)$ in both subcases
   $\eta_1(t_1) = \eta_1(t_2)$ and $\eta_1(t_1) = -\eta_1(t_2)$.
3. **Unconditional Distributions, Polynomials, and Enumerators (`k ≥ 1`)**:
   `weightDistribution_definingSetD2_case3_eq`, `weightPolynomial_definingSetD2_case3_eq`,
   `weightEnumerator_definingSetD2_case3_eq`, and their `*_neg` counterparts.
4. **Weight-Count Bounds (`0 < k`) and Exact Distinctness/Counts (`2 ≤ k`)**:
   unconditional upper bounds `nonzeroWeightCount_definingSetD2_case3_eq` ($\le 8$ nonzero
   weights) and `nonzeroWeightCount_definingSetD2_case3_neg` ($\le 9$ nonzero weights), plus
   `weights_distinct_definingSetD2_case3_eq`,
   `nonzeroWeightCount_definingSetD2_case3_eq_of_two_le_k` (exact $8$ weights),
   `weights_distinct_definingSetD2_case3_neg`, and
   `nonzeroWeightCount_definingSetD2_case3_neg_of_two_le_k` (exact $9$ weights) for $2 \le k$.

## Source correspondence

* `main.tex`: Section 4 (Theorem 2 part `(3)`, lines 1263–1316).

## Formalization notes

* Theorem `Th2(3)` (`main.tex:1263`) qualifies its weight counts as *at most* 8 weights (Table 3)
  and *at most* 9 weights (Table 4), whereas the Abstract, Introduction, Table 7, and Concluding
  remarks give exact 8- and 9-weight summary counts; when $k = 1$, $\ell^{k - 1} - 1 = 0$, so
  `case3EqFreq p ℓ 1 ε 2 = 0` and `case3EqFreq p ℓ 1 ε 7 = 0` in Table 3 (leaving at most 6
  nonzero weights) and `case3NegFreq p ℓ 1 ε 2 = 0` in Table 4 (leaving at most 8 nonzero weights),
  and additionally when $\ell = 3, k = 1, \varepsilon = -1$, `m₁ - 1 = 0` (`f₀ = 0`). For
  $2 \le k$, all weights are pairwise distinct and all frequencies are strictly positive, yielding
  exact 8-weight and 9-weight counts (`*_of_two_le_k`). The `weightDistribution`,
  `weightPolynomial`, `weightEnumerator`, and $\le 8$ / $\le 9$ `nonzeroWeightCount` bounds hold
  unconditionally for all $k \ge 1$.
-/

public section

namespace Papers.arxiv_2510_25578

open Finset

/-! ### 4. Codeword Hamming Weights (`hammingNorm_tracePairMap_definingSetD2_case3_*`) -/

section CodewordWeights

private lemma hammingNorm_tracePairMap_definingSetD2_case3_int {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hfq : IsQuadraticDual p fStar) (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 1) {γ δ : Fq}
    (hgd : (γ, δ) ≠ (0, 0)) :
    (hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) (γ, δ)) : ℤ) =
      if fStar γ = 0 then
        if δ = 0 then baseWeightD2 p ℓ k
        else if negIndMod ℓ k α δ ∈
            {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          case3FStarZeroWeight p ℓ k ε 1
        else case3FStarZeroWeight p ℓ k ε 0
      else if δ = 0 then case3DeltaZeroWeight p ℓ k ε (quadraticChar (ZMod p) (fStar γ))
      else
        let ηγ := quadraticChar (ZMod p) (fStar γ)
        let c :=
          if negIndMod ℓ k α δ ∈ ({0, ℓ ^ k} : Finset ℕ) then 1 + ηγ * case3Eta1 p ℓ k
          else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k
            then 1 + ηγ * case3Eta2 p ℓ k else 0
        case3NonzeroWeight p ℓ k ε ηγ c := by
  have : CharP Fq p := (Algebra.charP_iff (ZMod p) Fq p).mp inferInstance
  have hp : p.Prime := Fact.out; have hr := eHalf_pos hℓ hℓ2 hk
  have he := (two_mul_eHalf hℓ hℓ2 hk).symm
  have hle := (countCodewordZero2_lt_card hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hgd).le
  rw [hammingNorm_tracePairMap_eq_card_sub, ← countCodewordZero2_def, Nat.cast_sub hle]
  have hD := card_definingSetD2 hp2 hℓ hℓ2 hpℓ hk hord hcard hf; rw [ite_eq_right hmod] at hD
  have hsps := spsDivP_eq_of_mod_four_one (ℓ := ℓ) (k := k) hp4
  have hpe_sub : (p : ℤ) ^ (2 * eTot ℓ k - 1) =
      baseWeightD2 p ℓ k + (p : ℤ) ^ (2 * eTot ℓ k - 2) := by
    rw [baseWeightD2_def, show 2 * eTot ℓ k - 1 = (2 * eTot ℓ k - 2) + 1 by omega, pow_succ]; ring
  have hpe_s1 : (p : ℤ) ^ eTot ℓ k = (p : ℤ) * (p : ℤ) ^ (eTot ℓ k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpr_s : (p : ℤ) ^ eHalf ℓ k = (p : ℤ) * (p : ℤ) ^ (eHalf ℓ k - 1) := by
    rw [← pow_succ']; congr 1; omega
  have hpe2_s : (p : ℤ) ^ (eTot ℓ k - 2) =
      (p : ℤ) ^ (eHalf ℓ k - 1) * (p : ℤ) ^ (eHalf ℓ k - 1) := by rw [← pow_add]; congr 1; omega
  have hpe1_s : (p : ℤ) ^ (eTot ℓ k - 1) =
      (p : ℤ) ^ (eHalf ℓ k - 1) * (p : ℤ) ^ eHalf ℓ k := by rw [← pow_add]; congr 1; omega
  have hN_eq := (case3_int_params hp hp2 hℓ hℓ2 hpℓ hk hord).2.2.2.1; rw [hpe_sub] at hD
  by_cases hfγ : fStar γ = 0
  · rw [ite_eq_left hfγ]; by_cases hδ : δ = 0
    · subst hδ; have hN := countCodewordZero2_fStar_zero_delta_zero hp2 hℓ hℓ2 hpℓ hk hord hcard
        hf hfq (fun h ↦ hgd (Prod.ext h rfl)) hfγ
      rw [ite_eq_right hmod] at hN; rw [ite_eq_left rfl, hD, hN]; ring
    · have hN := countCodewordZero2_fStar_zero_delta_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hf
        hfq hfγ hδ
      rw [ite_eq_right hmod] at hN; rw [ite_eq_right hδ, hD, hN, hsps]
      simp only [case3FStarZeroWeight_def]
      split_ifs <;> (simp only [hpe_s1, hpe1_s, hpe2_s, hpr_s, hN_eq]; ring)
  · rw [ite_eq_right hfγ]; by_cases hδ : δ = 0
    · subst hδ
      have hN := countCodewordZero2_fStar_ne_zero_delta_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hfγ
      rw [ite_eq_right (fun h : ℓ % p = 1 ∧ p % 4 = 1 ↦ hmod h.1), ite_eq_left ⟨hmod, hp4⟩] at hN
      rw [ite_eq_left rfl, hD, hN, hsps, case3DeltaZeroWeight_def, ← case3T_def]; ring
    · have hN := countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_ne_one_mod_four_one hp2 hℓ hℓ2
        hpℓ hk hord hcard hα hf hfq hfγ hδ hmod hp4
      rw [ite_eq_right hδ, hD, hN, hsps, ← case3T_def, ← case3Eta1_def, ← case3Eta2_def]
      dsimp only; simp only [case3NonzeroWeight_def]; split_ifs <;> (rw [hpe_s1]; ring)

private lemma case3_disjoint_Q0_Q1 {ℓ k : ℕ} (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k) :
    Disjoint ({0, ℓ ^ k} : Finset ℕ) (P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k) := by
  rw [show P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k =
      (P1Part2 ℓ k ∪ P3Part2 ℓ k) ∪ (P1Part3 ℓ k ∪ P3Part3 ℓ k) by ac_rfl, Finset.disjoint_left]
  intro i hi hU; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
  rw [Finset.mem_union, P1Part2_union_P3Part2_iff hℓ hℓ2 hk,
    P1Part3_union_P3Part3_iff hℓ hℓ2 hk] at hU
  rcases hi with rfl | rfl <;> rcases hU with h | h <;> exact absurd rfl (by tauto)

private lemma mem_case3_Q2_iff (ℓ k x : ℕ) :
    x ∈ {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k ↔
      x ∈ ({0, ℓ ^ k} : Finset ℕ) ∨
        x ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k := by
  simp only [Finset.mem_union, or_assoc]

/-- Exact Hamming weight of `tracePairMap p (definingSetD2 p ℓ k f) (γ, δ)` for all
$(\gamma, \delta) \neq (0, 0)$ in Subcase 3a ($\eta_1(t_1) = \eta_1(t_2)$, Table 3). -/
theorem hammingNorm_tracePairMap_definingSetD2_case3_eq {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hfq : IsQuadraticDual p fStar) (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 1)
    (hη : case3Eta1 p ℓ k = case3Eta2 p ℓ k) {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
    hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) (γ, δ)) =
      if fStar γ = 0 then
        if δ = 0 then case3EqWeight p ℓ k ε 0
        else if negIndMod ℓ k α δ ∈
            {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          case3EqWeight p ℓ k ε 1
        else case3EqWeight p ℓ k ε 2
      else if δ = 0 then
        if quadraticChar (ZMod p) (fStar γ) = 1 then case3EqWeight p ℓ k ε 3
        else case3EqWeight p ℓ k ε 4
      else if quadraticChar (ZMod p) (fStar γ) = case3Eta1 p ℓ k then
        if negIndMod ℓ k α δ ∈
            {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          case3EqWeight p ℓ k ε 5
        else case3EqWeight p ℓ k ε 7
      else case3EqWeight p ℓ k ε 6 := by
  have hε := ((isWeaklyRegularBent_def p f fStar ε).mp hf.isWeaklyRegularBent).1
  obtain ⟨hη1, _, _⟩ := case3Eta_dichotomy hℓ hpℓ hk hmod
  rw [← Int.natCast_inj, hammingNorm_tracePairMap_definingSetD2_case3_int hp2 hℓ hℓ2 hpℓ hk hord
    hcard hα hf hfq hmod hp4 hgd]
  have hcoe := case3EqWeight_coe (p := p) (ℓ := ℓ) (k := k) hp2 hℓ hℓ2 hpℓ hk hord hε
  by_cases hfγ : fStar γ = 0
  · rw [ite_eq_left hfγ, ite_eq_left hfγ]
    split_ifs <;> simp [hcoe, case3EqWeightInt_eq]
  rw [ite_eq_right hfγ, ite_eq_right hfγ]; have hqγ := quadraticChar_dichotomy hfγ
  by_cases hδ : δ = 0
  · rw [ite_eq_left hδ, ite_eq_left hδ]
    rcases hqγ with h1 | h1 <;> simp [h1, hcoe, case3EqWeightInt_eq]
  rw [ite_eq_right hδ, ite_eq_right hδ, ← hη]; dsimp only
  have hmem := mem_case3_Q2_iff ℓ k (negIndMod ℓ k α δ)
  by_cases heq : quadraticChar (ZMod p) (fStar γ) = case3Eta1 p ℓ k
  · rw [ite_eq_left heq, heq]; by_cases hq0 : negIndMod ℓ k α δ ∈ ({0, ℓ ^ k} : Finset ℕ)
    · rw [ite_eq_left hq0, ite_eq_left (hmem.mpr (.inl hq0)), hcoe, case3EqWeightInt_eq]
      simp only [Fin.reduceEq, ite_true, ite_false]; congr 1
      rcases hη1 with h | h <;> simp [h]
    · by_cases hq1 : negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k
      · rw [ite_eq_right hq0, ite_eq_left hq1, ite_eq_left (hmem.mpr (.inr hq1)), hcoe,
          case3EqWeightInt_eq]
        simp only [Fin.reduceEq, ite_true, ite_false]; congr 1
        rcases hη1 with h | h <;> simp [h]
      · rw [ite_eq_right hq0, ite_eq_right hq1,
          ite_eq_right (fun h ↦ (hmem.mp h).elim hq0 hq1), hcoe, case3EqWeightInt_eq]
        simp only [Fin.reduceEq, ite_false]
  · have hneg : quadraticChar (ZMod p) (fStar γ) = -case3Eta1 p ℓ k := by
      rcases hqγ with h | h <;> rcases hη1 with h1 | h1 <;> omega
    have hzero : 1 + -case3Eta1 p ℓ k * case3Eta1 p ℓ k = 0 := by
      rcases hη1 with h | h <;> rw [h] <;> decide
    rw [ite_eq_right heq, hneg, hzero, ite_self, ite_self, hcoe, case3EqWeightInt_eq]
    simp only [Fin.reduceEq, ite_true, ite_false]

/-- Exact Hamming weight of `tracePairMap p (definingSetD2 p ℓ k f) (γ, δ)` for all
$(\gamma, \delta) \neq (0, 0)$ in Subcase 3b ($\eta_1(t_1) = -\eta_1(t_2)$, Table 4). -/
theorem hammingNorm_tracePairMap_definingSetD2_case3_neg {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hfq : IsQuadraticDual p fStar) (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 1)
    (hη : case3Eta1 p ℓ k = -case3Eta2 p ℓ k) {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
    hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) (γ, δ)) =
      if fStar γ = 0 then
        if δ = 0 then case3NegWeight p ℓ k ε 0
        else if negIndMod ℓ k α δ ∈
            {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          case3NegWeight p ℓ k ε 1
        else case3NegWeight p ℓ k ε 2
      else if δ = 0 then
        if quadraticChar (ZMod p) (fStar γ) = 1 then case3NegWeight p ℓ k ε 3
        else case3NegWeight p ℓ k ε 4
      else if quadraticChar (ZMod p) (fStar γ) = case3Eta1 p ℓ k then
        if negIndMod ℓ k α δ ∈ ({0, ℓ ^ k} : Finset ℕ) then case3NegWeight p ℓ k ε 5
        else case3NegWeight p ℓ k ε 6
      else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
        case3NegWeight p ℓ k ε 7
      else case3NegWeight p ℓ k ε 8 := by
  have hε := ((isWeaklyRegularBent_def p f fStar ε).mp hf.isWeaklyRegularBent).1
  obtain ⟨hη1, _, _⟩ := case3Eta_dichotomy hℓ hpℓ hk hmod
  rw [← Int.natCast_inj, hammingNorm_tracePairMap_definingSetD2_case3_int hp2 hℓ hℓ2 hpℓ hk hord
    hcard hα hf hfq hmod hp4 hgd]
  have hcoe := case3NegWeight_coe (p := p) (ℓ := ℓ) (k := k) hp2 hℓ hℓ2 hpℓ hk hord hε
  by_cases hfγ : fStar γ = 0
  · rw [ite_eq_left hfγ, ite_eq_left hfγ]
    split_ifs <;> simp [hcoe, case3NegWeightInt_eq]
  rw [ite_eq_right hfγ, ite_eq_right hfγ]; have hqγ := quadraticChar_dichotomy hfγ
  by_cases hδ : δ = 0
  · rw [ite_eq_left hδ, ite_eq_left hδ]
    rcases hqγ with h1 | h1 <;> simp [h1, hcoe, case3NegWeightInt_eq]
  rw [ite_eq_right hδ, ite_eq_right hδ, show case3Eta2 p ℓ k = -case3Eta1 p ℓ k by omega]
  dsimp only; have hdisj := Finset.disjoint_left.mp (case3_disjoint_Q0_Q1 hℓ hℓ2 hk)
  by_cases heq : quadraticChar (ZMod p) (fStar γ) = case3Eta1 p ℓ k
  · have htwo : 1 + case3Eta1 p ℓ k * case3Eta1 p ℓ k = 2 := by
      rcases hη1 with h | h <;> rw [h] <;> decide
    have hzero : 1 + case3Eta1 p ℓ k * -case3Eta1 p ℓ k = 0 := by
      rcases hη1 with h | h <;> rw [h] <;> decide
    rw [ite_eq_left heq, heq]; by_cases hq0 : negIndMod ℓ k α δ ∈ ({0, ℓ ^ k} : Finset ℕ)
    · rw [ite_eq_left hq0, ite_eq_left hq0, htwo, hcoe, case3NegWeightInt_eq]
      simp only [Fin.reduceEq, ite_true, ite_false]
    · rw [ite_eq_right hq0, ite_eq_right hq0, hzero, ite_self, hcoe, case3NegWeightInt_eq]
      simp only [Fin.reduceEq, ite_true, ite_false]
  · have hneg : quadraticChar (ZMod p) (fStar γ) = -case3Eta1 p ℓ k := by
      rcases hqγ with h | h <;> rcases hη1 with h1 | h1 <;> omega
    have hzero : 1 + -case3Eta1 p ℓ k * case3Eta1 p ℓ k = 0 := by
      rcases hη1 with h | h <;> rw [h] <;> decide
    have htwo : 1 + -case3Eta1 p ℓ k * -case3Eta1 p ℓ k = 2 := by
      rcases hη1 with h | h <;> rw [h] <;> decide
    rw [ite_eq_right heq, hneg]; by_cases hq0 : negIndMod ℓ k α δ ∈ ({0, ℓ ^ k} : Finset ℕ)
    · rw [ite_eq_left hq0, ite_eq_right (hdisj hq0), hzero, hcoe, case3NegWeightInt_eq]
      simp only [Fin.reduceEq, ite_false]
    · by_cases hq1 : negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k
      · rw [ite_eq_right hq0, ite_eq_left hq1, ite_eq_left hq1, htwo, hcoe, case3NegWeightInt_eq]
        simp only [Fin.reduceEq, ite_true, ite_false]
      · rw [ite_eq_right hq0, ite_eq_right hq1, ite_eq_right hq1, hcoe, case3NegWeightInt_eq]
        simp only [Fin.reduceEq, ite_false]

end CodewordWeights

/-! ### 5. Weight Distributions, Polynomials, Enumerators, and Weight Counts (`Th2(3)`) -/

section WeightDistributions

section PrivateWeightDist

variable {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ)
  (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq]
  [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
  {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)

include hp2 hℓ hℓ2 hpℓ hk hord hcard hf

private lemma weightDistribution_of_cls (hfq : IsQuadraticDual p fStar) {n : ℕ}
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

private lemma weight_le_case3Length_of_dist (hmod : ℓ % p ≠ 1) {κ : Type*} [Fintype κ]
    (wFun fFun : κ → ℕ)
    (hw : ∀ w : ℕ, (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) + ∑ i : κ, if w = wFun i then fFun i else 0)
    (hf_pos : ∀ i : κ, 0 < fFun i) (i : κ) : wFun i ≤ case3Length p ℓ k ε := by
  rw [← case3Length_eq_card hp2 hℓ hℓ2 hpℓ hk hord hcard hf hmod, ← Fintype.card_coe]
  by_contra! hgt
  have h0 := Set.weightDistribution_eq_zero_of_card_lt
    (C := (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
      Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p))) hgt
  rw [hw (wFun i)] at h0
  have hsum : fFun i ≤ ∑ j : κ, if wFun i = wFun j then fFun j else 0 :=
    (Finset.single_le_sum (fun j _ ↦ by split_ifs <;> omega) (Finset.mem_univ i)).trans'
      (by simp)
  have := hf_pos i; omega

end PrivateWeightDist

private lemma card_filter_negIndMod_Q_bounds {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) :
    let Q₀ : Finset ℕ := {0, ℓ ^ k}
    let Q₁ : Finset ℕ := P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k
    let Q₂ : Finset ℕ := {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k
    #{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∈ Q₀} = 2 * expN p ℓ k ∧
      #{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∈ Q₁} = 2 * ((ℓ - 1) * expN p ℓ k) ∧
      #{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∈ Q₂} = 2 * (ℓ * expN p ℓ k) ∧
      #{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∉ Q₂} = 2 * ((ℓ ^ k - ℓ) * expN p ℓ k) := by
  intro Q₀ Q₁ Q₂
  have h0_lt : 0 < 2 * ℓ ^ k := Nat.mul_pos two_pos (Nat.pow_pos hℓ.pos)
  have hlk_lt : ℓ ^ k < 2 * ℓ ^ k := by omega
  have hQ₀_sub : Q₀ ⊆ PSet ℓ k := fun i hi ↦ by
    simp only [Q₀, Finset.mem_insert, Finset.mem_singleton] at hi
    rw [mem_PSet_iff]; rcases hi with rfl | rfl <;> assumption
  have hQ₁_eq : Q₁ = (P1Part2 ℓ k ∪ P3Part2 ℓ k) ∪ (P1Part3 ℓ k ∪ P3Part3 ℓ k) := by
    dsimp [Q₁]; ac_rfl
  have hQ₁_sub : Q₁ ⊆ PSet ℓ k := hQ₁_eq ▸ Finset.union_subset
    (P1Part2_union_P3Part2_subset hℓ hℓ2 hk) (P1Part3_union_P3Part3_subset hℓ hℓ2 hk)
  have hQ₂_eq : Q₂ = Q₀ ∪ Q₁ := by dsimp [Q₂, Q₀, Q₁]; ac_rfl
  have hQ₂_diff : (PSet ℓ k \ Q₂).card = 2 * (ℓ ^ k - ℓ) := by
    rw [hQ₂_eq, hQ₁_eq, card_sdiff_zero_lk_P1234 hℓ hℓ2 hk]; omega
  have hQ₂_card : Q₂.card = 2 * ℓ := by
    have hsum := Finset.card_sdiff_add_card_eq_card (hQ₂_eq ▸ Finset.union_subset hQ₀_sub hQ₁_sub)
    rw [hQ₂_diff, card_PSet] at hsum
    have hℓ_le : ℓ ≤ ℓ ^ k := (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos hk); omega
  have hin : ∀ {Q : Finset ℕ}, Q ⊆ PSet ℓ k →
      #{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∈ Q} = Q.card * expN p ℓ k := fun hQ ↦
    card_filter_negIndMod_mem hp hp2 hℓ hℓ2 hpℓ hk hord hcard hα hQ
  refine ⟨by rw [hin hQ₀_sub, Finset.card_pair (Nat.pow_pos hℓ.pos).ne'.symm],
    by rw [hin hQ₁_sub, hQ₁_eq, card_P1234 hℓ hℓ2 hk, mul_assoc],
    by rw [hin (hQ₂_eq ▸ Finset.union_subset hQ₀_sub hQ₁_sub), hQ₂_card, mul_assoc], ?_⟩
  rw [show (Finset.univ.filter fun d : Fq ↦ d ≠ 0 ∧ negIndMod ℓ k α d ∉ Q₂) =
      Finset.univ.filter fun d : Fq ↦ d ≠ 0 ∧ negIndMod ℓ k α d ∈ PSet ℓ k \ Q₂ by
    ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff]
    exact ⟨fun ⟨hd, hn⟩ ↦ ⟨hd, negIndMod_mem_PSet hℓ α d, hn⟩, fun ⟨hd, h⟩ ↦ ⟨hd, h.2⟩⟩,
    hin Finset.sdiff_subset, hQ₂_diff, mul_assoc]

section CardProd

variable {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k)
  {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq]
  (hcard : Fintype.card Fq = p ^ eTot ℓ k) {f fStar : Fq → ZMod p} {ε : ℤ}
  (hf : IsRF p f fStar ε)

private lemma card_prod_ne_zero_eq (A B : Fq → Prop) [DecidablePred A] [DecidablePred B]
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

include hp2 hℓ hℓ2 hk hcard hf

private lemma card_prod_fStar_zero_delta_zero :
    #{gd : Fq × Fq | gd ≠ (0, 0) ∧ fStar gd.1 = 0 ∧ gd.2 = 0} = (case3M1 p ℓ k ε - 1).toNat := by
  classical
  rw [show (Finset.univ.filter fun gd : Fq × Fq ↦ gd ≠ (0, 0) ∧ fStar gd.1 = 0 ∧ gd.2 = 0) =
      Finset.univ.filter fun gd : Fq × Fq ↦
        gd ≠ (0, 0) ∧ (gd.1 ≠ 0 ∧ fStar gd.1 = 0) ∧ gd.2 = 0 by
    ext ⟨γ, δ⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, ne_eq, Prod.mk.injEq]; tauto]
  rw [card_prod_ne_zero_eq (fun γ ↦ γ ≠ 0 ∧ fStar γ = 0) (fun δ ↦ δ = 0) (.inl fun _ h ↦ h.1),
    show #{d : Fq | d = 0} = 1 by simp [Finset.filter_eq'], mul_one, ← Int.natCast_inj]
  have hε := ((isWeaklyRegularBent_def p f fStar ε).mp hf.isWeaklyRegularBent).1
  rw [case3M1_def, Int.toNat_of_nonneg (add_mul_spsDivP_sub_one_nonneg Fact.out hp2 hℓ hℓ2 hk hε)]
  exact card_filter_fStar_eq_zero_ne_zero hp2 hℓ hℓ2 hk hcard hf

private lemma case3_card_fStar_zero_prod (m : ℕ) (P : Fq → Prop) [DecidablePred P]
    (hP : ∀ δ, P δ → δ ≠ 0) (hPm : #{δ : Fq | P δ} = m) :
    #{gd : Fq × Fq | gd ≠ (0, 0) ∧ fStar gd.1 = 0 ∧ P gd.2} =
      ((m : ℤ) * case3M1 p ℓ k ε).toNat := by
  rw [card_prod_ne_zero_eq (fun γ ↦ fStar γ = 0) P (.inr hP), hPm, ← Int.natCast_inj]
  have hm1 := add_mul_spsDivP_pos Fact.out hp2 hℓ hℓ2 hk
    ((isWeaklyRegularBent_def p f fStar ε).mp hf.isWeaklyRegularBent).1
  rw [case3M1_def, Int.toNat_of_nonneg (mul_nonneg (Int.natCast_nonneg _) hm1.le), Nat.cast_mul,
    card_filter_fStar_eq_zero hp2 hℓ hℓ2 hk hcard hf, mul_comm (m : ℤ)]

private lemma case3_card_qchar_prod {c : ℤ} (hc : c = 1 ∨ c = -1) (m : ℕ) (P : Fq → Prop)
    [DecidablePred P] (hPm : #{δ : Fq | P δ} = m) :
    #{gd : Fq × Fq | gd ≠ (0, 0) ∧ fStar gd.1 ≠ 0 ∧
        quadraticChar (ZMod p) (fStar gd.1) = c ∧ P gd.2} =
      ((m : ℤ) * (((p - 1) / 2 : ℕ) : ℤ) * case3M2 p ℓ k ε).toNat := by
  have h0 : fStar 0 = 0 := fStar_zero_eq_zero hp2 hf
  rw [show (Finset.univ.filter fun gd : Fq × Fq ↦ gd ≠ (0, 0) ∧ fStar gd.1 ≠ 0 ∧
        quadraticChar (ZMod p) (fStar gd.1) = c ∧ P gd.2) = Finset.univ.filter fun gd : Fq × Fq ↦
        gd ≠ (0, 0) ∧ (fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = c) ∧ P gd.2 by
    ext ⟨γ, δ⟩; simp only [Finset.mem_filter, Finset.mem_univ, true_and, and_assoc]]
  rw [card_prod_ne_zero_eq (fun γ ↦ fStar γ ≠ 0 ∧ quadraticChar (ZMod p) (fStar γ) = c) P
    (.inl fun _ h hγ ↦ h.1 (hγ ▸ h0)), hPm,
    ← Int.natCast_inj]
  have hm2 := sub_mul_spsDivP_pos Fact.out hp2 hℓ hℓ2 hk
    ((isWeaklyRegularBent_def p f fStar ε).mp hf.isWeaklyRegularBent).1
  have hqc : ((#{γ : Fq | fStar γ ≠ 0 ∧ quadraticChar (ZMod p) (fStar γ) = c} : ℕ) : ℤ) =
      (((p - 1) / 2 : ℕ) : ℤ) * case3M2 p ℓ k ε := by
    rw [case3M2_def]; rcases hc with rfl | rfl
    · exact card_filter_fStar_quadraticChar_eq_one hp2 hℓ hℓ2 hk hcard hf
    · exact card_filter_fStar_quadraticChar_eq_neg_one hp2 hℓ hℓ2 hk hcard hf
  rw [case3M2_def, Int.toNat_of_nonneg (mul_nonneg (mul_nonneg (Int.natCast_nonneg _)
    (Int.natCast_nonneg _)) hm2.le), Nat.cast_mul, hqc, case3M2_def]; ring

private lemma case3_card_qchar_prod_even {c : ℤ} (hc : c = 1 ∨ c = -1) (t : ℕ) (P : Fq → Prop)
    [DecidablePred P] (hPt : #{δ : Fq | P δ} = 2 * t) :
    #{gd : Fq × Fq | gd ≠ (0, 0) ∧ fStar gd.1 ≠ 0 ∧
        quadraticChar (ZMod p) (fStar gd.1) = c ∧ P gd.2} =
      (((p : ℤ) - 1) * (t : ℤ) * case3M2 p ℓ k ε).toNat := by
  have hp : p.Prime := Fact.out; have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
  have h2half : 2 * (((p - 1) / 2 : ℕ) : ℤ) = (p : ℤ) - 1 := by
    exact_mod_cast (by rw [show 2 * ((p - 1) / 2) = p - 1 by omega, Nat.cast_sub hp.pos,
      Nat.cast_one] : ((2 * ((p - 1) / 2) : ℕ) : ℤ) = (p : ℤ) - 1)
  rw [case3_card_qchar_prod hp2 hℓ hℓ2 hk hcard hf hc (2 * t) P hPt, Nat.cast_mul, Nat.cast_two,
    show ((2 : ℤ) * (t : ℤ)) * (((p - 1) / 2 : ℕ) : ℤ) * case3M2 p ℓ k ε =
      (2 * (((p - 1) / 2 : ℕ) : ℤ)) * (t : ℤ) * case3M2 p ℓ k ε by ring, h2half]

end CardProd

private noncomputable def case3AtomCls {p : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq]
    [DecidableEq Fq] (fStar : Fq → ZMod p) (α : Fqˣ) (Q₀ Q₁ Q₂ : Finset ℕ) (η₁ : ℤ)
    (ℓ k : ℕ) (gd : Fq × Fq) : Option (Fin 11) :=
  if gd = (0, 0) then none
  else if fStar gd.1 = 0 then
    if gd.2 = 0 then some 0 else if negIndMod ℓ k α gd.2 ∈ Q₂ then some 1 else some 2
  else if gd.2 = 0 then if quadraticChar (ZMod p) (fStar gd.1) = 1 then some 3 else some 4
  else if quadraticChar (ZMod p) (fStar gd.1) = η₁ then
    if negIndMod ℓ k α gd.2 ∈ Q₀ then some 5
    else if negIndMod ℓ k α gd.2 ∈ Q₁ then some 6 else some 7
  else if negIndMod ℓ k α gd.2 ∈ Q₀ then some 8
  else if negIndMod ℓ k α gd.2 ∈ Q₁ then some 9 else some 10

private def case3AtomFreqInt (p ℓ k : ℕ) (ε : ℤ) : Fin 11 → ℤ
  | 0 => case3M1 p ℓ k ε - 1 | 1 => 2 * (ℓ : ℤ) * (expN p ℓ k : ℤ) * case3M1 p ℓ k ε
  | 2 => 2 * ((ℓ : ℤ) ^ k - (ℓ : ℤ)) * (expN p ℓ k : ℤ) * case3M1 p ℓ k ε
  | 3 | 4 => (((p - 1) / 2 : ℕ) : ℤ) * case3M2 p ℓ k ε
  | 5 | 8 => ((p : ℤ) - 1) * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε
  | 6 | 9 => ((p : ℤ) - 1) * ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε
  | 7 | 10 => ((p : ℤ) - 1) * ((ℓ : ℤ) ^ k - (ℓ : ℤ)) * (expN p ℓ k : ℤ) * case3M2 p ℓ k ε

private def case3AtomFreq (p ℓ k : ℕ) (ε : ℤ) (j : Fin 11) : ℕ :=
  (case3AtomFreqInt p ℓ k ε j).toNat

private lemma case3AtomFreq_coe {p ℓ k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {ε : ℤ} (hε : ε = 1 ∨ ε = -1) (j : Fin 11) :
    (case3AtomFreq p ℓ k ε j : ℤ) = case3AtomFreqInt p ℓ k ε j := by
  have h := case3FreqInt_nonneg_aux hp hp2 hℓ hℓ2 hk hε; refine Int.toNat_of_nonneg ?_
  fin_cases j <;> dsimp [case3AtomFreqInt] <;> (repeat' apply mul_nonneg) <;>
    first | exact Int.natCast_nonneg _ | linarith

private lemma case3AtomCls_iff {p : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq] [DecidableEq Fq]
    (fStar : Fq → ZMod p) (α : Fqˣ) (Q₀ Q₁ Q₂ : Finset ℕ) (hdisj : Disjoint Q₀ Q₁)
    (hQ₂ : ∀ x, x ∈ Q₂ ↔ x ∈ Q₀ ∨ x ∈ Q₁) {η₁ : ℤ} (hη₁ : η₁ = 1 ∨ η₁ = -1) (ℓ k : ℕ)
    (gd : Fq × Fq) (j : Fin 11) :
    case3AtomCls fStar α Q₀ Q₁ Q₂ η₁ ℓ k gd = some j ↔
      gd ≠ (0, 0) ∧ match j with
        | 0 => fStar gd.1 = 0 ∧ gd.2 = 0
        | 1 => fStar gd.1 = 0 ∧ gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∈ Q₂
        | 2 => fStar gd.1 = 0 ∧ gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∉ Q₂
        | 3 => fStar gd.1 ≠ 0 ∧ gd.2 = 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = 1
        | 4 => fStar gd.1 ≠ 0 ∧ gd.2 = 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = -1
        | 5 => fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = η₁ ∧
            gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∈ Q₀
        | 6 => fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = η₁ ∧
            gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∈ Q₁
        | 7 => fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = η₁ ∧
            gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∉ Q₂
        | 8 => fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = -η₁ ∧
            gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∈ Q₀
        | 9 => fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = -η₁ ∧
            gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∈ Q₁
        | 10 => fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = -η₁ ∧
            gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∉ Q₂ := by
  have hη0 : η₁ ≠ -η₁ := by rcases hη₁ with h | h <;> omega
  dsimp only [case3AtomCls]; by_cases h0 : gd = (0, 0)
  · rw [ite_eq_left h0]; fin_cases j <;> simp [h0]
  rw [ite_eq_right h0]; by_cases hf : fStar gd.1 = 0
  · rw [ite_eq_left hf]; by_cases hδ : gd.2 = 0
    · rw [ite_eq_left hδ]; fin_cases j <;> simp [h0, hf, hδ]
    · rw [ite_eq_right hδ]; split_ifs with hQ <;> fin_cases j <;> simp [h0, hf, hδ, hQ]
  rw [ite_eq_right hf]; have hq := quadraticChar_dichotomy hf; by_cases hδ : gd.2 = 0
  · rw [ite_eq_left hδ]; split_ifs with h1
    · fin_cases j <;> simp [h0, hf, hδ, h1]
    · have hn1 : quadraticChar (ZMod p) (fStar gd.1) = -1 := by rcases hq with h | h <;> omega
      fin_cases j <;> simp [h0, hf, hδ, hn1]
  rw [ite_eq_right hδ]; by_cases heq : quadraticChar (ZMod p) (fStar gd.1) = η₁
  · rw [ite_eq_left heq]; by_cases hQ0 : negIndMod ℓ k α gd.2 ∈ Q₀
    · have := Finset.disjoint_left.mp hdisj hQ0
      rw [ite_eq_left hQ0]; fin_cases j <;> simp [h0, hf, hδ, heq, hQ0, this, hη0, hQ₂]
    · rw [ite_eq_right hQ0]; split_ifs with hQ1 <;>
        fin_cases j <;> simp [h0, hf, hδ, heq, hQ0, hQ1, hη0, hQ₂]
  · have hnη : quadraticChar (ZMod p) (fStar gd.1) = -η₁ := by
      rcases hq with h | h <;> rcases hη₁ with h2 | h2 <;> omega
    rw [ite_eq_right heq]; by_cases hQ0 : negIndMod ℓ k α gd.2 ∈ Q₀
    · have := Finset.disjoint_left.mp hdisj hQ0
      rw [ite_eq_left hQ0]; fin_cases j <;> simp [h0, hf, hδ, hnη, hQ0, this, hη0.symm, hQ₂]
    · rw [ite_eq_right hQ0]; split_ifs with hQ1 <;>
        fin_cases j <;> simp [h0, hf, hδ, hnη, hQ0, hQ1, hη0.symm, hQ₂]

private lemma case3AtomCls_fibers {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq]
    [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ}
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (Q₀ Q₁ Q₂ : Finset ℕ)
    (hdisj : Disjoint Q₀ Q₁) (hQ₂ : ∀ x, x ∈ Q₂ ↔ x ∈ Q₀ ∨ x ∈ Q₁) {η₁ : ℤ}
    (hη₁ : η₁ = 1 ∨ η₁ = -1)
    (hQ₀_in : #{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∈ Q₀} = 2 * expN p ℓ k)
    (hQ₁_in : #{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∈ Q₁} = 2 * ((ℓ - 1) * expN p ℓ k))
    (hQ₂_in : #{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∈ Q₂} = 2 * (ℓ * expN p ℓ k))
    (hQ₂_out : #{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∉ Q₂} = 2 * ((ℓ ^ k - ℓ) * expN p ℓ k))
    (j : Fin 11) :
    #{gd : Fq × Fq | case3AtomCls fStar α Q₀ Q₁ Q₂ η₁ ℓ k gd = some j} =
      case3AtomFreq p ℓ k ε j := by
  classical
  have hη₁_neg : -η₁ = 1 ∨ -η₁ = -1 := by rcases hη₁ with h | h <;> [right; left] <;> omega
  have hℓ_le : ℓ ≤ ℓ ^ k := (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos hk)
  have hiff := case3AtomCls_iff fStar α Q₀ Q₁ Q₂ hdisj hQ₂ hη₁ ℓ k
  have hF (P : Fq × Fq → Prop) [DecidablePred P]
      (hP : ∀ gd, case3AtomCls fStar α Q₀ Q₁ Q₂ η₁ ℓ k gd = some j ↔ P gd) :
      #{gd : Fq × Fq | case3AtomCls fStar α Q₀ Q₁ Q₂ η₁ ℓ k gd = some j} =
        #{gd : Fq × Fq | P gd} := by
    congr 1; ext gd; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hP]
  have hsub1 : ((ℓ - 1 : ℕ) : ℤ) = (ℓ : ℤ) - 1 := Int.ofNat_sub hℓ.pos
  have hsubk : ((ℓ ^ k - ℓ : ℕ) : ℤ) = (ℓ : ℤ) ^ k - ℓ := Int.ofNat_sub hℓ_le
  fin_cases j
  · rw [hF (fun gd ↦ gd ≠ (0, 0) ∧ fStar gd.1 = 0 ∧ gd.2 = 0) (fun gd ↦ by simp only [hiff])]
    exact card_prod_fStar_zero_delta_zero hp2 hℓ hℓ2 hk hcard hf
  · rw [hF (fun gd ↦ gd ≠ (0, 0) ∧ fStar gd.1 = 0 ∧ gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∈ Q₂)
      (fun gd ↦ by simp only [hiff])]
    rw [case3_card_fStar_zero_prod hp2 hℓ hℓ2 hk hcard hf _ _ (fun _ h ↦ h.1) hQ₂_in]
    simp [case3AtomFreq, case3AtomFreqInt, mul_assoc]
  · rw [hF (fun gd ↦ gd ≠ (0, 0) ∧ fStar gd.1 = 0 ∧ gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∉ Q₂)
      (fun gd ↦ by simp only [hiff])]
    rw [case3_card_fStar_zero_prod hp2 hℓ hℓ2 hk hcard hf _ _ (fun _ h ↦ h.1) hQ₂_out]
    simp [case3AtomFreq, case3AtomFreqInt, hsubk, mul_assoc, mul_left_comm]
  · rw [hF (fun gd ↦ gd ≠ (0, 0) ∧ fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = 1 ∧
      gd.2 = 0) (fun gd ↦ by simp only [hiff]; tauto)]
    rw [case3_card_qchar_prod hp2 hℓ hℓ2 hk hcard hf (Or.inl rfl) 1 (fun δ ↦ δ = 0)
      (by simp [Finset.filter_eq']), Nat.cast_one, one_mul]; rfl
  · rw [hF (fun gd ↦ gd ≠ (0, 0) ∧ fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = -1 ∧
      gd.2 = 0) (fun gd ↦ by simp only [hiff]; tauto)]
    rw [case3_card_qchar_prod hp2 hℓ hℓ2 hk hcard hf (Or.inr rfl) 1 (fun δ ↦ δ = 0)
      (by simp [Finset.filter_eq']), Nat.cast_one, one_mul]; rfl
  · rw [hF (fun gd ↦ gd ≠ (0, 0) ∧ fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = η₁ ∧
      gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∈ Q₀) (fun gd ↦ by simp only [hiff])]
    exact case3_card_qchar_prod_even hp2 hℓ hℓ2 hk hcard hf hη₁ _ _ hQ₀_in
  · rw [hF (fun gd ↦ gd ≠ (0, 0) ∧ fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = η₁ ∧
      gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∈ Q₁) (fun gd ↦ by simp only [hiff])]
    rw [case3_card_qchar_prod_even hp2 hℓ hℓ2 hk hcard hf hη₁ _ _ hQ₁_in]
    simp [case3AtomFreq, case3AtomFreqInt, hsub1, mul_assoc]
  · rw [hF (fun gd ↦ gd ≠ (0, 0) ∧ fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = η₁ ∧
      gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∉ Q₂) (fun gd ↦ by simp only [hiff])]
    rw [case3_card_qchar_prod_even hp2 hℓ hℓ2 hk hcard hf hη₁ _ _ hQ₂_out]
    simp [case3AtomFreq, case3AtomFreqInt, hsubk, mul_assoc]
  · rw [hF (fun gd ↦ gd ≠ (0, 0) ∧ fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = -η₁ ∧
      gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∈ Q₀) (fun gd ↦ by simp only [hiff])]
    exact case3_card_qchar_prod_even hp2 hℓ hℓ2 hk hcard hf hη₁_neg _ _ hQ₀_in
  · rw [hF (fun gd ↦ gd ≠ (0, 0) ∧ fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = -η₁ ∧
      gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∈ Q₁) (fun gd ↦ by simp only [hiff])]
    rw [case3_card_qchar_prod_even hp2 hℓ hℓ2 hk hcard hf hη₁_neg _ _ hQ₁_in]
    simp [case3AtomFreq, case3AtomFreqInt, hsub1, mul_assoc]
  · rw [hF (fun gd ↦ gd ≠ (0, 0) ∧ fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = -η₁ ∧
      gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∉ Q₂) (fun gd ↦ by simp only [hiff])]
    rw [case3_card_qchar_prod_even hp2 hℓ hℓ2 hk hcard hf hη₁_neg _ _ hQ₂_out]
    simp [case3AtomFreq, case3AtomFreqInt, hsubk, mul_assoc]

private lemma sum_ite_collapse {n : ℕ} (g : Fin 11 → Fin n) (wFun : Fin n → ℕ)
    (f11 : Fin 11 → ℕ) (fFun : Fin n → ℕ)
    (hfib : ∀ i : Fin n, ∑ j ∈ Finset.univ.filter (fun j ↦ g j = i), f11 j = fFun i) (w : ℕ) :
    ∑ j : Fin 11, (if w = wFun (g j) then f11 j else 0) =
      ∑ i : Fin n, (if w = wFun i then fFun i else 0) := by
  rw [← Finset.sum_fiberwise (Finset.univ : Finset (Fin 11)) g
    (fun j ↦ if w = wFun (g j) then f11 j else 0)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]]
  by_cases hwi : w = wFun i <;> simp [hwi, hfib i]

private lemma weightDistribution_case3_atoms {p ℓ k n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p ≠ 1) (g : Fin 11 → Fin n) (wFun fFun : Fin n → ℕ)
    (hfib : ∀ i : Fin n,
      ∑ j ∈ Finset.univ.filter (fun j ↦ g j = i), case3AtomFreq p ℓ k ε j = fFun i)
    (hwt : ∀ (α : Fqˣ) (_ : Subgroup.zpowers α = ⊤) (gd : Fq × Fq), gd ≠ (0, 0) →
      ∀ j : Fin 11,
        case3AtomCls fStar α {0, ℓ ^ k}
            (P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k)
            ({0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k)
            (case3Eta1 p ℓ k) ℓ k gd = some j →
          hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) gd) = wFun (g j))
    (w : ℕ) :
    (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) + ∑ i : Fin n, if w = wFun i then fFun i else 0 := by
  have hp : p.Prime := Fact.out
  obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hα : Subgroup.zpowers α = ⊤ := eq_top_iff.mpr fun x _ ↦ hα_gen x
  obtain ⟨hη1, _, _⟩ := case3Eta_dichotomy hℓ hpℓ hk hmod
  obtain ⟨hQ₀_in, hQ₁_in, hQ₂_in, hQ₂_out⟩ :=
    card_filter_negIndMod_Q_bounds hp hp2 hℓ hℓ2 hpℓ hk hord hcard hα
  let Q₀ : Finset ℕ := {0, ℓ ^ k}
  let Q₁ : Finset ℕ := P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k
  let Q₂ : Finset ℕ := {0, ℓ ^ k} ∪ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k
  let cls := case3AtomCls fStar α Q₀ Q₁ Q₂ (case3Eta1 p ℓ k) ℓ k
  have hnone : ∀ gd, cls gd = none ↔ gd = (0, 0) := fun gd ↦ by
    dsimp [cls, case3AtomCls]; by_cases h0 : gd = (0, 0); · simp [h0]
    · rw [ite_eq_right h0]; split_ifs <;> simp [h0]
  rw [weightDistribution_of_cls hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq cls
    (fun j ↦ wFun (g j)) (case3AtomFreq p ℓ k ε) hnone
    (fun gd j hj ↦ hwt α hα gd ((hnone gd).not.mp (by rw [hj]; simp)) j hj)
    (case3AtomCls_fibers hp2 hℓ hℓ2 hk hcard hf Q₀ Q₁ Q₂ (case3_disjoint_Q0_Q1 hℓ hℓ2 hk)
      (mem_case3_Q2_iff ℓ k) hη1 hQ₀_in hQ₁_in hQ₂_in hQ₂_out) w,
    sum_ite_collapse g wFun (case3AtomFreq p ℓ k ε) fFun hfib w]

private def eqAtomMap : Fin 11 → Fin 8
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 | 6 => 5 | 7 => 7 | 8 | 9 | 10 => 6

private def negAtomMap : Fin 11 → Fin 9
  | 0 => 0 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4
  | 5 => 5 | 6 | 7 => 6 | 9 => 7 | 8 | 10 => 8

private lemma fin8_forall {P : Fin 8 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (i : Fin 8) : P i := by
  rcases i with ⟨n, hn⟩
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7

private lemma fin9_forall {P : Fin 9 → Prop} (h0 : P 0) (h1 : P 1) (h2 : P 2) (h3 : P 3)
    (h4 : P 4) (h5 : P 5) (h6 : P 6) (h7 : P 7) (h8 : P 8) (i : Fin 9) : P i := by
  rcases i with ⟨n, hn⟩
  rcases (by omega : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ n = 8) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact h0
  · exact h1
  · exact h2
  · exact h3
  · exact h4
  · exact h5
  · exact h6
  · exact h7
  · exact h8

private lemma sum_eqAtomMap (f : Fin 11 → ℤ) (i : Fin 8) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ eqAtomMap j = i), f j =
      if i = 0 then f 0 else if i = 1 then f 1 else if i = 2 then f 2 else if i = 3 then f 3
      else if i = 4 then f 4 else if i = 5 then f 5 + f 6
      else if i = 6 then f 8 + f 9 + f 10 else f 7 := by
  rw [Finset.sum_filter]; revert i; apply fin8_forall <;>
    simp [Fin.sum_univ_succ, eqAtomMap, add_assoc]

private lemma sum_negAtomMap (f : Fin 11 → ℤ) (i : Fin 9) :
    ∑ j ∈ Finset.univ.filter (fun j ↦ negAtomMap j = i), f j =
      if i = 0 then f 0 else if i = 1 then f 1 else if i = 2 then f 2 else if i = 3 then f 3
      else if i = 4 then f 4 else if i = 5 then f 5 else if i = 6 then f 6 + f 7
      else if i = 7 then f 9 else f 8 + f 10 := by
  rw [Finset.sum_filter]; revert i; apply fin9_forall <;>
    simp [Fin.sum_univ_succ, negAtomMap]

private lemma nonzeroWeightCount_case3_aux {p ℓ k n : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hmod : ℓ % p ≠ 1)
    (wFun fFun : Fin n → ℕ)
    (hdist : ∀ w : ℕ, (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) + ∑ i : Fin n, if w = wFun i then fFun i else 0)
    (hw_pos : ∀ i : Fin n, 0 < wFun i) (hf_pos : ∀ i : Fin n, 0 < fFun i)
    (hinj : Function.Injective wFun) :
    #{w ∈ Finset.Icc 1 (case3Length p ℓ k ε) |
        (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
          Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w ≠ 0} = n :=
  (card_nonzero_weights_of_distinct _ (case3Length p ℓ k ε) Finset.univ wFun fFun hdist
    (fun i _ ↦ hw_pos i)
    (fun i _ ↦ weight_le_case3Length_of_dist hp2 hℓ hℓ2 hpℓ hk hord hcard hf hmod _ _ hdist
      hf_pos i)
    (fun i _ ↦ hf_pos i) (fun _ _ _ _ h ↦ hinj h)).trans (by simp)

/-- Theorem `Th2(3)` (`Table 3`): exact `Set.weightDistribution` of $\mathcal{C}_{D'}$ in
Subcase 3a ($\ell \not\equiv 1 \pmod p$, $p \equiv 1 \pmod 4$, $\eta_1(t_1) = \eta_1(t_2)$),
valid unconditionally for all $k \ge 1$. -/
theorem weightDistribution_definingSetD2_case3_eq {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 1) (hη : case3Eta1 p ℓ k = case3Eta2 p ℓ k) (w : ℕ) :
    (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) +
        ∑ i : Fin 8, if w = case3EqWeight p ℓ k ε i then case3EqFreq p ℓ k ε i else 0 := by
  have hp : p.Prime := Fact.out
  have hε := ((isWeaklyRegularBent_def p f fStar ε).mp hf.isWeaklyRegularBent).1
  obtain ⟨hη1, _, _⟩ := case3Eta_dichotomy hℓ hpℓ hk hmod
  have hη_ne : -case3Eta1 p ℓ k ≠ case3Eta1 p ℓ k := by rcases hη1 with h | h <;> rw [h] <;> decide
  refine weightDistribution_case3_atoms hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hmod eqAtomMap
    (case3EqWeight p ℓ k ε) (case3EqFreq p ℓ k ε) (fun i ↦ ?_) (fun α hα gd hgd j hj ↦ ?_) w
  · rw [← Int.natCast_inj, Nat.cast_sum, case3EqFreq_coe hp2 hℓ hℓ2 hk hε i]
    simp_rw [case3AtomFreq_coe hp hp2 hℓ hℓ2 hk hε]
    rw [sum_eqAtomMap]; revert i; apply fin8_forall
    all_goals rw [case3EqFreqInt_eq]
    all_goals simp only [Fin.reduceEq, ite_true, ite_false, case3AtomFreqInt]
    all_goals ring
  · have hQ₂ := mem_case3_Q2_iff ℓ k
    rw [case3AtomCls_iff _ _ _ _ _ (case3_disjoint_Q0_Q1 hℓ hℓ2 hk) hQ₂ hη1] at hj
    rw [hammingNorm_tracePairMap_definingSetD2_case3_eq hp2 hℓ hℓ2 hpℓ hk hord hcard hα hf hfq
      hmod hp4 hη hgd]
    fin_cases j <;> obtain ⟨_, hr⟩ := hj <;> dsimp only at hr <;>
      simp only [eqAtomMap, hr, hη_ne, (by decide : (-1 : ℤ) ≠ 1), ite_true, ite_false] <;>
      split_ifs with h <;> first | rfl | exact absurd ((hQ₂ _).mpr (.inl hr.2.2.2)) h |
        exact absurd ((hQ₂ _).mpr (.inr hr.2.2.2)) h

/-- Theorem `Th2(3)`: closed-form one-variable `Set.weightPolynomial` of $\mathcal{C}_{D'}$
in Subcase 3a (`Table 3`), valid unconditionally for all $k \ge 1$. -/
theorem weightPolynomial_definingSetD2_case3_eq {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 1) (hη : case3Eta1 p ℓ k = case3Eta2 p ℓ k) :
    (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightPolynomial =
      1 + ∑ i : Fin 8, (case3EqFreq p ℓ k ε i) • Polynomial.X ^ case3EqWeight p ℓ k ε i :=
  weightPolynomial_of_weightDistribution _ Finset.univ _ _
    (weightDistribution_definingSetD2_case3_eq hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hmod hp4 hη)

/-- Theorem `Th2(3)`: closed-form homogeneous `Set.weightEnumerator` of $\mathcal{C}_{D'}$
in Subcase 3a (`Table 3`), valid unconditionally for all $k \ge 1$. -/
theorem weightEnumerator_definingSetD2_case3_eq {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 1) (hη : case3Eta1 p ℓ k = case3Eta2 p ℓ k) :
    let n := case3Length p ℓ k ε
    (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightEnumerator =
      MvPolynomial.X 0 ^ n +
        ∑ i : Fin 8, (case3EqFreq p ℓ k ε i) •
          (MvPolynomial.X 0 ^ (n - case3EqWeight p ℓ k ε i) *
            MvPolynomial.X 1 ^ case3EqWeight p ℓ k ε i) := by
  have hn : Fintype.card ↥(definingSetD2 p ℓ k (Fq := Fq) f) = case3Length p ℓ k ε := by
    rw [Fintype.card_coe, case3Length_eq_card hp2 hℓ hℓ2 hpℓ hk hord hcard hf hmod]
  simpa only [hn] using weightEnumerator_of_weightPolynomial _ Finset.univ _ _
    (weightPolynomial_definingSetD2_case3_eq hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hmod hp4 hη)

/-- Theorem `Th2(3)`: $\mathcal{C}_{D'}$ is an at-most-$8$-weight linear code in Subcase 3a
(`Table 3`), valid unconditionally for all $k \ge 1$. -/
theorem nonzeroWeightCount_definingSetD2_case3_eq {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 1) (hη : case3Eta1 p ℓ k = case3Eta2 p ℓ k) :
    #{w ∈ Finset.Icc 1 (case3Length p ℓ k ε) |
        (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
          Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w ≠ 0} ≤ 8 :=
  (card_nonzero_weights_le _ (case3Length p ℓ k ε) (Finset.univ : Finset (Fin 8)) _ _
    (weightDistribution_definingSetD2_case3_eq hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hmod hp4
      hη)).trans (by simp)

/-- Theorem `Th2(3)`: when $2 \le k$, $\mathcal{C}_{D'}$ has exactly $8$ distinct nonzero
weights in Subcase 3a (`Table 3`). -/
theorem nonzeroWeightCount_definingSetD2_case3_eq_of_two_le_k {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk2 : 2 ≤ k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 1) (hη : case3Eta1 p ℓ k = case3Eta2 p ℓ k) :
    #{w ∈ Finset.Icc 1 (case3Length p ℓ k ε) |
        (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
          Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w ≠ 0} = 8 :=
  have hε := ((isWeaklyRegularBent_def p f fStar ε).mp hf.isWeaklyRegularBent).1
  nonzeroWeightCount_case3_aux hp2 hℓ hℓ2 hpℓ (by omega) hord hcard hf hmod _ _
    (weightDistribution_definingSetD2_case3_eq hp2 hℓ hℓ2 hpℓ (by omega) hord hcard hf hfq hmod
      hp4 hη)
    (case3EqWeight_pos hp2 hℓ hℓ2 hpℓ (by omega) hord hε)
    (case3EqFreq_pos hp2 hℓ hℓ2 hpℓ hk2 hord hε)
    (weights_distinct_definingSetD2_case3_eq hp2 hℓ hℓ2 hpℓ hk2 hord hmod hp4 hε)

/-- Theorem `Th2(3)` (`Table 4`): exact `Set.weightDistribution` of $\mathcal{C}_{D'}$ in
Subcase 3b ($\ell \not\equiv 1 \pmod p$, $p \equiv 1 \pmod 4$, $\eta_1(t_1) = -\eta_1(t_2)$),
valid unconditionally for all $k \ge 1$. -/
theorem weightDistribution_definingSetD2_case3_neg {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 1) (hη : case3Eta1 p ℓ k = -case3Eta2 p ℓ k) (w : ℕ) :
    (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) +
        ∑ i : Fin 9, if w = case3NegWeight p ℓ k ε i then case3NegFreq p ℓ k ε i else 0 := by
  have hp : p.Prime := Fact.out
  have hε := ((isWeaklyRegularBent_def p f fStar ε).mp hf.isWeaklyRegularBent).1
  obtain ⟨hη1, _, _⟩ := case3Eta_dichotomy hℓ hpℓ hk hmod
  have hη_ne : -case3Eta1 p ℓ k ≠ case3Eta1 p ℓ k := by rcases hη1 with h | h <;> rw [h] <;> decide
  refine weightDistribution_case3_atoms hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hmod negAtomMap
    (case3NegWeight p ℓ k ε) (case3NegFreq p ℓ k ε) (fun i ↦ ?_) (fun α hα gd hgd j hj ↦ ?_) w
  · rw [← Int.natCast_inj, Nat.cast_sum, case3NegFreq_coe hp2 hℓ hℓ2 hk hε i]
    simp_rw [case3AtomFreq_coe hp hp2 hℓ hℓ2 hk hε]
    rw [sum_negAtomMap]; revert i; apply fin9_forall
    all_goals rw [case3NegFreqInt_eq]
    all_goals simp only [Fin.reduceEq, ite_true, ite_false, case3AtomFreqInt]
    all_goals ring
  · have hQ₂ := mem_case3_Q2_iff ℓ k
    have hdisj := case3_disjoint_Q0_Q1 hℓ hℓ2 hk
    rw [case3AtomCls_iff _ _ _ _ _ hdisj hQ₂ hη1] at hj
    rw [hammingNorm_tracePairMap_definingSetD2_case3_neg hp2 hℓ hℓ2 hpℓ hk hord hcard hα hf hfq
      hmod hp4 hη hgd]
    fin_cases j <;> obtain ⟨_, hr⟩ := hj <;> dsimp only at hr <;>
      simp only [negAtomMap, hr, hη_ne, (by decide : (-1 : ℤ) ≠ 1), ite_true, ite_false] <;>
      split_ifs with h <;> first
        | rfl | exact absurd h (Finset.disjoint_right.mp hdisj hr.2.2.2)
        | exact absurd h (Finset.disjoint_left.mp hdisj hr.2.2.2)
        | exact absurd ((hQ₂ _).mpr (.inl h)) hr.2.2.2
        | exact absurd ((hQ₂ _).mpr (.inr h)) hr.2.2.2

/-- Theorem `Th2(3)`: closed-form one-variable `Set.weightPolynomial` of $\mathcal{C}_{D'}$
in Subcase 3b (`Table 4`), valid unconditionally for all $k \ge 1$. -/
theorem weightPolynomial_definingSetD2_case3_neg {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 1) (hη : case3Eta1 p ℓ k = -case3Eta2 p ℓ k) :
    (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightPolynomial =
      1 + ∑ i : Fin 9, (case3NegFreq p ℓ k ε i) • Polynomial.X ^ case3NegWeight p ℓ k ε i :=
  weightPolynomial_of_weightDistribution _ Finset.univ _ _
    (weightDistribution_definingSetD2_case3_neg hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hmod hp4 hη)

/-- Theorem `Th2(3)`: closed-form homogeneous `Set.weightEnumerator` of $\mathcal{C}_{D'}$
in Subcase 3b (`Table 4`), valid unconditionally for all $k \ge 1$. -/
theorem weightEnumerator_definingSetD2_case3_neg {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 1) (hη : case3Eta1 p ℓ k = -case3Eta2 p ℓ k) :
    let n := case3Length p ℓ k ε
    (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightEnumerator =
      MvPolynomial.X 0 ^ n +
        ∑ i : Fin 9, (case3NegFreq p ℓ k ε i) •
          (MvPolynomial.X 0 ^ (n - case3NegWeight p ℓ k ε i) *
            MvPolynomial.X 1 ^ case3NegWeight p ℓ k ε i) := by
  have hn : Fintype.card ↥(definingSetD2 p ℓ k (Fq := Fq) f) = case3Length p ℓ k ε := by
    rw [Fintype.card_coe, case3Length_eq_card hp2 hℓ hℓ2 hpℓ hk hord hcard hf hmod]
  simpa only [hn] using weightEnumerator_of_weightPolynomial _ Finset.univ _ _
    (weightPolynomial_definingSetD2_case3_neg hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hmod hp4 hη)

/-- Theorem `Th2(3)`: $\mathcal{C}_{D'}$ is an at-most-$9$-weight linear code in Subcase 3b
(`Table 4`), valid unconditionally for all $k \ge 1$. -/
theorem nonzeroWeightCount_definingSetD2_case3_neg {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 1) (hη : case3Eta1 p ℓ k = -case3Eta2 p ℓ k) :
    #{w ∈ Finset.Icc 1 (case3Length p ℓ k ε) |
        (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
          Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w ≠ 0} ≤ 9 :=
  (card_nonzero_weights_le _ (case3Length p ℓ k ε) (Finset.univ : Finset (Fin 9)) _ _
    (weightDistribution_definingSetD2_case3_neg hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hmod hp4
      hη)).trans (by simp)

/-- Theorem `Th2(3)`: when $2 \le k$, $\mathcal{C}_{D'}$ has exactly $9$ distinct nonzero
weights in Subcase 3b (`Table 4`). -/
theorem nonzeroWeightCount_definingSetD2_case3_neg_of_two_le_k {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hpℓ : p ≠ ℓ) (hk2 : 2 ≤ k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p ≠ 1) (hp4 : p % 4 = 1) (hη : case3Eta1 p ℓ k = -case3Eta2 p ℓ k) :
    #{w ∈ Finset.Icc 1 (case3Length p ℓ k ε) |
        (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
          Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w ≠ 0} = 9 :=
  have hε := ((isWeaklyRegularBent_def p f fStar ε).mp hf.isWeaklyRegularBent).1
  nonzeroWeightCount_case3_aux hp2 hℓ hℓ2 hpℓ (by omega) hord hcard hf hmod _ _
    (weightDistribution_definingSetD2_case3_neg hp2 hℓ hℓ2 hpℓ (by omega) hord hcard hf hfq hmod
      hp4 hη)
    (case3NegWeight_pos hp2 hℓ hℓ2 hpℓ (by omega) hord hε)
    (case3NegFreq_pos hp2 hℓ hℓ2 hpℓ hk2 hord hε)
    (weights_distinct_definingSetD2_case3_neg hp2 hℓ hℓ2 hpℓ hk2 hord hmod hp4 hε)

end WeightDistributions

end Papers.arxiv_2510_25578
