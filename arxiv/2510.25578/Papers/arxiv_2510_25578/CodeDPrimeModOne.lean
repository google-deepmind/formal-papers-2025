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

public import Papers.arxiv_2510_25578.CodeDPrimeModOneBase

import Mathlib.FieldTheory.Finite.Basic
import Papers.arxiv_2510_25578.Partitions

/-!
# Weight Distributions of `C_{D'}` for `ℓ ≡ 1 (mod p)` (Theorem `Th2(1)–(2)`, `Tables 1–2`)

Formalizes the codeword Hamming weight evaluations and exact `Set.weightDistribution`,
`Set.weightPolynomial`, `Set.weightEnumerator`, and `nonzeroWeightCount` results for Theorem
`Th2(1)–(2)` (`Tables 1–2`) from `main.tex` (Section 4), importing
table definitions and distinctness from `CodeDPrimeModOneBase`.

## Source correspondence

* `main.tex`: Section 4, Theorem 2(1)–(2), Tables 8–9 (L1202–1259, L1344–1410).
-/

public section

namespace Papers.arxiv_2510_25578

open Finset

/-! ### 3. Codeword Hamming Weights (`hammingNorm_tracePairMap_definingSetD2_case1/case2`) -/

section CodewordWeights

private lemma d2_mod_one_hamming_setup {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {f fStar : Fq → ZMod p} {ε : ℤ}
    (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar) (hmod : ℓ % p = 1)
    {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0)) :
    (ε = 1 ∨ ε = -1) ∧
      (hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) (γ, δ)) : ℤ) =
        (p : ℤ) ^ (2 * eTot ℓ k - 1) - 1 + ε * spsDivP p ℓ k *
          ((p : ℤ) ^ eTot ℓ k * ((p : ℤ) - 1) - 2 * (p : ℤ) * ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ)) -
          (countCodewordZero2 p ℓ k f γ δ : ℤ) ∧
      (p : ℤ) ^ (2 * eTot ℓ k - 1) =
        (p : ℤ) ^ (2 * eTot ℓ k - 2) * ((p : ℤ) - 1) + (p : ℤ) ^ (2 * eTot ℓ k - 2) ∧
      (expN p ℓ k : ℤ) = ((p : ℤ) ^ eHalf ℓ k - 1) * (sParam p ℓ k : ℤ) ∧
      (p : ℤ) ^ eTot ℓ k = (p : ℤ) ^ eHalf ℓ k * (p : ℤ) ^ eHalf ℓ k ∧
      (p : ℤ) ^ (eTot ℓ k - 1) = (p : ℤ) ^ (eHalf ℓ k - 1) * (p : ℤ) ^ eHalf ℓ k ∧
      (p : ℤ) ^ eHalf ℓ k = (p : ℤ) ^ (eHalf ℓ k - 1) * (p : ℤ) := by
  have : CharP Fq p := (Algebra.charP_iff (ZMod p) Fq p).mp inferInstance
  have hp : p.Prime := Fact.out; have hpℓ := mod_one_hpℓ hmod
  obtain ⟨hpr, hpe1, hpe, _⟩ := distinct_shared_bounds hp hp2 hℓ hℓ2 hk hmod
  have he6 := (mod_one_params hp hp2 hℓ hℓ2 hk hmod).2.2.2.2
  have hN := expN_eq_sub_one_mul_sParam hp hp2 hℓ hℓ2 hpℓ hk hord
  zify [Nat.one_le_pow (eHalf ℓ k) p hp.pos] at hN
  have hD := card_definingSetD2 hp2 hℓ hℓ2 hpℓ hk hord hcard hf; rw [ite_eq_left hmod] at hD
  refine ⟨((isWeaklyRegularBent_def p f fStar ε).mp hf.isWeaklyRegularBent).1, ?_,
    by rw [show (p : ℤ) ^ (2 * eTot ℓ k - 1) = (p : ℤ) ^ (2 * eTot ℓ k - 2) * (p : ℤ) by
      rw [← pow_succ]; congr 1; omega]; ring, hN, hpe, hpe1, hpr⟩
  rw [hammingNorm_tracePairMap_eq_card_sub, ← countCodewordZero2_def,
    Nat.cast_sub (countCodewordZero2_lt_card hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq hgd).le, hD]

private lemma hammingNorm_definingSetD2_fStar_zero_mod_one {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hfq : IsQuadraticDual p fStar) (hmod : ℓ % p = 1) {γ δ : Fq} (hgd : (γ, δ) ≠ (0, 0))
    (hfγ : fStar γ = 0) :
    hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) (γ, δ)) =
      if δ = 0 then d2Case1Weight p ℓ k ε 0
      else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
        d2Case1Weight p ℓ k ε 1
      else d2Case1Weight p ℓ k ε 2 := by
  have : CharP Fq p := (Algebra.charP_iff (ZMod p) Fq p).mp inferInstance
  have hp : p.Prime := Fact.out; have hpℓ := mod_one_hpℓ hmod
  obtain ⟨hε, hwt, h2e, hN, hpe, hpe1, hpr⟩ :=
    d2_mod_one_hamming_setup hp2 hℓ hℓ2 hk hord hcard hf hfq hmod hgd
  have hcoe := d2Case1Weight_coe hp hp2 hℓ hℓ2 hk hord hmod hε
  apply Nat.cast_injective (R := ℤ); rw [hwt]
  by_cases hδ : δ = 0
  · subst hδ; have hZ := countCodewordZero2_fStar_zero_delta_zero hp2 hℓ hℓ2 hpℓ hk hord hcard
      hf hfq (fun h ↦ hgd (Prod.ext h rfl)) hfγ
    rw [ite_eq_left hmod] at hZ; simp only [ite_true, hcoe 0, d2Case1WeightInt_apply]; rw [hZ, h2e]
    ring
  · have hZ := countCodewordZero2_fStar_zero_delta_ne_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hα hf hfq
      hfγ hδ
    rw [ite_eq_left hmod] at hZ; simp only [hδ, ite_false]
    by_cases hm : negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k <;>
      simp only [hm, ite_true, ite_false, hcoe, d2Case1WeightInt_apply] at hZ ⊢ <;>
      rw [hZ, hN, hpe, hpe1, hpr, h2e] <;> ring

/-- Exact Hamming weight of `tracePairMap p (definingSetD2 p ℓ k f) (γ, δ)` for all
$(\gamma, \delta) \neq (0, 0)$ in Case 1 ($\ell \equiv 1 \pmod p$, $p \equiv 1 \pmod 4$,
`Table 1`). -/
theorem hammingNorm_tracePairMap_definingSetD2_case1 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hfq : IsQuadraticDual p fStar) (hmod : ℓ % p = 1) (hp4 : p % 4 = 1) {γ δ : Fq}
    (hgd : (γ, δ) ≠ (0, 0)) :
    hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) (γ, δ)) =
      if fStar γ = 0 then
        if δ = 0 then d2Case1Weight p ℓ k ε 0
        else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          d2Case1Weight p ℓ k ε 1
        else d2Case1Weight p ℓ k ε 2
      else if δ = 0 then
        if quadraticChar (ZMod p) (fStar γ) = 1 then d2Case1Weight p ℓ k ε 3
        else d2Case1Weight p ℓ k ε 4
      else if quadraticChar (ZMod p) (fStar γ) = 1 then
        if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          d2Case1Weight p ℓ k ε 5
        else d2Case1Weight p ℓ k ε 6
      else d2Case1Weight p ℓ k ε 7 := by
  by_cases hfγ : fStar γ = 0
  · rw [ite_eq_left hfγ]
    exact hammingNorm_definingSetD2_fStar_zero_mod_one hp2 hℓ hℓ2 hk hord hcard hα hf hfq hmod
      hgd hfγ
  · rw [ite_eq_right hfγ]
    have : CharP Fq p := (Algebra.charP_iff (ZMod p) Fq p).mp inferInstance
    have hp : p.Prime := Fact.out; have hpℓ := mod_one_hpℓ hmod
    obtain ⟨hε, hwt, h2e, hN, hpe, hpe1, hpr⟩ :=
      d2_mod_one_hamming_setup hp2 hℓ hℓ2 hk hord hcard hf hfq hmod hgd
    have hcoe := d2Case1Weight_coe hp hp2 hℓ hℓ2 hk hord hmod hε
    apply Nat.cast_injective (R := ℤ); rw [hwt]
    by_cases hδ : δ = 0
    · subst hδ
      have hZ := countCodewordZero2_fStar_ne_zero_delta_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq
        hfγ
      simp only [hmod, hp4, and_self, ite_true] at hZ
      rcases quadraticChar_dichotomy hfγ with hq | hq <;>
        simp only [hq, show (-1 : ℤ) ≠ 1 by decide, ite_true, ite_false, hcoe,
          d2Case1WeightInt_apply] at hZ ⊢ <;> rw [hZ, h2e] <;> ring
    · have hZ := countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_one_mod_four_one hp2 hℓ hℓ2
        hpℓ hk hord hcard hα hf hfq hfγ hδ hmod hp4
      simp only [hδ, ite_false]
      rcases quadraticChar_dichotomy hfγ with hq | hq
      · simp only [hq, ite_true] at hZ ⊢
        by_cases hm : negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k <;>
          simp only [hm, ite_true, ite_false, hcoe, d2Case1WeightInt_apply] at hZ ⊢ <;>
          rw [hZ, hN, hpe, hpe1, hpr, h2e] <;> ring
      · simp only [hq, show (-1 : ℤ) ≠ 1 by decide, ite_false, hcoe 7,
          d2Case1WeightInt_apply] at hZ ⊢
        rw [hZ, hN, hpe, hpe1, hpr, h2e]; split_ifs <;> ring

/-- Alias for `hammingNorm_tracePairMap_definingSetD2_case1` ($\ell \equiv 1 \pmod p$,
$p \equiv 1 \pmod 4$). -/
theorem hammingNorm_tracePairMap_definingSetD2_mod_one_mod_four_one {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hfq : IsQuadraticDual p fStar) (hmod : ℓ % p = 1) (hp4 : p % 4 = 1) {γ δ : Fq}
    (hgd : (γ, δ) ≠ (0, 0)) :
    hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) (γ, δ)) =
      if fStar γ = 0 then
        if δ = 0 then d2Case1Weight p ℓ k ε 0
        else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          d2Case1Weight p ℓ k ε 1
        else d2Case1Weight p ℓ k ε 2
      else if δ = 0 then
        if quadraticChar (ZMod p) (fStar γ) = 1 then d2Case1Weight p ℓ k ε 3
        else d2Case1Weight p ℓ k ε 4
      else if quadraticChar (ZMod p) (fStar γ) = 1 then
        if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          d2Case1Weight p ℓ k ε 5
        else d2Case1Weight p ℓ k ε 6
      else d2Case1Weight p ℓ k ε 7 :=
  hammingNorm_tracePairMap_definingSetD2_case1 hp2 hℓ hℓ2 hk hord hcard hα hf hfq hmod hp4 hgd

/-- Exact Hamming weight of `tracePairMap p (definingSetD2 p ℓ k f) (γ, δ)` for all
$(\gamma, \delta) \neq (0, 0)$ in Case 2 ($\ell \equiv 1 \pmod p$, $p \equiv 3 \pmod 4$,
`Table 2`). -/
theorem hammingNorm_tracePairMap_definingSetD2_case2 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hfq : IsQuadraticDual p fStar) (hmod : ℓ % p = 1) (hp4 : p % 4 = 3) {γ δ : Fq}
    (hgd : (γ, δ) ≠ (0, 0)) :
    hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) (γ, δ)) =
      if fStar γ = 0 then
        if δ = 0 then d2Case2Weight p ℓ k ε 0
        else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          d2Case2Weight p ℓ k ε 1
        else d2Case2Weight p ℓ k ε 2
      else if δ = 0 then d2Case2Weight p ℓ k ε 3
      else if (quadraticChar (ZMod p) (fStar γ) = 1 ∧
            negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k) ∨
          (quadraticChar (ZMod p) (fStar γ) = -1 ∧
            negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k) then d2Case2Weight p ℓ k ε 4
      else d2Case2Weight p ℓ k ε 5 := by
  by_cases hfγ : fStar γ = 0
  · rw [ite_eq_left hfγ]
    have hw0 : d2Case1Weight p ℓ k ε 0 = d2Case2Weight p ℓ k ε 0 := by
      simp only [d2Case1Weight_apply, d2Case2Weight_apply,
        d2Case1WeightInt_apply, d2Case2WeightInt_apply]
    have hw1 : d2Case1Weight p ℓ k ε 1 = d2Case2Weight p ℓ k ε 1 := by
      simp only [d2Case1Weight_apply, d2Case2Weight_apply,
        d2Case1WeightInt_apply, d2Case2WeightInt_apply]
    have hw2 : d2Case1Weight p ℓ k ε 2 = d2Case2Weight p ℓ k ε 2 := by
      simp only [d2Case1Weight_apply, d2Case2Weight_apply,
        d2Case1WeightInt_apply, d2Case2WeightInt_apply]
    simpa only [hw0, hw1, hw2] using
      hammingNorm_definingSetD2_fStar_zero_mod_one hp2 hℓ hℓ2 hk hord hcard hα hf hfq hmod hgd hfγ
  · rw [ite_eq_right hfγ]
    have : CharP Fq p := (Algebra.charP_iff (ZMod p) Fq p).mp inferInstance
    have hp : p.Prime := Fact.out; have hpℓ := mod_one_hpℓ hmod
    obtain ⟨hε, hwt, h2e, hN, hpe, hpe1, hpr⟩ :=
      d2_mod_one_hamming_setup hp2 hℓ hℓ2 hk hord hcard hf hfq hmod hgd
    have hcoe := d2Case2Weight_coe hp hp2 hℓ hℓ2 hk hord hmod hε
    apply Nat.cast_injective (R := ℤ); rw [hwt]
    by_cases hδ : δ = 0
    · subst hδ
      have hZ := countCodewordZero2_fStar_ne_zero_delta_zero hp2 hℓ hℓ2 hpℓ hk hord hcard hf hfq
        hfγ
      simp only [show ¬ p % 4 = 1 by omega, and_false, ite_false] at hZ
      simp only [ite_true, hcoe 3, d2Case2WeightInt_apply]; rw [hZ, h2e]; ring
    · have hZ := countCodewordZero2_fStar_ne_zero_delta_ne_zero_mod_one_mod_four_three hp2 hℓ hℓ2
        hpℓ hk hord hcard hα hf hfq hfγ hδ hmod hp4
      simp only [hδ, ite_false]
      rcases quadraticChar_dichotomy hfγ with hq | hq <;>
        simp only [hq, show (-1 : ℤ) ≠ 1 by decide, show (1 : ℤ) ≠ -1 by decide,
          true_and, false_and, false_or, or_false] at hZ ⊢
      · by_cases h3 : negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k <;>
          simp only [h3, ite_true, ite_false, hcoe, d2Case2WeightInt_apply] at hZ ⊢ <;>
          rw [hZ, hN, hpe, hpe1, hpr, h2e] <;> (try split_ifs) <;> ring
      · by_cases h3 : negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k
        · have hn2 := Finset.disjoint_right.mp (disjoint_P23_P33 hℓ hℓ2 hk) h3
          simp only [h3, hn2, ite_true, ite_false, hcoe 5, d2Case2WeightInt_apply] at hZ ⊢
          rw [hZ, hN, hpe, hpe1, hpr, h2e]; ring
        · by_cases h2 : negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k <;>
            simp only [h3, h2, ite_true, ite_false, hcoe, d2Case2WeightInt_apply] at hZ ⊢ <;>
            rw [hZ, hN, hpe, hpe1, hpr, h2e] <;> ring

/-- Alias for `hammingNorm_tracePairMap_definingSetD2_case2` ($\ell \equiv 1 \pmod p$,
$p \equiv 3 \pmod 4$). -/
theorem hammingNorm_tracePairMap_definingSetD2_mod_one_mod_four_three {p ℓ k : ℕ} [Fact p.Prime]
    (hp2 : p ≠ 2) (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ}
    (hα : Subgroup.zpowers α = ⊤) {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε)
    (hfq : IsQuadraticDual p fStar) (hmod : ℓ % p = 1) (hp4 : p % 4 = 3) {γ δ : Fq}
    (hgd : (γ, δ) ≠ (0, 0)) :
    hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) (γ, δ)) =
      if fStar γ = 0 then
        if δ = 0 then d2Case2Weight p ℓ k ε 0
        else if negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k then
          d2Case2Weight p ℓ k ε 1
        else d2Case2Weight p ℓ k ε 2
      else if δ = 0 then d2Case2Weight p ℓ k ε 3
      else if (quadraticChar (ZMod p) (fStar γ) = 1 ∧
            negIndMod ℓ k α δ ∈ P1Part3 ℓ k ∪ P3Part3 ℓ k) ∨
          (quadraticChar (ZMod p) (fStar γ) = -1 ∧
            negIndMod ℓ k α δ ∈ P1Part2 ℓ k ∪ P3Part2 ℓ k) then d2Case2Weight p ℓ k ε 4
      else d2Case2Weight p ℓ k ε 5 :=
  hammingNorm_tracePairMap_definingSetD2_case2 hp2 hℓ hℓ2 hk hord hcard hα hf hfq hmod hp4 hgd

end CodewordWeights

/-! ### 4. Weight Distributions, Polynomials, Enumerators, and Weight Counts (`Th2(1)–(2)`) -/

section WeightDistributions

private lemma weightDistribution_of_cls {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {f fStar : Fq → ZMod p} {ε : ℤ}
    (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar) (hmod : ℓ % p = 1)
    {n : ℕ} (cls : Fq × Fq → Option (Fin n)) (wFun fFun : Fin n → ℕ)
    (hnone : ∀ gd, cls gd = none ↔ gd = (0, 0))
    (hwt : ∀ gd i, cls gd = some i →
      hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) gd) = wFun i)
    (hcard_i : ∀ i : Fin n, #{gd : Fq × Fq | cls gd = some i} = fFun i) (w : ℕ) :
    (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) + ∑ i : Fin n, if w = wFun i then fFun i else 0 := by
  classical
  rw [weightDistribution_tracePairCode_eq _ (fun _ _ hgd ↦
    tracePairMap_definingSetD2_ne_zero hp2 hℓ hℓ2 (mod_one_hpℓ hmod) hk hord hcard hf hfq hgd) w,
    Finset.card_eq_sum_card_fiberwise (f := cls) (t := (Finset.univ : Finset _))
      fun _ _ ↦ by simp, Fintype.sum_option]
  congr 1
  · have hzm : hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) (0, 0)) = 0 := by
      change hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) 0) = 0
      rw [map_zero, hammingNorm_zero]
    by_cases hw0 : w = 0
    · subst hw0
      rw [ite_eq_left rfl, Finset.filter_filter, show (Finset.univ.filter fun gd ↦
          hammingNorm (tracePairMap p (definingSetD2 p ℓ k (Fq := Fq) f) gd) = 0 ∧ cls gd = none) =
          {(0, 0)} by
        ext gd; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
          hnone]; exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨h ▸ hzm, h⟩⟩, Finset.card_singleton]
    · rw [ite_eq_right hw0, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro gd h; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hnone] at h
      exact hw0 (h.1.symm.trans (h.2 ▸ hzm))
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hwi : w = wFun i
    · rw [ite_eq_left hwi, ← hcard_i i]; congr 1; ext gd
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨(hwt gd i h).trans hwi.symm, h⟩⟩
    · rw [ite_eq_right hwi, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro gd h; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h
      exact hwi (h.1.symm.trans (hwt gd i h.2))

private lemma weight_le_of_dist {p ℓ k : ℕ} [Fact p.Prime] {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] {f : Fq → ZMod p} {κ : Type*} [Fintype κ]
    (wFun fFun : κ → ℕ)
    (hw : ∀ w : ℕ, (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) + ∑ i : κ, if w = wFun i then fFun i else 0)
    (hf_pos : ∀ i : κ, 0 < fFun i) (i : κ) : wFun i ≤ (definingSetD2 p ℓ k (Fq := Fq) f).card := by
  rw [← Fintype.card_coe]; by_contra! hgt
  have h0 := Set.weightDistribution_eq_zero_of_card_lt (C := (tracePairCode p
    (definingSetD2 p ℓ k (Fq := Fq) f) : Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p))) hgt
  rw [hw (wFun i)] at h0
  have hle : fFun i ≤ ∑ j : κ, if wFun i = wFun j then fFun j else 0 := by
    simpa using Finset.single_le_sum (f := fun j ↦ if wFun i = wFun j then fFun j else 0)
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ i)
  have := hf_pos i; omega

private lemma card_prod_of_zcast {α β : Type*} [Fintype α] [Fintype β] {R : α × β → Prop}
    {P : α → Prop} {Q : β → Prop} [DecidablePred R] {dp : DecidablePred P}
    {dq : DecidablePred Q} {a b n : ℤ}
    (ha : ((@Finset.filter α P dp Finset.univ).card : ℤ) = a)
    (hb : ((@Finset.filter β Q dq Finset.univ).card : ℤ) = b)
    (hiff : ∀ xy, R xy ↔ P xy.1 ∧ Q xy.2) (hn : 0 ≤ n) (heq : a * b = n) :
    #{xy : α × β | R xy} = n.toNat := by
  apply Nat.cast_injective (R := ℤ)
  rw [show #{xy : α × β | R xy} = (@Finset.filter (α × β) (fun xy ↦ P xy.1 ∧ Q xy.2)
        (fun xy ↦ @instDecidableAnd _ _ (dp xy.1) (dq xy.2)) Finset.univ).card by
      congr 1; ext xy; simp [hiff xy],
    @card_prod_filter_eq α β _ _ P Q dp dq, Nat.cast_mul, ha, hb, heq, Int.toNat_of_nonneg hn]

private lemma card_prod_or_of_zcast {α β : Type*} [Fintype α] [Fintype β] {R : α × β → Prop}
    {P₁ P₂ : α → Prop} {Q₁ Q₂ : β → Prop} [DecidablePred R] {dp1 : DecidablePred P₁}
    {dp2 : DecidablePred P₂} {dq1 : DecidablePred Q₁} {dq2 : DecidablePred Q₂} {a₁ a₂ b₁ b₂ n : ℤ}
    (ha1 : ((@Finset.filter α P₁ dp1 Finset.univ).card : ℤ) = a₁)
    (ha2 : ((@Finset.filter α P₂ dp2 Finset.univ).card : ℤ) = a₂)
    (hb1 : ((@Finset.filter β Q₁ dq1 Finset.univ).card : ℤ) = b₁)
    (hb2 : ((@Finset.filter β Q₂ dq2 Finset.univ).card : ℤ) = b₂)
    (hdisj : ∀ x, ¬ (P₁ x ∧ P₂ x))
    (hiff : ∀ xy, R xy ↔ (P₁ xy.1 ∧ Q₁ xy.2) ∨ (P₂ xy.1 ∧ Q₂ xy.2))
    (hn : 0 ≤ n) (heq : a₁ * b₁ + a₂ * b₂ = n) : #{xy : α × β | R xy} = n.toNat := by
  classical
  let S₁ := @Finset.filter (α × β) (fun xy ↦ P₁ xy.1 ∧ Q₁ xy.2)
    (fun xy ↦ @instDecidableAnd _ _ (dp1 xy.1) (dq1 xy.2)) Finset.univ
  let S₂ := @Finset.filter (α × β) (fun xy ↦ P₂ xy.1 ∧ Q₂ xy.2)
    (fun xy ↦ @instDecidableAnd _ _ (dp2 xy.1) (dq2 xy.2)) Finset.univ
  have h1 : Finset.univ.filter R = S₁ ∪ S₂ := by ext xy; simp [S₁, S₂, hiff]
  have hd : Disjoint S₁ S₂ := Finset.disjoint_left.mpr fun xy h1 h2 ↦ hdisj xy.1
    ⟨(Finset.mem_filter.mp h1).2.1, (Finset.mem_filter.mp h2).2.1⟩
  apply Nat.cast_injective (R := ℤ)
  rw [h1, Finset.card_union_of_disjoint hd, @card_prod_filter_eq α β _ _ P₁ Q₁ dp1 dq1,
    @card_prod_filter_eq α β _ _ P₂ Q₂ dp2 dq2, Nat.cast_add, Nat.cast_mul, Nat.cast_mul,
    ha1, ha2, hb1, hb2, heq, Int.toNat_of_nonneg hn]

private lemma d2_zcards_all {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2) (hℓ : ℓ.Prime)
    (hℓ2 : ℓ ≠ 2) (hk : 0 < k) (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k)
    {Fq : Type*} [Field Fq] [Fintype Fq] [DecidableEq Fq] [Algebra (ZMod p) Fq]
    (hcard : Fintype.card Fq = p ^ eTot ℓ k) {α : Fqˣ} (hα : Subgroup.zpowers α = ⊤)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hmod : ℓ % p = 1) :
    let Q₁ : Finset ℕ := P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k
    let P23 : Finset ℕ := P1Part2 ℓ k ∪ P3Part2 ℓ k
    let P33 : Finset ℕ := P1Part3 ℓ k ∪ P3Part3 ℓ k
    (#{δ : Fq | δ = 0} : ℤ) = 1 ∧ (#{δ : Fq | δ ≠ 0} : ℤ) = (p : ℤ) ^ eTot ℓ k - 1 ∧
      (#{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∈ Q₁} : ℤ) = 2 * ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ) ∧
      (#{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∉ Q₁} : ℤ) =
        2 * ((ℓ : ℤ) ^ k - (ℓ : ℤ) + 1) * (expN p ℓ k : ℤ) ∧
      (#{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∈ P23} : ℤ) = ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ) ∧
      (#{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∉ P23} : ℤ) =
        (2 * (ℓ : ℤ) ^ k - (ℓ : ℤ) + 1) * (expN p ℓ k : ℤ) ∧
      (#{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∈ P33} : ℤ) = ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ) ∧
      (#{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∉ P33} : ℤ) =
        (2 * (ℓ : ℤ) ^ k - (ℓ : ℤ) + 1) * (expN p ℓ k : ℤ) ∧ (ε = 1 ∨ ε = -1) ∧
      (#{γ : Fq | γ ≠ 0 ∧ fStar γ = 0} : ℤ) =
        (p : ℤ) ^ (eTot ℓ k - 1) + ε * ((p : ℤ) - 1) * spsDivP p ℓ k - 1 ∧
      (#{γ : Fq | fStar γ = 0} : ℤ) =
        (p : ℤ) ^ (eTot ℓ k - 1) + ε * ((p : ℤ) - 1) * spsDivP p ℓ k ∧
      (#{γ : Fq | fStar γ ≠ 0} : ℤ) =
        ((p : ℤ) - 1) * ((p : ℤ) ^ (eTot ℓ k - 1) - ε * spsDivP p ℓ k) ∧
      (#{γ : Fq | fStar γ ≠ 0 ∧ quadraticChar (ZMod p) (fStar γ) = 1} : ℤ) =
        (((p - 1) / 2 : ℕ) : ℤ) * ((p : ℤ) ^ (eTot ℓ k - 1) - ε * spsDivP p ℓ k) ∧
      (#{γ : Fq | fStar γ ≠ 0 ∧ quadraticChar (ZMod p) (fStar γ) = -1} : ℤ) =
        (((p - 1) / 2 : ℕ) : ℤ) * ((p : ℤ) ^ (eTot ℓ k - 1) - ε * spsDivP p ℓ k) ∧
      fStar 0 = 0 := by
  intro Q₁ P23 P33
  have hp : p.Prime := Fact.out; have hpℓ := mod_one_hpℓ hmod; have h1ℓ : 1 ≤ ℓ := hℓ.one_lt.le
  have hℓk : ℓ ≤ ℓ ^ k := (pow_one ℓ).symm.le.trans (Nat.pow_le_pow_right hℓ.pos hk)
  have hQ₁_eq : Q₁ = P23 ∪ P33 := by dsimp [Q₁, P23, P33]; ac_rfl
  have h23_sub := P1Part2_union_P3Part2_subset (ℓ := ℓ) (k := k) hℓ hℓ2 hk
  have h33_sub := P1Part3_union_P3Part3_subset (ℓ := ℓ) (k := k) hℓ hℓ2 hk
  have hQ₁_sub : Q₁ ⊆ PSet ℓ k := hQ₁_eq ▸ Finset.union_subset h23_sub h33_sub
  let cm : ∀ {Q : Finset ℕ}, Q ⊆ PSet ℓ k →
      #{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∈ Q} = Q.card * expN p ℓ k :=
    fun hQ ↦ card_filter_negIndMod_mem hp hp2 hℓ hℓ2 hpℓ hk hord hcard hα hQ
  have hnot : ∀ {Q : Finset ℕ}, Q ⊆ PSet ℓ k →
      #{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∉ Q} = (PSet ℓ k \ Q).card * expN p ℓ k :=
    fun {Q} _ ↦ by
    rw [show (Finset.univ.filter fun d : Fq ↦ d ≠ 0 ∧ negIndMod ℓ k α d ∉ Q) =
        Finset.univ.filter fun d : Fq ↦ d ≠ 0 ∧ negIndMod ℓ k α d ∈ PSet ℓ k \ Q by
      ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_sdiff,
        negIndMod_mem_PSet hℓ α d]]
    exact cm Finset.sdiff_subset
  have hnot23 : ∀ {Q : Finset ℕ}, Q ⊆ PSet ℓ k → Q.card = ℓ - 1 →
      (#{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∉ Q} : ℤ) =
        (2 * (ℓ : ℤ) ^ k - (ℓ : ℤ) + 1) * (expN p ℓ k : ℤ) := fun hQ hQc ↦ by
    rw [hnot hQ, Finset.card_sdiff, Finset.inter_eq_left.mpr hQ, card_PSet, hQc, Nat.cast_mul,
      Nat.cast_sub (by omega), Nat.cast_sub h1ℓ]; push_cast; ring
  have hall : (#{δ : Fq | δ ≠ 0} : ℤ) = (p : ℤ) ^ eTot ℓ k - 1 := by
    have h1 := cm (le_refl (PSet ℓ k))
    rw [card_PSet, show (Finset.univ.filter fun δ : Fq ↦ δ ≠ 0 ∧ negIndMod ℓ k α δ ∈ PSet ℓ k) =
        Finset.univ.filter fun δ : Fq ↦ δ ≠ 0 by
      ext δ; simp only [Finset.mem_filter, Finset.mem_univ, true_and, negIndMod_mem_PSet hℓ α δ,
        and_true]]
      at h1
    have h2 := two_mul_pow_mul_expN hp hp2 hℓ hℓ2 hpℓ hk hord
    zify [Nat.one_le_pow (eTot ℓ k) p hp.pos] at h2; rw [h1]; push_cast; linarith
  have hin23 : ∀ {Q : Finset ℕ}, Q ⊆ PSet ℓ k → Q.card = ℓ - 1 →
      (#{δ : Fq | δ ≠ 0 ∧ negIndMod ℓ k α δ ∈ Q} : ℤ) = ((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ) :=
    fun hQ hQc ↦ by rw [cm hQ, hQc, Nat.cast_mul, Nat.cast_sub h1ℓ]; push_cast; rfl
  refine ⟨by rw [Finset.filter_eq']; simp, hall, ?_, ?_,
    hin23 h23_sub (card_P1Part2_union_P3Part2 hℓ hℓ2 hk),
    hnot23 h23_sub (card_P1Part2_union_P3Part2 hℓ hℓ2 hk),
    hin23 h33_sub (card_P1Part3_union_P3Part3 hℓ hℓ2 hk),
    hnot23 h33_sub (card_P1Part3_union_P3Part3 hℓ hℓ2 hk),
    ((isWeaklyRegularBent_def p f fStar ε).mp hf.isWeaklyRegularBent).1,
    card_filter_fStar_eq_zero_ne_zero hp2 hℓ hℓ2 hk hcard hf,
    card_filter_fStar_eq_zero hp2 hℓ hℓ2 hk hcard hf,
    card_filter_fStar_ne_zero hp2 hℓ hℓ2 hk hcard hf,
    card_filter_fStar_quadraticChar_eq_one hp2 hℓ hℓ2 hk hcard hf,
    card_filter_fStar_quadraticChar_eq_neg_one hp2 hℓ hℓ2 hk hcard hf, fStar_zero_eq_zero hp2 hf⟩
  · rw [cm hQ₁_sub, hQ₁_eq, card_P1234 hℓ hℓ2 hk, Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h1ℓ]
    push_cast; ring
  · rw [hnot hQ₁_sub, hQ₁_eq, card_sdiff_P1234 hℓ hℓ2 hk, Nat.cast_mul, Nat.cast_mul,
      Nat.cast_add, Nat.cast_sub hℓk]; push_cast; ring

/-- Theorem `Th2(1)` (`Table 1`): exact `Set.weightDistribution` of $\mathcal{C}_{D'}$ in Case 1
($\ell \equiv 1 \pmod p$, $p \equiv 1 \pmod 4$), valid unconditionally for all $k \ge 1$. -/
theorem weightDistribution_definingSetD2_case1 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p = 1) (hp4 : p % 4 = 1) (w : ℕ) :
    (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) +
        ∑ i : Fin 8, if w = d2Case1Weight p ℓ k ε i then d2Case1Freq p ℓ k ε i else 0 := by
  classical
  have hp : p.Prime := Fact.out; obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hα : Subgroup.zpowers α = ⊤ := eq_top_iff.mpr fun x _ ↦ hα_gen x
  let Q₁ := P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k
  let cls : Fq × Fq → Option (Fin 8) := fun gd ↦
    if gd = (0, 0) then none else if fStar gd.1 = 0 then
      if gd.2 = 0 then some 0 else if negIndMod ℓ k α gd.2 ∈ Q₁ then some 1 else some 2
    else if gd.2 = 0 then if quadraticChar (ZMod p) (fStar gd.1) = 1 then some 3 else some 4
    else if quadraticChar (ZMod p) (fStar gd.1) = 1 then
      if negIndMod ℓ k α gd.2 ∈ Q₁ then some 5 else some 6 else some 7
  refine weightDistribution_of_cls hp2 hℓ hℓ2 hk hord hcard hf hfq hmod cls _ _ (fun gd ↦ ?_)
    (fun gd i hcl ↦ ?_) (fun i ↦ ?_) w
  · dsimp only [cls]; split_ifs with h0 <;> constructor <;> intro h <;>
      first | rfl | exact h0 | exact absurd h h0 | cases h
  · have hgd : gd ≠ (0, 0) := fun h ↦ by
      rw [h] at hcl; dsimp only [cls] at hcl; rw [ite_eq_left rfl] at hcl; cases hcl
    rw [hammingNorm_tracePairMap_definingSetD2_case1 hp2 hℓ hℓ2 hk hord hcard hα hf hfq hmod
      hp4 hgd]
    dsimp only [cls] at hcl; split_ifs at hcl <;> cases hcl <;>
      (try dsimp only [Q₁] at *) <;> simp only [*, ↓reduceIte]
  · obtain ⟨hd0, hd_all, hQ1_in, hQ1_out, _, _, _, _, hε, hg00, hg0, _, hgp, hgn, hf0⟩ :=
      d2_zcards_all hp2 hℓ hℓ2 hk hord hcard hα hf hmod
    have hfp := fun i ↦ (d2Case1FreqInt_pos hp hp2 hℓ hℓ2 hk hord hmod hε i).le
    let P1 : Fin 8 → Fq × Fq → Prop
      | 0 => fun gd ↦ (gd.1 ≠ 0 ∧ fStar gd.1 = 0) ∧ gd.2 = 0
      | 1 => fun gd ↦ fStar gd.1 = 0 ∧ (gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∈ Q₁)
      | 2 => fun gd ↦ fStar gd.1 = 0 ∧ (gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∉ Q₁)
      | 3 => fun gd ↦ (fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = 1) ∧ gd.2 = 0
      | 4 => fun gd ↦ (fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = -1) ∧ gd.2 = 0
      | 5 => fun gd ↦ (fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = 1) ∧
          (gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∈ Q₁)
      | 6 => fun gd ↦ (fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = 1) ∧
          (gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∉ Q₁)
      | 7 => fun gd ↦ (fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = -1) ∧ gd.2 ≠ 0
    have hiff : ∀ (j : Fin 8) (gd : Fq × Fq), cls gd = some j ↔ P1 j gd := fun j ⟨γ, δ⟩ ↦ by
      by_cases h0 : (γ, δ) = (0, 0)
      · rcases Prod.ext_iff.mp h0 with ⟨rfl, rfl⟩; fin_cases j <;> simp [cls, P1, hf0]
      · by_cases hfγ : fStar γ = 0 <;> by_cases hδ : δ = 0
        · subst hδ; have hγ : γ ≠ 0 := fun h ↦ h0 (Prod.ext h rfl)
          fin_cases j <;> simp [cls, P1, h0, hfγ, hγ]
        · by_cases hm : negIndMod ℓ k α δ ∈ Q₁ <;> fin_cases j <;> simp [cls, P1, h0, hfγ, hδ, hm]
        · subst hδ; rcases quadraticChar_dichotomy hfγ with hq | hq <;>
            (fin_cases j <;> dsimp only [cls, P1] <;> rw [hq] <;> simp [h0, hfγ])
        · rcases quadraticChar_dichotomy hfγ with hq | hq <;>
            by_cases hm : negIndMod ℓ k α δ ∈ Q₁ <;>
            (fin_cases j <;> dsimp only [cls, P1] <;> rw [hq] <;> simp [h0, hfγ, hδ, hm])
    fin_cases i <;> rw [d2Case1Freq_apply]
    · exact card_prod_of_zcast hg00 hd0 (hiff 0) (hfp 0) (by rw [d2Case1FreqInt_apply]; ring)
    · exact card_prod_of_zcast hg0 hQ1_in (hiff 1) (hfp 1) (by rw [d2Case1FreqInt_apply])
    · exact card_prod_of_zcast hg0 hQ1_out (hiff 2) (hfp 2) (by rw [d2Case1FreqInt_apply])
    · exact card_prod_of_zcast hgp hd0 (hiff 3) (hfp 3) (by rw [d2Case1FreqInt_apply]; ring)
    · exact card_prod_of_zcast hgn hd0 (hiff 4) (hfp 4) (by rw [d2Case1FreqInt_apply]; ring)
    · exact card_prod_of_zcast hgp hQ1_in (hiff 5) (hfp 5) (by rw [d2Case1FreqInt_apply])
    · exact card_prod_of_zcast hgp hQ1_out (hiff 6) (hfp 6) (by rw [d2Case1FreqInt_apply])
    · exact card_prod_of_zcast hgn hd_all (hiff 7) (hfp 7) (by rw [d2Case1FreqInt_apply])

/-- Theorem `Th2(1)`: closed-form one-variable `Set.weightPolynomial` of $\mathcal{C}_{D'}$ in
Case 1 ($\ell \equiv 1 \pmod p$, $p \equiv 1 \pmod 4$, `Table 1`). -/
theorem weightPolynomial_definingSetD2_case1 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p = 1) (hp4 : p % 4 = 1) :
    (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightPolynomial =
      1 + ∑ i : Fin 8, (d2Case1Freq p ℓ k ε i) • Polynomial.X ^ d2Case1Weight p ℓ k ε i :=
  weightPolynomial_of_weightDistribution _ Finset.univ _ _
    (weightDistribution_definingSetD2_case1 hp2 hℓ hℓ2 hk hord hcard hf hfq hmod hp4)

/-- Theorem `Th2(1)`: closed-form homogeneous `Set.weightEnumerator` of $\mathcal{C}_{D'}$ in
Case 1 ($\ell \equiv 1 \pmod p$, $p \equiv 1 \pmod 4$, `Table 1`). -/
theorem weightEnumerator_definingSetD2_case1 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p = 1) (hp4 : p % 4 = 1) :
    let n := (definingSetD2 p ℓ k (Fq := Fq) f).card
    (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightEnumerator =
      MvPolynomial.X 0 ^ n +
        ∑ i : Fin 8, (d2Case1Freq p ℓ k ε i) •
          (MvPolynomial.X 0 ^ (n - d2Case1Weight p ℓ k ε i) *
            MvPolynomial.X 1 ^ d2Case1Weight p ℓ k ε i) := by
  simpa only [Fintype.card_coe] using weightEnumerator_of_weightPolynomial _ Finset.univ _ _
    (weightPolynomial_definingSetD2_case1 hp2 hℓ hℓ2 hk hord hcard hf hfq hmod hp4)

/-- Theorem `Th2(1)`: $\mathcal{C}_{D'}$ is an 8-weight linear code for all valid $(p, \ell, k)$
with $\ell \equiv 1 \pmod p$ and $p \equiv 1 \pmod 4$. -/
theorem nonzeroWeightCount_definingSetD2_case1 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p = 1) (hp4 : p % 4 = 1) :
    #{w ∈ Finset.Icc 1 (definingSetD2 p ℓ k (Fq := Fq) f).card |
        (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
          Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w ≠ 0} = 8 := by
  have hp : p.Prime := Fact.out
  have hε := ((isWeaklyRegularBent_def p f fStar ε).mp hf.isWeaklyRegularBent).1
  have hd := weightDistribution_definingSetD2_case1 hp2 hℓ hℓ2 hk hord hcard hf hfq hmod hp4
  have hfp := d2Case1Freq_pos hp hp2 hℓ hℓ2 hk hord hmod hε
  exact (card_nonzero_weights_of_distinct _ _ Finset.univ _ _ hd (fun i _ ↦ d2Case1Weight_pos
    hp hp2 hℓ hℓ2 hk hord hmod hε i) (fun i _ ↦ weight_le_of_dist _ _ hd hfp i) (fun i _ ↦ hfp i)
    (fun _ _ _ _ h ↦ weights_distinct_definingSetD2_case1 hp hp2 hℓ hℓ2 hk hord hmod hε h)).trans
    (by simp)

/-- Theorem `Th2(2)` (`Table 2`): exact `Set.weightDistribution` of $\mathcal{C}_{D'}$ in Case 2
($\ell \equiv 1 \pmod p$, $p \equiv 3 \pmod 4$), valid unconditionally for all $k \ge 1$. -/
theorem weightDistribution_definingSetD2_case2 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p = 1) (hp4 : p % 4 = 3) (w : ℕ) :
    (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w =
      (if w = 0 then 1 else 0) +
        ∑ i : Fin 6, if w = d2Case2Weight p ℓ k ε i then d2Case2Freq p ℓ k ε i else 0 := by
  classical
  have hp : p.Prime := Fact.out; obtain ⟨α, hα_gen⟩ := IsCyclic.exists_generator (α := Fqˣ)
  have hα : Subgroup.zpowers α = ⊤ := eq_top_iff.mpr fun x _ ↦ hα_gen x
  let Q₁ := P1Part2 ℓ k ∪ P1Part3 ℓ k ∪ P3Part2 ℓ k ∪ P3Part3 ℓ k
  let P23 := P1Part2 ℓ k ∪ P3Part2 ℓ k; let P33 := P1Part3 ℓ k ∪ P3Part3 ℓ k
  let cls : Fq × Fq → Option (Fin 6) := fun gd ↦
    if gd = (0, 0) then none else if fStar gd.1 = 0 then
      if gd.2 = 0 then some 0 else if negIndMod ℓ k α gd.2 ∈ Q₁ then some 1 else some 2
    else if gd.2 = 0 then some 3
    else if (quadraticChar (ZMod p) (fStar gd.1) = 1 ∧ negIndMod ℓ k α gd.2 ∈ P33) ∨
        (quadraticChar (ZMod p) (fStar gd.1) = -1 ∧ negIndMod ℓ k α gd.2 ∈ P23) then some 4
    else some 5
  refine weightDistribution_of_cls hp2 hℓ hℓ2 hk hord hcard hf hfq hmod cls _ _ (fun gd ↦ ?_)
    (fun gd i hcl ↦ ?_) (fun i ↦ ?_) w
  · dsimp only [cls]; split_ifs with h0 <;> constructor <;> intro h <;>
      first | rfl | exact h0 | exact absurd h h0 | cases h
  · have hgd : gd ≠ (0, 0) := fun h ↦ by
      rw [h] at hcl; dsimp only [cls] at hcl; rw [ite_eq_left rfl] at hcl; cases hcl
    rw [hammingNorm_tracePairMap_definingSetD2_case2 hp2 hℓ hℓ2 hk hord hcard hα hf hfq hmod
      hp4 hgd]
    dsimp only [cls] at hcl; split_ifs at hcl <;> cases hcl <;>
      (try dsimp only [Q₁, P23, P33] at *) <;> simp only [*, ↓reduceIte]
  · obtain ⟨hd0, _, hQ1_in, hQ1_out, h23_in, h23_out, h33_in, h33_out,
        hε, hg00, hg0, hgn0, hgp, hgn, hf0⟩ := d2_zcards_all hp2 hℓ hℓ2 hk hord hcard hα hf hmod
    have hfp := fun i ↦ (d2Case2FreqInt_pos hp hp2 hℓ hℓ2 hk hord hmod hε i).le
    have hp_odd : p % 2 = 1 := Nat.odd_iff.mp (hp.odd_of_ne_two hp2)
    have h2half : 2 * (((p - 1) / 2 : ℕ) : ℤ) = (p : ℤ) - 1 := by zify [hp.pos]; omega
    have hdisj : ∀ γ : Fq, ¬ ((fStar γ ≠ 0 ∧ quadraticChar (ZMod p) (fStar γ) = 1) ∧
        (fStar γ ≠ 0 ∧ quadraticChar (ZMod p) (fStar γ) = -1)) := fun _ h ↦ by omega
    let P2 : Fin 6 → Fq × Fq → Prop
      | 0 => fun gd ↦ (gd.1 ≠ 0 ∧ fStar gd.1 = 0) ∧ gd.2 = 0
      | 1 => fun gd ↦ fStar gd.1 = 0 ∧ (gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∈ Q₁)
      | 2 => fun gd ↦ fStar gd.1 = 0 ∧ (gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∉ Q₁)
      | 3 => fun gd ↦ fStar gd.1 ≠ 0 ∧ gd.2 = 0
      | 4 => fun gd ↦ ((fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = 1) ∧
            (gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∈ P33)) ∨ ((fStar gd.1 ≠ 0 ∧
            quadraticChar (ZMod p) (fStar gd.1) = -1) ∧ (gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∈ P23))
      | 5 => fun gd ↦ ((fStar gd.1 ≠ 0 ∧ quadraticChar (ZMod p) (fStar gd.1) = 1) ∧
            (gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∉ P33)) ∨ ((fStar gd.1 ≠ 0 ∧
            quadraticChar (ZMod p) (fStar gd.1) = -1) ∧ (gd.2 ≠ 0 ∧ negIndMod ℓ k α gd.2 ∉ P23))
    have hiff : ∀ (j : Fin 6) (gd : Fq × Fq), cls gd = some j ↔ P2 j gd := fun j ⟨γ, δ⟩ ↦ by
      by_cases h0 : (γ, δ) = (0, 0)
      · rcases Prod.ext_iff.mp h0 with ⟨rfl, rfl⟩; fin_cases j <;> simp [cls, P2, hf0]
      · by_cases hfγ : fStar γ = 0 <;> by_cases hδ : δ = 0
        · subst hδ; have hγ : γ ≠ 0 := fun h ↦ h0 (Prod.ext h rfl)
          fin_cases j <;> simp [cls, P2, h0, hfγ, hγ]
        · by_cases hm : negIndMod ℓ k α δ ∈ Q₁ <;> fin_cases j <;> simp [cls, P2, h0, hfγ, hδ, hm]
        · subst hδ; fin_cases j <;> simp [cls, P2, h0, hfγ]
        · rcases quadraticChar_dichotomy hfγ with hq | hq
          · by_cases h3 : negIndMod ℓ k α δ ∈ P33 <;>
              (fin_cases j <;> dsimp only [cls, P2] <;> rw [hq] <;> simp [h0, hfγ, hδ, h3])
          · by_cases h2 : negIndMod ℓ k α δ ∈ P23 <;>
              (fin_cases j <;> dsimp only [cls, P2] <;> rw [hq] <;> simp [h0, hfγ, hδ, h2])
    fin_cases i <;> rw [d2Case2Freq_apply]
    · exact card_prod_of_zcast hg00 hd0 (hiff 0) (hfp 0) (by rw [d2Case2FreqInt_apply]; ring)
    · exact card_prod_of_zcast hg0 hQ1_in (hiff 1) (hfp 1) (by rw [d2Case2FreqInt_apply])
    · exact card_prod_of_zcast hg0 hQ1_out (hiff 2) (hfp 2) (by rw [d2Case2FreqInt_apply])
    · exact card_prod_of_zcast hgn0 hd0 (hiff 3) (hfp 3) (by rw [d2Case2FreqInt_apply]; ring)
    · refine card_prod_or_of_zcast hgp hgn h33_in h23_in hdisj (hiff 4) (hfp 4)
        (by rw [d2Case2FreqInt_apply]; dsimp only; linear_combination (((p : ℤ) ^ (eTot ℓ k - 1) -
          ε * spsDivP p ℓ k) * (((ℓ : ℤ) - 1) * (expN p ℓ k : ℤ))) * h2half)
    · refine card_prod_or_of_zcast hgp hgn h33_out h23_out hdisj (hiff 5) (hfp 5)
        (by rw [d2Case2FreqInt_apply]; dsimp only; linear_combination (((p : ℤ) ^ (eTot ℓ k - 1) -
          ε * spsDivP p ℓ k) * ((2 * (ℓ : ℤ) ^ k - (ℓ : ℤ) + 1) * (expN p ℓ k : ℤ))) * h2half)

/-- Theorem `Th2(2)`: closed-form one-variable `Set.weightPolynomial` of $\mathcal{C}_{D'}$ in
Case 2 ($\ell \equiv 1 \pmod p$, $p \equiv 3 \pmod 4$, `Table 2`). -/
theorem weightPolynomial_definingSetD2_case2 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p = 1) (hp4 : p % 4 = 3) :
    (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightPolynomial =
      1 + ∑ i : Fin 6, (d2Case2Freq p ℓ k ε i) • Polynomial.X ^ d2Case2Weight p ℓ k ε i :=
  weightPolynomial_of_weightDistribution _ Finset.univ _ _
    (weightDistribution_definingSetD2_case2 hp2 hℓ hℓ2 hk hord hcard hf hfq hmod hp4)

/-- Theorem `Th2(2)`: closed-form homogeneous `Set.weightEnumerator` of $\mathcal{C}_{D'}$ in
Case 2 ($\ell \equiv 1 \pmod p$, $p \equiv 3 \pmod 4$, `Table 2`). -/
theorem weightEnumerator_definingSetD2_case2 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p = 1) (hp4 : p % 4 = 3) :
    let n := (definingSetD2 p ℓ k (Fq := Fq) f).card
    (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
        Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightEnumerator =
      MvPolynomial.X 0 ^ n +
        ∑ i : Fin 6, (d2Case2Freq p ℓ k ε i) •
          (MvPolynomial.X 0 ^ (n - d2Case2Weight p ℓ k ε i) *
            MvPolynomial.X 1 ^ d2Case2Weight p ℓ k ε i) := by
  simpa only [Fintype.card_coe] using weightEnumerator_of_weightPolynomial _ Finset.univ _ _
    (weightPolynomial_definingSetD2_case2 hp2 hℓ hℓ2 hk hord hcard hf hfq hmod hp4)

/-- Theorem `Th2(2)`: $\mathcal{C}_{D'}$ is a 6-weight linear code for all valid $(p, \ell, k)$
with $\ell \equiv 1 \pmod p$ and $p \equiv 3 \pmod 4$. -/
theorem nonzeroWeightCount_definingSetD2_case2 {p ℓ k : ℕ} [Fact p.Prime] (hp2 : p ≠ 2)
    (hℓ : ℓ.Prime) (hℓ2 : ℓ ≠ 2) (hk : 0 < k)
    (hord : orderOf (p : ZMod (2 * ℓ ^ k)) = eTot ℓ k) {Fq : Type*} [Field Fq] [Fintype Fq]
    [DecidableEq Fq] [Algebra (ZMod p) Fq] (hcard : Fintype.card Fq = p ^ eTot ℓ k)
    {f fStar : Fq → ZMod p} {ε : ℤ} (hf : IsRF p f fStar ε) (hfq : IsQuadraticDual p fStar)
    (hmod : ℓ % p = 1) (hp4 : p % 4 = 3) :
    #{w ∈ Finset.Icc 1 (definingSetD2 p ℓ k (Fq := Fq) f).card |
        (tracePairCode p (definingSetD2 p ℓ k (Fq := Fq) f) :
          Set (↥(definingSetD2 p ℓ k (Fq := Fq) f) → ZMod p)).weightDistribution w ≠ 0} = 6 := by
  have hp : p.Prime := Fact.out
  have hε := ((isWeaklyRegularBent_def p f fStar ε).mp hf.isWeaklyRegularBent).1
  have hd := weightDistribution_definingSetD2_case2 hp2 hℓ hℓ2 hk hord hcard hf hfq hmod hp4
  have hfp := d2Case2Freq_pos hp hp2 hℓ hℓ2 hk hord hmod hε
  exact (card_nonzero_weights_of_distinct _ _ Finset.univ _ _ hd (fun i _ ↦ d2Case2Weight_pos
    hp hp2 hℓ hℓ2 hk hord hmod hε i) (fun i _ ↦ weight_le_of_dist _ _ hd hfp i) (fun i _ ↦ hfp i)
    (fun _ _ _ _ h ↦ weights_distinct_definingSetD2_case2 hp hp2 hℓ hℓ2 hk hord hmod hε h)).trans
    (by simp)

end WeightDistributions

end Papers.arxiv_2510_25578
