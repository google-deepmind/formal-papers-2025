module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuchen Ding, Honghu Liu, Zi Wang, "Note on
   a theorem of Birch--Erdős and m-ary partitions", arXiv:2503.11676v3,
   https://arxiv.org/abs/2503.11676. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_11676.Parity

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# Odd-Value Growth and Infinite Parity Alternation for $f_{2,q}(n)$

This module formalizes the second half of Section 4 of Ding, Liu, and Wang, *Note on a theorem of
Birch--Erdős and $m$-ary partitions* (`arXiv:2503.11676v3`):

* Multiplicative block growth of odd values of $g(n)$ across intervals $(q^i, q^{i+1}]$: each odd
  value $g(n)$ produces at least $(q - 1)/2$ odd values in $((n - 1)q, nq]$.
* Power-law lower bound `theorem3_odd_lower_bound`: for odd $q \ge 5$,
  $\#\{1 \le n \le x : 2 \nmid f_{2,q}(n)\} \gg_q x^{\log((q - 1)/2) / \log q}$.
* Infinitude of odd values for $q = 3$ (`theorem3_odd_infinitely_often`) and the combined
  consequence `theorem3_even_and_odd_infinitely_often` that $f_{2,q}(n)$ takes both even and odd
  values infinitely often for every odd $q > 2$.

## Main declarations

* `Papers.«arxiv-2503.11676».theorem3_odd_lower_bound`
* `Papers.«arxiv-2503.11676».theorem3_odd_infinitely_often`
* `Papers.«arxiv-2503.11676».theorem3_even_and_odd_infinitely_often`

## Source correspondence

* `\label{thm3}` (odd power-law bound for $q \ge 5$ and infinitude of odd values for $q = 3$):
  `theorem3_odd_lower_bound`, `theorem3_odd_infinitely_often`.
* Section 1 parity consequence immediately following `\label{thm3}`:
  `theorem3_even_and_odd_infinitely_often`.
-/

public section

namespace Papers.arxiv_2503_11676

/-! ### 1. Block Growth of Odd Values of $g(n)$ -/

private lemma odd_gSeq_Ioc_base {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) :
    (q - 1) / 2 ≤ ((Finset.Ioc 1 q).filter (fun n ↦ ¬ 2 ∣ gSeq q n)).card := by
  have hsub : (Finset.range ((q - 1) / 2)).image (fun r ↦ 2 * r + 3) ⊆
      (Finset.Ioc 1 q).filter (fun n ↦ ¬ 2 ∣ gSeq q n) := by
    intro n hn
    rcases Finset.mem_image.mp hn with ⟨r, hr, rfl⟩
    rw [Finset.mem_range] at hr
    have hq_even : 2 ∣ q - 1 := by
      rcases hq_odd with ⟨k, hk⟩
      exact ⟨k, by omega⟩
    have hle : 2 * r + 3 ≤ q := by
      have : 2 * ((q - 1) / 2) = q - 1 := Nat.mul_div_cancel' hq_even
      omega
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨by omega, hle⟩, ?_⟩
    rw [gSeq_eq_self_of_le hq hq_odd hle]
    omega
  have hinj : Function.Injective (fun r : ℕ ↦ 2 * r + 3) := by
    intro a b hab
    dsimp only at hab
    omega
  calc (q - 1) / 2 = (Finset.range ((q - 1) / 2)).card := (Finset.card_range _).symm
    _ = ((Finset.range ((q - 1) / 2)).image (fun r ↦ 2 * r + 3)).card :=
      (Finset.card_image_of_injective _ hinj).symm
    _ ≤ ((Finset.Ioc 1 q).filter (fun n ↦ ¬ 2 ∣ gSeq q n)).card := Finset.card_le_card hsub

private lemma odd_gSeq_Ioc_step {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) (i : ℕ) :
    ((q - 1) / 2) * ((Finset.Ioc (q ^ i) (q ^ (i + 1))).filter (fun n ↦ ¬ 2 ∣ gSeq q n)).card ≤
      ((Finset.Ioc (q ^ (i + 1)) (q ^ (i + 2))).filter (fun n ↦ ¬ 2 ∣ gSeq q n)).card := by
  classical
  let A := (Finset.Ioc (q ^ i) (q ^ (i + 1))).filter (fun n ↦ ¬ 2 ∣ gSeq q n)
  let B := A ×ˢ Finset.range ((q - 1) / 2)
  have hex : ∀ nr ∈ B, ∃ k ∈ ({(nr.1 - 1) * q + 1 + 2 * nr.2, (nr.1 - 1) * q + 2 + 2 * nr.2} :
      Finset ℕ), ¬ 2 ∣ gSeq q k := by
    intro ⟨n, r⟩ hnr
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hnr
    have hq_even : 2 ∣ q - 1 := by
      rcases hq_odd with ⟨m, hm⟩
      exact ⟨m, by omega⟩
    have h2r : 2 * r + 2 ≤ q - 1 := by
      have : 2 * ((q - 1) / 2) = q - 1 := Nat.mul_div_cancel' hq_even
      omega
    have hrec : gSeq q ((n - 1) * q + 2 + 2 * r) =
        gSeq q ((n - 1) * q + 1 + 2 * r) + gSeq q n := by
      have hn1 : 1 ≤ n := by
        have : 1 ≤ q ^ i := Nat.one_le_pow i q (by omega)
        omega
      have hdiv : ((n - 1) * q + 1 + 2 * r) / q = n - 1 := by
        rw [add_assoc, show (n - 1) * q = q * (n - 1) by ring, Nat.mul_add_div (by omega),
          Nat.div_eq_of_lt (by omega), add_zero]
      have h := gSeq_succ hq hq_odd ((n - 1) * q + 1 + 2 * r)
      rw [hdiv, Nat.sub_add_cancel hn1] at h
      calc gSeq q ((n - 1) * q + 2 + 2 * r)
          = gSeq q (((n - 1) * q + 1 + 2 * r) + 1) := by ring_nf
        _ = gSeq q ((n - 1) * q + 1 + 2 * r) + gSeq q n := h
    have hodd_n : ¬ 2 ∣ gSeq q n := hnr.1.2
    by_cases h1 : 2 ∣ gSeq q ((n - 1) * q + 1 + 2 * r)
    · refine ⟨(n - 1) * q + 2 + 2 * r, by simp, ?_⟩
      rw [hrec]
      omega
    · exact ⟨(n - 1) * q + 1 + 2 * r, by simp, h1⟩
  choose pick hpick_mem hpick_odd using fun nr : {nr // nr ∈ B} ↦ hex nr.1 nr.2
  have hmem_range : ∀ nr : {nr // nr ∈ B},
      pick nr ∈ Finset.Ioc ((nr.1.1 - 1) * q) (nr.1.1 * q) ∧
        (pick nr - (nr.1.1 - 1) * q - 1) / 2 = nr.1.2 := by
    rintro ⟨⟨n, r⟩, hnr⟩
    have hnr' := hnr
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hnr'
    have hq_even : 2 ∣ q - 1 := by
      rcases hq_odd with ⟨m, hm⟩
      exact ⟨m, by omega⟩
    have h2r : 2 * r + 2 ≤ q - 1 := by
      have : 2 * ((q - 1) / 2) = q - 1 := Nat.mul_div_cancel' hq_even
      omega
    have hn1 : 1 ≤ n := by
      have : 1 ≤ q ^ i := Nat.one_le_pow i q (by omega)
      omega
    have hnq : (n - 1) * q + q = n * q := by
      rw [Nat.sub_mul, one_mul, Nat.sub_add_cancel (by nlinarith)]
    have hm := hpick_mem ⟨(n, r), hnr⟩
    dsimp only at hm ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h <;> rw [h]
    · exact ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
    · exact ⟨Finset.mem_Ioc.mpr ⟨by omega, by omega⟩, by omega⟩
  have hinj : Function.Injective pick := by
    rintro ⟨⟨n₁, r₁⟩, h₁⟩ ⟨⟨n₂, r₂⟩, h₂⟩ hEq
    have hr1 := hmem_range ⟨(n₁, r₁), h₁⟩
    have hr2 := hmem_range ⟨(n₂, r₂), h₂⟩
    rw [hEq] at hr1
    have h1 := Finset.mem_Ioc.mp hr1.1
    have h2 := Finset.mem_Ioc.mp hr2.1
    dsimp only at h1 h2 hr1 hr2
    have hn : n₁ = n₂ := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : n₁ * q ≤ (n₂ - 1) * q := Nat.mul_le_mul_right q (by omega)
        omega
      · have : n₂ * q ≤ (n₁ - 1) * q := Nat.mul_le_mul_right q (by omega)
        omega
    subst hn
    exact Subtype.ext (Prod.ext rfl (hr1.2.symm.trans hr2.2))
  have hsub : Finset.univ.image pick ⊆
      (Finset.Ioc (q ^ (i + 1)) (q ^ (i + 2))).filter (fun n ↦ ¬ 2 ∣ gSeq q n) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨⟨⟨n, r⟩, hnr⟩, _, rfl⟩
    have hnr' := hnr
    rw [Finset.mem_product, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_range] at hnr'
    have hr := Finset.mem_Ioc.mp (hmem_range ⟨(n, r), hnr⟩).1
    dsimp only at hr
    rw [Finset.mem_filter, Finset.mem_Ioc]
    refine ⟨⟨?_, ?_⟩, hpick_odd ⟨(n, r), hnr⟩⟩
    · have hle : q ^ (i + 1) ≤ (n - 1) * q := by
        rw [pow_succ]
        exact Nat.mul_le_mul_right q (by omega)
      omega
    · have hle : n * q ≤ q ^ (i + 2) := by
        rw [show i + 2 = (i + 1) + 1 by ring, pow_succ]
        exact Nat.mul_le_mul_right q hnr'.1.1.2
      omega
  have hBcard : B.card = ((q - 1) / 2) * A.card := by
    rw [Finset.card_product, Finset.card_range, mul_comm]
  calc
    ((q - 1) / 2) * A.card = B.card := hBcard.symm
    _ = Fintype.card {nr // nr ∈ B} := (Fintype.card_coe B).symm
    _ = (Finset.univ.image pick).card := by
      rw [Finset.card_image_of_injective _ hinj, Finset.card_univ]
    _ ≤ ((Finset.Ioc (q ^ (i + 1)) (q ^ (i + 2))).filter (fun n ↦ ¬ 2 ∣ gSeq q n)).card :=
      Finset.card_le_card hsub

private lemma odd_gSeq_Ioc_pow_ge {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) (i : ℕ) :
    ((q - 1) / 2) ^ (i + 1) ≤
      ((Finset.Ioc (q ^ i) (q ^ (i + 1))).filter (fun n ↦ ¬ 2 ∣ gSeq q n)).card := by
  induction i with
  | zero => simpa using odd_gSeq_Ioc_base hq hq_odd
  | succ i ih =>
    calc ((q - 1) / 2) ^ (i + 2) = ((q - 1) / 2) * ((q - 1) / 2) ^ (i + 1) := by ring
      _ ≤ ((q - 1) / 2) *
            ((Finset.Ioc (q ^ i) (q ^ (i + 1))).filter (fun n ↦ ¬ 2 ∣ gSeq q n)).card :=
          Nat.mul_le_mul_left _ ih
      _ ≤ ((Finset.Ioc (q ^ (i + 1)) (q ^ (i + 2))).filter (fun n ↦ ¬ 2 ∣ gSeq q n)).card :=
          odd_gSeq_Ioc_step hq hq_odd i

private lemma card_odd_f_ge_q_mul_card_odd_g {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) (N : ℕ) :
    q * (((Finset.Icc 1 (N / q)).filter (fun n ↦ ¬ 2 ∣ gSeq q n)).card - 1) ≤
      ((Finset.Icc 1 N).filter (fun k ↦ ¬ 2 ∣ expRepCount 2 q k)).card := by
  classical
  let G := (Finset.Icc 2 (N / q)).filter (fun n ↦ ¬ 2 ∣ gSeq q n)
  have hGcard : ((Finset.Icc 1 (N / q)).filter (fun n ↦ ¬ 2 ∣ gSeq q n)).card - 1 ≤ G.card := by
    have hsub : (Finset.Icc 1 (N / q)).filter (fun n ↦ ¬ 2 ∣ gSeq q n) ⊆ insert 1 G := by
      intro n hn
      rw [Finset.mem_filter, Finset.mem_Icc] at hn
      rcases eq_or_ne n 1 with rfl | hn1
      · exact Finset.mem_insert_self _ _
      · exact Finset.mem_insert_of_mem
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hn.1.2⟩, hn.2⟩)
    have h1 := Finset.card_le_card hsub
    have h2 : (insert 1 G).card ≤ G.card + 1 := Finset.card_insert_le 1 G
    omega
  let B : Finset (ℕ × ℕ) := G ×ˢ Finset.Icc 1 q
  have hinj : Set.InjOn (fun nr : ℕ × ℕ ↦ q * nr.1 - nr.2) B := by
    rintro ⟨n₁, r₁⟩ h₁ ⟨n₂, r₂⟩ h₂ hEq
    have h₁' := Finset.mem_product.mp h₁
    have h₂' := Finset.mem_product.mp h₂
    have hn1_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp h₁'.1).1
    have hn2_mem := Finset.mem_Icc.mp (Finset.mem_filter.mp h₂'.1).1
    have hr1_mem := Finset.mem_Icc.mp h₁'.2
    have hr2_mem := Finset.mem_Icc.mp h₂'.2
    have hle1 : r₁ ≤ q * n₁ := by nlinarith [hn1_mem.1, hr1_mem.2]
    have hle2 : r₂ ≤ q * n₂ := by nlinarith [hn2_mem.1, hr2_mem.2]
    have hn : n₁ = n₂ := by
      have h1 : q * (n₁ - 1) ≤ q * n₁ - r₁ := by rw [Nat.mul_sub_left_distrib, mul_one]; omega
      have h2 : q * (n₂ - 1) ≤ q * n₂ - r₂ := by rw [Nat.mul_sub_left_distrib, mul_one]; omega
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have : q * n₁ ≤ q * (n₂ - 1) := Nat.mul_le_mul_left q (by omega)
        have heq_val : q * n₁ - r₁ = q * n₂ - r₂ := hEq
        omega
      · have : q * n₂ ≤ q * (n₁ - 1) := Nat.mul_le_mul_left q (by omega)
        have heq_val : q * n₁ - r₁ = q * n₂ - r₂ := hEq
        omega
    subst hn
    have heq_val : q * n₁ - r₁ = q * n₁ - r₂ := hEq
    exact Prod.ext rfl (by omega)
  have himg_sub : B.image (fun nr : ℕ × ℕ ↦ q * nr.1 - nr.2) ⊆
      (Finset.Icc 1 N).filter (fun k ↦ ¬ 2 ∣ expRepCount 2 q k) := by
    intro k hk
    rcases Finset.mem_image.mp hk with ⟨⟨n, r⟩, hnr, rfl⟩
    have hnr' := Finset.mem_product.mp hnr
    have hnf := Finset.mem_filter.mp hnr'.1
    have hnI := Finset.mem_Icc.mp hnf.1
    have hrI := Finset.mem_Icc.mp hnr'.2
    have hk_ge : 1 ≤ q * n - r := by
      have : q * 1 ≤ q * (n - 1) := Nat.mul_le_mul_left q (by omega)
      have : q * (n - 1) ≤ q * n - r := by rw [Nat.mul_sub_left_distrib, mul_one]; omega
      omega
    have hk_le : q * n - r ≤ N := by
      have : q * n ≤ q * (N / q) := Nat.mul_le_mul_left q hnI.2
      have : q * (N / q) ≤ N := Nat.mul_div_le N q
      omega
    rw [Finset.mem_filter, Finset.mem_Icc]
    refine ⟨⟨hk_ge, hk_le⟩, ?_⟩
    rw [expRepCount_mul_sub_eq_gSeq hq hq_odd (by omega) hrI.1 hrI.2]
    exact hnf.2
  have hBcard : B.card = q * G.card := by
    rw [Finset.card_product, Nat.card_Icc, show q + 1 - 1 = q by omega]
    ring
  calc
    q * (((Finset.Icc 1 (N / q)).filter (fun n ↦ ¬ 2 ∣ gSeq q n)).card - 1)
      ≤ q * G.card := Nat.mul_le_mul_left q hGcard
    _ = B.card := hBcard.symm
    _ = (B.image (fun nr : ℕ × ℕ ↦ q * nr.1 - nr.2)).card :=
      (Finset.card_image_of_injOn hinj).symm
    _ ≤ ((Finset.Icc 1 N).filter (fun k ↦ ¬ 2 ∣ expRepCount 2 q k)).card :=
      Finset.card_le_card himg_sub

/-! ### 2. Odd-Value Lower Bounds and Infinite Parity Alternation -/

/-- For any odd integer $q \ge 5$, the number of $1 \le n \le x$ at which $f_{2,q}(n)$ is odd
satisfies
$$\#\{1 \le n \le x : 2 \nmid f_{2,q}(n)\} \gg_q x^{\frac{\log((q - 1)/2)}{\log q}}.$$ -/
theorem theorem3_odd_lower_bound {q : ℕ} (hq : 5 ≤ q) (hq_odd : Odd q) :
    ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ x : ℝ, X₀ ≤ x →
      C * x ^ (Real.log (((q : ℝ) - 1) / 2) / Real.log (q : ℝ)) ≤
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ 2 ∣ expRepCount 2 q n)).card : ℝ) := by
  have hq2 : 2 < q := by omega
  have hqR1 : (1 : ℝ) < q := by exact_mod_cast (by omega : 1 < q)
  have hlogq : 0 < Real.log (q : ℝ) := Real.log_pos hqR1
  let d : ℕ := (q - 1) / 2
  have hd2 : 2 ≤ d := by omega
  have hdR : (d : ℝ) = ((q : ℝ) - 1) / 2 := by
    have hq_even : 2 ∣ q - 1 := by rcases hq_odd with ⟨m, hm⟩; exact ⟨m, by omega⟩
    have hq1 : 1 ≤ q := by omega
    have h1 : (2 : ℕ) * d = q - 1 := Nat.mul_div_cancel' hq_even
    have h2 : (2 : ℝ) * (d : ℝ) = (q : ℝ) - 1 := by
      have : ((2 * d : ℕ) : ℝ) = ((q - 1 : ℕ) : ℝ) := by exact_mod_cast h1
      rwa [Nat.cast_mul, Nat.cast_ofNat, Nat.cast_sub hq1, Nat.cast_one] at this
    linarith
  let C : ℝ := (q : ℝ) / ((d : ℝ) ^ 3)
  have hC : 0 < C := by positivity
  refine ⟨C, hC, (q : ℝ) ^ 3, fun x hx ↦ ?_⟩
  have hx_pos : 0 < x := by
    have : (0 : ℝ) < (q : ℝ) ^ 3 := by positivity
    linarith
  have hxN : q ^ 3 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hex_k : ∃ k : ℕ, 2 ≤ k ∧ q ^ (k + 1) ≤ ⌊x⌋₊ ∧ ⌊x⌋₊ < q ^ (k + 2) := by
    let S := (Finset.range (⌊x⌋₊ + 1)).filter (fun m ↦ q ^ m ≤ ⌊x⌋₊)
    have h3mem : 3 ∈ S := by
      rw [Finset.mem_filter, Finset.mem_range]
      have hlt : 3 < q ^ 3 := by
        have h3 : 3 < 5 ^ 3 := by decide
        have h5 : 5 ^ 3 ≤ q ^ 3 := Nat.pow_le_pow_left hq 3
        omega
      exact ⟨by omega, hxN⟩
    have hSne : S.Nonempty := ⟨3, h3mem⟩
    let M := S.max' hSne
    have hMmem := S.max'_mem hSne
    rw [Finset.mem_filter, Finset.mem_range] at hMmem
    have h3le : 3 ≤ M := Finset.le_max' S 3 h3mem
    refine ⟨M - 1, by omega, ?_, ?_⟩
    · rw [Nat.sub_add_cancel (by omega)]
      exact hMmem.2
    · rw [show M - 1 + 2 = M + 1 by omega]
      by_contra hle
      push Not at hle
      have hlt : M + 1 < ⌊x⌋₊ + 1 := by
        have : M + 1 < q ^ (M + 1) := Nat.lt_pow_self (by omega)
        omega
      have hmem1 : M + 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hlt, hle⟩
      have hle_M := Finset.le_max' S (M + 1) hmem1
      omega
  obtain ⟨k, hk2, hpow_le, hpow_gt⟩ := hex_k
  have hdiv_ge : q ^ k ≤ ⌊x⌋₊ / q := by
    rw [Nat.le_div_iff_mul_le (by omega), ← pow_succ]
    exact hpow_le
  have hdisj : (Finset.Ioc (q ^ (k - 1)) (q ^ k)).filter (fun n ↦ ¬ 2 ∣ gSeq q n) ⊆
      (Finset.Icc 1 (⌊x⌋₊ / q)).filter (fun n ↦ ¬ 2 ∣ gSeq q n) := by
    intro n hn
    rw [Finset.mem_filter, Finset.mem_Ioc] at hn
    rw [Finset.mem_filter, Finset.mem_Icc]
    have h1 : 1 ≤ q ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    exact ⟨⟨by omega, hn.1.2.trans hdiv_ge⟩, hn.2⟩
  have hcard_g : d ^ k ≤ ((Finset.Icc 1 (⌊x⌋₊ / q)).filter (fun n ↦ ¬ 2 ∣ gSeq q n)).card := by
    have h1 := odd_gSeq_Ioc_pow_ge hq2 hq_odd (k - 1)
    rw [Nat.sub_add_cancel (by omega)] at h1
    exact h1.trans (Finset.card_le_card hdisj)
  have hsub_ge : d ^ (k - 1) ≤ d ^ k - 1 := by
    have hmul : d ^ (k - 1) * 2 ≤ d ^ (k - 1) * d := Nat.mul_le_mul_left _ hd2
    rw [← pow_succ, Nat.sub_add_cancel (by omega)] at hmul
    have h1 : 1 ≤ d ^ (k - 1) := Nat.one_le_pow _ _ (by omega)
    omega
  have hcard_f' : q * d ^ (k - 1) ≤
      ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ 2 ∣ expRepCount 2 q n)).card := by
    have h1 := card_odd_f_ge_q_mul_card_odd_g hq2 hq_odd ⌊x⌋₊
    exact le_trans (Nat.mul_le_mul_left q (hsub_ge.trans (Nat.sub_le_sub_right hcard_g 1))) h1
  have hx_lt_pow : x < (q : ℝ) ^ (k + 2) := by
    have hfloor : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
    have hpowR : (⌊x⌋₊ : ℝ) + 1 ≤ ((q ^ (k + 2) : ℕ) : ℝ) := by exact_mod_cast hpow_gt
    push_cast at hpowR
    linarith
  have hpow_rpow : x ^ (Real.log (d : ℝ) / Real.log (q : ℝ)) ≤ (d : ℝ) ^ (k + 2) := by
    have hd0 : (0 : ℝ) < d := by exact_mod_cast (by omega : 0 < d)
    have hlog_le : Real.log x ≤ (k + 2 : ℝ) * Real.log (q : ℝ) := by
      have h1 : Real.log x ≤ Real.log ((q : ℝ) ^ (k + 2)) :=
        Real.log_le_log hx_pos hx_lt_pow.le
      simpa [Real.log_pow] using h1
    have hdiv_le : Real.log x / Real.log (q : ℝ) ≤ (k + 2 : ℝ) :=
      (div_le_iff₀ hlogq).mpr hlog_le
    rw [Real.rpow_def_of_pos hx_pos]
    have hmul_le : Real.log (d : ℝ) * (Real.log x / Real.log (q : ℝ)) ≤
        ((k + 2 : ℕ) : ℝ) * Real.log (d : ℝ) := by
      have hlogd : 0 ≤ Real.log (d : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ d))
      push_cast
      nlinarith
    have hexp := Real.exp_le_exp.mpr hmul_le
    rw [← Real.log_pow (d : ℝ) (k + 2)] at hexp
    have heq1 : Real.log x * (Real.log (d : ℝ) / Real.log (q : ℝ)) =
        Real.log (d : ℝ) * (Real.log x / Real.log (q : ℝ)) := by ring
    have heq2 : Real.exp (Real.log ((d : ℝ) ^ (k + 2))) = (d : ℝ) ^ (k + 2) :=
      Real.exp_log (pow_pos hd0 _)
    rw [heq1]
    exact hexp.trans_eq heq2
  rw [← hdR]
  have hC_eq : C * (d : ℝ) ^ (k + 2) = (q : ℝ) * (d : ℝ) ^ (k - 1) := by
    have hk_eq : (d : ℝ) ^ (k + 2) = (d : ℝ) ^ (k - 1) * (d : ℝ) ^ 3 := by
      rw [← pow_add]
      congr 1
      omega
    have hd0 : (d : ℝ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    rw [hk_eq]
    dsimp [C]
    field_simp
  have hcast_f : (q : ℝ) * (d : ℝ) ^ (k - 1) ≤
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ 2 ∣ expRepCount 2 q n)).card : ℝ) := by
    exact_mod_cast hcard_f'
  calc C * x ^ (Real.log (d : ℝ) / Real.log (q : ℝ))
      ≤ C * (d : ℝ) ^ (k + 2) := mul_le_mul_of_nonneg_left hpow_rpow hC.le
    _ = (q : ℝ) * (d : ℝ) ^ (k - 1) := hC_eq
    _ ≤ (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ 2 ∣ expRepCount 2 q n)).card : ℝ) := hcast_f

/-- $f_{2,3}(n)$ takes odd values infinitely often. -/
theorem theorem3_odd_infinitely_often :
    {n : ℕ | ¬ 2 ∣ expRepCount 2 3 n}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro N
  have h3 : 2 < 3 := by decide
  have h3_odd : Odd 3 := by decide
  have hpow := odd_gSeq_Ioc_pow_ge h3 h3_odd (N + 1)
  have hpos :
      0 < ((Finset.Ioc (3 ^ (N + 1)) (3 ^ (N + 2))).filter (fun m ↦ ¬ 2 ∣ gSeq 3 m)).card := by
    have hbase : (3 - 1) / 2 = 1 := by decide
    rw [hbase, one_pow] at hpow
    exact Nat.lt_of_lt_of_le Nat.zero_lt_one hpow
  obtain ⟨m, hm⟩ := Finset.card_pos.mp hpos
  rw [Finset.mem_filter, Finset.mem_Ioc] at hm
  have hm1 : 1 ≤ m := by
    have : 1 ≤ 3 ^ (N + 1) := Nat.one_le_pow _ _ (by decide)
    omega
  refine ⟨3 * m - 1, ?_, ?_⟩
  · change ¬ 2 ∣ expRepCount 2 3 (3 * m - 1)
    rw [← gSeq_of_pos hm1]
    exact hm.2
  · have hlt : N + 1 < 3 ^ (N + 1) := Nat.lt_pow_self (by decide)
    have hlt_m : N + 1 < m := lt_of_lt_of_le hlt hm.1.1.le
    omega

/-- For every odd integer $q > 2$, $f_{2,q}(n)$ takes both even and odd values infinitely
often. -/
theorem theorem3_even_and_odd_infinitely_often {q : ℕ} (hq : 2 < q) (hq_odd : Odd q) :
    {n : ℕ | 2 ∣ expRepCount 2 q n}.Infinite ∧
      {n : ℕ | ¬ 2 ∣ expRepCount 2 q n}.Infinite := by
  constructor
  · by_contra hnot
    have hfin : {n : ℕ | 2 ∣ expRepCount 2 q n}.Finite := Set.not_infinite.mp hnot
    let S : Finset ℕ := hfin.toFinset
    have hlim0 : Filter.Tendsto
        (fun x : ℝ ↦
          (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 2 ∣ expRepCount 2 q n)).card : ℝ) / x)
        Filter.atTop (nhds 0) := by
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (g := fun _ ↦ 0) (h := fun x : ℝ ↦ (S.card : ℝ) / x)
        tendsto_const_nhds ?_ ?_ ?_
      · have heq : (fun x : ℝ ↦ (S.card : ℝ) / x) = fun x : ℝ ↦ (S.card : ℝ) * x⁻¹ := by
          ext x; ring
        rw [heq]
        simpa using (tendsto_const_nhds (x := (S.card : ℝ))).mul tendsto_inv_atTop_zero
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        exact div_nonneg (Nat.cast_nonneg _) (by linarith)
      · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
        have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 2 ∣ expRepCount 2 q n) ⊆ S := by
          intro n hn
          exact hfin.mem_toFinset.mpr (Finset.mem_filter.mp hn).2
        have hcard : ((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ 2 ∣ expRepCount 2 q n)).card ≤
            S.card := Finset.card_le_card hsub
        exact div_le_div_of_nonneg_right (by exact_mod_cast hcard) (by linarith)
    have hliminf := theorem3_even_liminf hq hq_odd
    rw [hlim0.liminf_eq] at hliminf
    have hq_ge3 : (3 : ℝ) ≤ q := by exact_mod_cast (by omega : 3 ≤ q)
    have hq_ne : (q : ℝ) ≠ 0 := by linarith
    have hpos : 0 < 1 / (2 * (q : ℝ)) - 1 / (2 * (q : ℝ) ^ 2) := by
      have heq : 1 / (2 * (q : ℝ)) - 1 / (2 * (q : ℝ) ^ 2) =
          ((q : ℝ) - 1) / (2 * (q : ℝ) ^ 2) := by field_simp [hq_ne]
      rw [heq]
      exact div_pos (by linarith) (by positivity)
    linarith
  · have hq3_or_5 : q = 3 ∨ 5 ≤ q := by
      rcases hq_odd with ⟨m, rfl⟩
      omega
    rcases hq3_or_5 with rfl | hq5
    · exact theorem3_odd_infinitely_often
    · by_contra hnot
      have hfin : {n : ℕ | ¬ 2 ∣ expRepCount 2 q n}.Finite := Set.not_infinite.mp hnot
      let S : Finset ℕ := hfin.toFinset
      obtain ⟨C, hC, X₀, hX₀⟩ := theorem3_odd_lower_bound hq5 hq_odd
      let α : ℝ := Real.log (((q : ℝ) - 1) / 2) / Real.log (q : ℝ)
      have hα_pos : 0 < α := by
        have hq5R : (5 : ℝ) ≤ q := by exact_mod_cast hq5
        exact div_pos (Real.log_pos (by linarith)) (Real.log_pos (by linarith))
      let M : ℝ := max 1 (((S.card : ℝ) + 1) / C)
      have hM1 : 1 ≤ M := le_max_left _ _
      let x : ℝ := max X₀ (M ^ (1 / α))
      have hx_ge_X₀ : X₀ ≤ x := le_max_left _ _
      have hx_ge_pow : M ^ (1 / α) ≤ x := le_max_right _ _
      have hM_pos : 0 < M := by linarith
      have hx_rpow : M ≤ x ^ α := by
        have h1 : (M ^ (1 / α)) ^ α ≤ x ^ α :=
          Real.rpow_le_rpow (by positivity) hx_ge_pow hα_pos.le
        rwa [← Real.rpow_mul hM_pos.le, one_div_mul_cancel hα_pos.ne', Real.rpow_one] at h1
      have hgt : (S.card : ℝ) < C * x ^ α := by
        have hMC : ((S.card : ℝ) + 1) / C ≤ M := le_max_right _ _
        have h1 : (S.card : ℝ) + 1 ≤ C * M := (div_le_iff₀' hC).mp hMC
        have h2 : C * M ≤ C * x ^ α := mul_le_mul_of_nonneg_left hx_rpow hC.le
        linarith
      have hle_card := hX₀ x hx_ge_X₀
      have hsub : (Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ 2 ∣ expRepCount 2 q n) ⊆ S := by
        intro n hn
        exact hfin.mem_toFinset.mpr (Finset.mem_filter.mp hn).2
      have hcard : (((Finset.Icc 1 ⌊x⌋₊).filter (fun n ↦ ¬ 2 ∣ expRepCount 2 q n)).card : ℝ) ≤
          S.card := by exact_mod_cast Finset.card_le_card hsub
      linarith

end Papers.arxiv_2503_11676
