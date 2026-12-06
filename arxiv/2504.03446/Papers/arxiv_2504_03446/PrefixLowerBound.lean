module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Noah Lebowitz-Lockard, "On a theorem of
   Erdős and Loxton", arXiv:2504.03446v1, https://arxiv.org/abs/2504.03446v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_03446.PrefixBounds
public import Mathlib.Analysis.Asymptotics.Defs

import PaperLib.NumberTheory.ArithmeticFunction.OrderedFactorization
import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators

/-!
# Prefix-Ratio Lower Bound on `B_{> k}(x)` and Unit-Tail Erratum

Formalizes the lower-bound half of the prefix-ratio comparison (`main.tex:132-137`) in Noah
Lebowitz-Lockard, *On a theorem of Erdős and Loxton* (`arXiv:2504.03446v1`):
- `tailPrefixSumLower_sub_le_tailStrictPartitions`: the repaired inequality
  `tailPrefixSumLower k x - unitTailCorrection k x ≤ tailStrictPartitions k x` for `1 ≤ k`;
- `tailStrictPartitions_lt_tailPrefixSumLower_counterexample`: an explicit witness at `k = 1`,
  `x = 4` showing that the paper's literal `g(1) = 1` tail exceeds `B_{> 1}(4) = 0`;
- `unitTailCorrection_isLittleO` and `unitTailCorrection_div_rpow_tendsto`: showing
  `unitTailCorrection k =o[atTop] fun x ↦ x ^ ρ` for `1 ≤ k`.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2504_03446

/-- Repaired lower bound
`∑_{d_1,...,d_k > 1} G(x / (2 + S(d))) - unitTailCorrection k x ≤ B_{> k}(x)` for `k ≥ 1`. -/
theorem tailPrefixSumLower_sub_le_tailStrictPartitions {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    tailPrefixSumLower k x - unitTailCorrection k x ≤ tailStrictPartitions k x := by
  rw [tailPrefixSumLower_eq_sum_ratioBox hk, unitTailCorrection_eq_sum_ratioBox hk,
    tailStrictPartitions_def]
  let S := (ratioBox k ⌊x⌋₊).sigma fun d ↦
    (Finset.Icc 2 ⌊x / (2 + prefixProdSum d)⌋₊).sigma Nat.orderedFactorizations
  let T := ((Finset.Icc 1 ⌊x⌋₊).sigma Nat.strictDivisorChainPartitions).filter
    fun p ↦ k < p.2.parts.card
  let buildMap : (Σ d : RatioTuple k, Σ _ : ℕ, List ℕ) → Σ n : ℕ, Nat.Partition n :=
    fun ⟨d, _, l₂⟩ ↦
      let r := List.ofFn (fun i : Fin k ↦ (d i.rev).1) ++ l₂
      let s := prefixChainList r
      ⟨s.sum, if h2 : ∀ z ∈ s, 2 ≤ z then partitionOfPrefixChain s h2 else default⟩
  have hcard : #S ≤ #T := by
    refine Finset.card_le_card_of_injOn buildMap ?_ ?_
    · rintro ⟨d, M, l₂⟩ hq
      rcases Finset.mem_sigma.1 (Finset.mem_coe.1 hq) with ⟨hd_box, hM_sig⟩
      rcases Finset.mem_sigma.1 hM_sig with ⟨hM_icc, hl₂_mem⟩
      dsimp only at hd_box hM_icc hl₂_mem
      obtain ⟨hM2, hM_fl⟩ := Finset.mem_Icc.1 hM_icc
      have hM_ne0 : M ≠ 0 := by omega
      obtain ⟨hl₂_gt, hl₂_prod⟩ := (Nat.mem_orderedFactorizations hM_ne0).1 hl₂_mem
      have hl₂_ne : l₂ ≠ [] := fun h0 ↦ by rw [h0, List.prod_nil] at hl₂_prod; omega
      let r := List.ofFn (fun i : Fin k ↦ (d i.rev).1) ++ l₂
      have hr_ne : r ≠ [] := by simp [r, hl₂_ne]
      have hr_gt : ∀ z ∈ r, 1 < z := fun z hz ↦ by
        rcases List.mem_append.1 hz with hz₁ | hz₂
        · rw [List.mem_ofFn] at hz₁; rcases hz₁ with ⟨i, rfl⟩; exact (d i.rev).2
        · exact hl₂_gt z hz₂
      have hr_spec := prefixChainList_spec hr_ne hr_gt
      have hl₂_spec := prefixChainList_spec hl₂_ne hl₂_gt
      set s := prefixChainList r
      have hs_len : s.length = r.length := prefixChainList_length r
      have hr_len : r.length = k + l₂.length := by simp [r]
      have hl₂_len : 1 ≤ l₂.length := List.length_pos_of_ne_nil hl₂_ne
      have hs_sum : s.sum = prefixProdSumNat d * M + (prefixChainList l₂).sum := by
        rw [← hl₂_prod]
        exact (prefixChainList_append_sum _ l₂ hl₂_ne (fun z hz ↦ by
          rw [List.mem_ofFn] at hz; rcases hz with ⟨i, rfl⟩; exact (d i.rev).2) hl₂_gt).trans
          (by rw [revProdSum_ofFn_rev])
      have hs_sum_lt : s.sum < (2 + prefixProdSumNat d) * M := by
        have hlt2 : (prefixChainList l₂).sum < 2 * M := hl₂_prod ▸ hl₂_spec.2.2.2.1
        rw [hs_sum]
        nlinarith
      have hden_pos : 0 < 2 + prefixProdSum d := by linarith [prefixProdSum_nonneg d]
      have hx_nonneg : 0 ≤ x / (2 + prefixProdSum d) := by
        by_contra hneg; push Not at hneg
        have := Nat.floor_eq_zero.2 (by linarith : x / (2 + prefixProdSum d) < 1)
        omega
      have hM_real : (M : ℝ) ≤ x / (2 + prefixProdSum d) :=
        (Nat.cast_le.2 hM_fl).trans (Nat.floor_le hx_nonneg)
      have hs_sum_le_x : (s.sum : ℝ) ≤ x := by
        have h1 : (s.sum : ℝ) < (2 + prefixProdSum d) * (M : ℝ) := by
          rw [prefixProdSum_def]; exact_mod_cast hs_sum_lt
        have h2 : (2 + prefixProdSum d) * (M : ℝ) ≤ x :=
          (le_div_iff₀' hden_pos).1 hM_real
        linarith
      have hs_sum_pos : 1 ≤ s.sum := by
        have : 1 ≤ (prefixChainList l₂).sum := by
          calc
            1 ≤ M := by omega
            _ = prefixHeadOrZero (prefixChainList l₂) := (hl₂_prod ▸ hl₂_spec.1).symm
            _ ≤ (prefixChainList l₂).sum := prefixHeadOrZero_le_sum _
        omega
      dsimp only [buildMap]
      rw [dite_eq_left hr_spec.2.2.1]
      refine Finset.mem_filter.2 ⟨Finset.mem_sigma.2
        ⟨Finset.mem_Icc.2 ⟨hs_sum_pos, Nat.le_floor hs_sum_le_x⟩,
          Nat.mem_strictDivisorChainPartitions.2
            ⟨Nat.Partition.isDistinctDivisorChain_iff_exists_list.2
              ⟨s, (partitionOfPrefixChain_parts s hr_spec.2.2.1).symm, hr_spec.2.1⟩, ?_⟩⟩,
        ?_⟩
      · rw [partitionOfPrefixChain_parts]
        change ¬ 1 ∈ ((s : Multiset ℕ)); rw [Multiset.mem_coe]
        intro h1_mem; have := hr_spec.2.2.1 1 h1_mem; omega
      · rw [partitionOfPrefixChain_parts, Multiset.coe_card, prefixChainList_length]
        simp only [List.length_append, List.length_ofFn]
        omega
    · rintro ⟨d₁, M₁, l₂₁⟩ hq₁ ⟨d₂, M₂, l₂₂⟩ hq₂ heq
      rcases Finset.mem_sigma.1 (Finset.mem_coe.1 hq₁) with ⟨_, hM_sig₁⟩
      rcases Finset.mem_sigma.1 (Finset.mem_coe.1 hq₂) with ⟨_, hM_sig₂⟩
      rcases Finset.mem_sigma.1 hM_sig₁ with ⟨hM_icc₁, hl₂_mem₁⟩
      rcases Finset.mem_sigma.1 hM_sig₂ with ⟨hM_icc₂, hl₂_mem₂⟩
      dsimp only at hM_icc₁ hl₂_mem₁ hM_icc₂ hl₂_mem₂
      have hM₁2 : 2 ≤ M₁ := (Finset.mem_Icc.1 hM_icc₁).1
      have hM₂2 : 2 ≤ M₂ := (Finset.mem_Icc.1 hM_icc₂).1
      obtain ⟨hl₂₁_gt, hl₂₁_prod⟩ := (Nat.mem_orderedFactorizations (by omega)).1 hl₂_mem₁
      obtain ⟨hl₂₂_gt, hl₂₂_prod⟩ := (Nat.mem_orderedFactorizations (by omega)).1 hl₂_mem₂
      have hl₂₁_ne : l₂₁ ≠ [] := fun h0 ↦ by rw [h0, List.prod_nil] at hl₂₁_prod; omega
      have hl₂₂_ne : l₂₂ ≠ [] := fun h0 ↦ by rw [h0, List.prod_nil] at hl₂₂_prod; omega
      let r₁ := List.ofFn (fun i : Fin k ↦ (d₁ i.rev).1) ++ l₂₁
      let r₂ := List.ofFn (fun i : Fin k ↦ (d₂ i.rev).1) ++ l₂₂
      have hr₁_ne : r₁ ≠ [] := by simp [r₁, hl₂₁_ne]
      have hr₂_ne : r₂ ≠ [] := by simp [r₂, hl₂₂_ne]
      have hr₁_gt : ∀ z ∈ r₁, 1 < z := fun z hz ↦ by
        rcases List.mem_append.1 hz with hz₁ | hz₂
        · rw [List.mem_ofFn] at hz₁; rcases hz₁ with ⟨i, rfl⟩; exact (d₁ i.rev).2
        · exact hl₂₁_gt z hz₂
      have hr₂_gt : ∀ z ∈ r₂, 1 < z := fun z hz ↦ by
        rcases List.mem_append.1 hz with hz₁ | hz₂
        · rw [List.mem_ofFn] at hz₁; rcases hz₁ with ⟨i, rfl⟩; exact (d₂ i.rev).2
        · exact hl₂₂_gt z hz₂
      rcases prefixChainList_spec hr₁_ne hr₁_gt with ⟨_, hch₁, h2₁, _, hrat₁⟩
      rcases prefixChainList_spec hr₂_ne hr₂_gt with ⟨_, hch₂, h2₂, _, hrat₂⟩
      have hparts : (prefixChainList r₁ : Multiset ℕ) = (prefixChainList r₂ : Multiset ℕ) := by
        have := congrArg (fun p : Σ n : ℕ, Nat.Partition n ↦ p.2.parts) heq
        dsimp only [buildMap] at this
        rw [dite_eq_left h2₁, dite_eq_left h2₂,
          partitionOfPrefixChain_parts, partitionOfPrefixChain_parts] at this
        exact this
      have hs_eq : prefixChainList r₁ = prefixChainList r₂ := by
        have hd₁ : (prefixChainList r₁).Pairwise (· ≥ ·) := by
          rw [← List.isChain_iff_pairwise]; exact hch₁.imp fun _ _ h ↦ h.2.le
        have hd₂ : (prefixChainList r₂).Pairwise (· ≥ ·) := by
          rw [← List.isChain_iff_pairwise]; exact hch₂.imp fun _ _ h ↦ h.2.le
        exact (Multiset.coe_eq_coe.1 hparts).eq_of_pairwise' hd₁ hd₂
      have hr_eq : r₁ = r₂ := by rw [← hrat₁, hs_eq, hrat₂]
      have htake_eq : List.ofFn (fun i : Fin k ↦ (d₁ i.rev).1) =
          List.ofFn (fun i : Fin k ↦ (d₂ i.rev).1) := by
        have h := congrArg (List.take k) hr_eq
        have hlen₁ : (List.ofFn fun i : Fin k ↦ (d₁ i.rev).1).length = k := List.length_ofFn
        have hlen₂ : (List.ofFn fun i : Fin k ↦ (d₂ i.rev).1).length = k := List.length_ofFn
        simpa [r₁, r₂, List.take_append_of_le_length, hlen₁, hlen₂] using h
      have hd_eq : d₁ = d₂ := by
        ext i
        have hget := congrArg (fun l : List ℕ ↦ l[i.rev.1]?) htake_eq
        simp only [List.getElem?_ofFn, dite_eq_left i.rev.isLt, Option.some.injEq] at hget
        have hi : (d₁ i.rev.rev).1 = (d₂ i.rev.rev).1 := hget
        simpa [Fin.rev_rev] using hi
      have hl₂_eq : l₂₁ = l₂₂ := by
        have h := congrArg (List.drop k) hr_eq
        have hlen₁ : (List.ofFn fun i : Fin k ↦ (d₁ i.rev).1).length = k := List.length_ofFn
        have hlen₂ : (List.ofFn fun i : Fin k ↦ (d₂ i.rev).1).length = k := List.length_ofFn
        simpa [r₁, r₂, hlen₁, hlen₂] using h
      have hM_eq : M₁ = M₂ := by rw [← hl₂₁_prod, hl₂_eq, hl₂₂_prod]
      subst hd_eq hM_eq hl₂_eq
      rfl
  have hS_card :
      (#S : ℝ) =
        (∑ d ∈ ratioBox k ⌊x⌋₊, Real.kalmarSum (x / (2 + prefixProdSum d))) -
          ∑ d ∈ ratioBox k ⌊x⌋₊, if 2 + prefixProdSum d ≤ x then (1 : ℝ) else 0 := by
    dsimp only [S]
    rw [Finset.card_sigma, Nat.cast_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.card_sigma, Nat.cast_sum, Real.kalmarSum_def]
    simp_rw [ArithmeticFunction.orderedFactorization_apply]
    set N := ⌊x / (2 + prefixProdSum d)⌋₊
    have hden_pos : 0 < 2 + prefixProdSum d := by linarith [prefixProdSum_nonneg d]
    by_cases h1 : 1 ≤ N
    · have hN_le : 2 + prefixProdSum d ≤ x :=
        (one_le_div hden_pos).1 ((Nat.one_le_floor_iff _).1 h1)
      have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        simpa using (Finset.insert_Icc_add_one_left_eq_Icc h1).symm
      rw [ite_eq_left hN_le, hIcc, Finset.sum_insert (by simp), Nat.orderedFactorizations_one,
        Finset.card_singleton, Nat.cast_one]
      ring
    · have hN0 : N = 0 := by omega
      have hN_gt : ¬ 2 + prefixProdSum d ≤ x := fun hle ↦ by
        have := (Nat.one_le_floor_iff _).2 ((one_le_div hden_pos).2 hle)
        omega
      rw [ite_eq_right hN_gt, hN0]
      simp
  have hle : (#S : ℝ) ≤ (#T : ℝ) := by exact_mod_cast hcard
  linarith

/-- Explicit counterexample at `k = 1, x = 4` showing that the literal prefix sum
`∑_{d > 1} G(x / (2 + d))` without subtracting `unitTailCorrection` (`g(1) = 1`) strictly exceeds
`B_{> 1}(4)`: `B_{> 1}(4) = 0 < 1 ≤ tailPrefixSumLower 1 4`. -/
theorem tailStrictPartitions_lt_tailPrefixSumLower_counterexample :
    tailStrictPartitions 1 4 < tailPrefixSumLower 1 4 := by
  have hB0 : tailStrictPartitions 1 4 = 0 := by
    rw [tailStrictPartitions_def]
    have hemp :
        ((Finset.Icc 1 ⌊(4 : ℝ)⌋₊).sigma Nat.strictDivisorChainPartitions).filter
          (fun p ↦ 1 < p.2.parts.card) = ∅ := by
      ext ⟨n, p⟩
      simp only [Finset.mem_filter, Finset.mem_sigma, Finset.mem_Icc, Finset.notMem_empty,
        iff_false, not_and]
      rintro ⟨⟨hn1, hn4⟩, hp_mem⟩ hcard
      rw [show ⌊(4 : ℝ)⌋₊ = 4 from by norm_num] at hn4
      obtain ⟨hp_dist, hp1⟩ := Nat.mem_strictDivisorChainPartitions.1 hp_mem
      have hch_lt := Nat.Partition.isDistinctDivisorChain_iff_isChain_lt.1 hp_dist
      set s := p.parts.sort (· ≥ ·)
      have hs_len : s.length = p.parts.card := by simp [s]
      have hsort_sum : s.sum = n := by
        rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
      have h2 : ∀ z ∈ s, 2 ≤ z := fun z hz ↦ by
        have hz_mem : z ∈ p.parts := (Multiset.mem_sort _).1 hz
        have hpos := p.parts_pos hz_mem
        have hne1 : z ≠ 1 := fun h1 ↦ hp1 (h1 ▸ hz_mem)
        omega
      rcases s with _ | ⟨a, _ | ⟨b, tl⟩⟩
      · simp at hs_len; omega
      · simp at hs_len; omega
      · have hab := (List.isChain_cons_cons.1 hch_lt).1
        have hb2 : 2 ≤ b := h2 b (List.mem_cons.2 (Or.inr List.mem_cons_self))
        rcases hab.1 with ⟨q, hq⟩
        have hq2 : 2 ≤ q := by nlinarith [hab.2]
        have ha4 : 4 ≤ a := by nlinarith
        simp only [List.sum_cons] at hsort_sum
        omega
    rw [hemp]
    simp
  have h1_le : (1 : ℝ) ≤ tailPrefixSumLower 1 4 := by
    rw [tailPrefixSumLower_eq_sum_ratioBox le_rfl]
    let d₀ : RatioTuple 1 := fun _ ↦ ⟨2, by decide⟩
    have hd₀_mem : d₀ ∈ ratioBox 1 ⌊(4 : ℝ)⌋₊ := by
      rw [mem_ratioBox]
      intro i
      rw [show ⌊(4 : ℝ)⌋₊ = 4 from by norm_num]
      decide
    have hsum_d₀ : prefixProdSum d₀ = 2 := by
      simp [prefixProdSum_def, prefixProdSumNat_succ, prefixProdSumNat_zero, prefixProdNat_def, d₀]
    have hterm : (1 : ℝ) ≤ Real.kalmarSum (4 / (2 + prefixProdSum d₀)) := by
      rw [hsum_d₀, show (4 : ℝ) / (2 + 2) = ((1 : ℕ) : ℝ) by norm_num, Real.kalmarSum_natCast]
      simp
    exact hterm.trans (Finset.single_le_sum
      (f := fun d : RatioTuple 1 ↦ Real.kalmarSum (4 / (2 + prefixProdSum d)))
      (fun _ _ ↦ Real.kalmarSum_nonneg _) hd₀_mem)
  linarith

/-- The unit-tail correction `unitTailCorrection k x` from `g(1) = 1` is `o(x ^ ρ)` for `k ≥ 1`. -/
theorem unitTailCorrection_isLittleO {k : ℕ} (hk : 1 ≤ k) :
    unitTailCorrection k =o[atTop] fun x : ℝ ↦ x ^ Real.kalmarConstant := by
  have hbd :
      ∀ x : ℝ, unitTailCorrection k x ≤
        ∑ M ∈ Finset.Icc 1 ⌊x⌋₊, (M.divisors.card : ℝ) ^ k := by
    intro x
    rw [unitTailCorrection_eq_sum_ratioBox hk]
    let S := (ratioBox k ⌊x⌋₊).filter fun d ↦ 2 + prefixProdSum d ≤ x
    let T := (Finset.Icc 1 ⌊x⌋₊).sigma fun M ↦ Fintype.piFinset fun _ : Fin k ↦ M.divisors
    let toDiv : RatioTuple k → Σ _ : ℕ, Fin k → ℕ :=
      fun d ↦ ⟨prefixProdNat d, fun i ↦ (d i).1⟩
    have hcard : #S ≤ #T := by
      refine Finset.card_le_card_of_injOn toDiv ?_ ?_
      · intro d hd
        rcases Finset.mem_filter.1 (Finset.mem_coe.1 hd) with ⟨_, hsum_le⟩
        have hden : 2 + prefixProdSumNat d ≤ ⌊x⌋₊ := by
          have hreal : ((2 + prefixProdSumNat d : ℕ) : ℝ) ≤ x := by
            simpa [prefixProdSum_def] using hsum_le
          exact Nat.le_floor hreal
        have hM_pos : 1 ≤ prefixProdNat d := prefixProdNat_pos d
        have hM_ps : prefixProdNat d ≤ prefixProdSumNat d := prefixProdNat_le_prefixProdSumNat hk d
        have hM_le : prefixProdNat d ≤ ⌊x⌋₊ := by omega
        dsimp only [toDiv]
        refine Finset.mem_sigma.2 ⟨Finset.mem_Icc.2 ⟨hM_pos, hM_le⟩,
          Fintype.mem_piFinset.2 fun i ↦ Nat.mem_divisors.2 ⟨?_, (prefixProdNat_pos d).ne'⟩⟩
        rw [prefixProdNat_def]
        exact Finset.dvd_prod_of_mem _ (Finset.mem_univ i)
      · intro d₁ _ d₂ _ heq
        ext i
        exact congrFun (by simpa [toDiv] using congrArg Sigma.snd heq) i
    have hT_card : #T = ∑ M ∈ Finset.Icc 1 ⌊x⌋₊, M.divisors.card ^ k := by
      dsimp only [T]
      rw [Finset.card_sigma]
      refine Finset.sum_congr rfl fun M _ ↦ ?_
      rw [Fintype.card_piFinset_const]
    have hle : (#S : ℝ) ≤ (#T : ℝ) := by exact_mod_cast hcard
    have hS_eq :
        (∑ d ∈ ratioBox k ⌊x⌋₊, if 2 + prefixProdSum d ≤ x then (1 : ℝ) else 0) = (#S : ℝ) := by
      simp only [Finset.sum_boole, S]
    rw [hS_eq, hT_card, Nat.cast_sum] at *
    exact_mod_cast hle
  refine (Asymptotics.IsBigO.of_bound 1 (Filter.Eventually.of_forall fun x ↦ ?_)).trans_isLittleO
    (sum_Icc_card_divisors_pow_isLittleO k)
  rw [one_mul, Real.norm_of_nonneg (unitTailCorrection_nonneg hk x),
    Real.norm_of_nonneg (Finset.sum_nonneg fun _ _ ↦ by positivity)]
  exact hbd x

/-- Ratio limit `unitTailCorrection k x / x ^ ρ → 0` as `x → ∞` (`k ≥ 1`). -/
theorem unitTailCorrection_div_rpow_tendsto {k : ℕ} (hk : 1 ≤ k) :
    Tendsto (fun x : ℝ ↦ unitTailCorrection k x / x ^ Real.kalmarConstant) atTop (𝓝 0) :=
  (unitTailCorrection_isLittleO hk).tendsto_div_nhds_zero

end Papers.arxiv_2504_03446
