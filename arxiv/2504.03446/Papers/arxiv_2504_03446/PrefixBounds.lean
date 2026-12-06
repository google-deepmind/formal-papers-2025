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

public import PaperLib.NumberTheory.ArithmeticFunction.DivisorPartition.Basic
public import PaperLib.NumberTheory.ArithmeticFunction.Kalmar.Asymptotics
public import Papers.arxiv_2504_03446.PrefixTruncation
public import Mathlib.Topology.Algebra.InfiniteSum.Defs

import PaperLib.NumberTheory.ArithmeticFunction.OrderedFactorization
import Mathlib.Data.Fin.Rev
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-!
# Prefix-Ratio Kalmár Sums, Finite Boxes, and Upper Bound on `B_{> k}(x)`

Formalizes the prefix-ratio Kalmár sum comparison objects and the upper bound on strict
divisor-chain partitions with more than `k` parts (`main.tex:123-137`) of Noah Lebowitz-Lockard,
*On a theorem of Erdős and Loxton* (`arXiv:2504.03446v1`):
- `tailPrefixSumLower k x` ($\sum_{d_1,\dots,d_k > 1} G(x / (2 + S(d)))$),
  `tailPrefixSumUpper k x` ($\sum_{d_1,\dots,d_k > 1} G(x / (1 + S(d)))$), and
  `unitTailCorrection k x`;
- finite-box reductions over `ratioBox k ⌊x⌋₊`;
- `prefixRatioList`, `prefixChainList`, `revProdSum`, and the prefix-splitting identity;
- `tailStrictPartitions_le_tailPrefixSumUpper`: $B_{> k}(x) \le \mathrm{tailPrefixSumUpper}(k, x)$.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2504_03446

/-! ### 1. Prefix Kalmár sums and finite-box reductions -/

/-- Lower-bound infinite prefix sum `∑_{d_1,...,d_k > 1} G(x / (2 + S(d)))`. -/
noncomputable def tailPrefixSumLower (k : ℕ) (x : ℝ) : ℝ :=
  ∑' d : RatioTuple k, Real.kalmarSum (x / (2 + prefixProdSum d))

/-- Upper-bound infinite prefix sum `∑_{d_1,...,d_k > 1} G(x / (1 + S(d)))`. -/
noncomputable def tailPrefixSumUpper (k : ℕ) (x : ℝ) : ℝ :=
  ∑' d : RatioTuple k, Real.kalmarSum (x / (1 + prefixProdSum d))

/-- Unit-tail correction `∑_{d_1,...,d_k > 1} 1_{2 + S(d) ≤ x}` accounting for `g(1) = 1`. -/
noncomputable def unitTailCorrection (k : ℕ) (x : ℝ) : ℝ :=
  ∑' d : RatioTuple k, if 2 + prefixProdSum d ≤ x then (1 : ℝ) else 0

/-- Unfolded definition of `tailPrefixSumLower`. -/
theorem tailPrefixSumLower_def (k : ℕ) (x : ℝ) :
    tailPrefixSumLower k x = ∑' d : RatioTuple k, Real.kalmarSum (x / (2 + prefixProdSum d)) := by
  rfl

/-- Unfolded definition of `tailPrefixSumUpper`. -/
theorem tailPrefixSumUpper_def (k : ℕ) (x : ℝ) :
    tailPrefixSumUpper k x = ∑' d : RatioTuple k, Real.kalmarSum (x / (1 + prefixProdSum d)) := by
  rfl

/-- Unfolded definition of `unitTailCorrection`. -/
theorem unitTailCorrection_def (k : ℕ) (x : ℝ) :
    unitTailCorrection k x =
      ∑' d : RatioTuple k, if 2 + prefixProdSum d ≤ x then (1 : ℝ) else 0 := by
  rfl

private def ratioInterval (N : ℕ) : Finset {m : ℕ // 1 < m} :=
  (Finset.Icc 2 N).attach.map
    ⟨fun m ↦ ⟨m.1, (Finset.mem_Icc.1 m.2).1⟩,
      fun ⟨_, _⟩ ⟨_, _⟩ h ↦ by simp only [Subtype.mk.injEq] at h; subst h; rfl⟩

private lemma mem_ratioInterval {N : ℕ} {m : {m : ℕ // 1 < m}} :
    m ∈ ratioInterval N ↔ m.1 ≤ N := by
  simp only [ratioInterval, Finset.mem_map, Finset.mem_attach, true_and, Subtype.exists,
    Finset.mem_Icc]
  constructor
  · rintro ⟨a, ⟨_, haN⟩, ha_eq⟩
    cases ha_eq
    exact haN
  · intro hmN
    exact ⟨m.1, ⟨m.2, hmN⟩, Subtype.ext rfl⟩

/-- Finite box of `RatioTuple k` entries bounded above by `N`. -/
def ratioBox (k N : ℕ) : Finset (RatioTuple k) :=
  Fintype.piFinset fun _ ↦ ratioInterval N

/-- Membership characterization for `ratioBox`. -/
@[simp] theorem mem_ratioBox {k N : ℕ} {d : RatioTuple k} :
    d ∈ ratioBox k N ↔ ∀ i : Fin k, (d i).1 ≤ N := by
  rw [ratioBox, Fintype.mem_piFinset]
  exact forall_congr' fun _ ↦ mem_ratioInterval

private lemma lt_prefixProdSum_of_not_mem_ratioBox {k : ℕ} (hk : 1 ≤ k) {x : ℝ}
    {d : RatioTuple k} (hd : d ∉ ratioBox k ⌊x⌋₊) : x < prefixProdSum d := by
  rw [mem_ratioBox] at hd
  push Not at hd
  rcases hd with ⟨i, hi⟩
  have hfl : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
  have h1 : (⌊x⌋₊ : ℝ) + 1 ≤ (d i).1 := by exact_mod_cast hi
  have h2 : (d i).1 ≤ prefixProdSumNat d :=
    (le_prefixProdNat d i).trans (prefixProdNat_le_prefixProdSumNat hk d)
  have h3 : ((d i).1 : ℝ) ≤ prefixProdSum d := by
    rw [prefixProdSum_def]; exact_mod_cast h2
  linarith

/-- Finite-box reduction for `tailPrefixSumUpper k x` (`1 ≤ k`). -/
theorem tailPrefixSumUpper_eq_sum_ratioBox {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    tailPrefixSumUpper k x =
      ∑ d ∈ ratioBox k ⌊x⌋₊, Real.kalmarSum (x / (1 + prefixProdSum d)) := by
  rw [tailPrefixSumUpper]
  refine tsum_eq_sum fun d hd ↦ ?_
  have hx_lt : x < 1 + prefixProdSum d := by
    linarith [lt_prefixProdSum_of_not_mem_ratioBox hk hd]
  have hden_pos : 0 < 1 + prefixProdSum d := by linarith [prefixProdSum_nonneg d]
  exact Real.kalmarSum_of_lt_one ((div_lt_one hden_pos).2 hx_lt)

/-- Finite-box reduction for `tailPrefixSumLower k x` (`1 ≤ k`). -/
theorem tailPrefixSumLower_eq_sum_ratioBox {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    tailPrefixSumLower k x =
      ∑ d ∈ ratioBox k ⌊x⌋₊, Real.kalmarSum (x / (2 + prefixProdSum d)) := by
  rw [tailPrefixSumLower]
  refine tsum_eq_sum fun d hd ↦ ?_
  have hx_lt : x < 2 + prefixProdSum d := by
    linarith [lt_prefixProdSum_of_not_mem_ratioBox hk hd]
  have hden_pos : 0 < 2 + prefixProdSum d := by linarith [prefixProdSum_nonneg d]
  exact Real.kalmarSum_of_lt_one ((div_lt_one hden_pos).2 hx_lt)

/-- Finite-box reduction for `unitTailCorrection k x` (`1 ≤ k`). -/
theorem unitTailCorrection_eq_sum_ratioBox {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    unitTailCorrection k x =
      ∑ d ∈ ratioBox k ⌊x⌋₊, if 2 + prefixProdSum d ≤ x then (1 : ℝ) else 0 := by
  rw [unitTailCorrection]
  refine tsum_eq_sum fun d hd ↦ ?_
  have hx_lt : x < 2 + prefixProdSum d := by
    linarith [lt_prefixProdSum_of_not_mem_ratioBox hk hd]
  simp [not_le.2 hx_lt]

/-- `unitTailCorrection k x` is always nonnegative (`1 ≤ k`). -/
theorem unitTailCorrection_nonneg {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    0 ≤ unitTailCorrection k x := by
  rw [unitTailCorrection_eq_sum_ratioBox hk]
  exact Finset.sum_nonneg fun _ _ ↦ by split_ifs <;> norm_num

/-! ### 2. Ratio-list and chain-list encoding for prefix concatenation -/

/-- Head of a natural-number list, defaulting to `0` on `[]`. -/
def prefixHeadOrZero : List ℕ → ℕ
  | [] => 0
  | a :: _ => a

/-- Consecutive divisor ratios `[a₁ / a₂, ..., a_{m-1} / a_m, a_m]` of a chain. -/
def prefixRatioList : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: t => (a / b) :: prefixRatioList (b :: t)

/-- Reconstructed chain `[d₁ * ⋯ * d_m, ..., d_m]` from a ratio list `[d₁, ..., d_m]`. -/
def prefixChainList : List ℕ → List ℕ
  | [] => []
  | [d] => [d]
  | d :: r => match prefixChainList r with
    | [] => []
    | a :: t => (d * a) :: a :: t

/-- Partition formed by a list of parts all at least `2`. -/
def partitionOfPrefixChain (l : List ℕ) (h2 : ∀ x ∈ l, 2 ≤ x) : Nat.Partition l.sum where
  parts := (l : Multiset ℕ)
  parts_pos hx := by have := h2 _ (Multiset.mem_coe.1 hx); omega
  parts_sum := by simp

/-- The parts multiset of `partitionOfPrefixChain l h2` is `(l : Multiset ℕ)`. -/
theorem partitionOfPrefixChain_parts (l : List ℕ) (h2 : ∀ x ∈ l, 2 ≤ x) :
    (partitionOfPrefixChain l h2).parts = (l : Multiset ℕ) := by rfl

/-- `prefixHeadOrZero l` is at most `l.sum`. -/
theorem prefixHeadOrZero_le_sum : ∀ l : List ℕ, prefixHeadOrZero l ≤ l.sum
  | [] => le_rfl
  | _ :: _ => by simp [prefixHeadOrZero]

/-- `prefixRatioList` preserves list length. -/
theorem prefixRatioList_length : ∀ l : List ℕ, (prefixRatioList l).length = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: b :: t => by simp [prefixRatioList, prefixRatioList_length (b :: t)]

private lemma prefixRatioList_ne_nil : ∀ {l : List ℕ}, l ≠ [] → prefixRatioList l ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [prefixRatioList]
  | _ :: _ :: _, _ => by simp [prefixRatioList]

/-- All entries of `prefixRatioList l` exceed `1` for a strictly decreasing divisor chain `l`
with entries `≥ 2`. -/
theorem prefixRatioList_mem_gt_one : ∀ {l : List ℕ},
    (l.IsChain fun a b ↦ b ∣ a ∧ b < a) → (∀ x ∈ l, 2 ≤ x) →
    ∀ d ∈ prefixRatioList l, 1 < d
  | [], _, _, _, hd => by simp [prefixRatioList] at hd
  | [a], _, h2, d, hd => by
    simp only [prefixRatioList, List.mem_singleton] at hd
    exact hd ▸ h2 a List.mem_cons_self
  | a :: b :: t, hc, h2, d, hd => by
    have hbt := List.isChain_cons_cons.1 hc
    simp only [prefixRatioList, List.mem_cons] at hd
    rcases hd with rfl | hd_t
    · have hb2 : 2 ≤ b := h2 b (List.mem_cons.2 (Or.inr List.mem_cons_self))
      rcases hbt.1.1 with ⟨q, rfl⟩
      rw [Nat.mul_div_cancel_left _ (by omega)]
      nlinarith [hbt.1.2]
    · exact prefixRatioList_mem_gt_one hbt.2 (fun x hx ↦ h2 x (List.mem_cons_of_mem a hx)) d hd_t

/-- `prefixChainList` left-inverts `prefixRatioList` on divisor chains. -/
theorem prefixChainList_ratioList : ∀ {l : List ℕ},
    (l.IsChain fun a b ↦ b ∣ a) → prefixChainList (prefixRatioList l) = l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, hc => by
    have hbt := List.isChain_cons_cons.1 hc
    have ih := prefixChainList_ratioList hbt.2
    have hne := prefixRatioList_ne_nil (List.cons_ne_nil b t)
    dsimp only [prefixRatioList]
    cases hr : prefixRatioList (b :: t) with
    | nil => exact absurd hr hne
    | cons d r =>
      rw [hr] at ih
      dsimp only [prefixChainList]
      rw [ih]
      simp [Nat.div_mul_cancel hbt.1]

private lemma prefixChainList_ne_nil : ∀ {l : List ℕ}, l ≠ [] → prefixChainList l ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [prefixChainList]
  | _ :: r :: t, _ => by
    have ih := prefixChainList_ne_nil (List.cons_ne_nil r t)
    dsimp only [prefixChainList]
    cases h : prefixChainList (r :: t) with
    | nil => exact absurd h ih
    | cons _ _ => simp

/-- `prefixChainList` preserves list length. -/
theorem prefixChainList_length : ∀ l : List ℕ, (prefixChainList l).length = l.length
  | [] => rfl
  | [_] => rfl
  | _ :: r :: t => by
    have hne := prefixChainList_ne_nil (List.cons_ne_nil r t)
    have ih := prefixChainList_length (r :: t)
    dsimp only [prefixChainList]
    cases h : prefixChainList (r :: t) with
    | nil => exact absurd h hne
    | cons _ _ => rw [h] at ih; simp [ih]

/-- Specification of `prefixChainList l` on nonempty lists of integers `> 1`. -/
theorem prefixChainList_spec : ∀ {l : List ℕ}, l ≠ [] → (∀ d ∈ l, 1 < d) →
    prefixHeadOrZero (prefixChainList l) = l.prod ∧
    (prefixChainList l).IsChain (fun a b ↦ b ∣ a ∧ b < a) ∧
    (∀ x ∈ prefixChainList l, 2 ≤ x) ∧
    (prefixChainList l).sum < 2 * l.prod ∧
    prefixRatioList (prefixChainList l) = l
  | [], h, _ => absurd rfl h
  | [d], _, h1 => by
    have hd1 : 1 < d := h1 d List.mem_cons_self
    refine ⟨by simp [prefixChainList, prefixHeadOrZero], .singleton d, fun x hx ↦ ?_, ?_, rfl⟩
    · simp only [prefixChainList, List.mem_singleton] at hx; omega
    · simp only [prefixChainList, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil]
      omega
  | d :: r :: t, _, h1 => by
    have hd1 : 1 < d := h1 d List.mem_cons_self
    have hne := prefixChainList_ne_nil (List.cons_ne_nil r t)
    rcases prefixChainList_spec (List.cons_ne_nil r t) (fun x hx ↦ h1 x (List.mem_cons_of_mem d hx))
      with ⟨hhead, hch, h2, hsum, hrat⟩
    cases hcl : prefixChainList (r :: t) with
    | nil => exact absurd hcl hne
    | cons a s =>
      rw [hcl] at hhead hch h2 hsum hrat
      dsimp only [prefixHeadOrZero] at hhead
      have ha2 : 2 ≤ a := h2 a List.mem_cons_self
      have hda_gt : a < d * a := by nlinarith
      have heq_step : prefixChainList (d :: r :: t) = (d * a) :: a :: s := by
        dsimp only [prefixChainList]; rw [hcl]
      rw [heq_step]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [prefixHeadOrZero, hhead]
      · exact List.isChain_cons_cons.2 ⟨⟨dvd_mul_left a d, hda_gt⟩, hch⟩
      · intro x hx; rcases List.mem_cons.1 hx with rfl | hx'
        · nlinarith
        · exact h2 x hx'
      · simp only [List.sum_cons, List.prod_cons, ← hhead] at hsum ⊢
        nlinarith
      · simp only [prefixRatioList, Nat.mul_div_cancel _ (by omega : 0 < a), hrat]

/-- Reversed partial-product sum along a list `[r₁, ..., r_k]`. -/
def revProdSum : List ℕ → ℕ
  | [] => 0
  | x :: t => x * t.prod + revProdSum t

/-- `revProdSum` on the reversed `RatioTuple k` list matches `prefixProdSumNat d`. -/
theorem revProdSum_ofFn_rev :
    ∀ {k : ℕ} (d : RatioTuple k),
      revProdSum (List.ofFn fun i : Fin k ↦ (d i.rev).1) = prefixProdSumNat d
  | 0, _ => by simp [revProdSum]
  | k + 1, d => by
    rw [List.ofFn_succ, Fin.rev_zero]
    have hsub :
        (fun i : Fin k ↦ (d (Fin.succ i).rev).1) =
          fun i : Fin k ↦ ((d ∘ Fin.castSucc) i.rev).1 := by
      ext i; simp [Fin.rev_succ]
    rw [hsub, revProdSum, revProdSum_ofFn_rev (d ∘ Fin.castSucc), prefixProdSumNat_succ]
    have hprod :
        (List.ofFn fun i : Fin k ↦ ((d ∘ Fin.castSucc) i.rev).1).prod =
          ∏ i : Fin k, (d i.castSucc).1 := by
      rw [List.prod_ofFn]
      exact Fintype.prod_equiv Fin.revPerm _ (fun i ↦ (d i.castSucc).1) fun _ ↦ rfl
    rw [hprod, prefixProdNat_def, Fin.prod_univ_castSucc]
    ring

private lemma prefixChainList_cons_of_ne_nil (x : ℕ) {r : List ℕ} (hr : r ≠ []) :
    prefixChainList (x :: r) = match prefixChainList r with
      | [] => []
      | a :: t => (x * a) :: a :: t := by
  cases r with
  | nil => exact absurd rfl hr
  | cons _ _ => rfl

/-- Sum splitting for `prefixChainList (l₁ ++ l₂)`. -/
theorem prefixChainList_append_sum :
    ∀ (l₁ l₂ : List ℕ), l₂ ≠ [] → (∀ x ∈ l₁, 1 < x) → (∀ x ∈ l₂, 1 < x) →
      (prefixChainList (l₁ ++ l₂)).sum = revProdSum l₁ * l₂.prod + (prefixChainList l₂).sum
  | [], l₂, _, _, _ => by simp [revProdSum]
  | x :: t, l₂, hl₂, h1, h2 => by
    have htl₂_ne : t ++ l₂ ≠ [] := by simp [hl₂]
    have htl₂_gt : ∀ z ∈ t ++ l₂, 1 < z := fun z hz ↦
      (List.mem_append.1 hz).elim (fun h ↦ h1 z (List.mem_cons_of_mem x h)) (h2 z)
    have hspec := prefixChainList_spec htl₂_ne htl₂_gt
    have hne := prefixChainList_ne_nil htl₂_ne
    have ih :=
      prefixChainList_append_sum t l₂ hl₂ (fun z hz ↦ h1 z (List.mem_cons_of_mem x hz)) h2
    rw [List.cons_append, prefixChainList_cons_of_ne_nil x htl₂_ne]
    cases hcl : prefixChainList (t ++ l₂) with
    | nil => exact absurd hcl hne
    | cons a s =>
      have ha_eq : a = (t ++ l₂).prod := by
        have := hspec.1
        rw [hcl] at this
        simpa [prefixHeadOrZero] using this
      have hsum_step : (prefixChainList (t ++ l₂)).sum = t.prod * l₂.prod + s.sum := by
        simp [hcl, ha_eq, List.prod_append]
      simp only [List.sum_cons, revProdSum, ha_eq, List.prod_append]
      rw [← hsum_step, ih]
      ring

/-! ### 3. Upper bound on `tailStrictPartitions` -/

/-- Upper bound `B_{> k}(x) ≤ ∑_{d_1,...,d_k > 1} G(x / (1 + S(d)))` for `k ≥ 1`. -/
theorem tailStrictPartitions_le_tailPrefixSumUpper {k : ℕ} (hk : 1 ≤ k) (x : ℝ) :
    tailStrictPartitions k x ≤ tailPrefixSumUpper k x := by
  rw [tailStrictPartitions_def, tailPrefixSumUpper_eq_sum_ratioBox hk]
  let S := ((Finset.Icc 1 ⌊x⌋₊).sigma Nat.strictDivisorChainPartitions).filter
    fun p ↦ k < p.2.parts.card
  let T := (ratioBox k ⌊x⌋₊).sigma fun d ↦
    (Finset.Icc 1 ⌊x / (1 + prefixProdSum d)⌋₊).sigma Nat.orderedFactorizations
  let splitMap : (Σ n : ℕ, Nat.Partition n) → Σ d : RatioTuple k, Σ _ : ℕ, List ℕ :=
    fun ⟨_, p⟩ ↦
      let r := prefixRatioList (p.parts.sort (· ≥ ·))
      let d : RatioTuple k := fun i ↦
        if hi : i.rev.1 < r.length then
          if hgt : 1 < r[i.rev.1] then ⟨r[i.rev.1], hgt⟩ else ⟨2, by decide⟩
        else ⟨2, by decide⟩
      let l₂ := r.drop k
      ⟨d, ⟨l₂.prod, l₂⟩⟩
  have hcard : #S ≤ #T := by
    refine Finset.card_le_card_of_injOn splitMap ?_ ?_
    · rintro ⟨n, p⟩ hp
      rcases Finset.mem_filter.1 (Finset.mem_coe.1 hp) with ⟨hp_sig, hcard_gt⟩
      rcases Finset.mem_sigma.1 hp_sig with ⟨hn_icc, hp_mem⟩
      dsimp only at hn_icc hp_mem hcard_gt
      obtain ⟨hn1, hn_fl⟩ := Finset.mem_Icc.1 hn_icc
      obtain ⟨hp_dist, hp1⟩ := Nat.mem_strictDivisorChainPartitions.1 hp_mem
      have hch_lt := Nat.Partition.isDistinctDivisorChain_iff_isChain_lt.1 hp_dist
      set s := p.parts.sort (· ≥ ·)
      have hs_len : s.length = p.parts.card := by simp [s]
      have h2 : ∀ z ∈ s, 2 ≤ z := fun z hz ↦ by
        have hz_mem : z ∈ p.parts := (Multiset.mem_sort _).1 hz
        have hpos := p.parts_pos hz_mem
        have hne1 : z ≠ 1 := fun h1 ↦ hp1 (h1 ▸ hz_mem)
        omega
      set r := prefixRatioList s
      have hr_len : r.length = s.length := prefixRatioList_length s
      have hr_gt : ∀ z ∈ r, 1 < z := prefixRatioList_mem_gt_one hch_lt h2
      have hk_le_r : k < r.length := by omega
      let d : RatioTuple k := fun i ↦
        if hi : i.rev.1 < r.length then
          if hgt : 1 < r[i.rev.1] then ⟨r[i.rev.1], hgt⟩ else ⟨2, by decide⟩
        else ⟨2, by decide⟩
      have hd_take : List.ofFn (fun i : Fin k ↦ (d i.rev).1) = r.take k := by
        refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ ↦ ?_
        simp only [List.getElem_ofFn, List.getElem_take]
        have hj_k : j < k := by simpa only [List.length_ofFn] using hj₁
        have hj_r : j < r.length := by omega
        dsimp only [d]
        have hj_rev : ((⟨j, hj_k⟩ : Fin k).rev).rev.1 = j := by
          rw [Fin.rev_rev]
        simp only [hj_rev]
        rw [dite_eq_left hj_r, dite_eq_left (hr_gt _ (List.getElem_mem hj_r))]
      set l₂ := r.drop k
      have hl₂_ne : l₂ ≠ [] := fun h0 ↦ by
        have hlen0 := congrArg List.length h0
        simp only [l₂, List.length_drop, List.length_nil] at hlen0
        omega
      have hl₂_gt : ∀ z ∈ l₂, 1 < z := fun z hz ↦ hr_gt z (List.mem_of_mem_drop hz)
      have hM_ge2 : 2 ≤ l₂.prod := by
        obtain ⟨b, t, hbt⟩ := List.exists_cons_of_ne_nil hl₂_ne
        have hb1 := hl₂_gt b (hbt ▸ List.mem_cons_self)
        have ht1 : 1 ≤ t.prod := List.one_le_prod_of_one_le fun z hz ↦
          Nat.le_of_lt (hl₂_gt z (hbt ▸ List.mem_cons_of_mem b hz))
        rw [hbt, List.prod_cons]
        nlinarith
      have hM_ne0 : l₂.prod ≠ 0 := by omega
      have hr_split : List.ofFn (fun i : Fin k ↦ (d i.rev).1) ++ l₂ = r := by
        rw [hd_take, List.take_append_drop]
      have hs_eq : prefixChainList (List.ofFn (fun i : Fin k ↦ (d i.rev).1) ++ l₂) = s := by
        rw [hr_split]
        exact prefixChainList_ratioList (hch_lt.imp fun _ _ h ↦ h.1)
      have hsort_sum : s.sum = n := by
        rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
      have hl₁_gt : ∀ z ∈ List.ofFn (fun i : Fin k ↦ (d i.rev).1), 1 < z := by
        intro z hz
        rw [List.mem_ofFn] at hz
        rcases hz with ⟨i, rfl⟩
        exact (d i.rev).2
      have hsum_eq : n = prefixProdSumNat d * l₂.prod + (prefixChainList l₂).sum := by
        rw [← hsort_sum, ← hs_eq, prefixChainList_append_sum _ _ hl₂_ne hl₁_gt hl₂_gt,
          revProdSum_ofFn_rev]
      have hl₂_spec := prefixChainList_spec hl₂_ne hl₂_gt
      have hM_le_chain : l₂.prod ≤ (prefixChainList l₂).sum := by
        calc
          l₂.prod = prefixHeadOrZero (prefixChainList l₂) := hl₂_spec.1.symm
          _ ≤ (prefixChainList l₂).sum := prefixHeadOrZero_le_sum (prefixChainList l₂)
      have hprod_le_n : (1 + prefixProdSumNat d) * l₂.prod ≤ n := by
        rw [add_mul, one_mul, hsum_eq]
        exact Nat.add_le_add hM_le_chain le_rfl |>.trans_eq (Nat.add_comm _ _)
      have hM_le_x : (l₂.prod : ℝ) ≤ x / (1 + prefixProdSum d) := by
        have hden_pos : 0 < 1 + prefixProdSum d := by linarith [prefixProdSum_nonneg d]
        rw [le_div_iff₀ hden_pos, mul_comm]
        have hn_real : (n : ℝ) ≤ x := (Nat.cast_le.2 hn_fl).trans (Nat.floor_le (by
          by_contra hx0; push Not at hx0
          have := Nat.floor_eq_zero.2 (by linarith : x < 1)
          omega))
        have hcast : (1 + prefixProdSum d) * (l₂.prod : ℝ) ≤ (n : ℝ) := by
          rw [prefixProdSum_def]
          exact_mod_cast hprod_le_n
        linarith
      have hd_box : d ∈ ratioBox k ⌊x⌋₊ := by
        rw [mem_ratioBox]
        intro i
        have h1 : (d i).1 ≤ prefixProdSumNat d :=
          (le_prefixProdNat d i).trans (prefixProdNat_le_prefixProdSumNat hk d)
        have h2 : prefixProdSumNat d ≤ n := by
          have hmul : prefixProdSumNat d ≤ prefixProdSumNat d * l₂.prod :=
            Nat.le_mul_of_pos_right _ (Nat.lt_of_lt_of_le (by decide) hM_ge2)
          exact hmul.trans (by rw [hsum_eq]; exact Nat.le_add_right _ _)
        exact h1.trans (h2.trans hn_fl)
      dsimp only [splitMap]
      refine Finset.mem_sigma.2 ⟨hd_box, Finset.mem_sigma.2 ⟨Finset.mem_Icc.2
        ⟨Nat.one_le_of_lt hM_ge2, Nat.le_floor hM_le_x⟩,
        (Nat.mem_orderedFactorizations hM_ne0).2 ⟨hl₂_gt, rfl⟩⟩⟩
    · rintro ⟨n₁, p₁⟩ hp₁ ⟨n₂, p₂⟩ hp₂ heq
      rcases Finset.mem_filter.1 (Finset.mem_coe.1 hp₁) with ⟨hp_sig₁, hcard₁⟩
      rcases Finset.mem_filter.1 (Finset.mem_coe.1 hp₂) with ⟨hp_sig₂, hcard₂⟩
      rcases Finset.mem_sigma.1 hp_sig₁ with ⟨_, hp_mem₁⟩
      rcases Finset.mem_sigma.1 hp_sig₂ with ⟨_, hp_mem₂⟩
      dsimp only at hp_mem₁ hp_mem₂ hcard₁ hcard₂
      have rebuild :
          ∀ {n : ℕ} {p : Nat.Partition n},
            p ∈ Nat.strictDivisorChainPartitions n → k < p.parts.card →
            let r := prefixRatioList (p.parts.sort (· ≥ ·))
            let d : RatioTuple k := fun i ↦
              if hi : i.rev.1 < r.length then
                if hgt : 1 < r[i.rev.1] then ⟨r[i.rev.1], hgt⟩ else ⟨2, by decide⟩
              else ⟨2, by decide⟩
            prefixChainList (List.ofFn (fun i : Fin k ↦ (d i.rev).1) ++ r.drop k) =
              p.parts.sort (· ≥ ·) := by
        intro n p hp_mem hcard_gt
        dsimp only
        obtain ⟨hp_dist, hp1⟩ := Nat.mem_strictDivisorChainPartitions.1 hp_mem
        have hch_lt := Nat.Partition.isDistinctDivisorChain_iff_isChain_lt.1 hp_dist
        have h2 : ∀ z ∈ p.parts.sort (· ≥ ·), 2 ≤ z := fun z hz ↦ by
          have hz_mem : z ∈ p.parts := (Multiset.mem_sort _).1 hz
          have hpos := p.parts_pos hz_mem
          have hne1 : z ≠ 1 := fun h1 ↦ hp1 (h1 ▸ hz_mem)
          omega
        set r := prefixRatioList (p.parts.sort (· ≥ ·))
        have hr_len : r.length = (p.parts.sort (· ≥ ·)).length := prefixRatioList_length _
        have hr_gt : ∀ z ∈ r, 1 < z := prefixRatioList_mem_gt_one hch_lt h2
        have hk_le_r : k < r.length := by simp only [Multiset.length_sort] at hr_len; omega
        have htake :
            List.ofFn (fun i : Fin k ↦
              ((if hi : i.rev.rev.1 < r.length then
                  if hgt : 1 < r[i.rev.rev.1] then ⟨r[i.rev.rev.1], hgt⟩ else ⟨2, by decide⟩
                else ⟨2, by decide⟩ : {m : ℕ // 1 < m}).1)) = r.take k := by
          refine List.ext_getElem (by simp; omega) fun j hj₁ hj₂ ↦ ?_
          simp only [List.getElem_ofFn, List.getElem_take]
          have hj_k : j < k := by simpa only [List.length_ofFn] using hj₁
          have hj_r : j < r.length := by omega
          have hj_rev : ((⟨j, hj_k⟩ : Fin k).rev).rev.1 = j := by
            rw [Fin.rev_rev]
          simp only [hj_rev]
          rw [dite_eq_left hj_r, dite_eq_left (hr_gt _ (List.getElem_mem hj_r))]
        rw [htake, List.take_append_drop]
        exact prefixChainList_ratioList (hch_lt.imp fun _ _ h ↦ h.1)
      have hrb₁ := rebuild hp_mem₁ hcard₁
      have hrb₂ := rebuild hp_mem₂ hcard₂
      have hd_eq : (splitMap ⟨n₁, p₁⟩).1 = (splitMap ⟨n₂, p₂⟩).1 := congrArg Sigma.fst heq
      have hl₂_eq : (splitMap ⟨n₁, p₁⟩).2.2 = (splitMap ⟨n₂, p₂⟩).2.2 := by
        have := congrArg (fun x ↦ x.2.2) heq
        simpa [splitMap] using this
      dsimp only [splitMap] at hd_eq hl₂_eq
      have hsort : p₁.parts.sort (· ≥ ·) = p₂.parts.sort (· ≥ ·) := by
        rw [← hrb₁, ← hrb₂, hd_eq, hl₂_eq]
      have hparts : p₁.parts = p₂.parts := by
        rw [← Multiset.sort_eq p₁.parts (· ≥ ·), hsort, Multiset.sort_eq]
      have hn_eq : n₁ = n₂ := by
        have := congrArg Multiset.sum hparts
        rwa [p₁.parts_sum, p₂.parts_sum] at this
      subst hn_eq
      congr 1
      exact Nat.Partition.ext hparts
  have hT_card :
      (#T : ℝ) = ∑ d ∈ ratioBox k ⌊x⌋₊, Real.kalmarSum (x / (1 + prefixProdSum d)) := by
    dsimp only [T]
    rw [Finset.card_sigma, Nat.cast_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.card_sigma, Nat.cast_sum, Real.kalmarSum_def]
    refine Finset.sum_congr rfl fun M _ ↦ ?_
    rw [ArithmeticFunction.orderedFactorization_apply]
  have hle : (#S : ℝ) ≤ (#T : ℝ) := by exact_mod_cast hcard
  linarith

end Papers.arxiv_2504_03446
