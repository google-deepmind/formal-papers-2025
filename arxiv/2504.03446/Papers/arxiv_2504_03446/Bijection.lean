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
public import PaperLib.NumberTheory.ArithmeticFunction.Kalmar.Constant
public import PaperLib.NumberTheory.ArithmeticFunction.OrderedFactorization
public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

/-!
# Divisor-Chain Partitions, Ordered Factorizations, and Kalmár's Asymptotic

Formalizes Section 1 (definitions of $a(n)$, $A(x)$, $g(n)$, $G(x)$, the example $a(10) = 4$, and
Theorem 1 — Kalmár's asymptotic formula for $G(x)$) and the opening of Section 2 of
Noah Lebowitz-Lockard, *On a theorem of Erdős and Loxton* (`arXiv:2504.03446v1`):
- the shift recurrence $a(n) = b(n) + b(n - 1)$ (`a_eq_b_add_b_pred`) and summatory relation
  $A(x) = B(x) + B(x - 1) + 1$ for $x \ge 1$ (`A_eq_B_add_B_sub_one_add_one`), together with a
  counterexample at $x = 1$ to the paper's omitted $+1$ term;
- the explicit bijection `strictPartitionOrderedFactorizationEquiv` between strict divisor-chain
  partitions of integers $n \ge 1$ and ordered factorizations of integers $m \ge 2$;
- Proposition 6 ($G(x / 2) \le B(x) \le G(x)$ for all $x \in \mathbb{R}$) and its crude
  $\liminf$/$\limsup$ consequence for $A(x) / x^\rho$.
-/

public section

open Filter Finset
open scoped Topology

namespace Papers.arxiv_2504_03446

/-! ### 1. Example `a(10) = 4` and Kalmár's asymptotic (Theorem 1) -/

/-- The four distinct divisor-chain partitions of `10`: `10`, `9 + 1`, `8 + 2`, and `6 + 3 + 1`. -/
def partitionTenSingleton : Nat.Partition 10 := Nat.Partition.indiscrete 10

/-- The distinct divisor-chain partition `10 = 9 + 1`. -/
def partitionTenNineOne : Nat.Partition 10 where
  parts := 9 ::ₘ {1}
  parts_pos hx := by simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx; omega
  parts_sum := by decide

/-- The distinct divisor-chain partition `10 = 8 + 2`. -/
def partitionTenEightTwo : Nat.Partition 10 where
  parts := 8 ::ₘ {2}
  parts_pos hx := by simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx; omega
  parts_sum := by decide

/-- The distinct divisor-chain partition `10 = 6 + 3 + 1`. -/
def partitionTenSixThreeOne : Nat.Partition 10 where
  parts := 6 ::ₘ 3 ::ₘ {1}
  parts_pos hx := by simp only [Multiset.mem_cons, Multiset.mem_singleton] at hx; omega
  parts_sum := by decide

private lemma strict_chain_sum_lt_two_mul_head :
    ∀ {l : List ℕ}, l ≠ [] →
      l.IsChain (fun a b ↦ b ∣ a ∧ b < a) → (∀ z ∈ l, 1 ≤ z) →
      match l with
      | [] => True
      | a :: _ => l.sum < 2 * a
  | [], h, _, _ => absurd rfl h
  | [a], _, _, h1 => by
    have ha : 1 ≤ a := h1 a List.mem_cons_self
    simp only [List.sum_cons, List.sum_nil, add_zero]; omega
  | a :: b :: t, _, hc, h1 => by
    have hbt := List.isChain_cons_cons.1 hc
    have ih := strict_chain_sum_lt_two_mul_head (List.cons_ne_nil b t) hbt.2
      (fun z hz ↦ h1 z (List.mem_cons_of_mem a hz))
    dsimp only at ih
    rcases hbt.1.1 with ⟨k, hk⟩
    have hb1 : 1 ≤ b := h1 b (List.mem_cons.2 (Or.inr List.mem_cons_self))
    have hk2 : 2 ≤ k := by nlinarith [hbt.1.2]
    have h2b : 2 * b ≤ a := by nlinarith
    simp only [List.sum_cons] at ih ⊢; omega

/-- The four explicit partitions of `10` are distinct divisor-chain partitions and exhaust
`Nat.distinctDivisorChainPartitions 10`. -/
theorem distinctDivisorChainPartitions_ten :
    Nat.distinctDivisorChainPartitions 10 =
      {partitionTenSingleton, partitionTenNineOne,
        partitionTenEightTwo, partitionTenSixThreeOne} := by
  ext p
  rw [Nat.mem_distinctDivisorChainPartitions]
  simp only [Finset.mem_insert, Finset.mem_singleton]
  constructor
  · intro hp
    have hch := Nat.Partition.isDistinctDivisorChain_iff_isChain_lt.1 hp
    have hsort_sum : (p.parts.sort (· ≥ ·)).sum = 10 := by
      rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
    have hpos : ∀ z ∈ p.parts.sort (· ≥ ·), 1 ≤ z := fun z hz ↦
      p.parts_pos ((Multiset.mem_sort _).1 hz)
    cases hs : p.parts.sort (· ≥ ·) with
    | nil => simp [hs] at hsort_sum
    | cons a tl =>
      have hne : p.parts.sort (· ≥ ·) ≠ [] := by simp [hs]
      have hlt := strict_chain_sum_lt_two_mul_head hne hch hpos
      rw [hs] at hlt hsort_sum hch hpos
      dsimp only at hlt
      simp only [List.sum_cons] at hlt hsort_sum
      have ha_le : a ≤ 10 := by omega
      have ha_ge : 6 ≤ a := by omega
      have ha_cases : a = 10 ∨ a = 9 ∨ a = 8 ∨ a = 7 ∨ a = 6 := by omega
      rcases ha_cases with rfl | rfl | rfl | rfl | rfl
      · have htl : tl = [] := by
          cases tl with
          | nil => rfl
          | cons u _ =>
            have := hpos u (List.mem_cons_of_mem 10 List.mem_cons_self)
            simp only [List.sum_cons] at hsort_sum; omega
        rw [htl] at hs
        have hp_eq : p = partitionTenSingleton := Nat.Partition.ext (by
          rw [← Multiset.sort_eq p.parts (· ≥ ·), hs]; rfl)
        exact Or.inl hp_eq
      · rcases tl with _ | ⟨b, tl'⟩
        · simp at hsort_sum
        · have hb1 : 1 ≤ b := hpos b (List.mem_cons_of_mem 9 List.mem_cons_self)
          have hsum_tl' : tl'.sum = 0 := by simp only [List.sum_cons] at hsort_sum; omega
          have htl' : tl' = [] := by
            cases tl' with
            | nil => rfl
            | cons u _ =>
              have := hpos u (List.mem_cons_of_mem 9 (List.mem_cons_of_mem b List.mem_cons_self))
              simp only [List.sum_cons] at hsum_tl'; omega
          subst htl'
          have hb_eq : b = 1 := by simp at hsort_sum; omega
          subst hb_eq
          have hp_eq : p = partitionTenNineOne := Nat.Partition.ext (by
            rw [← Multiset.sort_eq p.parts (· ≥ ·), hs]; rfl)
          exact Or.inr (Or.inl hp_eq)
      · rcases tl with _ | ⟨b, tl'⟩
        · simp at hsort_sum
        · have hb1 : 1 ≤ b := hpos b (List.mem_cons_of_mem 8 List.mem_cons_self)
          have hbd := (List.isChain_cons_cons.1 hch).1
          have hne_tl : b :: tl' ≠ [] := List.cons_ne_nil _ _
          have htl_lt := strict_chain_sum_lt_two_mul_head hne_tl
            (List.isChain_cons_cons.1 hch).2 (fun z hz ↦ hpos z (List.mem_cons_of_mem 8 hz))
          dsimp only at htl_lt
          simp only [List.sum_cons] at htl_lt hsort_sum
          have hb_eq : b = 2 := by omega
          subst hb_eq
          have htl' : tl' = [] := by
            cases tl' with
            | nil => rfl
            | cons u _ =>
              have := hpos u (List.mem_cons_of_mem 8 (List.mem_cons_of_mem 2 List.mem_cons_self))
              simp only [List.sum_cons] at hsort_sum; omega
          subst htl'
          have hp_eq : p = partitionTenEightTwo := Nat.Partition.ext (by
            rw [← Multiset.sort_eq p.parts (· ≥ ·), hs]; rfl)
          exact Or.inr (Or.inr (Or.inl hp_eq))
      · rcases tl with _ | ⟨b, tl'⟩
        · simp at hsort_sum
        · have hbd := (List.isChain_cons_cons.1 hch).1
          have htl_lt := strict_chain_sum_lt_two_mul_head (List.cons_ne_nil b tl')
            (List.isChain_cons_cons.1 hch).2 (fun z hz ↦ hpos z (List.mem_cons_of_mem 7 hz))
          dsimp only at htl_lt
          have hb_le : b ≤ 3 := by simp only [List.sum_cons] at hsort_sum htl_lt; omega
          have hb1 : 1 ≤ b := hpos b (List.mem_cons_of_mem 7 List.mem_cons_self)
          rcases hbd.1 with ⟨k, hk⟩
          have : b = 1 := by
            rcases (by omega : b = 1 ∨ b = 2 ∨ b = 3) with rfl | rfl | rfl <;> omega
          subst this; omega
      · rcases tl with _ | ⟨b, tl'⟩
        · simp at hsort_sum
        · have hbd := (List.isChain_cons_cons.1 hch).1
          have htl_lt := strict_chain_sum_lt_two_mul_head (List.cons_ne_nil b tl')
            (List.isChain_cons_cons.1 hch).2 (fun z hz ↦ hpos z (List.mem_cons_of_mem 6 hz))
          dsimp only at htl_lt
          have hb_ge : 3 ≤ b := by omega
          have hb_le : b ≤ 4 := by
            have := hpos b (List.mem_cons_of_mem 6 List.mem_cons_self)
            simp only [List.sum_cons] at hsort_sum; omega
          have hb_eq : b = 3 := by
            rcases (by omega : b = 3 ∨ b = 4) with rfl | rfl
            · rfl
            · rcases hbd.1 with ⟨k, hk⟩; omega
          subst hb_eq
          rcases tl' with _ | ⟨c, tl''⟩
          · simp at hsort_sum
          · have hc1 : 1 ≤ c := hpos c (List.mem_cons_of_mem 6
              (List.mem_cons_of_mem 3 List.mem_cons_self))
            have htl'' : tl'' = [] := by
              cases tl'' with
              | nil => rfl
              | cons u _ =>
                have := hpos u (List.mem_cons_of_mem 6
                  (List.mem_cons_of_mem 3 (List.mem_cons_of_mem c List.mem_cons_self)))
                simp only [List.sum_cons] at hsort_sum; omega
            subst htl''
            have hc_eq : c = 1 := by simp at hsort_sum; omega
            subst hc_eq
            have hp_eq : p = partitionTenSixThreeOne := Nat.Partition.ext (by
              rw [← Multiset.sort_eq p.parts (· ≥ ·), hs]; rfl)
            exact Or.inr (Or.inr (Or.inr hp_eq))
  · rintro (rfl | rfl | rfl | rfl)
    · exact Nat.Partition.isDistinctDivisorChain_indiscrete 10
    · exact Nat.Partition.isDistinctDivisorChain_iff_exists_list.2
        ⟨[9, 1], rfl, List.isChain_cons_cons.2 ⟨⟨⟨9, by omega⟩, by omega⟩, .singleton 1⟩⟩
    · exact Nat.Partition.isDistinctDivisorChain_iff_exists_list.2
        ⟨[8, 2], rfl, List.isChain_cons_cons.2 ⟨⟨⟨4, by omega⟩, by omega⟩, .singleton 2⟩⟩
    · exact Nat.Partition.isDistinctDivisorChain_iff_exists_list.2
        ⟨[6, 3, 1], rfl, List.isChain_cons_cons.2 ⟨⟨⟨2, by omega⟩, by omega⟩,
          List.isChain_cons_cons.2 ⟨⟨⟨3, by omega⟩, by omega⟩, .singleton 1⟩⟩⟩

/-- **Introduction example** (`a(10) = 4`): `10` has exactly four distinct divisor-chain
partitions (`10`, `9 + 1`, `8 + 2`, and `6 + 3 + 1`). -/
theorem a_ten_eq_four : Nat.distinctDivisorChainCount 10 = 4 := by
  rw [Nat.distinctDivisorChainCount_def, distinctDivisorChainPartitions_ten]
  have h12 : partitionTenSingleton ≠ partitionTenNineOne := by
    intro h; have := congrArg Nat.Partition.parts h; simp [partitionTenSingleton,
      partitionTenNineOne] at this
  have h13 : partitionTenSingleton ≠ partitionTenEightTwo := by
    intro h; have := congrArg Nat.Partition.parts h; simp [partitionTenSingleton,
      partitionTenEightTwo] at this
  have h14 : partitionTenSingleton ≠ partitionTenSixThreeOne := by
    intro h; have := congrArg Nat.Partition.parts h; simp [partitionTenSingleton,
      partitionTenSixThreeOne] at this
  have h23 : partitionTenNineOne ≠ partitionTenEightTwo := by
    intro h
    have := congrArg (fun p : Nat.Partition 10 ↦ (9 : ℕ) ∈ p.parts) h
    simp [partitionTenNineOne, partitionTenEightTwo] at this
  have h24 : partitionTenNineOne ≠ partitionTenSixThreeOne := by
    intro h
    have := congrArg (fun p : Nat.Partition 10 ↦ (9 : ℕ) ∈ p.parts) h
    simp [partitionTenNineOne, partitionTenSixThreeOne] at this
  have h34 : partitionTenEightTwo ≠ partitionTenSixThreeOne := by
    intro h
    have := congrArg (fun p : Nat.Partition 10 ↦ (8 : ℕ) ∈ p.parts) h
    simp [partitionTenEightTwo, partitionTenSixThreeOne] at this
  rw [Finset.card_insert_of_notMem (by simp [h12, h13, h14]),
    Finset.card_insert_of_notMem (by simp [h23, h24]),
    Finset.card_insert_of_notMem (by simp [h34]),
    Finset.card_singleton]

/-- Characterization of Kalmár's constant `ρ = Real.kalmarConstant` solving `ζ(ρ) = 2` on
`(1, 2)`, together with `1.72 < ρ < 1.73` and `ζ'(ρ) < 0`. -/
theorem kalmarConstant_spec :
    (1 < Real.kalmarConstant ∧ Real.kalmarConstant < 2) ∧
      _root_.riemannZeta (Real.kalmarConstant : ℂ) = 2 ∧
      (∀ s : ℝ, 1 < s → _root_.riemannZeta (s : ℂ) = 2 → s = Real.kalmarConstant) ∧
      (1.72 : ℝ) < Real.kalmarConstant ∧ Real.kalmarConstant < (1.73 : ℝ) ∧
      (deriv riemannZeta (Real.kalmarConstant : ℂ)).re < 0 :=
  ⟨⟨Real.one_lt_kalmarConstant, Real.kalmarConstant_lt_two⟩,
    Real.riemannZeta_kalmarConstant,
    fun _ hs hhz ↦ (Real.kalmarConstant_eq_of_riemannZeta_eq_two hs (by simp [hhz])).symm,
    Real.kalmarConstant_gt_one_point_seven_two,
    Real.kalmarConstant_lt_one_point_seven_three,
    Real.deriv_riemannZeta_kalmarConstant_re_lt_zero⟩

/-- **Theorem 1** (Kalmár 1931): as `x → ∞`, `G(x) ~ -(1 / (ρ * ζ'(ρ))) * x ^ ρ`, where
`ρ = Real.kalmarConstant` solves `ζ(ρ) = 2` with `ρ > 1`. -/
theorem theorem_1_kalmar :
    Tendsto
      (fun x : ℝ ↦
        Real.kalmarSum x /
          ((-1 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
            x ^ Real.kalmarConstant))
      atTop (𝓝 1) := by
  simpa [Real.kalmarAsympConst_def] using Real.tendsto_kalmarSum_div_rpow

/-! ### 2. Shift relations `a(n) = b(n) + b(n - 1)` and `A(x) = B(x) + B(x - 1) + 1` -/

/-- For every `n ≥ 1`, `a(n) = b(n) + b(n - 1)`. -/
theorem a_eq_b_add_b_pred {n : ℕ} (hn : 1 ≤ n) :
    Nat.distinctDivisorChainCount n =
      Nat.strictDivisorChainCount n + Nat.strictDivisorChainCount (n - 1) :=
  Nat.distinctDivisorChainCount_eq_add hn

/-- Repaired summatory shift relation: for every `x ≥ 1`, `A(x) = B(x) + B(x - 1) + 1`. -/
theorem A_eq_B_add_B_sub_one_add_one {x : ℝ} (hx : 1 ≤ x) :
    Nat.distinctDivisorChainSum x =
      Nat.strictDivisorChainSum x + Nat.strictDivisorChainSum (x - 1) + 1 :=
  Nat.distinctDivisorChainSum_eq_strict hx

/-- Boundary counterexample to the literal `A(x) = B(x) + B(x - 1)` identity stated in Section 2
of `main.tex:103` (missing `+ 1` from `a(1) = 1`, `b(1) = 0`, `B(0) = 0`): at `x = 1`,
`A(1) = 1 ≠ 0 = B(1) + B(1 - 1)`. -/
theorem A_eq_B_add_B_sub_one_boundary_counterexample :
    Nat.distinctDivisorChainSum 1 ≠
      Nat.strictDivisorChainSum 1 + Nat.strictDivisorChainSum (1 - 1) := by
  have h1 := Nat.distinctDivisorChainSum_natCast 1
  have hb1 := Nat.strictDivisorChainSum_natCast 1
  have hb0 : Nat.strictDivisorChainSum (1 - 1) = 0 :=
    Nat.strictDivisorChainSum_of_lt_one (by norm_num)
  rw [Nat.cast_one] at h1 hb1
  simp only [Finset.Icc_self, Finset.sum_singleton, Nat.distinctDivisorChainCount_one,
    Nat.strictDivisorChainCount_one, Nat.cast_one, Nat.cast_zero] at h1 hb1
  linarith

/-! ### 3. Ratio bijection between strict divisor-chain partitions and ordered factorizations -/

/-- Forward ratio map `(a_1, a_2, ..., a_k) ↦ (a_1 / a_2, ..., a_{k - 1} / a_k, a_k)`. -/
def ratioList : List ℕ → List ℕ
  | [] => []
  | [a] => [a]
  | a :: b :: t => (a / b) :: ratioList (b :: t)

/-- Inverse partial-product chain map `(d_1, ..., d_k) ↦ (d_1 ... d_k, ..., d_k)`. -/
def chainList : List ℕ → List ℕ
  | [] => []
  | [d] => [d]
  | d :: r => match chainList r with
    | [] => []
    | a :: t => (d * a) :: a :: t

/-- Totalized head of a list of natural numbers (`0` on `[]`). -/
def headOrZero : List ℕ → ℕ
  | [] => 0
  | a :: _ => a

/-- Every entry of `ratioList l` exceeds `1` when `l` is a strictly decreasing divisor chain with
parts `≥ 2`. -/
theorem ratioList_mem_gt_one : ∀ {l : List ℕ},
    (l.IsChain fun a b ↦ b ∣ a ∧ b < a) → (∀ x ∈ l, 2 ≤ x) →
    ∀ d ∈ ratioList l, 1 < d
  | [], _, _, _, hd => by simp [ratioList] at hd
  | [a], _, h2, d, hd => by
    simp only [ratioList, List.mem_singleton] at hd
    exact hd ▸ h2 a List.mem_cons_self
  | a :: b :: t, hc, h2, d, hd => by
    have hbt := List.isChain_cons_cons.1 hc
    simp only [ratioList, List.mem_cons] at hd
    rcases hd with rfl | hd_t
    · have hb2 : 2 ≤ b := h2 b (List.mem_cons.2 (Or.inr List.mem_cons_self))
      rcases hbt.1.1 with ⟨k, rfl⟩
      rw [Nat.mul_div_cancel_left _ (by omega)]
      nlinarith [hbt.1.2]
    · exact ratioList_mem_gt_one hbt.2 (fun x hx ↦ h2 x (List.mem_cons_of_mem a hx)) d hd_t

/-- `ratioList l` is non-empty whenever `l` is non-empty. -/
theorem ratioList_ne_nil : ∀ {l : List ℕ}, l ≠ [] → ratioList l ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [ratioList]
  | _ :: _ :: _, _ => by simp [ratioList]

/-- The product of `ratioList l` equals the leading part of `l`. -/
theorem ratioList_prod : ∀ {l : List ℕ}, l ≠ [] →
    (l.IsChain fun a b ↦ b ∣ a) → (ratioList l).prod = headOrZero l
  | [], h, _ => absurd rfl h
  | [a], _, _ => by simp [ratioList, headOrZero]
  | a :: b :: t, _, hc => by
    have hbt := List.isChain_cons_cons.1 hc
    have ih := ratioList_prod (List.cons_ne_nil b t) hbt.2
    simp only [ratioList, List.prod_cons, ih, headOrZero]
    exact Nat.div_mul_cancel hbt.1

/-- `chainList` is a left inverse to `ratioList` on divisor chains. -/
theorem chainList_ratioList : ∀ {l : List ℕ},
    (l.IsChain fun a b ↦ b ∣ a) → chainList (ratioList l) = l
  | [], _ => rfl
  | [_], _ => rfl
  | a :: b :: t, hc => by
    have hbt := List.isChain_cons_cons.1 hc
    have ih := chainList_ratioList hbt.2
    have hne := ratioList_ne_nil (List.cons_ne_nil b t)
    dsimp only [ratioList]
    cases hr : ratioList (b :: t) with
    | nil => exact absurd hr hne
    | cons d r =>
      rw [hr] at ih
      dsimp only [chainList]
      rw [ih]
      simp [Nat.div_mul_cancel hbt.1]

/-- `chainList l` is non-empty whenever `l` is non-empty. -/
theorem chainList_ne_nil : ∀ {l : List ℕ}, l ≠ [] → chainList l ≠ []
  | [], h => absurd rfl h
  | [_], _ => by simp [chainList]
  | _ :: r :: t, _ => by
    have ih := chainList_ne_nil (List.cons_ne_nil r t)
    dsimp only [chainList]
    cases h : chainList (r :: t) with
    | nil => exact absurd h ih
    | cons _ _ => simp

/-- Structural specification of `chainList l` for any non-empty list `l` of factors `> 1`:
leading term `l.prod`, strictly decreasing divisor-chain property, all parts `≥ 2`, total sum
`< 2 * l.prod`, and right-inversion by `ratioList`. -/
theorem chainList_spec : ∀ {l : List ℕ}, l ≠ [] → (∀ d ∈ l, 1 < d) →
    headOrZero (chainList l) = l.prod ∧
    (chainList l).IsChain (fun a b ↦ b ∣ a ∧ b < a) ∧
    (∀ x ∈ chainList l, 2 ≤ x) ∧
    (chainList l).sum < 2 * l.prod ∧
    ratioList (chainList l) = l
  | [], h, _ => absurd rfl h
  | [d], _, h1 => by
    have hd1 : 1 < d := h1 d List.mem_cons_self
    refine ⟨by simp [chainList, headOrZero], .singleton d, fun x hx ↦ ?_, ?_, rfl⟩
    · simp only [chainList, List.mem_singleton] at hx; omega
    · simp only [chainList, List.sum_cons, List.sum_nil, List.prod_cons, List.prod_nil]; omega
  | d :: r :: t, _, h1 => by
    have hd1 : 1 < d := h1 d List.mem_cons_self
    have hne := chainList_ne_nil (List.cons_ne_nil r t)
    rcases chainList_spec (List.cons_ne_nil r t) (fun x hx ↦ h1 x (List.mem_cons_of_mem d hx))
      with ⟨hhead, hch, h2, hsum, hrat⟩
    cases hcl : chainList (r :: t) with
    | nil => exact absurd hcl hne
    | cons a s =>
      rw [hcl] at hhead hch h2 hsum hrat
      dsimp only [headOrZero] at hhead
      have ha2 : 2 ≤ a := h2 a List.mem_cons_self
      have hda_gt : a < d * a := by nlinarith
      have heq_step : chainList (d :: r :: t) = (d * a) :: a :: s := by
        dsimp only [chainList]; rw [hcl]
      rw [heq_step]
      refine ⟨?_, ?_, ?_, ?_, ?_⟩
      · simp [headOrZero, hhead]
      · exact List.isChain_cons_cons.2 ⟨⟨dvd_mul_left a d, hda_gt⟩, hch⟩
      · intro x hx; rcases List.mem_cons.1 hx with rfl | hx'
        · nlinarith
        · exact h2 x hx'
      · simp only [List.sum_cons, List.prod_cons, ← hhead] at hsum ⊢
        nlinarith
      · simp only [ratioList, Nat.mul_div_cancel _ (by omega : 0 < a), hrat]

/-- Construct a `Nat.Partition l.sum` from a list `l` of parts `≥ 2`. -/
def partitionOfChain (l : List ℕ) (h2 : ∀ x ∈ l, 2 ≤ x) : Nat.Partition l.sum where
  parts := (l : Multiset ℕ)
  parts_pos hx := by have := h2 _ (Multiset.mem_coe.1 hx); omega
  parts_sum := by simp

private lemma sigma_partition_ext {n₁ n₂ : ℕ} {p₁ : Nat.Partition n₁} {p₂ : Nat.Partition n₂}
    (hn : n₁ = n₂) (hp : p₁.parts = p₂.parts) :
    (⟨n₁, p₁⟩ : Σ n : ℕ, Nat.Partition n) = ⟨n₂, p₂⟩ := by
  subst hn; congr 1; exact Nat.Partition.ext hp

private def toOrdFactPair (p : Σ n : ℕ, Nat.Partition n) : Σ _ : ℕ, List ℕ :=
  let s := p.2.parts.sort (· ≥ ·)
  ⟨headOrZero s, ratioList s⟩

/-- **Section 2 bijection**: strict divisor-chain partitions of positive integers `n ≥ 1` are in
explicit bijection with ordered factorizations of integers `m ≥ 2` via `ratioList` and
`chainList`. -/
def strictPartitionOrderedFactorizationEquiv :
    {p : Σ n : ℕ, Nat.Partition n // 1 ≤ p.1 ∧ p.2 ∈ Nat.strictDivisorChainPartitions p.1} ≃
      {q : Σ _ : ℕ, List ℕ // 2 ≤ q.1 ∧ q.2 ∈ q.1.orderedFactorizations} where
  toFun p :=
    let s := p.1.2.parts.sort (· ≥ ·)
    ⟨toOrdFactPair p.1, by
      have hp_mem := p.2.2
      obtain ⟨hp_dist, hp1⟩ := Nat.mem_strictDivisorChainPartitions.1 hp_mem
      have hsort_sum : s.sum = p.1.1 := by
        dsimp only [s]; rw [← Multiset.sum_coe, Multiset.sort_eq, p.1.2.parts_sum]
      have hs_ne : s ≠ [] := fun h0 ↦ by
        have hp1_pos := p.2.1; rw [h0, List.sum_nil] at hsort_sum; omega
      have h2 : ∀ z ∈ s, 2 ≤ z := fun z hz ↦ by
        have hz_mem : z ∈ p.1.2.parts := (Multiset.mem_sort _).1 hz
        have hpos := p.1.2.parts_pos hz_mem
        have hne1 : z ≠ 1 := fun h1 ↦ hp1 (h1 ▸ hz_mem)
        omega
      have hch_lt := Nat.Partition.isDistinctDivisorChain_iff_isChain_lt.1 hp_dist
      have hch := hch_lt.imp fun _ _ h ↦ h.1
      obtain ⟨hd, tl, hs_eq⟩ := List.exists_cons_of_ne_nil hs_ne
      have hhd_mem : hd ∈ s := hs_eq ▸ List.mem_cons_self
      have hhd2 : 2 ≤ headOrZero s := by rw [hs_eq]; exact h2 hd hhd_mem
      have hs_ne0 : headOrZero s ≠ 0 := by omega
      exact ⟨hhd2, (Nat.mem_orderedFactorizations hs_ne0).2
        ⟨ratioList_mem_gt_one hch_lt h2, ratioList_prod hs_ne hch⟩⟩⟩
  invFun q :=
    let l := q.1.2
    have hm0 : q.1.1 ≠ 0 := by have := q.2.1; omega
    have hq_mem := (Nat.mem_orderedFactorizations hm0).1 q.2.2
    have hl_ne : l ≠ [] := fun h0 ↦ by
      have h2 := q.2.1; dsimp only [l] at h0; rw [h0, List.prod_nil] at hq_mem; omega
    have hspec := chainList_spec hl_ne hq_mem.1
    ⟨⟨(chainList l).sum, partitionOfChain (chainList l) hspec.2.2.1⟩, by
      have hsum_pos : 1 ≤ (chainList l).sum := by
        cases hcl : chainList l with
        | nil => exact absurd hcl (chainList_ne_nil hl_ne)
        | cons a _ => have := hspec.2.2.1 a (hcl ▸ List.mem_cons_self); simp; omega
      refine ⟨hsum_pos, Nat.mem_strictDivisorChainPartitions.2
        ⟨Nat.Partition.isDistinctDivisorChain_iff_exists_list.2
          ⟨chainList l, rfl, hspec.2.1⟩, ?_⟩⟩
      change ¬ 1 ∈ ((chainList l : Multiset ℕ)); rw [Multiset.mem_coe]
      intro h1_mem; have := hspec.2.2.1 1 h1_mem; omega⟩
  left_inv p := by
    rcases p with ⟨⟨n, p⟩, hn, hp⟩
    obtain ⟨hp_dist, _⟩ := Nat.mem_strictDivisorChainPartitions.1 hp
    have hch := Nat.Partition.isDivisorChain_iff.1
      (Nat.Partition.isDistinctDivisorChain_iff.1 hp_dist).2
    have hsort : chainList (ratioList (p.parts.sort (· ≥ ·))) = p.parts.sort (· ≥ ·) :=
      chainList_ratioList hch
    have hparts : (chainList (ratioList (p.parts.sort (· ≥ ·))) : Multiset ℕ) = p.parts := by
      rw [hsort, Multiset.sort_eq]
    have hsum_eq : (chainList (ratioList (p.parts.sort (· ≥ ·)))).sum = n := by
      rw [← Multiset.sum_coe, hparts, p.parts_sum]
    apply Subtype.ext
    refine sigma_partition_ext ?_ ?_
    · exact hsum_eq
    · exact hparts
  right_inv q := by
    rcases q with ⟨⟨m, l⟩, hm, hq⟩
    have hm' : 2 ≤ m := hm
    have hm0 : m ≠ 0 := by omega
    obtain ⟨h1, hprod⟩ := (Nat.mem_orderedFactorizations hm0).1 hq
    have hl_ne : l ≠ [] := fun h0 ↦ by rw [h0, List.prod_nil] at hprod; omega
    have hspec := chainList_spec hl_ne h1
    have hsort_eq : (partitionOfChain (chainList l) hspec.2.2.1).parts.sort (· ≥ ·) =
        chainList l := by
      dsimp only [partitionOfChain]
      have hpw : (chainList l).Pairwise (· ≥ ·) := by
        rw [← List.isChain_iff_pairwise]
        exact hspec.2.1.imp fun _ _ h ↦ h.2.le
      exact (Multiset.coe_eq_coe.1
        (Multiset.sort_eq (chainList l : Multiset ℕ) (· ≥ ·))).eq_of_pairwise'
        (Multiset.pairwise_sort _ _) hpw
    apply Subtype.ext
    dsimp only [toOrdFactPair]
    rw [hsort_eq, hspec.1, hspec.2.2.2.2, hprod]

@[simp] theorem strictPartitionOrderedFactorizationEquiv_apply
    (p : {p : Σ n : ℕ, Nat.Partition n //
      1 ≤ p.1 ∧ p.2 ∈ Nat.strictDivisorChainPartitions p.1}) :
    (strictPartitionOrderedFactorizationEquiv p).1 =
      ⟨headOrZero (p.1.2.parts.sort (· ≥ ·)), ratioList (p.1.2.parts.sort (· ≥ ·))⟩ := by
  dsimp only [strictPartitionOrderedFactorizationEquiv, toOrdFactPair]; rfl

@[simp] theorem strictPartitionOrderedFactorizationEquiv_symm_apply
    (q : {q : Σ _ : ℕ, List ℕ // 2 ≤ q.1 ∧ q.2 ∈ q.1.orderedFactorizations}) :
    (strictPartitionOrderedFactorizationEquiv.symm q).1.1 = (chainList q.1.2).sum := by
  dsimp only [strictPartitionOrderedFactorizationEquiv]; rfl

/-- The image of a partition under `strictPartitionOrderedFactorizationEquiv` factors its largest
part `a_1`, which satisfies `a_1 ≤ n`. -/
theorem strictPartitionOrderedFactorizationEquiv_fst_le
    (p : {p : Σ n : ℕ, Nat.Partition n //
      1 ≤ p.1 ∧ p.2 ∈ Nat.strictDivisorChainPartitions p.1}) :
    (strictPartitionOrderedFactorizationEquiv p).1.1 ≤ p.1.1 := by
  rcases p with ⟨⟨n, p⟩, hn, _⟩
  have hn1 : 1 ≤ n := hn
  rw [strictPartitionOrderedFactorizationEquiv_apply]
  dsimp only
  have hsort_sum : (p.parts.sort (· ≥ ·)).sum = n := by
    rw [← Multiset.sum_coe, Multiset.sort_eq, p.parts_sum]
  cases hs : p.parts.sort (· ≥ ·) with
  | nil => simp [hs] at hsort_sum; omega
  | cons hd tl =>
    dsimp only [headOrZero]
    rw [hs, List.sum_cons] at hsort_sum
    omega

/-- The inverse image of an ordered factorization of `m ≥ 2` has partition sum `< 2 * m`. -/
theorem strictPartitionOrderedFactorizationEquiv_symm_sum_lt
    (q : {q : Σ _ : ℕ, List ℕ // 2 ≤ q.1 ∧ q.2 ∈ q.1.orderedFactorizations}) :
    (strictPartitionOrderedFactorizationEquiv.symm q).1.1 < 2 * q.1.1 := by
  rcases q with ⟨⟨m, l⟩, hm, hq⟩
  dsimp only at hm hq
  have hm0 : m ≠ 0 := by omega
  obtain ⟨h1, hprod⟩ := (Nat.mem_orderedFactorizations hm0).1 hq
  have hl_ne : l ≠ [] := fun h0 ↦ by rw [h0, List.prod_nil] at hprod; omega
  have hspec := chainList_spec hl_ne h1
  rw [strictPartitionOrderedFactorizationEquiv_symm_apply]
  exact hprod ▸ hspec.2.2.2.1

/-! ### 4. Proposition 6 (`G(x/2) ≤ B(x) ≤ G(x)`) and crude asymptotic bounds -/

/-- Upper bound `B(x) ≤ G(x)` for all `x : ℝ` (first inequality of Proposition 6). -/
theorem strictDivisorChainSum_le_kalmarSum (x : ℝ) :
    Nat.strictDivisorChainSum x ≤ Real.kalmarSum x := by
  rw [Nat.strictDivisorChainSum_def, Real.kalmarSum_def]
  simp_rw [Nat.strictDivisorChainCount_def, ArithmeticFunction.orderedFactorization_apply]
  let N := ⌊x⌋₊
  have hcard : #((Finset.Icc 1 N).sigma Nat.strictDivisorChainPartitions) ≤
      #((Finset.Icc 1 N).sigma Nat.orderedFactorizations) :=
    Finset.card_le_card_of_injOn
      (f := fun p : Σ n : ℕ, Nat.Partition n ↦
        ⟨headOrZero (p.2.parts.sort (· ≥ ·)), ratioList (p.2.parts.sort (· ≥ ·))⟩)
      (s := (Finset.Icc 1 N).sigma Nat.strictDivisorChainPartitions)
      (t := (Finset.Icc 1 N).sigma Nat.orderedFactorizations)
      (fun ⟨n, p⟩ hp ↦ by
        rcases Finset.mem_sigma.1 (Finset.mem_coe.1 hp) with ⟨hn, hp_mem⟩
        dsimp only at hn hp_mem
        obtain ⟨hn1, hnN⟩ := Finset.mem_Icc.1 hn
        let p' : {p : Σ n : ℕ, Nat.Partition n //
            1 ≤ p.1 ∧ p.2 ∈ Nat.strictDivisorChainPartitions p.1} :=
          ⟨⟨n, p⟩, hn1, hp_mem⟩
        have he_le := strictPartitionOrderedFactorizationEquiv_fst_le p'
        have he_mem := (strictPartitionOrderedFactorizationEquiv p').2
        rw [strictPartitionOrderedFactorizationEquiv_apply] at he_le he_mem
        dsimp only [p'] at he_le he_mem
        have hhd_ge2 : 2 ≤ headOrZero (p.parts.sort (· ≥ ·)) := he_mem.1
        have hhd_le : headOrZero (p.parts.sort (· ≥ ·)) ≤ n := he_le
        exact Finset.mem_sigma.2
          ⟨Finset.mem_Icc.2 ⟨Nat.one_le_of_lt hhd_ge2, hhd_le.trans hnN⟩, he_mem.2⟩)
      (fun ⟨n₁, p₁⟩ hp₁ ⟨n₂, p₂⟩ hp₂ heq ↦ by
        rcases Finset.mem_sigma.1 (Finset.mem_coe.1 hp₁) with ⟨hn₁, hpm₁⟩
        rcases Finset.mem_sigma.1 (Finset.mem_coe.1 hp₂) with ⟨hn₂, hpm₂⟩
        dsimp only at hn₁ hpm₁ hn₂ hpm₂
        have hc₁ := Nat.Partition.isDivisorChain_iff.1
          (Nat.Partition.isDistinctDivisorChain_iff.1
            (Nat.mem_strictDivisorChainPartitions.1 hpm₁).1).2
        have hc₂ := Nat.Partition.isDivisorChain_iff.1
          (Nat.Partition.isDistinctDivisorChain_iff.1
            (Nat.mem_strictDivisorChainPartitions.1 hpm₂).1).2
        have hrat : ratioList (p₁.parts.sort (· ≥ ·)) = ratioList (p₂.parts.sort (· ≥ ·)) := by
          simpa using congrArg Sigma.snd heq
        have hsort : p₁.parts.sort (· ≥ ·) = p₂.parts.sort (· ≥ ·) := by
          rw [← chainList_ratioList hc₁, hrat, chainList_ratioList hc₂]
        have hparts : p₁.parts = p₂.parts := by
          rw [← Multiset.sort_eq p₁.parts (· ≥ ·), hsort, Multiset.sort_eq]
        have hn_eq : n₁ = n₂ := by
          have := congrArg Multiset.sum hparts; rwa [p₁.parts_sum, p₂.parts_sum] at this
        subst hn_eq; congr 1; exact Nat.Partition.ext hparts)
  rw [Finset.card_sigma, Finset.card_sigma] at hcard
  simpa only [Nat.cast_sum] using (Nat.cast_le (α := ℝ)).2 hcard

/-- Lower bound `G(x / 2) ≤ B(x)` for all `x : ℝ` (second inequality of Proposition 6), handling
`x < 2` trivially and pairing `m = 1` (`g(1) = 1`) with the indiscrete partition `{⌊x⌋₊}` when
`x ≥ 2`. -/
theorem kalmarSum_half_le_strictDivisorChainSum (x : ℝ) :
    Real.kalmarSum (x / 2) ≤ Nat.strictDivisorChainSum x := by
  by_cases hx2 : x < 2
  · rw [Real.kalmarSum_of_lt_one (by linarith)]
    exact Nat.strictDivisorChainSum_nonneg x
  push Not at hx2
  have hx_half : 1 ≤ ⌊x / 2⌋₊ := (Nat.one_le_floor_iff (x / 2)).2 (by linarith)
  have hsplit : Real.kalmarSum (x / 2) =
      1 + ∑ m ∈ Finset.Icc 2 ⌊x / 2⌋₊, (#(m.orderedFactorizations) : ℝ) := by
    rw [Real.kalmarSum_def, ← Finset.insert_Icc_add_one_left_eq_Icc hx_half,
      Finset.sum_insert (by simp), ArithmeticFunction.orderedFactorization_apply,
      Nat.orderedFactorizations_one, Finset.card_singleton, Nat.cast_one]
    refine congrArg (1 + ·) (Finset.sum_congr rfl fun _ _ ↦ by
      rw [ArithmeticFunction.orderedFactorization_apply])
  rw [hsplit, Nat.strictDivisorChainSum_def]
  simp_rw [Nat.strictDivisorChainCount_def]
  let S := (Finset.Icc 2 ⌊x / 2⌋₊).sigma Nat.orderedFactorizations
  let T := (Finset.Icc 1 ⌊x⌋₊).sigma Nat.strictDivisorChainPartitions
  let f : (Σ m : ℕ, List ℕ) → (Σ n : ℕ, Nat.Partition n) := fun q ↦
    ⟨(chainList q.2).sum,
      if h2 : ∀ z ∈ chainList q.2, 2 ≤ z then partitionOfChain (chainList q.2) h2 else default⟩
  let s₀ : Σ n : ℕ, Nat.Partition n := ⟨⌊x⌋₊, Nat.Partition.indiscrete ⌊x⌋₊⟩
  have hfx_ge2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx2
  have hfx_ge1 : 1 ≤ ⌊x⌋₊ := by omega
  have hfx_ne0 : ⌊x⌋₊ ≠ 0 := by omega
  have hs₀_mem : s₀ ∈ T := by
    dsimp only [s₀, T]
    refine Finset.mem_sigma.2 ⟨Finset.mem_Icc.2 ⟨hfx_ge1, le_rfl⟩,
      Nat.mem_strictDivisorChainPartitions.2
        ⟨Nat.Partition.isDistinctDivisorChain_indiscrete _, ?_⟩⟩
    rw [Nat.Partition.indiscrete_parts hfx_ne0, Multiset.mem_singleton]
    exact show (1 : ℕ) ≠ ⌊x⌋₊ by omega
  have hf_maps : ∀ q ∈ S, f q ∈ T := fun ⟨m, l⟩ hq ↦ by
    rcases Finset.mem_sigma.1 hq with ⟨hm, hl⟩
    dsimp only at hm hl
    obtain ⟨hm2, hm_fl⟩ := Finset.mem_Icc.1 hm
    obtain ⟨h1, hprod⟩ := (Nat.mem_orderedFactorizations (by omega)).1 hl
    have hl_ne : l ≠ [] := fun h0 ↦ by rw [h0, List.prod_nil] at hprod; omega
    have hspec := chainList_spec hl_ne h1
    have hm_real : (m : ℝ) ≤ x / 2 := (Nat.cast_le.2 hm_fl).trans (Nat.floor_le (by linarith))
    have hsum_le_x : ((chainList l).sum : ℝ) ≤ x := by
      have : ((chainList l).sum : ℝ) < 2 * (m : ℝ) := by exact_mod_cast hprod ▸ hspec.2.2.2.1
      linarith
    have hsum_pos : 1 ≤ (chainList l).sum := by
      cases hcl : chainList l with
      | nil => exact absurd hcl (chainList_ne_nil hl_ne)
      | cons a _ => have := hspec.2.2.1 a (hcl ▸ List.mem_cons_self); simp; omega
    dsimp only [f]; rw [dite_eq_left hspec.2.2.1]
    refine Finset.mem_sigma.2 ⟨Finset.mem_Icc.2 ⟨hsum_pos, Nat.le_floor hsum_le_x⟩,
      Nat.mem_strictDivisorChainPartitions.2
        ⟨Nat.Partition.isDistinctDivisorChain_iff_exists_list.2 ⟨chainList l, rfl, hspec.2.1⟩, ?_⟩⟩
    change ¬ 1 ∈ ((chainList l : Multiset ℕ)); rw [Multiset.mem_coe]
    intro h1_mem; have := hspec.2.2.1 1 h1_mem; omega
  have hf_inj : Set.InjOn f S := fun ⟨m₁, l₁⟩ hq₁ ⟨m₂, l₂⟩ hq₂ heq ↦ by
    rcases Finset.mem_sigma.1 (Finset.mem_coe.1 hq₁) with ⟨hm₁, hl₁⟩
    rcases Finset.mem_sigma.1 (Finset.mem_coe.1 hq₂) with ⟨hm₂, hl₂⟩
    dsimp only at hm₁ hl₁ hm₂ hl₂
    have hm₁2 : 2 ≤ m₁ := (Finset.mem_Icc.1 hm₁).1
    have hm₂2 : 2 ≤ m₂ := (Finset.mem_Icc.1 hm₂).1
    obtain ⟨h1₁, hprod₁⟩ := (Nat.mem_orderedFactorizations (by omega)).1 hl₁
    obtain ⟨h1₂, hprod₂⟩ := (Nat.mem_orderedFactorizations (by omega)).1 hl₂
    have hne₁ : l₁ ≠ [] := fun h0 ↦ by rw [h0, List.prod_nil] at hprod₁; omega
    have hne₂ : l₂ ≠ [] := fun h0 ↦ by rw [h0, List.prod_nil] at hprod₂; omega
    rcases chainList_spec hne₁ h1₁ with ⟨_, hch₁, h2₁, _, hrat₁⟩
    rcases chainList_spec hne₂ h1₂ with ⟨_, hch₂, h2₂, _, hrat₂⟩
    have hparts : (chainList l₁ : Multiset ℕ) = (chainList l₂ : Multiset ℕ) := by
      have := congrArg (fun p : Σ n : ℕ, Nat.Partition n ↦ p.2.parts) heq
      dsimp only [f] at this
      rwa [dite_eq_left h2₁, dite_eq_left h2₂] at this
    have hch_eq : chainList l₁ = chainList l₂ := by
      have hd₁ : (chainList l₁).Pairwise (· ≥ ·) := by
        rw [← List.isChain_iff_pairwise]; exact hch₁.imp fun _ _ h ↦ h.2.le
      have hd₂ : (chainList l₂).Pairwise (· ≥ ·) := by
        rw [← List.isChain_iff_pairwise]; exact hch₂.imp fun _ _ h ↦ h.2.le
      exact (Multiset.coe_eq_coe.1 hparts).eq_of_pairwise' hd₁ hd₂
    have hl_eq : l₁ = l₂ := by rw [← hrat₁, hch_eq, hrat₂]
    have hm_eq : m₁ = m₂ := by rw [← hprod₁, hl_eq, hprod₂]
    subst hm_eq hl_eq; rfl
  have hs₀_not_mem : s₀ ∉ S.image f := by
    intro hs_img
    rcases Finset.mem_image.1 hs_img with ⟨⟨m, l⟩, hq, hfq⟩
    rcases Finset.mem_sigma.1 hq with ⟨hm, hl⟩
    dsimp only at hm hl
    obtain ⟨hm2, hm_fl⟩ := Finset.mem_Icc.1 hm
    obtain ⟨h1, hprod⟩ := (Nat.mem_orderedFactorizations (by omega)).1 hl
    have hl_ne : l ≠ [] := fun h0 ↦ by rw [h0, List.prod_nil] at hprod; omega
    have hspec := chainList_spec hl_ne h1
    have hparts_eq : (chainList l : Multiset ℕ) = {⌊x⌋₊} := by
      have := congrArg (fun p : Σ n : ℕ, Nat.Partition n ↦ p.2.parts) hfq
      dsimp only [f, s₀] at this
      rwa [dite_eq_left hspec.2.2.1, Nat.Partition.indiscrete_parts hfx_ne0] at this
    have hcard_one : (chainList l).length = 1 := by
      have := congrArg Multiset.card hparts_eq; simpa using this
    cases hcl : chainList l with
    | nil => exact absurd hcl (chainList_ne_nil hl_ne)
    | cons a s =>
      rw [hcl] at hcard_one
      have hs_nil : s = [] :=
        List.length_eq_zero_iff.1 (by simp only [List.length_cons] at hcard_one; omega)
      subst hs_nil
      have h_head : a = ⌊x⌋₊ := by
        have := congrArg Multiset.sum hparts_eq
        simpa [hcl] using this
      have hm_eq : a = m := by simpa [hcl, headOrZero, hprod] using hspec.1
      have hfloor_lt : (⌊x / 2⌋₊ : ℝ) < (⌊x⌋₊ : ℝ) := by
        have h1' : (⌊x / 2⌋₊ : ℝ) ≤ x / 2 := Nat.floor_le (by linarith)
        have h2' : x < (⌊x⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one x
        linarith
      have hfloor_nat : ⌊x / 2⌋₊ < ⌊x⌋₊ := Nat.cast_lt.1 hfloor_lt
      omega
  have hcard_le : 1 + #S ≤ #T := by
    have hsub : insert s₀ (S.image f) ⊆ T := Finset.insert_subset_iff.2 ⟨hs₀_mem, fun _ hy ↦ by
      rcases Finset.mem_image.1 hy with ⟨q, hq, rfl⟩; exact hf_maps q hq⟩
    have h1 := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hs₀_not_mem, Finset.card_image_of_injOn hf_inj] at h1
    omega
  have hcast_le : (1 : ℝ) + (#S : ℝ) ≤ (#T : ℝ) := by exact_mod_cast hcard_le
  simpa only [S, T, Finset.card_sigma, Nat.cast_sum] using hcast_le

/-- **Proposition 6**: for all `x : ℝ`, `G(x / 2) ≤ B(x) ≤ G(x)`. -/
theorem proposition_6 (x : ℝ) :
    Real.kalmarSum (x / 2) ≤ Nat.strictDivisorChainSum x ∧
      Nat.strictDivisorChainSum x ≤ Real.kalmarSum x :=
  ⟨kalmarSum_half_le_strictDivisorChainSum x, strictDivisorChainSum_le_kalmarSum x⟩

/-- Crude two-sided asymptotic bounds from Proposition 6 and Theorem 1 (Section 2): for every
`ε > 0`, eventually `(1 - ε) * (-2 / (2 ^ ρ * ρ * ζ'(ρ))) * x ^ ρ ≤ A(x)` and
`A(x) ≤ (1 + ε) * (-2 / (ρ * ζ'(ρ))) * x ^ ρ`. -/
theorem crude_A_rpow_bounds {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x : ℝ in atTop,
      (1 - ε) *
          (-2 / ((2 : ℝ) ^ Real.kalmarConstant * Real.kalmarConstant *
            (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) * x ^ Real.kalmarConstant ≤
        Nat.distinctDivisorChainSum x ∧
      Nat.distinctDivisorChainSum x ≤
        (1 + ε) * (-2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
          x ^ Real.kalmarConstant := by
  have hc_pos : 0 < Real.kalmarAsympConst := Real.kalmarAsympConst_pos
  have hG_asymp : ∀ δ > 0, ∀ᶠ y : ℝ in atTop,
      (1 - δ) * Real.kalmarAsympConst * y ^ Real.kalmarConstant ≤ Real.kalmarSum y ∧
      Real.kalmarSum y ≤ (1 + δ) * Real.kalmarAsympConst * y ^ Real.kalmarConstant := by
    intro δ hδ
    have hlim := Real.tendsto_kalmarSum_div_rpow
    have hmem : Set.Ioo (1 - δ) (1 + δ) ∈ 𝓝 (1 : ℝ) :=
      Ioo_mem_nhds (by linarith) (by linarith)
    filter_upwards [hlim hmem, eventually_gt_atTop (0 : ℝ)] with y hy hy0
    have hd_pos : 0 < Real.kalmarAsympConst * y ^ Real.kalmarConstant :=
      mul_pos hc_pos (Real.rpow_pos_of_pos hy0 _)
    rw [Set.mem_preimage, Set.mem_Ioo, lt_div_iff₀ hd_pos, div_lt_iff₀ hd_pos] at hy
    exact ⟨by nlinarith [hy.1], by nlinarith [hy.2]⟩
  have h1_ratio :
      Tendsto (fun x : ℝ ↦ ((x - 1) / 2) ^ Real.kalmarConstant / x ^ Real.kalmarConstant)
        atTop (𝓝 ((2 : ℝ) ^ (-Real.kalmarConstant))) := by
    have hdiv : Tendsto (fun x : ℝ ↦ ((x - 1) / 2) / x) atTop (𝓝 (1 / 2 : ℝ)) := by
      have h0 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / 2 - (1 : ℝ) / (2 * x)) atTop (𝓝 (1 / 2 : ℝ)) := by
        have := (tendsto_const_nhds (x := (1 / 2 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
            (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 2)))
        simpa using this
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne']
    have hr : Tendsto (fun x : ℝ ↦ ((x - 1) / 2 / x) ^ Real.kalmarConstant) atTop
        (𝓝 ((1 / 2 : ℝ) ^ Real.kalmarConstant)) :=
      hdiv.rpow_const (Or.inl (by norm_num : (1 / 2 : ℝ) ≠ 0))
    have hr' : Tendsto (fun x : ℝ ↦ ((x - 1) / 2) ^ Real.kalmarConstant / x ^ Real.kalmarConstant)
        atTop (𝓝 ((1 / 2 : ℝ) ^ Real.kalmarConstant)) := by
      refine hr.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      rw [← Real.div_rpow (by linarith) (by linarith)]
    convert hr' using 2
    rw [one_div, Real.inv_rpow two_pos.le, Real.rpow_neg two_pos.le]
  have hx1_ratio : Tendsto (fun x : ℝ ↦ (x - 1) ^ Real.kalmarConstant / x ^ Real.kalmarConstant)
      atTop (𝓝 1) := by
    have hdiv : Tendsto (fun x : ℝ ↦ (x - 1) / x) atTop (𝓝 (1 : ℝ)) := by
      have h0 : Tendsto (fun x : ℝ ↦ (1 : ℝ) - 1 / x) atTop (𝓝 (1 : ℝ)) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop tendsto_id)
      refine h0.congr' ?_
      filter_upwards [eventually_gt_atTop (0 : ℝ)] with x hx
      field_simp [hx.ne']
    have hr : Tendsto (fun x : ℝ ↦ ((x - 1) / x) ^ Real.kalmarConstant) atTop
        (𝓝 ((1 : ℝ) ^ Real.kalmarConstant)) :=
      hdiv.rpow_const (Or.inl one_ne_zero)
    have hr' : Tendsto (fun x : ℝ ↦ (x - 1) ^ Real.kalmarConstant / x ^ Real.kalmarConstant)
        atTop (𝓝 ((1 : ℝ) ^ Real.kalmarConstant)) := by
      refine hr.congr' ?_
      filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
      rw [← Real.div_rpow (by linarith) (by linarith)]
    simpa using hr'
  let δ := min (ε / 3) (1 / 2)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have ht_half : Tendsto (fun x : ℝ ↦ x / 2) atTop atTop :=
    tendsto_id.atTop_div_const two_pos
  have ht_x1h : Tendsto (fun x : ℝ ↦ (x - 1) / 2) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨2 * b + 1, fun _ h ↦ by linarith⟩
  have ht_x1 : Tendsto (fun x : ℝ ↦ x - 1) atTop atTop :=
    tendsto_atTop_atTop.2 fun b ↦ ⟨b + 1, fun _ h ↦ by linarith⟩
  have hG_half := ht_half.eventually (hG_asymp δ hδ)
  have hG_x1_half := ht_x1h.eventually (hG_asymp δ hδ)
  have hG_self := hG_asymp δ hδ
  have hG_x1 := ht_x1.eventually (hG_asymp δ hδ)
  have h2r_pos : 0 < (2 : ℝ) ^ (-Real.kalmarConstant) := Real.rpow_pos_of_pos two_pos _
  have hratio1 := h1_ratio.eventually (eventually_gt_nhds
    (by nlinarith : (1 - δ) * (2 : ℝ) ^ (-Real.kalmarConstant) < (2 : ℝ) ^ (-Real.kalmarConstant)))
  have hratio2 := hx1_ratio.eventually (eventually_lt_nhds (by linarith : (1 : ℝ) < 1 + δ))
  have h1_small : ∀ᶠ x : ℝ in atTop,
      (1 : ℝ) / x ^ Real.kalmarConstant ≤ δ * Real.kalmarAsympConst := by
    have hlim1 : Tendsto (fun x : ℝ ↦ (1 : ℝ) / x ^ Real.kalmarConstant) atTop (𝓝 0) :=
      (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
        (tendsto_rpow_atTop (zero_lt_one.trans Real.one_lt_kalmarConstant))
    exact (hlim1.eventually (eventually_lt_nhds (mul_pos hδ hc_pos))).mono fun _ hx ↦ hx.le
  filter_upwards [eventually_ge_atTop (2 : ℝ), hG_half, hG_x1_half, hG_self, hG_x1,
    hratio1, hratio2, h1_small] with
      x hx2 hGh hGx1h hGs hGx1 hr1 hr2 h1sm
  have hxp : 0 < x ^ Real.kalmarConstant := Real.rpow_pos_of_pos (by linarith) _
  have hA_eq := A_eq_B_add_B_sub_one_add_one (by linarith : (1 : ℝ) ≤ x)
  have hB1 := proposition_6 x
  have hB2 := proposition_6 (x - 1)
  have h2pow_eq : (x / 2) ^ Real.kalmarConstant =
      (2 : ℝ) ^ (-Real.kalmarConstant) * x ^ Real.kalmarConstant := by
    rw [Real.div_rpow (by linarith) two_pos.le, Real.rpow_neg two_pos.le]; ring
  have hlo1 : (1 - δ) * Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant) *
      x ^ Real.kalmarConstant ≤ Real.kalmarSum (x / 2) := by
    calc (1 - δ) * Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant) *
          x ^ Real.kalmarConstant
        = (1 - δ) * Real.kalmarAsympConst * (x / 2) ^ Real.kalmarConstant := by
          rw [h2pow_eq]; ring
      _ ≤ Real.kalmarSum (x / 2) := hGh.1
  have hlo2 : (1 - δ) ^ 2 * Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant) *
      x ^ Real.kalmarConstant ≤ Real.kalmarSum ((x - 1) / 2) := by
    have hr1' : (1 - δ) * (2 : ℝ) ^ (-Real.kalmarConstant) * x ^ Real.kalmarConstant ≤
        ((x - 1) / 2) ^ Real.kalmarConstant := by
      rw [lt_div_iff₀ hxp] at hr1; exact hr1.le
    calc (1 - δ) ^ 2 * Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant) *
          x ^ Real.kalmarConstant
        = (1 - δ) * Real.kalmarAsympConst *
            ((1 - δ) * (2 : ℝ) ^ (-Real.kalmarConstant) * x ^ Real.kalmarConstant) := by ring
      _ ≤ (1 - δ) * Real.kalmarAsympConst * ((x - 1) / 2) ^ Real.kalmarConstant :=
          mul_le_mul_of_nonneg_left hr1' (mul_nonneg (by linarith [min_le_right (ε / 3) (1 / 2)])
            hc_pos.le)
      _ ≤ Real.kalmarSum ((x - 1) / 2) := hGx1h.1
  have hδ0 : 0 ≤ δ := hδ.le
  have hδ1 : δ ≤ 1 / 2 := min_le_right _ _
  have hδ_le_e : δ ≤ ε / 3 := min_le_left _ _
  have hA_lo_mid : (2 * (1 - δ) ^ 2) * Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant) *
      x ^ Real.kalmarConstant ≤ Nat.distinctDivisorChainSum x := by
    have h1δ_le : (1 - δ) ^ 2 ≤ 1 - δ := by nlinarith only [hδ0, hδ1]
    have hcoeff_le : (1 - δ) ^ 2 * Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant) *
        x ^ Real.kalmarConstant ≤ (1 - δ) * Real.kalmarAsympConst *
          (2 : ℝ) ^ (-Real.kalmarConstant) * x ^ Real.kalmarConstant := by
      have hp : 0 ≤ Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant) *
          x ^ Real.kalmarConstant := by positivity
      calc (1 - δ) ^ 2 * Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant) *
            x ^ Real.kalmarConstant
          = (1 - δ) ^ 2 * (Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant) *
              x ^ Real.kalmarConstant) := by ring
        _ ≤ (1 - δ) * (Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant) *
              x ^ Real.kalmarConstant) := mul_le_mul_of_nonneg_right h1δ_le hp
        _ = (1 - δ) * Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant) *
              x ^ Real.kalmarConstant := by ring
    linarith only [hA_eq, hB1.1, hB2.1, hlo1, hlo2, hcoeff_le]
  have h1mε : 1 - ε ≤ (1 - δ) ^ 2 := by
    calc 1 - ε ≤ 1 - 2 * δ := by linarith only [hδ_le_e, hε]
      _ ≤ 1 - 2 * δ + δ ^ 2 := le_add_of_nonneg_right (sq_nonneg δ)
      _ = (1 - δ) ^ 2 := by ring
  have hlo_const :
      -2 / ((2 : ℝ) ^ Real.kalmarConstant * Real.kalmarConstant *
        (deriv riemannZeta (Real.kalmarConstant : ℂ)).re) =
      2 * Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant) := by
    rw [Real.kalmarAsympConst_def, Real.rpow_neg two_pos.le]; ring
  have hlo_final :
      (1 - ε) *
          (-2 / ((2 : ℝ) ^ Real.kalmarConstant * Real.kalmarConstant *
            (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) * x ^ Real.kalmarConstant ≤
        Nat.distinctDivisorChainSum x := by
    rw [hlo_const]
    have hmul : (1 - ε) * (2 * Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant)) *
        x ^ Real.kalmarConstant ≤ (2 * (1 - δ) ^ 2) * Real.kalmarAsympConst *
          (2 : ℝ) ^ (-Real.kalmarConstant) * x ^ Real.kalmarConstant := by
      have hp : 0 ≤ Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant) *
          x ^ Real.kalmarConstant := by positivity
      calc (1 - ε) * (2 * Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant)) *
            x ^ Real.kalmarConstant
          = (2 * (1 - ε)) * (Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant) *
              x ^ Real.kalmarConstant) := by ring
        _ ≤ (2 * (1 - δ) ^ 2) * (Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant) *
              x ^ Real.kalmarConstant) :=
            mul_le_mul_of_nonneg_right (by linarith only [h1mε]) hp
        _ = (2 * (1 - δ) ^ 2) * Real.kalmarAsympConst * (2 : ℝ) ^ (-Real.kalmarConstant) *
              x ^ Real.kalmarConstant := by ring
    exact hmul.trans hA_lo_mid
  have hhi1 : Real.kalmarSum (x - 1) ≤ (1 + δ) ^ 2 * Real.kalmarAsympConst *
      x ^ Real.kalmarConstant := by
    have hr2' : (x - 1) ^ Real.kalmarConstant ≤ (1 + δ) * x ^ Real.kalmarConstant := by
      rw [div_lt_iff₀ hxp] at hr2; exact hr2.le
    calc Real.kalmarSum (x - 1)
        ≤ (1 + δ) * Real.kalmarAsympConst * (x - 1) ^ Real.kalmarConstant := hGx1.2
      _ ≤ (1 + δ) * Real.kalmarAsympConst * ((1 + δ) * x ^ Real.kalmarConstant) :=
          mul_le_mul_of_nonneg_left hr2' (mul_nonneg (by linarith only [hδ0]) hc_pos.le)
      _ = (1 + δ) ^ 2 * Real.kalmarAsympConst * x ^ Real.kalmarConstant := by ring
  have h1_bd : (1 : ℝ) ≤ δ * Real.kalmarAsympConst * x ^ Real.kalmarConstant := by
    rwa [div_le_iff₀ hxp] at h1sm
  have hA_hi_mid : Nat.distinctDivisorChainSum x ≤
      ((1 + δ) + (1 + δ) ^ 2 + δ) * Real.kalmarAsympConst * x ^ Real.kalmarConstant := by
    linarith only [hA_eq, hB1.2, hB2.2, hGs.2, hhi1, h1_bd]
  have hδ_poly : (1 + δ) + (1 + δ) ^ 2 + δ ≤ 2 * (1 + ε) := by
    have hsq : δ ^ 2 ≤ δ / 2 := by nlinarith only [hδ0, hδ1]
    nlinarith only [hδ_le_e, hsq]
  have hhi_const :
      -2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re) =
      2 * Real.kalmarAsympConst := by
    rw [Real.kalmarAsympConst_def]; ring
  have hhi_final : Nat.distinctDivisorChainSum x ≤
      (1 + ε) * (-2 / (Real.kalmarConstant * (deriv riemannZeta (Real.kalmarConstant : ℂ)).re)) *
        x ^ Real.kalmarConstant := by
    rw [hhi_const]
    have hmul : ((1 + δ) + (1 + δ) ^ 2 + δ) * Real.kalmarAsympConst * x ^ Real.kalmarConstant ≤
        (1 + ε) * (2 * Real.kalmarAsympConst) * x ^ Real.kalmarConstant := by
      have hp : 0 ≤ Real.kalmarAsympConst * x ^ Real.kalmarConstant := by positivity
      calc ((1 + δ) + (1 + δ) ^ 2 + δ) * Real.kalmarAsympConst * x ^ Real.kalmarConstant
          = ((1 + δ) + (1 + δ) ^ 2 + δ) * (Real.kalmarAsympConst * x ^ Real.kalmarConstant) := by
            ring
        _ ≤ (2 * (1 + ε)) * (Real.kalmarAsympConst * x ^ Real.kalmarConstant) :=
            mul_le_mul_of_nonneg_right hδ_poly hp
        _ = (1 + ε) * (2 * Real.kalmarAsympConst) * x ^ Real.kalmarConstant := by ring
    exact hA_hi_mid.trans hmul
  exact ⟨hlo_final, hhi_final⟩

end Papers.arxiv_2504_03446
