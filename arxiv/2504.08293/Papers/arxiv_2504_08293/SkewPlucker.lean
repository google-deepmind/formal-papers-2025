module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kazuya Aokage, Eriko Shinkawa, Hiro-Fumi
   Yamada, "Skew Plücker Relations", arXiv:2504.08293 (v2), https://arxiv.org/abs/2504.08293,
   DOI: https://doi.org/10.3842/SIGMA.2025.080. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2504_08293.HookRelations

import Mathlib.Algebra.Regular.Basic

/-!
# Skew Plücker Relations (Theorem 3.5 and Example 3.6)

This module formalizes the nine-cell decomposition `X = ⊔_{r=1}^9 X_r` of hook-partition pairs of
total weight `N ≥ 0`, the main theorem (**Theorem 3.5** / `\label{Mainthm}`) establishing the
skew Plücker relations for even `m`, and the complete worked verification for `n = 3, m = 2, N = 5`
(**Example 3.6** / `\label{Exskew}`) from Section 3 of Aokage, Shinkawa, and Yamada
(`arXiv:2504.08293v2`).

## Main declarations

* `isHookPair`, `hookPairsOfSize`, `hookPairsBiSum`: hook partition parameter pairs `(a, b)`
  encoding empty `0 = (0, 0)` and hooks `H^{a-1}_b = (a, 1^b)` (`a ≥ 1`), and all pairs
  `((a, b), (c, d))` of total weight `a + b + c + d = N`.
* `hookCell1` .. `hookCell9`: the nine disjoint cells `X_1, ..., X_9` partitioning
  `hookPairsBiSum N` for `N ≥ 1`.
* `skewPlucker_four_mul_even`, `skewPlucker_even`: **Theorem 3.5**, proving that for even `m`,
  `∑_{i=0}^{n+m} (-1)^i ∑_{(g_1,g_2)∈X} S_{k_0...ℓ_i/g_1} S_{ℓ_0...\hat{ℓ_i}...ℓ_{n+m}/g_2} = 0`
  (with `4 * (...) = 0` over any commutative ring `R`, and `(...) = 0` whenever `2` is regular in
  `R`, e.g. over `ℤ`, `ℚ`, `ℝ`, `ℂ`, or any polynomial ring over them).
* `example36_card_cells`, `example36_skewPlucker`: **Example 3.6** (`n = 3, m = 2, N = 5`),
  verifying the exact cell sizes `(2, 3, 2, 3, 6, 0, 4, 4, 6)` and cell-by-cell vanishing.

## Source correspondence

* Section 3 (`sigma25-080.tex`, `arXiv:2504.08293v2`):
  - Sets `X_1, ..., X_9` and `X` (`lines 777–803`) -> `hookCell1` .. `hookCell9`, `hookPairsBiSum`.
  - Theorem 3.5 (`\label{Mainthm}`, `lines 822–871`) -> `skewPlucker_four_mul_even`,
    `skewPlucker_even`.
  - Example 3.6 (`\label{Exskew}`, `lines 875–958`) -> `example36_card_cells`,
    `example36_skewPlucker`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2504_08293

open Finset

section HookCells

/-- Predicate characterizing valid hook-partition parameter pairs `(a, b)`: either `(0, 0)`
representing the empty partition `0` of weight `0`, or `(a, b)` with `a ≥ 1` representing
`H^{a-1}_b = (a, 1^b)` of weight `a + b`. -/
def isHookPair (p : ℕ × ℕ) : Prop :=
  (p.1 = 0 ∧ p.2 = 0) ∨ 1 ≤ p.1

/-- Defining equation for `isHookPair`. -/
theorem isHookPair_def (p : ℕ × ℕ) :
    isHookPair p ↔ (p.1 = 0 ∧ p.2 = 0) ∨ 1 ≤ p.1 := Iff.rfl

instance : DecidablePred isHookPair := fun p ↦
  inferInstanceAs (Decidable ((p.1 = 0 ∧ p.2 = 0) ∨ 1 ≤ p.1))

/-- All hook-partition parameter pairs `(a, b)` of total weight `N`. -/
def hookPairsOfSize (N : ℕ) : Finset (ℕ × ℕ) :=
  ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))).filter
    (fun p ↦ p.1 + p.2 = N ∧ isHookPair p)

/-- Membership criterion for `hookPairsOfSize`. -/
@[simp]
theorem mem_hookPairsOfSize {N : ℕ} {p : ℕ × ℕ} :
    p ∈ hookPairsOfSize N ↔ p.1 + p.2 = N ∧ isHookPair p := by
  simp only [hookPairsOfSize, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_iff_right_iff_imp]
  rintro ⟨hsum, _⟩
  exact ⟨by omega, by omega⟩

/-- The set `X = {(g_1, g_2) ∈ H(α) × H(β) | α + β = N, α, β ≥ 0}` of hook-partition pairs of
total weight `N`. -/
def hookPairsBiSum (N : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1))) ×ˢ
    ((Finset.range (N + 1)) ×ˢ (Finset.range (N + 1)))).filter
    (fun x ↦ x.1.1 + x.1.2 + x.2.1 + x.2.2 = N ∧ isHookPair x.1 ∧ isHookPair x.2)

/-- Membership criterion for `hookPairsBiSum`. -/
@[simp]
theorem mem_hookPairsBiSum {N : ℕ} {x : (ℕ × ℕ) × (ℕ × ℕ)} :
    x ∈ hookPairsBiSum N ↔
      x.1.1 + x.1.2 + x.2.1 + x.2.2 = N ∧ isHookPair x.1 ∧ isHookPair x.2 := by
  simp only [hookPairsBiSum, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_iff_right_iff_imp]
  rintro ⟨hsum, _, _⟩
  exact ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩⟩

/-- Cell `X_1 = {(H^{a-1}_b, 0) | a + b = N, 1 ≤ a ≤ m}`. -/
def hookCell1 (N m : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (hookPairsBiSum N).filter (fun x ↦ 1 ≤ x.1.1 ∧ x.1.1 ≤ m ∧ x.2.1 = 0 ∧ x.2.2 = 0)

/-- Cell `X_2 = {(H^{a-1}_b, 0) | a + b = N, m < a}`. -/
def hookCell2 (N m : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (hookPairsBiSum N).filter (fun x ↦ m + 1 ≤ x.1.1 ∧ x.2.1 = 0 ∧ x.2.2 = 0)

/-- Cell `X_3 = {(0, H^{c-1}_d) | c + d = N, 0 ≤ d ≤ m - 1}`. -/
def hookCell3 (N m : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (hookPairsBiSum N).filter (fun x ↦ x.1.1 = 0 ∧ x.1.2 = 0 ∧ 1 ≤ x.2.1 ∧ x.2.2 + 1 ≤ m)

/-- Cell `X_4 = {(0, H^{c-1}_d) | c + d = N, m ≤ d}`. -/
def hookCell4 (N m : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (hookPairsBiSum N).filter (fun x ↦ x.1.1 = 0 ∧ x.1.2 = 0 ∧ 1 ≤ x.2.1 ∧ m ≤ x.2.2)

/-- Cell `X_5 = {(H^{a-1}_b, H^{c-1}_d) | a + b + c + d = N, a, c ≥ 1, a + d = m}`. -/
def hookCell5 (N m : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (hookPairsBiSum N).filter (fun x ↦ 1 ≤ x.1.1 ∧ 1 ≤ x.2.1 ∧ x.1.1 + x.2.2 = m)

/-- Cell `X_6 = {(H^{a-1}_b, H^{c-1}_d) | a + d ≠ m, a ≥ m + 1, d ≥ m}`. -/
def hookCell6 (N m : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (hookPairsBiSum N).filter
    (fun x ↦ 1 ≤ x.1.1 ∧ 1 ≤ x.2.1 ∧ x.1.1 + x.2.2 ≠ m ∧ m + 1 ≤ x.1.1 ∧ m ≤ x.2.2)

/-- Cell `X_7 = {(H^{a-1}_b, H^{c-1}_d) | a + d ≠ m, a ≥ m + 1, 0 ≤ d ≤ m - 1}`. -/
def hookCell7 (N m : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (hookPairsBiSum N).filter
    (fun x ↦ 1 ≤ x.1.1 ∧ 1 ≤ x.2.1 ∧ x.1.1 + x.2.2 ≠ m ∧ m + 1 ≤ x.1.1 ∧ x.2.2 + 1 ≤ m)

/-- Cell `X_8 = {(H^{a-1}_b, H^{c-1}_d) | a + d ≠ m, 1 ≤ a ≤ m, d ≥ m}`. -/
def hookCell8 (N m : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (hookPairsBiSum N).filter
    (fun x ↦ 1 ≤ x.1.1 ∧ 1 ≤ x.2.1 ∧ x.1.1 + x.2.2 ≠ m ∧ x.1.1 ≤ m ∧ m ≤ x.2.2)

/-- Cell `X_9 = {(H^{a-1}_b, H^{c-1}_d) | a + d ≠ m, 1 ≤ a ≤ m, 0 ≤ d ≤ m - 1}`. -/
def hookCell9 (N m : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (hookPairsBiSum N).filter
    (fun x ↦ 1 ≤ x.1.1 ∧ 1 ≤ x.2.1 ∧ x.1.1 + x.2.2 ≠ m ∧ x.1.1 ≤ m ∧ x.2.2 + 1 ≤ m)

/-- For `N = 0`, `hookPairsBiSum 0` is the singleton `{((0, 0), (0, 0))}`. -/
theorem hookPairsBiSum_zero : hookPairsBiSum 0 = {((0, 0), (0, 0))} := by
  ext x; simp only [mem_hookPairsBiSum, Finset.mem_singleton, isHookPair]
  rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩; dsimp
  constructor
  · rintro ⟨hsum, _, _⟩
    have : a = 0 := by omega
    have : b = 0 := by omega
    have : c = 0 := by omega
    have : d = 0 := by omega
    subst_vars; rfl
  · intro h; injection h with h1 h2; injection h1; injection h2; subst_vars; simp

/-- For `N ≥ 1`, any sum over `hookPairsBiSum N` decomposes into the sum over the nine disjoint
cells `hookCell1 N m` through `hookCell9 N m`. -/
theorem sum_hookPairsBiSum_eq_cells {M : Type*} [AddCommMonoid M]
    {N : ℕ} (hN : 1 ≤ N) (m : ℕ) (f : (ℕ × ℕ) × (ℕ × ℕ) → M) :
    ∑ x ∈ hookPairsBiSum N, f x =
      (∑ x ∈ hookCell1 N m, f x) + (∑ x ∈ hookCell2 N m, f x) +
      (∑ x ∈ hookCell3 N m, f x) + (∑ x ∈ hookCell4 N m, f x) +
      (∑ x ∈ hookCell5 N m, f x) + (∑ x ∈ hookCell6 N m, f x) +
      (∑ x ∈ hookCell7 N m, f x) + (∑ x ∈ hookCell8 N m, f x) +
      (∑ x ∈ hookCell9 N m, f x) := by
  classical
  have h12 : Disjoint (hookCell1 N m) (hookCell2 N m) :=
    Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by omega
  have h123 : Disjoint (hookCell1 N m ∪ hookCell2 N m) (hookCell3 N m) :=
    Finset.disjoint_left.mpr fun x hx h3 ↦ by
      simp only [Finset.mem_union, hookCell1, hookCell2, hookCell3, Finset.mem_filter] at hx h3
      omega
  have h1234 : Disjoint (hookCell1 N m ∪ hookCell2 N m ∪ hookCell3 N m) (hookCell4 N m) :=
    Finset.disjoint_left.mpr fun x hx h4 ↦ by
      simp only [Finset.mem_union, hookCell1, hookCell2, hookCell3, hookCell4,
        Finset.mem_filter] at hx h4
      omega
  have h12345 : Disjoint
      (hookCell1 N m ∪ hookCell2 N m ∪ hookCell3 N m ∪ hookCell4 N m) (hookCell5 N m) :=
    Finset.disjoint_left.mpr fun x hx h5 ↦ by
      simp only [Finset.mem_union, hookCell1, hookCell2, hookCell3, hookCell4, hookCell5,
        Finset.mem_filter] at hx h5
      omega
  have h123456 : Disjoint
      (hookCell1 N m ∪ hookCell2 N m ∪ hookCell3 N m ∪ hookCell4 N m ∪ hookCell5 N m)
      (hookCell6 N m) :=
    Finset.disjoint_left.mpr fun x hx h6 ↦ by
      simp only [Finset.mem_union, hookCell1, hookCell2, hookCell3, hookCell4, hookCell5,
        hookCell6, Finset.mem_filter] at hx h6
      omega
  have h1234567 : Disjoint
      (hookCell1 N m ∪ hookCell2 N m ∪ hookCell3 N m ∪ hookCell4 N m ∪ hookCell5 N m ∪
        hookCell6 N m) (hookCell7 N m) :=
    Finset.disjoint_left.mpr fun x hx h7 ↦ by
      simp only [Finset.mem_union, hookCell1, hookCell2, hookCell3, hookCell4, hookCell5,
        hookCell6, hookCell7, Finset.mem_filter] at hx h7
      omega
  have h12345678 : Disjoint
      (hookCell1 N m ∪ hookCell2 N m ∪ hookCell3 N m ∪ hookCell4 N m ∪ hookCell5 N m ∪
        hookCell6 N m ∪ hookCell7 N m) (hookCell8 N m) :=
    Finset.disjoint_left.mpr fun x hx h8 ↦ by
      simp only [Finset.mem_union, hookCell1, hookCell2, hookCell3, hookCell4, hookCell5,
        hookCell6, hookCell7, hookCell8, Finset.mem_filter] at hx h8
      omega
  have h123456789 : Disjoint
      (hookCell1 N m ∪ hookCell2 N m ∪ hookCell3 N m ∪ hookCell4 N m ∪ hookCell5 N m ∪
        hookCell6 N m ∪ hookCell7 N m ∪ hookCell8 N m) (hookCell9 N m) :=
    Finset.disjoint_left.mpr fun x hx h9 ↦ by
      simp only [Finset.mem_union, hookCell1, hookCell2, hookCell3, hookCell4, hookCell5,
        hookCell6, hookCell7, hookCell8, hookCell9, Finset.mem_filter] at hx h9
      omega
  have hunion : hookPairsBiSum N =
      hookCell1 N m ∪ hookCell2 N m ∪ hookCell3 N m ∪ hookCell4 N m ∪ hookCell5 N m ∪
        hookCell6 N m ∪ hookCell7 N m ∪ hookCell8 N m ∪ hookCell9 N m := by
    ext x
    simp only [Finset.mem_union, hookCell1, hookCell2, hookCell3, hookCell4, hookCell5,
      hookCell6, hookCell7, hookCell8, hookCell9, Finset.mem_filter]
    constructor
    · intro hx
      obtain ⟨hsum, hp1, hp2⟩ := mem_hookPairsBiSum.mp hx
      rcases hp1 with ⟨ha0, hb0⟩ | ha1 <;> rcases hp2 with ⟨hc0, hd0⟩ | hc1
      · omega
      · by_cases hdm : x.2.2 + 1 ≤ m
        · left; left; left; left; left; left; right; exact ⟨hx, ha0, hb0, hc1, hdm⟩
        · left; left; left; left; left; right; exact ⟨hx, ha0, hb0, hc1, by omega⟩
      · by_cases ham : x.1.1 ≤ m
        · left; left; left; left; left; left; left; left; exact ⟨hx, ha1, ham, hc0, hd0⟩
        · left; left; left; left; left; left; left; right; exact ⟨hx, by omega, hc0, hd0⟩
      · by_cases hadm : x.1.1 + x.2.2 = m
        · left; left; left; left; right; exact ⟨hx, ha1, hc1, hadm⟩
        · by_cases ham : m + 1 ≤ x.1.1
          · by_cases hdm : m ≤ x.2.2
            · left; left; left; right; exact ⟨hx, ha1, hc1, hadm, ham, hdm⟩
            · left; left; right; exact ⟨hx, ha1, hc1, hadm, ham, by omega⟩
          · by_cases hdm : m ≤ x.2.2
            · left; right; exact ⟨hx, ha1, hc1, hadm, by omega, hdm⟩
            · right; exact ⟨hx, ha1, hc1, hadm, by omega, by omega⟩
    · rintro ((((((((h | h) | h) | h) | h) | h) | h) | h) | h) <;> exact h.1
  rw [hunion, Finset.sum_union h123456789, Finset.sum_union h12345678, Finset.sum_union h1234567,
    Finset.sum_union h123456, Finset.sum_union h12345, Finset.sum_union h1234,
    Finset.sum_union h123, Finset.sum_union h12]

end HookCells

section CellVanishing

variable {R : Type*} [CommRing R]

/-- Vanishing on `X_1`, `X_3`, and `X_9` by Propositions 3.1 and 3.3(4). -/
theorem sum_hookCell1_eq_zero (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) (N : ℕ) :
    ∑ x ∈ hookCell1 N m, xiHookSum h K L x.1.1 x.1.2 x.2.1 x.2.2 = 0 := by
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  simp only [hookCell1, Finset.mem_filter] at hx
  rcases hx with ⟨_, ha1, ham, hc0, hd0⟩
  rw [hc0, hd0]
  exact xiHookSum_prop31_left h hneg hn K L ha1 ham x.1.2

theorem sum_hookCell3_eq_zero (h : ℤ → R)
    {n m : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) (N : ℕ) :
    ∑ x ∈ hookCell3 N m, xiHookSum h K L x.1.1 x.1.2 x.2.1 x.2.2 = 0 := by
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  simp only [hookCell3, Finset.mem_filter] at hx
  rcases hx with ⟨_, ha0, hb0, hc1, hdm⟩
  rw [ha0, hb0]
  exact xiHookSum_prop31_right h hn K L (c := x.2.1) (d := x.2.2) hc1 (by omega)

theorem sum_hookCell9_eq_zero (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) (N : ℕ) :
    ∑ x ∈ hookCell9 N m, xiHookSum h K L x.1.1 x.1.2 x.2.1 x.2.2 = 0 := by
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  simp only [hookCell9, Finset.mem_filter] at hx
  rcases hx with ⟨_, ha1, hc1, hadm, ham, hdm⟩
  exact xiHookSum_prop33_4 h hneg hn K L ha1 ham (by omega) hc1 hadm x.1.2

theorem xiHookSum_m_zero_swap (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + 0 + 1) → ℕ)
    {a b : ℕ} (ha : 1 ≤ a) :
    xiHookSum h K L a b 0 0 = -xiHookSum h K L 0 0 a b := by
  by_cases hb : b < n
  · rcases n with _ | n'; · exact absurd hn (by omega)
    let K' : Fin n' → ℕ := K
    change xiHookSum (n := n' + 1) (m := 0) h K' L a b 0 0 =
      -xiHookSum (n := n' + 1) (m := 0) h K' L 0 0 a b
    rw [xiHookSum_eq_hookBlockDet (m := 0) h K' L (Or.inr hb) (Or.inl rfl),
      xiHookSum_eq_hookBlockDet (m := 0) h K' L (Or.inl rfl) (Or.inr (by omega)),
      hookBlockDet_eq_sum_filter, hookBlockDet_eq_sum_filter]
    let b' : ℕ := n' - b
    have hb' : b' < n' + 1 := by omega
    have hflt1 : Finset.univ.filter
        (fun q : Fin (n' + 1) ↦ ∀ t : Fin (n' + 1 + 0),
          hookColSeq (n' + 1) a b q ≠ hookColSeq (n' + 1 + 0) 0 0 t) = {Fin.last n'} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hq
        by_contra hne
        have hqlt : (q : ℕ) < n' := by
          have := q.isLt; exact lt_of_le_of_ne (by omega) (Fin.val_ne_of_ne hne)
        have hrlt : hookColSeq (n' + 1) a b q < n' + 1 + 0 := by
          rw [hookColSeq_apply, ite_eq_right (by omega : a ≠ 0)]; split_ifs <;> omega
        exact hq ⟨hookColSeq (n' + 1) a b q, hrlt⟩ (by simp)
      · rintro rfl t; rw [hookColSeq_last ha, hookColSeq_zero_left]; dsimp; omega
    have hflt2 : Finset.univ.filter
        (fun q : Fin (n' + 1) ↦ ∀ t : Fin (n' + 1 + 0),
          hookColSeq (n' + 1) 0 0 q ≠ hookColSeq (n' + 1 + 0) a b t) = {⟨b', hb'⟩} := by
      ext q; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
      constructor
      · intro hq
        by_contra hne
        have hqb' : (q : ℕ) ≠ n' + 1 + 0 - 1 - b := by
          intro hval; exact hne (Fin.ext (by dsimp [b']; omega))
        have hmem : hookColSeq (n' + 1) 0 0 q ∈ Set.range (hookColSeq (n' + 1 + 0) a b) := by
          rw [hookColSeq_zero_left]
          exact (mem_range_hookColSeq_lt_iff ha (by omega) (by omega)).mpr hqb'
        obtain ⟨t, ht⟩ := hmem
        exact hq t ht.symm
      · rintro rfl t
        rw [hookColSeq_zero_left]
        intro heq
        exact (mem_range_hookColSeq_lt_iff ha (by omega) (by omega)).mp ⟨t, heq.symm⟩ rfl
    rw [hflt1, hflt2, Finset.sum_singleton, Finset.sum_singleton]
    have htop_eq : seqTopMinor h K' (hookColSeq (n' + 1) a b) (Fin.last n') =
        seqTopMinor h K' (hookColSeq (n' + 1) 0 0) ⟨b', hb'⟩ := by
      rw [seqTopMinor_def, seqTopMinor_def]; congr 1; ext i j
      simp only [Matrix.of_apply, Fin.succAbove_last]
      congr 2
      rw [hookColSeq_apply, hookColSeq_zero_left, ite_eq_right (by omega : a ≠ 0)]
      simp only [Fin.val_castSucc, Fin.succAbove]
      by_cases hlt : (j : ℕ) < n' - b
      · have h3 : j.castSucc < ⟨b', hb'⟩ := by simp [Fin.lt_def, b', hlt]
        simp [h3]; omega
      · have h3 : ¬ j.castSucc < ⟨b', hb'⟩ := by simp [Fin.lt_def, b', hlt]
        simp [h3]; omega
    have hbot_eq : seqBotMinor h L (hookColSeq (n' + 1) a b (Fin.last n'))
        (hookColSeq (n' + 1 + 0) 0 0) =
        (-1 : ℤˣ) ^ (b + 1) •
          seqBotMinor h L (hookColSeq (n' + 1) 0 0 ⟨b', hb'⟩) (hookColSeq (n' + 1 + 0) a b) := by
      have hlhs : hookColSeq (n' + 1) a b (Fin.last n') = (n' + 1 + 0 - 1) + a := by
        rw [hookColSeq_last ha]; omega
      have hrhs : hookColSeq (n' + 1) 0 0 ⟨b', hb'⟩ = n' + 1 + 0 - 1 - b := by
        rw [hookColSeq_zero_left]; dsimp [b']
      rw [hlhs, hrhs, seqBotMinor_zero_eq h L (k := n' + 1 + 0) (c := a),
        seqBotMinor_hookColSeq_eq h L (k := n' + 1 + 0) (c := a) (d := b) ha (by omega),
        smul_smul, ← pow_add]
      congr 1
      let e := (b + 1) + (n' + 1 + 0 - 1 - b)
      have heven : Even ((n' + 1 + 0) + e) := ⟨n' + 1, by dsimp [e]; omega⟩
      have h1 : (-1 : ℤˣ) ^ ((n' + 1 + 0) + e) = 1 := Even.neg_one_pow heven
      calc
        (-1 : ℤˣ) ^ (n' + 1 + 0) =
            (-1 : ℤˣ) ^ (n' + 1 + 0) * ((-1 : ℤˣ) ^ e * (-1 : ℤˣ) ^ e) := by
          rw [← pow_add, Even.neg_one_pow ⟨e, rfl⟩, mul_one]
        _ = ((-1 : ℤˣ) ^ (n' + 1 + 0) * (-1 : ℤˣ) ^ e) * (-1 : ℤˣ) ^ e := by
          rw [mul_assoc]
        _ = (-1 : ℤˣ) ^ ((n' + 1 + 0) + e) * (-1 : ℤˣ) ^ e := by
          rw [← pow_add]
        _ = (-1 : ℤˣ) ^ e := by rw [h1, one_mul]
    rw [htop_eq, hbot_eq, mul_smul_comm, smul_smul, ← pow_add]
    simp only [Fin.val_last, Nat.sub_self, zero_add, b', show n' - (n' - b) = b by omega,
      pow_succ, mul_neg_one, Units.neg_smul]
  · have hle := Nat.le_of_not_lt hb
    rw [xiHookSum_eq_zero_of_left_le (m := 0) h hneg hn K L ha hle 0 0,
      xiHookSum_eq_zero_of_right_le (m := 0) h hneg K L 0 0 ha (by omega), neg_zero]

/-- For even `m`, the sums over `X_2` and `X_4` cancel term-by-term under the bijection
`((a, b), (0, 0)) ↦ ((0, 0), (a - m, b + m))`. -/
theorem sum_hookCell2_add_hookCell4_eq_zero (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (hm : Even m)
    (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) (N : ℕ) :
    (∑ x ∈ hookCell2 N m, xiHookSum h K L x.1.1 x.1.2 x.2.1 x.2.2) +
      (∑ x ∈ hookCell4 N m, xiHookSum h K L x.1.1 x.1.2 x.2.1 x.2.2) = 0 := by
  have hbij : ∑ x ∈ hookCell2 N m, xiHookSum h K L x.1.1 x.1.2 x.2.1 x.2.2 =
      -∑ y ∈ hookCell4 N m, xiHookSum h K L y.1.1 y.1.2 y.2.1 y.2.2 := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_bij
      (fun x _ ↦ ((0, 0), (x.1.1 - m, x.1.2 + m))) ?_ ?_ ?_ ?_
    · intro x hx
      rw [hookCell2, Finset.mem_filter, mem_hookPairsBiSum] at hx
      rw [hookCell4, Finset.mem_filter, mem_hookPairsBiSum]
      rcases hx with ⟨⟨hsum, _, _⟩, ham, hc0, hd0⟩
      dsimp
      exact ⟨⟨by omega, Or.inl ⟨rfl, rfl⟩, Or.inr (by omega)⟩, rfl, rfl, by omega, by omega⟩
    · intro x₁ hx₁ x₂ hx₂ heq
      rw [hookCell2, Finset.mem_filter] at hx₁ hx₂
      have ha : x₁.1.1 = x₂.1.1 := by
        have := congrArg (fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦ z.2.1) heq; dsimp at this; omega
      have hb : x₁.1.2 = x₂.1.2 := by
        have := congrArg (fun z : (ℕ × ℕ) × (ℕ × ℕ) ↦ z.2.2) heq; dsimp at this; omega
      rcases x₁ with ⟨⟨a₁, b₁⟩, ⟨c₁, d₁⟩⟩; rcases x₂ with ⟨⟨a₂, b₂⟩, ⟨c₂, d₂⟩⟩
      dsimp at hx₁ hx₂ ha hb
      simp only [Prod.mk.injEq] at ha hb ⊢
      exact ⟨⟨ha, hb⟩, ⟨by omega, by omega⟩⟩
    · intro y hy
      rw [hookCell4, Finset.mem_filter, mem_hookPairsBiSum] at hy
      rcases hy with ⟨⟨hsum, _, _⟩, ha0, hb0, hc1, hdm⟩
      refine ⟨((y.2.1 + m, y.2.2 - m), (0, 0)), ?_, ?_⟩
      · rw [hookCell2, Finset.mem_filter, mem_hookPairsBiSum]
        dsimp
        exact ⟨⟨by omega, Or.inr (by omega), Or.inl ⟨rfl, rfl⟩⟩, by omega, rfl, rfl⟩
      · rcases y with ⟨⟨a, b⟩, ⟨c, d⟩⟩; dsimp at ha0 hb0 hdm ⊢
        simp [ha0, hb0, Nat.sub_add_cancel hdm]
    · intro x hx
      rw [hookCell2, Finset.mem_filter] at hx
      rcases hx with ⟨_, ham, hc0, hd0⟩
      rw [hc0, hd0]
      rcases m with _ | m'
      · simp only [Nat.sub_zero, Nat.add_zero]
        exact xiHookSum_m_zero_swap h hneg hn K L (by omega)
      · have hm1 : 1 ≤ m' + 1 := by omega
        have h3 := xiHookSum_prop32_3 h hneg hn K L (a := m' + 1) (c := x.1.1 - (m' + 1)) (d := 0)
          hm1 (by omega) (Nat.add_zero _) x.1.2
        rw [show x.1.1 - (m' + 1) + (m' + 1) = x.1.1 from Nat.sub_add_cancel (by omega),
          show (((m' + 1 : ℕ) : ℤ) - (m' + 1 : ℕ) - 1) = (-1 : ℤ) by omega,
          show ((-1 : ℤˣ) ^ (-1 : ℤ)) = (-1 : ℤˣ) from rfl,
          Units.neg_smul, one_smul] at h3
        have h4 := xiHookSum_prop32_4 h hneg hn K L (a := m' + 1) (c := x.1.1 - (m' + 1)) (d := 0)
          hm1 (by omega) (Nat.add_zero _) x.1.2
        rw [hm.neg_one_pow, one_mul] at h4
        rw [h4] at h3
        calc
          xiHookSum h K L x.1.1 x.1.2 0 0 =
              -xiHookSum h K L 0 0 (x.1.1 - (m' + 1)) (x.1.2 + (m' + 1)) := by rw [h3, neg_neg]
          _ = -xiHookSum h K L ((0, 0), (x.1.1 - (m' + 1), x.1.2 + (m' + 1))).1.1
                ((0, 0), (x.1.1 - (m' + 1), x.1.2 + (m' + 1))).1.2
                ((0, 0), (x.1.1 - (m' + 1), x.1.2 + (m' + 1))).2.1
                ((0, 0), (x.1.1 - (m' + 1), x.1.2 + (m' + 1))).2.2 := rfl
  rw [hbij, neg_add_cancel]

/-- For even `m`, the involution `((a, b), (c, d)) ↦ ((d + 1, b), (c, a - 1))` on `X_5` is
fixed-point-free and sign-reversing, so `∑_{x ∈ X_5} ξ(x) = 0` over any commutative ring `R`. -/
theorem sum_hookCell5_eq_zero (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (hm : Even m)
    (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) (N : ℕ) :
    ∑ x ∈ hookCell5 N m, xiHookSum h K L x.1.1 x.1.2 x.2.1 x.2.2 = 0 := by
  let inv : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
    fun x ↦ ((x.2.2 + 1, x.1.2), (x.2.1, x.1.1 - 1))
  have hmem : ∀ x ∈ hookCell5 N m, inv x ∈ hookCell5 N m := fun x hx ↦ by
    simp only [hookCell5, Finset.mem_filter, mem_hookPairsBiSum, isHookPair] at hx ⊢
    rcases hx with ⟨⟨hsum, _, _⟩, ha1, hc1, hadm⟩
    dsimp [inv]
    refine ⟨⟨by omega, Or.inr (by omega), Or.inr hc1⟩, by omega, hc1, by omega⟩
  have hinv : ∀ x ∈ hookCell5 N m, inv (inv x) = x := fun x hx ↦ by
    simp only [hookCell5, Finset.mem_filter] at hx
    rcases hx with ⟨_, ha1, _, _⟩
    rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩; dsimp [inv] at ha1 ⊢
    simp [Nat.sub_add_cancel ha1]
  have hneg_val : ∀ x ∈ hookCell5 N m,
      xiHookSum h K L (inv x).1.1 (inv x).1.2 (inv x).2.1 (inv x).2.2 =
        -xiHookSum h K L x.1.1 x.1.2 x.2.1 x.2.2 := fun x hx ↦ by
    simp only [hookCell5, Finset.mem_filter] at hx
    rcases hx with ⟨_, ha1, hc1, hadm⟩
    dsimp [inv]
    have hx_red := xiHookSum_prop32_1 h hneg hn K L ha1 hc1 hadm x.1.2 (j := x.1.1 - 1) le_rfl
    have hinv_red := xiHookSum_prop32_1 h hneg hn K L (a := x.2.2 + 1) (c := x.2.1)
      (d := x.1.1 - 1) (by omega) hc1 (by omega) x.1.2 (j := x.2.2) (by omega)
    rw [show x.1.1 - (x.1.1 - 1) = 1 by omega,
      show x.2.2 + (x.1.1 - 1) = m - 1 by omega] at hx_red
    rw [show x.2.2 + 1 - x.2.2 = 1 by omega,
      show x.1.1 - 1 + x.2.2 = m - 1 by omega] at hinv_red
    rw [hx_red, hinv_red, ← neg_mul]
    congr 1
    have hodd : Odd (x.2.2 + (x.1.1 - 1)) := by obtain ⟨k, hk⟩ := hm; exact ⟨k - 1, by omega⟩
    have hpow : (-1 : R) ^ (x.2.2 + (x.1.1 - 1)) = -1 := Odd.neg_one_pow hodd
    rw [pow_add] at hpow
    have h1R : (1 : R) = (-1 : R) ^ ((x.1.1 - 1) + (x.1.1 - 1)) :=
      (Even.neg_one_pow (α := R) ⟨x.1.1 - 1, rfl⟩).symm
    calc
      (-1 : R) ^ x.2.2 = (-1 : R) ^ x.2.2 * (1 : R) := (mul_one _).symm
      _ = (-1 : R) ^ x.2.2 * (-1 : R) ^ ((x.1.1 - 1) + (x.1.1 - 1)) := congrArg _ h1R
      _ = (-1 : R) ^ x.2.2 * ((-1 : R) ^ (x.1.1 - 1) * (-1 : R) ^ (x.1.1 - 1)) := by
        rw [pow_add]
      _ = ((-1 : R) ^ x.2.2 * (-1 : R) ^ (x.1.1 - 1)) * (-1 : R) ^ (x.1.1 - 1) := by ring
      _ = (-1 : R) * (-1 : R) ^ (x.1.1 - 1) := congrArg (· * _) hpow
      _ = -((-1 : R) ^ (x.1.1 - 1)) := neg_one_mul _
  have hpair_zero : ∀ x ∈ hookCell5 N m,
      xiHookSum h K L x.1.1 x.1.2 x.2.1 x.2.2 +
        xiHookSum h K L (inv x).1.1 (inv x).1.2 (inv x).2.1 (inv x).2.2 = 0 := fun x hx ↦ by
    rw [hneg_val x hx, add_neg_cancel]
  let lower := (hookCell5 N m).filter (fun x ↦ x.1.1 ≤ x.2.2)
  have hsplit : hookCell5 N m = lower ∪ lower.image inv := by
    ext x
    simp only [lower, Finset.mem_union, Finset.mem_filter, Finset.mem_image]
    constructor
    · intro hx
      by_cases hle : x.1.1 ≤ x.2.2
      · exact Or.inl ⟨hx, hle⟩
      · refine Or.inr ⟨inv x, ⟨hmem x hx, ?_⟩, hinv x hx⟩
        simp only [hookCell5, Finset.mem_filter] at hx
        rcases hx with ⟨_, _, _, hadm⟩
        obtain ⟨k, hk⟩ := hm
        dsimp [inv]; omega
    · rintro (⟨hx, _⟩ | ⟨y, ⟨hy, _⟩, rfl⟩)
      · exact hx
      · exact hmem y hy
  have hdisj : Disjoint lower (lower.image inv) := by
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    simp only [lower, Finset.mem_filter, Finset.mem_image] at hx1 hx2
    rcases hx2 with ⟨y, ⟨hy, hyle⟩, rfl⟩
    simp only [hookCell5, Finset.mem_filter] at hy
    rcases hy with ⟨_, _, _, hadm⟩
    dsimp [inv] at hx1; omega
  have hinj_on : Set.InjOn inv (lower : Set ((ℕ × ℕ) × (ℕ × ℕ))) := fun x₁ hx₁ x₂ hx₂ heq ↦ by
    simp only [lower, Finset.coe_filter, Set.mem_ofPred_eq] at hx₁ hx₂
    rw [← hinv x₁ hx₁.1, ← hinv x₂ hx₂.1, heq]
  rw [hsplit, Finset.sum_union hdisj, Finset.sum_image hinj_on, ← Finset.sum_add_distrib]
  exact Finset.sum_eq_zero fun x hx ↦ hpair_zero x (Finset.mem_filter.mp hx).1

private lemma isSMulRegular_four_of_two (h2 : IsSMulRegular R 2) :
    IsSMulRegular R 4 := by
  intro a b hab
  simp only [nsmul_eq_mul, Nat.cast_ofNat] at hab
  have hab' : (2 : R) * ((2 : R) * a) = (2 : R) * ((2 : R) * b) := by
    calc
      (2 : R) * ((2 : R) * a) = (4 : R) * a := by ring
      _ = (4 : R) * b := hab
      _ = (2 : R) * ((2 : R) * b) := by ring
  have h1 : (2 : R) * a = (2 : R) * b := h2 (by simpa [nsmul_eq_mul] using hab')
  exact h2 (by simpa [nsmul_eq_mul] using h1)

/-- Four-fold symmetry identity on `X_6`: `4 * ∑_{x ∈ X_6} ξ(x) = 0` over any commutative ring `R`,
and `∑_{x ∈ X_6} ξ(x) = 0` whenever `2` is regular in `R`. -/
theorem four_mul_sum_hookCell6_eq_zero (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) (N : ℕ) :
    (4 : R) * ∑ x ∈ hookCell6 N m, xiHookSum h K L x.1.1 x.1.2 x.2.1 x.2.2 = 0 := by
  let τ₁ : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
    fun x ↦ ((x.2.1 + m, x.1.2), (x.1.1 - m, x.2.2))
  let τ₂ : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
    fun x ↦ ((x.1.1, x.2.2 - m), (x.2.1, x.1.2 + m))
  have hmem₁ : ∀ x ∈ hookCell6 N m, τ₁ x ∈ hookCell6 N m := fun x hx ↦ by
    simp only [hookCell6, Finset.mem_filter, mem_hookPairsBiSum, isHookPair] at hx ⊢
    rcases hx with ⟨⟨hsum, _, _⟩, ha1, hc1, hadm, ham, hdm⟩
    dsimp [τ₁]
    exact ⟨⟨by omega, Or.inr (by omega), Or.inr (by omega)⟩,
      by omega, by omega, by omega, by omega, hdm⟩
  have hmem₂ : ∀ x ∈ hookCell6 N m, τ₂ x ∈ hookCell6 N m := fun x hx ↦ by
    simp only [hookCell6, Finset.mem_filter, mem_hookPairsBiSum, isHookPair] at hx ⊢
    rcases hx with ⟨⟨hsum, _, _⟩, ha1, hc1, hadm, ham, hdm⟩
    dsimp [τ₂]
    exact ⟨⟨by omega, Or.inr ha1, Or.inr hc1⟩, ha1, hc1, by omega, ham, by omega⟩
  have hinv₁ : ∀ x ∈ hookCell6 N m, τ₁ (τ₁ x) = x := fun x hx ↦ by
    simp only [hookCell6, Finset.mem_filter] at hx
    rcases hx with ⟨_, _, _, _, ham, _⟩
    rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩; dsimp [τ₁] at ham ⊢
    simp [Nat.sub_add_cancel (by omega : m ≤ a)]
  have hinv₂ : ∀ x ∈ hookCell6 N m, τ₂ (τ₂ x) = x := fun x hx ↦ by
    simp only [hookCell6, Finset.mem_filter] at hx
    rcases hx with ⟨_, _, _, _, _, hdm⟩
    rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩; dsimp [τ₂] at hdm ⊢
    simp [Nat.sub_add_cancel hdm]
  let f := fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ xiHookSum h K L x.1.1 x.1.2 x.2.1 x.2.2
  have hs₁ : ∑ x ∈ hookCell6 N m, f (τ₁ x) = ∑ x ∈ hookCell6 N m, f x :=
    Finset.sum_bij (fun x _ ↦ τ₁ x) hmem₁
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by rw [← hinv₁ x₁ hx₁, ← hinv₁ x₂ hx₂, heq])
      (fun y hy ↦ ⟨τ₁ y, hmem₁ y hy, hinv₁ y hy⟩) (fun _ _ ↦ rfl)
  have hs₂ : ∑ x ∈ hookCell6 N m, f (τ₂ x) = ∑ x ∈ hookCell6 N m, f x :=
    Finset.sum_bij (fun x _ ↦ τ₂ x) hmem₂
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by rw [← hinv₂ x₁ hx₁, ← hinv₂ x₂ hx₂, heq])
      (fun y hy ↦ ⟨τ₂ y, hmem₂ y hy, hinv₂ y hy⟩) (fun _ _ ↦ rfl)
  have hs₁₂ : ∑ x ∈ hookCell6 N m, f (τ₁ (τ₂ x)) = ∑ x ∈ hookCell6 N m, f x :=
    Finset.sum_bij (fun x _ ↦ τ₁ (τ₂ x))
      (fun x hx ↦ hmem₁ _ (hmem₂ x hx))
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by
        rw [← hinv₂ x₁ hx₁, ← hinv₁ _ (hmem₂ x₁ hx₁), heq,
          hinv₁ _ (hmem₂ x₂ hx₂), hinv₂ x₂ hx₂])
      (fun y hy ↦ ⟨τ₂ (τ₁ y), hmem₂ _ (hmem₁ y hy), by
        rw [hinv₂ _ (hmem₁ y hy), hinv₁ y hy]⟩)
      (fun _ _ ↦ rfl)
  have hsum4 : ∑ x ∈ hookCell6 N m, (f x + f (τ₁ x) + f (τ₂ x) + f (τ₁ (τ₂ x))) =
      (4 : R) * ∑ x ∈ hookCell6 N m, f x := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib, hs₁, hs₂, hs₁₂]
    ring
  change (4 : R) * ∑ x ∈ hookCell6 N m, f x = 0
  rw [← hsum4]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  simp only [hookCell6, Finset.mem_filter] at hx
  rcases hx with ⟨_, ha1, hc1, hadm, ham, hdm⟩
  exact xiHookSum_prop33_1 h hneg hn K L ham hdm hc1 x.1.2

theorem sum_hookCell6_eq_zero (h2 : IsSMulRegular R 2)
    (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) (N : ℕ) :
    ∑ x ∈ hookCell6 N m, xiHookSum h K L x.1.1 x.1.2 x.2.1 x.2.2 = 0 :=
  isSMulRegular_four_of_two h2
    (by simpa [nsmul_eq_mul] using four_mul_sum_hookCell6_eq_zero h hneg hn K L N)

/-- Two-fold symmetry identities on `X_7` and `X_8`: `2 * ∑_{x ∈ X_r} ξ(x) = 0` (`r = 7, 8`)
over any commutative ring `R`, and `∑_{x ∈ X_r} ξ(x) = 0` whenever `2` is regular in `R`. -/
theorem two_mul_sum_hookCell7_eq_zero (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) (N : ℕ) :
    (2 : R) * ∑ x ∈ hookCell7 N m, xiHookSum h K L x.1.1 x.1.2 x.2.1 x.2.2 = 0 := by
  let τ₁ : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
    fun x ↦ ((x.2.1 + m, x.1.2), (x.1.1 - m, x.2.2))
  have hmem₁ : ∀ x ∈ hookCell7 N m, τ₁ x ∈ hookCell7 N m := fun x hx ↦ by
    simp only [hookCell7, Finset.mem_filter, mem_hookPairsBiSum, isHookPair] at hx ⊢
    rcases hx with ⟨⟨hsum, _, _⟩, ha1, hc1, hadm, ham, hdm⟩
    dsimp [τ₁]
    exact ⟨⟨by omega, Or.inr (by omega), Or.inr (by omega)⟩,
      by omega, by omega, by omega, by omega, hdm⟩
  have hinv₁ : ∀ x ∈ hookCell7 N m, τ₁ (τ₁ x) = x := fun x hx ↦ by
    simp only [hookCell7, Finset.mem_filter] at hx
    rcases hx with ⟨_, _, _, _, ham, _⟩
    rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩; dsimp [τ₁] at ham ⊢
    simp [Nat.sub_add_cancel (by omega : m ≤ a)]
  let f := fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ xiHookSum h K L x.1.1 x.1.2 x.2.1 x.2.2
  have hs₁ : ∑ x ∈ hookCell7 N m, f (τ₁ x) = ∑ x ∈ hookCell7 N m, f x :=
    Finset.sum_bij (fun x _ ↦ τ₁ x) hmem₁
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by rw [← hinv₁ x₁ hx₁, ← hinv₁ x₂ hx₂, heq])
      (fun y hy ↦ ⟨τ₁ y, hmem₁ y hy, hinv₁ y hy⟩) (fun _ _ ↦ rfl)
  have hsum2 : ∑ x ∈ hookCell7 N m, (f x + f (τ₁ x)) = (2 : R) * ∑ x ∈ hookCell7 N m, f x := by
    rw [Finset.sum_add_distrib, hs₁, two_mul]
  change (2 : R) * ∑ x ∈ hookCell7 N m, f x = 0
  rw [← hsum2]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  simp only [hookCell7, Finset.mem_filter] at hx
  rcases hx with ⟨_, ha1, hc1, hadm, ham, hdm⟩
  exact xiHookSum_prop33_2 h hneg hn K L (a := x.1.1) (c := x.2.1) (d := x.2.2)
    ham (by omega) hc1 x.1.2

theorem sum_hookCell7_eq_zero (h2 : IsSMulRegular R 2)
    (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) (N : ℕ) :
    ∑ x ∈ hookCell7 N m, xiHookSum h K L x.1.1 x.1.2 x.2.1 x.2.2 = 0 :=
  h2 (by simpa [nsmul_eq_mul] using two_mul_sum_hookCell7_eq_zero h hneg hn K L N)

theorem two_mul_sum_hookCell8_eq_zero (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) (N : ℕ) :
    (2 : R) * ∑ x ∈ hookCell8 N m, xiHookSum h K L x.1.1 x.1.2 x.2.1 x.2.2 = 0 := by
  let τ₂ : (ℕ × ℕ) × (ℕ × ℕ) → (ℕ × ℕ) × (ℕ × ℕ) :=
    fun x ↦ ((x.1.1, x.2.2 - m), (x.2.1, x.1.2 + m))
  have hmem₂ : ∀ x ∈ hookCell8 N m, τ₂ x ∈ hookCell8 N m := fun x hx ↦ by
    simp only [hookCell8, Finset.mem_filter, mem_hookPairsBiSum, isHookPair] at hx ⊢
    rcases hx with ⟨⟨hsum, _, _⟩, ha1, hc1, hadm, ham, hdm⟩
    dsimp [τ₂]
    exact ⟨⟨by omega, Or.inr ha1, Or.inr hc1⟩, ha1, hc1, by omega, ham, by omega⟩
  have hinv₂ : ∀ x ∈ hookCell8 N m, τ₂ (τ₂ x) = x := fun x hx ↦ by
    simp only [hookCell8, Finset.mem_filter] at hx
    rcases hx with ⟨_, _, _, _, _, hdm⟩
    rcases x with ⟨⟨a, b⟩, ⟨c, d⟩⟩; dsimp [τ₂] at hdm ⊢
    simp [Nat.sub_add_cancel hdm]
  let f := fun x : (ℕ × ℕ) × (ℕ × ℕ) ↦ xiHookSum h K L x.1.1 x.1.2 x.2.1 x.2.2
  have hs₂ : ∑ x ∈ hookCell8 N m, f (τ₂ x) = ∑ x ∈ hookCell8 N m, f x :=
    Finset.sum_bij (fun x _ ↦ τ₂ x) hmem₂
      (fun x₁ hx₁ x₂ hx₂ heq ↦ by rw [← hinv₂ x₁ hx₁, ← hinv₂ x₂ hx₂, heq])
      (fun y hy ↦ ⟨τ₂ y, hmem₂ y hy, hinv₂ y hy⟩) (fun _ _ ↦ rfl)
  have hsum2 : ∑ x ∈ hookCell8 N m, (f x + f (τ₂ x)) = (2 : R) * ∑ x ∈ hookCell8 N m, f x := by
    rw [Finset.sum_add_distrib, hs₂, two_mul]
  change (2 : R) * ∑ x ∈ hookCell8 N m, f x = 0
  rw [← hsum2]
  refine Finset.sum_eq_zero fun x hx ↦ ?_
  simp only [hookCell8, Finset.mem_filter] at hx
  rcases hx with ⟨_, ha1, hc1, hadm, ham, hdm⟩
  exact xiHookSum_prop33_3 h hneg hn K L (a := x.1.1) (c := x.2.1) (d := x.2.2)
    ha1 ham hdm hc1 x.1.2

theorem sum_hookCell8_eq_zero (h2 : IsSMulRegular R 2)
    (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) (N : ℕ) :
    ∑ x ∈ hookCell8 N m, xiHookSum h K L x.1.1 x.1.2 x.2.1 x.2.2 = 0 :=
  h2 (by simpa [nsmul_eq_mul] using two_mul_sum_hookCell8_eq_zero h hneg hn K L N)

end CellVanishing

section MainTheorem

variable {R : Type*} [CommRing R]

/-- The `N = 0` (`(0, 0)`) hook-pair sum vanishes, reproducing the `m`-relative Plücker relation
`∑_{i=0}^{n+m} (-1)^i S_{K, ℓ_i} S_{L \setminus ℓ_i} = 0`. -/
theorem xiHookSum_zero_zero (h : ℤ → R) {n m : ℕ} (hn : 1 ≤ n)
    (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) :
    xiHookSum h K L 0 0 0 0 = 0 := by
  rcases n with _ | n'; · exact absurd hn (by omega)
  let K' : Fin n' → ℕ := K
  change xiHookSum (n := n' + 1) h K' L 0 0 0 0 = 0
  rw [xiHookSum_eq_hookBlockDet h K' L (Or.inl rfl) (Or.inl rfl), hookBlockDet_eq_sum_filter]
  refine Finset.sum_eq_zero fun q hq ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
  exact absurd (by simp : hookColSeq (n' + 1) 0 0 q =
    hookColSeq (n' + 1 + m) 0 0 ⟨q.val, by omega⟩) (hq _)

/-- **Theorem 3.5 (Main Theorem — Skew Plücker Relations, 4-torsion-free form)**: for any `N ≥
0`, even `m`, sequences `K : Fin (n - 1) → ℕ` and
`L : Fin (n + m + 1) → ℕ`, and any `h : ℤ → R` vanishing on negative integers,
`4 * ∑_{(g_1,g_2)∈X} ∑_{i=0}^{n+m} (-1)^i S_{k_0...ℓ_i/g_1} S_{ℓ_0...\hat{ℓ_i}...ℓ_{n+m}/g_2} = 0`.
-/
theorem skewPlucker_four_mul_even (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (hm : Even m)
    (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) (N : ℕ) :
    (4 : R) * ∑ i : Fin (n + m + 1),
      ∑ x ∈ hookPairsBiSum N,
        (-1 : R) ^ (i : ℕ) * seqSkewHook h (Fin.snoc K (L i)) x.1.1 x.1.2 *
          seqSkewHook h (L ∘ i.succAbove) x.2.1 x.2.2 = 0 := by
  rw [Finset.sum_comm]
  change (4 : R) * ∑ x ∈ hookPairsBiSum N, xiHookSum h K L x.1.1 x.1.2 x.2.1 x.2.2 = 0
  rcases N with _ | N'
  · rw [hookPairsBiSum_zero, Finset.sum_singleton, xiHookSum_zero_zero h hn K L, mul_zero]
  rw [sum_hookPairsBiSum_eq_cells (by omega) m,
    sum_hookCell1_eq_zero h hneg hn K L, sum_hookCell3_eq_zero h hn K L,
    sum_hookCell5_eq_zero h hneg hn hm K L, sum_hookCell9_eq_zero h hneg hn K L]
  have h24 := sum_hookCell2_add_hookCell4_eq_zero h hneg hn hm K L (N' + 1)
  have h6 := four_mul_sum_hookCell6_eq_zero h hneg hn K L (N' + 1)
  have h7 := two_mul_sum_hookCell7_eq_zero h hneg hn K L (N' + 1)
  have h8 := two_mul_sum_hookCell8_eq_zero h hneg hn K L (N' + 1)
  linear_combination h6 + (2 : R) * h7 + (2 : R) * h8 + (4 : R) * h24

/-- **Theorem 3.5 (Main Theorem — Skew Plücker Relations)**:
over any commutative ring `R` in which `2` is regular (including `ℤ`, `ℚ`, `ℝ`, `ℂ`, and polynomial
rings over them), for `N ≥ 0` and even `m`,
`∑_{i=0}^{n+m} (-1)^i ∑_{(g_1,g_2)∈X} S_{k_0...ℓ_i/g_1} S_{ℓ_0...\hat{ℓ_i}...ℓ_{n+m}/g_2} = 0`. -/
theorem skewPlucker_even (h2 : IsSMulRegular R 2) (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    {n m : ℕ} (hn : 1 ≤ n) (hm : Even m)
    (K : Fin (n - 1) → ℕ) (L : Fin (n + m + 1) → ℕ) (N : ℕ) :
    ∑ i : Fin (n + m + 1),
      ∑ x ∈ hookPairsBiSum N,
        (-1 : R) ^ (i : ℕ) * seqSkewHook h (Fin.snoc K (L i)) x.1.1 x.1.2 *
          seqSkewHook h (L ∘ i.succAbove) x.2.1 x.2.2 = 0 :=
  isSMulRegular_four_of_two h2
    (by simpa [nsmul_eq_mul] using skewPlucker_four_mul_even h hneg hn hm K L N)

/-! ### Example 3.6 (`n = 3, m = 2, N = 5`) -/

/-- **Example 3.6 (`\label{Exskew}`, cell cardinalities)**: for `m = 2` and `N = 5`, the nine
cells `X_1, ..., X_9` have cardinalities `(2, 3, 2, 3, 6, 0, 4, 4, 6)` summing to `|X| = 30`. -/
theorem example36_card_cells :
    (hookCell1 5 2).card = 2 ∧ (hookCell2 5 2).card = 3 ∧
    (hookCell3 5 2).card = 2 ∧ (hookCell4 5 2).card = 3 ∧
    (hookCell5 5 2).card = 6 ∧ (hookCell6 5 2).card = 0 ∧
    (hookCell7 5 2).card = 4 ∧ (hookCell8 5 2).card = 4 ∧
    (hookCell9 5 2).card = 6 ∧ (hookPairsBiSum 5).card = 30 := by
  decide

/-- **Example 3.6 (`\label{Exskew}`, skew Plücker identity for `n = 3, m = 2, N = 5`)**:
each of the nine cell sums vanishes and the full skew Plücker relation over `X` (`30` hook pairs)
holds for `n = 3, m = 2, N = 5`. -/
theorem example36_skewPlucker (h2 : IsSMulRegular R 2) (h : ℤ → R) (hneg : ∀ k : ℤ, k < 0 → h k = 0)
    (K : Fin 2 → ℕ) (L : Fin 6 → ℕ) :
    ∑ i : Fin 6,
      ∑ x ∈ hookPairsBiSum 5,
        (-1 : R) ^ (i : ℕ) * seqSkewHook h (Fin.snoc K (L i)) x.1.1 x.1.2 *
          seqSkewHook h (L ∘ i.succAbove) x.2.1 x.2.2 = 0 :=
  skewPlucker_even h2 h hneg (n := 3) (m := 2) (by decide) ⟨1, rfl⟩ K L 5

end MainTheorem

end Papers.arxiv_2504_08293
