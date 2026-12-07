module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Bortnovskyi, June Duvivier, Pedro
   Espinosa, Michael Lucas, Steven J. Miller, Tiancheng Pan, Arman Rysmakhanov, Iana Vranesko,
   Ren Watson, Steven Zanetti, "Properties of Multidimensional Vector Zeckendorf
   Representations", arXiv:2510.15923, https://arxiv.org/abs/2510.15923. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Fintype.Basic
public import Papers.arxiv_2510_15923.Basic

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Pi
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vector Zeckendorf Theorem, Greedy Algorithm, and Combinatorial Bijections

This module builds on `Papers.arxiv-2510.15923.Basic` to prove existence, uniqueness, and
support bounds for satisfying vector representations, validate the shifted vector greedy algorithm
(and exhibit the projection boundary at `j = J(v)`), and construct the bijections to `ℕ` and valid
binary words avoiding `1^k` under standard Lean axioms.

## Main declarations

- **Existence, uniqueness, and support bounds**: `isSatisfyingRepOf_unique`,
  `existsUnique_satisfyingRep`, `satisfyingRep`, `satisfyingRep_add_single_le`, `maxKbonacciIndex`,
  `maxKbonacciIndex_sum_le`.
- **Vector greedy algorithm and boundary**: `vecZeckendorfGreedyRaw`, `vecZeckendorfGreedy`,
  `vecZeckendorfGreedy_eq_satisfyingRep`, `vecZeckendorfGreedyRaw_eq_satisfyingRep`,
  `vecZeckendorfGreedyRaw_counterexample`.
- **Bounded-index domains and bijections**: `shiftRep`, `unshiftRep`, `vecToNat`,
  `vecToNatEquiv`, `vecToNat_bijective`, `boundedIndexSet`, `boundedIndexFinset`,
  `exactIndexFinset`, `srSummandCount`, `IsValidWord`, `ValidWord`, `wordEquiv`, `card_validWord`,
  `onesCount_wordEquiv`.

## Source correspondence

- Definitions 1.12, 1.13, 1.20, 3.5: `maxKbonacciIndex`, `vecZeckendorfGreedyRaw`,
  `vecZeckendorfGreedy`, `boundedIndexSet`, `ValidWord`.
- Theorem 1.5 and Lemmas 1.9, 1.14, 2.1, 3.2, 3.6: `existsUnique_satisfyingRep`,
  `satisfyingRep_add_single_le`, `maxKbonacciIndex_sum_le`,
  `vecZeckendorfGreedy_eq_satisfyingRep`, `vecToNat_bijective`, `wordEquiv`.

## Formalization notes

- In `arXiv:2510.15923v2` (Section 1.2 and Section 2), projecting a vector with $J(\mathbf{v}) \le
  j$ via $S_{j+1}$ maps scalar summands $x_{j+1-i}$ onto $\{1, \dots, j\}$, where $x_1 = x_2 = 1$
  collide: at $k = 3$, $\mathbf{v} = (0, 1) = \mathbf{X}_{-2}$, and $j = 2 = J(\mathbf{v})$,
  $S_3(0, 1) = 1 = x_2$ yields $\mathbf{X}_{-1} = (1, 0) \ne (0, 1)$
  (`vecZeckendorfGreedyRaw_counterexample`). Projecting via $S_{j+2}$ (`vecZeckendorfGreedy`)
  recovers $\mathrm{SR}(\mathbf{v})$ for all $j \ge J(\mathbf{v})$
  (`vecZeckendorfGreedy_eq_satisfyingRep`), while $S_{j+1}$ succeeds whenever $j > J(\mathbf{v})$
  (`vecZeckendorfGreedyRaw_eq_satisfyingRep`).
-/

public section
noncomputable section
namespace Papers.arxiv_2510_15923

/-! ### 4. Existence, Uniqueness, and Support Bounds for Satisfying Representations -/

private def reflectRep (j : ℕ) (c : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.Icc 2 (j + 1))
    (fun t => if 2 ≤ t ∧ t ≤ j + 1 then c (j + 2 - t) else 0) fun t ht => by
      by_cases h : 2 ≤ t ∧ t ≤ j + 1
      · exact Finset.mem_Icc.mpr h
      · simp [h] at ht

@[simp] private theorem reflectRep_apply (j : ℕ) (c : ℕ →₀ ℕ) (t : ℕ) :
    reflectRep j c t = if 2 ≤ t ∧ t ≤ j + 1 then c (j + 2 - t) else 0 := rfl

private def unreflectRep (j : ℕ) (d : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.Icc 1 j)
    (fun i => if 1 ≤ i ∧ i ≤ j then d (j + 2 - i) else 0) fun i hi => by
      by_cases h : 1 ≤ i ∧ i ≤ j
      · exact Finset.mem_Icc.mpr h
      · simp [h] at hi

@[simp] private theorem unreflectRep_apply (j : ℕ) (d : ℕ →₀ ℕ) (i : ℕ) :
    unreflectRep j d i = if 1 ≤ i ∧ i ≤ j then d (j + 2 - i) else 0 := rfl

private theorem unreflectRep_reflectRep {j : ℕ} {c : ℕ →₀ ℕ}
    (h1 : ∀ i ∈ c.support, 1 ≤ i) (hj : ∀ i ∈ c.support, i ≤ j) :
    unreflectRep j (reflectRep j c) = c := by
  ext i; simp only [unreflectRep_apply, reflectRep_apply]
  by_cases hi : 1 ≤ i ∧ i ≤ j
  · have ht : 2 ≤ j + 2 - i ∧ j + 2 - i ≤ j + 1 := by omega
    simp only [hi, ht, and_self, ↓reduceIte]; congr 1; omega
  · simp only [hi, ↓reduceIte]; symm; by_contra hne
    have hm := Finsupp.mem_support_iff.mpr hne; exact hi ⟨h1 i hm, hj i hm⟩

private theorem isKZeckendorfRep_reflectRep_and_supp {k j : ℕ} {c : ℕ →₀ ℕ}
    (hc : IsSatisfyingRep k c) :
    IsKZeckendorfRep k (reflectRep j c) ∧ ∀ t ∈ (reflectRep j c).support, t ≤ j + 1 := by
  have hmem : ∀ t ∈ (reflectRep j c).support, 2 ≤ t ∧ t ≤ j + 1 := fun t ht => by
    have hne := Finsupp.mem_support_iff.mp ht; rw [reflectRep_apply] at hne
    by_cases h : 2 ≤ t ∧ t ≤ j + 1
    · exact h
    · simp [h] at hne
  refine ⟨⟨fun t ht => (hmem t ht).1, fun t => ?_, fun m hm hall => ?_⟩, fun t ht => (hmem t ht).2⟩
  · rw [reflectRep_apply]; split_ifs
    · exact hc.2.1 _
    · exact Nat.zero_le _
  · have hk1 : 1 ≤ k := by
      by_contra hk0; have hk0' : k = 0 := by omega
      subst hk0'; exact hc.2.2 1 le_rfl fun _ hj => by omega
    have htop := hall (k - 1) (by omega)
    have ht_mem := hmem (m + (k - 1)) (Finsupp.mem_support_iff.mpr (by omega))
    refine hc.2.2 (j + 2 - (m + (k - 1))) (by omega) fun r hr => ?_
    have h := hall (k - 1 - r) (by omega); rw [reflectRep_apply] at h
    have hb : 2 ≤ m + (k - 1 - r) ∧ m + (k - 1 - r) ≤ j + 1 := by omega
    simp only [hb, and_self, ↓reduceIte] at h; convert h using 2; omega

private theorem kbonacciProj_eq_kZeckendorfEval_reflectRep {k j : ℕ} (hk : 2 ≤ k)
    {c : ℕ →₀ ℕ} (hc : IsSatisfyingRep k c) (hj : ∀ i ∈ c.support, i ≤ j) :
    kbonacciProj k (j + 2) (vecRepEval k c) = kZeckendorfEval k (reflectRep j c) := by
  obtain ⟨hd, hdsupp⟩ := isKZeckendorfRep_reflectRep_and_supp (j := j) hc
  have hlt := kZeckendorfEval_lt_of_supp_le hk (m := j + 1) (by omega) hd hdsupp
  have hsum : ∑ i ∈ c.support, (c i : ℤ) * kbonacci k (((j + 2 : ℕ) : ℤ) - i) =
      (kZeckendorfEval k (reflectRep j c) : ℤ) := by
    rw [coe_kZeckendorfEval hk]
    refine Finset.sum_nbij' (j + 2 - ·) (j + 2 - ·) (fun i hi => ?_) (fun t ht => ?_)
      (fun i hi => by have := hc.1 i hi; have := hj i hi; omega)
      (fun t ht => by
        have hne := Finsupp.mem_support_iff.mp ht; rw [reflectRep_apply] at hne
        by_cases hb : 2 ≤ t ∧ t ≤ j + 1
        · omega
        · simp [hb] at hne)
      (fun i hi => ?_)
    · have := hc.1 i hi; have := hj i hi
      refine Finsupp.mem_support_iff.mpr ?_; rw [reflectRep_apply]
      have hb : 2 ≤ j + 2 - i ∧ j + 2 - i ≤ j + 1 := by omega
      simp only [hb, and_self, ↓reduceIte, show j + 2 - (j + 2 - i) = i by omega]
      exact Finsupp.mem_support_iff.mp hi
    · have hne := Finsupp.mem_support_iff.mp ht; rw [reflectRep_apply] at hne
      by_cases hb : 2 ≤ t ∧ t ≤ j + 1
      · simp only [hb, and_self, ↓reduceIte] at hne; exact Finsupp.mem_support_iff.mpr hne
      · simp [hb] at hne
    · have := hc.1 i hi; have := hj i hi; rw [reflectRep_apply]
      have hb : 2 ≤ j + 2 - i ∧ j + 2 - i ≤ j + 1 := by omega
      simp only [hb, and_self, ↓reduceIte, show j + 2 - (j + 2 - i) = i by omega]
      congr 1; congr 1; omega
  have hcast : ((j + 2 : ℕ) : ℤ) = (j : ℤ) + 2 := by push_cast; ring
  rw [← hcast, kbonacciProj_vecRepEval hk, hsum, ← coe_kbonacciNat hk (j + 2)]
  exact Int.emod_eq_of_lt (by positivity) (by exact_mod_cast hlt)

private theorem unreflectRep_greedy_proj_eq {k j : ℕ} (hk : 2 ≤ k) {c : ℕ →₀ ℕ}
    (hc : IsSatisfyingRep k c) (hj : ∀ i ∈ c.support, i ≤ j) :
    unreflectRep j (kbonacciGreedy k (kbonacciProj k (j + 2) (vecRepEval k c)).toNat) = c := by
  have hp := kbonacciProj_eq_kZeckendorfEval_reflectRep hk hc hj
  obtain ⟨hd, _⟩ := isKZeckendorfRep_reflectRep_and_supp (j := j) hc
  rw [hp, Int.toNat_natCast, ← eq_kbonacciGreedy_of_isKZeckendorfRep hk hd]
  exact unreflectRep_reflectRep hc.1 hj

/-- Satisfying representations of any vector `v ∈ ℤ^{k-1}` are unique (`2 ≤ k`). -/
theorem isSatisfyingRepOf_unique {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ}
    {c₁ c₂ : ℕ →₀ ℕ} (hc₁ : IsSatisfyingRepOf k v c₁) (hc₂ : IsSatisfyingRepOf k v c₂) :
    c₁ = c₂ := by
  let j := max (c₁.support.sup id) (c₂.support.sup id)
  have hj₁ : ∀ i ∈ c₁.support, i ≤ j := fun i hi =>
    le_trans (Finset.le_sup (f := id) hi) (le_max_left _ _)
  have hj₂ : ∀ i ∈ c₂.support, i ≤ j := fun i hi =>
    le_trans (Finset.le_sup (f := id) hi) (le_max_right _ _)
  have e₁ := unreflectRep_greedy_proj_eq hk hc₁.1 hj₁
  have e₂ := unreflectRep_greedy_proj_eq hk hc₂.1 hj₂
  rw [hc₁.2] at e₁; rw [hc₂.2] at e₂; exact e₁.symm.trans e₂

/-- Normalized-state invariant for bounded-horizon borrow-carry reduction on indices `1..M+k`. -/
@[expose] def BoundedState (k M : ℕ) (d : ℕ → ℕ) : Prop :=
  (∀ i, d i ≠ 0 → 1 ≤ i ∧ i ≤ M + k) ∧ (∀ i, d i ≤ 2) ∧
  ((∀ i, d i ≤ 1) ∨
    ∃ L R, 1 ≤ L ∧ L ≤ R ∧ R ≤ M ∧ R - L + 1 ≤ k - 1 ∧
      (∀ i, d i = 2 → L ≤ i ∧ i ≤ R) ∧ (∀ t, L ≤ t → t ≤ R → 1 ≤ d t) ∧
      ((∀ i, M < i → d i = 0) ∨
        ∃ s, 1 ≤ s ∧ s < L ∧ s ≤ M ∧ d s = 0 ∧ ∀ i, M < i → s + k < i → d i = 0))

/-- Strictly decreasing potential function for terminating borrow-carry normalization. -/
def boundedPot (k M : ℕ) (d : ℕ → ℕ) : ℕ :=
  ∑ i ∈ Finset.Icc 1 (M + k), d i * (2 * (M + k + 1) - i)

/-- Vector sum represented by coefficient state `d` over indices `1..M+k`. -/
def boundedVecEval (k M : ℕ) (d : ℕ → ℕ) : Fin (k - 1) → ℤ :=
  ∑ i ∈ Finset.Icc 1 (M + k), (d i : ℤ) • kbonacciVec k (-(i : ℤ))

theorem boundedVecEval_def (k M : ℕ) (d : ℕ → ℕ) :
    boundedVecEval k M d = ∑ i ∈ Finset.Icc 1 (M + k), (d i : ℤ) • kbonacciVec k (-(i : ℤ)) := by
  rfl

private theorem zsmul_add_vec {m : ℕ} (a b : ℤ) (v : Fin m → ℤ) :
    (a + b) • v = a • v + b • v := by ext r; simp [add_mul]

private theorem sum_ite_Icc_eq {α : Type*} [AddCommMonoid α] {N a b : ℕ}
    (ha : 1 ≤ a) (hb : b ≤ N) (f : ℕ → α) :
    (∑ i ∈ Finset.Icc 1 N, if a ≤ i ∧ i ≤ b then f i else 0) = ∑ i ∈ Finset.Icc a b, f i := by
  rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ => rfl
  ext i; simp only [Finset.mem_filter, Finset.mem_Icc]; omega

private theorem sum_ite_eq_of_mem {α : Type*} [AddCommMonoid α] {N q : ℕ}
    (hq1 : 1 ≤ q) (hqN : q ≤ N) (f : ℕ → α) :
    (∑ i ∈ Finset.Icc 1 N, if i = q then f i else 0) = f q := by
  rw [Finset.sum_eq_single q]
  · simp
  · intro b _ hne; simp [hne]
  · intro hnot; exact absurd (Finset.mem_Icc.mpr ⟨hq1, hqN⟩) hnot

/-- Single carry-fold step replacing a consecutive block `m..m+k-1` of ones by index `m - 1`. -/
def foldStep (k m : ℕ) (d : ℕ → ℕ) (i : ℕ) : ℕ :=
  if 1 < m ∧ i = m - 1 then d i + 1 else if m ≤ i ∧ i < m + k then d i - 1 else d i

theorem foldStep_apply (k m : ℕ) (d : ℕ → ℕ) (i : ℕ) :
    foldStep k m d i =
      if 1 < m ∧ i = m - 1 then d i + 1 else if m ≤ i ∧ i < m + k then d i - 1 else d i := by
  rfl

theorem foldStep_add {k m : ℕ} {d : ℕ → ℕ} (hall : ∀ j < k, 1 ≤ d (m + j)) (i : ℕ) :
    foldStep k m d i + (if m ≤ i ∧ i < m + k then 1 else 0) =
      d i + (if 1 < m ∧ i = m - 1 then 1 else 0) := by
  dsimp [foldStep]; split_ifs
  all_goals try omega
  · have h := hall (i - m) (by omega); rw [show m + (i - m) = i by omega] at h; omega

theorem foldStep_boundedState {k M m : ℕ} (_hk : 2 ≤ k) (hm1 : 1 ≤ m) (hmM1 : m ≤ M + 1)
    {d : ℕ → ℕ} (hd : BoundedState k M d) (_hall : ∀ j < k, 1 ≤ d (m + j))
    (hdm1 : 1 < m → d (m - 1) = 0) : BoundedState k M (foldStep k m d) := by
  have hd'_le2 : ∀ i, foldStep k m d i ≤ 2 := fun i => by
    dsimp [foldStep]; split_ifs with h1 h2
    · rw [h1.2, hdm1 h1.1]; decide
    · exact le_trans (Nat.sub_le _ _) (hd.2.1 i)
    · exact hd.2.1 i
  refine ⟨fun i hi => ?_, hd'_le2, ?_⟩
  · dsimp [foldStep] at hi; split_ifs at hi with h1 h2
    · exact ⟨by omega, by omega⟩
    · exact hd.1 i (by omega)
    · exact hd.1 i hi
  · rcases hd.2.2 with hno2 | ⟨L, R, hL1, hLR, hRM, hlen, h2in, h1on, htail⟩
    · left; intro i; dsimp [foldStep]; split_ifs with h1 h2
      · rw [h1.2, hdm1 h1.1]
      · exact le_trans (Nat.sub_le _ _) (hno2 i)
      · exact hno2 i
    · by_cases hex2 : ∃ i, foldStep k m d i = 2
      · right
        have hm1_not : ¬ (1 < m ∧ L ≤ m - 1 ∧ m - 1 ≤ R) := fun ⟨hgt, h1, h2⟩ => by
          have := hdm1 hgt; have := h1on (m - 1) h1 h2; omega
        have h2_in' : ∀ i, foldStep k m d i = 2 → L ≤ i ∧ i ≤ R ∧ ¬ (m ≤ i ∧ i < m + k) :=
          fun i hi2 => by
            dsimp [foldStep] at hi2; split_ifs at hi2 with h1 h2
            · rw [h1.2, hdm1 h1.1] at hi2; omega
            · have := hd.2.1 i; omega
            · exact ⟨(h2in i hi2).1, (h2in i hi2).2, h2⟩
        obtain ⟨i₀, hi₀⟩ := hex2; obtain ⟨hi₀L, hi₀R, hi₀nm⟩ := h2_in' i₀ hi₀
        let L' := if m ≤ L ∧ L < m + k then m + k else L
        have hLL' : L ≤ L' := by dsimp [L']; split_ifs <;> omega
        have hL'R : L' ≤ R := by dsimp [L']; split_ifs <;> omega
        refine ⟨L', R, by omega, hL'R, hRM, by omega, fun i hi => ?_, fun t ht1 ht2 => ?_, ?_⟩
        · obtain ⟨hLi, hRi, _⟩ := h2_in' i hi; refine ⟨?_, hRi⟩; dsimp [L']; split_ifs <;> omega
        · dsimp [foldStep]
          have h1 : ¬ (1 < m ∧ t = m - 1) := by omega
          have h2 : ¬ (m ≤ t ∧ t < m + k) := by dsimp [L'] at ht1; split_ifs at ht1 <;> omega
          simp only [h1, h2, ↓reduceIte]; exact h1on t (by omega) ht2
        · rcases htail with hclean | ⟨s, hs1, hsL, hsM, hds, hsclean⟩
          · left; intro i hiM; dsimp [foldStep]; split_ifs with h1 h2
            · omega
            · exact Nat.eq_zero_of_le_zero (by rw [hclean i hiM])
            · exact hclean i hiM
          · by_cases hms : 1 < m ∧ s = m - 1
            · left; intro i hiM; dsimp [foldStep]; split_ifs with h1 h2
              · omega
              · have : d i ≤ 1 := by
                  by_contra hgt; have := hd.2.1 i; have := (h2in i (by omega)).2; omega
                omega
              · exact hsclean i hiM (by omega)
            · right; refine ⟨s, hs1, lt_of_lt_of_le hsL hLL', hsM, ?_, fun i hiM his => ?_⟩
              · dsimp [foldStep]; simp only [hms, ↓reduceIte]; split_ifs <;> omega
              · dsimp [foldStep]; split_ifs with h1 h2
                · omega
                · exact Nat.eq_zero_of_le_zero (by rw [hsclean i hiM his])
                · exact hsclean i hiM his
      · left; intro i; by_contra hgt; have := hd'_le2 i; exact hex2 ⟨i, by omega⟩

theorem foldStep_pot_lt {k M m : ℕ} (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hmM1 : m ≤ M + 1)
    {d : ℕ → ℕ} (hall : ∀ j < k, 1 ≤ d (m + j)) :
    boundedPot k M (foldStep k m d) < boundedPot k M d := by
  let w : ℕ → ℕ := fun i => 2 * (M + k + 1) - i
  have hsum_eq : boundedPot k M (foldStep k m d) +
      ∑ i ∈ Finset.Icc 1 (M + k), (if m ≤ i ∧ i < m + k then w i else 0) =
      boundedPot k M d + ∑ i ∈ Finset.Icc 1 (M + k), (if 1 < m ∧ i = m - 1 then w i else 0) := by
    simp only [boundedPot, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrArg (· * w i) (foldStep_add hall i)
    simp only [add_mul, ite_mul, one_mul, zero_mul] at h; exact h
  have hrem : (∑ i ∈ Finset.Icc 1 (M + k), if m ≤ i ∧ i < m + k then w i else 0) =
      ∑ i ∈ Finset.Icc m (m + k - 1), w i := by
    rw [show (fun i => if m ≤ i ∧ i < m + k then w i else 0) =
        (fun i => if m ≤ i ∧ i ≤ m + k - 1 then w i else 0) by
      ext i; exact if_congr ⟨by omega, by omega⟩ rfl rfl]
    exact sum_ite_Icc_eq hm1 (by omega) w
  have htwo : w m + w (m + 1) ≤ ∑ i ∈ Finset.Icc m (m + k - 1), w i := by
    have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.Icc m (m + k - 1) := fun i hi => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      simp only [Finset.mem_Icc]; rcases hi with rfl | rfl <;> omega
    simpa [Finset.sum_pair (by omega : m ≠ m + 1)] using Finset.sum_le_sum_of_subset hsub
  by_cases hm_gt : 1 < m
  · rw [hrem, show (∑ i ∈ Finset.Icc 1 (M + k), if 1 < m ∧ i = m - 1 then w i else 0) =
        w (m - 1) by simp only [hm_gt, true_and]; exact sum_ite_eq_of_mem (by omega) (by omega) w]
      at hsum_eq
    dsimp [w] at htwo hsum_eq; omega
  · rw [hrem, show (∑ i ∈ Finset.Icc 1 (M + k), if 1 < m ∧ i = m - 1 then w i else 0) = 0 by
        simp [hm_gt], add_zero] at hsum_eq
    dsimp [w] at htwo hsum_eq; omega

theorem foldStep_eval_eq {k M m : ℕ} (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hmM1 : m ≤ M + 1)
    {d : ℕ → ℕ} (hall : ∀ j < k, 1 ≤ d (m + j)) :
    boundedVecEval k M (foldStep k m d) = boundedVecEval k M d := by
  have hsum_eq : boundedVecEval k M (foldStep k m d) +
      ∑ i ∈ Finset.Icc 1 (M + k), (if m ≤ i ∧ i ≤ m + k - 1 then kbonacciVec k (-(i : ℤ)) else 0) =
      boundedVecEval k M d +
      ∑ i ∈ Finset.Icc 1 (M + k), (if 1 < m ∧ i = m - 1 then kbonacciVec k (-(i : ℤ)) else 0) := by
    simp only [boundedVecEval, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrArg (fun n : ℕ => (n : ℤ) • kbonacciVec k (-(i : ℤ))) (foldStep_add hall i)
    simp only [Nat.cast_add, zsmul_add_vec] at h; convert h using 2
    · by_cases hi : m ≤ i ∧ i < m + k
      · have hi' : m ≤ i ∧ i ≤ m + k - 1 := by omega
        simp [hi, hi']
      · have hi' : ¬ (m ≤ i ∧ i ≤ m + k - 1) := by omega
        simp [hi, hi']
    · split_ifs <;> simp
  rw [sum_ite_Icc_eq hm1 (by omega)] at hsum_eq
  have hrec_sum : ∑ i ∈ Finset.Icc m (m + k - 1), kbonacciVec k (-(i : ℤ)) =
      ∑ i ∈ Finset.Icc 1 (M + k), (if 1 < m ∧ i = m - 1 then kbonacciVec k (-(i : ℤ)) else 0) := by
    have hr := kbonacciVec_recurrence hk (-((m - 1 : ℕ) : ℤ))
    have hbij : ∑ j ∈ Finset.Icc 1 k, kbonacciVec k (-((m - 1 : ℕ) : ℤ) - j) =
        ∑ i ∈ Finset.Icc m (m + k - 1), kbonacciVec k (-(i : ℤ)) := by
      rw [show m = (m - 1) + 1 by omega, show (m - 1) + 1 + k - 1 = k + (m - 1) by omega,
        show (m - 1) + 1 = 1 + (m - 1) by omega, sum_Icc_shift]
      refine Finset.sum_congr rfl fun j hj => by congr 1; omega
    rw [← hbij, ← hr]; by_cases hm_gt : 1 < m
    · simp only [hm_gt, true_and]; rw [sum_ite_eq_of_mem (by omega) (by omega)]
    · rw [show m = 1 by omega]; simp
  rw [hrec_sum] at hsum_eq; exact add_right_cancel hsum_eq

/-- Borrow-carry telescoping step eliminating a `2` at `p` over run `a..p` (`p - a < k`). -/
def teleStep (k a p : ℕ) (d : ℕ → ℕ) (i : ℕ) : ℕ :=
  if 1 < a ∧ i = a - 1 then d i + 1
  else if a ≤ i ∧ i < p then d i - 1
  else if i = p then d i - 2
  else if a + k ≤ i ∧ i ≤ p + k then d i + 1
  else d i

theorem teleStep_apply (k a p : ℕ) (d : ℕ → ℕ) (i : ℕ) :
    teleStep k a p d i =
      if 1 < a ∧ i = a - 1 then d i + 1
      else if a ≤ i ∧ i < p then d i - 1
      else if i = p then d i - 2
      else if a + k ≤ i ∧ i ≤ p + k then d i + 1
      else d i := by rfl

theorem teleStep_add {k a p : ℕ} {d : ℕ → ℕ} (hap : a ≤ p) (hpak : p < a + k)
    (h1 : ∀ t, a ≤ t → t ≤ p → 1 ≤ d t) (hp2 : d p = 2) (i : ℕ) :
    teleStep k a p d i + (if a ≤ i ∧ i ≤ p then 1 else 0) + (if i = p then 1 else 0) =
      d i + (if 1 < a ∧ i = a - 1 then 1 else 0) + (if a + k ≤ i ∧ i ≤ p + k then 1 else 0) := by
  dsimp [teleStep]; split_ifs
  all_goals try omega
  · have := h1 i (by omega) (by omega); omega
  · subst_vars; omega

private theorem sum_kbonacciVec_telescope {k a p : ℕ} (hk : 2 ≤ k) (ha : 1 ≤ a) (hap : a ≤ p) :
    (∑ t ∈ Finset.Icc a p, kbonacciVec k (-(t : ℤ))) + kbonacciVec k (-(p : ℤ)) =
      (if 1 < a then kbonacciVec k (-((a - 1 : ℕ) : ℤ)) else 0) +
        ∑ t ∈ Finset.Icc a p, kbonacciVec k (-((t + k : ℕ) : ℤ)) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, p = a + r := ⟨p - a, by omega⟩
  induction r with
  | zero =>
    simp only [add_zero, Finset.Icc_self, Finset.sum_singleton]
    have hs := kbonacciVec_neg_sub_one_add hk (a : ℤ); rw [two_nsmul] at hs
    rw [show -((a : ℤ) + (k : ℤ)) = -((a + k : ℕ) : ℤ) by push_cast; ring] at hs
    by_cases ha1 : 1 < a
    · simp only [ha1, ↓reduceIte, ← show -((a : ℤ) - 1) = -((a - 1 : ℕ) : ℤ) by omega]
      exact hs.symm
    · have ha_eq : a = 1 := by omega
      subst ha_eq; simpa using hs.symm
  | succ r ih =>
    rw [show a + (r + 1) = a + r + 1 by omega, Icc_insert_right (by omega),
      Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
    have hs := kbonacciVec_neg_sub_one_add hk ((a + r + 1 : ℕ) : ℤ); rw [two_nsmul] at hs
    rw [show -(((a + r + 1 : ℕ) : ℤ) - 1) = -((a + r : ℕ) : ℤ) by omega,
      show -(((a + r + 1 : ℕ) : ℤ) + (k : ℤ)) = -((a + r + 1 + k : ℕ) : ℤ) by push_cast; ring] at hs
    have prev := ih (le_add_right le_rfl); ext idx
    have hp_i := congrFun prev idx; have hs_i := congrFun hs idx
    simp only [Pi.add_apply] at hp_i hs_i ⊢; linarith

theorem teleStep_boundedState {k M a p : ℕ} (hk : 2 ≤ k) (ha1 : 1 ≤ a) (hap : a ≤ p)
    (hpM : p ≤ M) (hp_len : p - a + 1 ≤ k - 1) {d : ℕ → ℕ} (hd : BoundedState k M d)
    (_ha_on : ∀ t, a ≤ t → t ≤ p → 1 ≤ d t) (hda1 : 1 < a → d (a - 1) = 0)
    (hdp : d p = 2) (h2_ap : ∀ i, d i = 2 → a ≤ i ∧ i ≤ p)
    (hd'_aboveM : ∀ i, M < i → a + k ≤ i → i ≤ p + k → d i = 0)
    (htail : (∀ i, M < i → d i = 0) ∨
      ∃ s, 1 ≤ s ∧ s < a ∧ s ≤ M ∧ d s = 0 ∧ ∀ i, M < i → s + k < i → d i = 0) :
    BoundedState k M (teleStep k a p d) := by
  have hd'_le2 : ∀ i, teleStep k a p d i ≤ 2 := fun i => by
    dsimp [teleStep]; split_ifs with h1 h2 h3 h4
    · rw [h1.2, hda1 h1.1]; decide
    · exact le_trans (Nat.sub_le _ _) (hd.2.1 i)
    · exact le_trans (Nat.sub_le _ _) (hd.2.1 i)
    · have hnot2 : d i ≠ 2 := fun hi2 => by have := (h2_ap i hi2).2; omega
      have := hd.2.1 i; omega
    · exact hd.2.1 i
  refine ⟨fun i hi => ?_, hd'_le2, ?_⟩
  · dsimp [teleStep] at hi; split_ifs at hi with h1 h2 h3 h4
    · exact ⟨by omega, by omega⟩
    · exact hd.1 i (by omega)
    · exact hd.1 i (by omega)
    · exact ⟨by omega, by omega⟩
    · exact hd.1 i hi
  · let twos' := (Finset.Icc (a + k) (p + k)).filter (fun i => teleStep k a p d i = 2)
    have h2_only : ∀ i, teleStep k a p d i = 2 → a + k ≤ i ∧ i ≤ p + k ∧ i ≤ M := fun i hi2 => by
      dsimp [teleStep] at hi2; split_ifs at hi2 with h1 h2 h3 h4
      · rw [h1.2, hda1 h1.1] at hi2; omega
      · have := hd.2.1 i; omega
      · rw [h3, hdp] at hi2; omega
      · refine ⟨h4.1, h4.2, ?_⟩
        by_contra hiM; have := hd'_aboveM i (by omega) h4.1 h4.2; omega
      · exfalso; have := h2_ap i hi2; omega
    by_cases htwos' : twos'.Nonempty
    · right
      let R' := twos'.max' htwos'
      have hR'_f := Finset.mem_filter.mp (Finset.max'_mem twos' htwos')
      obtain ⟨hR'ak, hR'pk⟩ := Finset.mem_Icc.mp hR'_f.1
      have hR'M : R' ≤ M := (h2_only R' hR'_f.2).2.2
      refine ⟨a + k, R', by omega, hR'ak, hR'M, by omega, fun i hi2 => ?_, fun t ht1 ht2 => ?_,
        Or.inr ⟨p, by omega, by omega, hpM, ?_, fun i hiM hipk => ?_⟩⟩
      · obtain ⟨hak, hpk, _⟩ := h2_only i hi2
        exact ⟨hak, Finset.le_max' twos' i
          (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hak, hpk⟩, hi2⟩)⟩
      · dsimp [teleStep]
        have h1 : ¬ (1 < a ∧ t = a - 1) := by omega
        have h2 : ¬ (a ≤ t ∧ t < p) := by omega
        have h3 : t ≠ p := by omega
        have h4 : a + k ≤ t ∧ t ≤ p + k := ⟨ht1, le_trans ht2 hR'pk⟩
        simp only [h1, h2, h3, h4, and_self, ↓reduceIte]; omega
      · dsimp [teleStep]
        have h1 : ¬ (1 < a ∧ p = a - 1) := by omega
        simp [h1, hdp]
      · dsimp [teleStep]
        have h1 : ¬ (1 < a ∧ i = a - 1) := by omega
        have h2 : ¬ (a ≤ i ∧ i < p) := by omega
        have h3 : i ≠ p := by omega
        have h4 : ¬ (a + k ≤ i ∧ i ≤ p + k) := by omega
        simp only [h1, h2, h3, h4, ↓reduceIte]
        rcases htail with hclean | ⟨s, _, _, _, _, hsclean⟩
        · exact hclean i hiM
        · exact hsclean i hiM (by omega)
    · left; intro i; by_contra hgt; have := hd'_le2 i; have hi2 : teleStep k a p d i = 2 := by omega
      obtain ⟨hak, hpk, _⟩ := h2_only i hi2
      exact htwos' ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hak, hpk⟩, hi2⟩⟩

theorem teleStep_pot_lt {k M a p : ℕ} (hk : 2 ≤ k) (ha1 : 1 ≤ a) (hap : a ≤ p)
    (hpM : p ≤ M) (hpak : p < a + k) {d : ℕ → ℕ}
    (ha_on : ∀ t, a ≤ t → t ≤ p → 1 ≤ d t) (hdp : d p = 2) :
    boundedPot k M (teleStep k a p d) < boundedPot k M d := by
  let w : ℕ → ℕ := fun i => 2 * (M + k + 1) - i
  have hsum_eq : boundedPot k M (teleStep k a p d) +
      (∑ i ∈ Finset.Icc 1 (M + k), if a ≤ i ∧ i ≤ p then w i else 0) +
      (∑ i ∈ Finset.Icc 1 (M + k), if i = p then w i else 0) =
      boundedPot k M d + (∑ i ∈ Finset.Icc 1 (M + k), if 1 < a ∧ i = a - 1 then w i else 0) +
      (∑ i ∈ Finset.Icc 1 (M + k), if a + k ≤ i ∧ i ≤ p + k then w i else 0) := by
    simp only [boundedPot, ← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrArg (· * w i) (teleStep_add hap hpak ha_on hdp i)
    simp only [add_mul, ite_mul, one_mul, zero_mul] at h; exact h
  rw [sum_ite_Icc_eq ha1 (by omega), sum_ite_eq_of_mem (by omega) (by omega),
    sum_ite_Icc_eq (by omega) (by omega)] at hsum_eq
  have hshift_w : ∑ i ∈ Finset.Icc a p, w i =
      (∑ i ∈ Finset.Icc (a + k) (p + k), w i) + (p - a + 1) * k := by
    rw [sum_Icc_shift a p k w, show (p - a + 1) * k = ∑ _t ∈ Finset.Icc a p, k by
        simp [Nat.card_Icc, show p + 1 - a = p - a + 1 by omega], ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun t ht => by have := Finset.mem_Icc.mp ht; dsimp [w]; omega
  have hpk_ge : (p - a + 1) * 2 ≤ (p - a + 1) * k := Nat.mul_le_mul_left _ hk
  by_cases ha_gt : 1 < a
  · rw [show (∑ i ∈ Finset.Icc 1 (M + k), if 1 < a ∧ i = a - 1 then w i else 0) = w (a - 1) by
        simp only [ha_gt, true_and]; exact sum_ite_eq_of_mem (by omega) (by omega) w,
      hshift_w] at hsum_eq
    dsimp [w] at hsum_eq; omega
  · rw [show (∑ i ∈ Finset.Icc 1 (M + k), if 1 < a ∧ i = a - 1 then w i else 0) = 0 by simp [ha_gt],
      hshift_w] at hsum_eq
    dsimp [w] at hsum_eq; omega

theorem teleStep_eval_eq {k M a p : ℕ} (hk : 2 ≤ k) (ha1 : 1 ≤ a) (hap : a ≤ p)
    (hpM : p ≤ M) (hpak : p < a + k) {d : ℕ → ℕ}
    (ha_on : ∀ t, a ≤ t → t ≤ p → 1 ≤ d t) (hdp : d p = 2) :
    boundedVecEval k M (teleStep k a p d) = boundedVecEval k M d := by
  have hsum_eq : boundedVecEval k M (teleStep k a p d) +
      ((∑ i ∈ Finset.Icc 1 (M + k), if a ≤ i ∧ i ≤ p then kbonacciVec k (-(i : ℤ)) else 0) +
        (∑ i ∈ Finset.Icc 1 (M + k), if i = p then kbonacciVec k (-(i : ℤ)) else 0)) =
      boundedVecEval k M d +
      ((∑ i ∈ Finset.Icc 1 (M + k), if 1 < a ∧ i = a - 1 then kbonacciVec k (-(i : ℤ)) else 0) +
        (∑ i ∈ Finset.Icc 1 (M + k),
          if a + k ≤ i ∧ i ≤ p + k then kbonacciVec k (-(i : ℤ)) else 0)) := by
    simp only [boundedVecEval, ← add_assoc, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have h := congrArg (fun n : ℕ => (n : ℤ) • kbonacciVec k (-(i : ℤ)))
      (teleStep_add hap hpak ha_on hdp i)
    simp only [Nat.cast_add, zsmul_add_vec] at h; convert h using 2 <;> (split_ifs <;> simp)
  rw [sum_ite_Icc_eq ha1 (by omega), sum_ite_eq_of_mem (by omega) (by omega),
    sum_ite_Icc_eq (by omega) (by omega), sum_Icc_shift a p k (fun i => kbonacciVec k (-(i : ℤ)))]
    at hsum_eq
  have ha_vec : (∑ i ∈ Finset.Icc 1 (M + k),
        if 1 < a ∧ i = a - 1 then kbonacciVec k (-(i : ℤ)) else 0) =
      if 1 < a then kbonacciVec k (-((a - 1 : ℕ) : ℤ)) else 0 := by
    by_cases ha_gt : 1 < a
    · simp only [ha_gt, true_and, ↓reduceIte]; exact sum_ite_eq_of_mem (by omega) (by omega) _
    · simp [ha_gt]
  rw [ha_vec, sum_kbonacciVec_telescope hk ha1 hap] at hsum_eq; exact add_right_cancel hsum_eq

theorem foldStep_sum_add_le {k M m : ℕ} (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hmM1 : m ≤ M + 1)
    {d : ℕ → ℕ} (hall : ∀ j < k, 1 ≤ d (m + j)) :
    (∑ i ∈ Finset.Icc 1 (M + k), foldStep k m d i) + (k - 1) ≤
      ∑ i ∈ Finset.Icc 1 (M + k), d i := by
  have hsum_eq : (∑ i ∈ Finset.Icc 1 (M + k), foldStep k m d i) +
      ∑ i ∈ Finset.Icc 1 (M + k), (if m ≤ i ∧ i < m + k then (1 : ℕ) else 0) =
      (∑ i ∈ Finset.Icc 1 (M + k), d i) +
      ∑ i ∈ Finset.Icc 1 (M + k), (if 1 < m ∧ i = m - 1 then (1 : ℕ) else 0) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => foldStep_add hall i
  have hrem : (∑ i ∈ Finset.Icc 1 (M + k), if m ≤ i ∧ i < m + k then (1 : ℕ) else 0) = k := by
    rw [show (fun i => if m ≤ i ∧ i < m + k then (1 : ℕ) else 0) =
        (fun i => if m ≤ i ∧ i ≤ m + k - 1 then (1 : ℕ) else 0) by
      ext i; exact if_congr ⟨by omega, by omega⟩ rfl rfl,
      sum_ite_Icc_eq hm1 (by omega) (fun _ => (1 : ℕ))]
    simp [Nat.card_Icc]; omega
  have hadd : (∑ i ∈ Finset.Icc 1 (M + k), if 1 < m ∧ i = m - 1 then (1 : ℕ) else 0) ≤ 1 := by
    by_cases hm_gt : 1 < m
    · simp only [hm_gt, true_and]
      rw [sum_ite_eq_of_mem (by omega) (by omega) (fun _ => (1 : ℕ))]
    · simp [hm_gt]
  omega

theorem foldStep_sum_le {k M m : ℕ} (hk : 2 ≤ k) (hm1 : 1 ≤ m) (hmM1 : m ≤ M + 1)
    {d : ℕ → ℕ} (hall : ∀ j < k, 1 ≤ d (m + j)) :
    ∑ i ∈ Finset.Icc 1 (M + k), foldStep k m d i ≤ ∑ i ∈ Finset.Icc 1 (M + k), d i :=
  le_trans (Nat.le_add_right _ _) (foldStep_sum_add_le hk hm1 hmM1 hall)

theorem teleStep_sum_le {k M a p : ℕ} (ha1 : 1 ≤ a) (hap : a ≤ p)
    (hpM : p ≤ M) (hpak : p < a + k) {d : ℕ → ℕ}
    (ha_on : ∀ t, a ≤ t → t ≤ p → 1 ≤ d t) (hdp : d p = 2) :
    ∑ i ∈ Finset.Icc 1 (M + k), teleStep k a p d i ≤ ∑ i ∈ Finset.Icc 1 (M + k), d i := by
  have hsum_eq : (∑ i ∈ Finset.Icc 1 (M + k), teleStep k a p d i) +
      (∑ i ∈ Finset.Icc 1 (M + k), if a ≤ i ∧ i ≤ p then (1 : ℕ) else 0) +
      (∑ i ∈ Finset.Icc 1 (M + k), if i = p then (1 : ℕ) else 0) =
      (∑ i ∈ Finset.Icc 1 (M + k), d i) +
      (∑ i ∈ Finset.Icc 1 (M + k), if 1 < a ∧ i = a - 1 then (1 : ℕ) else 0) +
      (∑ i ∈ Finset.Icc 1 (M + k), if a + k ≤ i ∧ i ≤ p + k then (1 : ℕ) else 0) := by
    simp only [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => teleStep_add hap hpak ha_on hdp i
  rw [sum_ite_Icc_eq ha1 (by omega) (fun _ => (1 : ℕ)),
    sum_ite_eq_of_mem (by omega) (by omega) (fun _ => (1 : ℕ)),
    sum_ite_Icc_eq (by omega) (by omega) (fun _ => (1 : ℕ))] at hsum_eq
  have hcard1 : ∑ _i ∈ Finset.Icc a p, (1 : ℕ) = p + 1 - a := by simp [Nat.card_Icc]
  have hcard2 : ∑ _i ∈ Finset.Icc (a + k) (p + k), (1 : ℕ) = p + 1 - a := by
    simp [Nat.card_Icc]; omega
  have hadd : (∑ i ∈ Finset.Icc 1 (M + k), if 1 < a ∧ i = a - 1 then (1 : ℕ) else 0) ≤ 1 := by
    by_cases ha_gt : 1 < a
    · simp only [ha_gt, true_and]
      rw [sum_ite_eq_of_mem (by omega) (by omega) (fun _ => (1 : ℕ))]
    · simp [ha_gt]
  rw [hcard1, hcard2] at hsum_eq; omega

private theorem boundedState_normalize {k M : ℕ} (hk : 2 ≤ k) {d : ℕ → ℕ}
    (hd : BoundedState k M d) :
    ∃ c' : ℕ →₀ ℕ, IsSatisfyingRep k c' ∧ (∀ i ∈ c'.support, i ≤ M + k) ∧
      vecRepEval k c' = boundedVecEval k M d ∧
      c'.support.card ≤ ∑ i ∈ Finset.Icc 1 (M + k), d i := by
  generalize hμ : boundedPot k M d = μ
  induction μ using Nat.strongRecOn generalizing d with
  | ind μ ih =>
    let runs := (Finset.Icc 1 (M + 1)).filter (fun m => ∀ j ∈ Finset.range k, 1 ≤ d (m + j))
    by_cases hrun : runs.Nonempty
    · have hm_mem := Finset.min'_mem runs hrun; set m := runs.min' hrun with hm_def
      have hm_f := Finset.mem_filter.mp hm_mem; obtain ⟨hm1, hmM1⟩ := Finset.mem_Icc.mp hm_f.1
      have hall : ∀ j < k, 1 ≤ d (m + j) := fun j hj => hm_f.2 j (Finset.mem_range.mpr hj)
      have hdm1 : 1 < m → d (m - 1) = 0 := fun hm_gt => by
        by_contra hne
        have hmem : m - 1 ∈ runs := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun j hj => by
            have hj' := Finset.mem_range.mp hj
            by_cases hj0 : j = 0
            · subst hj0; rw [add_zero]; omega
            · have := hall (j - 1) (by omega); rwa [show m + (j - 1) = m - 1 + j by omega] at this⟩
        have := Finset.min'_le runs (m - 1) hmem; omega
      obtain ⟨c', hc'rep, hc'supp, hc'eval, hc'card⟩ := ih _
        (hμ ▸ foldStep_pot_lt hk hm1 hmM1 hall) (foldStep_boundedState hk hm1 hmM1 hd hall hdm1) rfl
      exact ⟨c', hc'rep, hc'supp, hc'eval.trans (foldStep_eval_eq hk hm1 hmM1 hall),
        hc'card.trans (foldStep_sum_le hk hm1 hmM1 hall)⟩
    · have hno_run : ∀ m, 1 ≤ m → ¬ (∀ j < k, 1 ≤ d (m + j)) := fun m hm hall => by
        by_cases hmM : m ≤ M + 1
        · exact hrun ⟨m, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm, hmM⟩, fun j hj =>
            hall j (Finset.mem_range.mp hj)⟩⟩
        · have := hall (k - 1) (by omega); have := (hd.1 (m + (k - 1)) (by omega)).2; omega
      let twos := (Finset.Icc 1 (M + k)).filter (fun i => d i = 2)
      by_cases htwos : twos.Nonempty
      · rcases hd.2.2 with hno2 | ⟨L, R, hL1, hLR, hRM, hlen, h2in, h1on, htail⟩
        · obtain ⟨x, hx⟩ := htwos; have := hno2 x; have := (Finset.mem_filter.mp hx).2; omega
        · have hp_mem := Finset.max'_mem twos htwos; set p := twos.max' htwos with hp_def
          have hdp : d p = 2 := (Finset.mem_filter.mp hp_mem).2
          obtain ⟨hLp, hpR⟩ := h2in p hdp; have hpM : p ≤ M := le_trans hpR hRM
          let lefts := (Finset.Icc 1 p).filter (fun a => ∀ t ∈ Finset.Icc a p, 1 ≤ d t)
          have hlefts : lefts.Nonempty := ⟨L, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hL1, hLp⟩, fun t ht =>
              h1on t (Finset.mem_Icc.mp ht).1 (le_trans (Finset.mem_Icc.mp ht).2 hpR)⟩⟩
          have ha_mem := Finset.min'_mem lefts hlefts; set a := lefts.min' hlefts with ha_def
          have ha_f := Finset.mem_filter.mp ha_mem; obtain ⟨ha1, hap⟩ := Finset.mem_Icc.mp ha_f.1
          have haL : a ≤ L := Finset.min'_le lefts L (Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨hL1, hLp⟩, fun t ht =>
              h1on t (Finset.mem_Icc.mp ht).1 (le_trans (Finset.mem_Icc.mp ht).2 hpR)⟩)
          have ha_on : ∀ t, a ≤ t → t ≤ p → 1 ≤ d t := fun t ht1 ht2 =>
            ha_f.2 t (Finset.mem_Icc.mpr ⟨ht1, ht2⟩)
          have hda1 : 1 < a → d (a - 1) = 0 := fun ha_gt => by
            by_contra hne
            have hmem : a - 1 ∈ lefts := Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, fun t ht => by
                obtain ⟨ht1, ht2⟩ := Finset.mem_Icc.mp ht
                by_cases hta : t = a - 1
                · rw [hta]; omega
                · exact ha_on t (by omega) ht2⟩
            have := Finset.min'_le lefts (a - 1) hmem; omega
          have hp_len : p - a + 1 ≤ k - 1 := by
            by_contra hbig; exact hno_run a ha1 fun j hj => ha_on (a + j) (by omega) (by omega)
          have h2_ap : ∀ i, d i = 2 → a ≤ i ∧ i ≤ p := fun i hi2 =>
            ⟨le_trans haL (h2in i hi2).1, Finset.le_max' twos i (Finset.mem_filter.mpr
              ⟨Finset.mem_Icc.mpr ⟨(hd.1 i (by omega)).1, (hd.1 i (by omega)).2⟩, hi2⟩)⟩
          have htail' : (∀ i, M < i → d i = 0) ∨
              ∃ s, 1 ≤ s ∧ s < a ∧ s ≤ M ∧ d s = 0 ∧ ∀ i, M < i → s + k < i → d i = 0 := by
            rcases htail with hclean | ⟨s, hs1, hsL, hsM, hds, hsclean⟩
            · exact Or.inl hclean
            · exact Or.inr ⟨s, hs1, by by_contra hge; have := ha_on s (by omega) (by omega); omega,
                hsM, hds, hsclean⟩
          have hd'_aboveM : ∀ i, M < i → a + k ≤ i → i ≤ p + k → d i = 0 := fun i hiM hik _ => by
            rcases htail' with hclean | ⟨s, _, hsa, _, _, hsclean⟩
            · exact hclean i hiM
            · exact hsclean i hiM (by omega)
          obtain ⟨c', hc'rep, hc'supp, hc'eval, hc'card⟩ := ih _
            (hμ ▸ teleStep_pot_lt hk ha1 hap hpM (by omega) ha_on hdp)
            (teleStep_boundedState hk ha1 hap hpM hp_len hd ha_on hda1 hdp h2_ap hd'_aboveM htail')
            rfl
          exact ⟨c', hc'rep, hc'supp,
            hc'eval.trans (teleStep_eval_eq hk ha1 hap hpM (by omega) ha_on hdp),
            hc'card.trans (teleStep_sum_le ha1 hap hpM (by omega) ha_on hdp)⟩
      · have hle1 : ∀ i, d i ≤ 1 := fun i => by
          by_contra hgt; have := hd.2.1 i
          exact htwos ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr (hd.1 i (by omega)), by omega⟩⟩
        let c' : ℕ →₀ ℕ := Finsupp.onFinset (Finset.Icc 1 (M + k)) d fun i hi =>
          Finset.mem_Icc.mpr (hd.1 i hi)
        refine ⟨c', ⟨fun i hi => (hd.1 i (Finsupp.mem_support_iff.mp hi)).1, hle1,
          fun m hm hall => hno_run m hm fun j hj => by
            have := hall j hj; change d (m + j) = 1 at this; omega⟩,
          fun i hi => (hd.1 i (Finsupp.mem_support_iff.mp hi)).2, ?_, ?_⟩
        · rw [vecRepEval_def, boundedVecEval]
          refine Finset.sum_subset (fun i hi => Finset.mem_Icc.mpr (hd.1 i
            (Finsupp.mem_support_iff.mp hi))) fun i _ hni => ?_
          have hdi0 : d i = 0 := Finsupp.notMem_support_iff.mp hni
          change (d i : ℤ) • kbonacciVec k (-(i : ℤ)) = 0; rw [hdi0]; simp
        · calc
            c'.support.card = ∑ _i ∈ c'.support, 1 := by simp
            _ ≤ ∑ i ∈ c'.support, d i := Finset.sum_le_sum fun i hi => by
              have hne : d i ≠ 0 := Finsupp.mem_support_iff.mp hi
              omega
            _ ≤ ∑ i ∈ Finset.Icc 1 (M + k), d i :=
              Finset.sum_le_sum_of_subset fun i hi =>
                Finset.mem_Icc.mpr (hd.1 i (Finsupp.mem_support_iff.mp hi))

/-- Adding a single vector `X_{-p}` (`1 ≤ p ≤ M`) to a satisfying representation supported in
`{1, ..., M}` yields a satisfying representation supported in `{1, ..., M + k}` with at most
`c.support.card + 1` summands. -/
theorem exists_satisfyingRep_add_single_le_card {k M p : ℕ} (hk : 2 ≤ k) {c : ℕ →₀ ℕ}
    (hc : IsSatisfyingRep k c) (hsupp : ∀ i ∈ c.support, i ≤ M) (hp1 : 1 ≤ p) (hpM : p ≤ M) :
    ∃ c' : ℕ →₀ ℕ, IsSatisfyingRepOf k (vecRepEval k c + kbonacciVec k (-(p : ℤ))) c' ∧
      (∀ i ∈ c'.support, i ≤ M + k) ∧ c'.support.card ≤ c.support.card + 1 := by
  let d : ℕ → ℕ := fun i => c i + if i = p then 1 else 0
  have hd : BoundedState k M d := by
    refine ⟨fun i hi => ?_, fun i => ?_, ?_⟩
    · dsimp [d] at hi; by_cases hip : i = p
      · exact ⟨by omega, by omega⟩
      · simp only [hip, ↓reduceIte, add_zero] at hi
        exact ⟨hc.1 i (Finsupp.mem_support_iff.mpr hi),
          le_trans (hsupp i (Finsupp.mem_support_iff.mpr hi)) (by omega)⟩
    · dsimp [d]; have := hc.2.1 i; split_ifs <;> omega
    · by_cases hcp : c p = 1
      · right; refine ⟨p, p, hp1, le_rfl, hpM, by omega, fun i hi2 => ?_, fun t ht1 ht2 => ?_,
          Or.inl fun i hiM => ?_⟩
        · dsimp [d] at hi2; have := hc.2.1 i; split_ifs at hi2 with hip <;> omega
        · have : t = p := by omega
          subst this; dsimp [d]; simp [hcp]
        · dsimp [d]; have hip : i ≠ p := by omega
          have hci0 : c i = 0 := by
            by_contra hne; have := hsupp i (Finsupp.mem_support_iff.mpr hne); omega
          simp [hip, hci0]
      · left; intro i; dsimp [d]; have := hc.2.1 i; split_ifs with hip
        · subst hip; omega
        · omega
  obtain ⟨c', hc'rep, hc'supp, hc'eval, hc'card⟩ := boundedState_normalize hk hd
  refine ⟨c', ⟨hc'rep, hc'eval.trans ?_⟩, hc'supp, hc'card.trans ?_⟩
  · dsimp [boundedVecEval, d]
    have hsplit : (∑ i ∈ Finset.Icc 1 (M + k),
        ((c i + if i = p then 1 else 0 : ℕ) : ℤ) • kbonacciVec k (-(i : ℤ))) =
        (∑ i ∈ Finset.Icc 1 (M + k), (c i : ℤ) • kbonacciVec k (-(i : ℤ))) +
          ∑ i ∈ Finset.Icc 1 (M + k), if i = p then kbonacciVec k (-(i : ℤ)) else 0 := by
      rw [← Finset.sum_add_distrib]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Nat.cast_add, zsmul_add_vec]; congr 1; split_ifs <;> simp
    change (∑ i ∈ Finset.Icc 1 (M + k),
        ((c i + if i = p then 1 else 0 : ℕ) : ℤ) • kbonacciVec k (-(i : ℤ))) = _
    rw [hsplit, sum_ite_eq_of_mem hp1 (by omega)]; congr 1; rw [vecRepEval_def]
    symm; refine Finset.sum_subset (fun i hi => Finset.mem_Icc.mpr
      ⟨hc.1 i hi, le_trans (hsupp i hi) (by omega)⟩) fun i _ hni => ?_
    rw [Finsupp.notMem_support_iff.mp hni]; simp
  · dsimp [d]
    rw [Finset.sum_add_distrib, sum_ite_eq_of_mem hp1 (by omega) (fun _ => (1 : ℕ))]
    have hcsum : ∑ i ∈ Finset.Icc 1 (M + k), c i = c.support.card := by
      rw [← Finset.sum_subset (fun i hi => Finset.mem_Icc.mpr
        ⟨hc.1 i hi, le_trans (hsupp i hi) (by omega)⟩)
        (fun i _ hni => Finsupp.notMem_support_iff.mp hni)]
      calc
        ∑ i ∈ c.support, c i = ∑ _i ∈ c.support, 1 := Finset.sum_congr rfl fun i hi => by
          have h1 := hc.2.1 i; have hne := Finsupp.mem_support_iff.mp hi; omega
        _ = c.support.card := by simp
    omega

/-- Adding a single vector `X_{-p}` (`1 ≤ p ≤ M`) to a satisfying representation supported in
`{1, ..., M}` yields a satisfying representation supported in `{1, ..., M + k}`. -/
theorem exists_satisfyingRep_add_single_le {k M p : ℕ} (hk : 2 ≤ k) {c : ℕ →₀ ℕ}
    (hc : IsSatisfyingRep k c) (hsupp : ∀ i ∈ c.support, i ≤ M) (hp1 : 1 ≤ p) (hpM : p ≤ M) :
    ∃ c' : ℕ →₀ ℕ, IsSatisfyingRepOf k (vecRepEval k c + kbonacciVec k (-(p : ℤ))) c' ∧
      ∀ i ∈ c'.support, i ≤ M + k := by
  obtain ⟨c', hc', hc'supp, _⟩ := exists_satisfyingRep_add_single_le_card hk hc hsupp hp1 hpM
  exact ⟨c', hc', hc'supp⟩

private theorem exists_satisfyingRep_sum_Icc {k : ℕ} (hk : 2 ≤ k) :
    ∀ (N : ℕ) (n : ℕ → ℕ), (∀ r ∈ Finset.Icc 1 N, 1 ≤ n r) →
      ∃ c : ℕ →₀ ℕ,
        IsSatisfyingRepOf k (∑ r ∈ Finset.Icc 1 N, kbonacciVec k (-(n r : ℤ))) c ∧
        (1 ≤ N → ∀ i ∈ c.support, i ≤ k * (N - 1) + (Finset.Icc 1 N).sup n) := by
  intro N; induction N with
  | zero => intro _ _; exact ⟨0, ⟨isSatisfyingRep_zero (by omega), by simp⟩, fun h => by omega⟩
  | succ N ih =>
    intro n hn; by_cases hN0 : N = 0
    · subst hN0; have hn1 : 1 ≤ n 1 := hn 1 (by simp)
      refine ⟨Finsupp.single (n 1) 1, ⟨isSatisfyingRep_single hk hn1, by simp⟩, fun _ i hi => ?_⟩
      have hi_eq : i = n 1 := by
        by_contra h; exact Finsupp.mem_support_iff.mp hi (Finsupp.single_eq_of_ne h)
      rw [hi_eq]; exact le_trans (Finset.le_sup (f := n) (by simp)) (Nat.le_add_left _ _)
    · obtain ⟨c₀, hc₀, hsupp₀⟩ := ih n fun r hr => by
        have hr' := Finset.mem_Icc.mp hr
        exact hn r (Finset.mem_Icc.mpr ⟨hr'.1, by omega⟩)
      let B := k * (N - 1) + (Finset.Icc 1 (N + 1)).sup n
      have hsup_le : (Finset.Icc 1 N).sup n ≤ (Finset.Icc 1 (N + 1)).sup n := Finset.sup_mono
        fun r hr => by have hr' := Finset.mem_Icc.mp hr; exact Finset.mem_Icc.mpr ⟨hr'.1, by omega⟩
      have hnB : n (N + 1) ≤ B := le_trans
        (Finset.le_sup (f := n) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) (Nat.le_add_left _ _)
      obtain ⟨c', hc', hc'supp⟩ := exists_satisfyingRep_add_single_le hk hc₀.1
        (fun i hi => le_trans (hsupp₀ (by omega) i hi) (Nat.add_le_add_left hsup_le _))
        (hn (N + 1) (Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩)) hnB
      rw [hc₀.2] at hc'
      refine ⟨c', ⟨hc'.1, ?_⟩, fun _ i hi => ?_⟩
      · have hN1 : 1 ≤ N + 1 := by omega
        rw [Icc_insert_right hN1, Finset.sum_insert (by simp), add_comm]; exact hc'.2
      · have hle := hc'supp i hi
        have hkN : k * (N - 1) + k = k * N := by
          cases N with
          | zero => contradiction
          | succ N' => simp [Nat.mul_add]
        have hB : B + k = k * N + (Finset.Icc 1 (N + 1)).sup n := by dsimp [B]; omega
        change i ≤ k * N + (Finset.Icc 1 (N + 1)).sup n; omega

/-- Every vector `v ∈ ℤ^{k-1}` admits a unique satisfying representation (`2 ≤ k`). -/
theorem existsUnique_satisfyingRep {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    ∃! c : ℕ →₀ ℕ, IsSatisfyingRepOf k v c := by
  have hex_add_smul : ∀ (a p : ℕ) {u : Fin (k - 1) → ℤ}, 1 ≤ p → (∃ c, IsSatisfyingRepOf k u c) →
      ∃ c, IsSatisfyingRepOf k (u + (a : ℤ) • kbonacciVec k (-(p : ℤ))) c := by
    intro a p u hp ⟨c, hc⟩; induction a with
    | zero => simpa using ⟨c, hc⟩
    | succ a ih =>
      obtain ⟨ca, hca⟩ := ih
      obtain ⟨c', hc', _⟩ := exists_satisfyingRep_add_single_le hk hca.1
        (fun i hi => le_trans (Finset.le_sup (f := id) hi) (le_max_left _ p)) hp (le_max_right _ _)
      refine ⟨c', hc'.1, ?_⟩
      rw [hca.2] at hc'; rw [Nat.cast_add, Nat.cast_one, zsmul_add_vec, one_smul, ← add_assoc]
      exact hc'.2
  let b : ℕ := Finset.univ.sup fun r : Fin (k - 1) => (-v r).toNat
  let posPart : Fin (k - 1) → ℕ := fun r => (v r + b).toNat
  have hex_sum : ∀ s : Finset (Fin (k - 1)), ∃ c, IsSatisfyingRepOf k
      ((b : ℤ) • kbonacciVec k (-(k : ℤ)) +
        ∑ r ∈ s, (posPart r : ℤ) • kbonacciVec k (-((r.1 + 1 : ℕ) : ℤ))) c := by
    intro s; classical
    induction s using Finset.induction_on with
    | empty =>
      simpa using hex_add_smul b k (by omega)
        ⟨0, isSatisfyingRep_zero (by omega), vecRepEval_zero k⟩
    | insert r s hrs ih =>
      rw [Finset.sum_insert hrs, ← add_comm (∑ x ∈ s, _), ← add_assoc]
      exact hex_add_smul (posPart r) (r.1 + 1) (by omega) ih
  obtain ⟨c, hc⟩ := hex_sum Finset.univ
  have hv_eq : (b : ℤ) • kbonacciVec k (-(k : ℤ)) +
      ∑ r : Fin (k - 1), (posPart r : ℤ) • kbonacciVec k (-((r.1 + 1 : ℕ) : ℤ)) = v := by
    rw [kbonacciVec_neg_self hk]; ext r
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_apply]
    rw [Finset.sum_eq_single r]
    · rw [kbonacciVec_neg_of_mem_Icc (by omega) (by omega),
        show (⟨r.1 + 1 - 1, by omega⟩ : Fin (k - 1)) = r by exact Fin.ext (by simp),
        Pi.single_eq_same, mul_one]
      have hle : (-v r).toNat ≤ b :=
        Finset.le_sup (f := fun x : Fin (k - 1) => (-v x).toNat) (Finset.mem_univ r)
      rw [Int.toNat_of_nonneg (by omega : 0 ≤ v r + b)]; ring
    · intro q _ hqr; rw [kbonacciVec_neg_of_mem_Icc (by omega) (by omega), Pi.single_eq_of_ne]
      · ring
      · intro hEq; have hv' := congrArg Fin.val hEq; simp at hv'; exact hqr (Fin.ext hv'.symm)
    · exact fun hnot => absurd (Finset.mem_univ r) hnot
  rw [hv_eq] at hc; exact ⟨c, hc, fun c' hc' => isSatisfyingRepOf_unique hk hc' hc⟩

/-- Canonical satisfying representation `SR(v)` of a vector `v ∈ ℤ^{k-1}` (`2 ≤ k`). -/
def satisfyingRep (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : ℕ →₀ ℕ :=
  (existsUnique_satisfyingRep hk v).choose

theorem satisfyingRep_isSatisfyingRepOf {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    IsSatisfyingRepOf k v (satisfyingRep k hk v) := (existsUnique_satisfyingRep hk v).choose_spec.1

theorem satisfyingRep_isSatisfyingRep {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    IsSatisfyingRep k (satisfyingRep k hk v) := (satisfyingRep_isSatisfyingRepOf hk v).1

@[simp] theorem vecRepEval_satisfyingRep {k : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    vecRepEval k (satisfyingRep k hk v) = v := (satisfyingRep_isSatisfyingRepOf hk v).2

theorem eq_satisfyingRep_of_isSatisfyingRepOf {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ}
    {c : ℕ →₀ ℕ} (hc : IsSatisfyingRepOf k v c) : c = satisfyingRep k hk v :=
  (existsUnique_satisfyingRep hk v).choose_spec.2 c hc

@[simp] theorem satisfyingRep_zero {k : ℕ} (hk : 2 ≤ k) : satisfyingRep k hk 0 = 0 :=
  (eq_satisfyingRep_of_isSatisfyingRepOf hk
    ⟨isSatisfyingRep_zero (by omega), vecRepEval_zero k⟩).symm

@[simp] theorem satisfyingRep_kbonacciVec_neg {k i : ℕ} (hk : 2 ≤ k) (hi : 1 ≤ i) :
    satisfyingRep k hk (kbonacciVec k (-(i : ℤ))) = Finsupp.single i 1 :=
  (eq_satisfyingRep_of_isSatisfyingRepOf hk ⟨isSatisfyingRep_single hk hi, by simp⟩).symm

/-- Single-summand support bound: if `SR(v)` is supported in `{1, ..., M}` and `1 ≤ p ≤ M`, then
`SR(v + X_{-p})` is supported in `{1, ..., M + k}`. -/
theorem satisfyingRep_add_single_le {k M p : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ}
    (hsupp : ∀ i ∈ (satisfyingRep k hk v).support, i ≤ M) (hp1 : 1 ≤ p) (hpM : p ≤ M) :
    ∀ i ∈ (satisfyingRep k hk (v + kbonacciVec k (-(p : ℤ)))).support, i ≤ M + k := by
  obtain ⟨c', hc', hc'supp⟩ := exists_satisfyingRep_add_single_le hk
    (satisfyingRep_isSatisfyingRep hk v) hsupp hp1 hpM
  rw [vecRepEval_satisfyingRep] at hc'; rwa [← eq_satisfyingRep_of_isSatisfyingRepOf hk hc']

/-- Maximal $k$-bonacci index `J(v)` of the satisfying representation of `v ∈ ℤ^{k-1}`. -/
def maxKbonacciIndex (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : ℕ :=
  (satisfyingRep k hk v).support.sup id

theorem maxKbonacciIndex_def (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    maxKbonacciIndex k hk v = (satisfyingRep k hk v).support.sup id := by rfl

@[simp] theorem maxKbonacciIndex_zero {k : ℕ} (hk : 2 ≤ k) : maxKbonacciIndex k hk 0 = 0 := by
  simp [maxKbonacciIndex]

@[simp] theorem maxKbonacciIndex_le_iff {k n : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ} :
    maxKbonacciIndex k hk v ≤ n ↔ ∀ i ∈ (satisfyingRep k hk v).support, i ≤ n :=
  Finset.sup_le_iff

@[simp] theorem maxKbonacciIndex_eq_zero_iff {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ} :
    maxKbonacciIndex k hk v = 0 ↔ v = 0 := by
  refine ⟨fun h0 => ?_, fun hv => by subst hv; simp⟩
  have hle := (maxKbonacciIndex_le_iff hk).mp (le_of_eq h0)
  have hc0 : satisfyingRep k hk v = 0 := by
    ext i; by_contra hne; have hi := Finsupp.mem_support_iff.mpr hne
    have := (satisfyingRep_isSatisfyingRep hk v).1 i hi; have := hle i hi; omega
  rw [← vecRepEval_satisfyingRep hk v, hc0, vecRepEval_zero]

theorem maxKbonacciIndex_pos_iff {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ} :
    0 < maxKbonacciIndex k hk v ↔ v ≠ 0 := by
  rw [Nat.pos_iff_ne_zero, ne_eq, maxKbonacciIndex_eq_zero_iff]

private theorem sup_id_mem_of_nonempty {s : Finset ℕ} (hs : s.Nonempty) : s.sup id ∈ s := by
  classical
  induction s using Finset.induction_on with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | insert x s hxs ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · simp
    · rw [Finset.sup_insert]; change max x (s.sup id) ∈ insert x s
      rcases le_total x (s.sup id) with hle | hle
      · rw [sup_eq_right.mpr hle]; exact Finset.mem_insert_of_mem (ih hs')
      · rw [sup_eq_left.mpr hle]; exact Finset.mem_insert_self x s

theorem mem_support_maxKbonacciIndex {k : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ} (hv : v ≠ 0) :
    maxKbonacciIndex k hk v ∈ (satisfyingRep k hk v).support := by
  refine sup_id_mem_of_nonempty ?_; by_contra hemp
  rw [Finset.not_nonempty_iff_eq_empty, Finsupp.support_eq_empty] at hemp
  exact hv (by rw [← vecRepEval_satisfyingRep hk v, hemp, vecRepEval_zero])

@[simp] theorem maxKbonacciIndex_kbonacciVec_neg {k i : ℕ} (hk : 2 ≤ k) (hi : 1 ≤ i) :
    maxKbonacciIndex k hk (kbonacciVec k (-(i : ℤ))) = i := by
  refine le_antisymm ?_ ?_
  · rw [maxKbonacciIndex_le_iff hk, satisfyingRep_kbonacciVec_neg hk hi]; intro j hj
    by_cases h : j = i
    · omega
    · exact absurd (Finsupp.single_eq_of_ne h) (Finsupp.mem_support_iff.mp hj)
  · rw [maxKbonacciIndex, satisfyingRep_kbonacciVec_neg hk hi]
    exact Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr (by simp))

/-- Inductive support bound: if `v = ∑_{r=1}^N X_{-n_r}` with `N ≥ 1` and `n_r ≥ 1`, then
`J(v) ≤ k * (N - 1) + max_{1 ≤ r ≤ N} n_r`. -/
theorem maxKbonacciIndex_sum_le {k N : ℕ} (hk : 2 ≤ k) (hN : 1 ≤ N) (n : ℕ → ℕ)
    (hn : ∀ r ∈ Finset.Icc 1 N, 1 ≤ n r) :
    maxKbonacciIndex k hk (∑ r ∈ Finset.Icc 1 N, kbonacciVec k (-(n r : ℤ))) ≤
      k * (N - 1) + (Finset.Icc 1 N).sup n := by
  obtain ⟨c, hc, hsupp⟩ := exists_satisfyingRep_sum_Icc hk N n hn
  rw [maxKbonacciIndex_le_iff hk, ← eq_satisfyingRep_of_isSatisfyingRepOf hk hc]; exact hsupp hN

/-! ### 5. Vector Zeckendorf Greedy Algorithm and Projection Boundary -/

/-- Literal vector Zeckendorf greedy map projecting via `S_{j+1}(v)` and mapping scalar summands
`x_t` to vector indices `j + 1 - t`. -/
def vecZeckendorfGreedyRaw (k : ℕ) (v : Fin (k - 1) → ℤ) (j : ℕ) : ℕ →₀ ℕ :=
  unreflectRep (j - 1) (kbonacciGreedy k (kbonacciProj k ((j : ℤ) + 1) v).toNat)

@[simp] theorem vecZeckendorfGreedyRaw_apply (k : ℕ) (v : Fin (k - 1) → ℤ) (j i : ℕ) :
    vecZeckendorfGreedyRaw k v j i =
      if 1 ≤ i ∧ i ≤ j - 1 then
        kbonacciGreedy k (kbonacciProj k ((j : ℤ) + 1) v).toNat (j - 1 + 2 - i)
      else 0 := by rfl

/-- Index-shifted vector Zeckendorf greedy map projecting via `S_{j+2}(v)` and mapping scalar
summands `x_t` (`2 ≤ t ≤ j + 1`) to vector indices `j + 2 - t` (`1 ≤ i ≤ j`). -/
def vecZeckendorfGreedy (k : ℕ) (v : Fin (k - 1) → ℤ) (j : ℕ) : ℕ →₀ ℕ :=
  vecZeckendorfGreedyRaw k v (j + 1)

theorem vecZeckendorfGreedy_def (k : ℕ) (v : Fin (k - 1) → ℤ) (j : ℕ) :
    vecZeckendorfGreedy k v j = vecZeckendorfGreedyRaw k v (j + 1) := by rfl

@[simp] theorem vecZeckendorfGreedy_apply (k : ℕ) (v : Fin (k - 1) → ℤ) (j i : ℕ) :
    vecZeckendorfGreedy k v j i =
      if 1 ≤ i ∧ i ≤ j then
        kbonacciGreedy k (kbonacciProj k ((j : ℤ) + 2) v).toNat (j + 2 - i)
      else 0 := by
  rw [vecZeckendorfGreedy, vecZeckendorfGreedyRaw_apply, Nat.add_sub_cancel,
    show (((j + 1 : ℕ) : ℤ) + 1) = (j : ℤ) + 2 by push_cast; ring]

/-- For every `v ∈ ℤ^{k-1}` and every index bound `j ≥ J(v)`, the `S_{j+2}` vector Zeckendorf
greedy algorithm recovers the unique satisfying representation `SR(v)`. -/
theorem vecZeckendorfGreedy_eq_satisfyingRep {k j : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ)
    (hj : maxKbonacciIndex k hk v ≤ j) : vecZeckendorfGreedy k v j = satisfyingRep k hk v := by
  have h := unreflectRep_greedy_proj_eq hk (satisfyingRep_isSatisfyingRep hk v)
    ((maxKbonacciIndex_le_iff hk).mp hj)
  rw [vecRepEval_satisfyingRep hk v] at h
  rw [vecZeckendorfGreedy, vecZeckendorfGreedyRaw, Nat.add_sub_cancel,
    show (((j + 1 : ℕ) : ℤ) + 1) = (j : ℤ) + 2 by push_cast; ring]
  exact h

theorem vecZeckendorfGreedy_isSatisfyingRepOf {k j : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ)
    (hj : maxKbonacciIndex k hk v ≤ j) : IsSatisfyingRepOf k v (vecZeckendorfGreedy k v j) := by
  rw [vecZeckendorfGreedy_eq_satisfyingRep hk v hj]; exact satisfyingRep_isSatisfyingRepOf hk v

/-- Sharp validity of the literal `S_{j+1}` vector Zeckendorf greedy map when `J(v) < j`. -/
theorem vecZeckendorfGreedyRaw_eq_satisfyingRep {k j : ℕ} (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ)
    (hj : maxKbonacciIndex k hk v < j) :
    vecZeckendorfGreedyRaw k v j = satisfyingRep k hk v := by
  rw [show j = (j - 1) + 1 by omega, ← vecZeckendorfGreedy_def]
  exact vecZeckendorfGreedy_eq_satisfyingRep hk v (by omega)

/-- Boundary failure of `vecZeckendorfGreedyRaw` at `j = J(v)`: at `k = 3`, `v = (0, 1) = X_{-2}`,
and `j = 2 = J(v)`, `S_3(0, 1) = S_3(1, 0) = 1` gives `X_{-1} = (1, 0) ≠ (0, 1)`. -/
theorem vecZeckendorfGreedyRaw_counterexample :
    (![0, 1] : Fin 2 → ℤ) ≠ 0 ∧ maxKbonacciIndex 3 (by decide) ![0, 1] = 2 ∧
    kbonacciProj 3 3 ![0, 1] = 1 ∧ kbonacciProj 3 3 ![1, 0] = 1 ∧
    vecRepEval 3 (vecZeckendorfGreedyRaw 3 ![0, 1] 2) = ![1, 0] ∧
    ¬ IsSatisfyingRepOf 3 ![0, 1] (vecZeckendorfGreedyRaw 3 ![0, 1] 2) := by
  obtain ⟨hx1, hx2, _⟩ := kbonacciVec_three_examples
  have hv_ne : (![0, 1] : Fin 2 → ℤ) ≠ 0 := fun h => by have := congrFun h 1; norm_num at this
  have hJ : maxKbonacciIndex 3 (by decide) ![0, 1] = 2 := by
    rw [← hx2]; exact maxKbonacciIndex_kbonacciVec_neg (by decide) (by decide)
  have kb3 : kbonacci 3 3 = 2 := by
    simpa using kbonacci_add_one_eq_two_pow (k := 3) (m := 2) (by decide) (by decide) (by decide)
  have kb2 := kbonacci_two (by decide : 2 ≤ 3); have kb1 := kbonacci_one (by decide : 1 ≤ 3)
  have hp01 : kbonacciProj 3 3 ![0, 1] = 1 := by
    rw [kbonacciProj_def, kbonacciDot_def, Fin.sum_univ_two]
    change (0 * kbonacci 3 (3 - 1 - 0) + 1 * kbonacci 3 (3 - 1 - 1)) % kbonacci 3 3 = 1
    norm_num [kb1, kb2, kb3]
  have hp10 : kbonacciProj 3 3 ![1, 0] = 1 := by
    rw [kbonacciProj_def, kbonacciDot_def, Fin.sum_univ_two]
    change (1 * kbonacci 3 (3 - 1 - 0) + 0 * kbonacci 3 (3 - 1 - 1)) % kbonacci 3 3 = 1
    norm_num [kb1, kb2, kb3]
  have hg1 : kbonacciGreedy 3 1 = Finsupp.single 2 1 := by
    have hc : IsKZeckendorfRep 3 (Finsupp.single 2 1) := by
      refine ⟨fun i hi => ?_, fun i => ?_, fun m _ hall => ?_⟩
      · by_cases h : i = 2
        · omega
        · exact absurd (Finsupp.single_eq_of_ne h) (Finsupp.mem_support_iff.mp hi)
      · rw [Finsupp.single_apply]; split_ifs <;> omega
      · have h0 := hall 0 (by decide); have h1 := hall 1 (by decide)
        rw [add_zero, Finsupp.single_apply] at h0; rw [Finsupp.single_apply] at h1
        split_ifs at h0 h1; omega
    have hev : kZeckendorfEval 3 (Finsupp.single 2 1) = 1 := by
      simp [kbonacciNat_two (by decide : 2 ≤ 3)]
    have h := eq_kbonacciGreedy_of_isKZeckendorfRep (k := 3) (by decide) hc
    rw [hev] at h; exact h.symm
  have hraw : vecZeckendorfGreedyRaw 3 ![0, 1] 2 = Finsupp.single 1 1 := by
    ext i; rw [vecZeckendorfGreedyRaw_apply]
    change (if 1 ≤ i ∧ i ≤ 1 then kbonacciGreedy 3 (kbonacciProj 3 3 ![0, 1]).toNat (3 - i) else 0)
      = Finsupp.single 1 1 i
    rw [hp01]; change (if 1 ≤ i ∧ i ≤ 1 then kbonacciGreedy 3 1 (3 - i) else 0) = _
    rw [hg1, Finsupp.single_apply, Finsupp.single_apply]; split_ifs <;> omega
  have heval : vecRepEval 3 (vecZeckendorfGreedyRaw 3 ![0, 1] 2) = ![1, 0] := by
    rw [hraw, vecRepEval_single, Nat.cast_one, one_smul]; exact hx1
  refine ⟨hv_ne, hJ, hp01, hp10, heval, fun ⟨_, heq⟩ => ?_⟩
  rw [heval] at heq; have := congrFun heq 0; norm_num at this

/-! ### 6. Bounded-Index Domains and Combinatorial Bijections -/

/-- Index shift `+ 1` sending a vector representation on `≥ 1` to a scalar one on `≥ 2`. -/
def shiftRep (c : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (c.support.image (· + 1)) (fun t => if 2 ≤ t then c (t - 1) else 0) fun t ht =>
    by
      by_cases h2 : 2 ≤ t
      · simp only [h2, ↓reduceIte] at ht
        exact Finset.mem_image.mpr ⟨t - 1, Finsupp.mem_support_iff.mpr ht, by omega⟩
      · simp [h2] at ht

@[simp] theorem shiftRep_apply (c : ℕ →₀ ℕ) (t : ℕ) :
    shiftRep c t = if 2 ≤ t then c (t - 1) else 0 := by rfl

/-- Inverse index shift `- 1` sending a scalar representation on `≥ 2` to a vector one on `≥ 1`. -/
def unshiftRep (d : ℕ →₀ ℕ) : ℕ →₀ ℕ :=
  Finsupp.onFinset (d.support.image (· - 1)) (fun i => if 1 ≤ i then d (i + 1) else 0) fun i hi =>
    by
      by_cases h1 : 1 ≤ i
      · simp only [h1, ↓reduceIte] at hi
        exact Finset.mem_image.mpr ⟨i + 1, Finsupp.mem_support_iff.mpr hi, by omega⟩
      · simp [h1] at hi

@[simp] theorem unshiftRep_apply (d : ℕ →₀ ℕ) (i : ℕ) :
    unshiftRep d i = if 1 ≤ i then d (i + 1) else 0 := by rfl

private theorem unshiftRep_shiftRep {c : ℕ →₀ ℕ} (hc : ∀ i ∈ c.support, 1 ≤ i) :
    unshiftRep (shiftRep c) = c := by
  ext i; simp only [unshiftRep_apply, shiftRep_apply]
  by_cases hi : 1 ≤ i
  · simp [hi, show 2 ≤ i + 1 by omega]
  · simp only [hi, ↓reduceIte]; symm; by_contra hne
    exact hi (hc i (Finsupp.mem_support_iff.mpr hne))

private theorem shiftRep_unshiftRep {d : ℕ →₀ ℕ} (hd : ∀ t ∈ d.support, 2 ≤ t) :
    shiftRep (unshiftRep d) = d := by
  ext t; simp only [shiftRep_apply, unshiftRep_apply]
  by_cases ht : 2 ≤ t
  · simp only [ht, show 1 ≤ t - 1 by omega, ↓reduceIte]; congr 1; omega
  · simp only [ht, ↓reduceIte]; symm; by_contra hne
    exact ht (hd t (Finsupp.mem_support_iff.mpr hne))

private theorem isKZeckendorfRep_shiftRep {k : ℕ} {c : ℕ →₀ ℕ} (hc : IsSatisfyingRep k c) :
    IsKZeckendorfRep k (shiftRep c) := by
  refine ⟨fun t ht => ?_, fun t => ?_, fun m hm hall => hc.2.2 (m - 1) (by omega) fun j hj => ?_⟩
  · have hne := Finsupp.mem_support_iff.mp ht; rw [shiftRep_apply] at hne
    by_cases h2 : 2 ≤ t
    · exact h2
    · simp [h2] at hne
  · rw [shiftRep_apply]; split_ifs
    · exact hc.2.1 _
    · exact Nat.zero_le _
  · have h := hall j hj; rw [shiftRep_apply] at h; simp only [show 2 ≤ m + j by omega, ↓reduceIte]
      at h; rwa [show m + j - 1 = m - 1 + j by omega] at h

private theorem isSatisfyingRep_unshiftRep {k : ℕ} {d : ℕ →₀ ℕ} (hd : IsKZeckendorfRep k d) :
    IsSatisfyingRep k (unshiftRep d) := by
  refine ⟨fun i hi => ?_, fun i => ?_, fun m hm hall => hd.2.2 (m + 1) (by omega) fun j hj => ?_⟩
  · have hne := Finsupp.mem_support_iff.mp hi; rw [unshiftRep_apply] at hne
    by_cases h1 : 1 ≤ i
    · exact h1
    · simp [h1] at hne
  · rw [unshiftRep_apply]; split_ifs
    · exact hd.2.1 _
    · exact Nat.zero_le _
  · have h := hall j hj; rw [unshiftRep_apply] at h; simp only [show 1 ≤ m + j by omega, ↓reduceIte]
      at h; rwa [show m + j + 1 = m + 1 + j by omega] at h

/-- Bijection `f : ℤ^{k-1} → ℕ` mapping `v = ∑_{i ≥ 1} a_i X_{-i}` (`SR(v)`) to
`∑_{i ≥ 2} a_{i-1} x_i`. -/
def vecToNat (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : ℕ :=
  kZeckendorfEval k (shiftRep (satisfyingRep k hk v))

theorem vecToNat_def (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    vecToNat k hk v =
      ∑ i ∈ (satisfyingRep k hk v).support, satisfyingRep k hk v i * kbonacciNat k (i + 1) := by
  rw [vecToNat, kZeckendorfEval_def]; have hc := satisfyingRep_isSatisfyingRep hk v
  have ht2 : ∀ t ∈ (shiftRep (satisfyingRep k hk v)).support, 2 ≤ t := fun t ht => by
    have hne := Finsupp.mem_support_iff.mp ht; rw [shiftRep_apply] at hne
    by_contra h; simp [h] at hne
  refine Finset.sum_nbij' (· - 1) (· + 1) (fun t ht => ?_) (fun i hi => ?_)
    (fun t ht => by have := ht2 t ht; omega) (fun _ _ => by omega) (fun t ht => ?_)
  · have hne := Finsupp.mem_support_iff.mp ht; rw [shiftRep_apply] at hne
    simp only [ht2 t ht, ↓reduceIte] at hne; exact Finsupp.mem_support_iff.mpr hne
  · have h1 := hc.1 i hi; refine Finsupp.mem_support_iff.mpr ?_; rw [shiftRep_apply]
    simp [show 2 ≤ i + 1 by omega, Finsupp.mem_support_iff.mp hi]
  · have h2 := ht2 t ht; rw [shiftRep_apply]; simp only [h2, ↓reduceIte, kbonacciNat_def]
    rw [show t - 1 + 1 = t by omega]

/-- Equivalence `ℤ^{k-1} ≃ ℕ` induced by `vecToNat`. -/
def vecToNatEquiv (k : ℕ) (hk : 2 ≤ k) : (Fin (k - 1) → ℤ) ≃ ℕ where
  toFun := vecToNat k hk
  invFun m := vecRepEval k (unshiftRep (kbonacciGreedy k m))
  left_inv v := by
    dsimp [vecToNat]; have hc := satisfyingRep_isSatisfyingRep hk v
    rw [← eq_kbonacciGreedy_of_isKZeckendorfRep hk (isKZeckendorfRep_shiftRep hc),
      unshiftRep_shiftRep hc.1, vecRepEval_satisfyingRep]
  right_inv m := by
    dsimp [vecToNat]; obtain ⟨hg, hgeval⟩ := kbonacciGreedy_spec hk m
    have hsr : satisfyingRep k hk (vecRepEval k (unshiftRep (kbonacciGreedy k m))) =
        unshiftRep (kbonacciGreedy k m) :=
      (eq_satisfyingRep_of_isSatisfyingRepOf hk ⟨isSatisfyingRep_unshiftRep hg, rfl⟩).symm
    rw [hsr, shiftRep_unshiftRep hg.1, hgeval]

theorem vecToNat_bijective {k : ℕ} (hk : 2 ≤ k) : Function.Bijective (vecToNat k hk) :=
  (vecToNatEquiv k hk).bijective

@[simp] theorem vecToNat_lt_iff {k n : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ} :
    vecToNat k hk v < kbonacciNat k (n + 2) ↔ maxKbonacciIndex k hk v ≤ n := by
  dsimp [vecToNat]; have hc := satisfyingRep_isSatisfyingRep hk v
  rw [← supp_le_iff_kZeckendorfEval_lt hk (m := n + 1) (by omega) (isKZeckendorfRep_shiftRep hc),
    maxKbonacciIndex_le_iff hk]
  refine ⟨fun h i hi => ?_, fun h t ht => ?_⟩
  · have := hc.1 i hi
    have hmem : i + 1 ∈ (shiftRep (satisfyingRep k hk v)).support := by
      refine Finsupp.mem_support_iff.mpr ?_; rw [shiftRep_apply]
      simp [show 2 ≤ i + 1 by omega, Finsupp.mem_support_iff.mp hi]
    have := h (i + 1) hmem; omega
  · have hne := Finsupp.mem_support_iff.mp ht; rw [shiftRep_apply] at hne
    have h2 : 2 ≤ t := by by_contra h'; simp [h'] at hne
    simp only [h2, ↓reduceIte] at hne; have := h (t - 1) (Finsupp.mem_support_iff.mpr hne); omega

/-- Set `D_n = {v ∈ ℤ^{k-1} | J(v) ≤ n}` of vectors with maximal $k$-bonacci index at most `n`. -/
def boundedIndexSet (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : Set (Fin (k - 1) → ℤ) :=
  {v | maxKbonacciIndex k hk v ≤ n}

theorem boundedIndexSet_def (k : ℕ) (hk : 2 ≤ k) (n : ℕ) :
    boundedIndexSet k hk n = {v | maxKbonacciIndex k hk v ≤ n} := by rfl

theorem image_boundedIndexSet_vecToNat {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    vecToNat k hk '' boundedIndexSet k hk n = {m : ℕ | m < kbonacciNat k (n + 2)} := by
  ext m; simp only [Set.mem_image, boundedIndexSet, Set.mem_ofPred]
  refine ⟨fun ⟨v, hv, hvm⟩ => hvm ▸ (vecToNat_lt_iff hk).mpr hv, fun hm => ?_⟩
  refine ⟨(vecToNatEquiv k hk).symm m, ?_, (vecToNatEquiv k hk).apply_symm_apply m⟩
  rw [← vecToNat_lt_iff hk]; change (vecToNatEquiv k hk) ((vecToNatEquiv k hk).symm m) < _
  rwa [(vecToNatEquiv k hk).apply_symm_apply]

/-- Finite set `D_n` of vectors in `ℤ^{k-1}` with `J(v) ≤ n`. -/
def boundedIndexFinset (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : Finset (Fin (k - 1) → ℤ) :=
  (Finset.range (kbonacciNat k (n + 2))).map (vecToNatEquiv k hk).symm.toEmbedding

@[simp] theorem mem_boundedIndexFinset {k n : ℕ} (hk : 2 ≤ k) {v : Fin (k - 1) → ℤ} :
    v ∈ boundedIndexFinset k hk n ↔ maxKbonacciIndex k hk v ≤ n := by
  simp only [boundedIndexFinset, Finset.mem_map, Finset.mem_range, Equiv.coe_toEmbedding]
  refine ⟨fun ⟨m, hm, hmv⟩ => ?_, fun hv =>
    ⟨vecToNat k hk v, (vecToNat_lt_iff hk).mpr hv, (vecToNatEquiv k hk).symm_apply_apply v⟩⟩
  rw [← hmv, ← vecToNat_lt_iff hk]; change (vecToNatEquiv k hk) ((vecToNatEquiv k hk).symm m) < _
  rwa [(vecToNatEquiv k hk).apply_symm_apply]

@[simp] theorem coe_boundedIndexFinset {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (boundedIndexFinset k hk n : Set (Fin (k - 1) → ℤ)) = boundedIndexSet k hk n := by
  ext v; simp [boundedIndexSet]

@[simp] theorem card_boundedIndexFinset {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    (boundedIndexFinset k hk n).card = kbonacciNat k (n + 2) := by simp [boundedIndexFinset]

/-- Shell `D_n \ D_{n-1}` of vectors with `J(v) = n` (`n ≥ 1`). -/
def exactIndexFinset (k : ℕ) (hk : 2 ≤ k) (n : ℕ) : Finset (Fin (k - 1) → ℤ) :=
  boundedIndexFinset k hk n \ boundedIndexFinset k hk (n - 1)

@[simp] theorem mem_exactIndexFinset {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) {v : Fin (k - 1) → ℤ} :
    v ∈ exactIndexFinset k hk n ↔ maxKbonacciIndex k hk v = n := by
  simp only [exactIndexFinset, Finset.mem_sdiff, mem_boundedIndexFinset]; omega

@[simp] theorem card_exactIndexFinset {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    (exactIndexFinset k hk n).card = kbonacciNat k (n + 2) - kbonacciNat k (n + 1) := by
  rw [exactIndexFinset, Finset.card_sdiff]
  have hinter : boundedIndexFinset k hk (n - 1) ∩ boundedIndexFinset k hk n =
      boundedIndexFinset k hk (n - 1) := by
    rw [Finset.inter_eq_left]; intro v hv; rw [mem_boundedIndexFinset] at hv ⊢; omega
  rw [hinter, card_boundedIndexFinset, card_boundedIndexFinset, show n - 1 + 2 = n + 1 by omega]

/-- Number of vector summands in the satisfying representation `SR(v)`. -/
def srSummandCount (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) : ℕ :=
  (satisfyingRep k hk v).support.card

theorem srSummandCount_def (k : ℕ) (hk : 2 ≤ k) (v : Fin (k - 1) → ℤ) :
    srSummandCount k hk v = (satisfyingRep k hk v).support.card := by rfl

/-- Adding a single negative-index `k`-bonacci vector increases the satisfying-representation
summand count by at most `1`. -/
theorem srSummandCount_add_kbonacciVec_neg_le {k p : ℕ} (hk : 2 ≤ k) (hp : 1 ≤ p)
    (v : Fin (k - 1) → ℤ) :
    srSummandCount k hk (v + kbonacciVec k (-(p : ℤ))) ≤ srSummandCount k hk v + 1 := by
  let M := max (maxKbonacciIndex k hk v) p
  have hsupp : ∀ i ∈ (satisfyingRep k hk v).support, i ≤ M := fun i hi =>
    le_trans ((maxKbonacciIndex_le_iff hk).mp le_rfl i hi) (le_max_left _ _)
  obtain ⟨c', hc', _, hcard⟩ := exists_satisfyingRep_add_single_le_card hk
    (satisfyingRep_isSatisfyingRep hk v) hsupp hp (le_max_right _ _)
  rw [vecRepEval_satisfyingRep] at hc'
  have hceq := eq_satisfyingRep_of_isSatisfyingRepOf hk hc'
  rw [srSummandCount_def, srSummandCount_def, ← hceq]
  exact hcard

/-- Predicate that `w : Fin n → Fin 2` lies in `W_{n,k}` (`w_1 = 1` and no `k` consecutive `1`s). -/
def IsValidWord {n : ℕ} (k : ℕ) (w : Fin n → Fin 2) : Prop :=
  (∃ h : 0 < n, w ⟨0, h⟩ = 1) ∧
    ∀ (m : ℕ) (_ : m + k ≤ n), ¬ (∀ j : Fin k, w ⟨m + j.1, by have := j.2; omega⟩ = 1)

theorem isValidWord_iff {n k : ℕ} {w : Fin n → Fin 2} :
    IsValidWord k w ↔
      (∃ h : 0 < n, w ⟨0, h⟩ = 1) ∧
        ∀ (m : ℕ) (_ : m + k ≤ n), ¬ (∀ j : Fin k, w ⟨m + j.1, by have := j.2; omega⟩ = 1) :=
  Iff.rfl

/-- Type `W_{n,k}` of valid binary words of length `n` avoiding `1^k` with leading bit `1`. -/
abbrev ValidWord (n k : ℕ) : Type := {w : Fin n → Fin 2 // IsValidWord k w}

noncomputable instance instFintypeValidWord (n k : ℕ) : Fintype (ValidWord n k) := by
  classical exact Subtype.fintype _

/-- Number of `1`s in a binary word `w ∈ W_{n,k}`. -/
def ValidWord.onesCount {n k : ℕ} (w : ValidWord n k) : ℕ := ∑ i : Fin n, (w.1 i).1

theorem ValidWord.onesCount_def {n k : ℕ} (w : ValidWord n k) :
    w.onesCount = ∑ i : Fin n, (w.1 i).1 := by rfl

private def wordToRep {n : ℕ} (w : Fin n → Fin 2) : ℕ →₀ ℕ :=
  Finsupp.onFinset (Finset.Icc 1 n)
    (fun i => if h : 1 ≤ i ∧ i ≤ n then (w ⟨n - i, by omega⟩).1 else 0) fun i hi => by
      by_cases h : 1 ≤ i ∧ i ≤ n
      · exact Finset.mem_Icc.mpr h
      · simp [h] at hi

@[simp] private theorem wordToRep_apply {n : ℕ} (w : Fin n → Fin 2) (i : ℕ) :
    wordToRep w i = if h : 1 ≤ i ∧ i ≤ n then (w ⟨n - i, by omega⟩).1 else 0 := rfl

private theorem isSatisfyingRep_wordToRep {k n : ℕ} (hk : 2 ≤ k) (w : ValidWord n k) :
    IsSatisfyingRep k (wordToRep w.1) := by
  refine ⟨fun i hi => ?_, fun i => ?_, fun m hm hall => ?_⟩
  · have hne := Finsupp.mem_support_iff.mp hi; rw [wordToRep_apply] at hne
    by_cases h : 1 ≤ i ∧ i ≤ n
    · exact h.1
    · simp [h] at hne
  · rw [wordToRep_apply]; split_ifs with h
    · have := (w.1 ⟨n - i, by omega⟩).2; omega
    · exact Nat.zero_le _
  · have htop := hall (k - 1) (by omega); rw [wordToRep_apply] at htop
    have hmn : m + (k - 1) ≤ n := by
      by_contra h; have hb : ¬ (1 ≤ m + (k - 1) ∧ m + (k - 1) ≤ n) := by omega
      simp [hb] at htop
    refine w.2.2 (n - (m + (k - 1))) (by omega) fun j => ?_; have hjlt := j.2
    have hr := hall (k - 1 - j.1) (by omega); rw [wordToRep_apply] at hr
    have hb : 1 ≤ m + (k - 1 - j.1) ∧ m + (k - 1 - j.1) ≤ n := by omega
    simp only [hb, and_self, ↓reduceDIte] at hr
    rw [show (⟨n - (m + (k - 1 - j.1)), by omega⟩ : Fin n) =
        ⟨n - (m + (k - 1)) + j.1, by omega⟩ from Fin.ext (by dsimp; omega)] at hr
    exact Fin.ext hr

/-- Explicit bijection `D_n \ D_{n-1} ≃ W_{n,k}` sending `v = ∑_{i=1}^n c_i X_{-i}` (`c_n = 1`) to
the reversed binary word `w_t = c_{n + 1 - t}` (`0`-indexed `t ↦ c_{n - t}`). -/
def wordEquiv {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    {v : Fin (k - 1) → ℤ // v ∈ exactIndexFinset k hk n} ≃ ValidWord n k where
  toFun v :=
    ⟨fun t => if satisfyingRep k hk v.1 (n - t.1) = 1 then 1 else 0, by
      have hJ : maxKbonacciIndex k hk v.1 = n := (mem_exactIndexFinset hk hn).mp v.2
      have hv0 : v.1 ≠ 0 := (maxKbonacciIndex_pos_iff hk).mp (by omega)
      have hmem_n : n ∈ (satisfyingRep k hk v.1).support := by
        have hm := mem_support_maxKbonacciIndex hk hv0; rwa [hJ] at hm
      have hc := satisfyingRep_isSatisfyingRep hk v.1
      have hcn : satisfyingRep k hk v.1 n = 1 := by
        have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hmem_n); have := hc.2.1 n; omega
      refine ⟨⟨by omega, by simp [hcn]⟩, fun m hmk hall => ?_⟩
      refine hc.2.2 (n - m - k + 1) (by omega) fun r hr => ?_
      have hj := hall ⟨k - 1 - r, by omega⟩; simp only at hj
      split_ifs at hj with hc1
      · convert hc1 using 2; omega
      · exact absurd hj (by decide)⟩
  invFun w :=
    ⟨vecRepEval k (wordToRep w.1), by
      have hsr_eq : satisfyingRep k hk (vecRepEval k (wordToRep w.1)) = wordToRep w.1 :=
        (eq_satisfyingRep_of_isSatisfyingRepOf hk ⟨isSatisfyingRep_wordToRep hk w, rfl⟩).symm
      rw [mem_exactIndexFinset hk hn]; refine le_antisymm ?_ ?_
      · rw [maxKbonacciIndex_le_iff hk, hsr_eq]; intro i hi
        have hne := Finsupp.mem_support_iff.mp hi; rw [wordToRep_apply] at hne
        by_cases h : 1 ≤ i ∧ i ≤ n
        · exact h.2
        · simp [h] at hne
      · rw [maxKbonacciIndex, hsr_eq]
        refine Finset.le_sup (f := id) (Finsupp.mem_support_iff.mpr ?_); rw [wordToRep_apply]
        obtain ⟨h0, hw0⟩ := w.2.1; have hb : 1 ≤ n ∧ n ≤ n := ⟨hn, le_rfl⟩
        simp only [hb, and_self, ↓reduceDIte, Nat.sub_self]
        rw [show (⟨0, by omega⟩ : Fin n) = ⟨0, h0⟩ from rfl, hw0]; decide⟩
  left_inv v := by
    apply Subtype.ext; dsimp only
    have hsupp := (maxKbonacciIndex_le_iff hk).mp (le_of_eq ((mem_exactIndexFinset hk hn).mp v.2))
    have hc := satisfyingRep_isSatisfyingRep hk v.1
    suffices h : wordToRep (fun t : Fin n =>
        if satisfyingRep k hk v.1 (n - t.1) = 1 then (1 : Fin 2) else 0) =
        satisfyingRep k hk v.1 by rw [h, vecRepEval_satisfyingRep]
    ext i; rw [wordToRep_apply]; by_cases hb : 1 ≤ i ∧ i ≤ n
    · simp only [hb, and_self, ↓reduceDIte, show n - (n - i) = i by omega]
      have := hc.2.1 i; split_ifs <;> [change 1 = _; change 0 = _] <;> omega
    · simp only [hb, ↓reduceDIte]; symm; by_contra hne
      have hm := Finsupp.mem_support_iff.mpr hne; exact hb ⟨hc.1 i hm, hsupp i hm⟩
  right_inv w := by
    apply Subtype.ext; ext t; dsimp only
    have hsr_eq : satisfyingRep k hk (vecRepEval k (wordToRep w.1)) = wordToRep w.1 :=
      (eq_satisfyingRep_of_isSatisfyingRepOf hk ⟨isSatisfyingRep_wordToRep hk w, rfl⟩).symm
    rw [hsr_eq, wordToRep_apply]; have hb : 1 ≤ n - t.1 ∧ n - t.1 ≤ n := by omega
    simp only [hb, and_self, ↓reduceDIte]
    rw [show (⟨n - (n - t.1), by omega⟩ : Fin n) = t from Fin.ext (by dsimp; omega)]
    have := (w.1 t).2; split_ifs <;> [change 1 = _; change 0 = _] <;> omega

@[simp] theorem card_validWord {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n) :
    Fintype.card (ValidWord n k) = kbonacciNat k (n + 2) - kbonacciNat k (n + 1) := by
  rw [← Fintype.card_congr (wordEquiv hk hn), Fintype.card_coe, card_exactIndexFinset hk hn]

@[simp] theorem onesCount_wordEquiv {k n : ℕ} (hk : 2 ≤ k) (hn : 1 ≤ n)
    (v : {u : Fin (k - 1) → ℤ // u ∈ exactIndexFinset k hk n}) :
    (wordEquiv hk hn v).onesCount = srSummandCount k hk v.1 := by
  rw [ValidWord.onesCount_def, srSummandCount_def]
  have hsupp := (maxKbonacciIndex_le_iff hk).mp (le_of_eq ((mem_exactIndexFinset hk hn).mp v.2))
  have hc := satisfyingRep_isSatisfyingRep hk v.1
  have hval : ∀ t : Fin n, ((wordEquiv hk hn v).1 t).1 = satisfyingRep k hk v.1 (n - t.1) := by
    intro t; dsimp [wordEquiv]; have := hc.2.1 (n - t.1)
    split_ifs <;> [change 1 = _; change 0 = _] <;> omega
  simp_rw [hval]
  have hbij : ∑ t : Fin n, satisfyingRep k hk v.1 (n - t.1) =
      ∑ i ∈ Finset.Icc 1 n, satisfyingRep k hk v.1 i :=
    Finset.sum_nbij' (fun t : Fin n => n - t.1) (fun i => ⟨n - 1 - min (i - 1) (n - 1), by omega⟩)
      (fun t _ => Finset.mem_Icc.mpr ⟨by omega, by omega⟩) (fun _ _ => Finset.mem_univ _)
      (fun t _ => Fin.ext (by dsimp; omega))
      (fun i hi => by dsimp; have := Finset.mem_Icc.mp hi; omega) (fun _ _ => rfl)
  rw [hbij, ← Finset.sum_subset (fun i hi => Finset.mem_Icc.mpr ⟨hc.1 i hi, hsupp i hi⟩)
    (fun i _ hni => Finsupp.notMem_support_iff.mp hni)]
  have hc1 : ∀ i ∈ (satisfyingRep k hk v.1).support, satisfyingRep k hk v.1 i = 1 := fun i hi => by
    have := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hi); have := hc.2.1 i; omega
  rw [Finset.sum_congr rfl hc1, Finset.sum_const, smul_eq_mul, mul_one]

end Papers.arxiv_2510_15923

end
