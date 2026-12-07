module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sixtus Dakurah, "Topologically Invariant
   Permutation Test", arXiv:2511.06153 (v2), https://arxiv.org/abs/2511.06153v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_06153.Defs
public import Papers.arxiv_2511_06153.WassersteinBarcodes
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Topologically Invariant Permutation Test (`arXiv:2511.06153v2`)

This module formalizes the topological permutation test framework for two-sample network
inference using 0D birth barcodes and 1D death barcodes (`arXiv:2511.06153v2`, Section 2.4,
Equations `(15)`–`(20)`):

1. **Within-Group Loss, Between-Group Loss, and Test Statistic (`Eq. (18)–(20)`)**: Equivalent
   all-pairs and unordered-pair (`Finset.powersetCard 2`) representations of `withinGroupLoss`,
   nonnegativity, strict positivity under distinct barcodes, group-swap symmetry, and invariance
   under independent within-group permutations `(σB₁, σB₂)` of 0D birth barcodes and `(σD₁, σD₂)`
   of 1D death barcodes.
2. **Topologically Invariant Resampling & Null Hypothesis `H_0` (`Eq. (15)`)**: Independent
   resampling `(τB, τD) ∈ S_{n₁+n₂} × S_{n₁+n₂}` of pooled 0D and 1D barcodes, preservation of
   pooled barcode multisets, within-group block-diagonal embeddings `withinGroupPerm`, and the
   pooled group null hypothesis `PooledNullHypothesis` implying zero pairwise topological loss.
3. **Bridge to `ProbabilityTheory.randomizationPValue` & Exact Type I Error Control**:
   Identification of `permPValue` with `ProbabilityTheory.randomizationPValue` under
   `BarcodeResampleGroup n₁ n₂`, within-group invariance of `permPValue`, finite-sample Type I error
   control `P.real {ω | permPValue n₁ n₂ (ξ ω) (ζ ω) ≤ α} ≤ α` under any group-invariant law
   `ProbabilityTheory.IsGroupInvariantLaw`, specialization to exchangeable / i.i.d. product null
   laws `P₀`, and finite-sample weight control `permPValue_level_control`.

All declarations are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_06153

open MeasureTheory
open scoped ENNReal ProbabilityTheory

/-! ### 1. Within-Group Loss, Between-Group Loss, and Test Statistic -/

/-- For any symmetric zero-diagonal kernel on `Fin n`, the sum over all ordered pairs `(i, j)`
is twice the sum over strictly increasing pairs `i < j`. -/
private theorem sum_pairs_eq_two_mul_sum_Ioi {n : ℕ} (f : Fin n → Fin n → ℝ)
    (h_symm : ∀ i j, f i j = f j i) (h_diag : ∀ i, f i i = 0) :
    ∑ i : Fin n, ∑ j : Fin n, f i j = 2 * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f i j := by
  have h_row : ∀ i : Fin n,
      ∑ j : Fin n, f i j = (∑ j ∈ Finset.Iio i, f i j) + (∑ j ∈ Finset.Ioi i, f i j) := by
    intro i
    have h_univ : (Finset.univ : Finset (Fin n)) = insert i (Finset.Iio i ∪ Finset.Ioi i) := by
      ext j
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_union, Finset.mem_Iio,
        Finset.mem_Ioi, true_iff]
      rcases lt_trichotomy j i with hlt | heq | hgt
      · exact Or.inr (Or.inl hlt)
      · exact Or.inl heq
      · exact Or.inr (Or.inr hgt)
    have h_not_mem : i ∉ Finset.Iio i ∪ Finset.Ioi i := by simp
    have h_disj : Disjoint (Finset.Iio i) (Finset.Ioi i) := by
      rw [Finset.disjoint_left]
      intro j hj1 hj2
      simp only [Finset.mem_Iio, Finset.mem_Ioi] at hj1 hj2
      exact lt_asymm hj1 hj2
    rw [h_univ, Finset.sum_insert h_not_mem, Finset.sum_union h_disj, h_diag i, zero_add]
  have h_swap : ∑ i : Fin n, ∑ j ∈ Finset.Iio i, f i j =
      ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f i j := by
    have h_iio : ∀ i : Fin n,
        ∑ j ∈ Finset.Iio i, f i j = ∑ j : Fin n, if j < i then f i j else 0 := fun i ↦ by
      rw [← Finset.sum_filter]; congr 1; ext j; simp
    have h_ioi : ∀ j : Fin n,
        ∑ i ∈ Finset.Ioi j, f j i = ∑ i : Fin n, if j < i then f j i else 0 := fun j ↦ by
      rw [← Finset.sum_filter]; congr 1; ext i; simp
    calc ∑ i : Fin n, ∑ j ∈ Finset.Iio i, f i j
      _ = ∑ i : Fin n, ∑ j : Fin n, if j < i then f i j else 0 :=
        Finset.sum_congr rfl fun i _ ↦ h_iio i
      _ = ∑ j : Fin n, ∑ i : Fin n, if j < i then f j i else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
        by_cases hji : j < i <;> simp [hji, h_symm]
      _ = ∑ j : Fin n, ∑ i ∈ Finset.Ioi j, f j i :=
        Finset.sum_congr rfl fun j _ ↦ (h_ioi j).symm
  calc ∑ i : Fin n, ∑ j : Fin n, f i j
    _ = ∑ i : Fin n, ((∑ j ∈ Finset.Iio i, f i j) + (∑ j ∈ Finset.Ioi i, f i j)) :=
      Finset.sum_congr rfl fun i _ ↦ h_row i
    _ = (∑ i : Fin n, ∑ j ∈ Finset.Iio i, f i j) + (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f i j) :=
      Finset.sum_add_distrib
    _ = 2 * ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f i j := by rw [h_swap]; ring

/-- Equivalent all-pairs representation of `withinGroupLoss` (`Eq. (18)`): the numerator equals
`(1 / 2)` times the sum over all ordered within-group pairs `(i, j)`. -/
theorem withinGroupLoss_eq_half_all_pairs {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁) :
    withinGroupLoss N₁ N₂ =
      ((1 / 2 : ℝ) * ((∑ i : Fin n₁, ∑ j : Fin n₁, topologicalLoss (N₁ i) (N₁ j)) +
        (∑ i : Fin n₂, ∑ j : Fin n₂, topologicalLoss (N₂ i) (N₂ j)))) /
        ((Nat.choose n₁ 2 + Nat.choose n₂ 2 : ℕ) : ℝ) := by
  have h1 := sum_pairs_eq_two_mul_sum_Ioi (fun i j ↦ topologicalLoss (N₁ i) (N₁ j))
    (fun i j ↦ topologicalLoss_comm (N₁ i) (N₁ j)) (fun i ↦ topologicalLoss_self (N₁ i))
  have h2 := sum_pairs_eq_two_mul_sum_Ioi (fun i j ↦ topologicalLoss (N₂ i) (N₂ j))
    (fun i j ↦ topologicalLoss_comm (N₂ i) (N₂ j)) (fun i ↦ topologicalLoss_self (N₂ i))
  rw [withinGroupLoss_apply, h1, h2]
  ring

private theorem sum_Ioi_eq_sum_powersetCard_two {n : ℕ} (f : Fin n → Fin n → ℝ)
    (h_symm : ∀ i j, f i j = f j i) (h_diag : ∀ i, f i i = 0) :
    ∑ i : Fin n, ∑ j ∈ Finset.Ioi i, f i j =
      ∑ s ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n)),
        (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, f i j := by
  rw [Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ ↦ ({p.1, p.2} : Finset (Fin n))) ?_ ?_ ?_ ?_
  · intro p hp
    have hij : p.1 ≠ p.2 := (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).2).ne
    simp [Finset.mem_powersetCard, Finset.card_pair hij]
  · intro p₁ hp₁ p₂ hp₂ h_eq
    have h1 : p₁.1 < p₁.2 := Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp₁).2
    have h2 : p₂.1 < p₂.2 := Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp₂).2
    have hm1 : p₁.1 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) := h_eq ▸ Finset.mem_insert_self _ _
    have hm2 : p₂.1 ∈ ({p₁.1, p₁.2} : Finset (Fin n)) := h_eq.symm ▸ Finset.mem_insert_self _ _
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm1 hm2
    have hfst : p₁.1 = p₂.1 := by
      rcases hm1 with h | h
      · exact h
      · rcases hm2 with h' | h'
        · exact h'.symm
        · exact absurd ((h1.trans_eq h'.symm).trans (h2.trans_eq h.symm)) (lt_irrefl _)
    have hj1 : p₁.2 ∈ ({p₂.1, p₂.2} : Finset (Fin n)) :=
      h_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    simp only [Finset.mem_insert, Finset.mem_singleton, ← hfst] at hj1
    have hsnd : p₁.2 = p₂.2 := by
      rcases hj1 with h | h
      · exact absurd h h1.ne'
      · exact h
    cases p₁ with | mk i₁ j₁ =>
    cases p₂ with | mk i₂ j₂ =>
    dsimp only at hfst hsnd
    subst hfst; subst hsnd; rfl
  · intro s hs
    rw [Finset.mem_powersetCard, Finset.card_eq_two] at hs
    rcases hs with ⟨_, a, b, hab, rfl⟩
    rcases lt_or_gt_of_ne hab with hlt | hgt
    · exact ⟨⟨a, b⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hlt⟩, rfl⟩
    · exact ⟨⟨b, a⟩, Finset.mem_sigma.mpr ⟨Finset.mem_univ _, Finset.mem_Ioi.mpr hgt⟩,
        Finset.pair_comm b a⟩
  · intro p hp
    have hij : p.1 ≠ p.2 := (Finset.mem_Ioi.mp (Finset.mem_sigma.mp hp).2).ne
    simp only [Finset.sum_pair hij, h_diag, h_symm p.2 p.1]
    ring

/-- Equivalent unordered-pairs representation of `withinGroupLoss` (`Eq. (18)`), summing over all
`2`-element subsets in `Finset.powersetCard 2 Finset.univ`. -/
theorem withinGroupLoss_eq_unordered_pairs {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁) :
    withinGroupLoss N₁ N₂ =
      ((∑ s ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n₁)),
          (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, topologicalLoss (N₁ i) (N₁ j)) +
        (∑ s ∈ Finset.powersetCard 2 (Finset.univ : Finset (Fin n₂)),
          (1 / 2 : ℝ) * ∑ i ∈ s, ∑ j ∈ s, topologicalLoss (N₂ i) (N₂ j))) /
        ((Nat.choose n₁ 2 + Nat.choose n₂ 2 : ℕ) : ℝ) := by
  have h1 := sum_Ioi_eq_sum_powersetCard_two (fun i j ↦ topologicalLoss (N₁ i) (N₁ j))
    (fun i j ↦ topologicalLoss_comm (N₁ i) (N₁ j)) (fun i ↦ topologicalLoss_self (N₁ i))
  have h2 := sum_Ioi_eq_sum_powersetCard_two (fun i j ↦ topologicalLoss (N₂ i) (N₂ j))
    (fun i j ↦ topologicalLoss_comm (N₂ i) (N₂ j)) (fun i ↦ topologicalLoss_self (N₂ i))
  rw [withinGroupLoss_apply, h1, h2]

theorem withinGroupLoss_nonneg {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁) :
    0 ≤ withinGroupLoss N₁ N₂ := by
  rw [withinGroupLoss_apply]
  refine div_nonneg (add_nonneg ?_ ?_) (Nat.cast_nonneg _)
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ topologicalLoss_nonneg _ _
  · exact Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ topologicalLoss_nonneg _ _

theorem betweenGroupLoss_nonneg {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁) :
    0 ≤ betweenGroupLoss N₁ N₂ := by
  rw [betweenGroupLoss_apply]
  exact div_nonneg
    (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ topologicalLoss_nonneg _ _)
    (Nat.cast_nonneg _)

theorem testStatistic_nonneg {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁) :
    0 ≤ testStatistic N₁ N₂ := by
  rw [testStatistic_apply]
  exact div_nonneg (betweenGroupLoss_nonneg N₁ N₂) (withinGroupLoss_nonneg N₁ N₂)

private theorem sum_Ioi_topologicalLoss_pos_of_ne {n q₀ q₁ : ℕ}
    (N : Fin n → NetworkBarcode q₀ q₁) (h : ∃ i j : Fin n, i ≠ j ∧ N i ≠ N j) :
    0 < (∑ i : Fin n, ∑ j ∈ Finset.Ioi i, topologicalLoss (N i) (N j)) ∧ 2 ≤ n := by
  rcases h with ⟨i, j, hij, hN⟩
  have h2 : 2 ≤ n := by
    have hcard : 2 ≤ Fintype.card (Fin n) :=
      Finset.one_lt_card.mpr ⟨i, Finset.mem_univ i, j, Finset.mem_univ j, hij⟩
    simpa using hcard
  have hpos_pair : ∀ {a b : Fin n}, a < b → N a ≠ N b →
      0 < ∑ u : Fin n, ∑ v ∈ Finset.Ioi u, topologicalLoss (N u) (N v) := by
    intro a b hab hNab
    have hterm : 0 < topologicalLoss (N a) (N b) :=
      lt_of_le_of_ne (topologicalLoss_nonneg _ _)
        (Ne.symm ((topologicalLoss_eq_zero_iff _ _).not.mpr hNab))
    have hinner : 0 < ∑ v ∈ Finset.Ioi a, topologicalLoss (N a) (N v) :=
      lt_of_lt_of_le hterm
        (Finset.single_le_sum (fun _ _ ↦ topologicalLoss_nonneg _ _) (Finset.mem_Ioi.mpr hab))
    exact lt_of_lt_of_le hinner
      (Finset.single_le_sum
        (f := fun u : Fin n ↦ ∑ v ∈ Finset.Ioi u, topologicalLoss (N u) (N v))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ topologicalLoss_nonneg _ _) (Finset.mem_univ a))
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact ⟨hpos_pair hlt hN, h2⟩
  · exact ⟨hpos_pair hgt hN.symm, h2⟩

/-- Strict positivity of `withinGroupLoss` whenever at least one group contains two distinct
network persistence summaries. -/
theorem withinGroupLoss_pos_of_ne {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁)
    (h : (∃ i j : Fin n₁, i ≠ j ∧ N₁ i ≠ N₁ j) ∨
      (∃ i j : Fin n₂, i ≠ j ∧ N₂ i ≠ N₂ j)) :
    0 < withinGroupLoss N₁ N₂ := by
  rw [withinGroupLoss_apply]
  have hs1 : 0 ≤ ∑ i : Fin n₁, ∑ j ∈ Finset.Ioi i, topologicalLoss (N₁ i) (N₁ j) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ topologicalLoss_nonneg _ _
  have hs2 : 0 ≤ ∑ i : Fin n₂, ∑ j ∈ Finset.Ioi i, topologicalLoss (N₂ i) (N₂ j) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ topologicalLoss_nonneg _ _
  rcases h with h1 | h2
  · obtain ⟨hnum, hn1⟩ := sum_Ioi_topologicalLoss_pos_of_ne N₁ h1
    have hch : 0 < Nat.choose n₁ 2 := Nat.choose_pos hn1
    have hden : 0 < Nat.choose n₁ 2 + Nat.choose n₂ 2 := by omega
    exact div_pos (by linarith) (by exact_mod_cast hden)
  · obtain ⟨hnum, hn2⟩ := sum_Ioi_topologicalLoss_pos_of_ne N₂ h2
    have hch : 0 < Nat.choose n₂ 2 := Nat.choose_pos hn2
    have hden : 0 < Nat.choose n₁ 2 + Nat.choose n₂ 2 := by omega
    exact div_pos (by linarith) (by exact_mod_cast hden)

/-- Strict positivity of `betweenGroupLoss` whenever the two groups contain at least one pair of
distinct network persistence summaries. -/
theorem betweenGroupLoss_pos_of_ne {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁)
    (h : ∃ (i : Fin n₁) (j : Fin n₂), N₁ i ≠ N₂ j) :
    0 < betweenGroupLoss N₁ N₂ := by
  rcases h with ⟨i, j, hij⟩
  rw [betweenGroupLoss_apply]
  have hterm : 0 < topologicalLoss (N₁ i) (N₂ j) :=
    lt_of_le_of_ne (topologicalLoss_nonneg _ _)
      (Ne.symm ((topologicalLoss_eq_zero_iff _ _).not.mpr hij))
  have hinner : 0 < ∑ v : Fin n₂, topologicalLoss (N₁ i) (N₂ v) :=
    lt_of_lt_of_le hterm
      (Finset.single_le_sum (fun _ _ ↦ topologicalLoss_nonneg _ _) (Finset.mem_univ j))
  have hnum : 0 < ∑ u : Fin n₁, ∑ v : Fin n₂, topologicalLoss (N₁ u) (N₂ v) :=
    lt_of_lt_of_le hinner
      (Finset.single_le_sum
        (f := fun u : Fin n₁ ↦ ∑ v : Fin n₂, topologicalLoss (N₁ u) (N₂ v))
        (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ topologicalLoss_nonneg _ _) (Finset.mem_univ i))
  have hden : 0 < n₁ * n₂ := Nat.mul_pos i.pos j.pos
  exact div_pos hnum (by exact_mod_cast hden)

/-- Strict positivity of `testStatistic` when both between-group and within-group distinct
network pairs exist. -/
theorem testStatistic_pos_of_ne {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁)
    (hB : ∃ (i : Fin n₁) (j : Fin n₂), N₁ i ≠ N₂ j)
    (hW : (∃ i j : Fin n₁, i ≠ j ∧ N₁ i ≠ N₁ j) ∨
      (∃ i j : Fin n₂, i ≠ j ∧ N₂ i ≠ N₂ j)) :
    0 < testStatistic N₁ N₂ := by
  rw [testStatistic_apply]
  exact div_pos (betweenGroupLoss_pos_of_ne N₁ N₂ hB) (withinGroupLoss_pos_of_ne N₁ N₂ hW)

theorem withinGroupLoss_comm {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁) :
    withinGroupLoss N₁ N₂ = withinGroupLoss N₂ N₁ := by
  simp only [withinGroupLoss_apply, Nat.cast_add]
  rw [add_comm (∑ i : Fin n₁, _), add_comm (Nat.choose n₁ 2 : ℝ)]

theorem betweenGroupLoss_comm {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁) :
    betweenGroupLoss N₁ N₂ = betweenGroupLoss N₂ N₁ := by
  simp only [betweenGroupLoss_apply]
  rw [Finset.sum_comm, Nat.mul_comm n₁ n₂]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
  exact topologicalLoss_comm (N₁ i) (N₂ j)

theorem testStatistic_comm {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁) :
    testStatistic N₁ N₂ = testStatistic N₂ N₁ := by
  rw [testStatistic_apply, betweenGroupLoss_comm, withinGroupLoss_comm, ← testStatistic_apply]

/-- Independent within-group permutations `(σB₁, σB₂)` of 0D birth barcodes and `(σD₁, σD₂)` of
1D death barcodes leave `withinGroupLoss` invariant. -/
theorem withinGroupLoss_birth_death_perm_invariant {n₁ n₂ q₀ q₁ : ℕ}
    (B₁ : Fin n₁ → SortedBarcode q₀) (D₁ : Fin n₁ → SortedBarcode q₁)
    (B₂ : Fin n₂ → SortedBarcode q₀) (D₂ : Fin n₂ → SortedBarcode q₁)
    (σB₁ σD₁ : Equiv.Perm (Fin n₁)) (σB₂ σD₂ : Equiv.Perm (Fin n₂)) :
    withinGroupLoss
        (fun i ↦ (B₁ (σB₁ i), D₁ (σD₁ i))) (fun j ↦ (B₂ (σB₂ j), D₂ (σD₂ j))) =
      withinGroupLoss (fun i ↦ (B₁ i, D₁ i)) (fun j ↦ (B₂ j, D₂ j)) := by
  rw [withinGroupLoss_eq_half_all_pairs, withinGroupLoss_eq_half_all_pairs]
  have h_inv_group : ∀ {n m : ℕ} (X : Fin n → SortedBarcode m) (σ : Equiv.Perm (Fin n)),
      ∑ i : Fin n, ∑ j : Fin n, wassersteinSq (X (σ i)) (X (σ j)) =
        ∑ i : Fin n, ∑ j : Fin n, wassersteinSq (X i) (X j) := by
    intro n m X σ
    rw [Equiv.sum_comp σ (fun a ↦ ∑ j : Fin n, wassersteinSq (X a) (X (σ j)))]
    exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σ (fun b ↦ wassersteinSq (X i) (X b))
  have h1 : ∑ i : Fin n₁, ∑ j : Fin n₁,
        topologicalLoss (B₁ (σB₁ i), D₁ (σD₁ i)) (B₁ (σB₁ j), D₁ (σD₁ j)) =
      ∑ i : Fin n₁, ∑ j : Fin n₁, topologicalLoss (B₁ i, D₁ i) (B₁ j, D₁ j) := by
    simp only [topologicalLoss_apply, Finset.sum_add_distrib]
    rw [h_inv_group B₁ σB₁, h_inv_group D₁ σD₁]
  have h2 : ∑ i : Fin n₂, ∑ j : Fin n₂,
        topologicalLoss (B₂ (σB₂ i), D₂ (σD₂ i)) (B₂ (σB₂ j), D₂ (σD₂ j)) =
      ∑ i : Fin n₂, ∑ j : Fin n₂, topologicalLoss (B₂ i, D₂ i) (B₂ j, D₂ j) := by
    simp only [topologicalLoss_apply, Finset.sum_add_distrib]
    rw [h_inv_group B₂ σB₂, h_inv_group D₂ σD₂]
  rw [h1, h2]

/-- Independent within-group permutations `(σB₁, σB₂)` of 0D birth barcodes and `(σD₁, σD₂)` of
1D death barcodes leave `betweenGroupLoss` invariant. -/
theorem betweenGroupLoss_birth_death_perm_invariant {n₁ n₂ q₀ q₁ : ℕ}
    (B₁ : Fin n₁ → SortedBarcode q₀) (D₁ : Fin n₁ → SortedBarcode q₁)
    (B₂ : Fin n₂ → SortedBarcode q₀) (D₂ : Fin n₂ → SortedBarcode q₁)
    (σB₁ σD₁ : Equiv.Perm (Fin n₁)) (σB₂ σD₂ : Equiv.Perm (Fin n₂)) :
    betweenGroupLoss
        (fun i ↦ (B₁ (σB₁ i), D₁ (σD₁ i))) (fun j ↦ (B₂ (σB₂ j), D₂ (σD₂ j))) =
      betweenGroupLoss (fun i ↦ (B₁ i, D₁ i)) (fun j ↦ (B₂ j, D₂ j)) := by
  simp only [betweenGroupLoss_apply, topologicalLoss_apply, Finset.sum_add_distrib]
  have hB : ∑ i : Fin n₁, ∑ j : Fin n₂, wassersteinSq (B₁ (σB₁ i)) (B₂ (σB₂ j)) =
      ∑ i : Fin n₁, ∑ j : Fin n₂, wassersteinSq (B₁ i) (B₂ j) := by
    rw [Equiv.sum_comp σB₁ (fun a ↦ ∑ j : Fin n₂, wassersteinSq (B₁ a) (B₂ (σB₂ j)))]
    exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σB₂ (fun b ↦ wassersteinSq (B₁ i) (B₂ b))
  have hD : ∑ i : Fin n₁, ∑ j : Fin n₂, wassersteinSq (D₁ (σD₁ i)) (D₂ (σD₂ j)) =
      ∑ i : Fin n₁, ∑ j : Fin n₂, wassersteinSq (D₁ i) (D₂ j) := by
    rw [Equiv.sum_comp σD₁ (fun a ↦ ∑ j : Fin n₂, wassersteinSq (D₁ a) (D₂ (σD₂ j)))]
    exact Finset.sum_congr rfl fun i _ ↦ Equiv.sum_comp σD₂ (fun b ↦ wassersteinSq (D₁ i) (D₂ b))
  rw [hB, hD]

/-- Independent within-group permutations `(σB₁, σB₂)` of 0D birth barcodes and `(σD₁, σD₂)` of
1D death barcodes leave `testStatistic` invariant. -/
theorem testStatistic_birth_death_perm_invariant {n₁ n₂ q₀ q₁ : ℕ}
    (B₁ : Fin n₁ → SortedBarcode q₀) (D₁ : Fin n₁ → SortedBarcode q₁)
    (B₂ : Fin n₂ → SortedBarcode q₀) (D₂ : Fin n₂ → SortedBarcode q₁)
    (σB₁ σD₁ : Equiv.Perm (Fin n₁)) (σB₂ σD₂ : Equiv.Perm (Fin n₂)) :
    testStatistic
        (fun i ↦ (B₁ (σB₁ i), D₁ (σD₁ i))) (fun j ↦ (B₂ (σB₂ j), D₂ (σD₂ j))) =
      testStatistic (fun i ↦ (B₁ i, D₁ i)) (fun j ↦ (B₂ j, D₂ j)) := by
  rw [testStatistic_apply, betweenGroupLoss_birth_death_perm_invariant,
    withinGroupLoss_birth_death_perm_invariant, ← testStatistic_apply]

/-- Within-group permutation invariance of `withinGroupLoss` under `S_{n₁} × S_{n₂}`. -/
theorem withinGroupLoss_perm_invariant {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁)
    (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) :
    withinGroupLoss (N₁ ∘ σ₁) (N₂ ∘ σ₂) = withinGroupLoss N₁ N₂ :=
  withinGroupLoss_birth_death_perm_invariant
    (fun i ↦ (N₁ i).1) (fun i ↦ (N₁ i).2) (fun j ↦ (N₂ j).1) (fun j ↦ (N₂ j).2)
    σ₁ σ₁ σ₂ σ₂

/-- Within-group permutation invariance of `betweenGroupLoss` under `S_{n₁} × S_{n₂}`. -/
theorem betweenGroupLoss_perm_invariant {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁)
    (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) :
    betweenGroupLoss (N₁ ∘ σ₁) (N₂ ∘ σ₂) = betweenGroupLoss N₁ N₂ :=
  betweenGroupLoss_birth_death_perm_invariant
    (fun i ↦ (N₁ i).1) (fun i ↦ (N₁ i).2) (fun j ↦ (N₂ j).1) (fun j ↦ (N₂ j).2)
    σ₁ σ₁ σ₂ σ₂

/-- Within-group permutation invariance of `testStatistic` under `S_{n₁} × S_{n₂}`. -/
theorem testStatistic_perm_invariant {n₁ n₂ q₀ q₁ : ℕ}
    (N₁ : Fin n₁ → NetworkBarcode q₀ q₁) (N₂ : Fin n₂ → NetworkBarcode q₀ q₁)
    (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) :
    testStatistic (N₁ ∘ σ₁) (N₂ ∘ σ₂) = testStatistic N₁ N₂ :=
  testStatistic_birth_death_perm_invariant
    (fun i ↦ (N₁ i).1) (fun i ↦ (N₁ i).2) (fun j ↦ (N₂ j).1) (fun j ↦ (N₂ j).2)
    σ₁ σ₁ σ₂ σ₂

/-! ### 2. Topologically Invariant Resampling and Pooled Null Hypothesis `H_0` -/

@[simp]
theorem invariantResample_one_one {n₁ n₂ q₀ q₁ : ℕ}
    (ξ : Fin (n₁ + n₂) → SortedBarcode q₀) (ζ : Fin (n₁ + n₂) → SortedBarcode q₁) :
    invariantResample 1 1 ξ ζ = fun k ↦ (ξ k, ζ k) := by
  ext k <;> simp

private theorem multiset_ofFn_comp_perm {m : ℕ} {α : Type*}
    (f : Fin m → α) (τ : Equiv.Perm (Fin m)) :
    Multiset.ofList (List.ofFn (f ∘ τ)) = Multiset.ofList (List.ofFn f) := by
  have h_eq : ∀ g : Fin m → α,
      Multiset.ofList (List.ofFn g) = (Finset.univ : Finset (Fin m)).val.map g := fun g ↦ by
    have h_list : List.ofFn g = (List.finRange m).map g := by
      apply List.ext_getElem <;> simp
    rw [h_list, ← Multiset.map_coe]; rfl
  rw [h_eq (f ∘ τ), h_eq f, ← Multiset.map_map]
  exact congrArg (Multiset.map f) (congrArg Finset.val (Finset.map_univ_equiv τ))

/-- Topologically invariant resampling preserves the pooled multiset of 0D birth barcodes. -/
theorem invariantResample_preserves_birth_multiset {n₁ n₂ q₀ q₁ : ℕ}
    (τB τD : Equiv.Perm (Fin (n₁ + n₂)))
    (ξ : Fin (n₁ + n₂) → SortedBarcode q₀) (ζ : Fin (n₁ + n₂) → SortedBarcode q₁) :
    Multiset.ofList (List.ofFn (fun k ↦ (invariantResample τB τD ξ ζ k).1)) =
      Multiset.ofList (List.ofFn ξ) := by
  have h : (fun k ↦ (invariantResample τB τD ξ ζ k).1) = ξ ∘ τB := by
    ext k; simp
  rw [h]
  exact multiset_ofFn_comp_perm ξ τB

/-- Topologically invariant resampling preserves the pooled multiset of 1D death barcodes. -/
theorem invariantResample_preserves_death_multiset {n₁ n₂ q₀ q₁ : ℕ}
    (τB τD : Equiv.Perm (Fin (n₁ + n₂)))
    (ξ : Fin (n₁ + n₂) → SortedBarcode q₀) (ζ : Fin (n₁ + n₂) → SortedBarcode q₁) :
    Multiset.ofList (List.ofFn (fun k ↦ (invariantResample τB τD ξ ζ k).2)) =
      Multiset.ofList (List.ofFn ζ) := by
  have h : (fun k ↦ (invariantResample τB τD ξ ζ k).2) = ζ ∘ τD := by
    ext k; simp
  rw [h]
  exact multiset_ofFn_comp_perm ζ τD

@[simp, grind =]
theorem withinGroupPerm_apply {n₁ n₂ : ℕ}
    (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) (k : Fin (n₁ + n₂)) :
    withinGroupPerm σ₁ σ₂ k =
      finSumFinEquiv (Equiv.Perm.sumCongr σ₁ σ₂ (finSumFinEquiv.symm k)) := rfl

theorem withinGroupPerm_castAdd {n₁ n₂ : ℕ}
    (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) (i : Fin n₁) :
    withinGroupPerm σ₁ σ₂ (Fin.castAdd n₂ i) = Fin.castAdd n₂ (σ₁ i) := by
  simp [withinGroupPerm_apply]

theorem withinGroupPerm_natAdd {n₁ n₂ : ℕ}
    (σ₁ : Equiv.Perm (Fin n₁)) (σ₂ : Equiv.Perm (Fin n₂)) (j : Fin n₂) :
    withinGroupPerm σ₁ σ₂ (Fin.natAdd n₁ j) = Fin.natAdd n₁ (σ₂ j) := by
  simp [withinGroupPerm_apply]

/-- Pooled group null hypothesis `H_0` (`draft.article.tex:270-298`, Eq. `(15)`–`(17)`):
two network summaries share identical sorted 0D birth barcodes `P_{B_1} = P_{B_2}` and
identical sorted 1D death barcodes `P_{D_1} = P_{D_2}`. -/
def PooledNullHypothesis {q₀ q₁ : ℕ}
    (P_B₁ P_B₂ : SortedBarcode q₀) (P_D₁ P_D₂ : SortedBarcode q₁) : Prop :=
  P_B₁ = P_B₂ ∧ P_D₁ = P_D₂

theorem pooledNullHypothesis_def {q₀ q₁ : ℕ}
    (P_B₁ P_B₂ : SortedBarcode q₀) (P_D₁ P_D₂ : SortedBarcode q₁) :
    PooledNullHypothesis P_B₁ P_B₂ P_D₁ P_D₂ = (P_B₁ = P_B₂ ∧ P_D₁ = P_D₂) := by
  delta PooledNullHypothesis; rfl

@[simp, grind =]
theorem pooledNullHypothesis_iff {q₀ q₁ : ℕ}
    (P_B₁ P_B₂ : SortedBarcode q₀) (P_D₁ P_D₂ : SortedBarcode q₁) :
    PooledNullHypothesis P_B₁ P_B₂ P_D₁ P_D₂ ↔ P_B₁ = P_B₂ ∧ P_D₁ = P_D₂ := by
  delta PooledNullHypothesis; exact Iff.rfl

/-- Under `PooledNullHypothesis P_B₁ P_B₂ P_D₁ P_D₂`, the pairwise topological loss vanishes
(`draft.article.tex:274-285`). -/
theorem topologicalLoss_eq_zero_of_pooledNull {q₀ q₁ : ℕ}
    {P_B₁ P_B₂ : SortedBarcode q₀} {P_D₁ P_D₂ : SortedBarcode q₁}
    (h0 : PooledNullHypothesis P_B₁ P_B₂ P_D₁ P_D₂) :
    topologicalLoss (P_B₁, P_D₁) (P_B₂, P_D₂) = 0 := by
  rw [pooledNullHypothesis_iff] at h0
  rcases h0 with ⟨rfl, rfl⟩
  exact topologicalLoss_self _

/-! ### 3. Bridge to `ProbabilityTheory.randomizationPValue` & Type I Error Control -/

/-- Resampling permutation group `S_{n₁ + n₂} × S_{n₁ + n₂}` acting on pooled 0D birth and
1D death barcode sequences via `DomMulAct`. -/
abbrev BarcodeResampleGroup (n₁ n₂ : ℕ) : Type :=
  DomMulAct (Equiv.Perm (Fin (n₁ + n₂))) × DomMulAct (Equiv.Perm (Fin (n₁ + n₂)))

/-- Componentwise action of `BarcodeResampleGroup n₁ n₂` on pairs of pooled 0D birth and 1D death
barcode sequences. -/
scoped instance instMulActionBarcodeResampleGroupProd {n₁ n₂ q₀ q₁ : ℕ} :
    MulAction (BarcodeResampleGroup n₁ n₂)
      ((Fin (n₁ + n₂) → SortedBarcode q₀) × (Fin (n₁ + n₂) → SortedBarcode q₁)) where
  smul g x := (g.1 • x.1, g.2 • x.2)
  one_smul x := Prod.ext (one_smul _ x.1) (one_smul _ x.2)
  mul_smul g₁ g₂ x := Prod.ext (DomMulAct.instMulActionForall.mul_smul g₁.1 g₂.1 x.1)
    (DomMulAct.instMulActionForall.mul_smul g₁.2 g₂.2 x.2)

/-- Coordinate-induced measurable space on `SortedBarcode m = Fin m →o ℝ`. -/
scoped instance instMeasurableSpaceSortedBarcode (m : ℕ) :
    MeasurableSpace (SortedBarcode m) :=
  MeasurableSpace.comap DFunLike.coe inferInstance

/-- Measurability of the componentwise action of `BarcodeResampleGroup n₁ n₂` on pooled `(0D, 1D)`
barcode pairs. -/
scoped instance instMeasurableConstSMulBarcodeResampleGroupProd {n₁ n₂ q₀ q₁ : ℕ} :
    MeasurableConstSMul (BarcodeResampleGroup n₁ n₂)
      ((Fin (n₁ + n₂) → SortedBarcode q₀) × (Fin (n₁ + n₂) → SortedBarcode q₁)) where
  measurable_const_smul g :=
    ((measurable_const_smul g.1).comp measurable_fst).prodMk
      ((measurable_const_smul g.2).comp measurable_snd)

/-- Topological permutation test statistic viewed as a function on pooled `(0D, 1D)` barcode
families `(Fin (n₁ + n₂) → SortedBarcode q₀) × (Fin (n₁ + n₂) → SortedBarcode q₁)`. -/
def barcodePairStat (n₁ n₂ q₀ q₁ : ℕ) :
    (Fin (n₁ + n₂) → SortedBarcode q₀) × (Fin (n₁ + n₂) → SortedBarcode q₁) → ℝ :=
  fun x ↦ resampledTestStatistic n₁ n₂ (fun k ↦ (x.1 k, x.2 k))

theorem barcodePairStat_def (n₁ n₂ q₀ q₁ : ℕ) :
    barcodePairStat n₁ n₂ q₀ q₁ =
      fun x ↦ resampledTestStatistic n₁ n₂ (fun k ↦ (x.1 k, x.2 k)) := by
  delta barcodePairStat; rfl

@[simp, grind =]
theorem barcodePairStat_apply (n₁ n₂ q₀ q₁ : ℕ)
    (x : (Fin (n₁ + n₂) → SortedBarcode q₀) × (Fin (n₁ + n₂) → SortedBarcode q₁)) :
    barcodePairStat n₁ n₂ q₀ q₁ x = resampledTestStatistic n₁ n₂ (fun k ↦ (x.1 k, x.2 k)) := by
  delta barcodePairStat; rfl

/-- Exact identification of `permPValue` with `ProbabilityTheory.randomizationPValue` under the
product `DomMulAct` action of `BarcodeResampleGroup n₁ n₂`. -/
theorem permPValue_eq_randomizationPValue (n₁ n₂ q₀ q₁ : ℕ)
    (ξ : Fin (n₁ + n₂) → SortedBarcode q₀) (ζ : Fin (n₁ + n₂) → SortedBarcode q₁) :
    permPValue n₁ n₂ ξ ζ =
      ProbabilityTheory.randomizationPValue
        (BarcodeResampleGroup n₁ n₂) (barcodePairStat n₁ n₂ q₀ q₁) (ξ, ζ) := by
  classical
  rw [permPValue_apply, ProbabilityTheory.randomizationPValue_def,
    ProbabilityTheory.orbitGeCount_def]
  let e : (Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin (n₁ + n₂))) ≃
      BarcodeResampleGroup n₁ n₂ :=
    DomMulAct.mk.prodCongr DomMulAct.mk
  have hcard : Fintype.card (Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin (n₁ + n₂))) =
      Fintype.card (BarcodeResampleGroup n₁ n₂) := Fintype.card_congr e
  have h1 : invariantResample 1 1 ξ ζ = fun k ↦ (ξ k, ζ k) := invariantResample_one_one ξ ζ
  have h2 : ∀ τ : Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin (n₁ + n₂)),
      invariantResample τ.1 τ.2 ξ ζ =
        fun k ↦ ((e τ • (ξ, ζ)).1 k, (e τ • (ξ, ζ)).2 k) := fun τ ↦ by
    funext k
    rw [invariantResample_apply]
    rfl
  rw [hcard]
  congr 2
  refine Finset.card_bij (fun τ _ ↦ e τ) ?_ ?_ ?_
  · intro τ hτ
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, barcodePairStat_apply] at hτ ⊢
    rwa [← h1, ← h2 τ]
  · intro τ₁ _ τ₂ _ h_eq
    exact e.injective h_eq
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, barcodePairStat_apply] at hg
    refine ⟨e.symm g, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, e.apply_symm_apply g⟩
    rw [h1, h2 (e.symm g), e.apply_symm_apply g]
    exact hg

theorem permPValue_pos (n₁ n₂ : ℕ) {q₀ q₁ : ℕ}
    (ξ : Fin (n₁ + n₂) → SortedBarcode q₀) (ζ : Fin (n₁ + n₂) → SortedBarcode q₁) :
    0 < permPValue n₁ n₂ ξ ζ := by
  rw [permPValue_eq_randomizationPValue]
  exact lt_of_lt_of_le (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
    (ProbabilityTheory.inv_card_le_randomizationPValue (BarcodeResampleGroup n₁ n₂) _ _)

theorem permPValue_le_one (n₁ n₂ : ℕ) {q₀ q₁ : ℕ}
    (ξ : Fin (n₁ + n₂) → SortedBarcode q₀) (ζ : Fin (n₁ + n₂) → SortedBarcode q₁) :
    permPValue n₁ n₂ ξ ζ ≤ 1 := by
  rw [permPValue_eq_randomizationPValue]
  exact ProbabilityTheory.randomizationPValue_le_one (BarcodeResampleGroup n₁ n₂) _ _

/-- Invariance of `permPValue` under arbitrary independent within-group permutations of the
0D birth barcodes and 1D death barcodes. -/
theorem permPValue_within_group_invariant {n₁ n₂ q₀ q₁ : ℕ}
    (ξ : Fin (n₁ + n₂) → SortedBarcode q₀) (ζ : Fin (n₁ + n₂) → SortedBarcode q₁)
    (σB₁ σD₁ : Equiv.Perm (Fin n₁)) (σB₂ σD₂ : Equiv.Perm (Fin n₂)) :
    permPValue n₁ n₂
        (ξ ∘ withinGroupPerm σB₁ σB₂) (ζ ∘ withinGroupPerm σD₁ σD₂) =
      permPValue n₁ n₂ ξ ζ := by
  classical
  let h : BarcodeResampleGroup n₁ n₂ :=
    (DomMulAct.mk (withinGroupPerm σB₁ σB₂), DomMulAct.mk (withinGroupPerm σD₁ σD₂))
  have hx : h • (ξ, ζ) = (ξ ∘ withinGroupPerm σB₁ σB₂, ζ ∘ withinGroupPerm σD₁ σD₂) := rfl
  have hT : barcodePairStat n₁ n₂ q₀ q₁ (h • (ξ, ζ)) = barcodePairStat n₁ n₂ q₀ q₁ (ξ, ζ) := by
    have hg1 : groupOneSlice (fun k ↦ ((h • (ξ, ζ)).1 k, (h • (ξ, ζ)).2 k)) =
        fun i ↦ (ξ (Fin.castAdd n₂ (σB₁ i)), ζ (Fin.castAdd n₂ (σD₁ i))) := by
      rw [hx]
      funext i
      simp only [groupOneSlice_apply, Function.comp_apply, withinGroupPerm_castAdd]
    have hg2 : groupTwoSlice (fun k ↦ ((h • (ξ, ζ)).1 k, (h • (ξ, ζ)).2 k)) =
        fun j ↦ (ξ (Fin.natAdd n₁ (σB₂ j)), ζ (Fin.natAdd n₁ (σD₂ j))) := by
      rw [hx]
      funext j
      simp only [groupTwoSlice_apply, Function.comp_apply, withinGroupPerm_natAdd]
    simp only [barcodePairStat_apply, resampledTestStatistic_apply, hg1, hg2, groupOneSlice_def,
      groupTwoSlice_def]
    exact testStatistic_birth_death_perm_invariant
      (fun i ↦ ξ (Fin.castAdd n₂ i)) (fun i ↦ ζ (Fin.castAdd n₂ i))
      (fun j ↦ ξ (Fin.natAdd n₁ j)) (fun j ↦ ζ (Fin.natAdd n₁ j))
      σB₁ σD₁ σB₂ σD₂
  rw [permPValue_eq_randomizationPValue, permPValue_eq_randomizationPValue, ← hx,
    ProbabilityTheory.randomizationPValue_def, ProbabilityTheory.randomizationPValue_def,
    ProbabilityTheory.orbitGeCount_smul, ProbabilityTheory.orbitGeCount_def, hT]

/-- Measure-theoretic finite-sample Type I error control: under any `BarcodeResampleGroup n₁ n₂`-
invariant probability law `P` on `Ω` with measurable action and equivariant measurable barcode
maps `(ξ, ζ)`, `P.real {ω | permPValue n₁ n₂ (ξ ω) (ζ ω) ≤ α} ≤ α` for all `α ≥ 0`. -/
theorem permPValue_measureReal_level_control {n₁ n₂ q₀ q₁ : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] [MulAction (BarcodeResampleGroup n₁ n₂) Ω]
    [MeasurableConstSMul (BarcodeResampleGroup n₁ n₂) Ω]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (hP : ProbabilityTheory.IsGroupInvariantLaw (BarcodeResampleGroup n₁ n₂) P)
    (ξ : Ω → Fin (n₁ + n₂) → SortedBarcode q₀)
    (ζ : Ω → Fin (n₁ + n₂) → SortedBarcode q₁)
    (hξ_eq : ∀ (g : BarcodeResampleGroup n₁ n₂) (ω : Ω), ξ (g • ω) = g.1 • ξ ω)
    (hζ_eq : ∀ (g : BarcodeResampleGroup n₁ n₂) (ω : Ω), ζ (g • ω) = g.2 • ζ ω)
    (hT : Measurable (fun ω ↦ barcodePairStat n₁ n₂ q₀ q₁ (ξ ω, ζ ω)))
    {α : ℝ} (hα : 0 ≤ α) :
    P.real {ω : Ω | permPValue n₁ n₂ (ξ ω) (ζ ω) ≤ α} ≤ α := by
  let T : Ω → ℝ := fun ω ↦ barcodePairStat n₁ n₂ q₀ q₁ (ξ ω, ζ ω)
  have hp_eq : ∀ ω : Ω, permPValue n₁ n₂ (ξ ω) (ζ ω) =
      ProbabilityTheory.randomizationPValue (BarcodeResampleGroup n₁ n₂) T ω := by
    intro ω
    rw [permPValue_eq_randomizationPValue, ProbabilityTheory.randomizationPValue_def,
      ProbabilityTheory.randomizationPValue_def, ProbabilityTheory.orbitGeCount_def,
      ProbabilityTheory.orbitGeCount_def]
    congr 3
    ext g
    have hact : (ξ (g • ω), ζ (g • ω)) = g • (ξ ω, ζ ω) :=
      Prod.ext (hξ_eq g ω) (hζ_eq g ω)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, T, hact]
  simpa only [hp_eq] using
    ProbabilityTheory.measureReal_randomizationPValue_le (BarcodeResampleGroup n₁ n₂) hP hT hα

/-- Measurability of `barcodePairStat n₁ n₂ q₀ q₁` under the coordinate-induced measurable
structure on `SortedBarcode`. -/
theorem measurable_barcodePairStat (n₁ n₂ q₀ q₁ : ℕ) :
    Measurable (barcodePairStat n₁ n₂ q₀ q₁) := by
  have h_eval : ∀ {m : ℕ} (k : Fin m), Measurable (fun b : SortedBarcode m ↦ b k) := fun k ↦
    (measurable_pi_apply k).comp (measurable_iff_comap_le.mpr le_rfl)
  have h_wsq : ∀ {m : ℕ}, Measurable (fun p : SortedBarcode m × SortedBarcode m ↦
      wassersteinSq p.1 p.2) := fun {m} ↦ by
    simp_rw [wassersteinSq_def]
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      (((h_eval k).comp measurable_fst).sub ((h_eval k).comp measurable_snd)).pow_const 2
  have h_loss : Measurable (fun p : NetworkBarcode q₀ q₁ × NetworkBarcode q₀ q₁ ↦
      topologicalLoss p.1 p.2) := by
    simp_rw [topologicalLoss_def]
    exact (h_wsq.comp (Measurable.prodMk (measurable_fst.comp measurable_fst)
        (measurable_fst.comp measurable_snd))).add
      (h_wsq.comp (Measurable.prodMk (measurable_snd.comp measurable_fst)
        (measurable_snd.comp measurable_snd)))
  have h_stat : Measurable (resampledTestStatistic n₁ n₂ (q₀ := q₀) (q₁ := q₁)) := by
    simp_rw [resampledTestStatistic_def, testStatistic_def, betweenGroupLoss_def,
      withinGroupLoss_def, groupOneSlice_def, groupTwoSlice_def]
    refine Measurable.div ?_ ?_
    · refine (Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum Finset.univ fun j _ ↦ ?_).div_const _
      exact h_loss.comp (Measurable.prodMk
        (measurable_pi_apply (Fin.castAdd n₂ i)) (measurable_pi_apply (Fin.natAdd n₁ j)))
    · refine ((Finset.measurable_sum Finset.univ fun i _ ↦
        Finset.measurable_sum (Finset.Ioi i) fun j _ ↦ ?_).add
        (Finset.measurable_sum Finset.univ fun i _ ↦
          Finset.measurable_sum (Finset.Ioi i) fun j _ ↦ ?_)).div_const _
      · exact h_loss.comp (Measurable.prodMk
          (measurable_pi_apply (Fin.castAdd n₂ i)) (measurable_pi_apply (Fin.castAdd n₂ j)))
      · exact h_loss.comp (Measurable.prodMk
          (measurable_pi_apply (Fin.natAdd n₁ i)) (measurable_pi_apply (Fin.natAdd n₁ j)))
  exact h_stat.comp (measurable_pi_iff.mpr fun k ↦
    Measurable.prodMk ((measurable_pi_apply k).comp measurable_fst)
      ((measurable_pi_apply k).comp measurable_snd))

/-- Exact finite-sample Type I error control under the two-group exchangeable / i.i.d. pooled
null hypothesis `P₀ = μB^{⊗(n₁ + n₂)} ⊗ μD^{⊗(n₁ + n₂)}`. -/
theorem permPValue_iid_level_control {n₁ n₂ q₀ q₁ : ℕ}
    (μB : Measure (SortedBarcode q₀)) [IsProbabilityMeasure μB]
    (μD : Measure (SortedBarcode q₁)) [IsProbabilityMeasure μD] :
    let P₀ := (Measure.pi fun _ : Fin (n₁ + n₂) ↦ μB).prod
      (Measure.pi fun _ : Fin (n₁ + n₂) ↦ μD)
    ProbabilityTheory.IsGroupInvariantLaw (BarcodeResampleGroup n₁ n₂) P₀ ∧
      ∀ {α : ℝ}, 0 ≤ α → P₀.real {x | permPValue n₁ n₂ x.1 x.2 ≤ α} ≤ α := by
  intro P₀
  have hinvB := ProbabilityTheory.isGroupInvariantLaw_domMulAct_pi (n := n₁ + n₂) μB
  have hinvD := ProbabilityTheory.isGroupInvariantLaw_domMulAct_pi (n := n₁ + n₂) μD
  have hinv : ProbabilityTheory.IsGroupInvariantLaw (BarcodeResampleGroup n₁ n₂) P₀ := by
    intro g
    have hmap : (fun x : (Fin (n₁ + n₂) → SortedBarcode q₀) ×
        (Fin (n₁ + n₂) → SortedBarcode q₁) ↦ g • x) =
        Prod.map (fun ξ ↦ g.1 • ξ) (fun ζ ↦ g.2 • ζ) := rfl
    rw [hmap, ← Measure.map_prod_map _ _ (measurable_const_smul g.1) (measurable_const_smul g.2),
      hinvB g.1, hinvD g.2]
  refine ⟨hinv, fun {α} hα ↦ ?_⟩
  exact permPValue_measureReal_level_control P₀ hinv Prod.fst Prod.snd
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (measurable_barcodePairStat n₁ n₂ q₀ q₁) hα

@[ext]
private structure DiscreteOrbitSample (Ω : Type*) where
  val : Ω

private instance instMeasurableSpaceDiscreteOrbitSample (Ω : Type*) :
    MeasurableSpace (DiscreteOrbitSample Ω) := ⊤

private instance instDiscreteMeasurableSpaceDiscreteOrbitSample (Ω : Type*) :
    DiscreteMeasurableSpace (DiscreteOrbitSample Ω) :=
  ⟨fun _ ↦ MeasurableSpace.measurableSet_top⟩

private instance instMulActionDiscreteOrbitSample {n₁ n₂ : ℕ} {Ω : Type*}
    [MulAction (Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin (n₁ + n₂))) Ω] :
    MulAction (BarcodeResampleGroup n₁ n₂) (DiscreteOrbitSample Ω) where
  smul g x := ⟨((DomMulAct.mk.symm g.1)⁻¹, (DomMulAct.mk.symm g.2)⁻¹) • x.val⟩
  one_smul x := by
    ext
    exact one_smul (Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin (n₁ + n₂))) x.val
  mul_smul g₁ g₂ x := by
    ext
    change (((DomMulAct.mk.symm (g₁.1 * g₂.1))⁻¹, (DomMulAct.mk.symm (g₁.2 * g₂.2))⁻¹) • x.val) =
      ((DomMulAct.mk.symm g₁.1)⁻¹, (DomMulAct.mk.symm g₁.2)⁻¹) •
        (((DomMulAct.mk.symm g₂.1)⁻¹, (DomMulAct.mk.symm g₂.2)⁻¹) • x.val)
    rw [← mul_smul]
    rfl

private instance instMeasurableConstSMulDiscreteOrbitSample {n₁ n₂ : ℕ} {Ω : Type*}
    [MulAction (Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin (n₁ + n₂))) Ω] :
    MeasurableConstSMul (BarcodeResampleGroup n₁ n₂) (DiscreteOrbitSample Ω) :=
  ⟨fun _ ↦ Measurable.of_discrete⟩

/-- Exact finite-sample Type I error control for the topologically invariant permutation test:
for any finite sample space `Ω` equipped with an action of `S_{n₁+n₂} × S_{n₁+n₂}`, equivariant
pooled barcode maps `(ξ, ζ)`, and an `(S_{n₁+n₂} × S_{n₁+n₂})`-invariant probability weight `μ`,
`P_μ(permPValue n₁ n₂ (ξ ω) (ζ ω) ≤ α) ≤ α` for every `α ≥ 0`. -/
theorem permPValue_level_control {n₁ n₂ q₀ q₁ : ℕ} {Ω : Type*} [Fintype Ω]
    [MulAction (Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin (n₁ + n₂))) Ω]
    (ξ : Ω → Fin (n₁ + n₂) → SortedBarcode q₀)
    (ζ : Ω → Fin (n₁ + n₂) → SortedBarcode q₁)
    (hξ_eq : ∀ (τ : Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin (n₁ + n₂))) (ω : Ω),
      ξ (τ • ω) = fun k ↦ ξ ω (τ.1⁻¹ k))
    (hζ_eq : ∀ (τ : Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin (n₁ + n₂))) (ω : Ω),
      ζ (τ • ω) = fun k ↦ ζ ω (τ.2⁻¹ k))
    (μ : Ω → ℝ)
    (hμ_inv : ∀ (τ : Equiv.Perm (Fin (n₁ + n₂)) × Equiv.Perm (Fin (n₁ + n₂))) (ω : Ω),
      μ (τ • ω) = μ ω)
    (hμ_nonneg : ∀ ω : Ω, 0 ≤ μ ω)
    (hμ_sum : ∑ ω : Ω, μ ω = 1)
    {α : ℝ} (hα : 0 ≤ α) :
    ∑ ω ∈ @Finset.filter Ω (fun ω : Ω ↦ permPValue n₁ n₂ (ξ ω) (ζ ω) ≤ α)
      (Classical.decPred _) Finset.univ, μ ω ≤ α := by
  classical
  let e : DiscreteOrbitSample Ω ≃ Ω :=
    { toFun := DiscreteOrbitSample.val, invFun := DiscreteOrbitSample.mk,
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  let : Fintype (DiscreteOrbitSample Ω) := Fintype.ofEquiv Ω e.symm
  let P : Measure (DiscreteOrbitSample Ω) :=
    Measure.sum fun x : DiscreteOrbitSample Ω ↦ ENNReal.ofReal (μ x.val) • Measure.dirac x
  have hP_apply : ∀ s : Set (DiscreteOrbitSample Ω),
      P s = ∑ x : DiscreteOrbitSample Ω, ENNReal.ofReal (μ x.val) * s.indicator 1 x := by
    intro s
    rw [Measure.sum_apply _ MeasurableSet.of_discrete, tsum_fintype]
    refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [smul_apply, Measure.dirac_apply' _ MeasurableSet.of_discrete, smul_eq_mul]
  have hProb : IsProbabilityMeasure P := ⟨by
    rw [hP_apply]
    simp only [Set.indicator_univ, Pi.one_apply, mul_one]
    rw [← ENNReal.ofReal_sum_of_nonneg fun x _ ↦ hμ_nonneg x.val]
    change ENNReal.ofReal (∑ x : DiscreteOrbitSample Ω, μ (e x)) = 1
    rw [e.sum_comp μ, hμ_sum, ENNReal.ofReal_one]⟩
  have hP_inv : ProbabilityTheory.IsGroupInvariantLaw (BarcodeResampleGroup n₁ n₂) P := by
    intro g
    ext s _
    rw [Measure.map_apply Measurable.of_discrete MeasurableSet.of_discrete, hP_apply, hP_apply]
    refine Fintype.sum_equiv
      { toFun := fun x : DiscreteOrbitSample Ω ↦ g • x
        invFun := fun x : DiscreteOrbitSample Ω ↦ g⁻¹ • x
        left_inv := inv_smul_smul g
        right_inv := smul_inv_smul g } _ _ fun x ↦ ?_
    have hμg : μ (g • x).val = μ x.val := hμ_inv _ x.val
    simp only [Equiv.coe_fn_mk, hμg, Set.indicator_apply, Set.mem_preimage, Pi.one_apply]
  have h_real : P.real {x : DiscreteOrbitSample Ω | permPValue n₁ n₂ (ξ x.val) (ζ x.val) ≤ α} =
      ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ permPValue n₁ n₂ (ξ ω) (ζ ω) ≤ α), μ ω := by
    let S : Set (DiscreteOrbitSample Ω) :=
      {x : DiscreteOrbitSample Ω | permPValue n₁ n₂ (ξ x.val) (ζ x.val) ≤ α}
    change P.real S = _
    rw [Measure.real, hP_apply, ENNReal.toReal_sum fun x _ ↦
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top (by
        by_cases hx : x ∈ S <;> simp only [Set.indicator_apply, hx, ↓reduceIte, Pi.one_apply,
          ne_eq, ENNReal.one_ne_top, ENNReal.zero_ne_top, not_false_eq_true])]
    calc ∑ x : DiscreteOrbitSample Ω, (ENNReal.ofReal (μ x.val) * S.indicator 1 x).toReal
      _ = ∑ x : DiscreteOrbitSample Ω, if x ∈ S then μ x.val else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x ∈ S
        · simp only [Set.indicator_of_mem hx, Pi.one_apply, mul_one, hx, ↓reduceIte,
            ENNReal.toReal_ofReal (hμ_nonneg x.val)]
        · simp only [Set.indicator_of_notMem hx, mul_zero, ENNReal.toReal_zero, hx, ↓reduceIte]
      _ = ∑ x ∈ Finset.univ.filter (fun x : DiscreteOrbitSample Ω ↦ x ∈ S), μ x.val :=
        (Finset.sum_filter _ _).symm
      _ = ∑ ω ∈ Finset.univ.filter (fun ω : Ω ↦ permPValue n₁ n₂ (ξ ω) (ζ ω) ≤ α), μ ω := by
        refine Finset.sum_bij (fun x _ ↦ x.val)
          (fun x hx ↦ by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, S,
            Set.mem_ofPred_eq] using hx)
          (fun _ _ _ _ h ↦ DiscreteOrbitSample.ext h)
          (fun ω hω ↦ ⟨⟨ω⟩, by simpa only [Finset.mem_filter, Finset.mem_univ, true_and, S,
            Set.mem_ofPred_eq] using hω, rfl⟩)
          (fun _ _ ↦ rfl)
  rw [← h_real]
  exact permPValue_measureReal_level_control P hP_inv (fun x ↦ ξ x.val) (fun x ↦ ζ x.val)
    (fun g x ↦ by
      change ξ (((DomMulAct.mk.symm g.1)⁻¹, (DomMulAct.mk.symm g.2)⁻¹) • x.val) = g.1 • ξ x.val
      rw [hξ_eq]; ext k; simp [DomMulAct.smul_apply])
    (fun g x ↦ by
      change ζ (((DomMulAct.mk.symm g.1)⁻¹, (DomMulAct.mk.symm g.2)⁻¹) • x.val) = g.2 • ζ x.val
      rw [hζ_eq]; ext k; simp [DomMulAct.smul_apply])
    Measurable.of_discrete hα

end Papers.arxiv_2511_06153
