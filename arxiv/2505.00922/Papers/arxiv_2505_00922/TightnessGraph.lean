module
/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Nicola Galesi, Tony Huynh, Arnaud Patey,
Fariba Ranjbar, "Cluster deletion in cographs, permutation graphs, and graphs with bounded
clique number" ("Cluster deletion and clique partitioning in graphs with bounded clique
number"), arXiv:2505.00922 (v2), https://arxiv.org/abs/2505.00922.
Original paper copyright (c) 2025 the author(s) (\Copyright{Unknown}), licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00922.Defs

import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Tightness Family Graph `G_ℓ` and Optimal Horizontal Clique Partition

Construction and structural analysis of the asymptotic tightness family `G_ℓ` on `[ℓ] × [ℓ]` for
the greedy-Edmonds clique partitioning algorithm from Galesi, Huynh, Patey, and Ranjbar
(`arXiv:2505.00922v2`, Section 1 and Section 6, including Figure 1).

## Main declarations

* `Papers.arxiv_2505_00922.tightnessNextK`, `Papers.arxiv_2505_00922.tightnessRem`,
  `Papers.arxiv_2505_00922.tightnessK`, `Papers.arxiv_2505_00922.tightnessPrefixSum`,
  `Papers.arxiv_2505_00922.tightnessSteps`, `Papers.arxiv_2505_00922.tightnessCliqueSizes`,
  `Papers.arxiv_2505_00922.tightnessCliqueSizes_six`,
  `Papers.arxiv_2505_00922.tightnessEdmondsEdgeCount`:
  the ceiling-division clique-size recurrence `k_{i+1} = ⌈R_i / ℓ⌉`, remainder sequence `R_i`,
  number of steps `t` with `k_i ≥ 3`, concrete benchmark `[6, 5, 5, 4, 3, 3]` for `ℓ = 6`, and
  greedy-Edmonds internal edge count formula
  `f(ℓ) = ∑_{i < t} k_i.choose 2 + (ℓ(ℓ - 1) - ∑_{i < t} k_i)`.
* `Papers.arxiv_2505_00922.tightnessColMajor`,
  `Papers.arxiv_2505_00922.tightnessColMajorEquiv`,
  `Papers.arxiv_2505_00922.tightnessColorClique`,
  `Papers.arxiv_2505_00922.tightnessRowClique`,
  `Papers.arxiv_2505_00922.tightnessGraph`:
  column-major indexing of `Fin ℓ × Fin ℓ`, the color cliques `C_i` of size `k_i`, the horizontal
  row cliques `H_r` of size `ℓ`, and the tightness graph `G_ℓ`.
* `Papers.arxiv_2505_00922.subset_tightnessRowClique_or_tightnessColorClique_of_isClique`,
  `Papers.arxiv_2505_00922.IsClique.card_le_tightnessGraph`,
  `Papers.arxiv_2505_00922.cliqueNum_tightnessGraph_of_one_le`,
  `Papers.arxiv_2505_00922.cliqueNum_tightnessGraph`,
  `Papers.arxiv_2505_00922.maxCliqueEdges_tightnessGraph`:
  classification of all cliques of `G_ℓ`, `ω(G_ℓ) = ℓ`, and `ω'(G_ℓ) = ℓ.choose 2`.
* `Papers.arxiv_2505_00922.tightnessRowClique_injective`,
  `Papers.arxiv_2505_00922.tightnessHorizPartition`,
  `Papers.arxiv_2505_00922.edgeCount_tightnessHorizPartition`,
  `Papers.arxiv_2505_00922.edgeCount_le_mul_choose_two_tightnessGraph`,
  `Papers.arxiv_2505_00922.isOptimal_tightnessHorizPartition`,
  `Papers.arxiv_2505_00922.optCliquePartitionEdges_tightnessGraph_of_one_le`,
  `Papers.arxiv_2505_00922.optCliquePartitionEdges_tightnessGraph`:
  optimality of the horizontal row partition with `OPT_CP(G_ℓ) = ℓ * ℓ.choose 2`.

## Source correspondence

* Section 6 (recurrence `k_1, ..., k_t`, Figure 1 example for `ℓ = 6`, construction of `G_ℓ`,
  clique number `ω(G_ℓ) = ℓ`, and optimal horizontal clique partition `OPT_CP(G_ℓ) = ℓ * C(ℓ, 2)`):
  `tightnessK`, `tightnessSteps`, `tightnessCliqueSizes_six`, `tightnessEdmondsEdgeCount`,
  `tightnessGraph`, `cliqueNum_tightnessGraph`, `maxCliqueEdges_tightnessGraph`,
  `tightnessHorizPartition`, `isOptimal_tightnessHorizPartition`,
  `optCliquePartitionEdges_tightnessGraph`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2505_00922

open Finset Function SimpleGraph

/-! ### The clique-size recurrence `k_i(ℓ)`, remainder `R_i(ℓ)`, and edge count `f(ℓ)` -/

section Sequence

/-- Given grid dimension `ℓ` and remaining vertex count `R`, the next greedy clique size is
`⌈R / ℓ⌉ = (R + ℓ - 1) / ℓ` (the smallest `k` with `R ≤ ℓ * k`). -/
def tightnessNextK (ℓ R : ℕ) : ℕ := (R + ℓ - 1) / ℓ

/-- Definitional expansion of `tightnessNextK`. -/
lemma tightnessNextK_def (ℓ R : ℕ) : tightnessNextK ℓ R = (R + ℓ - 1) / ℓ := by rfl

/-- For `1 ≤ ℓ`, `R ≤ ℓ * tightnessNextK ℓ R`. -/
theorem le_mul_tightnessNextK {ℓ R : ℕ} (hℓ : 1 ≤ ℓ) : R ≤ ℓ * tightnessNextK ℓ R := by
  rw [tightnessNextK_def]
  have hdiv := Nat.div_add_mod (R + ℓ - 1) ℓ
  have hmod := Nat.mod_lt (R + ℓ - 1) (y := ℓ) hℓ
  omega

/-- For any `ℓ` and `R`, `ℓ * tightnessNextK ℓ R ≤ R + ℓ - 1`. -/
theorem mul_tightnessNextK_le (ℓ R : ℕ) : ℓ * tightnessNextK ℓ R ≤ R + ℓ - 1 :=
  Nat.mul_div_le (R + ℓ - 1) ℓ

/-- Characterization of `tightnessNextK ℓ R ≤ k` as `R ≤ ℓ * k` when `1 ≤ ℓ`. -/
theorem tightnessNextK_le_iff {ℓ R k : ℕ} (hℓ : 1 ≤ ℓ) :
    tightnessNextK ℓ R ≤ k ↔ R ≤ ℓ * k := by
  rw [tightnessNextK_def, Nat.div_le_iff_le_mul_add_pred (by omega), mul_comm]; omega

/-- Characterization of `k ≤ tightnessNextK ℓ R` when `1 ≤ ℓ` and `1 ≤ k`. -/
theorem le_tightnessNextK_iff {ℓ R k : ℕ} (hℓ : 1 ≤ ℓ) (hk : 1 ≤ k) :
    k ≤ tightnessNextK ℓ R ↔ (k - 1) * ℓ < R := by
  rw [← not_lt, Nat.lt_iff_le_pred hk, tightnessNextK_le_iff hℓ, mul_comm]; omega

/-- For `1 ≤ ℓ`, `3 ≤ tightnessNextK ℓ R` holds if and only if `2 * ℓ < R`. -/
theorem three_le_tightnessNextK_iff {ℓ R : ℕ} (hℓ : 1 ≤ ℓ) :
    3 ≤ tightnessNextK ℓ R ↔ 2 * ℓ < R :=
  le_tightnessNextK_iff hℓ (by decide)

/-- `tightnessNextK ℓ` is monotone in the remaining vertex count `R`. -/
theorem tightnessNextK_mono (ℓ : ℕ) : Monotone (tightnessNextK ℓ) := fun _ _ hle ↦ by
  rw [tightnessNextK_def, tightnessNextK_def]; exact Nat.div_le_div_right (by omega)

/-- For all `ℓ` and `R`, `tightnessNextK ℓ R ≤ R`. -/
theorem tightnessNextK_le_self (ℓ R : ℕ) : tightnessNextK ℓ R ≤ R := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [tightnessNextK_def]
  · rcases Nat.eq_zero_or_pos R with rfl | hR
    · rw [tightnessNextK_def, Nat.zero_add, Nat.div_eq_zero_iff.mpr (Or.inr (by omega))]
    · exact (tightnessNextK_le_iff hℓ).mpr (le_mul_of_one_le_left (Nat.zero_le R) hℓ)

/-- The remaining vertex count `R_i(ℓ)` after removing the first `i` greedy color cliques. -/
def tightnessRem (ℓ : ℕ) : ℕ → ℕ
  | 0 => ℓ * ℓ
  | i + 1 => tightnessRem ℓ i - tightnessNextK ℓ (tightnessRem ℓ i)

/-- At step `0`, the remaining vertex count is `ℓ * ℓ`. -/
@[simp]
theorem tightnessRem_zero (ℓ : ℕ) : tightnessRem ℓ 0 = ℓ * ℓ := by rfl

/-- Recurrence step for `tightnessRem`. -/
theorem tightnessRem_succ (ℓ i : ℕ) :
    tightnessRem ℓ (i + 1) = tightnessRem ℓ i - tightnessNextK ℓ (tightnessRem ℓ i) := by rfl

/-- The `0`-indexed greedy clique size sequence `k_i(ℓ) = ⌈R_i(ℓ) / ℓ⌉`. -/
def tightnessK (ℓ i : ℕ) : ℕ := tightnessNextK ℓ (tightnessRem ℓ i)

/-- Definitional expansion of `tightnessK`. -/
lemma tightnessK_def (ℓ i : ℕ) : tightnessK ℓ i = tightnessNextK ℓ (tightnessRem ℓ i) := by rfl

/-- For `1 ≤ ℓ`, `tightnessRem ℓ i ≤ ℓ * tightnessK ℓ i`. -/
theorem le_mul_tightnessK {ℓ : ℕ} (hℓ : 1 ≤ ℓ) (i : ℕ) :
    tightnessRem ℓ i ≤ ℓ * tightnessK ℓ i :=
  le_mul_tightnessNextK hℓ

/-- For any `ℓ` and `i`, `ℓ * tightnessK ℓ i ≤ tightnessRem ℓ i + ℓ - 1`. -/
theorem mul_tightnessK_le (ℓ i : ℕ) : ℓ * tightnessK ℓ i ≤ tightnessRem ℓ i + ℓ - 1 :=
  mul_tightnessNextK_le ℓ (tightnessRem ℓ i)

/-- At every step `i`, `tightnessK ℓ i ≤ tightnessRem ℓ i`. -/
theorem tightnessK_le_tightnessRem (ℓ i : ℕ) : tightnessK ℓ i ≤ tightnessRem ℓ i :=
  tightnessNextK_le_self ℓ (tightnessRem ℓ i)

/-- Additive form of the remainder recurrence:
`tightnessRem ℓ (i + 1) + tightnessK ℓ i = tightnessRem ℓ i`. -/
theorem tightnessRem_add_tightnessK (ℓ i : ℕ) :
    tightnessRem ℓ (i + 1) + tightnessK ℓ i = tightnessRem ℓ i :=
  Nat.sub_add_cancel (tightnessK_le_tightnessRem ℓ i)

/-- The remainder sequence `tightnessRem ℓ` is antitone. -/
theorem tightnessRem_antitone (ℓ : ℕ) : Antitone (tightnessRem ℓ) :=
  antitone_nat_of_succ_le fun _ ↦ Nat.sub_le _ _

/-- At every step `i`, `tightnessRem ℓ i ≤ ℓ * ℓ`. -/
theorem tightnessRem_le_mul_self (ℓ i : ℕ) : tightnessRem ℓ i ≤ ℓ * ℓ :=
  tightnessRem_zero ℓ ▸ tightnessRem_antitone ℓ (Nat.zero_le i)

/-- The greedy clique size sequence `tightnessK ℓ` is antitone. -/
theorem tightnessK_antitone (ℓ : ℕ) : Antitone (tightnessK ℓ) :=
  fun _ _ h ↦ tightnessNextK_mono ℓ (tightnessRem_antitone ℓ h)

/-- For `1 ≤ ℓ`, the initial greedy clique has size `tightnessK ℓ 0 = ℓ`. -/
@[simp]
theorem tightnessK_zero {ℓ : ℕ} (hℓ : 1 ≤ ℓ) : tightnessK ℓ 0 = ℓ :=
  le_antisymm ((tightnessNextK_le_iff hℓ).mpr le_rfl)
    (Nat.le_of_mul_le_mul_left (le_mul_tightnessNextK hℓ (R := ℓ * ℓ)) (by omega))

/-- At every step `i`, `tightnessK ℓ i ≤ ℓ`. -/
theorem tightnessK_le (ℓ i : ℕ) : tightnessK ℓ i ≤ ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · simp [tightnessK_def, tightnessNextK_def]
  · exact (tightnessK_antitone ℓ (Nat.zero_le i)).trans (tightnessK_zero hℓ).le

/-- The cumulative vertex count `∑_{j < i} k_j(ℓ)` placed in the first `i` color cliques. -/
def tightnessPrefixSum (ℓ i : ℕ) : ℕ := ∑ j ∈ Finset.range i, tightnessK ℓ j

/-- Definitional expansion of `tightnessPrefixSum`. -/
lemma tightnessPrefixSum_def (ℓ i : ℕ) :
    tightnessPrefixSum ℓ i = ∑ j ∈ Finset.range i, tightnessK ℓ j := by rfl

/-- At step `0`, `tightnessPrefixSum ℓ 0 = 0`. -/
@[simp]
theorem tightnessPrefixSum_zero (ℓ : ℕ) : tightnessPrefixSum ℓ 0 = 0 := by rfl

/-- Recurrence step for `tightnessPrefixSum`. -/
theorem tightnessPrefixSum_succ (ℓ i : ℕ) :
    tightnessPrefixSum ℓ (i + 1) = tightnessPrefixSum ℓ i + tightnessK ℓ i :=
  Finset.sum_range_succ _ _

/-- Conservation of vertices: `tightnessPrefixSum ℓ i + tightnessRem ℓ i = ℓ * ℓ`. -/
theorem tightnessPrefixSum_add_tightnessRem (ℓ i : ℕ) :
    tightnessPrefixSum ℓ i + tightnessRem ℓ i = ℓ * ℓ := by
  induction i with
  | zero => simp
  | succ i ih => have hrem := tightnessRem_add_tightnessK ℓ i; rw [tightnessPrefixSum_succ]; omega

/-- `tightnessPrefixSum ℓ i` never exceeds `ℓ * ℓ`. -/
theorem tightnessPrefixSum_le_mul_self (ℓ i : ℕ) : tightnessPrefixSum ℓ i ≤ ℓ * ℓ := by
  have h := tightnessPrefixSum_add_tightnessRem ℓ i; omega

/-- `tightnessPrefixSum ℓ` is monotone in the step index `i`. -/
theorem tightnessPrefixSum_mono (ℓ : ℕ) : Monotone (tightnessPrefixSum ℓ) :=
  monotone_nat_of_le_succ fun i ↦ by rw [tightnessPrefixSum_succ]; exact Nat.le_add_right _ _

/-- The number of greedy steps `t(ℓ)` for which `tightnessK ℓ i ≥ 3`. -/
def tightnessSteps (ℓ : ℕ) : ℕ :=
  ((Finset.range (ℓ * ℓ)).filter (fun i ↦ 3 ≤ tightnessK ℓ i)).card

/-- Definitional expansion of `tightnessSteps`. -/
lemma tightnessSteps_def (ℓ : ℕ) :
    tightnessSteps ℓ = ((Finset.range (ℓ * ℓ)).filter (fun i ↦ 3 ≤ tightnessK ℓ i)).card := by
  rfl

private lemma filter_range_eq_range_card_of_antitone {P : ℕ → Prop} [DecidablePred P]
    (hP : ∀ ⦃i j : ℕ⦄, i ≤ j → P j → P i) (n : ℕ) :
    (Finset.range n).filter P = Finset.range ((Finset.range n).filter P).card := by
  induction n with
  | zero => simp
  | succ n ih =>
    by_cases hn : P n
    · have hall : (Finset.range (n + 1)).filter P = Finset.range (n + 1) :=
        Finset.filter_true_of_mem fun i hi ↦ hP (Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)) hn
      rw [hall, Finset.card_range]
    · have hnot : (Finset.range (n + 1)).filter P = (Finset.range n).filter P := by
        ext i; simp only [Finset.mem_filter, Finset.mem_range, Nat.lt_succ_iff]
        exact ⟨fun ⟨hle, hPi⟩ ↦ ⟨lt_of_le_of_ne hle (fun h ↦ hn (h ▸ hPi)), hPi⟩,
          fun ⟨hlt, hPi⟩ ↦ ⟨Nat.le_of_lt hlt, hPi⟩⟩
      rw [hnot]; exact ih

private lemma lt_mul_self_of_three_le_tightnessK {ℓ i : ℕ} (hi : 3 ≤ tightnessK ℓ i) :
    i < ℓ * ℓ := by
  have hle : i + 1 ≤ tightnessPrefixSum ℓ (i + 1) := by
    calc i + 1 = ∑ _j ∈ Finset.range (i + 1), 1 := by simp
      _ ≤ ∑ j ∈ Finset.range (i + 1), tightnessK ℓ j := Finset.sum_le_sum fun j hj ↦ by
          have h3 := hi.trans (tightnessK_antitone ℓ (Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)))
          omega
      _ = tightnessPrefixSum ℓ (i + 1) := rfl
  have hbound := tightnessPrefixSum_le_mul_self ℓ (i + 1); omega

/-- The set of indices `< ℓ * ℓ` with `3 ≤ tightnessK ℓ i` is `Finset.range (tightnessSteps ℓ)`. -/
theorem filter_three_le_tightnessK_eq_range (ℓ : ℕ) :
    (Finset.range (ℓ * ℓ)).filter (fun i ↦ 3 ≤ tightnessK ℓ i) =
      Finset.range (tightnessSteps ℓ) :=
  filter_range_eq_range_card_of_antitone
    (fun _ _ hij hj ↦ hj.trans (tightnessK_antitone ℓ hij)) (ℓ * ℓ)

/-- An index `i` satisfies `i < tightnessSteps ℓ` if and only if `3 ≤ tightnessK ℓ i`. -/
theorem lt_tightnessSteps_iff {ℓ i : ℕ} : i < tightnessSteps ℓ ↔ 3 ≤ tightnessK ℓ i := by
  rw [← Finset.mem_range, ← filter_three_le_tightnessK_eq_range, Finset.mem_filter,
    Finset.mem_range]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨lt_mul_self_of_three_le_tightnessK h, h⟩⟩

/-- An index `i` satisfies `tightnessSteps ℓ ≤ i` if and only if `tightnessK ℓ i ≤ 2`. -/
theorem tightnessSteps_le_iff {ℓ i : ℕ} : tightnessSteps ℓ ≤ i ↔ tightnessK ℓ i ≤ 2 := by
  rw [← not_lt, lt_tightnessSteps_iff]; omega

/-- For `3 ≤ ℓ`, `0 < tightnessSteps ℓ`. -/
theorem tightnessSteps_pos {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : 0 < tightnessSteps ℓ := by
  rw [lt_tightnessSteps_iff, tightnessK_zero (by omega)]; exact hℓ

/-- The list `[k_1, ..., k_t]` of greedy clique sizes `≥ 3` for `G_ℓ`. -/
def tightnessCliqueSizes (ℓ : ℕ) : List ℕ := (List.range (tightnessSteps ℓ)).map (tightnessK ℓ)

/-- Definitional expansion of `tightnessCliqueSizes`. -/
lemma tightnessCliqueSizes_def (ℓ : ℕ) :
    tightnessCliqueSizes ℓ = (List.range (tightnessSteps ℓ)).map (tightnessK ℓ) := by rfl

/-- Concrete verification for `ℓ = 6`: the greedy clique sizes `≥ 3` are `[6, 5, 5, 4, 3, 3]`. -/
theorem tightnessCliqueSizes_six : tightnessCliqueSizes 6 = [6, 5, 5, 4, 3, 3] := by decide

/-- After `tightnessSteps ℓ` steps, the remaining vertex count is at most `2 * ℓ`. -/
theorem tightnessRem_tightnessSteps_le (ℓ : ℕ) :
    tightnessRem ℓ (tightnessSteps ℓ) ≤ 2 * ℓ := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ
  · exact (tightnessRem_le_mul_self 0 _).trans (by rfl)
  · have hnot : ¬ (3 ≤ tightnessK ℓ (tightnessSteps ℓ)) := by
      rw [← lt_tightnessSteps_iff]; exact lt_irrefl _
    rwa [tightnessK_def, three_le_tightnessNextK_iff hℓ, not_lt] at hnot

/-- For `3 ≤ ℓ`, the remaining vertex count after `tightnessSteps ℓ` steps exceeds `ℓ`. -/
theorem lt_tightnessRem_tightnessSteps {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ℓ < tightnessRem ℓ (tightnessSteps ℓ) := by
  have ht : 0 < tightnessSteps ℓ := tightnessSteps_pos hℓ
  have hk3 : 3 ≤ tightnessK ℓ (tightnessSteps ℓ - 1) :=
    lt_tightnessSteps_iff.mp (Nat.sub_lt ht Nat.one_pos)
  have hR : 2 * ℓ < tightnessRem ℓ (tightnessSteps ℓ - 1) :=
    (three_le_tightnessNextK_iff (by omega)).mp hk3
  have hmul : ℓ * tightnessK ℓ (tightnessSteps ℓ - 1) + 1 ≤
      tightnessRem ℓ (tightnessSteps ℓ - 1) + ℓ := by
    have h1 := mul_tightnessK_le ℓ (tightnessSteps ℓ - 1); omega
  have hstep : tightnessRem ℓ (tightnessSteps ℓ) + tightnessK ℓ (tightnessSteps ℓ - 1) =
      tightnessRem ℓ (tightnessSteps ℓ - 1) := by
    have h1 := tightnessRem_add_tightnessK ℓ (tightnessSteps ℓ - 1)
    rwa [Nat.sub_add_cancel ht] at h1
  have h3R := Nat.mul_le_mul_right (tightnessRem ℓ (tightnessSteps ℓ - 1)) hℓ; nlinarith

/-- For `3 ≤ ℓ`, the total number of vertices in the `t` color cliques satisfies
`ℓ * (ℓ - 2) ≤ tightnessPrefixSum ℓ (tightnessSteps ℓ)`. -/
theorem mul_sub_two_le_tightnessPrefixSum_tightnessSteps {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    ℓ * (ℓ - 2) ≤ tightnessPrefixSum ℓ (tightnessSteps ℓ) := by
  have hsum := tightnessPrefixSum_add_tightnessRem ℓ (tightnessSteps ℓ)
  have hrem := tightnessRem_tightnessSteps_le ℓ
  have hmul : ℓ * (ℓ - 2) + 2 * ℓ = ℓ * ℓ := by
    rw [Nat.mul_sub_left_distrib, mul_comm 2 ℓ]
    exact Nat.sub_add_cancel (Nat.mul_le_mul_left ℓ (by omega))
  omega

/-- For `3 ≤ ℓ`, the total number of vertices in the `t` color cliques satisfies
`tightnessPrefixSum ℓ (tightnessSteps ℓ) < ℓ * (ℓ - 1)`. -/
theorem tightnessPrefixSum_tightnessSteps_lt_mul_sub_one {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    tightnessPrefixSum ℓ (tightnessSteps ℓ) < ℓ * (ℓ - 1) := by
  have hsum := tightnessPrefixSum_add_tightnessRem ℓ (tightnessSteps ℓ)
  have hrem := lt_tightnessRem_tightnessSteps hℓ
  have hmul : ℓ * (ℓ - 1) + ℓ = ℓ * ℓ := by
    rw [Nat.mul_sub_left_distrib, mul_one]; exact Nat.sub_add_cancel (Nat.le_mul_self ℓ)
  omega

/-- The internal edge count formula
`f(ℓ) = (∑_{i < t} k_i.choose 2) + (ℓ * (ℓ - 1) - ∑_{i < t} k_i)`
for the greedy-Edmonds clique partition of `G_ℓ`. -/
def tightnessEdmondsEdgeCount (ℓ : ℕ) : ℕ :=
  (∑ i ∈ Finset.range (tightnessSteps ℓ), (tightnessK ℓ i).choose 2) +
    (ℓ * (ℓ - 1) - tightnessPrefixSum ℓ (tightnessSteps ℓ))

/-- Definitional expansion of `tightnessEdmondsEdgeCount`. -/
lemma tightnessEdmondsEdgeCount_def (ℓ : ℕ) :
    tightnessEdmondsEdgeCount ℓ =
      (∑ i ∈ Finset.range (tightnessSteps ℓ), (tightnessK ℓ i).choose 2) +
        (ℓ * (ℓ - 1) - tightnessPrefixSum ℓ (tightnessSteps ℓ)) := by rfl

end Sequence

/-! ### Column-major indexing and the tightness graph `G_ℓ` on `Fin ℓ × Fin ℓ` -/

section TightnessGraph

/-- Column-major linear index `v.2 * ℓ + v.1` of a vertex `v = (row, col) : Fin ℓ × Fin ℓ`. -/
def tightnessColMajor {ℓ : ℕ} (v : Fin ℓ × Fin ℓ) : ℕ := v.2.val * ℓ + v.1.val

/-- Definitional expansion of `tightnessColMajor`. -/
lemma tightnessColMajor_def {ℓ : ℕ} (v : Fin ℓ × Fin ℓ) :
    tightnessColMajor v = v.2.val * ℓ + v.1.val := by rfl

/-- For every `v : Fin ℓ × Fin ℓ`, `tightnessColMajor v < ℓ * ℓ`. -/
theorem tightnessColMajor_lt {ℓ : ℕ} (v : Fin ℓ × Fin ℓ) : tightnessColMajor v < ℓ * ℓ := by
  rw [tightnessColMajor_def]; have h1 : v.1.val < ℓ := v.1.isLt
  calc v.2.val * ℓ + v.1.val < (v.2.val + 1) * ℓ := by linarith
    _ ≤ ℓ * ℓ := Nat.mul_le_mul_right ℓ v.2.isLt

/-- Taking `tightnessColMajor v % ℓ` recovers the row index `v.1.val`. -/
@[simp]
theorem tightnessColMajor_mod {ℓ : ℕ} (v : Fin ℓ × Fin ℓ) :
    tightnessColMajor v % ℓ = v.1.val := by
  rw [tightnessColMajor_def, Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt v.1.isLt]

/-- Taking `tightnessColMajor v / ℓ` recovers the column index `v.2.val`. -/
@[simp]
theorem tightnessColMajor_div {ℓ : ℕ} (v : Fin ℓ × Fin ℓ) :
    tightnessColMajor v / ℓ = v.2.val := by
  have hℓ : 0 < ℓ := Nat.zero_lt_of_lt v.1.isLt
  rw [tightnessColMajor_def, mul_comm v.2.val ℓ, Nat.mul_add_div hℓ,
    Nat.div_eq_zero_iff.mpr (Or.inr v.1.isLt), add_zero]

/-- `tightnessColMajor` is injective on `Fin ℓ × Fin ℓ`. -/
theorem tightnessColMajor_injective {ℓ : ℕ} :
    Function.Injective (tightnessColMajor (ℓ := ℓ)) := fun u v h ↦ by
  have h1 : u.1.val = v.1.val := by rw [← tightnessColMajor_mod u, ← tightnessColMajor_mod v, h]
  have h2 : u.2.val = v.2.val := by rw [← tightnessColMajor_div u, ← tightnessColMajor_div v, h]
  exact Prod.ext (Fin.ext h1) (Fin.ext h2)

/-- The column-major equivalence `Fin ℓ × Fin ℓ ≃ Fin (ℓ * ℓ)`. -/
def tightnessColMajorEquiv (ℓ : ℕ) : Fin ℓ × Fin ℓ ≃ Fin (ℓ * ℓ) where
  toFun v := ⟨tightnessColMajor v, tightnessColMajor_lt v⟩
  invFun n :=
    have hℓ : 0 < ℓ := by
      by_contra h; have h0 : ℓ = 0 := by omega
      exact Nat.not_lt_zero n.val (by simpa [h0] using n.isLt)
    (⟨n.val % ℓ, Nat.mod_lt _ hℓ⟩, ⟨n.val / ℓ, Nat.div_lt_of_lt_mul n.isLt⟩)
  left_inv v := by ext <;> simp
  right_inv n := by ext; dsimp [tightnessColMajor]; exact Nat.div_add_mod' n.val ℓ

/-- Evaluation of `tightnessColMajorEquiv` on a grid vertex. -/
@[simp]
theorem tightnessColMajorEquiv_apply (ℓ : ℕ) (v : Fin ℓ × Fin ℓ) :
    (tightnessColMajorEquiv ℓ v).val = tightnessColMajor v := by rfl

private lemma card_filter_tightnessColMajor_Ico {ℓ a b : ℕ} (hb : b ≤ ℓ * ℓ) :
    (Finset.univ.filter (fun v : Fin ℓ × Fin ℓ ↦
      a ≤ tightnessColMajor v ∧ tightnessColMajor v < b)).card = b - a := by
  let emb : (Fin ℓ × Fin ℓ) ↪ ℕ :=
    (tightnessColMajorEquiv ℓ).toEmbedding.trans Fin.valEmbedding
  have hmap : (Finset.univ.filter (fun v : Fin ℓ × Fin ℓ ↦
      a ≤ tightnessColMajor v ∧ tightnessColMajor v < b)).map emb = Finset.Ico a b := by
    ext n; simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Ico,
      emb, Function.Embedding.trans_apply, Equiv.toEmbedding_apply, Fin.valEmbedding_apply,
      tightnessColMajorEquiv_apply]
    refine ⟨?_, fun ⟨ha, hlt⟩ ↦ ?_⟩
    · rintro ⟨v, ⟨ha, hlt⟩, hvn⟩; subst hvn; exact ⟨ha, hlt⟩
    · have hn : n < ℓ * ℓ := hlt.trans_le hb
      let v := (tightnessColMajorEquiv ℓ).symm ⟨n, hn⟩
      have hv : tightnessColMajor v = n :=
        congrArg Fin.val ((tightnessColMajorEquiv ℓ).apply_symm_apply ⟨n, hn⟩)
      exact ⟨v, ⟨hv.symm ▸ ha, hv.symm ▸ hlt⟩, hv⟩
  rw [← Finset.card_map emb, hmap, Nat.card_Ico]

/-- The `i`-th color clique `C_i` of `G_ℓ`, consisting of the `k_i(ℓ)` vertices with
column-major index in `[tightnessPrefixSum ℓ i, tightnessPrefixSum ℓ (i + 1))`. -/
def tightnessColorClique (ℓ i : ℕ) : Finset (Fin ℓ × Fin ℓ) :=
  Finset.univ.filter (fun v ↦
    tightnessPrefixSum ℓ i ≤ tightnessColMajor v ∧
      tightnessColMajor v < tightnessPrefixSum ℓ (i + 1))

/-- Definitional expansion of `tightnessColorClique`. -/
lemma tightnessColorClique_def (ℓ i : ℕ) :
    tightnessColorClique ℓ i =
      Finset.univ.filter (fun v ↦
        tightnessPrefixSum ℓ i ≤ tightnessColMajor v ∧
          tightnessColMajor v < tightnessPrefixSum ℓ (i + 1)) := by rfl

/-- Membership characterization for `tightnessColorClique`. -/
@[simp]
theorem mem_tightnessColorClique_iff {ℓ i : ℕ} {v : Fin ℓ × Fin ℓ} :
    v ∈ tightnessColorClique ℓ i ↔
      tightnessPrefixSum ℓ i ≤ tightnessColMajor v ∧
        tightnessColMajor v < tightnessPrefixSum ℓ (i + 1) := by
  simp [tightnessColorClique_def]

/-- The cardinality of `tightnessColorClique ℓ i` equals `tightnessK ℓ i`. -/
@[simp]
theorem card_tightnessColorClique (ℓ i : ℕ) :
    (tightnessColorClique ℓ i).card = tightnessK ℓ i := by
  rw [tightnessColorClique_def,
    card_filter_tightnessColMajor_Ico (tightnessPrefixSum_le_mul_self ℓ (i + 1)),
    tightnessPrefixSum_succ, Nat.add_sub_cancel_left]

/-- Distinct color cliques `tightnessColorClique ℓ i` and `tightnessColorClique ℓ j` are
disjoint. -/
theorem disjoint_tightnessColorClique {ℓ i j : ℕ} (hne : i ≠ j) :
    Disjoint (tightnessColorClique ℓ i) (tightnessColorClique ℓ j) := by
  refine Finset.disjoint_left.mpr fun v hvi hvj ↦ ?_
  rw [mem_tightnessColorClique_iff] at hvi hvj
  rcases lt_trichotomy i j with hij | rfl | hji
  · have hle := tightnessPrefixSum_mono ℓ (by omega : i + 1 ≤ j); omega
  · exact hne rfl
  · have hle := tightnessPrefixSum_mono ℓ (by omega : j + 1 ≤ i); omega

/-- Any two vertices in the same color clique `tightnessColorClique ℓ i` that lie in the same row
are equal (the vertices of each color clique lie in distinct rows). -/
theorem eq_of_mem_tightnessColorClique_of_fst_eq {ℓ i : ℕ} {u v : Fin ℓ × Fin ℓ}
    (hu : u ∈ tightnessColorClique ℓ i) (hv : v ∈ tightnessColorClique ℓ i) (hrow : u.1 = v.1) :
    u = v := by
  rw [mem_tightnessColorClique_iff] at hu hv
  have hkle : tightnessK ℓ i ≤ ℓ := tightnessK_le ℓ i
  have hsucc := tightnessPrefixSum_succ ℓ i
  have hu_def : tightnessColMajor u = u.2.val * ℓ + u.1.val := rfl
  have hv_def : tightnessColMajor v = v.2.val * ℓ + v.1.val := rfl
  have hrow' : u.1.val = v.1.val := congrArg Fin.val hrow
  exact Prod.ext hrow (Fin.ext (by nlinarith))

/-- The `r`-th horizontal row clique `H_r = {(r, c) | c ∈ Fin ℓ}` of `G_ℓ`. -/
def tightnessRowClique (ℓ : ℕ) (r : Fin ℓ) : Finset (Fin ℓ × Fin ℓ) :=
  Finset.univ.filter (fun v ↦ v.1 = r)

/-- Definitional expansion of `tightnessRowClique`. -/
lemma tightnessRowClique_def (ℓ : ℕ) (r : Fin ℓ) :
    tightnessRowClique ℓ r = Finset.univ.filter (fun v ↦ v.1 = r) := by rfl

/-- Membership characterization for `tightnessRowClique`. -/
@[simp]
theorem mem_tightnessRowClique_iff {ℓ : ℕ} {r : Fin ℓ} {v : Fin ℓ × Fin ℓ} :
    v ∈ tightnessRowClique ℓ r ↔ v.1 = r := by simp [tightnessRowClique_def]

/-- Every horizontal row clique `tightnessRowClique ℓ r` has cardinality `ℓ`. -/
@[simp]
theorem card_tightnessRowClique (ℓ : ℕ) (r : Fin ℓ) : (tightnessRowClique ℓ r).card = ℓ := by
  let emb : Fin ℓ ↪ Fin ℓ × Fin ℓ :=
    ⟨fun c ↦ (r, c), fun _ _ h ↦ (Prod.mk.injEq _ _ _ _).mp h |>.2⟩
  have hmap : (Finset.univ : Finset (Fin ℓ)).map emb = tightnessRowClique ℓ r := by
    ext ⟨r', c⟩; rw [Finset.mem_map, mem_tightnessRowClique_iff]
    exact ⟨fun ⟨_, _, h⟩ ↦ ((Prod.mk.injEq _ _ _ _).mp h).1.symm,
      fun hr ↦ ⟨c, Finset.mem_univ c, Prod.ext hr.symm rfl⟩⟩
  rw [← hmap, Finset.card_map, Finset.card_fin]

/-- Distinct horizontal row cliques `tightnessRowClique ℓ r₁` and `tightnessRowClique ℓ r₂` are
disjoint. -/
theorem disjoint_tightnessRowClique {ℓ : ℕ} {r₁ r₂ : Fin ℓ} (hne : r₁ ≠ r₂) :
    Disjoint (tightnessRowClique ℓ r₁) (tightnessRowClique ℓ r₂) := by
  refine Finset.disjoint_left.mpr fun v hv1 hv2 ↦ hne ?_
  rw [mem_tightnessRowClique_iff] at hv1 hv2; exact hv1.symm.trans hv2

/-- The tightness graph `G_ℓ` on `Fin ℓ × Fin ℓ`, whose edge set is the union of the `ℓ`
horizontal row cliques and the `t = tightnessSteps ℓ` color cliques `C_0, ..., C_{t-1}` of
sizes `k_1, ..., k_t ≥ 3`. -/
def tightnessGraph (ℓ : ℕ) : SimpleGraph (Fin ℓ × Fin ℓ) where
  Adj u v := u ≠ v ∧ (u.1 = v.1 ∨
    ∃ i < tightnessSteps ℓ, u ∈ tightnessColorClique ℓ i ∧ v ∈ tightnessColorClique ℓ i)
  symm := ⟨fun _ _ ↦ by
    rintro ⟨hne, hrow | ⟨i, hi, hu, hv⟩⟩
    · exact ⟨hne.symm, Or.inl hrow.symm⟩
    · exact ⟨hne.symm, Or.inr ⟨i, hi, hv, hu⟩⟩⟩
  loopless := ⟨fun _ ⟨hne, _⟩ ↦ hne rfl⟩

/-- Definitional expansion of adjacency in `tightnessGraph`. -/
lemma tightnessGraph_adj_def (ℓ : ℕ) (u v : Fin ℓ × Fin ℓ) :
    (tightnessGraph ℓ).Adj u v =
      (u ≠ v ∧ (u.1 = v.1 ∨ ∃ i < tightnessSteps ℓ,
        u ∈ tightnessColorClique ℓ i ∧ v ∈ tightnessColorClique ℓ i)) := by rfl

/-- Logical characterization of adjacency in `tightnessGraph`. -/
@[simp, grind =]
theorem tightnessGraph_adj {ℓ : ℕ} {u v : Fin ℓ × Fin ℓ} :
    (tightnessGraph ℓ).Adj u v ↔
      u ≠ v ∧ (u.1 = v.1 ∨ ∃ i < tightnessSteps ℓ,
        u ∈ tightnessColorClique ℓ i ∧ v ∈ tightnessColorClique ℓ i) := by
  rw [tightnessGraph_adj_def]

/-- Decidability of adjacency in `tightnessGraph ℓ`. -/
instance instDecidableRelTightnessGraphAdj (ℓ : ℕ) :
    DecidableRel (tightnessGraph ℓ).Adj := fun u v ↦
  decidable_of_iff
    (u ≠ v ∧ (u.1 = v.1 ∨ ∃ i ∈ Finset.range (tightnessSteps ℓ),
      u ∈ tightnessColorClique ℓ i ∧ v ∈ tightnessColorClique ℓ i))
    (by simp [tightnessGraph_adj])

/-- Every horizontal row `tightnessRowClique ℓ r` is a clique of `tightnessGraph ℓ`. -/
theorem isClique_tightnessRowClique (ℓ : ℕ) (r : Fin ℓ) :
    (tightnessGraph ℓ).IsClique (tightnessRowClique ℓ r : Set (Fin ℓ × Fin ℓ)) := by
  intro u hu v hv hne; rw [Finset.mem_coe, mem_tightnessRowClique_iff] at hu hv
  exact ⟨hne, Or.inl (hu.trans hv.symm)⟩

/-- For every `i < tightnessSteps ℓ`, `tightnessColorClique ℓ i` is a clique of
`tightnessGraph ℓ`. -/
theorem isClique_tightnessColorClique {ℓ i : ℕ} (hi : i < tightnessSteps ℓ) :
    (tightnessGraph ℓ).IsClique (tightnessColorClique ℓ i : Set (Fin ℓ × Fin ℓ)) :=
  fun _ hu _ hv hne ↦ ⟨hne, Or.inr ⟨i, hi, hu, hv⟩⟩

/-- **Clique classification for `tightnessGraph ℓ`**: every nonempty clique `X` of
`tightnessGraph ℓ` is contained either in a single horizontal row `tightnessRowClique ℓ r` or in
a single color clique `tightnessColorClique ℓ i` with `i < tightnessSteps ℓ`. -/
theorem subset_tightnessRowClique_or_tightnessColorClique_of_isClique
    {ℓ : ℕ} {X : Finset (Fin ℓ × Fin ℓ)}
    (hX : (tightnessGraph ℓ).IsClique (X : Set (Fin ℓ × Fin ℓ))) (hXne : X.Nonempty) :
    (∃ r : Fin ℓ, X ⊆ tightnessRowClique ℓ r) ∨
      (∃ i < tightnessSteps ℓ, X ⊆ tightnessColorClique ℓ i) := by
  obtain ⟨u, hu⟩ := hXne
  by_cases hrow : ∀ v ∈ X, v.1 = u.1
  · exact Or.inl ⟨u.1, fun v hv ↦ mem_tightnessRowClique_iff.mpr (hrow v hv)⟩
  · push Not at hrow; obtain ⟨v, hv, hvu⟩ := hrow
    have hne : u ≠ v := fun h ↦ hvu (congrArg Prod.fst h.symm)
    rcases (hX hu hv hne).2 with huv_row | ⟨i, hi, hui, hvi⟩
    · exact (hvu huv_row.symm).elim
    · refine Or.inr ⟨i, hi, fun w hw ↦ ?_⟩
      by_cases hwu : w.1 = u.1
      · have hwv_row : w.1 ≠ v.1 := fun h ↦ hvu (hwu.symm.trans h).symm
        have hwv_ne : w ≠ v := fun h ↦ hwv_row (congrArg Prod.fst h)
        rcases (hX hw hv hwv_ne).2 with hrow' | ⟨j, _, hwj, hvj⟩
        · exact (hwv_row hrow').elim
        · have hji : j = i := by
            by_contra hne_ji
            exact Finset.disjoint_left.mp (disjoint_tightnessColorClique hne_ji) hvj hvi
          exact hji ▸ hwj
      · have hwu_ne : w ≠ u := fun h ↦ hwu (congrArg Prod.fst h)
        rcases (hX hw hu hwu_ne).2 with hrow' | ⟨j, _, hwj, huj⟩
        · exact (hwu hrow').elim
        · have hji : j = i := by
            by_contra hne_ji
            exact Finset.disjoint_left.mp (disjoint_tightnessColorClique hne_ji) huj hui
          exact hji ▸ hwj

/-- Every clique `X` of `tightnessGraph ℓ` has cardinality at most `ℓ`. -/
theorem IsClique.card_le_tightnessGraph {ℓ : ℕ} {X : Finset (Fin ℓ × Fin ℓ)}
    (hX : (tightnessGraph ℓ).IsClique (X : Set (Fin ℓ × Fin ℓ))) : X.card ≤ ℓ := by
  by_cases hXne : X.Nonempty
  · rcases subset_tightnessRowClique_or_tightnessColorClique_of_isClique hX hXne with
      ⟨r, hr⟩ | ⟨i, _, hi⟩
    · exact (Finset.card_le_card hr).trans (card_tightnessRowClique ℓ r).le
    · exact (Finset.card_le_card hi).trans
        ((card_tightnessColorClique ℓ i).trans_le (tightnessK_le ℓ i))
  · rw [Finset.not_nonempty_iff_eq_empty.mp hXne, Finset.card_empty]; exact Nat.zero_le ℓ

/-- For `1 ≤ ℓ`, `(tightnessGraph ℓ).cliqueNum = ℓ`. -/
theorem cliqueNum_tightnessGraph_of_one_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (tightnessGraph ℓ).cliqueNum = ℓ := by
  refine le_antisymm ?_ ?_
  · obtain ⟨X, hX⟩ := exists_isMaximumClique (tightnessGraph ℓ)
    rw [← (tightnessGraph ℓ).maximumClique_card_eq_cliqueNum X hX]
    exact IsClique.card_le_tightnessGraph hX.isClique
  · have hle := (isClique_tightnessRowClique ℓ ⟨0, hℓ⟩).card_le_cliqueNum
    rwa [card_tightnessRowClique] at hle

/-- For `3 ≤ ℓ`, the clique number of `tightnessGraph ℓ` is `ℓ` (`ω(G_ℓ) = ℓ`). -/
theorem cliqueNum_tightnessGraph {ℓ : ℕ} (hℓ : 3 ≤ ℓ) : (tightnessGraph ℓ).cliqueNum = ℓ :=
  cliqueNum_tightnessGraph_of_one_le (by omega)

/-- For `3 ≤ ℓ`, the maximum clique edge count of `tightnessGraph ℓ` is `ℓ.choose 2`
(`ω'(G_ℓ) = ℓ.choose 2`). -/
theorem maxCliqueEdges_tightnessGraph {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    maxCliqueEdges (tightnessGraph ℓ) = ℓ.choose 2 := by
  rw [maxCliqueEdges_def, cliqueNum_tightnessGraph hℓ]

end TightnessGraph

/-! ### The optimal horizontal clique partition (`OPT_CP(G_ℓ) = ℓ * ℓ.choose 2`) -/

section HorizontalPartition

/-- For `1 ≤ ℓ`, `tightnessRowClique ℓ` is injective on `Fin ℓ`. -/
theorem tightnessRowClique_injective {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    Function.Injective (tightnessRowClique ℓ) := fun r₁ _ hEq ↦ by
  have hmem : (r₁, ⟨0, hℓ⟩) ∈ tightnessRowClique ℓ r₁ := mem_tightnessRowClique_iff.mpr rfl
  rwa [hEq, mem_tightnessRowClique_iff] at hmem

/-- The horizontal clique partition `{H_r | r ∈ Fin ℓ}` of `tightnessGraph ℓ` into its `ℓ` rows
of size `ℓ`. -/
def tightnessHorizPartition (ℓ : ℕ) (hℓ : 1 ≤ ℓ) : CliquePartition (tightnessGraph ℓ) where
  parts := Finset.univ.image (tightnessRowClique ℓ)
  nonempty X hX := by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hX
    exact ⟨(r, ⟨0, hℓ⟩), mem_tightnessRowClique_iff.mpr rfl⟩
  pairwiseDisjoint X₁ h₁ X₂ h₂ hne := by
    obtain ⟨r₁, _, rfl⟩ := Finset.mem_image.mp h₁; obtain ⟨r₂, _, rfl⟩ := Finset.mem_image.mp h₂
    exact disjoint_tightnessRowClique (fun hEq ↦ hne (by rw [hEq]))
  biUnion_eq_univ := by
    ext v; simp only [Finset.mem_univ, iff_true]
    exact Finset.mem_biUnion.mpr ⟨tightnessRowClique ℓ v.1,
      Finset.mem_image_of_mem _ (Finset.mem_univ v.1), mem_tightnessRowClique_iff.mpr rfl⟩
  isClique X hX := by
    obtain ⟨r, _, rfl⟩ := Finset.mem_image.mp hX; exact isClique_tightnessRowClique ℓ r

/-- Parts of `tightnessHorizPartition ℓ hℓ`. -/
@[simp]
theorem tightnessHorizPartition_parts (ℓ : ℕ) (hℓ : 1 ≤ ℓ) :
    (tightnessHorizPartition ℓ hℓ).parts = Finset.univ.image (tightnessRowClique ℓ) := by rfl

/-- The horizontal clique partition `tightnessHorizPartition ℓ hℓ` has `ℓ * ℓ.choose 2` internal
edges. -/
@[simp]
theorem edgeCount_tightnessHorizPartition {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (tightnessHorizPartition ℓ hℓ).edgeCount = ℓ * ℓ.choose 2 := by
  rw [CliquePartition.edgeCount_def, tightnessHorizPartition_parts]
  rw [Finset.sum_image (fun _ _ _ _ h ↦ tightnessRowClique_injective hℓ h)]
  simp [card_tightnessRowClique]

/-- Every clique partition of `tightnessGraph ℓ` has at most `ℓ * ℓ.choose 2` internal edges. -/
theorem edgeCount_le_mul_choose_two_tightnessGraph {ℓ : ℕ}
    (P : CliquePartition (tightnessGraph ℓ)) : P.edgeCount ≤ ℓ * ℓ.choose 2 := by
  have hdeg := P.two_mul_edgeCount_eq_sum_partOf
  have hsum : ∑ v : Fin ℓ × Fin ℓ, ((P.partOf v).card - 1) ≤ (ℓ * ℓ) * (ℓ - 1) := by
    calc ∑ v : Fin ℓ × Fin ℓ, ((P.partOf v).card - 1)
        ≤ ∑ _v : Fin ℓ × Fin ℓ, (ℓ - 1) := Finset.sum_le_sum fun v _ ↦ by
          have hcard := IsClique.card_le_tightnessGraph (P.isClique (P.partOf_mem_parts v)); omega
      _ = (ℓ * ℓ) * (ℓ - 1) := by simp
  have hchoose : 2 * (ℓ * ℓ.choose 2) = (ℓ * ℓ) * (ℓ - 1) := by
    rw [Nat.choose_two_right]
    have hmul := Nat.mul_div_cancel' (Nat.even_mul_pred_self ℓ).two_dvd
    calc 2 * (ℓ * (ℓ * (ℓ - 1) / 2)) = ℓ * (2 * (ℓ * (ℓ - 1) / 2)) := by ring
      _ = ℓ * (ℓ * (ℓ - 1)) := by rw [hmul]
      _ = (ℓ * ℓ) * (ℓ - 1) := by ring
  omega

/-- The horizontal clique partition `tightnessHorizPartition ℓ hℓ` is an optimal clique partition
of `tightnessGraph ℓ`. -/
theorem isOptimal_tightnessHorizPartition {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    (tightnessHorizPartition ℓ hℓ).IsOptimal := by
  rw [CliquePartition.isOptimal_iff_forall_le, edgeCount_tightnessHorizPartition hℓ]
  exact edgeCount_le_mul_choose_two_tightnessGraph

/-- For `1 ≤ ℓ`, `OPT_CP(G_ℓ) = ℓ * ℓ.choose 2`. -/
theorem optCliquePartitionEdges_tightnessGraph_of_one_le {ℓ : ℕ} (hℓ : 1 ≤ ℓ) :
    optCliquePartitionEdges (tightnessGraph ℓ) = ℓ * ℓ.choose 2 := by
  have hopt := isOptimal_tightnessHorizPartition hℓ
  rw [CliquePartition.isOptimal_iff] at hopt
  rw [← hopt, edgeCount_tightnessHorizPartition hℓ]

/-- For `3 ≤ ℓ`, the optimal clique partition of `tightnessGraph ℓ` has `ℓ * ℓ.choose 2` edges
(`opt_ℓ = ℓ * ℓ.choose 2`). -/
theorem optCliquePartitionEdges_tightnessGraph {ℓ : ℕ} (hℓ : 3 ≤ ℓ) :
    optCliquePartitionEdges (tightnessGraph ℓ) = ℓ * ℓ.choose 2 :=
  optCliquePartitionEdges_tightnessGraph_of_one_le (by omega)

end HorizontalPartition

end Papers.arxiv_2505_00922
