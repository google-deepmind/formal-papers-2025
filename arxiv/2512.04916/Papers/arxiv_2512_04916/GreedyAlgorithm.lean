module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Roger Lidón, Darío Martínez, Patrick
   Morris, Miquel Ortega, "Monochromatic products in random integer sets",
   arXiv:2512.04916 (v2), https://arxiv.org/abs/2512.04916v2. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Sort
public import Papers.arxiv_2512_04916.Defs

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Greedy Two-Coloring Algorithm, Forbidden Configurations, and Tail Reductions

This module formalizes the greedy two-coloring procedure, the 12-variable forbidden configurations
that obstruct it, and the probabilistic reductions to the tail `(n^{1/9}, n]` for the
two-color `(0)`-statement of *Monochromatic products in random integer sets* (`arXiv:2512.04916v2`),
proved under standard Lean axioms.

## Main declarations

- **Pairwise and triple product sets**: `finsetProd2` ($A \cdot A$), `finsetProd3`
  ($A \cdot A \cdot A$), membership characterizations (`mem_finsetProd2`, `mem_finsetProd3`), and
  monotonicity (`finsetProd2_mono`, `finsetProd3_mono`).
- **Greedy two-coloring algorithm**: `greedyStep`, `runGreedyColoring`, partition and prefix
  product-freeness invariants (`runGreedyColoring_eq_some_inv`,
  `subset_of_runGreedyColoring_eq_some`, `disjoint_of_runGreedyColoring_eq_some`,
  `union_eq_of_runGreedyColoring_eq_some`,
  `productFree_of_two_le_of_runGreedyColoring_eq_some`,
  `disjoint_finsetProd_of_two_le_of_runGreedyColoring_eq_some`), repaired product-Schur criterion
  (`not_productSchur_of_two_le_of_runGreedyColoring_eq_some`,
  `not_productSchur_of_runGreedyColoring_eq_some`,
  `not_productSchur_of_runGreedyColoring_isSome`), and the $1 \in S$ boundary witness
  (`runGreedyColoring_singleton_one`, `productSchur_singleton_one`).
- **Forbidden configurations**: `ForbiddenTuple`, `ForbiddenTuple.allFinset`,
  `ForbiddenTuple.baseSet`, `ForbiddenTuple.nonOneFinset`, `ForbiddenTuple.effectiveSize`,
  `IsForbiddenConfig`, monotonicity (`IsForbiddenConfig.mono`), multiplicative identity
  (`IsForbiddenConfig.xyzuvw_eq_def`), non-one inclusion
  (`nonOneFinset_subset_of_isForbiddenConfig`), and the failure obstruction theorem
  (`exists_isForbiddenConfig_of_runGreedyColoring_eq_none`).
- **Measurability and tail reductions**: `measurableSet_isForbiddenConfig`,
  `measurableSet_exists_isForbiddenConfig`, `measurableSet_exists_isForbiddenConfig_tail`,
  reduction of the two-color `(0)`-statement to the absence of forbidden configurations
  (`tendsto_zero_productSchur_of_noForbidden`), reduction to forbidden configurations supported
  above $n^{1/9}$ (`tendsto_zero_noForbidden_of_tail`), and their composition
  (`tendsto_zero_productSchur_of_noForbidden_tail`).

## Source correspondence

Formalizes the first half of Section 2 (`\label{sec:0-statement}`, lines 319--505) of
`main.tex` (`arXiv:2512.04916v2`) under standard Lean axioms:
- Algorithm 1: `finsetProd2`, `finsetProd3`, `greedyStep`, `runGreedyColoring`.
- Observation `\label{lemma:success_greedy}` (repaired with $1 \notin S$):
  `not_productSchur_of_runGreedyColoring_eq_some`, `not_productSchur_of_runGreedyColoring_isSome`.
- Definition `\label{def:forbidden_config}` and effective size (lines 501--504): `ForbiddenTuple`,
  `ForbiddenTuple.baseSet`, `ForbiddenTuple.nonOneFinset`, `ForbiddenTuple.effectiveSize`,
  `IsForbiddenConfig`.
- Lemma `\label{petaelgreedy}`: `exists_isForbiddenConfig_of_runGreedyColoring_eq_none`.
- Proof of Theorem `\label{thm:2_col_0_statement}` assuming Proposition `\label{lem:NoForbidden_v1}`
  (lines 429--435): `tendsto_zero_productSchur_of_noForbidden`.
- Proof of Proposition `\label{lem:NoForbidden_v1}` assuming Proposition `\label{lem:NoForbidden}`
  (lines 443--460): `tendsto_zero_noForbidden_of_tail`,
  `tendsto_zero_productSchur_of_noForbidden_tail`.

## Formalization Notes

- Observation 2.2 of `arXiv:2512.04916v2` states that if Algorithm
  1 terminates successfully on $S \subseteq [n]$, then $S$ is not product-Schur. For $1 \in S$ (for
  example $S = \{1\} \subseteq [1]$), Algorithm 1 colors $1$ red (`runGreedyColoring {1} =
  some ({1}, ∅)` in `runGreedyColoring_singleton_one`), whereas $\{1\}$ is product-Schur via the
  triple $1 \cdot 1 = 1$ (`productSchur_singleton_one`). Adding the hypothesis $1 \notin S$ (which
  is already handled separately via $\Pr(1 \in S) = p = o(1)$ in the proof of Theorem 2.1 on line
  433) yields the sharp statement `not_productSchur_of_runGreedyColoring_eq_some`.
-/

public section

namespace Papers.arxiv_2512_04916

open Asymptotics Filter MeasureTheory ProbabilityTheory
open scoped Finset Topology

/-! ### 1. Pairwise & triple product sets and Algorithm 1 -/

section GreedyColoring

/-- Pairwise product set `A · A = {x * y | x ∈ A, y ∈ A}` of a finite set `A : Finset ℕ`. -/
def finsetProd2 (A : Finset ℕ) : Finset ℕ :=
  (A ×ˢ A).image fun p ↦ p.1 * p.2

/-- Definitional equality for `finsetProd2`. -/
theorem finsetProd2_def (A : Finset ℕ) :
    finsetProd2 A = (A ×ˢ A).image fun p ↦ p.1 * p.2 := by rfl

/-- Membership characterization for `finsetProd2`. -/
@[simp, grind =]
theorem mem_finsetProd2 {A : Finset ℕ} {k : ℕ} :
    k ∈ finsetProd2 A ↔ ∃ x ∈ A, ∃ y ∈ A, x * y = k := by
  simp only [finsetProd2_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨x, y, ⟨hx, hy⟩, hmul⟩ ↦ ⟨x, hx, y, hy, hmul⟩,
    fun ⟨x, hx, y, hy, hmul⟩ ↦ ⟨x, y, ⟨hx, hy⟩, hmul⟩⟩

/-- The pairwise product set of `∅` is `∅`. -/
@[simp, grind =]
theorem finsetProd2_empty : finsetProd2 ∅ = ∅ := by
  ext k
  simp

/-- Monotonicity of `finsetProd2` under finite-set inclusion. -/
theorem finsetProd2_mono {A B : Finset ℕ} (hAB : A ⊆ B) : finsetProd2 A ⊆ finsetProd2 B := by
  intro k hk
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_finsetProd2.mp hk
  exact mem_finsetProd2.mpr ⟨x, hAB hx, y, hAB hy, rfl⟩

/-- Product introduction for `finsetProd2`. -/
theorem mul_mem_finsetProd2 {A : Finset ℕ} {x y : ℕ} (hx : x ∈ A) (hy : y ∈ A) :
    x * y ∈ finsetProd2 A :=
  mem_finsetProd2.mpr ⟨x, hx, y, hy, rfl⟩

/-- Triple product set `A · A · A = {x * y * z | x ∈ A, y ∈ A, z ∈ A}` of `A : Finset ℕ`. -/
def finsetProd3 (A : Finset ℕ) : Finset ℕ :=
  (A ×ˢ A ×ˢ A).image fun p ↦ p.1 * p.2.1 * p.2.2

/-- Definitional equality for `finsetProd3`. -/
theorem finsetProd3_def (A : Finset ℕ) :
    finsetProd3 A = (A ×ˢ A ×ˢ A).image fun p ↦ p.1 * p.2.1 * p.2.2 := by rfl

/-- Membership characterization for `finsetProd3`. -/
@[simp, grind =]
theorem mem_finsetProd3 {A : Finset ℕ} {k : ℕ} :
    k ∈ finsetProd3 A ↔ ∃ x ∈ A, ∃ y ∈ A, ∃ z ∈ A, x * y * z = k := by
  simp only [finsetProd3_def, Finset.mem_image, Finset.mem_product, Prod.exists]
  exact ⟨fun ⟨x, y, z, ⟨hx, hy, hz⟩, hmul⟩ ↦ ⟨x, hx, y, hy, z, hz, hmul⟩,
    fun ⟨x, hx, y, hy, z, hz, hmul⟩ ↦ ⟨x, y, z, ⟨hx, hy, hz⟩, hmul⟩⟩

/-- The triple product set of `∅` is `∅`. -/
@[simp, grind =]
theorem finsetProd3_empty : finsetProd3 ∅ = ∅ := by
  ext k
  simp

/-- Monotonicity of `finsetProd3` under finite-set inclusion. -/
theorem finsetProd3_mono {A B : Finset ℕ} (hAB : A ⊆ B) : finsetProd3 A ⊆ finsetProd3 B := by
  intro k hk
  obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := mem_finsetProd3.mp hk
  exact mem_finsetProd3.mpr ⟨x, hAB hx, y, hAB hy, z, hAB hz, rfl⟩

/-- Product introduction for `finsetProd3`. -/
theorem mul_mem_finsetProd3 {A : Finset ℕ} {x y z : ℕ} (hx : x ∈ A) (hy : y ∈ A) (hz : z ∈ A) :
    x * y * z ∈ finsetProd3 A :=
  mem_finsetProd3.mpr ⟨x, hx, y, hy, z, hz, rfl⟩

/-- One step of the two-color greedy coloring procedure: given current color classes `(R, B)` and
next integer `k`, places `k` in `R` if `k ∉ (R · R) ∪ (R · R · R)`, else places `k` in `B` if
`k ∉ B · B`, and otherwise fails (`none`), propagating prior failure. -/
def greedyStep (st : Option (Finset ℕ × Finset ℕ)) (k : ℕ) :
    Option (Finset ℕ × Finset ℕ) :=
  match st with
  | none => none
  | some (R, B) =>
    if k ∉ finsetProd2 R ∪ finsetProd3 R then
      some (insert k R, B)
    else if k ∉ finsetProd2 B then
      some (R, insert k B)
    else
      none

/-- Definitional equality for `greedyStep`. -/
theorem greedyStep_def (st : Option (Finset ℕ × Finset ℕ)) (k : ℕ) :
    greedyStep st k =
      match st with
      | none => none
      | some (R, B) =>
        if k ∉ finsetProd2 R ∪ finsetProd3 R then
          some (insert k R, B)
        else if k ∉ finsetProd2 B then
          some (R, insert k B)
        else
          none := by rfl

/-- `greedyStep` preserves `none`. -/
@[simp, grind =]
theorem greedyStep_none (k : ℕ) : greedyStep none k = none := by rfl

/-- Action of `greedyStep` on an active state `some (R, B)`. -/
theorem greedyStep_some (R B : Finset ℕ) (k : ℕ) :
    greedyStep (some (R, B)) k =
      if k ∉ finsetProd2 R ∪ finsetProd3 R then
        some (insert k R, B)
      else if k ∉ finsetProd2 B then
        some (R, insert k B)
      else
        none := by rfl

/-- Runs the greedy two-coloring procedure over `S : Finset ℕ` in increasing order, starting from
`(∅, ∅)` and returning `some (R, B)` on success or `none` on failure. -/
def runGreedyColoring (S : Finset ℕ) : Option (Finset ℕ × Finset ℕ) :=
  (S.sort (· ≤ ·)).foldl greedyStep (some (∅, ∅))

/-- Definitional equality for `runGreedyColoring`. -/
theorem runGreedyColoring_def (S : Finset ℕ) :
    runGreedyColoring S = (S.sort (· ≤ ·)).foldl greedyStep (some (∅, ∅)) := by rfl

/-- Running `runGreedyColoring` on `∅` returns `some (∅, ∅)`. -/
@[simp, grind =]
theorem runGreedyColoring_empty : runGreedyColoring ∅ = some (∅, ∅) := by
  simp [runGreedyColoring_def]

private lemma foldl_greedyStep_none (l : List ℕ) :
    l.foldl greedyStep none = none := by
  induction l with
  | nil => rfl
  | cons k tl ih => simpa using ih

private lemma pairwise_lt_of_le_of_nodup {l : List ℕ} (hle : l.Pairwise (· ≤ ·))
    (hnodup : l.Nodup) : l.Pairwise (· < ·) := by
  induction l with
  | nil => exact List.Pairwise.nil
  | cons a tl ih =>
    rw [List.pairwise_cons] at hle ⊢
    rw [List.nodup_cons] at hnodup
    refine ⟨fun b hb ↦ lt_of_le_of_ne (hle.1 b hb) ?_, ih hle.2 hnodup.2⟩
    rintro rfl
    exact hnodup.1 hb

private lemma pairwise_lt_sort (S : Finset ℕ) : (S.sort (· ≤ ·)).Pairwise (· < ·) :=
  pairwise_lt_of_le_of_nodup (S.pairwise_sort (· ≤ ·)) (S.sort_nodup (· ≤ ·))

private structure GreedyInv (P R B : Finset ℕ) : Prop where
  union_eq : R ∪ B = P
  disjoint : Disjoint R B
  red_cond : ∀ k ∈ R,
    k ∉ finsetProd2 (R.filter (· < k)) ∪ finsetProd3 (R.filter (· < k))
  blue_red : ∀ k ∈ B,
    k ∈ finsetProd2 (R.filter (· < k)) ∪ finsetProd3 (R.filter (· < k))
  blue_cond : ∀ k ∈ B, k ∉ finsetProd2 (B.filter (· < k))

private lemma greedyInv_empty : GreedyInv ∅ ∅ ∅ where
  union_eq := by simp
  disjoint := Finset.disjoint_empty_left ∅
  red_cond := by simp
  blue_red := by simp
  blue_cond := by simp

private lemma filter_lt_eq_self_of_forall_lt {A : Finset ℕ} {k : ℕ} (hA : ∀ x ∈ A, x < k) :
    A.filter (· < k) = A :=
  Finset.filter_eq_self.mpr hA

private lemma filter_insert_lt_self {A : Finset ℕ} {k : ℕ} (hA : ∀ x ∈ A, x < k) :
    (insert k A).filter (· < k) = A := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨hx, hlt⟩ ↦ hx.resolve_left (by omega), fun hx ↦ ⟨Or.inr hx, hA x hx⟩⟩

private lemma filter_insert_lt_of_lt (A : Finset ℕ) {m k : ℕ} (hmk : m < k) :
    (insert k A).filter (· < m) = A.filter (· < m) := by
  ext x
  simp only [Finset.mem_filter, Finset.mem_insert]
  exact ⟨fun ⟨hx, hlt⟩ ↦ ⟨hx.resolve_left (by omega), hlt⟩, fun ⟨hx, hlt⟩ ↦ ⟨Or.inr hx, hlt⟩⟩

private lemma greedyInv_step {P R B R' B' : Finset ℕ} {k : ℕ}
    (hinv : GreedyInv P R B) (hk : ∀ p ∈ P, p < k)
    (hstep : greedyStep (some (R, B)) k = some (R', B')) :
    GreedyInv (insert k P) R' B' := by
  have hRP : R ⊆ P := Finset.subset_union_left.trans_eq hinv.union_eq
  have hBP : B ⊆ P := Finset.subset_union_right.trans_eq hinv.union_eq
  have hkR_lt : ∀ x ∈ R, x < k := fun x hx ↦ hk x (hRP hx)
  have hkB_lt : ∀ x ∈ B, x < k := fun x hx ↦ hk x (hBP hx)
  have hk_not_R : k ∉ R := fun hx ↦ (lt_irrefl k) (hkR_lt k hx)
  have hk_not_B : k ∉ B := fun hx ↦ (lt_irrefl k) (hkB_lt k hx)
  rw [greedyStep_some] at hstep
  by_cases hred : k ∈ finsetProd2 R ∪ finsetProd3 R
  · by_cases hblue : k ∈ finsetProd2 B
    · simp [hred, hblue] at hstep
    · have hRB : R = R' ∧ insert k B = B' := by simpa [hred, hblue] using hstep
      rcases hRB with ⟨rfl, rfl⟩
      refine ⟨?_, ?_, hinv.red_cond, ?_, ?_⟩
      · rw [Finset.union_insert, hinv.union_eq]
      · exact Finset.disjoint_insert_right.mpr ⟨hk_not_R, hinv.disjoint⟩
      · intro m hm
        rcases Finset.mem_insert.mp hm with rfl | hmB
        · rwa [filter_lt_eq_self_of_forall_lt hkR_lt]
        · exact hinv.blue_red m hmB
      · intro m hm
        rcases Finset.mem_insert.mp hm with rfl | hmB
        · rwa [filter_insert_lt_self hkB_lt]
        · rw [filter_insert_lt_of_lt B (hkB_lt m hmB)]
          exact hinv.blue_cond m hmB
  · have hRB : insert k R = R' ∧ B = B' := by simpa [hred] using hstep
    rcases hRB with ⟨rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_, hinv.blue_cond⟩
    · rw [Finset.insert_union, hinv.union_eq]
    · exact Finset.disjoint_insert_left.mpr ⟨hk_not_B, hinv.disjoint⟩
    · intro m hm
      rcases Finset.mem_insert.mp hm with rfl | hmR
      · rwa [filter_insert_lt_self hkR_lt]
      · rw [filter_insert_lt_of_lt R (hkR_lt m hmR)]
        exact hinv.red_cond m hmR
    · intro m hmB
      rw [filter_insert_lt_of_lt R (hkB_lt m hmB)]
      exact hinv.blue_red m hmB

private lemma greedyInv_foldl_eq_some {l : List ℕ} (hl : l.Pairwise (· < ·))
    {P R₀ B₀ R B : Finset ℕ} (hinv : GreedyInv P R₀ B₀)
    (hlt : ∀ p ∈ P, ∀ x ∈ l, p < x)
    (hfold : l.foldl greedyStep (some (R₀, B₀)) = some (R, B)) :
    GreedyInv (P ∪ l.toFinset) R B := by
  induction l generalizing P R₀ B₀ with
  | nil =>
    simp only [List.foldl_nil, Option.some.injEq, Prod.mk.injEq] at hfold
    rcases hfold with ⟨rfl, rfl⟩
    simpa using hinv
  | cons k tl ih =>
    rw [List.pairwise_cons] at hl
    simp only [List.foldl_cons] at hfold
    cases hstep : greedyStep (some (R₀, B₀)) k with
    | none =>
      rw [hstep, foldl_greedyStep_none] at hfold
      cases hfold
    | some st₁ =>
      rcases st₁ with ⟨R₁, B₁⟩
      rw [hstep] at hfold
      have hinv₁ : GreedyInv (insert k P) R₁ B₁ :=
        greedyInv_step hinv (fun p hp ↦ hlt p hp k List.mem_cons_self) hstep
      have hlt₁ : ∀ p ∈ insert k P, ∀ x ∈ tl, p < x := by
        intro p hp x hx
        rcases Finset.mem_insert.mp hp with rfl | hpP
        · exact hl.1 x hx
        · exact hlt p hpP x (List.mem_cons_of_mem k hx)
      have hres := ih hl.2 hinv₁ hlt₁ hfold
      have hunion : insert k P ∪ tl.toFinset = P ∪ (k :: tl).toFinset := by
        ext x
        simp
      rwa [hunion] at hres

private lemma exists_failure_of_foldl_greedyStep_eq_none {l : List ℕ} (hl : l.Pairwise (· < ·))
    {P R₀ B₀ : Finset ℕ} (hinv : GreedyInv P R₀ B₀)
    (hlt : ∀ p ∈ P, ∀ x ∈ l, p < x)
    (hfold : l.foldl greedyStep (some (R₀, B₀)) = none) :
    ∃ (P' R B : Finset ℕ) (c : ℕ),
      c ∈ l ∧ P' ⊆ P ∪ l.toFinset ∧ (∀ p ∈ P', p < c) ∧
      GreedyInv P' R B ∧ greedyStep (some (R, B)) c = none := by
  induction l generalizing P R₀ B₀ with
  | nil => simp at hfold
  | cons k tl ih =>
    rw [List.pairwise_cons] at hl
    simp only [List.foldl_cons] at hfold
    cases hstep : greedyStep (some (R₀, B₀)) k with
    | none =>
      refine ⟨P, R₀, B₀, k, List.mem_cons_self, Finset.subset_union_left, ?_, hinv, hstep⟩
      exact fun p hp ↦ hlt p hp k List.mem_cons_self
    | some st₁ =>
      rcases st₁ with ⟨R₁, B₁⟩
      rw [hstep] at hfold
      have hinv₁ : GreedyInv (insert k P) R₁ B₁ :=
        greedyInv_step hinv (fun p hp ↦ hlt p hp k List.mem_cons_self) hstep
      have hlt₁ : ∀ p ∈ insert k P, ∀ x ∈ tl, p < x := by
        intro p hp x hx
        rcases Finset.mem_insert.mp hp with rfl | hpP
        · exact hl.1 x hx
        · exact hlt p hpP x (List.mem_cons_of_mem k hx)
      obtain ⟨P', R, B, c, hc_tl, hP'_sub, hP'_lt, hinv', hfail⟩ := ih hl.2 hinv₁ hlt₁ hfold
      refine ⟨P', R, B, c, List.mem_cons_of_mem k hc_tl, hP'_sub.trans ?_, hP'_lt, hinv', hfail⟩
      intro x hx
      simp only [Finset.mem_union, Finset.mem_insert, List.mem_toFinset, List.mem_cons] at hx ⊢
      tauto

private lemma greedyInv_of_runGreedyColoring_eq_some {S R B : Finset ℕ}
    (hrun : runGreedyColoring S = some (R, B)) : GreedyInv S R B := by
  have h := greedyInv_foldl_eq_some (pairwise_lt_sort S) greedyInv_empty (by simp)
    (by rwa [← runGreedyColoring_def])
  simpa [Finset.sort_toFinset] using h

private lemma notMem_blue_zero_of_greedyInv {P R B : Finset ℕ} (hinv : GreedyInv P R B) :
    0 ∉ B := by
  intro h0
  have hbr := hinv.blue_red 0 h0
  have hempty : R.filter (· < 0) = ∅ := by ext x; simp
  rw [hempty] at hbr
  simp at hbr

private lemma disjoint_filter_two_le_red_of_greedyInv {P R B : Finset ℕ}
    (hinv : GreedyInv P R B) :
    Disjoint (R.filter (2 ≤ ·)) (finsetProd2 (R.filter (2 ≤ ·))) ∧
      Disjoint (R.filter (2 ≤ ·)) (finsetProd3 (R.filter (2 ≤ ·))) := by
  refine ⟨Finset.disjoint_left.mpr ?_, Finset.disjoint_left.mpr ?_⟩
  · intro k hk hprod
    obtain ⟨hkR, _⟩ := Finset.mem_filter.mp hk
    obtain ⟨x, hx, y, hy, rfl⟩ := mem_finsetProd2.mp hprod
    obtain ⟨hxR, hx2⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyR, hy2⟩ := Finset.mem_filter.mp hy
    have hlt_x : x < x * y := lt_mul_of_one_lt_right (by omega) (by omega)
    have hlt_y : y < x * y := lt_mul_of_one_lt_left (by omega) (by omega)
    have hmem : x * y ∈ finsetProd2 (R.filter (· < x * y)) :=
      mul_mem_finsetProd2 (Finset.mem_filter.mpr ⟨hxR, hlt_x⟩)
        (Finset.mem_filter.mpr ⟨hyR, hlt_y⟩)
    exact hinv.red_cond (x * y) hkR (Finset.mem_union_left _ hmem)
  · intro k hk hprod
    obtain ⟨hkR, _⟩ := Finset.mem_filter.mp hk
    obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := mem_finsetProd3.mp hprod
    obtain ⟨hxR, hx2⟩ := Finset.mem_filter.mp hx
    obtain ⟨hyR, hy2⟩ := Finset.mem_filter.mp hy
    obtain ⟨hzR, hz2⟩ := Finset.mem_filter.mp hz
    have hyz : 1 < y * z := by nlinarith
    have hxz : 1 < x * z := by nlinarith
    have hxy : 1 < x * y := by nlinarith
    have hlt_x : x < x * y * z := by
      rw [mul_assoc]
      exact lt_mul_of_one_lt_right (by omega) hyz
    have hlt_y : y < x * y * z := by
      have : x * y * z = y * (x * z) := by ring
      rw [this]
      exact lt_mul_of_one_lt_right (by omega) hxz
    have hlt_z : z < x * y * z := lt_mul_of_one_lt_left (by omega) hxy
    have hmem : x * y * z ∈ finsetProd3 (R.filter (· < x * y * z)) :=
      mul_mem_finsetProd3 (Finset.mem_filter.mpr ⟨hxR, hlt_x⟩)
        (Finset.mem_filter.mpr ⟨hyR, hlt_y⟩) (Finset.mem_filter.mpr ⟨hzR, hlt_z⟩)
    exact hinv.red_cond (x * y * z) hkR (Finset.mem_union_right _ hmem)

private lemma disjoint_filter_two_le_blue_of_greedyInv {P R B : Finset ℕ}
    (hinv : GreedyInv P R B) :
    Disjoint (B.filter (2 ≤ ·)) (finsetProd2 (B.filter (2 ≤ ·))) := by
  refine Finset.disjoint_left.mpr ?_
  intro k hk hprod
  obtain ⟨hkB, _⟩ := Finset.mem_filter.mp hk
  obtain ⟨x, hx, y, hy, rfl⟩ := mem_finsetProd2.mp hprod
  obtain ⟨hxB, hx2⟩ := Finset.mem_filter.mp hx
  obtain ⟨hyB, hy2⟩ := Finset.mem_filter.mp hy
  have hlt_x : x < x * y := lt_mul_of_one_lt_right (by omega) (by omega)
  have hlt_y : y < x * y := lt_mul_of_one_lt_left (by omega) (by omega)
  have hmem : x * y ∈ finsetProd2 (B.filter (· < x * y)) :=
    mul_mem_finsetProd2 (Finset.mem_filter.mpr ⟨hxB, hlt_x⟩)
      (Finset.mem_filter.mpr ⟨hyB, hlt_y⟩)
  exact hinv.blue_cond (x * y) hkB hmem

/-- Complete loop invariant when `runGreedyColoring S` succeeds with `some (R, B)`: `R` and `B`
partition `S` into disjoint subsets, every `k ∈ R` avoids products of two or three strictly smaller
elements of `R`, and every `k ∈ B` lies in `(R_{< k} · R_{< k}) ∪ (R_{< k} · R_{< k} · R_{< k})`
while avoiding products of two strictly smaller elements of `B`. -/
theorem runGreedyColoring_eq_some_inv {S R B : Finset ℕ}
    (hrun : runGreedyColoring S = some (R, B)) :
    R ⊆ S ∧ B ⊆ S ∧ Disjoint R B ∧ R ∪ B = S ∧
      (∀ k ∈ R, k ∉ finsetProd2 (R.filter (· < k)) ∪ finsetProd3 (R.filter (· < k))) ∧
      (∀ k ∈ B, k ∈ finsetProd2 (R.filter (· < k)) ∪ finsetProd3 (R.filter (· < k)) ∧
        k ∉ finsetProd2 (B.filter (· < k))) := by
  have hinv := greedyInv_of_runGreedyColoring_eq_some hrun
  exact ⟨Finset.subset_union_left.trans_eq hinv.union_eq,
    Finset.subset_union_right.trans_eq hinv.union_eq, hinv.disjoint, hinv.union_eq,
    hinv.red_cond, fun k hk ↦ ⟨hinv.blue_red k hk, hinv.blue_cond k hk⟩⟩

/-- If `runGreedyColoring S = some (R, B)`, then `R ⊆ S` and `B ⊆ S`. -/
theorem subset_of_runGreedyColoring_eq_some {S R B : Finset ℕ}
    (hrun : runGreedyColoring S = some (R, B)) : R ⊆ S ∧ B ⊆ S :=
  let h := runGreedyColoring_eq_some_inv hrun
  ⟨h.1, h.2.1⟩

/-- If `runGreedyColoring S = some (R, B)`, then `R` and `B` are disjoint. -/
theorem disjoint_of_runGreedyColoring_eq_some {S R B : Finset ℕ}
    (hrun : runGreedyColoring S = some (R, B)) : Disjoint R B :=
  (runGreedyColoring_eq_some_inv hrun).2.2.1

/-- If `runGreedyColoring S = some (R, B)`, then `R ∪ B = S`. -/
theorem union_eq_of_runGreedyColoring_eq_some {S R B : Finset ℕ}
    (hrun : runGreedyColoring S = some (R, B)) : R ∪ B = S :=
  (runGreedyColoring_eq_some_inv hrun).2.2.2.1

/-- When every element of `S` is at least `2` and `runGreedyColoring S = some (R, B)`, `R` is
disjoint from `R · R` and `R · R · R`, and `B` is disjoint from `B · B`. -/
theorem disjoint_finsetProd_of_two_le_of_runGreedyColoring_eq_some {S R B : Finset ℕ}
    (hS : ∀ s ∈ S, 2 ≤ s) (hrun : runGreedyColoring S = some (R, B)) :
    Disjoint R (finsetProd2 R) ∧ Disjoint R (finsetProd3 R) ∧ Disjoint B (finsetProd2 B) := by
  have hinv := greedyInv_of_runGreedyColoring_eq_some hrun
  have hR_sub : R ⊆ S := Finset.subset_union_left.trans_eq hinv.union_eq
  have hB_sub : B ⊆ S := Finset.subset_union_right.trans_eq hinv.union_eq
  have hR_eq : R.filter (2 ≤ ·) = R := Finset.filter_eq_self.mpr fun x hx ↦ hS x (hR_sub hx)
  have hB_eq : B.filter (2 ≤ ·) = B := Finset.filter_eq_self.mpr fun x hx ↦ hS x (hB_sub hx)
  have hred := disjoint_filter_two_le_red_of_greedyInv hinv
  have hblue := disjoint_filter_two_le_blue_of_greedyInv hinv
  rw [hR_eq] at hred
  rw [hB_eq] at hblue
  exact ⟨hred.1, hred.2, hblue⟩

/-- When every element of `S` is at least `2` and `runGreedyColoring S = some (R, B)`, both color
classes `R` and `B` are multiplicatively product-free. -/
theorem productFree_of_two_le_of_runGreedyColoring_eq_some {S R B : Finset ℕ}
    (hS : ∀ s ∈ S, 2 ≤ s) (hrun : runGreedyColoring S = some (R, B)) :
    (∀ x ∈ R, ∀ y ∈ R, x * y ∉ R) ∧ (∀ x ∈ B, ∀ y ∈ B, x * y ∉ B) := by
  obtain ⟨hR2, -, hB2⟩ := disjoint_finsetProd_of_two_le_of_runGreedyColoring_eq_some hS hrun
  refine ⟨fun x hx y hy hxy ↦ Finset.disjoint_left.mp hR2 hxy (mul_mem_finsetProd2 hx hy),
    fun x hx y hy hxy ↦ Finset.disjoint_left.mp hB2 hxy (mul_mem_finsetProd2 hx hy)⟩

/-- If every element of `S` is at least `2` and `runGreedyColoring S = some (R, B)`, then `S` is
not two-color product-Schur. -/
theorem not_productSchur_of_two_le_of_runGreedyColoring_eq_some {S R B : Finset ℕ}
    (hS : ∀ s ∈ S, 2 ≤ s) (hrun : runGreedyColoring S = some (R, B)) :
    ¬ ProductSchur (S : Set ℕ) := by
  obtain ⟨hRfree, hBfree⟩ := productFree_of_two_le_of_runGreedyColoring_eq_some hS hrun
  have hunion : R ∪ B = S := union_eq_of_runGreedyColoring_eq_some hrun
  intro hschur
  let c : ℕ → Fin 2 := fun k ↦ if k ∈ R then 0 else 1
  obtain ⟨a, haS, b, hbS, d, hdS, hmul, hcab, hcbd⟩ := (isProductSchur_iff.mp hschur) c
  rw [Finset.mem_coe, ← hunion, Finset.mem_union] at haS hbS hdS
  by_cases haR : a ∈ R
  · have hbR : b ∈ R := by
      by_contra hbR
      simp [c, haR, hbR] at hcab
    have hdR : d ∈ R := by
      by_contra hdR
      simp [c, hbR, hdR] at hcbd
    exact hRfree a haR b hbR (hmul.symm ▸ hdR)
  · have haB : a ∈ B := haS.resolve_left haR
    have hbR : b ∉ R := by
      intro hbR
      simp [c, haR, hbR] at hcab
    have hdR : d ∉ R := by
      intro hdR
      simp [c, hbR, hdR] at hcbd
    exact hBfree a haB b (hbS.resolve_left hbR) (hmul.symm ▸ hdS.resolve_left hdR)

/-- Repaired greedy coloring criterion: if `S ⊆ Finset.Icc 1 n`, `1 ∉ S`, and
`runGreedyColoring S = some (R, B)`, then `S` is not two-color product-Schur. -/
theorem not_productSchur_of_runGreedyColoring_eq_some {S R B : Finset ℕ} {n : ℕ}
    (hSn : S ⊆ Finset.Icc 1 n) (h1 : 1 ∉ S) (hrun : runGreedyColoring S = some (R, B)) :
    ¬ ProductSchur (S : Set ℕ) := by
  refine not_productSchur_of_two_le_of_runGreedyColoring_eq_some (fun s hs ↦ ?_) hrun
  have hs1 : 1 ≤ s := (Finset.mem_Icc.mp (hSn hs)).1
  have hne : s ≠ 1 := fun heq ↦ h1 (heq ▸ hs)
  omega

/-- `Option.isSome` form of `not_productSchur_of_runGreedyColoring_eq_some`: if
`S ⊆ Finset.Icc 1 n`, `1 ∉ S`, and `(runGreedyColoring S).isSome`, then `S` is not two-color
product-Schur. -/
theorem not_productSchur_of_runGreedyColoring_isSome {S : Finset ℕ} {n : ℕ}
    (hSn : S ⊆ Finset.Icc 1 n) (h1 : 1 ∉ S) (hrun : (runGreedyColoring S).isSome) :
    ¬ ProductSchur (S : Set ℕ) := by
  obtain ⟨⟨R, B⟩, hRB⟩ := Option.isSome_iff_exists.mp hrun
  exact not_productSchur_of_runGreedyColoring_eq_some hSn h1 hRB

/-- Boundary witness on `{1}`: `runGreedyColoring {1}` terminates with `some ({1}, ∅)`. -/
@[simp, grind =]
theorem runGreedyColoring_singleton_one : runGreedyColoring {1} = some ({1}, ∅) := by
  simp [runGreedyColoring_def, greedyStep_some]

/-- Boundary witness on `{1}`: `{1}` is two-color product-Schur via `1 * 1 = 1`, showing that the
hypothesis `1 ∉ S` in `not_productSchur_of_runGreedyColoring_eq_some` cannot be omitted. -/
theorem productSchur_singleton_one : ProductSchur ({1} : Set ℕ) :=
  isProductSchur_iff.mpr fun _ ↦
    ⟨1, Set.mem_singleton 1, 1, Set.mem_singleton 1, 1, Set.mem_singleton 1, mul_one 1, rfl, rfl⟩

end GreedyColoring

/-! ### 2. Forbidden configurations & failure of Algorithm 1 -/

section ForbiddenConfigs

/-- A 12-tuple `M = (a, b, c, d, e, f, x, y, z, u, v, w)` of natural numbers representing a
candidate forbidden configuration for the two-color greedy coloring procedure. -/
@[ext]
structure ForbiddenTuple where
  /-- First blue factor of `c = a * b`. -/
  a : ℕ
  /-- Second blue factor of `c = a * b`. -/
  b : ℕ
  /-- Uncolorable product `c = a * b = d * e * f`. -/
  c : ℕ
  /-- First red factor of `c = d * e * f`. -/
  d : ℕ
  /-- Second red factor of `c = d * e * f`. -/
  e : ℕ
  /-- Third factor (`∈ S ∪ {1}`) of `c = d * e * f`. -/
  f : ℕ
  /-- First red factor of `a = x * y * z`. -/
  x : ℕ
  /-- Second red factor of `a = x * y * z`. -/
  y : ℕ
  /-- Third factor (`∈ S ∪ {1}`) of `a = x * y * z`. -/
  z : ℕ
  /-- First red factor of `b = u * v * w`. -/
  u : ℕ
  /-- Second red factor of `b = u * v * w`. -/
  v : ℕ
  /-- Third factor (`∈ S ∪ {1}`) of `b = u * v * w`. -/
  w : ℕ
  deriving DecidableEq, Repr

/-- Trivial all-zero inhabitant of `ForbiddenTuple`. -/
instance instInhabitedForbiddenTuple : Inhabited ForbiddenTuple :=
  ⟨⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩⟩

/-- `ForbiddenTuple` is countable via injection into a 12-fold product of `ℕ`. -/
instance instCountableForbiddenTuple : Countable ForbiddenTuple := by
  refine Function.Injective.countable
    (f := fun M : ForbiddenTuple ↦
      (M.a, M.b, M.c, M.d, M.e, M.f, M.x, M.y, M.z, M.u, M.v, M.w)) ?_
  intro M₁ M₂ h
  simp only [Prod.mk.injEq] at h
  ext <;> tauto

/-- Finite set of all 12 entries of `M : ForbiddenTuple`. -/
def ForbiddenTuple.allFinset (M : ForbiddenTuple) : Finset ℕ :=
  {M.a, M.b, M.c, M.d, M.e, M.f, M.x, M.y, M.z, M.u, M.v, M.w}

/-- Definitional equality for `ForbiddenTuple.allFinset`. -/
theorem ForbiddenTuple.allFinset_def (M : ForbiddenTuple) :
    M.allFinset = {M.a, M.b, M.c, M.d, M.e, M.f, M.x, M.y, M.z, M.u, M.v, M.w} := by rfl

/-- Membership characterization for `ForbiddenTuple.allFinset`. -/
@[simp, grind =]
theorem ForbiddenTuple.mem_allFinset {M : ForbiddenTuple} {k : ℕ} :
    k ∈ M.allFinset ↔
      k = M.a ∨ k = M.b ∨ k = M.c ∨ k = M.d ∨ k = M.e ∨ k = M.f ∨
        k = M.x ∨ k = M.y ∨ k = M.z ∨ k = M.u ∨ k = M.v ∨ k = M.w := by
  simp [ForbiddenTuple.allFinset_def]

/-- Red base set `A = {x, y, z, d, e, f, u, v, w} \ {1}` of `M : ForbiddenTuple`. -/
def ForbiddenTuple.baseSet (M : ForbiddenTuple) : Finset ℕ :=
  ({M.x, M.y, M.z, M.d, M.e, M.f, M.u, M.v, M.w} : Finset ℕ) \ {1}

/-- Definitional equality for `ForbiddenTuple.baseSet`. -/
theorem ForbiddenTuple.baseSet_def (M : ForbiddenTuple) :
    M.baseSet = ({M.x, M.y, M.z, M.d, M.e, M.f, M.u, M.v, M.w} : Finset ℕ) \ {1} := by rfl

/-- Membership characterization for `ForbiddenTuple.baseSet`. -/
@[simp, grind =]
theorem ForbiddenTuple.mem_baseSet {M : ForbiddenTuple} {k : ℕ} :
    k ∈ M.baseSet ↔
      (k = M.x ∨ k = M.y ∨ k = M.z ∨ k = M.d ∨ k = M.e ∨ k = M.f ∨
        k = M.u ∨ k = M.v ∨ k = M.w) ∧ k ≠ 1 := by
  simp [ForbiddenTuple.baseSet_def]

/-- Finite set of all distinct entries of `M : ForbiddenTuple` different from `1`. -/
def ForbiddenTuple.nonOneFinset (M : ForbiddenTuple) : Finset ℕ :=
  M.allFinset \ {1}

/-- Definitional equality for `ForbiddenTuple.nonOneFinset`. -/
theorem ForbiddenTuple.nonOneFinset_def (M : ForbiddenTuple) :
    M.nonOneFinset = M.allFinset \ {1} := by rfl

/-- Membership characterization for `ForbiddenTuple.nonOneFinset`. -/
@[simp, grind =]
theorem ForbiddenTuple.mem_nonOneFinset {M : ForbiddenTuple} {k : ℕ} :
    k ∈ M.nonOneFinset ↔ k ∈ M.allFinset ∧ k ≠ 1 := by
  simp [ForbiddenTuple.nonOneFinset_def]

/-- Effective size of `M : ForbiddenTuple`: the number of distinct entries of `M` different from
`1`. -/
def ForbiddenTuple.effectiveSize (M : ForbiddenTuple) : ℕ :=
  #M.nonOneFinset

/-- Definitional equality for `ForbiddenTuple.effectiveSize`. -/
theorem ForbiddenTuple.effectiveSize_def (M : ForbiddenTuple) :
    M.effectiveSize = #M.nonOneFinset := by rfl

/-- `IsForbiddenConfig S M` states that `M = (a, b, c, d, e, f, x, y, z, u, v, w)` is a forbidden
configuration in `S : Set ℕ`:
- (i) `c = a * b`, `a * b = d * e * f`, `a = x * y * z`, and `b = u * v * w`;
- (ii) `a, b, c, d, e, x, y, u, v ∈ S` and `f, z, w ∈ S ∪ {1}`;
- (iii) `a` and `b` are distinct from `c, d, e, f, x, y, z, u, v, w`;
- (iv) `A = {x, y, z, d, e, f, u, v, w} \ {1}` is disjoint from `A · A` and `A · A · A`. -/
def IsForbiddenConfig (S : Set ℕ) (M : ForbiddenTuple) : Prop :=
  (M.c = M.a * M.b ∧ M.a * M.b = M.d * M.e * M.f ∧
    M.a = M.x * M.y * M.z ∧ M.b = M.u * M.v * M.w) ∧
  (M.a ∈ S ∧ M.b ∈ S ∧ M.c ∈ S ∧ M.d ∈ S ∧ M.e ∈ S ∧ M.x ∈ S ∧ M.y ∈ S ∧ M.u ∈ S ∧ M.v ∈ S ∧
    (M.f ∈ S ∨ M.f = 1) ∧ (M.z ∈ S ∨ M.z = 1) ∧ (M.w ∈ S ∨ M.w = 1)) ∧
  (M.a ∉ ({M.c, M.d, M.e, M.f, M.x, M.y, M.z, M.u, M.v, M.w} : Finset ℕ) ∧
    M.b ∉ ({M.c, M.d, M.e, M.f, M.x, M.y, M.z, M.u, M.v, M.w} : Finset ℕ)) ∧
  (Disjoint M.baseSet (finsetProd2 M.baseSet) ∧ Disjoint M.baseSet (finsetProd3 M.baseSet))

/-- Definitional equality for `IsForbiddenConfig`. -/
theorem isForbiddenConfig_def (S : Set ℕ) (M : ForbiddenTuple) :
    IsForbiddenConfig S M =
      ((M.c = M.a * M.b ∧ M.a * M.b = M.d * M.e * M.f ∧
        M.a = M.x * M.y * M.z ∧ M.b = M.u * M.v * M.w) ∧
      (M.a ∈ S ∧ M.b ∈ S ∧ M.c ∈ S ∧ M.d ∈ S ∧ M.e ∈ S ∧ M.x ∈ S ∧ M.y ∈ S ∧ M.u ∈ S ∧ M.v ∈ S ∧
        (M.f ∈ S ∨ M.f = 1) ∧ (M.z ∈ S ∨ M.z = 1) ∧ (M.w ∈ S ∨ M.w = 1)) ∧
      (M.a ∉ ({M.c, M.d, M.e, M.f, M.x, M.y, M.z, M.u, M.v, M.w} : Finset ℕ) ∧
        M.b ∉ ({M.c, M.d, M.e, M.f, M.x, M.y, M.z, M.u, M.v, M.w} : Finset ℕ)) ∧
      (Disjoint M.baseSet (finsetProd2 M.baseSet) ∧
        Disjoint M.baseSet (finsetProd3 M.baseSet))) := by rfl

/-- Characterization of `IsForbiddenConfig`. -/
@[simp, grind =]
theorem isForbiddenConfig_iff {S : Set ℕ} {M : ForbiddenTuple} :
    IsForbiddenConfig S M ↔
      (M.c = M.a * M.b ∧ M.a * M.b = M.d * M.e * M.f ∧
        M.a = M.x * M.y * M.z ∧ M.b = M.u * M.v * M.w) ∧
      (M.a ∈ S ∧ M.b ∈ S ∧ M.c ∈ S ∧ M.d ∈ S ∧ M.e ∈ S ∧ M.x ∈ S ∧ M.y ∈ S ∧ M.u ∈ S ∧ M.v ∈ S ∧
        (M.f ∈ S ∨ M.f = 1) ∧ (M.z ∈ S ∨ M.z = 1) ∧ (M.w ∈ S ∨ M.w = 1)) ∧
      (M.a ∉ ({M.c, M.d, M.e, M.f, M.x, M.y, M.z, M.u, M.v, M.w} : Finset ℕ) ∧
        M.b ∉ ({M.c, M.d, M.e, M.f, M.x, M.y, M.z, M.u, M.v, M.w} : Finset ℕ)) ∧
      (Disjoint M.baseSet (finsetProd2 M.baseSet) ∧
        Disjoint M.baseSet (finsetProd3 M.baseSet)) := Iff.rfl

/-- Monotonicity of `IsForbiddenConfig` under set inclusion. -/
theorem IsForbiddenConfig.mono {S T : Set ℕ} {M : ForbiddenTuple} (h : IsForbiddenConfig S M)
    (hST : S ⊆ T) : IsForbiddenConfig T M := by
  obtain ⟨h1, ⟨ha, hb, hc, hd, he, hx, hy, hu, hv, hf, hz, hw⟩, h3, h4⟩ :=
    isForbiddenConfig_iff.mp h
  refine isForbiddenConfig_iff.mpr ⟨h1, ⟨hST ha, hST hb, hST hc, hST hd, hST he, hST hx, hST hy,
    hST hu, hST hv, hf.imp_left fun h' ↦ hST h', hz.imp_left fun h' ↦ hST h',
    hw.imp_left fun h' ↦ hST h'⟩, h3, h4⟩

/-- Fundamental multiplicative relation `x * y * z * u * v * w = d * e * f` of any forbidden
configuration. -/
theorem IsForbiddenConfig.xyzuvw_eq_def {S : Set ℕ} {M : ForbiddenTuple}
    (h : IsForbiddenConfig S M) :
    M.x * M.y * M.z * M.u * M.v * M.w = M.d * M.e * M.f := by
  obtain ⟨⟨_, hab, ha, hb⟩, -, -, -⟩ := isForbiddenConfig_iff.mp h
  calc
    M.x * M.y * M.z * M.u * M.v * M.w = (M.x * M.y * M.z) * (M.u * M.v * M.w) := by ring
    _ = M.a * M.b := by rw [← ha, ← hb]
    _ = M.d * M.e * M.f := hab

/-- Every non-`1` entry of a forbidden configuration in `S` belongs to `S`. -/
theorem nonOneFinset_subset_of_isForbiddenConfig {S : Set ℕ} {M : ForbiddenTuple}
    (hM : IsForbiddenConfig S M) : (M.nonOneFinset : Set ℕ) ⊆ S := by
  obtain ⟨-, ⟨ha, hb, hc, hd, he, hx, hy, hu, hv, hf, hz, hw⟩, -, -⟩ :=
    isForbiddenConfig_iff.mp hM
  intro k hk
  rw [Finset.mem_coe, ForbiddenTuple.mem_nonOneFinset, ForbiddenTuple.mem_allFinset] at hk
  obtain ⟨hk_eq, hk_ne⟩ := hk
  rcases hk_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact ha
  · exact hb
  · exact hc
  · exact hd
  · exact he
  · exact hf.resolve_right hk_ne
  · exact hx
  · exact hy
  · exact hz.resolve_right hk_ne
  · exact hu
  · exact hv
  · exact hw.resolve_right hk_ne

private lemma exists_triple_of_mem_prod2_or_prod3 {R : Finset ℕ} {k : ℕ}
    (hk : k ∈ finsetProd2 R ∪ finsetProd3 R) :
    ∃ x ∈ R, ∃ y ∈ R, ∃ z, (z ∈ R ∨ z = 1) ∧ x * y * z = k := by
  rcases Finset.mem_union.mp hk with h2 | h3
  · obtain ⟨x, hx, y, hy, rfl⟩ := mem_finsetProd2.mp h2
    exact ⟨x, hx, y, hy, 1, Or.inr rfl, mul_one (x * y)⟩
  · obtain ⟨x, hx, y, hy, z, hz, rfl⟩ := mem_finsetProd3.mp h3
    exact ⟨x, hx, y, hy, z, Or.inl hz, rfl⟩

/-- Failure of `runGreedyColoring`: if `1 ∉ S` and `runGreedyColoring S = none`, then `S` contains
a forbidden configuration `M : ForbiddenTuple`. -/
theorem exists_isForbiddenConfig_of_runGreedyColoring_eq_none {S : Finset ℕ}
    (h1 : 1 ∉ S) (hfail : runGreedyColoring S = none) :
    ∃ M : ForbiddenTuple, IsForbiddenConfig (S : Set ℕ) M := by
  rw [runGreedyColoring_def] at hfail
  obtain ⟨P, R, B, c, hc_sort, hP_sub, hP_lt, hinv, hstep⟩ :=
    exists_failure_of_foldl_greedyStep_eq_none (pairwise_lt_sort S) greedyInv_empty (by simp) hfail
  have hcS : c ∈ S := (Finset.mem_sort (· ≤ ·)).mp hc_sort
  have hPS : P ⊆ S := by
    simpa [Finset.sort_toFinset] using hP_sub
  have hRP : R ⊆ P := Finset.subset_union_left.trans_eq hinv.union_eq
  have hBP : B ⊆ P := Finset.subset_union_right.trans_eq hinv.union_eq
  have hRS : R ⊆ S := hRP.trans hPS
  have hBS : B ⊆ S := hBP.trans hPS
  rw [greedyStep_some] at hstep
  have hred : c ∈ finsetProd2 R ∪ finsetProd3 R := by
    by_contra hnot
    simp [hnot] at hstep
  have hblue : c ∈ finsetProd2 B := by
    by_contra hnot
    simp [hred, hnot] at hstep
  obtain ⟨a, haB, b, hbB, hab_eq⟩ := mem_finsetProd2.mp hblue
  have ha0 : a ≠ 0 := fun h0 ↦ notMem_blue_zero_of_greedyInv hinv (h0 ▸ haB)
  have hb0 : b ≠ 0 := fun h0 ↦ notMem_blue_zero_of_greedyInv hinv (h0 ▸ hbB)
  have ha1 : a ≠ 1 := fun h ↦ h1 (hBS (h ▸ haB))
  have hb1 : b ≠ 1 := fun h ↦ h1 (hBS (h ▸ hbB))
  have hc0 : c ≠ 0 := by rw [← hab_eq]; exact mul_ne_zero ha0 hb0
  obtain ⟨d, hdR, e, heR, f, hfR1, hdef_eq⟩ := exists_triple_of_mem_prod2_or_prod3 hred
  have ha_prod : a ∈ finsetProd2 R ∪ finsetProd3 R := by
    have hsub : R.filter (· < a) ⊆ R := Finset.filter_subset _ R
    exact Finset.union_subset_union (finsetProd2_mono hsub) (finsetProd3_mono hsub)
      (hinv.blue_red a haB)
  have hb_prod : b ∈ finsetProd2 R ∪ finsetProd3 R := by
    have hsub : R.filter (· < b) ⊆ R := Finset.filter_subset _ R
    exact Finset.union_subset_union (finsetProd2_mono hsub) (finsetProd3_mono hsub)
      (hinv.blue_red b hbB)
  obtain ⟨x, hxR, y, hyR, z, hzR1, hxyz_eq⟩ := exists_triple_of_mem_prod2_or_prod3 ha_prod
  obtain ⟨u, huR, v, hvR, w, hwR1, huvw_eq⟩ := exists_triple_of_mem_prod2_or_prod3 hb_prod
  let M : ForbiddenTuple := ⟨a, b, c, d, e, f, x, y, z, u, v, w⟩
  refine ⟨M, isForbiddenConfig_iff.mpr ⟨?_, ?_, ?_, ?_⟩⟩
  · exact ⟨hab_eq.symm, hab_eq.trans hdef_eq.symm, hxyz_eq.symm, huvw_eq.symm⟩
  · refine ⟨hBS haB, hBS hbB, hcS, hRS hdR, hRS heR, hRS hxR, hRS hyR, hRS huR, hRS hvR,
      hfR1.imp_left fun h ↦ hRS h, hzR1.imp_left fun h ↦ hRS h, hwR1.imp_left fun h ↦ hRS h⟩
  · have hne_of_blue : ∀ t ∈ B, t ≠ 1 →
        t ∉ ({c, d, e, f, x, y, z, u, v, w} : Finset ℕ) := by
      intro t htB ht1 ht_mem
      have ht_lt_c : t < c := hP_lt t (hBP htB)
      have ht_not_R : t ∉ R := Finset.disjoint_right.mp hinv.disjoint htB
      simp only [Finset.mem_insert, Finset.mem_singleton] at ht_mem
      rcases ht_mem with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact (lt_irrefl t) ht_lt_c
      · exact ht_not_R hdR
      · exact ht_not_R heR
      · exact hfR1.elim ht_not_R ht1
      · exact ht_not_R hxR
      · exact ht_not_R hyR
      · exact hzR1.elim ht_not_R ht1
      · exact ht_not_R huR
      · exact ht_not_R hvR
      · exact hwR1.elim ht_not_R ht1
    exact ⟨hne_of_blue a haB ha1, hne_of_blue b hbB hb1⟩
  · have hbase_sub : M.baseSet ⊆ R.filter (2 ≤ ·) := by
      intro t ht
      obtain ⟨ht_eq, ht1⟩ := ForbiddenTuple.mem_baseSet.mp ht
      have htR_and_ne0 : t ∈ R ∧ t ≠ 0 := by
        rcases ht_eq with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact ⟨hxR, fun h0 ↦ ha0 (by rw [← hxyz_eq, h0]; simp)⟩
        · exact ⟨hyR, fun h0 ↦ ha0 (by rw [← hxyz_eq, h0]; simp)⟩
        · exact ⟨hzR1.resolve_right ht1, fun h0 ↦ ha0 (by rw [← hxyz_eq, h0]; simp)⟩
        · exact ⟨hdR, fun h0 ↦ hc0 (by rw [← hdef_eq, h0]; simp)⟩
        · exact ⟨heR, fun h0 ↦ hc0 (by rw [← hdef_eq, h0]; simp)⟩
        · exact ⟨hfR1.resolve_right ht1, fun h0 ↦ hc0 (by rw [← hdef_eq, h0]; simp)⟩
        · exact ⟨huR, fun h0 ↦ hb0 (by rw [← huvw_eq, h0]; simp)⟩
        · exact ⟨hvR, fun h0 ↦ hb0 (by rw [← huvw_eq, h0]; simp)⟩
        · exact ⟨hwR1.resolve_right ht1, fun h0 ↦ hb0 (by rw [← huvw_eq, h0]; simp)⟩
      exact Finset.mem_filter.mpr ⟨htR_and_ne0.1, by omega⟩
    obtain ⟨hdisj2, hdisj3⟩ := disjoint_filter_two_le_red_of_greedyInv hinv
    exact ⟨hdisj2.mono hbase_sub (finsetProd2_mono hbase_sub),
      hdisj3.mono hbase_sub (finsetProd3_mono hbase_sub)⟩

end ForbiddenConfigs

/-! ### 3. Measurability & probabilistic reductions to the tail `(n^{1/9}, n]` -/

section ProbabilisticReductions

private lemma measurableSet_and {P Q : Set ℕ → Prop}
    (hP : MeasurableSet {S : Set ℕ | P S}) (hQ : MeasurableSet {S : Set ℕ | Q S}) :
    MeasurableSet {S : Set ℕ | P S ∧ Q S} :=
  hP.inter hQ

private lemma measurableSet_or {P Q : Set ℕ → Prop}
    (hP : MeasurableSet {S : Set ℕ | P S}) (hQ : MeasurableSet {S : Set ℕ | Q S}) :
    MeasurableSet {S : Set ℕ | P S ∨ Q S} :=
  hP.union hQ

/-- For each fixed `M : ForbiddenTuple`, `{S : Set ℕ | IsForbiddenConfig S M}` is measurable. -/
theorem measurableSet_isForbiddenConfig (M : ForbiddenTuple) :
    MeasurableSet {S : Set ℕ | IsForbiddenConfig S M} := by
  have heq : {S : Set ℕ | IsForbiddenConfig S M} =
      {S : Set ℕ |
        (M.c = M.a * M.b ∧ M.a * M.b = M.d * M.e * M.f ∧
          M.a = M.x * M.y * M.z ∧ M.b = M.u * M.v * M.w) ∧
        (M.a ∈ S ∧ M.b ∈ S ∧ M.c ∈ S ∧ M.d ∈ S ∧ M.e ∈ S ∧ M.x ∈ S ∧ M.y ∈ S ∧ M.u ∈ S ∧ M.v ∈ S ∧
          (M.f ∈ S ∨ M.f = 1) ∧ (M.z ∈ S ∨ M.z = 1) ∧ (M.w ∈ S ∨ M.w = 1)) ∧
        (M.a ∉ ({M.c, M.d, M.e, M.f, M.x, M.y, M.z, M.u, M.v, M.w} : Finset ℕ) ∧
          M.b ∉ ({M.c, M.d, M.e, M.f, M.x, M.y, M.z, M.u, M.v, M.w} : Finset ℕ)) ∧
        (Disjoint M.baseSet (finsetProd2 M.baseSet) ∧
          Disjoint M.baseSet (finsetProd3 M.baseSet))} := by
    ext S
    exact isForbiddenConfig_iff
  rw [heq]
  refine measurableSet_and (MeasurableSet.const _) ?_
  refine measurableSet_and ?_ (measurableSet_and (MeasurableSet.const _) (MeasurableSet.const _))
  exact measurableSet_and (measurableSet_mem M.a)
    (measurableSet_and (measurableSet_mem M.b)
      (measurableSet_and (measurableSet_mem M.c)
        (measurableSet_and (measurableSet_mem M.d)
          (measurableSet_and (measurableSet_mem M.e)
            (measurableSet_and (measurableSet_mem M.x)
              (measurableSet_and (measurableSet_mem M.y)
                (measurableSet_and (measurableSet_mem M.u)
                  (measurableSet_and (measurableSet_mem M.v)
                    (measurableSet_and (measurableSet_or (measurableSet_mem M.f)
                      (MeasurableSet.const _))
                      (measurableSet_and (measurableSet_or (measurableSet_mem M.z)
                        (MeasurableSet.const _))
                        (measurableSet_or (measurableSet_mem M.w)
                          (MeasurableSet.const _))))))))))))

/-- The event `{S : Set ℕ | ∃ M, IsForbiddenConfig S M}` is measurable on `Set ℕ`. -/
theorem measurableSet_exists_isForbiddenConfig :
    MeasurableSet {S : Set ℕ | ∃ M : ForbiddenTuple, IsForbiddenConfig S M} := by
  have heq : {S : Set ℕ | ∃ M : ForbiddenTuple, IsForbiddenConfig S M} =
      ⋃ M : ForbiddenTuple, {S : Set ℕ | IsForbiddenConfig S M} := by
    ext S
    simp
  rw [heq]
  exact MeasurableSet.iUnion measurableSet_isForbiddenConfig

/-- The tail forbidden-configuration event
`{S : Set ℕ | ∃ M, IsForbiddenConfig (S ∩ {k : ℕ | (n : ℝ) ^ (1 / 9 : ℝ) < (k : ℝ)}) M}` is
measurable on `Set ℕ`. -/
theorem measurableSet_exists_isForbiddenConfig_tail (n : ℕ) :
    MeasurableSet {S : Set ℕ |
      ∃ M : ForbiddenTuple,
        IsForbiddenConfig (S ∩ {k : ℕ | (n : ℝ) ^ (1 / 9 : ℝ) < (k : ℝ)}) M} :=
  measurableSet_exists_isForbiddenConfig.preimage (measurable_inter_const _)

private lemma setBernoulli_real_eq_subsets (u : Set ℕ) (p : unitInterval) (E : Set (Set ℕ)) :
    (setBer(u, p)).real E = (setBer(u, p)).real {S ∈ E | S ⊆ u} := by
  simp only [measureReal_def, setBernoulli_apply_eq_apply_subsets u p E]

private lemma productSchur_subset_one_or_forbidden (n : ℕ) :
    {S : Set ℕ | ProductSchur S ∧ S ⊆ (Finset.Icc 1 n : Set ℕ)} ⊆
      {S : Set ℕ | (({1} : Finset ℕ) : Set ℕ) ⊆ S} ∪
        {S : Set ℕ | ∃ M : ForbiddenTuple, IsForbiddenConfig S M} := by
  classical
  rintro S ⟨hPS, hSn⟩
  by_cases h1 : 1 ∈ S
  · exact Or.inl (by simpa using h1)
  · right
    let F : Finset ℕ := (Finset.Icc 1 n).filter (· ∈ S)
    have hFS_eq : (F : Set ℕ) = S := by
      ext k
      simp only [F, Finset.mem_coe, Finset.mem_filter]
      exact ⟨fun h ↦ h.2, fun hk ↦ ⟨hSn hk, hk⟩⟩
    have hFn : F ⊆ Finset.Icc 1 n := Finset.filter_subset _ _
    have h1F : 1 ∉ F := by
      rw [← Finset.mem_coe, hFS_eq]
      exact h1
    cases hrun : runGreedyColoring F with
    | some st =>
      rcases st with ⟨R, B⟩
      exact absurd (hFS_eq.symm ▸ hPS)
        (not_productSchur_of_runGreedyColoring_eq_some hFn h1F hrun)
    | none =>
      obtain ⟨M, hM⟩ := exists_isForbiddenConfig_of_runGreedyColoring_eq_none h1F hrun
      exact ⟨M, hFS_eq ▸ hM⟩

/-- Reduction of the two-color `(0)`-statement to the absence of forbidden configurations: if
`(p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹` eventually and `[n]_{p(n)}`
asymptotically almost never contains a forbidden configuration, then `[n]_{p(n)}` is
asymptotically almost never two-color product-Schur. -/
theorem tendsto_zero_productSchur_of_noForbidden {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹)
    (hnoForb : Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple, IsForbiddenConfig S M})
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | ProductSchur S})
      atTop (𝓝 0) := by
  have hp_zero : Tendsto (fun n : ℕ ↦ (p n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n ↦ (p n).2.1) ?_ tendsto_inv_omegaBound_zero
    filter_upwards [hp, eventually_ge_atTop 1] with n hpn hn1
    have h1_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
    have hrpow_le : (n : ℝ) ^ (-(1 / 9 : ℝ)) ≤ 1 := by
      calc
        (n : ℝ) ^ (-(1 / 9 : ℝ)) ≤ (n : ℝ) ^ (0 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1_le (by norm_num)
        _ = 1 := Real.rpow_zero _
    calc
      (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹ := hpn
      _ ≤ 1 * (omegaBound n : ℝ)⁻¹ :=
        mul_le_mul_of_nonneg_right hrpow_le (by positivity)
      _ = (omegaBound n : ℝ)⁻¹ := one_mul _
  have hsum : Tendsto (fun n : ℕ ↦
      (p n : ℝ) + (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple, IsForbiddenConfig S M})
      atTop (𝓝 0) := by
    simpa using hp_zero.add hnoForb
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum
  filter_upwards [eventually_ge_atTop 1] with n hn1
  let u : Set ℕ := (Finset.Icc 1 n : Set ℕ)
  have h1u : (({1} : Finset ℕ) : Set ℕ) ⊆ u := by
    intro x hx
    rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    exact Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨le_rfl, hn1⟩)
  rw [setBernoulli_real_eq_subsets u (p n) {S : Set ℕ | ProductSchur S}]
  calc
    (setBer(u, p n)).real {S : Set ℕ | ProductSchur S ∧ S ⊆ u}
        ≤ (setBer(u, p n)).real
            ({S : Set ℕ | (({1} : Finset ℕ) : Set ℕ) ⊆ S} ∪
              {S : Set ℕ | ∃ M : ForbiddenTuple, IsForbiddenConfig S M}) :=
      measureReal_mono (productSchur_subset_one_or_forbidden n)
    _ ≤ (setBer(u, p n)).real {S : Set ℕ | (({1} : Finset ℕ) : Set ℕ) ⊆ S} +
          (setBer(u, p n)).real {S : Set ℕ | ∃ M : ForbiddenTuple, IsForbiddenConfig S M} :=
      measureReal_union_le _ _
    _ = (p n : ℝ) +
          (setBer(u, p n)).real {S : Set ℕ | ∃ M : ForbiddenTuple, IsForbiddenConfig S M} := by
      rw [setBernoulli_real_subset_finset (p n) h1u, Finset.card_singleton, pow_one]

/-- Reduction to forbidden configurations supported above `n ^ (1 / 9)`: if
`(p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹` eventually and
`S ∩ (n ^ (1 / 9), n]` asymptotically almost never contains a forbidden configuration for
`S ∼ [n]_{p(n)}`, then `[n]_{p(n)}` asymptotically almost never contains a forbidden
configuration. -/
theorem tendsto_zero_noForbidden_of_tail {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹)
    (htail : Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple,
          IsForbiddenConfig (S ∩ {k : ℕ | (n : ℝ) ^ (1 / 9 : ℝ) < (k : ℝ)}) M})
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple, IsForbiddenConfig S M})
      atTop (𝓝 0) := by
  have hsum : Tendsto (fun n : ℕ ↦
      ((omegaBound n : ℝ))⁻¹ +
        (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
          {S : Set ℕ | ∃ M : ForbiddenTuple,
            IsForbiddenConfig (S ∩ {k : ℕ | (n : ℝ) ^ (1 / 9 : ℝ) < (k : ℝ)}) M})
      atTop (𝓝 0) := by
    simpa using tendsto_inv_omegaBound_zero.add htail
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ measureReal_nonneg) ?_ hsum
  filter_upwards [hp, eventually_ge_atTop 1] with n hpn hn1
  let u : Set ℕ := (Finset.Icc 1 n : Set ℕ)
  let T : Set ℕ := {k : ℕ | (n : ℝ) ^ (1 / 9 : ℝ) < (k : ℝ)}
  let m : ℕ := ⌊(n : ℝ) ^ (1 / 9 : ℝ)⌋₊
  let B : Finset ℕ := Finset.Icc 1 m
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast hn1
  have h1_le : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn1
  have hrpow_nonneg : 0 ≤ (n : ℝ) ^ (1 / 9 : ℝ) := by positivity
  have hm_le_rpow : (m : ℝ) ≤ (n : ℝ) ^ (1 / 9 : ℝ) := Nat.floor_le hrpow_nonneg
  have hm_le_n : m ≤ n := by
    have hrpow_le_n : (n : ℝ) ^ (1 / 9 : ℝ) ≤ (n : ℝ) := by
      calc
        (n : ℝ) ^ (1 / 9 : ℝ) ≤ (n : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le h1_le (by norm_num)
        _ = (n : ℝ) := Real.rpow_one _
    exact (Nat.floor_mono hrpow_le_n).trans_eq (Nat.floor_natCast n)
  have hB_sub : B ⊆ Finset.Icc 1 n := Finset.Icc_subset_Icc_right hm_le_n
  have hforb_sub : {S : Set ℕ | (∃ M : ForbiddenTuple, IsForbiddenConfig S M) ∧ S ⊆ u} ⊆
      (⋃ s ∈ B, {S : Set ℕ | (({s} : Finset ℕ) : Set ℕ) ⊆ S}) ∪
        {S : Set ℕ | ∃ M : ForbiddenTuple, IsForbiddenConfig (S ∩ T) M} := by
    rintro S ⟨⟨M, hM⟩, hSu⟩
    by_cases hST : S ⊆ T
    · right
      rw [Set.mem_ofPred_eq, Set.inter_eq_left.mpr hST]
      exact ⟨M, hM⟩
    · left
      obtain ⟨s, hsS, hsT⟩ := Set.not_subset.mp hST
      have hsu : s ∈ Finset.Icc 1 n := Finset.mem_coe.mp (hSu hsS)
      have hs1 : 1 ≤ s := (Finset.mem_Icc.mp hsu).1
      have hs_le : (s : ℝ) ≤ (n : ℝ) ^ (1 / 9 : ℝ) := not_lt.mp hsT
      have hsm : s ≤ m := (Nat.floor_natCast s).symm.trans_le (Nat.floor_mono hs_le)
      have hsB : s ∈ B := Finset.mem_Icc.mpr ⟨hs1, hsm⟩
      exact Set.mem_biUnion hsB (by simpa using hsS)
  have hsmall_le :
      (setBer(u, p n)).real (⋃ s ∈ B, {S : Set ℕ | (({s} : Finset ℕ) : Set ℕ) ⊆ S})
        ≤ ((omegaBound n : ℝ))⁻¹ := by
    calc
      (setBer(u, p n)).real (⋃ s ∈ B, {S : Set ℕ | (({s} : Finset ℕ) : Set ℕ) ⊆ S})
          ≤ ∑ s ∈ B, (setBer(u, p n)).real {S : Set ℕ | (({s} : Finset ℕ) : Set ℕ) ⊆ S} :=
        measureReal_biUnion_finset_le _ _
      _ = ∑ _s ∈ B, (p n : ℝ) := by
        refine Finset.sum_congr rfl fun s hsB ↦ ?_
        have hsu : (({s} : Finset ℕ) : Set ℕ) ⊆ u := by
          intro x hx
          rw [Finset.coe_singleton, Set.mem_singleton_iff] at hx
          subst hx
          exact Finset.mem_coe.mpr (hB_sub hsB)
        rw [setBernoulli_real_subset_finset (p n) hsu, Finset.card_singleton, pow_one]
      _ = (#B : ℝ) * (p n : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul]
      _ = (m : ℝ) * (p n : ℝ) := by
        have hcard : #B = m := by simp [B]
        rw [hcard]
      _ ≤ (n : ℝ) ^ (1 / 9 : ℝ) * ((n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹) :=
        mul_le_mul hm_le_rpow hpn (p n).2.1 hrpow_nonneg
      _ = ((n : ℝ) ^ (1 / 9 : ℝ) * (n : ℝ) ^ (-(1 / 9 : ℝ))) * (omegaBound n : ℝ)⁻¹ :=
        (mul_assoc _ _ _).symm
      _ = ((omegaBound n : ℝ))⁻¹ := by
        rw [← Real.rpow_add hn_pos, add_neg_cancel, Real.rpow_zero, one_mul]
  rw [setBernoulli_real_eq_subsets u (p n)
    {S : Set ℕ | ∃ M : ForbiddenTuple, IsForbiddenConfig S M}]
  calc
    (setBer(u, p n)).real {S : Set ℕ | (∃ M : ForbiddenTuple, IsForbiddenConfig S M) ∧ S ⊆ u}
        ≤ (setBer(u, p n)).real
            ((⋃ s ∈ B, {S : Set ℕ | (({s} : Finset ℕ) : Set ℕ) ⊆ S}) ∪
              {S : Set ℕ | ∃ M : ForbiddenTuple, IsForbiddenConfig (S ∩ T) M}) :=
      measureReal_mono hforb_sub
    _ ≤ (setBer(u, p n)).real (⋃ s ∈ B, {S : Set ℕ | (({s} : Finset ℕ) : Set ℕ) ⊆ S}) +
          (setBer(u, p n)).real
            {S : Set ℕ | ∃ M : ForbiddenTuple, IsForbiddenConfig (S ∩ T) M} :=
      measureReal_union_le _ _
    _ ≤ ((omegaBound n : ℝ))⁻¹ +
          (setBer(u, p n)).real
            {S : Set ℕ | ∃ M : ForbiddenTuple, IsForbiddenConfig (S ∩ T) M} :=
      add_le_add hsmall_le le_rfl

/-- Combined reduction: if `(p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹` eventually
and `S ∩ (n ^ (1 / 9), n]` asymptotically almost never contains a forbidden configuration for
`S ∼ [n]_{p(n)}`, then `[n]_{p(n)}` is asymptotically almost never two-color product-Schur. -/
theorem tendsto_zero_productSchur_of_noForbidden_tail {p : ℕ → unitInterval}
    (hp : ∀ᶠ n : ℕ in atTop, (p n : ℝ) ≤ (n : ℝ) ^ (-(1 / 9 : ℝ)) * (omegaBound n : ℝ)⁻¹)
    (htail : Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real
        {S : Set ℕ | ∃ M : ForbiddenTuple,
          IsForbiddenConfig (S ∩ {k : ℕ | (n : ℝ) ^ (1 / 9 : ℝ) < (k : ℝ)}) M})
      atTop (𝓝 0)) :
    Tendsto (fun n : ℕ ↦
      (setBer((Finset.Icc 1 n : Set ℕ), p n)).real {S : Set ℕ | ProductSchur S})
      atTop (𝓝 0) :=
  tendsto_zero_productSchur_of_noForbidden hp (tendsto_zero_noForbidden_of_tail hp htail)

end ProbabilisticReductions

end Papers.arxiv_2512_04916
