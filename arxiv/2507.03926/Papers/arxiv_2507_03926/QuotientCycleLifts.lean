module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Taizo Sadahiro, "A quotient-lifting
   approach to the Hamiltonicity of the cylindrical 5-puzzle graph", arXiv:2507.03926,
   https://arxiv.org/abs/2507.03926v3. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_03926.QuotientCycles

import Mathlib.Combinatorics.SimpleGraph.Paths
import Mathlib.Data.Finset.Card
import Mathlib.GroupTheory.OrderOfElement

/-!
# Five-Fold $S_5$ Lifts and the $2$-Cycle Cover Lift from $K_0 \backslash X$ (Section 5)

This module formalizes the $S_5$ five-fold repetition lifts (`hamiltonrevise.tex` lines 649–651)
and the $2$-cycle cover lift of the first representative `table3Row1` (`hamiltonrevise.tex`
lines 654–655, Table 3 `\label{tab:s5hamilton}` line 663) of Taizo Sadahiro's
*"A quotient-lifting approach to the Hamiltonicity of the cylindrical 5-puzzle graph"*
(`arXiv:2507.03926v3`, `hamiltonrevise.tex`):

1. **Five-fold repetitions in $\mathrm{Cay}(S_5, \{\mathtt{L}, \mathtt{R}, \mathtt{V}\})$**:
   Every $24$-move Hamiltonian cycle word of $K_0 \backslash X$ with non-identity $S_5$-monodromy
   has $5$-fold repetition tracing a $120$-step Hamiltonian cycle in
   `SimpleGraph.mulCayley genSetS5` (`fivefold_hamiltonianCycle_S5_of_quotientK0_cycle`), yielding
   explicit $S_5$-Hamiltonian cycles for all four representatives
   (`table3Row1_fivefold_hamiltonianCycle_S5`..`table3Row4_fivefold_hamiltonianCycle_S5`).
2. **Vertex-disjoint $k$-cycle cover API and $2$-cycle cover lift of `table3Row1` to $X$**:
   `wordProd (table3Row1.map Move.toGen)` has order $15$ in `PuzzleGroup`
   (`orderOf_wordProd_table3Row1`), so its $15$-fold repetition lifts across two fiber coset
   representatives in `subK0` to a vertex-disjoint $2$-cycle cover of $X$ by simple cycles of
   length $360$ (`table3Row1_two_cycle_cover` and `table3Row1_two_cycle_cover_puzGraph`).

The $6$-cycle cover lifts of `table3Row2`, `table3Row3`, and `table3Row4` (together with the
disproof of the $2$-cycle cover entry for `table3Row2`) are formalized in
`Papers.arxiv_2507_03926.QuotientSixCycleCovers`.

## Main declarations

- `Papers.arxiv_2507_03926.fivefold_hamiltonianCycle_S5_of_quotientK0_cycle`
- `Papers.arxiv_2507_03926.table3Row1_fivefold_hamiltonianCycle_S5`..
  `Papers.arxiv_2507_03926.table3Row4_fivefold_hamiltonianCycle_S5`
- `Papers.arxiv_2507_03926.IsVertexDisjointCycleCover`,
  `Papers.arxiv_2507_03926.IsVertexDisjointCycleCover.map_iso`
- `Papers.arxiv_2507_03926.orderOf_wordProd_table3Row1`
- `Papers.arxiv_2507_03926.table3Row1_two_cycle_cover`,
  `Papers.arxiv_2507_03926.table3Row1_two_cycle_cover_puzGraph`

## Source correspondence

- `hamiltonrevise.tex` lines 649–651 (five-fold repetitions trace
  Hamiltonian cycles of $\mathrm{Cay}(S_5, \{\mathtt{L}, \mathtt{R}, \mathtt{V}\})$):
  `fivefold_hamiltonianCycle_S5_of_quotientK0_cycle`,
  `table3Row1_fivefold_hamiltonianCycle_S5`..`table3Row4_fivefold_hamiltonianCycle_S5`.
- `hamiltonrevise.tex` lines 654–655, 663 (`table3Row1` lift to a
  $2$-cycle cover of $X$): `table3Row1_two_cycle_cover`, `table3Row1_two_cycle_cover_puzGraph`.

## Formalization notes

None in this module (see `Papers.arxiv_2507_03926.QuotientSixCycleCovers` and
`## Formalization Notes` in `Papers/arxiv_2507_03926/README.md` for `table3Row2`).
-/

public section

namespace Papers.arxiv_2507_03926

/-! ### Helper Bridges Between `Move.toGen`, `Move.toPerm`, and Walk Lengths -/

private lemma walk_length_eq_zero_of_nil {V : Type*} {G : SimpleGraph V} {u v : V}
    {p : G.Walk u v} (h : p.Nil) : p.length = 0 := by
  cases h
  rfl

private lemma toGen_fst (m : Move) : m.toGen.1 = m.toPerm := by
  cases m <;> rfl

private lemma wordProd_toGen_fst (w : List Move) :
    (wordProd (w.map Move.toGen)).1 = wordProd (w.map Move.toPerm) := by
  induction w with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, wordProd_cons, Prod.fst_mul, toGen_fst, ih]

private lemma map_fst_wordPrefixes_toGen (w : List Move) :
    (wordPrefixes (w.map Move.toGen)).map Prod.fst = wordPrefixes (w.map Move.toPerm) := by
  induction w with
  | nil => rfl
  | cons m ms ih =>
    simp only [List.map_cons, wordPrefixes_cons, List.map_map, Function.comp_def,
      Prod.fst_one, Prod.fst_mul, toGen_fst]
    rw [← ih, List.map_map]
    rfl

lemma map_toPerm_mem_genSetS5 (w : List Move) (k : ℕ) :
    ∀ a ∈ (List.replicate k (w.map Move.toPerm)).flatten, a ∈ genSetS5 ∧ a ≠ 1 := by
  intro a ha
  rw [List.mem_flatten] at ha
  rcases ha with ⟨sub, hsub, hmem⟩
  rw [List.mem_replicate] at hsub
  rw [hsub.2, List.mem_map] at hmem
  rcases hmem with ⟨m, _, rfl⟩
  exact mem_genSetS5_of_move m

lemma map_toGen_replicate_mem_genSetG (w : List Move) (k : ℕ) :
    ∀ a ∈ (List.replicate k (w.map Move.toGen)).flatten, a ∈ genSetG ∧ a ≠ 1 := by
  intro a ha
  rw [List.mem_flatten] at ha
  rcases ha with ⟨sub, hsub, hmem⟩
  rw [List.mem_replicate] at hsub
  rw [hsub.2] at hmem
  exact map_toGen_mem_genSetG w a hmem

lemma wordProd_replicate_eq_pow {H : Type*} [Group H] (k : ℕ) (u : List H) :
    wordProd ((List.replicate k u).flatten) = (wordProd u) ^ k := by
  rw [wordProd_def, List.prod_flatten, List.map_replicate, List.prod_replicate, ← wordProd_def]

lemma conj_pow {H : Type*} [Group H] (a x : H) (n : ℕ) :
    (a * x * a⁻¹) ^ n = a * x ^ n * a⁻¹ := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, ih, pow_succ]
    group

/-! ### Five-Fold Repetitions in $\mathrm{Cay}(S_5, \{\mathtt{L}, \mathtt{R}, \mathtt{V}\})$ -/

private lemma cycle12345_nontrivial_pow_inj (r : ℕ) (hr0 : 0 < r) (hr5 : r < 5)
    {k₁ k₂ : ℕ} (hk₁ : k₁ < 5) (hk₂ : k₂ < 5)
    (heq : (cycle12345 ^ r) ^ k₁ = (cycle12345 ^ r) ^ k₂) : k₁ = k₂ := by
  have ht := congrArg permToTuple heq
  simp only [← pow_mul, permToTuple_pow, permToTuple_cycle12345] at ht
  interval_cases r <;> interval_cases k₁ <;> interval_cases k₂ <;>
    first | rfl | exact absurd ht (by decide)

lemma s5_fivefold_wordProd_eq_one_and_nodup (g₀ : PuzzleGroup) (w : List Move)
    (hlast : (k0Trace (k0Idx (quotientProj subK0 g₀)) w).getLast? =
      some (k0Idx (quotientProj subK0 g₀)))
    (hnd : (k0Trace (k0Idx (quotientProj subK0 g₀)) w).dropLast.Nodup)
    (hne1 : wordProd (w.map Move.toPerm) ≠ 1) :
    let u := w.map Move.toPerm
    wordProd ((List.replicate 5 u).flatten) = 1 ∧
      (wordPrefixes ((List.replicate 5 u).flatten)).dropLast.Nodup := by
  intro u
  let p := wordProd u
  have hend := (end_eq_of_k0Trace_last g₀ w hlast).symm
  rw [quotientProj_eq_iff] at hend
  rcases hend with ⟨⟨⟨σ, x, y⟩, hmem⟩, hmul⟩
  have hσ_mem : σ ∈ Subgroup.zpowers cycle12345 := hmem.1
  have hmul1 : σ * g₀.1 = g₀.1 * p := by
    have h1 : σ * g₀.1 = g₀.1 * (wordProd (w.map Move.toGen)).1 := congrArg Prod.fst hmul
    rwa [wordProd_toGen_fst] at h1
  have hσ_eq : σ = g₀.1 * p * g₀.1⁻¹ := by
    calc σ = (σ * g₀.1) * g₀.1⁻¹ := by group
      _ = g₀.1 * p * g₀.1⁻¹ := by rw [hmul1]
  rcases Subgroup.mem_zpowers_iff.mp hσ_mem with ⟨z, hz⟩
  rw [zpow_mod_periodic cycle12345 5 (by decide) cycle12345_pow_five z] at hz
  let r := (z % 5).toNat
  have hr5 : r < 5 := by
    dsimp only [r]
    have hlt : z % 5 < 5 := Int.emod_lt_of_pos z (by decide)
    have hge : 0 ≤ z % 5 := Int.emod_nonneg z (by decide)
    omega
  have hr0 : 0 < r := by
    by_contra hle
    have hr_zero : r = 0 := by omega
    have hσ1 : σ = 1 := by rw [← hz]; change cycle12345 ^ r = 1; rw [hr_zero, pow_zero]
    rw [hσ1, one_mul] at hmul1
    exact hne1 (mul_left_cancel (hmul1.symm.trans (mul_one g₀.1).symm))
  have hp5 : p ^ 5 = 1 := by
    have hconj5 : σ ^ 5 = 1 := by
      rw [← hz]; change (cycle12345 ^ r) ^ 5 = 1
      rw [← pow_mul, mul_comm, pow_mul, cycle12345_pow_five, one_pow]
    rw [hσ_eq, conj_pow] at hconj5
    calc p ^ 5 = g₀.1⁻¹ * (g₀.1 * p ^ 5 * g₀.1⁻¹) * g₀.1 := by group
      _ = g₀.1⁻¹ * 1 * g₀.1 := by rw [hconj5]
      _ = 1 := by group
  have hp_inj : ∀ k₁ < 5, ∀ k₂ < 5, p ^ k₁ = p ^ k₂ → k₁ = k₂ := by
    intro k₁ hk₁ k₂ hk₂ heq
    have hc : σ ^ k₁ = σ ^ k₂ := by rw [hσ_eq, conj_pow, conj_pow, heq]
    rw [← hz] at hc
    exact cycle12345_nontrivial_pow_inj r hr0 hr5 hk₁ hk₂ hc
  refine ⟨by rw [wordProd_replicate_eq_pow, hp5], ?_⟩
  rw [wordPrefixes_replicate]
  let rep : Equiv.Perm (Fin 5) → Fin 24 :=
    fun τ ↦ k0Idx (quotientProj subK0 (g₀.1 * τ, 1, 1))
  have hrep_nodup : ((wordPrefixes u).dropLast.map rep).Nodup := by
    have hmap_eq : (wordPrefixes u).dropLast.map rep =
        (k0Trace (k0Idx (quotientProj subK0 g₀)) w).dropLast := by
      rw [← map_k0Idx_wordPrefixes g₀ w, ← List.map_dropLast]
      have hdl : (wordPrefixes u).dropLast =
          (wordPrefixes (w.map Move.toGen)).dropLast.map Prod.fst := by
        rw [List.map_dropLast, map_fst_wordPrefixes_toGen]
      rw [hdl, List.map_map]
      rfl
    rwa [hmap_eq]
  refine nodup_flatten_orbit_mul (by decide) p hp5 hp_inj
    (wordPrefixes u).dropLast (List.Nodup.of_map rep hrep_nodup) rep (fun _ ↦ True)
    (fun _ _ ↦ ⟨0, by decide, by simp, trivial⟩) ?_ hrep_nodup
  intro x₁ _ i₁ _ _ x₂ _ i₂ _ _ heq
  have h_act : ∀ i : ℕ, ∀ x : Equiv.Perm (Fin 5),
      rep (p ^ i * x) = rep x := by
    intro i x
    dsimp only [rep]
    have hmul_p : g₀.1 * (p ^ i * x) = σ ^ i * (g₀.1 * x) := by
      rw [hσ_eq, conj_pow]
      group
    let k_i : subK0 :=
      ⟨(σ ^ i, 1, 1), ⟨(Subgroup.zpowers cycle12345).pow_mem hσ_mem i, trivial⟩⟩
    have hk_mul : (k_i : PuzzleGroup) * (g₀.1 * x, 1, 1) = (g₀.1 * (p ^ i * x), 1, 1) := by
      ext <;> simp [k_i, hmul_p]
    rw [← hk_mul, quotientProj_mul_left]
  rw [← h_act i₁ x₁, heq, h_act i₂ x₂]

/-- Five-fold repetition of a $24$-move word `w` as a closed walk in
`SimpleGraph.mulCayley genSetS5` starting at `σ₀`, given
`(wordProd (w.map Move.toPerm)) ^ 5 = 1`. -/
def walkFivefoldInS5 (σ₀ : Equiv.Perm (Fin 5)) (w : List Move)
    (hprod : wordProd ((List.replicate 5 (w.map Move.toPerm)).flatten) = 1) :
    (SimpleGraph.mulCayley genSetS5).Walk σ₀ σ₀ :=
  (mulCayleyWalkOfWord σ₀ ((List.replicate 5 (w.map Move.toPerm)).flatten)
    (map_toPerm_mem_genSetS5 w 5)).copy rfl (by rw [hprod, mul_one])

/-- General $S_5$ five-fold lifting theorem: for any $24$-move word `w` tracing a Hamiltonian cycle
in $K_0 \backslash X$ from `quotientProj subK0 g₀` whose $S_5$-product is non-identity, its $5$-fold
repetition starting at any `σ₀ : Equiv.Perm (Fin 5)` traces a $120$-step Hamiltonian cycle in
`SimpleGraph.mulCayley genSetS5`. -/
theorem fivefold_hamiltonianCycle_S5_of_quotientK0_cycle
    (g₀ : PuzzleGroup) (w : List Move) (hlen : w.length = 24)
    (hlast : (k0Trace (k0Idx (quotientProj subK0 g₀)) w).getLast? =
      some (k0Idx (quotientProj subK0 g₀)))
    (hnd : (k0Trace (k0Idx (quotientProj subK0 g₀)) w).dropLast.Nodup)
    (hne1 : wordProd (w.map Move.toPerm) ≠ 1) (σ₀ : Equiv.Perm (Fin 5)) :
    (walkFivefoldInS5 σ₀ w
      (s5_fivefold_wordProd_eq_one_and_nodup g₀ w hlast hnd hne1).1).IsHamiltonianCycle := by
  obtain ⟨hprod, hflat_nd⟩ := s5_fivefold_wordProd_eq_one_and_nodup g₀ w hlast hnd hne1
  have hwk_len : (walkFivefoldInS5 σ₀ w hprod).length = 120 := by
    simp [walkFivefoldInS5, length_mulCayleyWalkOfWord, hlen]
  rw [SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq]
  refine ⟨?_, ?_⟩
  · rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    refine ⟨?_, by rw [hwk_len]; decide⟩
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil _ (by
      intro hnil
      have h0 := walk_length_eq_zero_of_nil hnil
      rw [hwk_len] at h0
      omega)]
    rw [walkFivefoldInS5, SimpleGraph.Walk.support_copy, support_mulCayleyWalkOfWord,
      ← List.map_tail]
    exact ((perm_tail_dropLast_wordPrefixes_of_wordProd_eq_one hprod).nodup_iff.mpr
      hflat_nd).map (mul_right_injective σ₀)
  · rw [hwk_len, Fintype.card_perm, Fintype.card_fin]
    decide

lemma wordProd_table3Row1_perm_ne_one : wordProd (table3Row1.map Move.toPerm) ≠ 1 := by
  intro h
  have ht := congrArg permToTuple h
  rw [permToTuple_wordProd_map, permToTuple_one] at ht
  exact absurd ht (by decide)

lemma wordProd_table3Row2_perm_ne_one : wordProd (table3Row2.map Move.toPerm) ≠ 1 := by
  intro h
  have ht := congrArg permToTuple h
  rw [permToTuple_wordProd_map, permToTuple_one] at ht
  exact absurd ht (by decide)

lemma wordProd_table3Row3_perm_ne_one : wordProd (table3Row3.map Move.toPerm) ≠ 1 := by
  intro h
  have ht := congrArg permToTuple h
  rw [permToTuple_wordProd_map, permToTuple_one] at ht
  exact absurd ht (by decide)

lemma wordProd_table3Row4_perm_ne_one : wordProd (table3Row4.map Move.toPerm) ≠ 1 := by
  intro h
  have ht := congrArg permToTuple h
  rw [permToTuple_wordProd_map, permToTuple_one] at ht
  exact absurd ht (by decide)

/-- Closed $120$-step walk of the $5$-fold repetition of `table3Row1` in
`SimpleGraph.mulCayley genSetS5`. -/
def walkRow1FiveInS5 : (SimpleGraph.mulCayley genSetS5).Walk (1 : Equiv.Perm (Fin 5)) 1 :=
  walkFivefoldInS5 1 table3Row1
    (s5_fivefold_wordProd_eq_one_and_nodup 1 table3Row1 rfl (by decide)
      wordProd_table3Row1_perm_ne_one).1

/-- Closed $120$-step walk of the $5$-fold repetition of `table3Row2` in
`SimpleGraph.mulCayley genSetS5`. -/
def walkRow2FiveInS5 : (SimpleGraph.mulCayley genSetS5).Walk (1 : Equiv.Perm (Fin 5)) 1 :=
  walkFivefoldInS5 1 table3Row2
    (s5_fivefold_wordProd_eq_one_and_nodup 1 table3Row2 rfl (by decide)
      wordProd_table3Row2_perm_ne_one).1

/-- Closed $120$-step walk of the $5$-fold repetition of `table3Row3` in
`SimpleGraph.mulCayley genSetS5`. -/
def walkRow3FiveInS5 : (SimpleGraph.mulCayley genSetS5).Walk (1 : Equiv.Perm (Fin 5)) 1 :=
  walkFivefoldInS5 1 table3Row3
    (s5_fivefold_wordProd_eq_one_and_nodup baseRow3 table3Row3 (by decide) (by decide)
      wordProd_table3Row3_perm_ne_one).1

/-- Closed $120$-step walk of the $5$-fold repetition of `table3Row4` in
`SimpleGraph.mulCayley genSetS5`. -/
def walkRow4FiveInS5 : (SimpleGraph.mulCayley genSetS5).Walk (1 : Equiv.Perm (Fin 5)) 1 :=
  walkFivefoldInS5 1 table3Row4
    (s5_fivefold_wordProd_eq_one_and_nodup baseRow4 table3Row4 (by decide) (by decide)
      wordProd_table3Row4_perm_ne_one).1

/-- Five-fold repetition of `table3Row1` traces a Hamiltonian cycle of
`SimpleGraph.mulCayley genSetS5`. -/
theorem table3Row1_fivefold_hamiltonianCycle_S5 : walkRow1FiveInS5.IsHamiltonianCycle :=
  fivefold_hamiltonianCycle_S5_of_quotientK0_cycle 1 table3Row1 rfl rfl (by decide)
    wordProd_table3Row1_perm_ne_one 1

/-- Five-fold repetition of `table3Row2` traces a Hamiltonian cycle of
`SimpleGraph.mulCayley genSetS5`. -/
theorem table3Row2_fivefold_hamiltonianCycle_S5 : walkRow2FiveInS5.IsHamiltonianCycle :=
  fivefold_hamiltonianCycle_S5_of_quotientK0_cycle 1 table3Row2 rfl rfl (by decide)
    wordProd_table3Row2_perm_ne_one 1

/-- Five-fold repetition of `table3Row3` traces a Hamiltonian cycle of
`SimpleGraph.mulCayley genSetS5`. -/
theorem table3Row3_fivefold_hamiltonianCycle_S5 : walkRow3FiveInS5.IsHamiltonianCycle :=
  fivefold_hamiltonianCycle_S5_of_quotientK0_cycle baseRow3 table3Row3 rfl (by decide) (by decide)
    wordProd_table3Row3_perm_ne_one 1

/-- Five-fold repetition of `table3Row4` traces a Hamiltonian cycle of
`SimpleGraph.mulCayley genSetS5`. -/
theorem table3Row4_fivefold_hamiltonianCycle_S5 : walkRow4FiveInS5.IsHamiltonianCycle :=
  fivefold_hamiltonianCycle_S5_of_quotientK0_cycle baseRow4 table3Row4 rfl (by decide) (by decide)
    wordProd_table3Row4_perm_ne_one 1

/-! ### Vertex-Disjoint $k$-Cycle Cover API and Isomorphism Transport -/

/-- A family of `k` closed walks `cycles i : G.Walk (base i) (base i)` forms a vertex-disjoint
$k$-cycle cover of `G` when each `cycles i` is a simple cycle, distinct cycles have disjoint vertex
supports, and every vertex of `G` belongs to at least one cycle. -/
def IsVertexDisjointCycleCover {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (base : Fin k → V) (cycles : (i : Fin k) → G.Walk (base i) (base i)) : Prop :=
  (∀ i, (cycles i).IsCycle) ∧
    (∀ i j, i ≠ j → List.Disjoint (cycles i).support (cycles j).support) ∧
    (∀ v : V, ∃ i, v ∈ (cycles i).support)

@[simp]
lemma isVertexDisjointCycleCover_iff {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (base : Fin k → V) (cycles : (i : Fin k) → G.Walk (base i) (base i)) :
    IsVertexDisjointCycleCover G base cycles ↔
      (∀ i, (cycles i).IsCycle) ∧
        (∀ i j, i ≠ j → List.Disjoint (cycles i).support (cycles j).support) ∧
        (∀ v : V, ∃ i, v ∈ (cycles i).support) :=
  Iff.rfl

lemma isVertexDisjointCycleCover_of_card_eq {V : Type*} [Fintype V]
    {G : SimpleGraph V} {k L : ℕ} (base : Fin k → V)
    (cycles : (i : Fin k) → G.Walk (base i) (base i))
    (hcyc : ∀ i, (cycles i).IsCycle)
    (hlen : ∀ i, (cycles i).length = L)
    (hdisj : ∀ i j, i ≠ j → List.Disjoint (cycles i).support (cycles j).support)
    (hcard : k * L = Fintype.card V) :
    IsVertexDisjointCycleCover G base cycles := by
  classical
  refine ⟨hcyc, hdisj, fun v ↦ ?_⟩
  let tails : List (List V) := (List.finRange k).map fun i ↦ (cycles i).support.tail
  have htails_nd : tails.flatten.Nodup := by
    rw [List.nodup_flatten]
    refine ⟨?_, ?_⟩
    · intro sub hsub
      rw [List.mem_map] at hsub
      rcases hsub with ⟨i, _, rfl⟩
      obtain ⟨hp, h3⟩ := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mp (hcyc i)
      rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil _ (by
        intro hnil; have h0 := walk_length_eq_zero_of_nil hnil; omega)] at hp
      exact hp
    · rw [List.pairwise_map]
      refine (List.nodup_finRange k).pairwise_of_forall_ne fun i _ j _ hij ↦ ?_
      intro x hx₁ hx₂
      exact hdisj i j hij (List.tail_subset _ hx₁) (List.tail_subset _ hx₂)
  have hlen_each : ∀ sub ∈ tails, sub.length = L := by
    intro sub hsub
    rw [List.mem_map] at hsub
    rcases hsub with ⟨i, _, rfl⟩
    have hsupp := SimpleGraph.Walk.length_support (cycles i)
    have h3 := (SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mp (hcyc i)).2
    rw [List.length_tail, hsupp, hlen i]
    omega
  have hflat_len : tails.flatten.length = Fintype.card V := by
    rw [List.length_flatten]
    have hmap_const : tails.map List.length = List.replicate k L := by
      dsimp only [tails]
      rw [List.map_map]
      have hfn : (List.length ∘ fun i : Fin k ↦ (cycles i).support.tail) = fun _ ↦ L := by
        ext i
        exact hlen_each _ (List.mem_map_of_mem (List.mem_finRange i))
      rw [hfn, List.map_const', List.length_finRange]
    rw [hmap_const, List.sum_replicate, smul_eq_mul, hcard]
  have huniv : tails.flatten.toFinset = Finset.univ := by
    apply Finset.eq_univ_of_card
    rw [List.toFinset_card_of_nodup htails_nd, hflat_len]
  have hv_mem : v ∈ tails.flatten := List.mem_toFinset.mp (huniv.symm ▸ Finset.mem_univ v)
  rw [List.mem_flatten] at hv_mem
  rcases hv_mem with ⟨sub, hsub, hv_sub⟩
  rw [List.mem_map] at hsub
  rcases hsub with ⟨i, _, rfl⟩
  exact ⟨i, List.tail_subset _ hv_sub⟩

/-- Graph isomorphisms preserve vertex-disjoint $k$-cycle covers. -/
theorem IsVertexDisjointCycleCover.map_iso {V W : Type*} {G : SimpleGraph V} {G' : SimpleGraph W}
    (e : G ≃g G') {k : ℕ} {base : Fin k → V}
    {cycles : (i : Fin k) → G.Walk (base i) (base i)}
    (h : IsVertexDisjointCycleCover G base cycles) :
    IsVertexDisjointCycleCover G' (fun i ↦ e (base i))
      (fun i ↦ (cycles i).map e.toHom) := by
  obtain ⟨hcyc, hdisj, hexh⟩ := h
  refine ⟨fun i ↦ ?_, fun i j hij x hx₁ hx₂ ↦ ?_, fun w ↦ ?_⟩
  · obtain ⟨hp, h3⟩ := SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length.mp (hcyc i)
    have hnotnil : ¬ (cycles i).Nil := by
      intro hnil; have h0 := walk_length_eq_zero_of_nil hnil; omega
    rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil _ hnotnil] at hp
    rw [SimpleGraph.Walk.isCycle_iff_isPath_tail_and_le_length]
    have hlen_map : ((cycles i).map e.toHom).length = (cycles i).length :=
      SimpleGraph.Walk.length_map _ _
    refine ⟨?_, ?_⟩
    · rw [SimpleGraph.Walk.isPath_def, SimpleGraph.Walk.support_tail_of_not_nil _ (by
        intro hnil
        have h0 := walk_length_eq_zero_of_nil hnil
        rw [hlen_map] at h0
        omega)]
      rw [SimpleGraph.Walk.support_map, ← List.map_tail]
      exact hp.map e.injective
    · change 3 ≤ ((cycles i).map e.toHom).length
      rw [hlen_map]
      exact h3
  · rw [SimpleGraph.Walk.support_map, List.mem_map] at hx₁ hx₂
    rcases hx₁ with ⟨v₁, hv₁, rfl⟩
    rcases hx₂ with ⟨v₂, hv₂, heq⟩
    have hv_eq : v₁ = v₂ := e.injective heq.symm
    subst hv_eq
    exact hdisj i j hij hv₁ hv₂
  · rcases hexh (e.symm w) with ⟨i, hi⟩
    refine ⟨i, ?_⟩
    rw [SimpleGraph.Walk.support_map, List.mem_map]
    exact ⟨e.symm w, hi, e.apply_symm_apply w⟩

/-! ### Row 1 Lift to a $2$-Cycle Cover of $X$ by $360$-Cycles -/

lemma nodup_quotientK0_prefixes (a₀ : PuzzleGroup) (w : List Move)
    (hnd : (k0Trace (k0Idx (quotientProj subK0 a₀)) w).dropLast.Nodup) :
    ((wordPrefixes (w.map Move.toGen)).dropLast.map
      (fun y ↦ quotientProj subK0 (a₀ * y))).Nodup := by
  refine List.Nodup.of_map k0Idx ?_
  rw [List.map_map, Function.comp_def, List.map_dropLast, map_k0Idx_wordPrefixes]
  exact hnd

lemma conj_mem_subK0_of_k0Trace_last (a₀ : PuzzleGroup) (w : List Move)
    (hlast : (k0Trace (k0Idx (quotientProj subK0 a₀)) w).getLast? =
      some (k0Idx (quotientProj subK0 a₀))) :
    a₀ * wordProd (w.map Move.toGen) * a₀⁻¹ ∈ subK0 := by
  have hend := (end_eq_of_k0Trace_last a₀ w hlast).symm
  rw [quotientProj_eq_iff] at hend
  rcases hend with ⟨⟨k, hk⟩, hmul⟩
  have hmul' : k * a₀ = a₀ * wordProd (w.map Move.toGen) := hmul
  have hkeq : k = a₀ * wordProd (w.map Move.toGen) * a₀⁻¹ := by
    calc k = (k * a₀) * a₀⁻¹ := by group
      _ = a₀ * wordProd (w.map Move.toGen) * a₀⁻¹ := by rw [hmul']
  rwa [← hkeq]

/-- Product of `table3Row1` in `PuzzleTuple` coordinates: `((2, 3, 4, 0, 1), 0, 1)`. -/
theorem puzzleToTuple_wordProd_table3Row1 :
    puzzleToTuple (wordProd (table3Row1.map Move.toGen)) = ((2, 3, 4, 0, 1), 0, 1) := by
  rw [puzzleToTuple_wordProd_map]
  decide

private lemma wordProd_table3Row1_pow_15 :
    wordProd (table3Row1.map Move.toGen) ^ 15 = 1 := by
  apply puzzleToTuple_injective
  rw [puzzleToTuple_pow, puzzleToTuple_wordProd_table3Row1, puzzleToTuple_one]
  decide

private lemma wordProd_table3Row1_pow_inj {k₁ k₂ : ℕ} (hk₁ : k₁ < 15) (hk₂ : k₂ < 15)
    (heq : wordProd (table3Row1.map Move.toGen) ^ k₁ =
      wordProd (table3Row1.map Move.toGen) ^ k₂) : k₁ = k₂ := by
  have ht := congrArg puzzleToTuple heq
  rw [puzzleToTuple_pow, puzzleToTuple_pow, puzzleToTuple_wordProd_table3Row1] at ht
  interval_cases k₁ <;> interval_cases k₂ <;> first | rfl | exact absurd ht (by decide)

/-- The monodromy `wordProd (table3Row1.map Move.toGen)` has order $15$ in `PuzzleGroup`. -/
theorem orderOf_wordProd_table3Row1 :
    orderOf (wordProd (table3Row1.map Move.toGen)) = 15 := by
  rw [orderOf_eq_iff (by decide)]
  refine ⟨wordProd_table3Row1_pow_15, fun m hm hpos hpow ↦ ?_⟩
  have h0 : wordProd (table3Row1.map Move.toGen) ^ m =
      wordProd (table3Row1.map Move.toGen) ^ 0 := by simpa using hpow
  exact absurd (wordProd_table3Row1_pow_inj hm (by decide) h0) (Nat.ne_of_gt hpos)

/-- Two coset representatives `(1, 0, 0)` and `(1, 1, 0)` of the order-$15$ monodromy inside
`subK0`. -/
def fiberRepRow1 (i : Fin 2) : subK0 :=
  ⟨(1, Multiplicative.ofAdd (i.val : ZMod 2), Multiplicative.ofAdd 0),
    ⟨(Subgroup.zpowers cycle12345).one_mem, trivial⟩⟩

lemma wordProd_replicate15_table3Row1 :
    wordProd ((List.replicate 15 (table3Row1.map Move.toGen)).flatten) = 1 := by
  rw [wordProd_replicate_eq_pow, wordProd_table3Row1_pow_15]

/-- The two $360$-step lifted cycles of `table3Row1` in `SimpleGraph.mulCayley genSetG`. -/
def liftCycleRow1 (i : Fin 2) :
    (SimpleGraph.mulCayley genSetG).Walk ((fiberRepRow1 i : PuzzleGroup) * 1)
      ((fiberRepRow1 i : PuzzleGroup) * 1) :=
  (mulCayleyWalkOfWord ((fiberRepRow1 i : PuzzleGroup) * 1)
    ((List.replicate 15 (table3Row1.map Move.toGen)).flatten)
    (map_toGen_replicate_mem_genSetG table3Row1 15)).copy rfl
    (by rw [wordProd_replicate15_table3Row1, mul_one])

/-- Mapped $360$-step lifted cycles of `table3Row1` in `puzGraph cylindricalGrid2x3 0`. -/
noncomputable def liftCycleRow1Puz (i : Fin 2) :
    (puzGraph cylindricalGrid2x3 (0 : Fin 6)).Walk
      (puzGraphIsoMulCayley.symm ((fiberRepRow1 i : PuzzleGroup) * 1))
      (puzGraphIsoMulCayley.symm ((fiberRepRow1 i : PuzzleGroup) * 1)) :=
  (liftCycleRow1 i).map puzGraphIsoMulCayley.symm.toHom

/-- `table3Row1` lifts to a vertex-disjoint $2$-cycle cover of `SimpleGraph.mulCayley genSetG`
consisting of two simple cycles of length $360$. -/
theorem table3Row1_two_cycle_cover :
    IsVertexDisjointCycleCover (SimpleGraph.mulCayley genSetG)
      (fun i ↦ (fiberRepRow1 i : PuzzleGroup) * 1) liftCycleRow1 ∧
    ∀ i : Fin 2, (liftCycleRow1 i).length = 360 := by
  let fQ : Fintype (RightCoset subK0) := Fintype.ofFinite (RightCoset subK0)
  have hcard24 : @Fintype.card (RightCoset subK0) fQ = 24 := by
    rw [← @Nat.card_eq_fintype_card (RightCoset subK0) fQ, card_quotientK0]
  have hu_len : (table3Row1.map Move.toGen).length = @Fintype.card (RightCoset subK0) fQ := by
    rw [hcard24, List.length_map, length_table3Row1]
  have hu_nd := nodup_quotientK0_prefixes 1 table3Row1 (by decide)
  have hg_mem := conj_mem_subK0_of_k0Trace_last 1 table3Row1 rfl
  have hcov : ∀ i : Fin 2, (liftCycleRow1 i).IsCycle ∧ (liftCycleRow1 i).length = 360 := by
    intro i
    have hc := @cycleCover_of_monodromy_order PuzzleGroup _ subK0 fQ (by rw [hcard24]; decide)
      genSetG 1 (table3Row1.map Move.toGen) hu_len hu_nd hg_mem 15 (by decide)
      wordProd_table3Row1_pow_15 (fun _ h₁ _ h₂ ↦ wordProd_table3Row1_pow_inj h₁ h₂)
      (fiberRepRow1 i) (map_toGen_replicate_mem_genSetG table3Row1 15)
      wordProd_replicate15_table3Row1
    rw [hcard24] at hc
    exact ⟨hc.1, hc.2⟩
  have hdisj : ∀ i j : Fin 2, i ≠ j →
      List.Disjoint (liftCycleRow1 i).support (liftCycleRow1 j).support := by
    intro i j hij
    refine disjoint_cycleCover_of_not_orbit subK0 1 (table3Row1.map Move.toGen) hu_nd hg_mem
      15 (by decide) wordProd_table3Row1_pow_15 (fiberRepRow1 i) (fiberRepRow1 j) ?_
      (map_toGen_replicate_mem_genSetG table3Row1 15) wordProd_replicate15_table3Row1
    intro r _ heq
    have ht := congrArg (fun z : PuzzleGroup ↦ (puzzleToTuple z).2.1) heq
    have hp_z2 : (puzzleToTuple (1 * wordProd (table3Row1.map Move.toGen) * 1⁻¹)).2.1 = 0 := by
      simp [puzzleToTuple_wordProd_table3Row1]
    have hpow_z2 : ∀ n : ℕ,
        (puzzleToTuple ((1 * wordProd (table3Row1.map Move.toGen) * 1⁻¹) ^ n)).2.1 = 0 := by
      intro n
      induction n with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, puzzleToTuple_mul]
        change _ + _ = (0 : ZMod 2)
        rw [ih, hp_z2, add_zero]
    rw [puzzleToTuple_mul] at ht
    change (puzzleToTuple (fiberRepRow1 i : PuzzleGroup)).2.1 +
      (puzzleToTuple ((1 * wordProd (table3Row1.map Move.toGen) * 1⁻¹) ^ r)).2.1 =
      (puzzleToTuple (fiberRepRow1 j : PuzzleGroup)).2.1 at ht
    rw [hpow_z2 r, add_zero] at ht
    fin_cases i <;> fin_cases j <;> first | exact hij rfl | exact absurd ht (by decide)
  refine ⟨isVertexDisjointCycleCover_of_card_eq _ liftCycleRow1 (fun i ↦ (hcov i).1)
    (fun i ↦ (hcov i).2) hdisj (by rw [card_puzzleGroup]), fun i ↦ (hcov i).2⟩

/-- `table3Row1` lifts via `puzGraphIsoMulCayley.symm` to a vertex-disjoint $2$-cycle cover of
`puzGraph cylindricalGrid2x3 0` by two simple cycles of length $360$. -/
theorem table3Row1_two_cycle_cover_puzGraph :
    IsVertexDisjointCycleCover (puzGraph cylindricalGrid2x3 (0 : Fin 6))
      (fun i ↦ puzGraphIsoMulCayley.symm ((fiberRepRow1 i : PuzzleGroup) * 1))
      liftCycleRow1Puz ∧
    ∀ i : Fin 2, (liftCycleRow1Puz i).length = 360 := by
  refine ⟨table3Row1_two_cycle_cover.1.map_iso puzGraphIsoMulCayley.symm, fun i ↦ ?_⟩
  rw [liftCycleRow1Puz, SimpleGraph.Walk.length_map, table3Row1_two_cycle_cover.2 i]

end Papers.arxiv_2507_03926
