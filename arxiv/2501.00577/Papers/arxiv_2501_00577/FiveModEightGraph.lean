module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natália Bátorová, Stevan Gajović,
   "Arithmetic-geometric mean sequences over finite fields $\mathbb{F}_q$, where
   $q\equiv5\pmod{8}$", arXiv:2501.00577, https://arxiv.org/abs/2501.00577v2. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_00577.Defs

import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.GaussSum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Graph Structure and AGM Sequences over $\mathbb{F}_q$ for $q \equiv 5 \pmod{8}$

This module formalizes the graph-theoretic classification of the arithmetic-geometric mean (AGM)
directed graph $\mathcal{J}_{\mathbb{F}_q}$ and infinite AGM sequences over finite fields
$\mathbb{F}_q$ with $q \equiv 5 \pmod{8}$ from Natália Bátorová and Stevan Gajović,
*Arithmetic-geometric mean sequences over finite fields $\mathbb{F}_q$, where
$q \equiv 5 \pmod{8}$* (`arXiv:2501.00577v2`), under standard Lean axioms.

## Main declarations

* `odd_card_of_mod_eight_eq_five`, `isSquare_neg_one_of_mod_eight_eq_five`,
  `not_isSquare_two_of_mod_eight_eq_five`, `exists_sq_eq_neg_one_of_mod_eight_eq_five`,
  `not_isSquare_of_sq_eq_neg_one_of_mod_eight_eq_five`: standing quadratic character facts for
  $-1$, $2$, and fourth roots of unity $i$ ($i^2 = -1$) when $q \equiv 5 \pmod{8}$.
* `negSnd`, `agmDigraph_adj_iff_eq_or_eq_negSnd`, `card_childrenFinset_eq_two_or_zero`,
  `ncard_children_eq_two_or_zero`: second-coordinate negation $(A, B) \mapsto (A, -B)$ and the
  out-degree dichotomy ($2$ or $0$ children) in $\mathcal{J}_{\mathbb{F}_q}$.
* `hasChild_agmDigraph_iff_isSquare`, `quadCharHom_two_step_branch_eq_neg_one`,
  `hasChild_xor_negSnd`, `existsUnique_child_hasChild`, `nextAgm5Mod8`,
  `exists_directedCycle_in_component_of_adj`, `exists_directedCycle_of_exists_adj`: two-step
  quadratic character branching ($\phi_q(c d e f) = -1$), uniqueness of the child with children,
  and existence of a directed cycle whenever an edge exists.
* `card_childrenFinset_eq_two_and_mem_cycle_xor`, `two_lt_ncard_verts_of_mod_eight_eq_five`,
  `hasParent_xor_of_adj_swap`, `exists_two_step_swap_hasParent_xor`,
  `card_parentsFinset_eq_two_and_mem_cycle_xor`: child and parent structure along cycles and
  two-step paths in $\mathcal{J}_{\mathbb{F}_q}$.
* `cycleVert`, `cycleLeaf`, `swapParent`, `rootParentFirst`, `rootParentSecond`, `branchLeaf`,
  `componentParam`, `component_eq_range_componentParam`, `ncard_component_eq_six_mul`,
  `agmDigraph_adj_mem_component_iff`, `unique_directedCycle_in_component`,
  `component_dichotomy_of_mod_eight_eq_five`: $6n$-vertex parameterization, exact edge list, cycle
  uniqueness, and connected-component dichotomy for $\mathcal{J}_{\mathbb{F}_q}$.
* `hasChild_iff_exists_units_agm_step`, `agmSeq5Mod8`, `eq_agmSeq5Mod8_of_forall_adj`,
  `agmSeq5Mod8_cycleVert`, `agmSeq5Mod8_swapParent`, `agmSeq5Mod8_rootParentFirst`,
  `agmSeq5Mod8_rootParentSecond`, `exists_rootedCycle_agmSeq5Mod8_cases`: the infinite AGM sequence
  $\mathrm{AGM}_{\mathbb{F}_q}(a, b)$, its uniqueness, and its three periodic forms.

## Source correspondence

* Section 5 (`\label{chap5mod8}`, lines 409–524 of `main.tex`):
  - Standing arithmetic (line 410) -> `isSquare_neg_one_of_mod_eight_eq_five`,
    `not_isSquare_two_of_mod_eight_eq_five`, `not_isSquare_of_sq_eq_neg_one_of_mod_eight_eq_five`
  - Lemma 5.1 -> `negSnd`, `card_childrenFinset_eq_two_or_zero`
  - Theorem 5.2 -> `hasChild_xor_negSnd`,
    `exists_directedCycle_of_exists_adj`, `exists_directedCycle_in_component_of_adj`
  - Corollary 5.3 ->
    `card_childrenFinset_eq_two_and_mem_cycle_xor`
  - Theorem 5.4 -> `two_lt_ncard_verts_of_mod_eight_eq_five`
  - Theorem 5.5 -> `hasParent_xor_of_adj_swap`,
    `exists_two_step_swap_hasParent_xor`
  - Corollary 5.6 ->
    `card_parentsFinset_eq_two_and_mem_cycle_xor`
  - Theorem 5.7 (`\label{theoremGraph5mod8}`, Figure 2) -> `componentParam`,
    `component_eq_range_componentParam`, `agmDigraph_adj_mem_component_iff`,
    `unique_directedCycle_in_component`, `component_dichotomy_of_mod_eight_eq_five`
  - Definition 5.8 -> `hasChild_iff_exists_units_agm_step`,
    `agmSeq5Mod8`, `agmSeq5Mod8_cycleVert`, `agmSeq5Mod8_swapParent`,
    `agmSeq5Mod8_rootParentFirst`, `agmSeq5Mod8_rootParentSecond`,
    `exists_rootedCycle_agmSeq5Mod8_cases`
* Section 6 (`\label{sec-challenge}`, lines 615–627 of `main.tex`) ->
  `quadCharHom_two_step_means_eq_one`, `quadCharHom_two_step_branch_eq_neg_one`,
  `hasChild_xor_negSnd`

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_00577

section StandingArithmetic

/-- Any finite type of cardinality congruent to `5` modulo `8` has odd cardinality. -/
theorem odd_card_of_mod_eight_eq_five {α : Type*} [Fintype α] (hq : Fintype.card α % 8 = 5) :
    Odd (Fintype.card α) := Nat.odd_iff.mpr (by omega)

private theorem ne_zero_of_sq_eq_neg_one {F : Type*} [Field F] {i : F} (hi : i ^ 2 = -1) :
    i ≠ 0 := by rintro rfl; norm_num at hi

variable {F : Type*} [Field F] [Fintype F]

/-- Every finite field of cardinality congruent to `5` modulo `8` has characteristic not `2`. -/
theorem ringChar_ne_two_of_mod_eight_eq_five (hq : Fintype.card F % 8 = 5) : ringChar F ≠ 2 :=
  ringChar_ne_two_of_odd_card (odd_card_of_mod_eight_eq_five hq)

/-- In a finite field of cardinality congruent to `5` modulo `8`, `(2 : F)` is nonzero. -/
theorem two_ne_zero_of_mod_eight_eq_five (hq : Fintype.card F % 8 = 5) : (2 : F) ≠ 0 :=
  two_ne_zero_of_odd_card (odd_card_of_mod_eight_eq_five hq)

private theorem four_ne_zero_of_mod_eight_eq_five (hq : Fintype.card F % 8 = 5) : (4 : F) ≠ 0 := by
  have h2 := two_ne_zero_of_mod_eight_eq_five hq
  exact (by norm_num : (4 : F) = 2 * 2) ▸ mul_ne_zero h2 h2

/-- In a finite field of cardinality congruent to `5` modulo `8`, `-1` is a square. -/
theorem isSquare_neg_one_of_mod_eight_eq_five (hq : Fintype.card F % 8 = 5) :
    IsSquare (-1 : F) := FiniteField.isSquare_neg_one_iff.mpr (by omega)

/-- In a finite field of cardinality congruent to `5` modulo `8`, `quadCharHom F (-1) = 1`. -/
theorem quadCharHom_neg_one_of_mod_eight_eq_five (hq : Fintype.card F % 8 = 5) :
    quadCharHom F (-1) = 1 := by
  rw [quadCharHom_eq_one_iff, Units.val_neg, Units.val_one]
  exact isSquare_neg_one_of_mod_eight_eq_five hq

/-- In a finite field of cardinality congruent to `5` modulo `8`, `2` is not a square. -/
theorem not_isSquare_two_of_mod_eight_eq_five (hq : Fintype.card F % 8 = 5) :
    ¬IsSquare (2 : F) := fun h => (FiniteField.isSquare_two_iff.mp h).2 hq

/-- In a finite field of cardinality congruent to `5` modulo `8`, `quadCharHom F 2 = -1`. -/
theorem quadCharHom_two_of_mod_eight_eq_five (hq : Fintype.card F % 8 = 5) :
    quadCharHom F (Units.mk0 2 (two_ne_zero_of_mod_eight_eq_five hq)) = -1 := by
  rw [quadCharHom_eq_neg_one_iff, Units.val_mk0]; exact not_isSquare_two_of_mod_eight_eq_five hq

/-- Every finite field of cardinality congruent to `5` modulo `8` contains `i` with `i ^ 2 = -1`. -/
theorem exists_sq_eq_neg_one_of_mod_eight_eq_five (hq : Fintype.card F % 8 = 5) :
    ∃ i : F, i ^ 2 = -1 := by
  obtain ⟨i, hi⟩ := isSquare_neg_one_of_mod_eight_eq_five hq; exact ⟨i, by linear_combination -hi⟩

/-- When `Fintype.card F % 8 = 5`, no `i : F` with `i ^ 2 = -1` is a square in `F`. -/
theorem not_isSquare_of_sq_eq_neg_one_of_mod_eight_eq_five (hq : Fintype.card F % 8 = 5)
    {i : F} (hi : i ^ 2 = -1) : ¬IsSquare i := by
  rintro ⟨z, rfl⟩
  have hz0 : z ≠ 0 := by rintro rfl; norm_num at hi
  exact not_isSquare_two_of_mod_eight_eq_five hq
    ⟨(1 + z * z) / z, by field_simp [hz0]; linear_combination -hi⟩

/-- When `Fintype.card F % 8 = 5`, any `i : F` with `i ^ 2 = -1` has `quadCharHom F i = -1`. -/
theorem quadCharHom_of_sq_eq_neg_one_of_mod_eight_eq_five (hq : Fintype.card F % 8 = 5)
    {i : F} (hi : i ^ 2 = -1) (hi0 : i ≠ 0) : quadCharHom F (Units.mk0 i hi0) = -1 := by
  rw [quadCharHom_eq_neg_one_iff, Units.val_mk0]
  exact not_isSquare_of_sq_eq_neg_one_of_mod_eight_eq_five hq hi

private theorem isSquare_xor_of_mul_eq_sq_mul_i (hq : Fintype.card F % 8 = 5)
    {x y s i : F} (hs : s ≠ 0) (hi : i ^ 2 = -1) (hxy : x * y = s ^ 2 * i) :
    Xor (IsSquare x) (IsSquare y) := by
  have hi0 : i ≠ 0 := ne_zero_of_sq_eq_neg_one hi
  have hprod0 : x * y ≠ 0 := hxy ▸ mul_ne_zero (pow_ne_zero 2 hs) hi0
  let ux : Fˣ := Units.mk0 x (left_ne_zero_of_mul hprod0)
  let uy : Fˣ := Units.mk0 y (right_ne_zero_of_mul hprod0)
  have hu : ux * uy = Units.mk0 s hs ^ 2 * Units.mk0 i hi0 :=
    Units.ext (by simpa [ux, uy] using hxy)
  have hchar : quadCharHom F ux * quadCharHom F uy = -1 := by
    rw [← map_mul, hu, map_mul, quadCharHom_apply_sq, one_mul]
    exact quadCharHom_of_sq_eq_neg_one_of_mod_eight_eq_five hq hi hi0
  have hx_iff : IsSquare x ↔ quadCharHom F ux = 1 := (quadCharHom_eq_one_iff ux).symm
  have hy_iff : IsSquare y ↔ quadCharHom F uy = 1 := (quadCharHom_eq_one_iff uy).symm
  rw [hx_iff, hy_iff]
  rcases quadCharHom_dichotomy ux with hx | hx <;>
    rcases quadCharHom_dichotomy uy with hy | hy <;> simp_all [Xor]

end StandingArithmetic

section Children

variable {F : Type*} [Field F] [Fintype F]

/-- Second-coordinate negation involution `(A, B) ↦ (A, -B)` on `AgmVertex F` when
`Fintype.card F % 8 = 5` (so `-1` is a square in `F`). -/
def negSnd (hq : Fintype.card F % 8 = 5) (w : AgmVertex F) : AgmVertex F :=
  AgmVertex.mk' w.fst (-w.snd) w.fst_ne_zero (neg_ne_zero.mpr w.snd_ne_zero)
    ((by ring : w.fst * (-w.snd) = (-1) * (w.fst * w.snd)) ▸
      (isSquare_neg_one_of_mod_eight_eq_five hq).mul w.isSquare_mul)
    w.fst_ne_neg_snd (by rw [neg_neg]; exact w.fst_ne_snd)

theorem negSnd_def (hq : Fintype.card F % 8 = 5) (w : AgmVertex F) :
    (negSnd hq w).1 = (w.fst, -w.snd) := by rfl
@[simp, grind =] theorem fst_negSnd (hq : Fintype.card F % 8 = 5) (w : AgmVertex F) :
    (negSnd hq w).fst = w.fst := by rfl
@[simp, grind =] theorem snd_negSnd (hq : Fintype.card F % 8 = 5) (w : AgmVertex F) :
    (negSnd hq w).snd = -w.snd := by rfl
@[simp] theorem negSnd_negSnd (hq : Fintype.card F % 8 = 5) (w : AgmVertex F) :
    negSnd hq (negSnd hq w) = w := by ext <;> simp
theorem negSnd_injective (hq : Fintype.card F % 8 = 5) : Function.Injective (negSnd hq) :=
  Function.Involutive.injective (negSnd_negSnd hq)

/-- For every AGM vertex `w` when `Fintype.card F % 8 = 5`, `negSnd hq w ≠ w`. -/
theorem negSnd_ne_self (hq : Fintype.card F % 8 = 5) (w : AgmVertex F) :
    negSnd hq w ≠ w := fun h => by
  have hsnd : -w.snd = w.snd := congrArg AgmVertex.snd h
  have h2 : (2 : F) * w.snd = 0 := by linear_combination -hsnd
  exact w.snd_ne_zero ((mul_eq_zero.mp h2).resolve_left (two_ne_zero_of_mod_eight_eq_five hq))

/-- Negating the second coordinate of a child vertex preserves adjacency in `agmDigraph F`. -/
theorem agmDigraph_adj_negSnd_right (hq : Fintype.card F % 8 = 5) (v w : AgmVertex F) :
    (agmDigraph F).Adj v (negSnd hq w) ↔ (agmDigraph F).Adj v w := by simp

/-- Negating the second coordinate of a vertex preserves `HasParent` in `agmDigraph F`. -/
theorem hasParent_negSnd_iff (hq : Fintype.card F % 8 = 5) (w : AgmVertex F) :
    HasParent (agmDigraph F) (negSnd hq w) ↔ HasParent (agmDigraph F) w := by simp

/-- When `Fintype.card F % 8 = 5`, swapping coordinates preserves `HasParent` in `agmDigraph F`. -/
theorem hasParent_swap_iff (hq : Fintype.card F % 8 = 5) (w : AgmVertex F) :
    HasParent (agmDigraph F) w.swap ↔ HasParent (agmDigraph F) w := by
  have hodd := odd_card_of_mod_eight_eq_five hq
  rw [hasParent_agmDigraph_iff_isSquare hodd, hasParent_agmDigraph_iff_isSquare hodd,
    AgmVertex.fst_swap, AgmVertex.snd_swap]
  exact ⟨fun h => (by ring : w.fst ^ 2 - w.snd ^ 2 = (-1) * (w.snd ^ 2 - w.fst ^ 2)) ▸
      (isSquare_neg_one_of_mod_eight_eq_five hq).mul h,
    fun h => (by ring : w.snd ^ 2 - w.fst ^ 2 = (-1) * (w.fst ^ 2 - w.snd ^ 2)) ▸
      (isSquare_neg_one_of_mod_eight_eq_five hq).mul h⟩

/-- Given `v → w` in `agmDigraph F` when `Fintype.card F % 8 = 5`, the children of `v` are `w` and
`negSnd hq w`. -/
theorem agmDigraph_adj_iff_eq_or_eq_negSnd (hq : Fintype.card F % 8 = 5) {v w : AgmVertex F}
    (hvw : (agmDigraph F).Adj v w) (u : AgmVertex F) :
    (agmDigraph F).Adj v u ↔ u = w ∨ u = negSnd hq w := by
  refine ⟨fun hvu => ?_,
    by rintro (rfl | rfl); exacts [hvw, (agmDigraph_adj_negSnd_right hq v w).mpr hvw]⟩
  rcases (agmDigraph_adj v w).mp hvw with ⟨hwf, hws⟩
  rcases (agmDigraph_adj v u).mp hvu with ⟨huf, hus⟩
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hus.trans hws.symm) with hs | hs
  · exact Or.inl (AgmVertex.ext (huf.trans hwf.symm) hs)
  · exact Or.inr (AgmVertex.ext (huf.trans hwf.symm) hs)

/-- Underlying set of `childrenFinset F v` along an edge `v → w` when `Fintype.card F % 8 = 5`. -/
theorem coe_childrenFinset_eq_pair_of_adj (hq : Fintype.card F % 8 = 5) {v w : AgmVertex F}
    (hvw : (agmDigraph F).Adj v w) :
    (childrenFinset F v : Set (AgmVertex F)) = {w, negSnd hq w} := by
  ext u; simp only [Finset.mem_coe, mem_childrenFinset, agmDigraph_adj_iff_eq_or_eq_negSnd hq hvw u,
    Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Given `u → v` over odd cardinality, the parents of `v` are `u` and `u.swap`. -/
theorem agmDigraph_adj_left_iff_eq_or_eq_swap (hq : Odd (Fintype.card F)) {u v : AgmVertex F}
    (huv : (agmDigraph F).Adj u v) (z : AgmVertex F) :
    (agmDigraph F).Adj z v ↔ z = u ∨ z = u.swap :=
  ⟨fun hzv => eq_or_eq_swap_of_agmDigraph_adj hq hzv huv,
    by rintro (rfl | rfl); exacts [huv, (agmDigraph_adj_swap_left u v).mpr huv]⟩

/-- Underlying set of `parentsFinset F v` along an edge `u → v` over odd cardinality. -/
theorem coe_parentsFinset_eq_pair_of_adj (hq : Odd (Fintype.card F)) {u v : AgmVertex F}
    (huv : (agmDigraph F).Adj u v) :
    (parentsFinset F v : Set (AgmVertex F)) = {u, u.swap} := by
  ext z; simp only [Finset.mem_coe, mem_parentsFinset,
    agmDigraph_adj_left_iff_eq_or_eq_swap hq huv z, Set.mem_insert_iff, Set.mem_singleton_iff]

/-- Every AGM vertex with a child when `Fintype.card F % 8 = 5` has `Set.ncard` child count `2`. -/
theorem ncard_children_eq_two (hq : Fintype.card F % 8 = 5) {v : AgmVertex F}
    (hv : HasChild (agmDigraph F) v) : {u : AgmVertex F | (agmDigraph F).Adj v u}.ncard = 2 := by
  obtain ⟨w, hvw⟩ := (hasChild_iff (agmDigraph F) v).mp hv
  have hset : {u : AgmVertex F | (agmDigraph F).Adj v u} = {w, negSnd hq w} := by
    ext u; simp only [Set.mem_ofPred_eq, agmDigraph_adj_iff_eq_or_eq_negSnd hq hvw u,
      Set.mem_insert_iff, Set.mem_singleton_iff]
  rw [hset, Set.ncard_pair (negSnd_ne_self hq w).symm]

/-- Every AGM vertex that has a child when `Fintype.card F % 8 = 5` has `Finset` child count `2`. -/
theorem card_childrenFinset_eq_two (hq : Fintype.card F % 8 = 5) {v : AgmVertex F}
    (hv : HasChild (agmDigraph F) v) : (childrenFinset F v).card = 2 := by
  rw [← Set.ncard_coe_finset (childrenFinset F v)]
  convert ncard_children_eq_two hq hv using 2
  ext u; simp only [Finset.mem_coe, mem_childrenFinset, Set.mem_ofPred_eq]

/-- Every vertex of `agmDigraph F` when `Fintype.card F % 8 = 5` has `2` or `0` children. -/
theorem card_childrenFinset_eq_two_or_zero (hq : Fintype.card F % 8 = 5) (v : AgmVertex F) :
    (childrenFinset F v).card = 2 ∨ (childrenFinset F v).card = 0 := by
  by_cases hv : HasChild (agmDigraph F) v
  · exact Or.inl (card_childrenFinset_eq_two hq hv)
  · exact Or.inr (Finset.card_eq_zero.mpr (Finset.eq_empty_iff_forall_notMem.mpr fun u hu =>
      hv ((hasChild_iff (agmDigraph F) v).mpr ⟨u, mem_childrenFinset.mp hu⟩)))

/-- `Set.ncard` form of the `2`-or-`0` children dichotomy when `Fintype.card F % 8 = 5`. -/
theorem ncard_children_eq_two_or_zero (hq : Fintype.card F % 8 = 5) (v : AgmVertex F) :
    {u : AgmVertex F | (agmDigraph F).Adj v u}.ncard = 2 ∨
      {u : AgmVertex F | (agmDigraph F).Adj v u}.ncard = 0 := by
  by_cases hv : HasChild (agmDigraph F) v
  · exact Or.inl (ncard_children_eq_two hq hv)
  · right
    have hemp : {u : AgmVertex F | (agmDigraph F).Adj v u} = ∅ := by
      ext u; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hvu => hv ((hasChild_iff (agmDigraph F) v).mpr ⟨u, hvu⟩)
    rw [hemp, Set.ncard_empty]

end Children

section NonemptyEdgesAndCycles

variable {F : Type*} [Field F] [Fintype F]

/-- Over a finite field with `Fintype.card F % 8 = 5`, an AGM vertex `w = (A, B)` has a child in
`agmDigraph F` iff `((A + B) / 2) * d` is a square in `F` for a square root `d` of `A * B`. -/
theorem hasChild_agmDigraph_iff_isSquare (hq : Fintype.card F % 8 = 5) (w : AgmVertex F)
    {d : F} (hd : d ^ 2 = w.fst * w.snd) :
    HasChild (agmDigraph F) w ↔ IsSquare (((w.fst + w.snd) / 2) * d) := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_mod_eight_eq_five hq
  refine ⟨?_, fun hsq => ?_⟩
  · rintro ⟨u, hvu⟩
    rcases (agmDigraph_adj w u).mp hvu with ⟨huf, hus⟩
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hd.trans hus.symm) with rfl | rfl
    · exact huf ▸ u.isSquare_mul
    · rw [← huf]
      exact (by ring : u.fst * (-u.snd) = (-1) * (u.fst * u.snd)) ▸
        (isSquare_neg_one_of_mod_eight_eq_five hq).mul u.isSquare_mul
  · have hc0 : (w.fst + w.snd) / 2 ≠ 0 :=
      div_ne_zero (add_eq_zero_iff_eq_neg.not.mpr w.fst_ne_neg_snd) h2
    have hd0 : d ≠ 0 := by rintro rfl; exact w.mul_ne_zero' (by linear_combination -hd)
    have hdiff_sq : ((w.fst + w.snd) / 2) ^ 2 - d ^ 2 = ((w.fst - w.snd) / 2) ^ 2 := by
      rw [hd]; field_simp [h2]; ring
    have hdiff_ne : ((w.fst + w.snd) / 2) ^ 2 - d ^ 2 ≠ 0 :=
      hdiff_sq ▸ pow_ne_zero 2 (div_ne_zero (sub_ne_zero.mpr w.fst_ne_snd) h2)
    let u : AgmVertex F := AgmVertex.mk' ((w.fst + w.snd) / 2) d hc0 hd0 hsq
      (fun heq => hdiff_ne (by rw [heq, sub_self])) (fun heq => hdiff_ne (by rw [heq]; ring))
    exact (hasChild_iff (agmDigraph F) w).mpr ⟨u, (agmDigraph_adj w u).mpr ⟨rfl, hd⟩⟩

private theorem two_step_means_mul_eq_sq (hq : Fintype.card F % 8 = 5) {v w : AgmVertex F}
    (hvw : (agmDigraph F).Adj v w) :
    ((w.fst + w.snd) / 2) * ((w.fst - w.snd) / 2) = ((v.fst - v.snd) / 4) ^ 2 := by
  have h2 := two_ne_zero_of_mod_eight_eq_five hq
  have h4 := four_ne_zero_of_mod_eight_eq_five hq
  rcases (agmDigraph_adj v w).mp hvw with ⟨hwf, hws⟩
  have hstep : ((w.fst + w.snd) / 2) * ((w.fst - w.snd) / 2) = (w.fst ^ 2 - w.snd ^ 2) / 4 := by
    field_simp [h2, h4]; ring
  rw [hstep, hwf, hws]; field_simp [h2, h4]; ring

/-- Along an edge `v → w`, `((w.fst + w.snd) / 2) * ((w.fst - w.snd) / 2)` has quadratic character
`1`. -/
theorem quadCharHom_two_step_means_eq_one (hq : Fintype.card F % 8 = 5) {v w : AgmVertex F}
    (hvw : (agmDigraph F).Adj v w) :
    ∃ hne : ((w.fst + w.snd) / 2) * ((w.fst - w.snd) / 2) ≠ 0,
      quadCharHom F (Units.mk0 (((w.fst + w.snd) / 2) * ((w.fst - w.snd) / 2)) hne) = 1 := by
  have hprod := two_step_means_mul_eq_sq hq hvw
  have hne : ((w.fst + w.snd) / 2) * ((w.fst - w.snd) / 2) ≠ 0 :=
    hprod ▸ pow_ne_zero 2 (div_ne_zero (sub_ne_zero.mpr v.fst_ne_snd)
      (four_ne_zero_of_mod_eight_eq_five hq))
  exact ⟨hne, (quadCharHom_eq_one_iff _).mpr (by rw [Units.val_mk0, hprod]; exact ⟨_, sq _⟩)⟩

/-- Along an edge `v → w` with `w = (A, B)`, if `d ^ 2 = A * B` and `f ^ 2 = -A * B`, then
`((A + B) / 2) * d * (((A - B) / 2) * f)` is nonzero and has quadratic character `-1`. -/
theorem quadCharHom_two_step_branch_eq_neg_one (hq : Fintype.card F % 8 = 5) {v w : AgmVertex F}
    (hvw : (agmDigraph F).Adj v w) {d f : F} (hd : d ^ 2 = w.fst * w.snd)
    (hf : f ^ 2 = -(w.fst * w.snd)) :
    ∃ hne : ((w.fst + w.snd) / 2) * d * (((w.fst - w.snd) / 2) * f) ≠ 0,
      quadCharHom F
        (Units.mk0 (((w.fst + w.snd) / 2) * d * (((w.fst - w.snd) / 2) * f)) hne) = -1 := by
  have hd0 : d ≠ 0 := by rintro rfl; exact w.mul_ne_zero' (by linear_combination -hd)
  let i : F := f / d
  have hi : i ^ 2 = -1 := by dsimp only [i]; field_simp [hd0]; linear_combination hf + hd
  have hi0 : i ≠ 0 := ne_zero_of_sq_eq_neg_one hi
  have hs0 : ((v.fst - v.snd) / 4) * d ≠ 0 :=
    mul_ne_zero (div_ne_zero (sub_ne_zero.mpr v.fst_ne_snd) (four_ne_zero_of_mod_eight_eq_five hq))
      hd0
  have hmean := two_step_means_mul_eq_sq hq hvw
  have hfi : f = d * i := (mul_div_cancel₀ f hd0).symm
  have hident : ((w.fst + w.snd) / 2) * d * (((w.fst - w.snd) / 2) * f) =
      (((v.fst - v.snd) / 4) * d) ^ 2 * i := by
    calc ((w.fst + w.snd) / 2) * d * (((w.fst - w.snd) / 2) * f)
        = (((w.fst + w.snd) / 2) * ((w.fst - w.snd) / 2)) * d * (d * i) := by rw [← hfi]; ring
      _ = (((v.fst - v.snd) / 4) * d) ^ 2 * i := by rw [hmean]; ring
  have hne := hident ▸ mul_ne_zero (pow_ne_zero 2 hs0) hi0
  refine ⟨hne, ?_⟩
  have hunit : Units.mk0 (((w.fst + w.snd) / 2) * d * (((w.fst - w.snd) / 2) * f)) hne =
      Units.mk0 (((v.fst - v.snd) / 4) * d) hs0 ^ 2 * Units.mk0 i hi0 :=
    Units.ext (by simpa using hident)
  rw [hunit, map_mul, quadCharHom_apply_sq, one_mul]
  exact quadCharHom_of_sq_eq_neg_one_of_mod_eight_eq_five hq hi hi0

/-- When `Fintype.card F % 8 = 5`, for every edge `v → w` in `agmDigraph F`, one and only one of
the two children `w` and `negSnd hq w` of `v` has children in `agmDigraph F`. -/
theorem hasChild_xor_negSnd (hq : Fintype.card F % 8 = 5) {v w : AgmVertex F}
    (hvw : (agmDigraph F).Adj v w) :
    Xor (HasChild (agmDigraph F) w) (HasChild (agmDigraph F) (negSnd hq w)) := by
  obtain ⟨d, hd'⟩ := w.isSquare_mul
  have hd : d ^ 2 = w.fst * w.snd := by linear_combination -hd'
  have hd0 : d ≠ 0 := by rintro rfl; exact w.mul_ne_zero' (by linear_combination -hd)
  obtain ⟨i, hi⟩ := exists_sq_eq_neg_one_of_mod_eight_eq_five hq
  let f : F := i * d
  have hf : f ^ 2 = (negSnd hq w).fst * (negSnd hq w).snd := by
    simp only [f, fst_negSnd, snd_negSnd]; linear_combination d ^ 2 * hi - hd
  rw [hasChild_agmDigraph_iff_isSquare hq w hd,
    hasChild_agmDigraph_iff_isSquare hq (negSnd hq w) hf]
  have hs0 : ((v.fst - v.snd) / 4) * d ≠ 0 :=
    mul_ne_zero (div_ne_zero (sub_ne_zero.mpr v.fst_ne_snd)
      (four_ne_zero_of_mod_eight_eq_five hq)) hd0
  have hmean := two_step_means_mul_eq_sq hq hvw
  refine isSquare_xor_of_mul_eq_sq_mul_i hq hs0 hi ?_
  simp only [f, fst_negSnd, snd_negSnd, ← sub_eq_add_neg]
  calc ((w.fst + w.snd) / 2) * d * (((w.fst - w.snd) / 2) * (i * d))
      = (((w.fst + w.snd) / 2) * ((w.fst - w.snd) / 2)) * d ^ 2 * i := by ring
    _ = (((v.fst - v.snd) / 4) * d) ^ 2 * i := by rw [hmean]; ring

/-- Every AGM vertex `p` with `HasChild (agmDigraph F) p` when `Fintype.card F % 8 = 5` has a
unique child that itself satisfies `HasChild (agmDigraph F)`. -/
theorem existsUnique_child_hasChild (hq : Fintype.card F % 8 = 5) {p : AgmVertex F}
    (hp : HasChild (agmDigraph F) p) :
    ∃! q : AgmVertex F, (agmDigraph F).Adj p q ∧ HasChild (agmDigraph F) q := by
  obtain ⟨w, hpw⟩ := (hasChild_iff (agmDigraph F) p).mp hp
  rcases hasChild_xor_negSnd hq hpw with ⟨hw, hnw⟩ | ⟨hnw, hw⟩
  · refine ⟨w, ⟨hpw, hw⟩, fun q ⟨hpq, hq_ch⟩ => ?_⟩
    rcases (agmDigraph_adj_iff_eq_or_eq_negSnd hq hpw q).mp hpq with rfl | rfl
    · rfl
    · exact absurd hq_ch hnw
  · refine ⟨negSnd hq w, ⟨(agmDigraph_adj_negSnd_right hq p w).mpr hpw, hnw⟩,
      fun q ⟨hpq, hq_ch⟩ => ?_⟩
    rcases (agmDigraph_adj_iff_eq_or_eq_negSnd hq hpw q).mp hpq with rfl | rfl
    · exact absurd hq_ch hw
    · rfl

/-- The unique child of `p` in `agmDigraph F` that itself has children. -/
noncomputable def nextAgm5Mod8 (hq : Fintype.card F % 8 = 5) (p : AgmVertex F)
    (hp : HasChild (agmDigraph F) p) : AgmVertex F :=
  (existsUnique_child_hasChild hq hp).choose

theorem agmDigraph_adj_nextAgm5Mod8 (hq : Fintype.card F % 8 = 5) (p : AgmVertex F)
    (hp : HasChild (agmDigraph F) p) : (agmDigraph F).Adj p (nextAgm5Mod8 hq p hp) :=
  (existsUnique_child_hasChild hq hp).choose_spec.1.1
theorem hasChild_nextAgm5Mod8 (hq : Fintype.card F % 8 = 5) (p : AgmVertex F)
    (hp : HasChild (agmDigraph F) p) : HasChild (agmDigraph F) (nextAgm5Mod8 hq p hp) :=
  (existsUnique_child_hasChild hq hp).choose_spec.1.2
theorem eq_nextAgm5Mod8_of_adj_of_hasChild (hq : Fintype.card F % 8 = 5) {p q : AgmVertex F}
    (hp : HasChild (agmDigraph F) p) (hpq : (agmDigraph F).Adj p q)
    (hq_ch : HasChild (agmDigraph F) q) : q = nextAgm5Mod8 hq p hp :=
  (existsUnique_child_hasChild hq hp).choose_spec.2 q ⟨hpq, hq_ch⟩

theorem not_hasChild_negSnd_nextAgm5Mod8 (hq : Fintype.card F % 8 = 5) (p : AgmVertex F)
    (hp : HasChild (agmDigraph F) p) :
    ¬HasChild (agmDigraph F) (negSnd hq (nextAgm5Mod8 hq p hp)) := by
  rcases hasChild_xor_negSnd hq (agmDigraph_adj_nextAgm5Mod8 hq p hp) with ⟨_, hnw⟩ | ⟨_, hnw⟩
  · exact hnw
  · exact absurd (hasChild_nextAgm5Mod8 hq p hp) hnw

/-- Transition map on AGM vertices with children sending each vertex to its unique child with
children. -/
noncomputable def agmStep5Mod8 (hq : Fintype.card F % 8 = 5)
    (x : {p : AgmVertex F // HasChild (agmDigraph F) p}) :
    {p : AgmVertex F // HasChild (agmDigraph F) p} :=
  ⟨nextAgm5Mod8 hq x.1 x.2, hasChild_nextAgm5Mod8 hq x.1 x.2⟩

private theorem agmDigraph_adj_agmStep5Mod8 (hq : Fintype.card F % 8 = 5)
    (x : {p : AgmVertex F // HasChild (agmDigraph F) p}) :
    (agmDigraph F).Adj x.1 (agmStep5Mod8 hq x).1 := agmDigraph_adj_nextAgm5Mod8 hq x.1 x.2

private theorem mem_component_iterate_agmStep5Mod8 (hq : Fintype.card F % 8 = 5)
    {K : (agmUnderlyingGraph F).ConnectedComponent}
    (x : {p : AgmVertex F // HasChild (agmDigraph F) p}) (hx : x.1 ∈ K) (k : ℕ) :
    ((agmStep5Mod8 hq)^[k] x).1 ∈ K := by
  induction k with
  | zero => exact hx
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    exact K.mem_supp_of_adj_mem_supp ih
      ((agmUnderlyingGraph_adj_of_odd_card (odd_card_of_mod_eight_eq_five hq) _ _).mpr
        (Or.inl (agmDigraph_adj_agmStep5Mod8 hq _)))

/-- When `Fintype.card F % 8 = 5`, every connected component `K` of `agmUnderlyingGraph F` that
contains at least one directed edge contains a directed cycle `C` of `agmDigraph F`. -/
theorem exists_directedCycle_in_component_of_adj (hq : Fintype.card F % 8 = 5)
    {K : (agmUnderlyingGraph F).ConnectedComponent} {u v : AgmVertex F}
    (huK : u ∈ K) (huv : (agmDigraph F).Adj u v) :
    ∃ (n : ℕ) (C : DirectedCycle (agmDigraph F) n), ∀ w ∈ C, w ∈ K := by
  classical
  let start : {p : AgmVertex F // HasChild (agmDigraph F) p} :=
    ⟨u, (hasChild_iff (agmDigraph F) u).mpr ⟨v, huv⟩⟩
  obtain ⟨a, b, hab_ne, hab_eq⟩ :=
    Finite.exists_ne_map_eq_of_infinite (fun k : ℕ => (agmStep5Mod8 hq)^[k] start)
  wlog hab : a < b generalizing a b
  · exact this b a hab_ne.symm hab_eq.symm (by omega)
  let x₀ := (agmStep5Mod8 hq)^[a] start
  have hx₀K : x₀.1 ∈ K := mem_component_iterate_agmStep5Mod8 hq start huK a
  have hper₀ : ∃ m : ℕ, 0 < m ∧ (agmStep5Mod8 hq)^[m] x₀ = x₀ :=
    ⟨b - a, by omega, by
      dsimp only [x₀]; rw [← Function.iterate_add_apply, Nat.sub_add_cancel (Nat.le_of_lt hab)]
      exact hab_eq.symm⟩
  let n : ℕ := Nat.find hper₀
  have hn_pos : 0 < n := (Nat.find_spec hper₀).1
  have hn_eq : (agmStep5Mod8 hq)^[n] x₀ = x₀ := (Nat.find_spec hper₀).2
  have hn_min : ∀ m : ℕ, m < n → 0 < m → (agmStep5Mod8 hq)^[m] x₀ ≠ x₀ :=
    fun m hm hm0 hmeq => Nat.find_min hper₀ hm ⟨hm0, hmeq⟩
  have hmul : ∀ q : ℕ, (agmStep5Mod8 hq)^[n * q] x₀ = x₀ := fun q => by
    induction q with
    | zero => simp
    | succ q ih =>
      rw [(by ring : n * (q + 1) = n + n * q), Function.iterate_add_apply, ih, hn_eq]
  have hmod : ∀ m : ℕ, (agmStep5Mod8 hq)^[m % n] x₀ = (agmStep5Mod8 hq)^[m] x₀ := fun m => by
    conv_rhs => rw [← Nat.div_add_mod m n, add_comm, Function.iterate_add_apply, hmul (m / n)]
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hinj : Function.Injective (fun i : ZMod n => ((agmStep5Mod8 hq)^[i.val] x₀).1) := by
    intro i j hij
    have hij' : (agmStep5Mod8 hq)^[i.val] x₀ = (agmStep5Mod8 hq)^[j.val] x₀ := Subtype.ext hij
    have hi_lt : i.val < n := ZMod.val_lt i
    have hj_lt : j.val < n := ZMod.val_lt j
    by_contra hne
    rcases lt_or_gt_of_ne (fun hv => hne (ZMod.val_injective n hv)) with hlt | hgt
    · exact hn_min (n - j.val + i.val) (by omega) (by omega) (by
        rw [Function.iterate_add_apply, hij', ← Function.iterate_add_apply,
          Nat.sub_add_cancel (Nat.le_of_lt hj_lt), hn_eq])
    · exact hn_min (n - i.val + j.val) (by omega) (by omega) (by
        rw [Function.iterate_add_apply, ← hij', ← Function.iterate_add_apply,
          Nat.sub_add_cancel (Nat.le_of_lt hi_lt), hn_eq])
  let c : RootedDirectedCycle (agmDigraph F) n :=
    { pos := hn_pos, toFun := fun i => ((agmStep5Mod8 hq)^[i.val] x₀).1, injective := hinj
      adj_succ := fun i => by
        have hi1 : i + 1 = ((i.val + 1 : ℕ) : ZMod n) := by simp
        rw [hi1, ZMod.val_natCast, hmod (i.val + 1), Function.iterate_succ_apply']
        exact agmDigraph_adj_agmStep5Mod8 hq _ }
  refine ⟨n, DirectedCycle.mk c, fun w hw => ?_⟩
  obtain ⟨i, rfl⟩ := DirectedCycle.mem_mk_iff.mp hw
  exact mem_component_iterate_agmStep5Mod8 hq x₀ hx₀K i.val

/-- When `Fintype.card F % 8 = 5`, if the edge set of `agmDigraph F` is nonempty, then
`agmDigraph F` contains a directed cycle. -/
theorem exists_directedCycle_of_exists_adj (hq : Fintype.card F % 8 = 5)
    (hE : ∃ u v : AgmVertex F, (agmDigraph F).Adj u v) :
    ∃ n : ℕ, Nonempty (DirectedCycle (agmDigraph F) n) := by
  obtain ⟨u, v, huv⟩ := hE
  obtain ⟨n, C, -⟩ := exists_directedCycle_in_component_of_adj hq
    (SimpleGraph.ConnectedComponent.connectedComponentMk_mem (G := agmUnderlyingGraph F) (v := u))
    huv
  exact ⟨n, ⟨C⟩⟩

end NonemptyEdgesAndCycles

section CycleChildrenAndParents

variable {F : Type*} [Field F] [Fintype F]

/-- Along a rooted cycle `c`, the unique child with children of `c.toFun i` is `c.toFun (i + 1)`. -/
theorem nextAgm5Mod8_rootedCycle_toFun (hq : Fintype.card F % 8 = 5) {n : ℕ}
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n)
    (hp : HasChild (agmDigraph F) (c.toFun i)) :
    nextAgm5Mod8 hq (c.toFun i) hp = c.toFun (i + 1) :=
  (eq_nextAgm5Mod8_of_adj_of_hasChild hq hp (c.adj_succ i)
    ((hasChild_iff (agmDigraph F) _).mpr ⟨c.toFun (i + 1 + 1), c.adj_succ (i + 1)⟩)).symm

/-- Every vertex `v` in a directed cycle `C` when `Fintype.card F % 8 = 5` has `2` children: one
belongs to `C`, and the other has no children (hence is not in `C`). -/
theorem card_childrenFinset_eq_two_and_mem_cycle_xor (hq : Fintype.card F % 8 = 5) {n : ℕ}
    (C : DirectedCycle (agmDigraph F) n) {v : AgmVertex F} (hv : v ∈ C) :
    (childrenFinset F v).card = 2 ∧
      ∃ c' u' : AgmVertex F, c' ≠ u' ∧ (childrenFinset F v : Set (AgmVertex F)) = {c', u'} ∧
        c' ∈ C ∧ u' ∉ C ∧ ¬HasChild (agmDigraph F) u' := by
  obtain ⟨c', hc'C, hvc'⟩ := DirectedCycle.exists_mem_adj_right hv
  obtain ⟨c'', -, hc'c''⟩ := DirectedCycle.exists_mem_adj_right hc'C
  have hv_ch : HasChild (agmDigraph F) v := (hasChild_iff (agmDigraph F) v).mpr ⟨c', hvc'⟩
  have hc'_ch : HasChild (agmDigraph F) c' := (hasChild_iff (agmDigraph F) c').mpr ⟨c'', hc'c''⟩
  have hu'_nch : ¬HasChild (agmDigraph F) (negSnd hq c') := by
    rcases hasChild_xor_negSnd hq hvc' with ⟨_, hnw⟩ | ⟨_, hnw⟩
    · exact hnw
    · exact absurd hc'_ch hnw
  have hu'_notMem : negSnd hq c' ∉ C := fun hmem => by
    obtain ⟨w, -, hu'w⟩ := DirectedCycle.exists_mem_adj_right hmem
    exact hu'_nch ((hasChild_iff (agmDigraph F) _).mpr ⟨w, hu'w⟩)
  exact ⟨card_childrenFinset_eq_two hq hv_ch, c', negSnd hq c', (negSnd_ne_self hq c').symm,
    coe_childrenFinset_eq_pair_of_adj hq hvc', hc'C, hu'_notMem, hu'_nch⟩

/-- Every directed cycle `C` in `agmDigraph F` when `Fintype.card F % 8 = 5` has `> 2` vertices. -/
theorem two_lt_ncard_verts_of_mod_eight_eq_five (hq : Fintype.card F % 8 = 5) {n : ℕ}
    (C : DirectedCycle (agmDigraph F) n) : 2 < C.verts.ncard := by
  rw [C.ncard_verts]; exact C.two_lt_length (odd_card_of_mod_eight_eq_five hq)

/-- Every directed cycle `C` in `agmDigraph F` when `Fintype.card F % 8 = 5` has length `n > 2`. -/
theorem two_lt_length_of_mod_eight_eq_five (hq : Fintype.card F % 8 = 5) {n : ℕ}
    (C : DirectedCycle (agmDigraph F) n) : 2 < n :=
  C.two_lt_length (odd_card_of_mod_eight_eq_five hq)

/-- When `Fintype.card F % 8 = 5`, if `u → v` and `p → v.swap` in `agmDigraph F`, then one and
only one of `u` and `p` has parents in `agmDigraph F`. -/
theorem hasParent_xor_of_adj_swap (hq : Fintype.card F % 8 = 5) {u v p : AgmVertex F}
    (huv : (agmDigraph F).Adj u v) (hp : (agmDigraph F).Adj p v.swap) :
    Xor (HasParent (agmDigraph F) u) (HasParent (agmDigraph F) p) := by
  have hodd := odd_card_of_mod_eight_eq_five hq
  have h2 := two_ne_zero_of_mod_eight_eq_five hq
  have h4 := four_ne_zero_of_mod_eight_eq_five hq
  rw [hasParent_agmDigraph_iff_isSquare hodd u, hasParent_agmDigraph_iff_isSquare hodd p]
  rcases (agmDigraph_adj u v).mp huv with ⟨hvf, hvs⟩
  rcases (agmDigraph_adj p v.swap).mp hp with ⟨hpf, hps⟩
  simp only [AgmVertex.fst_swap, AgmVertex.snd_swap] at hpf hps
  let x : F := (u.fst - u.snd) / 2
  let y : F := (p.fst - p.snd) / 2
  have hx2 : x ^ 2 = v.fst ^ 2 - v.snd ^ 2 := by
    dsimp only [x]; rw [hvf, hvs]; field_simp [h2]; ring
  have hy2 : y ^ 2 = -(v.fst ^ 2 - v.snd ^ 2) := by
    dsimp only [y]; rw [hpf, hps]; field_simp [h2]; ring
  have hx0 : x ≠ 0 := fun h0 => v.sq_fst_ne_sq_snd (by linear_combination -hx2 + x * h0)
  have hi : (y / x) ^ 2 = -1 := by field_simp [hx0]; linear_combination hy2 + hx2
  obtain ⟨r, hr⟩ := v.isSquare_mul
  have hr0 : r ≠ 0 := by rintro rfl; exact v.mul_ne_zero' (by linear_combination hr)
  have hu_diff : u.fst ^ 2 - u.snd ^ 2 = 4 * v.fst * x := by
    dsimp only [x]; rw [hvf]; field_simp [h2]; ring
  have hp_diff : p.fst ^ 2 - p.snd ^ 2 = 4 * v.snd * y := by
    dsimp only [y]; rw [hpf]; field_simp [h2]; ring
  have hy_eq : y = (y / x) * x := (div_mul_cancel₀ y hx0).symm
  refine isSquare_xor_of_mul_eq_sq_mul_i hq (mul_ne_zero (mul_ne_zero h4 hr0) hx0) hi ?_
  calc (u.fst ^ 2 - u.snd ^ 2) * (p.fst ^ 2 - p.snd ^ 2)
      = 16 * (v.fst * v.snd) * x * y := by rw [hu_diff, hp_diff]; ring
    _ = 16 * (r * r) * x * ((y / x) * x) := by rw [hr, ← hy_eq]
    _ = (4 * r * x) ^ 2 * (y / x) := by ring

/-- Given `u → v → w` when `Fintype.card F % 8 = 5`, there exists `p` with `p → v.swap → w` such
that one and only one of `u` and `p` has parents. -/
theorem exists_two_step_swap_hasParent_xor (hq : Fintype.card F % 8 = 5) {u v w : AgmVertex F}
    (huv : (agmDigraph F).Adj u v) (hvw : (agmDigraph F).Adj v w) :
    ∃ p : AgmVertex F, (agmDigraph F).Adj p v.swap ∧ (agmDigraph F).Adj v.swap w ∧
      Xor (HasParent (agmDigraph F) u) (HasParent (agmDigraph F) p) := by
  have hv_par : HasParent (agmDigraph F) v := (hasParent_iff (agmDigraph F) v).mpr ⟨u, huv⟩
  obtain ⟨p, hp⟩ := (hasParent_iff (agmDigraph F) v.swap).mp ((hasParent_swap_iff hq v).mpr hv_par)
  exact ⟨p, hp, (agmDigraph_adj_swap_left v w).mpr hvw, hasParent_xor_of_adj_swap hq huv hp⟩

/-- Every vertex `v` in a directed cycle `C` when `Fintype.card F % 8 = 5` has `2` parents: one
belongs to `C`, and the other belongs to no directed cycle (and has no grandparents). -/
theorem card_parentsFinset_eq_two_and_mem_cycle_xor (hq : Fintype.card F % 8 = 5) {n : ℕ}
    (C : DirectedCycle (agmDigraph F) n) {v : AgmVertex F} (hv : v ∈ C) :
    (parentsFinset F v).card = 2 ∧
      ∃ p₁ p₂ : AgmVertex F, p₁ ≠ p₂ ∧ (parentsFinset F v : Set (AgmVertex F)) = {p₁, p₂} ∧
        p₁ ∈ C ∧ (∀ q : AgmVertex F, (agmDigraph F).Adj q p₂ → ¬HasParent (agmDigraph F) q) ∧
        ∀ (m : ℕ) (C' : DirectedCycle (agmDigraph F) m), p₂ ∉ C' := by
  have hodd := odd_card_of_mod_eight_eq_five hq
  obtain ⟨c₂, hc₂C, hc₂v⟩ := DirectedCycle.exists_mem_adj_left hv
  obtain ⟨c₁, hc₁C, hc₁c₂⟩ := DirectedCycle.exists_mem_adj_left hc₂C
  obtain ⟨c₀, -, hc₀c₁⟩ := DirectedCycle.exists_mem_adj_left hc₁C
  have hc₁_par : HasParent (agmDigraph F) c₁ := (hasParent_iff (agmDigraph F) c₁).mpr ⟨c₀, hc₀c₁⟩
  have hv_par : HasParent (agmDigraph F) v := (hasParent_iff (agmDigraph F) v).mpr ⟨c₂, hc₂v⟩
  have hp₂_no_grandparent :
      ∀ q : AgmVertex F, (agmDigraph F).Adj q c₂.swap → ¬HasParent (agmDigraph F) q := by
    intro q hq_adj
    rcases hasParent_xor_of_adj_swap hq hc₁c₂ hq_adj with ⟨_, hnq⟩ | ⟨_, hnc₁⟩
    · exact hnq
    · exact absurd hc₁_par hnc₁
  refine ⟨card_parentsFinset_eq_two hodd hv_par, c₂, c₂.swap, (AgmVertex.swap_ne_self c₂).symm,
    coe_parentsFinset_eq_pair_of_adj hodd hc₂v, hc₂C, hp₂_no_grandparent, fun m C' hmem => ?_⟩
  obtain ⟨q, hqC', hqc₂⟩ := DirectedCycle.exists_mem_adj_left hmem
  obtain ⟨r, -, hrq⟩ := DirectedCycle.exists_mem_adj_left hqC'
  exact hp₂_no_grandparent q hqc₂ ((hasParent_iff (agmDigraph F) q).mpr ⟨r, hrq⟩)

end CycleChildrenAndParents

/-! ### Complete connected-component structure for $q \equiv 5 \pmod{8}$ -/

section ComponentStructureField

variable {F : Type*} [Field F] {n : ℕ}

/-- The `i`-th cycle vertex $c_i$ of a rooted directed cycle `c`. -/
def cycleVert (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) : AgmVertex F := c.toFun i

/-- The `i`-th off-cycle parent $v_i = (b_{i-1}, a_{i-1})$ of $c_i$ and $u_i$. -/
def swapParent (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) : AgmVertex F :=
  (c.toFun (i - 1)).swap

@[simp, grind =] theorem cycleVert_def (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    cycleVert c i = c.toFun i := by rfl
theorem swapParent_def (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    swapParent c i = (c.toFun (i - 1)).swap := by rfl
theorem agmDigraph_adj_cycleVert_succ (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    (agmDigraph F).Adj (cycleVert c i) (cycleVert c (i + 1)) := c.adj_succ i

private theorem agmDigraph_adj_cycleVert_pred (c : RootedDirectedCycle (agmDigraph F) n)
    (i : ZMod n) : (agmDigraph F).Adj (cycleVert c (i - 1)) (cycleVert c i) := by
  simpa [sub_add_cancel] using agmDigraph_adj_cycleVert_succ c (i - 1)

theorem agmDigraph_adj_swapParent_cycleVert (c : RootedDirectedCycle (agmDigraph F) n)
    (i : ZMod n) : (agmDigraph F).Adj (swapParent c i) (cycleVert c i) :=
  (agmDigraph_adj_swap_left _ _).mpr (agmDigraph_adj_cycleVert_pred c i)

theorem hasChild_cycleVert (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    HasChild (agmDigraph F) (cycleVert c i) :=
  (hasChild_iff (agmDigraph F) _).mpr ⟨cycleVert c (i + 1), agmDigraph_adj_cycleVert_succ c i⟩
theorem hasParent_cycleVert (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    HasParent (agmDigraph F) (cycleVert c i) :=
  (hasParent_iff (agmDigraph F) _).mpr ⟨cycleVert c (i - 1), agmDigraph_adj_cycleVert_pred c i⟩
theorem hasChild_swapParent (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    HasChild (agmDigraph F) (swapParent c i) :=
  (hasChild_iff (agmDigraph F) _).mpr ⟨cycleVert c i, agmDigraph_adj_swapParent_cycleVert c i⟩

private theorem swapParent_injective (c : RootedDirectedCycle (agmDigraph F) n) :
    Function.Injective (swapParent c) := fun i j hij => by
  have hswap := congrArg AgmVertex.swap hij
  simp only [swapParent_def, AgmVertex.swap_swap] at hswap
  exact sub_left_inj.mp (c.injective hswap)

end ComponentStructureField

section ComponentStructure

variable {F : Type*} [Field F] [Fintype F] {n : ℕ}

/-- The `i`-th leaf child $u_i = (a_i, -b_i)$ attached to the cycle edge $c_{i-1} \to u_i$. -/
def cycleLeaf (hq : Fintype.card F % 8 = 5) (c : RootedDirectedCycle (agmDigraph F) n)
    (i : ZMod n) : AgmVertex F := negSnd hq (c.toFun i)

/-- The `i`-th off-cycle leaf child $x_i = (b_{i-1}, -a_{i-1})$ sharing parents with $v_i$. -/
def branchLeaf (hq : Fintype.card F % 8 = 5) (c : RootedDirectedCycle (agmDigraph F) n)
    (i : ZMod n) : AgmVertex F := negSnd hq (swapParent c i)

@[simp, grind =] theorem cycleLeaf_def (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    cycleLeaf hq c i = negSnd hq (c.toFun i) := by rfl
theorem branchLeaf_def (hq : Fintype.card F % 8 = 5) (c : RootedDirectedCycle (agmDigraph F) n)
    (i : ZMod n) : branchLeaf hq c i = negSnd hq (swapParent c i) := by rfl

private theorem hasParent_swapParent (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    HasParent (agmDigraph F) (swapParent c i) := by
  rw [swapParent_def, hasParent_swap_iff hq]; exact hasParent_cycleVert c (i - 1)

private theorem exists_sq_eq_swapParent (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    ∃ S : F, S ^ 2 = (swapParent c i).fst ^ 2 - (swapParent c i).snd ^ 2 := by
  obtain ⟨S, hS⟩ := (hasParent_agmDigraph_iff_isSquare (odd_card_of_mod_eight_eq_five hq)
    (swapParent c i)).mp (hasParent_swapParent hq c i)
  exact ⟨S, by linear_combination -hS⟩

private noncomputable def swapParentSqrt (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) : F :=
  (exists_sq_eq_swapParent hq c i).choose
private theorem swapParentSqrt_sq (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    (swapParentSqrt hq c i) ^ 2 = (swapParent c i).fst ^ 2 - (swapParent c i).snd ^ 2 :=
  (exists_sq_eq_swapParent hq c i).choose_spec

/-- The first root parent $w_i$ of $v_i = \mathrm{swapParent}\; c\; i$. -/
noncomputable def rootParentFirst (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) : AgmVertex F :=
  parentPlus (odd_card_of_mod_eight_eq_five hq) (swapParent c i)
    (swapParentSqrt hq c i) (swapParentSqrt_sq hq c i)

/-- The second root parent $w_{n+i} = w_i^{\mathrm{swap}}$ of `swapParent c i`. -/
noncomputable def rootParentSecond (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) : AgmVertex F :=
  parentMinus (odd_card_of_mod_eight_eq_five hq) (swapParent c i)
    (swapParentSqrt hq c i) (swapParentSqrt_sq hq c i)

@[simp] theorem swap_rootParentFirst (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    (rootParentFirst hq c i).swap = rootParentSecond hq c i := swap_parentPlus _ _ _ _
@[simp] theorem swap_rootParentSecond (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    (rootParentSecond hq c i).swap = rootParentFirst hq c i := swap_parentMinus _ _ _ _
theorem rootParentFirst_ne_rootParentSecond (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    rootParentFirst hq c i ≠ rootParentSecond hq c i := parentPlus_ne_parentMinus _ _ _ _

theorem agmDigraph_adj_cycleVert_cycleLeaf_succ (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    (agmDigraph F).Adj (cycleVert c i) (cycleLeaf hq c (i + 1)) :=
  (agmDigraph_adj_negSnd_right hq (c.toFun i) (c.toFun (i + 1))).mpr (c.adj_succ i)
theorem agmDigraph_adj_swapParent_cycleLeaf (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    (agmDigraph F).Adj (swapParent c i) (cycleLeaf hq c i) :=
  (agmDigraph_adj_negSnd_right hq (swapParent c i) (cycleVert c i)).mpr
    (agmDigraph_adj_swapParent_cycleVert c i)
theorem agmDigraph_adj_rootParentFirst_swapParent (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    (agmDigraph F).Adj (rootParentFirst hq c i) (swapParent c i) :=
  agmDigraph_adj_parentPlus _ _ _ _
theorem agmDigraph_adj_rootParentSecond_swapParent (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    (agmDigraph F).Adj (rootParentSecond hq c i) (swapParent c i) :=
  agmDigraph_adj_parentMinus _ _ _ _
theorem agmDigraph_adj_rootParentFirst_branchLeaf (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    (agmDigraph F).Adj (rootParentFirst hq c i) (branchLeaf hq c i) :=
  (agmDigraph_adj_negSnd_right hq _ _).mpr (agmDigraph_adj_rootParentFirst_swapParent hq c i)
theorem agmDigraph_adj_rootParentSecond_branchLeaf (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    (agmDigraph F).Adj (rootParentSecond hq c i) (branchLeaf hq c i) :=
  (agmDigraph_adj_negSnd_right hq _ _).mpr (agmDigraph_adj_rootParentSecond_swapParent hq c i)
theorem agmDigraph_adj_swapParent_left_iff (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) (p : AgmVertex F) :
    (agmDigraph F).Adj p (swapParent c i) ↔
      p = rootParentFirst hq c i ∨ p = rootParentSecond hq c i :=
  agmDigraph_adj_iff_eq_parentPlus_or_parentMinus _ _ _ _

theorem not_hasChild_cycleLeaf (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    ¬HasChild (agmDigraph F) (cycleLeaf hq c i) := by
  rcases hasChild_xor_negSnd hq (agmDigraph_adj_cycleVert_pred c i) with ⟨_, hnw⟩ | ⟨_, hnw⟩
  exacts [hnw, absurd (hasChild_cycleVert c i) hnw]
theorem not_hasChild_branchLeaf (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    ¬HasChild (agmDigraph F) (branchLeaf hq c i) := by
  rw [branchLeaf_def]
  rcases hasChild_xor_negSnd hq (agmDigraph_adj_rootParentFirst_swapParent hq c i) with
    ⟨_, hnw⟩ | ⟨_, hnw⟩
  exacts [hnw, absurd (hasChild_swapParent c i) hnw]

private theorem not_hasParent_of_adj_swapParent (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) {p : AgmVertex F}
    (hp : (agmDigraph F).Adj p (swapParent c i)) : ¬HasParent (agmDigraph F) p := by
  rcases hasParent_xor_of_adj_swap hq (agmDigraph_adj_cycleVert_pred c (i - 1)) hp with
    ⟨_, hnp⟩ | ⟨_, hnc⟩
  exacts [hnp, absurd (hasParent_cycleVert c (i - 1 - 1)) hnc]

theorem not_hasParent_rootParentFirst (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    ¬HasParent (agmDigraph F) (rootParentFirst hq c i) :=
  not_hasParent_of_adj_swapParent hq c i (agmDigraph_adj_rootParentFirst_swapParent hq c i)
theorem not_hasParent_rootParentSecond (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    ¬HasParent (agmDigraph F) (rootParentSecond hq c i) :=
  not_hasParent_of_adj_swapParent hq c i (agmDigraph_adj_rootParentSecond_swapParent hq c i)

private theorem cycleVert_ne_swapParent (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i j : ZMod n) :
    cycleVert c i ≠ swapParent c j := fun heq =>
  not_hasParent_of_adj_swapParent hq c j (heq ▸ agmDigraph_adj_cycleVert_pred c i)
    (hasParent_cycleVert c (i - 1))

theorem nextAgm5Mod8_swapParent (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n)
    (hp : HasChild (agmDigraph F) (swapParent c i)) :
    nextAgm5Mod8 hq (swapParent c i) hp = cycleVert c i :=
  (eq_nextAgm5Mod8_of_adj_of_hasChild hq hp (agmDigraph_adj_swapParent_cycleVert c i)
    (hasChild_cycleVert c i)).symm
theorem nextAgm5Mod8_rootParentFirst (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n)
    (hp : HasChild (agmDigraph F) (rootParentFirst hq c i)) :
    nextAgm5Mod8 hq (rootParentFirst hq c i) hp = swapParent c i :=
  (eq_nextAgm5Mod8_of_adj_of_hasChild hq hp (agmDigraph_adj_rootParentFirst_swapParent hq c i)
    (hasChild_swapParent c i)).symm
theorem nextAgm5Mod8_rootParentSecond (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n)
    (hp : HasChild (agmDigraph F) (rootParentSecond hq c i)) :
    nextAgm5Mod8 hq (rootParentSecond hq c i) hp = swapParent c i :=
  (eq_nextAgm5Mod8_of_adj_of_hasChild hq hp (agmDigraph_adj_rootParentSecond_swapParent hq c i)
    (hasChild_swapParent c i)).symm

private noncomputable def componentParamFun (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (p : Fin 6 × ZMod n) : AgmVertex F :=
  match p.1 with
  | ⟨0, _⟩ => cycleVert c p.2 | ⟨1, _⟩ => cycleLeaf hq c p.2 | ⟨2, _⟩ => swapParent c p.2
  | ⟨3, _⟩ => rootParentFirst hq c p.2 | ⟨4, _⟩ => rootParentSecond hq c p.2
  | ⟨5, _⟩ => branchLeaf hq c p.2

private theorem hasParent_componentParamFun_iff (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (t : Fin 6) (i : ZMod n) :
    HasParent (agmDigraph F) (componentParamFun hq c (t, i)) ↔ t ≠ 3 ∧ t ≠ 4 := by
  fin_cases t
  exacts [⟨fun _ => by decide, fun _ => hasParent_cycleVert c i⟩,
    ⟨fun _ => by decide, fun _ => (hasParent_negSnd_iff hq _).mpr (hasParent_cycleVert c i)⟩,
    ⟨fun _ => by decide, fun _ => hasParent_swapParent hq c i⟩,
    ⟨fun h => absurd h (not_hasParent_rootParentFirst hq c i), fun h => absurd rfl h.1⟩,
    ⟨fun h => absurd h (not_hasParent_rootParentSecond hq c i), fun h => absurd rfl h.2⟩,
    ⟨fun _ => by decide, fun _ => (hasParent_iff (agmDigraph F) _).mpr
      ⟨_, agmDigraph_adj_rootParentFirst_branchLeaf hq c i⟩⟩]

private theorem hasChild_componentParamFun_iff (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (t : Fin 6) (i : ZMod n) :
    HasChild (agmDigraph F) (componentParamFun hq c (t, i)) ↔ t ≠ 1 ∧ t ≠ 5 := by
  fin_cases t
  exacts [⟨fun _ => by decide, fun _ => hasChild_cycleVert c i⟩,
    ⟨fun h => absurd h (not_hasChild_cycleLeaf hq c i), fun h => absurd rfl h.1⟩,
    ⟨fun _ => by decide, fun _ => hasChild_swapParent c i⟩,
    ⟨fun _ => by decide, fun _ => (hasChild_iff (agmDigraph F) _).mpr
      ⟨_, agmDigraph_adj_rootParentFirst_swapParent hq c i⟩⟩,
    ⟨fun _ => by decide, fun _ => (hasChild_iff (agmDigraph F) _).mpr
      ⟨_, agmDigraph_adj_rootParentSecond_swapParent hq c i⟩⟩,
    ⟨fun h => absurd h (not_hasChild_branchLeaf hq c i), fun h => absurd rfl h.2⟩]

private theorem componentParamFun_injective (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) : Function.Injective (componentParamFun hq c) := by
  rintro ⟨t₁, i⟩ ⟨t₂, j⟩ heq
  suffices h : t₁ = t₂ ∧ i = j from Prod.ext h.1 h.2
  have hpar : (t₁ ≠ 3 ∧ t₁ ≠ 4) ↔ (t₂ ≠ 3 ∧ t₂ ≠ 4) := by
    rw [← hasParent_componentParamFun_iff hq c t₁ i, ← hasParent_componentParamFun_iff hq c t₂ j,
      heq]
  have hch : (t₁ ≠ 1 ∧ t₁ ≠ 5) ↔ (t₂ ≠ 1 ∧ t₂ ≠ 5) := by
    rw [← hasChild_componentParamFun_iff hq c t₁ i, ← hasChild_componentParamFun_iff hq c t₂ j,
      heq]
  have hroot_idx : ∀ {u v : AgmVertex F} {i' j' : ZMod n},
      (agmDigraph F).Adj u (swapParent c i') → (agmDigraph F).Adj v (swapParent c j') →
      u = v → i' = j' := fun {u v i' j'} hu hv huv => by
    subst huv
    have hu_ch : HasChild (agmDigraph F) u := (hasChild_iff (agmDigraph F) u).mpr ⟨_, hu⟩
    exact swapParent_injective c ((eq_nextAgm5Mod8_of_adj_of_hasChild hq hu_ch hu
      (hasChild_swapParent c i')).trans (eq_nextAgm5Mod8_of_adj_of_hasChild hq hu_ch hv
      (hasChild_swapParent c j')).symm)
  fin_cases t₁ <;> fin_cases t₂ <;> dsimp [componentParamFun] at heq <;>
    try (exfalso; simp at hpar hch; done)
  · exact ⟨rfl, c.injective heq⟩
  · exact absurd heq (cycleVert_ne_swapParent hq c i j)
  · exact ⟨rfl, c.injective (negSnd_injective hq heq)⟩
  · exact absurd (negSnd_injective hq heq) (cycleVert_ne_swapParent hq c i j)
  · exact absurd heq.symm (cycleVert_ne_swapParent hq c j i)
  · exact ⟨rfl, swapParent_injective c heq⟩
  · exact ⟨rfl, hroot_idx (agmDigraph_adj_rootParentFirst_swapParent hq c i)
      (agmDigraph_adj_rootParentFirst_swapParent hq c j) heq⟩
  · exfalso
    have hij := hroot_idx (agmDigraph_adj_rootParentFirst_swapParent hq c i)
      (agmDigraph_adj_rootParentSecond_swapParent hq c j) heq
    subst hij; exact rootParentFirst_ne_rootParentSecond hq c i heq
  · exfalso
    have hij := hroot_idx (agmDigraph_adj_rootParentSecond_swapParent hq c i)
      (agmDigraph_adj_rootParentFirst_swapParent hq c j) heq
    subst hij; exact rootParentFirst_ne_rootParentSecond hq c i heq.symm
  · exact ⟨rfl, hroot_idx (agmDigraph_adj_rootParentSecond_swapParent hq c i)
      (agmDigraph_adj_rootParentSecond_swapParent hq c j) heq⟩
  · exact absurd (negSnd_injective hq heq).symm (cycleVert_ne_swapParent hq c j i)
  · exact ⟨rfl, swapParent_injective c (negSnd_injective hq heq)⟩

/-- Explicit embedding of `Fin 6 × ZMod n` into `AgmVertex F` enumerating the `6 * n` distinct
vertices $(c_i, u_i, v_i, w_i, w_{n+i}, x_i)$ around `c` when `Fintype.card F % 8 = 5`. -/
noncomputable def componentParam (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) : Fin 6 × ZMod n ↪ AgmVertex F :=
  ⟨componentParamFun hq c, componentParamFun_injective hq c⟩

theorem componentParam_zero (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    componentParam hq c (0, i) = cycleVert c i := by rfl
theorem componentParam_one (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    componentParam hq c (1, i) = cycleLeaf hq c i := by rfl
theorem componentParam_two (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    componentParam hq c (2, i) = swapParent c i := by rfl
theorem componentParam_three (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    componentParam hq c (3, i) = rootParentFirst hq c i := by rfl
theorem componentParam_four (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    componentParam hq c (4, i) = rootParentSecond hq c i := by rfl
theorem componentParam_five (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    componentParam hq c (5, i) = branchLeaf hq c i := by rfl

/-- Exact predicate describing the `8 * n` directed edges inside the connected component
parameterized by `c` when `Fintype.card F % 8 = 5`. -/
def IsComponentEdge (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (p q : AgmVertex F) : Prop :=
  ∃ i : ZMod n,
    (p = cycleVert c i ∧ q = cycleVert c (i + 1)) ∨
    (p = cycleVert c i ∧ q = cycleLeaf hq c (i + 1)) ∨
    (p = swapParent c i ∧ q = cycleVert c i) ∨ (p = swapParent c i ∧ q = cycleLeaf hq c i) ∨
    (p = rootParentFirst hq c i ∧ q = swapParent c i) ∨
    (p = rootParentSecond hq c i ∧ q = swapParent c i) ∨
    (p = rootParentFirst hq c i ∧ q = branchLeaf hq c i) ∨
    (p = rootParentSecond hq c i ∧ q = branchLeaf hq c i)

theorem isComponentEdge_def (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (p q : AgmVertex F) :
    IsComponentEdge hq c p q = ∃ i : ZMod n,
      (p = cycleVert c i ∧ q = cycleVert c (i + 1)) ∨
      (p = cycleVert c i ∧ q = cycleLeaf hq c (i + 1)) ∨
      (p = swapParent c i ∧ q = cycleVert c i) ∨ (p = swapParent c i ∧ q = cycleLeaf hq c i) ∨
      (p = rootParentFirst hq c i ∧ q = swapParent c i) ∨
      (p = rootParentSecond hq c i ∧ q = swapParent c i) ∨
      (p = rootParentFirst hq c i ∧ q = branchLeaf hq c i) ∨
      (p = rootParentSecond hq c i ∧ q = branchLeaf hq c i) := by rfl

private theorem agmDigraph_adj_of_isComponentEdge (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) {p q : AgmVertex F}
    (h : IsComponentEdge hq c p q) : (agmDigraph F).Adj p q := by
  rcases h with ⟨i, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
  exacts [agmDigraph_adj_cycleVert_succ c i, agmDigraph_adj_cycleVert_cycleLeaf_succ hq c i,
    agmDigraph_adj_swapParent_cycleVert c i, agmDigraph_adj_swapParent_cycleLeaf hq c i,
    agmDigraph_adj_rootParentFirst_swapParent hq c i,
    agmDigraph_adj_rootParentSecond_swapParent hq c i,
    agmDigraph_adj_rootParentFirst_branchLeaf hq c i,
    agmDigraph_adj_rootParentSecond_branchLeaf hq c i]

private theorem isComponentEdge_and_mem_range_of_adj_left (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) {p q : AgmVertex F}
    (hp : p ∈ Set.range (componentParam hq c)) (hpq : (agmDigraph F).Adj p q) :
    IsComponentEdge hq c p q ∧ q ∈ Set.range (componentParam hq c) := by
  rcases hp with ⟨⟨t, i⟩, rfl⟩
  fin_cases t
  · rcases (agmDigraph_adj_iff_eq_or_eq_negSnd hq (agmDigraph_adj_cycleVert_succ c i) q).mp hpq
      with rfl | rfl
    exacts [⟨⟨i, Or.inl ⟨rfl, rfl⟩⟩, ⟨(0, i + 1), rfl⟩⟩,
      ⟨⟨i, Or.inr (Or.inl ⟨rfl, rfl⟩)⟩, ⟨(1, i + 1), rfl⟩⟩]
  · exact absurd ((hasChild_iff (agmDigraph F) _).mpr ⟨q, hpq⟩) (not_hasChild_cycleLeaf hq c i)
  · rcases (agmDigraph_adj_iff_eq_or_eq_negSnd hq (agmDigraph_adj_swapParent_cycleVert c i) q).mp
      hpq with rfl | rfl
    exacts [⟨⟨i, Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))⟩, ⟨(0, i), rfl⟩⟩,
      ⟨⟨i, Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))⟩, ⟨(1, i), rfl⟩⟩]
  · rcases (agmDigraph_adj_iff_eq_or_eq_negSnd hq
      (agmDigraph_adj_rootParentFirst_swapParent hq c i) q).mp hpq with rfl | rfl
    exacts [⟨⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))⟩, ⟨(2, i), rfl⟩⟩,
      ⟨⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))))))⟩,
        ⟨(5, i), rfl⟩⟩]
  · rcases (agmDigraph_adj_iff_eq_or_eq_negSnd hq
      (agmDigraph_adj_rootParentSecond_swapParent hq c i) q).mp hpq with rfl | rfl
    exacts [⟨⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))))⟩, ⟨(2, i), rfl⟩⟩,
      ⟨⟨i, Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩))))))⟩,
        ⟨(5, i), rfl⟩⟩]
  · exact absurd ((hasChild_iff (agmDigraph F) _).mpr ⟨q, hpq⟩) (not_hasChild_branchLeaf hq c i)

private theorem mem_range_of_adj_right (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) {p q : AgmVertex F}
    (hq_mem : q ∈ Set.range (componentParam hq c)) (hpq : (agmDigraph F).Adj p q) :
    p ∈ Set.range (componentParam hq c) := by
  have hodd := odd_card_of_mod_eight_eq_five hq
  rcases hq_mem with ⟨⟨t, i⟩, rfl⟩
  have hprev := agmDigraph_adj_cycleVert_pred c i
  fin_cases t
  · rcases (agmDigraph_adj_left_iff_eq_or_eq_swap hodd hprev p).mp hpq with rfl | rfl
    exacts [⟨(0, i - 1), rfl⟩, ⟨(2, i), rfl⟩]
  · rcases (agmDigraph_adj_left_iff_eq_or_eq_swap hodd hprev p).mp
      ((agmDigraph_adj_negSnd_right hq p (cycleVert c i)).mp hpq) with rfl | rfl
    exacts [⟨(0, i - 1), rfl⟩, ⟨(2, i), rfl⟩]
  · rcases (agmDigraph_adj_swapParent_left_iff hq c i p).mp hpq with rfl | rfl
    exacts [⟨(3, i), rfl⟩, ⟨(4, i), rfl⟩]
  · exact absurd ((hasParent_iff (agmDigraph F) _).mpr ⟨p, hpq⟩)
      (not_hasParent_rootParentFirst hq c i)
  · exact absurd ((hasParent_iff (agmDigraph F) _).mpr ⟨p, hpq⟩)
      (not_hasParent_rootParentSecond hq c i)
  · rcases (agmDigraph_adj_swapParent_left_iff hq c i p).mp
      ((agmDigraph_adj_negSnd_right hq p (swapParent c i)).mp hpq) with rfl | rfl
    exacts [⟨(3, i), rfl⟩, ⟨(4, i), rfl⟩]

private theorem reachable_cycleVert_zero (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) :
    (agmUnderlyingGraph F).Reachable (cycleVert c 0) (cycleVert c i) := by
  have hodd := odd_card_of_mod_eight_eq_five hq
  have : NeZero n := ⟨c.pos.ne'⟩
  obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective i
  induction k with
  | zero => rw [Nat.cast_zero]
  | succ k ih =>
    push_cast
    exact ih.trans (((agmUnderlyingGraph_adj_of_odd_card hodd _ _).mpr
      (Or.inl (agmDigraph_adj_cycleVert_succ c (k : ZMod n)))).reachable)

private theorem reachable_of_mem_range_componentParam (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) {z : AgmVertex F}
    (hz : z ∈ Set.range (componentParam hq c)) :
    (agmUnderlyingGraph F).Reachable (cycleVert c 0) z := by
  have hodd := odd_card_of_mod_eight_eq_five hq
  rcases hz with ⟨⟨t, i⟩, rfl⟩
  have hswap := (reachable_cycleVert_zero hq c i).trans (((agmUnderlyingGraph_adj_of_odd_card
    hodd _ _).mpr (Or.inr (agmDigraph_adj_swapParent_cycleVert c i))).reachable)
  have hrf := hswap.trans (((agmUnderlyingGraph_adj_of_odd_card hodd _ _).mpr
    (Or.inr (agmDigraph_adj_rootParentFirst_swapParent hq c i))).reachable)
  fin_cases t
  · exact reachable_cycleVert_zero hq c i
  · have hadj : (agmUnderlyingGraph F).Adj (cycleVert c (i - 1)) (cycleLeaf hq c i) :=
      (agmUnderlyingGraph_adj_of_odd_card hodd _ _).mpr (Or.inl (by
        simpa [sub_add_cancel] using agmDigraph_adj_cycleVert_cycleLeaf_succ hq c (i - 1)))
    exact (reachable_cycleVert_zero hq c (i - 1)).trans hadj.reachable
  · exact hswap
  · exact hrf
  · exact hswap.trans (((agmUnderlyingGraph_adj_of_odd_card hodd _ _).mpr
      (Or.inr (agmDigraph_adj_rootParentSecond_swapParent hq c i))).reachable)
  · exact hrf.trans (((agmUnderlyingGraph_adj_of_odd_card hodd _ _).mpr
      (Or.inl (agmDigraph_adj_rootParentFirst_branchLeaf hq c i))).reachable)

private theorem mem_range_componentParam_of_walk (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n) {u v : AgmVertex F}
    (p : (agmUnderlyingGraph F).Walk u v) (hu : u ∈ Set.range (componentParam hq c)) :
    v ∈ Set.range (componentParam hq c) := by
  have hodd := odd_card_of_mod_eight_eq_five hq
  induction p with
  | nil => exact hu
  | @cons x y z hxy rest ih =>
    exact ih ((agmUnderlyingGraph_adj_of_odd_card hodd x y).mp hxy |>.elim
      (fun hxy' => (isComponentEdge_and_mem_range_of_adj_left hq c hu hxy').2)
      (mem_range_of_adj_right hq c hu))

/-- When `Fintype.card F % 8 = 5`, the vertex set of the connected component `K` containing a
rooted directed cycle `c` of length `n` equals `Set.range (componentParam hq c)`. -/
theorem component_eq_range_componentParam (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n)
    {K : (agmUnderlyingGraph F).ConnectedComponent} (hcK : cycleVert c 0 ∈ K) :
    (K : Set (AgmVertex F)) = Set.range (componentParam hq c) := by
  ext z; refine ⟨fun hzK => ?_, fun hzR => ?_⟩
  · obtain ⟨walk⟩ := K.reachable_of_mem_supp hcK hzK
    exact mem_range_componentParam_of_walk hq c walk ⟨(0, 0), rfl⟩
  · have hK : (agmUnderlyingGraph F).connectedComponentMk (cycleVert c 0) = K := hcK
    change (agmUnderlyingGraph F).connectedComponentMk z = K
    exact hK ▸ SimpleGraph.ConnectedComponent.sound
      (reachable_of_mem_range_componentParam hq c hzR).symm

/-- Every connected component containing a directed cycle of length `n` when
`Fintype.card F % 8 = 5` has `6 * n` vertices. -/
theorem ncard_component_eq_six_mul (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n)
    {K : (agmUnderlyingGraph F).ConnectedComponent} (hcK : cycleVert c 0 ∈ K) :
    (K : Set (AgmVertex F)).ncard = 6 * n := by
  have : NeZero n := ⟨c.pos.ne'⟩
  rw [component_eq_range_componentParam hq c hcK,
    Set.ncard_range_of_injective (componentParam hq c).injective, Nat.card_prod, Nat.card_fin,
    Nat.card_zmod]

/-- Complete edge classification inside the connected component `K` containing `c`. -/
theorem agmDigraph_adj_mem_component_iff (hq : Fintype.card F % 8 = 5)
    (c : RootedDirectedCycle (agmDigraph F) n)
    {K : (agmUnderlyingGraph F).ConnectedComponent} (hcK : cycleVert c 0 ∈ K)
    {p q : AgmVertex F} (hpqK : p ∈ K ∨ q ∈ K) :
    (agmDigraph F).Adj p q ↔ IsComponentEdge hq c p q := by
  have hK := component_eq_range_componentParam hq c hcK
  refine ⟨fun hpq => ?_, agmDigraph_adj_of_isComponentEdge hq c⟩
  have hp_mem : p ∈ Set.range (componentParam hq c) :=
    hpqK.elim (fun hpK => hK ▸ hpK) (fun hqK => mem_range_of_adj_right hq c (hK ▸ hqK) hpq)
  exact (isComponentEdge_and_mem_range_of_adj_left hq c hp_mem hpq).1

private theorem mem_cycle_iff_exists_cycleVert (hq : Fintype.card F % 8 = 5) {m : ℕ}
    (c : RootedDirectedCycle (agmDigraph F) n)
    {K : (agmUnderlyingGraph F).ConnectedComponent} (hcK : cycleVert c 0 ∈ K)
    (C' : DirectedCycle (agmDigraph F) m) (hC'K : ∀ z ∈ C', z ∈ K)
    {z : AgmVertex F} (hz : z ∈ C') : ∃ i : ZMod n, z = cycleVert c i := by
  have hzR : z ∈ Set.range (componentParam hq c) :=
    component_eq_range_componentParam hq c hcK ▸ hC'K z hz
  obtain ⟨u, -, hzu⟩ := DirectedCycle.exists_mem_adj_right hz
  obtain ⟨p, hpC', hpz⟩ := DirectedCycle.exists_mem_adj_left hz
  obtain ⟨r, -, hrp⟩ := DirectedCycle.exists_mem_adj_left hpC'
  have hz_ch : HasChild (agmDigraph F) z := (hasChild_iff (agmDigraph F) z).mpr ⟨u, hzu⟩
  have hz_par : HasParent (agmDigraph F) z := (hasParent_iff (agmDigraph F) z).mpr ⟨p, hpz⟩
  have hp_par : HasParent (agmDigraph F) p := (hasParent_iff (agmDigraph F) p).mpr ⟨r, hrp⟩
  rcases hzR with ⟨⟨t, i⟩, rfl⟩
  fin_cases t
  exacts [⟨i, rfl⟩, absurd hz_ch (not_hasChild_cycleLeaf hq c i),
    absurd hp_par (not_hasParent_of_adj_swapParent hq c i hpz),
    absurd hz_par (not_hasParent_rootParentFirst hq c i),
    absurd hz_par (not_hasParent_rootParentSecond hq c i),
    absurd hz_ch (not_hasChild_branchLeaf hq c i)]

/-- Every nontrivial connected component `K` when `Fintype.card F % 8 = 5` contains a unique
directed cycle: any directed cycle `C'` in `K` has length `n` and equals `DirectedCycle.mk c`. -/
theorem unique_directedCycle_in_component (hq : Fintype.card F % 8 = 5) {m : ℕ}
    (c : RootedDirectedCycle (agmDigraph F) n)
    {K : (agmUnderlyingGraph F).ConnectedComponent} (hcK : cycleVert c 0 ∈ K)
    (C' : DirectedCycle (agmDigraph F) m) (hC'K : ∀ z ∈ C', z ∈ K) :
    m = n ∧ HEq C' (DirectedCycle.mk c) := by
  induction C' using DirectedCycle.ind with
  | h c' =>
    have hm0 : NeZero m := ⟨c'.pos.ne'⟩
    have hn0 : NeZero n := ⟨c.pos.ne'⟩
    obtain ⟨i₀, hi₀⟩ := mem_cycle_iff_exists_cycleVert hq c hcK (DirectedCycle.mk c') hC'K
      (DirectedCycle.mem_mk_iff.mpr ⟨0, rfl⟩)
    have hstep_eq : ∀ k : ℕ, c'.toFun (k : ZMod m) = (c.rotate i₀).toFun (k : ZMod n) := fun k => by
      induction k with
      | zero => simpa using hi₀
      | succ k ih =>
        push_cast
        have h1 := (nextAgm5Mod8_rootedCycle_toFun hq c' (k : ZMod m)
          ((hasChild_iff (agmDigraph F) _).mpr ⟨_, c'.adj_succ _⟩)).symm
        have h2 := (nextAgm5Mod8_rootedCycle_toFun hq (c.rotate i₀) (k : ZMod n)
          ((hasChild_iff (agmDigraph F) _).mpr ⟨_, (c.rotate i₀).adj_succ _⟩)).symm
        rw [h1, h2]; congr 1
    have hverts_eq : (DirectedCycle.mk c').verts = (DirectedCycle.mk c).verts := by
      ext z; simp only [DirectedCycle.mem_verts_iff, DirectedCycle.mem_mk_iff]
      refine ⟨fun ⟨j, hj⟩ => ?_, fun ⟨j, hj⟩ => ?_⟩
      · obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective j
        exact ⟨(k : ZMod n) + i₀, hj ▸ (hstep_eq k).symm⟩
      · obtain ⟨k, hk⟩ := ZMod.natCast_zmod_surjective (j - i₀)
        exact ⟨(k : ZMod m), by rw [hstep_eq k, RootedDirectedCycle.rotate_toFun, hk,
          sub_add_cancel, hj]⟩
    have hmn : m = n := by
      rw [← (DirectedCycle.mk c').ncard_verts, ← (DirectedCycle.mk c).ncard_verts, hverts_eq]
    subst hmn
    refine ⟨rfl, heq_of_eq ?_⟩
    have hc_eq : c' = c.rotate i₀ := RootedDirectedCycle.ext fun j => by
      obtain ⟨k, rfl⟩ := ZMod.natCast_zmod_surjective j; exact hstep_eq k
    rw [hc_eq, DirectedCycle.mk_rotate]

/-- Connected-component dichotomy for `agmDigraph F` when `Fintype.card F % 8 = 5`: every connected
component `K` is either an isolated vertex or a `6 * n`-vertex component (`2 < n`) parameterized by
`componentParam` around a unique `n`-cycle with exact edge relation `IsComponentEdge`. -/
theorem component_dichotomy_of_mod_eight_eq_five (hq : Fintype.card F % 8 = 5)
    (K : (agmUnderlyingGraph F).ConnectedComponent) :
    (∃ v : AgmVertex F, (K : Set (AgmVertex F)) = {v} ∧
        ¬HasParent (agmDigraph F) v ∧ ¬HasChild (agmDigraph F) v) ∨
      ∃ (n : ℕ) (c : RootedDirectedCycle (agmDigraph F) n),
        2 < n ∧ (K : Set (AgmVertex F)) = Set.range (componentParam hq c) ∧
        (K : Set (AgmVertex F)).ncard = 6 * n ∧
        (∀ p q : AgmVertex F, (p ∈ K ∨ q ∈ K) →
          ((agmDigraph F).Adj p q ↔ IsComponentEdge hq c p q)) ∧
        ∀ (m : ℕ) (C' : DirectedCycle (agmDigraph F) m),
          (∀ z ∈ C', z ∈ K) → m = n ∧ HEq C' (DirectedCycle.mk c) := by
  have hodd := odd_card_of_mod_eight_eq_five hq
  by_cases hE : ∃ u v : AgmVertex F, u ∈ K ∧ (agmDigraph F).Adj u v
  · right
    obtain ⟨u, v, huK, huv⟩ := hE
    obtain ⟨n, C, hCK⟩ := exists_directedCycle_in_component_of_adj hq huK huv
    let c : RootedDirectedCycle (agmDigraph F) n := C.out
    have hmk : DirectedCycle.mk c = C := Quotient.out_eq C
    have hc0K : cycleVert c 0 ∈ K := hCK (cycleVert c 0) (by rw [← hmk]; exact ⟨0, rfl⟩)
    exact ⟨n, c, C.two_lt_length hodd, component_eq_range_componentParam hq c hc0K,
      ncard_component_eq_six_mul hq c hc0K,
      fun p q hpqK => agmDigraph_adj_mem_component_iff hq c hc0K hpqK,
      fun m C' hC'K => unique_directedCycle_in_component hq c hc0K C' hC'K⟩
  · left
    obtain ⟨v₀, hv₀⟩ := K.nonempty_supp
    have hno_ch : ¬HasChild (agmDigraph F) v₀ := fun hch => by
      obtain ⟨w, hvw⟩ := (hasChild_iff (agmDigraph F) v₀).mp hch; exact hE ⟨v₀, w, hv₀, hvw⟩
    have hno_par : ¬HasParent (agmDigraph F) v₀ := fun hpar => by
      obtain ⟨u, huv⟩ := (hasParent_iff (agmDigraph F) v₀).mp hpar
      exact hE ⟨u, v₀, K.mem_supp_of_adj_mem_supp hv₀
        ((agmUnderlyingGraph_adj_of_odd_card hodd v₀ u).mpr (Or.inr huv)), huv⟩
    refine ⟨v₀, ?_, hno_par, hno_ch⟩
    ext z; simp only [SetLike.mem_coe, Set.mem_singleton_iff]
    refine ⟨fun hz => ?_, fun h => h ▸ hv₀⟩
    by_contra hne
    obtain ⟨w, hvw⟩ := (K.reachable_of_mem_supp hv₀ hz).nonempty_neighborSet_left (Ne.symm hne)
    rcases (agmUnderlyingGraph_adj_of_odd_card hodd v₀ w).mp hvw with hvw' | hwv'
    exacts [hno_ch ((hasChild_iff (agmDigraph F) v₀).mpr ⟨w, hvw'⟩),
      hno_par ((hasParent_iff (agmDigraph F) v₀).mpr ⟨w, hwv'⟩)]

end ComponentStructure

section AgmSequence

variable {F : Type*} [Field F] [Fintype F]

/-- Unit-pair characterization of `IsAgmVertexPair` via `quadCharHom F (a * b) = 1`. -/
theorem isAgmVertexPair_iff_units_quadCharHom (a b : Fˣ) :
    IsAgmVertexPair ((a : F), (b : F)) ↔
      (a : F) * b * ((a : F) ^ 2 - (b : F) ^ 2) ≠ 0 ∧ quadCharHom F (a * b) = 1 := by
  rw [isAgmVertexPair_iff, quadCharHom_eq_one_iff, Units.val_mul]
  have hfac : (a : F) ^ 2 - (b : F) ^ 2 = ((a : F) - b) * ((a : F) + b) := by ring
  refine ⟨fun ⟨_, _, hsq, hne, hneg⟩ => ⟨mul_ne_zero (mul_ne_zero a.ne_zero b.ne_zero)
    (hfac ▸ mul_ne_zero (sub_ne_zero.mpr hne) (add_eq_zero_iff_eq_neg.not.mpr hneg)), hsq⟩,
    fun ⟨hne0, hsq⟩ => ?_⟩
  have hdiff : ((a : F) - b) * ((a : F) + b) ≠ 0 := hfac ▸ right_ne_zero_of_mul hne0
  exact ⟨a.ne_zero, b.ne_zero, hsq, sub_ne_zero.mp (left_ne_zero_of_mul hdiff),
    add_eq_zero_iff_eq_neg.not.mp (right_ne_zero_of_mul hdiff)⟩

/-- Unit-pair AGM step characterization of `HasChild (agmDigraph F) p`. -/
theorem hasChild_iff_exists_units_agm_step (p : AgmVertex F) :
    HasChild (agmDigraph F) p ↔
      ∃ c d : Fˣ, (c : F) * d * ((c : F) ^ 2 - (d : F) ^ 2) ≠ 0 ∧
        (c : F) = (p.fst + p.snd) / 2 ∧ (d : F) ^ 2 = p.fst * p.snd ∧
        quadCharHom F (c * d) = 1 := by
  refine ⟨?_, ?_⟩
  · rintro ⟨q, hpq⟩
    rcases (agmDigraph_adj p q).mp hpq with ⟨hqf, hqs⟩
    let c : Fˣ := Units.mk0 q.fst q.fst_ne_zero
    let d : Fˣ := Units.mk0 q.snd q.snd_ne_zero
    obtain ⟨hne0, hchar⟩ := (isAgmVertexPair_iff_units_quadCharHom c d).mp q.2
    exact ⟨c, d, hne0, hqf, hqs, hchar⟩
  · rintro ⟨c, d, hne0, hc, hd, hchar⟩
    let q : AgmVertex F := ⟨((c : F), (d : F)), (isAgmVertexPair_iff_units_quadCharHom c d).mpr
      ⟨hne0, hchar⟩⟩
    exact (hasChild_iff (agmDigraph F) p).mpr ⟨q, (agmDigraph_adj p q).mpr ⟨hc, hd⟩⟩

/-- Inside the component of `c`, `HasChild` holds iff the vertex is in `cycleVert`, `swapParent`,
`rootParentFirst`, or `rootParentSecond`. -/
theorem hasChild_mem_component_iff (hq : Fintype.card F % 8 = 5) {n : ℕ}
    (c : RootedDirectedCycle (agmDigraph F) n) {z : AgmVertex F}
    (hz : z ∈ Set.range (componentParam hq c)) :
    HasChild (agmDigraph F) z ↔
      ∃ i : ZMod n, z = cycleVert c i ∨ z = swapParent c i ∨
        z = rootParentFirst hq c i ∨ z = rootParentSecond hq c i := by
  rcases hz with ⟨⟨t, i⟩, rfl⟩
  have hnot_eq : ∀ (a b : Fin 6) (j : ZMod n), a ≠ b →
      componentParam hq c (a, i) ≠ componentParam hq c (b, j) :=
    fun a b j hab heq => hab (congrArg Prod.fst ((componentParam hq c).injective heq))
  change HasChild (agmDigraph F) (componentParamFun hq c (t, i)) ↔ _
  rw [hasChild_componentParamFun_iff hq c t i]
  fin_cases t
  · exact ⟨fun _ => ⟨i, Or.inl rfl⟩, fun _ => by decide⟩
  · refine ⟨fun h => absurd rfl h.1, fun ⟨j, hj⟩ => ?_⟩
    rcases hj with h | h | h | h
    exacts [absurd h (hnot_eq 1 0 j (by decide)), absurd h (hnot_eq 1 2 j (by decide)),
      absurd h (hnot_eq 1 3 j (by decide)), absurd h (hnot_eq 1 4 j (by decide))]
  · exact ⟨fun _ => ⟨i, Or.inr (Or.inl rfl)⟩, fun _ => by decide⟩
  · exact ⟨fun _ => ⟨i, Or.inr (Or.inr (Or.inl rfl))⟩, fun _ => by decide⟩
  · exact ⟨fun _ => ⟨i, Or.inr (Or.inr (Or.inr rfl))⟩, fun _ => by decide⟩
  · refine ⟨fun h => absurd rfl h.2, fun ⟨j, hj⟩ => ?_⟩
    rcases hj with h | h | h | h
    exacts [absurd h (hnot_eq 5 0 j (by decide)), absurd h (hnot_eq 5 2 j (by decide)),
      absurd h (hnot_eq 5 3 j (by decide)), absurd h (hnot_eq 5 4 j (by decide))]

/-- The infinite arithmetic-geometric mean sequence $\mathrm{AGM}_F(p)$ over a finite field `F`
with `Fintype.card F % 8 = 5` starting at any `p` with `HasChild (agmDigraph F) p`. -/
noncomputable def agmSeq5Mod8 (hq : Fintype.card F % 8 = 5) (p : AgmVertex F)
    (hp : HasChild (agmDigraph F) p) (k : ℕ) : AgmVertex F :=
  ((agmStep5Mod8 hq)^[k] ⟨p, hp⟩).1

theorem agmSeq5Mod8_def (hq : Fintype.card F % 8 = 5) (p : AgmVertex F)
    (hp : HasChild (agmDigraph F) p) (k : ℕ) :
    agmSeq5Mod8 hq p hp k = ((agmStep5Mod8 hq)^[k] ⟨p, hp⟩).1 := by rfl
@[simp, grind =] theorem agmSeq5Mod8_zero (hq : Fintype.card F % 8 = 5) (p : AgmVertex F)
    (hp : HasChild (agmDigraph F) p) : agmSeq5Mod8 hq p hp 0 = p := by rfl
theorem hasChild_agmSeq5Mod8 (hq : Fintype.card F % 8 = 5) (p : AgmVertex F)
    (hp : HasChild (agmDigraph F) p) (k : ℕ) :
    HasChild (agmDigraph F) (agmSeq5Mod8 hq p hp k) := ((agmStep5Mod8 hq)^[k] ⟨p, hp⟩).2
theorem agmSeq5Mod8_succ (hq : Fintype.card F % 8 = 5) (p : AgmVertex F)
    (hp : HasChild (agmDigraph F) p) (k : ℕ) :
    agmSeq5Mod8 hq p hp (k + 1) =
      nextAgm5Mod8 hq (agmSeq5Mod8 hq p hp k) (hasChild_agmSeq5Mod8 hq p hp k) := by
  change ((agmStep5Mod8 hq)^[k + 1] ⟨p, hp⟩).1 = _; rw [Function.iterate_succ_apply']; rfl
theorem agmSeq5Mod8_succ_eq_shift (hq : Fintype.card F % 8 = 5) (p : AgmVertex F)
    (hp : HasChild (agmDigraph F) p) (k : ℕ) :
    agmSeq5Mod8 hq p hp (k + 1) =
      agmSeq5Mod8 hq (nextAgm5Mod8 hq p hp) (hasChild_nextAgm5Mod8 hq p hp) k := by
  change ((agmStep5Mod8 hq)^[k + 1] ⟨p, hp⟩).1 = _; rw [Function.iterate_succ_apply]; rfl

/-- Every consecutive pair in `agmSeq5Mod8 hq p hp` forms a directed edge in `agmDigraph F`. -/
theorem agmDigraph_adj_agmSeq5Mod8 (hq : Fintype.card F % 8 = 5) (p : AgmVertex F)
    (hp : HasChild (agmDigraph F) p) (k : ℕ) :
    (agmDigraph F).Adj (agmSeq5Mod8 hq p hp k) (agmSeq5Mod8 hq p hp (k + 1)) := by
  rw [agmSeq5Mod8_succ]; exact agmDigraph_adj_nextAgm5Mod8 hq _ _

/-- `agmSeq5Mod8 hq p hp` is the unique infinite directed walk in `agmDigraph F` starting at `p`. -/
theorem eq_agmSeq5Mod8_of_forall_adj (hq : Fintype.card F % 8 = 5) {p : AgmVertex F}
    (hp : HasChild (agmDigraph F) p) {s : ℕ → AgmVertex F} (hs0 : s 0 = p)
    (hs_adj : ∀ k : ℕ, (agmDigraph F).Adj (s k) (s (k + 1))) (k : ℕ) :
    s k = agmSeq5Mod8 hq p hp k := by
  induction k with
  | zero => exact hs0
  | succ k ih =>
    rw [agmSeq5Mod8_succ]
    exact eq_nextAgm5Mod8_of_adj_of_hasChild hq (hasChild_agmSeq5Mod8 hq p hp k) (ih ▸ hs_adj k)
      ((hasChild_iff (agmDigraph F) _).mpr ⟨s (k + 2), hs_adj (k + 1)⟩)

/-- Starting at `cycleVert c 0` ($c_1$), `agmSeq5Mod8` is purely periodic:
$(\overline{c_1, \dots, c_n})$. -/
theorem agmSeq5Mod8_cycleVert (hq : Fintype.card F % 8 = 5) {n : ℕ}
    (c : RootedDirectedCycle (agmDigraph F) n)
    (hp : HasChild (agmDigraph F) (cycleVert c 0)) (k : ℕ) :
    agmSeq5Mod8 hq (cycleVert c 0) hp k = cycleVert c (k : ZMod n) := by
  symm
  refine eq_agmSeq5Mod8_of_forall_adj hq hp (s := fun m => cycleVert c (m : ZMod n))
    (by simp) (fun m => ?_) k
  push_cast; exact agmDigraph_adj_cycleVert_succ c (m : ZMod n)

/-- Starting at `swapParent c 0` ($v_1$), `agmSeq5Mod8` is $(v_1, \overline{c_1, \dots, c_n})$. -/
theorem agmSeq5Mod8_swapParent (hq : Fintype.card F % 8 = 5) {n : ℕ}
    (c : RootedDirectedCycle (agmDigraph F) n)
    (hp : HasChild (agmDigraph F) (swapParent c 0)) :
    agmSeq5Mod8 hq (swapParent c 0) hp 0 = swapParent c 0 ∧
      ∀ k : ℕ, agmSeq5Mod8 hq (swapParent c 0) hp (k + 1) = cycleVert c (k : ZMod n) := by
  refine ⟨rfl, fun k => ?_⟩
  rw [agmSeq5Mod8_succ_eq_shift]
  have hnext := nextAgm5Mod8_swapParent hq c 0 hp
  have hcongr : agmSeq5Mod8 hq (nextAgm5Mod8 hq (swapParent c 0) hp)
      (hasChild_nextAgm5Mod8 hq (swapParent c 0) hp) k =
      agmSeq5Mod8 hq (cycleVert c 0) (hasChild_cycleVert c 0) k := by congr 1
  rw [hcongr, agmSeq5Mod8_cycleVert]

private theorem agmSeq5Mod8_of_adj_swapParent_zero (hq : Fintype.card F % 8 = 5) {n : ℕ}
    (c : RootedDirectedCycle (agmDigraph F) n) {w : AgmVertex F}
    (hw_adj : (agmDigraph F).Adj w (swapParent c 0)) (hp : HasChild (agmDigraph F) w) :
    agmSeq5Mod8 hq w hp 0 = w ∧ agmSeq5Mod8 hq w hp 1 = swapParent c 0 ∧
      ∀ k : ℕ, agmSeq5Mod8 hq w hp (k + 2) = cycleVert c (k : ZMod n) := by
  have h1 : nextAgm5Mod8 hq w hp = swapParent c 0 :=
    (eq_nextAgm5Mod8_of_adj_of_hasChild hq hp hw_adj (hasChild_swapParent c 0)).symm
  refine ⟨rfl, by rw [agmSeq5Mod8_succ]; exact h1, fun k => ?_⟩
  change agmSeq5Mod8 hq w hp ((k + 1) + 1) = _; rw [agmSeq5Mod8_succ_eq_shift]
  have hcongr : agmSeq5Mod8 hq (nextAgm5Mod8 hq w hp) (hasChild_nextAgm5Mod8 hq w hp) (k + 1) =
      agmSeq5Mod8 hq (swapParent c 0) (hasChild_swapParent c 0) (k + 1) := by congr 1
  rw [hcongr, (agmSeq5Mod8_swapParent hq c (hasChild_swapParent c 0)).2 k]

/-- Starting at `rootParentFirst hq c 0` ($w_1$), `agmSeq5Mod8` equals
$(w_1, v_1, \overline{c_1, \dots, c_n})$. -/
theorem agmSeq5Mod8_rootParentFirst (hq : Fintype.card F % 8 = 5) {n : ℕ}
    (c : RootedDirectedCycle (agmDigraph F) n)
    (hp : HasChild (agmDigraph F) (rootParentFirst hq c 0)) :
    agmSeq5Mod8 hq (rootParentFirst hq c 0) hp 0 = rootParentFirst hq c 0 ∧
      agmSeq5Mod8 hq (rootParentFirst hq c 0) hp 1 = swapParent c 0 ∧
      ∀ k : ℕ, agmSeq5Mod8 hq (rootParentFirst hq c 0) hp (k + 2) = cycleVert c (k : ZMod n) :=
  agmSeq5Mod8_of_adj_swapParent_zero hq c (agmDigraph_adj_rootParentFirst_swapParent hq c 0) hp

/-- Starting at `rootParentSecond hq c 0` ($w_{n+1}$), `agmSeq5Mod8` equals
$(w_{n+1}, v_1, \overline{c_1, \dots, c_n})$. -/
theorem agmSeq5Mod8_rootParentSecond (hq : Fintype.card F % 8 = 5) {n : ℕ}
    (c : RootedDirectedCycle (agmDigraph F) n)
    (hp : HasChild (agmDigraph F) (rootParentSecond hq c 0)) :
    agmSeq5Mod8 hq (rootParentSecond hq c 0) hp 0 = rootParentSecond hq c 0 ∧
      agmSeq5Mod8 hq (rootParentSecond hq c 0) hp 1 = swapParent c 0 ∧
      ∀ k : ℕ, agmSeq5Mod8 hq (rootParentSecond hq c 0) hp (k + 2) = cycleVert c (k : ZMod n) :=
  agmSeq5Mod8_of_adj_swapParent_zero hq c (agmDigraph_adj_rootParentSecond_swapParent hq c 0) hp

private theorem rootParent_rotate (hq : Fintype.card F % 8 = 5) {n : ℕ}
    (c : RootedDirectedCycle (agmDigraph F) n) (i : ZMod n) {w : AgmVertex F}
    (hw : w = rootParentFirst hq c i ∨ w = rootParentSecond hq c i) :
    w = rootParentFirst hq (c.rotate i) 0 ∨ w = rootParentSecond hq (c.rotate i) 0 := by
  have hswap_eq : swapParent (c.rotate i) 0 = swapParent c i := by
    simp [swapParent_def, sub_eq_add_neg, add_comm]
  have hadj : (agmDigraph F).Adj w (swapParent (c.rotate i) 0) :=
    hswap_eq.symm ▸ hw.elim (fun h => h ▸ agmDigraph_adj_rootParentFirst_swapParent hq c i)
      (fun h => h ▸ agmDigraph_adj_rootParentSecond_swapParent hq c i)
  exact (agmDigraph_adj_swapParent_left_iff hq (c.rotate i) 0 w).mp hadj

/-- Every AGM vertex `p` satisfying `HasChild (agmDigraph F) p` when `Fintype.card F % 8 = 5`
belongs to a nontrivial component containing a rooted cycle `c` of length `n > 2` (rotated so the
entry point is `0`) for which `agmSeq5Mod8 hq p hp` realizes one of the three periodic forms
$(\overline{c_1, \dots, c_n})$, $(v_1, \overline{c_1, \dots, c_n})$, or
$(w_1, v_1, \overline{c_1, \dots, c_n})$. -/
theorem exists_rootedCycle_agmSeq5Mod8_cases (hq : Fintype.card F % 8 = 5) (p : AgmVertex F)
    (hp : HasChild (agmDigraph F) p) :
    ∃ (n : ℕ) (c : RootedDirectedCycle (agmDigraph F) n),
      2 < n ∧ cycleVert c 0 ∈ (agmUnderlyingGraph F).connectedComponentMk p ∧
      ((p = cycleVert c 0 ∧ ∀ k : ℕ, agmSeq5Mod8 hq p hp k = cycleVert c (k : ZMod n)) ∨
       (p = swapParent c 0 ∧ agmSeq5Mod8 hq p hp 0 = p ∧
         ∀ k : ℕ, agmSeq5Mod8 hq p hp (k + 1) = cycleVert c (k : ZMod n)) ∨
       ((p = rootParentFirst hq c 0 ∨ p = rootParentSecond hq c 0) ∧
         agmSeq5Mod8 hq p hp 0 = p ∧ agmSeq5Mod8 hq p hp 1 = swapParent c 0 ∧
         ∀ k : ℕ, agmSeq5Mod8 hq p hp (k + 2) = cycleVert c (k : ZMod n))) := by
  let K := (agmUnderlyingGraph F).connectedComponentMk p
  have hpK : p ∈ K := SimpleGraph.ConnectedComponent.connectedComponentMk_mem
  obtain ⟨q, hpq⟩ := (hasChild_iff (agmDigraph F) p).mp hp
  obtain ⟨n, C, hCK⟩ := exists_directedCycle_in_component_of_adj hq hpK hpq
  let c₀ : RootedDirectedCycle (agmDigraph F) n := C.out
  have hmk : DirectedCycle.mk c₀ = C := Quotient.out_eq C
  have hc₀K : cycleVert c₀ 0 ∈ K := hCK (cycleVert c₀ 0) (by rw [← hmk]; exact ⟨0, rfl⟩)
  obtain ⟨i, hp_cases⟩ := (hasChild_mem_component_iff hq c₀
    (component_eq_range_componentParam hq c₀ hc₀K ▸ hpK)).mp hp
  let c := c₀.rotate i
  have hcK : cycleVert c 0 ∈ K :=
    hCK (cycleVert c 0) (by rw [← hmk]; exact ⟨i, by simp [c, cycleVert_def]⟩)
  refine ⟨n, c, C.two_lt_length (odd_card_of_mod_eight_eq_five hq), hcK, ?_⟩
  rcases hp_cases with hcyc | hswap | hw₀
  · left
    have hp_eq : p = cycleVert c 0 := by simpa [c, cycleVert_def] using hcyc
    exact ⟨hp_eq, fun k => by subst hp_eq; exact agmSeq5Mod8_cycleVert hq c hp k⟩
  · right; left
    have hp_eq : p = swapParent c 0 := by
      simpa [c, swapParent_def, sub_eq_add_neg, add_comm] using hswap
    exact ⟨hp_eq, rfl, fun k => by subst hp_eq; exact (agmSeq5Mod8_swapParent hq c hp).2 k⟩
  · right; right
    have hw := rootParent_rotate hq c₀ i hw₀
    exact ⟨hw, agmSeq5Mod8_of_adj_swapParent_zero hq c
      ((agmDigraph_adj_swapParent_left_iff hq c 0 p).mpr hw) hp⟩

end AgmSequence

end Papers.arxiv_2501_00577
