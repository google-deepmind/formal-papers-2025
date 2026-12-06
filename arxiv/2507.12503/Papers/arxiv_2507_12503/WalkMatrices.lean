module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Keishi Sando, Hideitsu Hino, "Complex
   non-backtracking matrix for directed graphs", arXiv:2507.12503 (v1),
   https://arxiv.org/abs/2507.12503, DOI: https://doi.org/10.1093/comnet/cnaf012. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2507_12503.Matrices
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting

/-!
# Modular Walk-Count Matrices $P_{(k, r)}$, $r_k$, $Q_{(k, r)}$ and Cycle Counts $n_{(k, r)}$

Vertex-indexed modular non-backtracking mixed-walk count matrices $P_{(k, r)}$, rotation-weighted
walk matrices $r_k$, rooted tailless non-backtracking cycle counts $n_{(k, r)}$, and dart-indexed
prepended walk-count matrices $Q_{(k, r)}$ together with their length-`0` and length-`1` base
identities under standard Lean axioms.

## Main declarations

- **Length-indexed walk finsets**: `walkFinsetOfLength`, `mem_walkFinsetOfLength`.
- **Vertex walk-count matrices $P_{(k, r)}$ and $r_k$**:
  `nbtWalkCountMatrix`, `nbtWalkCountMatrix_zero_zero`, `nbtWalkCountMatrix_zero_of_ne_zero`,
  `isLoopless_nbtWalkCountMatrix_one`, `isLoopless_nbtWalkCountMatrix_one_zero`,
  `isLoopless_nbtWalkCountMatrix_one_one`, `isLoopless_nbtWalkCountMatrix_one_sub_one`,
  `isLoopless_nbtWalkCountMatrix_one_of_ne`, `weightedNBTWalkMatrix`.
- **Tailless cycle counts $n_{(k, r)}$ and dart walk-count matrices $Q_{(k, r)}$**:
  `taillessNBTCycleCount`, `taillessNBTCycleCount_eq_zero_of_lt_three`,
  `prependedNBTWalkCountMatrix`, `prependedNBTWalkCountMatrix_zero_zero`,
  `prependedNBTWalkCountMatrix_zero_of_ne_zero`, `prependedNBTWalkCountMatrix_one`,
  `prependedNBTWalkCountMatrix_one_zero`, `prependedNBTWalkCountMatrix_one_one`,
  `prependedNBTWalkCountMatrix_one_sub_one`, `prependedNBTWalkCountMatrix_one_of_ne`.

## Source correspondence

- Keishi Sando and Hideitsu Hino, *Complex non-backtracking matrix for directed graphs*,
  `arXiv:2507.12503v1`, `main.tex`
  (Section 2.1, lines 245–257 and 279–283).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_12503

open Finset Function
open scoped Matrix

/-! ### 1. Finite Walk Sets of Prescribed Length -/

section WalkFinset
variable {V : Type*} [Fintype V]

/-- Finite set of walks of exact length `k` from `u` to `v` in `H : SimpleGraph V`. -/
noncomputable def walkFinsetOfLength (H : SimpleGraph V) (k : ℕ) (u v : V) :
    Finset (H.Walk u v) := by
  classical exact H.finsetWalkLength k u v

@[simp, grind =] theorem mem_walkFinsetOfLength {H : SimpleGraph V} {k : ℕ} {u v : V}
    {W : H.Walk u v} : W ∈ walkFinsetOfLength H k u v ↔ W.length = k := by
  classical exact H.mem_finsetWalkLength_iff

lemma walkFinsetOfLength_def [DecidableEq V] (H : SimpleGraph V) [H.LocallyFinite] (k : ℕ)
    (u v : V) : walkFinsetOfLength H k u v = H.finsetWalkLength k u v := by
  ext W; rw [mem_walkFinsetOfLength, H.mem_finsetWalkLength_iff]

@[simp] theorem walkFinsetOfLength_zero_self (H : SimpleGraph V) (u : V) :
    walkFinsetOfLength H 0 u u = {.nil} := by
  ext W; simp [SimpleGraph.Walk.length_eq_zero_iff]

/-- Empty walk finset of length `0` between distinct vertices `u ≠ v`. -/
theorem walkFinsetOfLength_zero_of_ne (H : SimpleGraph V) {u v : V} (h : u ≠ v) :
    walkFinsetOfLength H 0 u v = ∅ := by
  ext W; simp only [mem_walkFinsetOfLength, notMem_empty, iff_false]
  exact fun hl ↦ h (W.eq_of_length_eq_zero hl)

/-- Singleton walk finset of length `1` along an edge `h : H.Adj u v`. -/
theorem walkFinsetOfLength_one_of_adj (H : SimpleGraph V) {u v : V} (h : H.Adj u v) :
    walkFinsetOfLength H 1 u v = {h.toWalk} := by
  ext W; simp only [mem_walkFinsetOfLength, mem_singleton]
  exact ⟨fun hl ↦ SimpleGraph.Walk.eq_of_length_le_one hl.le (by simp),
    fun hW ↦ by subst hW; simp⟩

/-- Empty walk finset of length `1` between non-adjacent vertices `¬ H.Adj u v`. -/
theorem walkFinsetOfLength_one_of_not_adj (H : SimpleGraph V) {u v : V} (h : ¬ H.Adj u v) :
    walkFinsetOfLength H 1 u v = ∅ := by
  ext W; simp only [mem_walkFinsetOfLength, notMem_empty, iff_false]
  exact fun hl ↦ h (W.adj_of_length_eq_one hl)

end WalkFinset

/-! ### 2. Walk-Count Matrices $P_{(k, r)}$, $r_k$, $Q_{(k, r)}$ and Cycle Counts $n_{(k, r)}$ -/

section WalkAndCycleCounts
variable {V : Type*} [Fintype V]

private lemma ite_matrix_apply {I : Type*} (P : Prop) [Decidable P] (M : Matrix I I ℤ) (x y : I) :
    (if P then M else 0) x y = if P then M x y else 0 := by split_ifs <;> rfl

private lemma zmod_one_ne_zero_of_two_le {R : ℕ} (hR : 2 ≤ R) : (1 : ZMod R) ≠ 0 := by
  have : NeZero R := ⟨by omega⟩; intro h
  have hle := Nat.le_of_dvd Nat.one_pos ((ZMod.natCast_eq_zero_iff 1 R).mp (by simpa)); omega

private lemma zmod_one_ne_neg_one_of_three_le {R : ℕ} (hR : 3 ≤ R) : (1 : ZMod R) ≠ -1 := by
  have : NeZero R := ⟨by omega⟩; intro h
  have h2 : ((2 : ℕ) : ZMod R) = 0 := by
    calc ((2 : ℕ) : ZMod R) = 1 + 1 := by norm_num
    _ = -1 + 1 := by rw [← h]
    _ = 0 := neg_add_cancel 1
  have hle := Nat.le_of_dvd (by omega) ((ZMod.natCast_eq_zero_iff 2 R).mp h2); omega

private lemma zmod_sub_one_eq_neg_one {R : ℕ} (hR : 1 ≤ R) : ((R - 1 : ℕ) : ZMod R) = -1 := by
  apply eq_neg_of_add_eq_zero_left
  have hc : ((R - 1 + 1 : ℕ) : ZMod R) = (R : ZMod R) := congrArg Nat.cast (Nat.sub_add_cancel hR)
  simpa using hc

/-- Matrix $P_{(k, r)} \in \mathbb{Z}^{V \times V}$ counting non-backtracking mixed walks of
length `k` and modular rotation `r` in `G`. -/
noncomputable def nbtWalkCountMatrix (G : Digraph V) (R : ℕ) (k : ℕ) (r : ZMod R) :
    Matrix V V ℤ := by
  classical exact Matrix.of fun u v ↦
    (#((walkFinsetOfLength G.toSimpleGraphInclusive k u v).filter
      fun W ↦ W.IsReduced ∧ walkRotation G R W = r) : ℤ)

lemma nbtWalkCountMatrix_def (G : Digraph V) (R k : ℕ) (r : ZMod R) :
    nbtWalkCountMatrix G R k r = Matrix.of fun u v ↦
      ({W : G.toSimpleGraphInclusive.Walk u v |
        W.length = k ∧ W.IsReduced ∧ walkRotation G R W = r}.ncard : ℤ) := by
  classical ext u v; simp only [nbtWalkCountMatrix, Matrix.of_apply]
  congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext W; simp

/-- Entry formula for `nbtWalkCountMatrix G R k r`. -/
theorem nbtWalkCountMatrix_apply (G : Digraph V) (R k : ℕ) (r : ZMod R) (u v : V)
    [DecidablePred fun W : G.toSimpleGraphInclusive.Walk u v ↦
      W.IsReduced ∧ walkRotation G R W = r] :
    nbtWalkCountMatrix G R k r u v =
      (#((walkFinsetOfLength G.toSimpleGraphInclusive k u v).filter
        fun W ↦ W.IsReduced ∧ walkRotation G R W = r) : ℤ) := by
  classical simp only [nbtWalkCountMatrix, Matrix.of_apply]; congr 2; ext W; simp

@[simp] theorem nbtWalkCountMatrix_zero_zero [DecidableEq V] (G : Digraph V) (R : ℕ) :
    nbtWalkCountMatrix G R 0 0 = 1 := by
  classical ext u v; rw [nbtWalkCountMatrix_apply, Matrix.one_apply]
  by_cases h : u = v; · subst h; simp [Finset.filter_singleton]
  simp [walkFinsetOfLength_zero_of_ne _ h, h]

/-- Zero length-`0` walk count $P_{(0, r)} = 0$ for nonzero modular rotation `r ≠ 0`. -/
theorem nbtWalkCountMatrix_zero_of_ne_zero (G : Digraph V) (R : ℕ) {r : ZMod R} (hr : r ≠ 0) :
    nbtWalkCountMatrix G R 0 r = 0 := by
  classical ext u v; rw [nbtWalkCountMatrix_apply, Matrix.zero_apply]
  by_cases h : u = v; · subst h; simp [Finset.filter_singleton, hr.symm]
  simp [walkFinsetOfLength_zero_of_ne _ h]

/-- Universal length-`1` decomposition of $P_{(1, r)}$ on a loopless digraph. -/
theorem isLoopless_nbtWalkCountMatrix_one {G : Digraph V} (hG : G.IsLoopless) (R : ℕ)
    (r : ZMod R) [DecidableEq (ZMod R)] :
    nbtWalkCountMatrix G R 1 r =
      (if (0 : ZMod R) = r then biAdjMatrix G ℤ else 0) +
        (if (1 : ZMod R) = r then strictOutAdjMatrix G ℤ else 0) +
        (if (-1 : ZMod R) = r then strictInAdjMatrix G ℤ else 0) := by
  classical
  ext u v; rw [nbtWalkCountMatrix_apply]
  simp only [Matrix.add_apply, ite_matrix_apply, biAdjMatrix_apply, strictOutAdjMatrix_apply,
    strictInAdjMatrix_apply]
  by_cases hadj : G.toSimpleGraphInclusive.Adj u v
  · rw [walkFinsetOfLength_one_of_adj _ hadj, Finset.filter_singleton]
    have hred : hadj.toWalk.IsReduced := SimpleGraph.Walk.isReduced_cons_nil hadj
    simp only [hred, SimpleGraph.Adj.toWalk, walkRotation_cons, walkRotation_nil, add_zero,
      true_and, apply_ite Finset.card, Finset.card_singleton, Finset.card_empty, Nat.cast_ite,
      Nat.cast_one, Nat.cast_zero]
    rcases (isLoopless_toSimpleGraphInclusive_adj_iff hG u v).mp hadj with hout | hin | hbi
    · simp [hout, hout.not_biAdj, hout.not_strictInAdj]
    · simp [hin, hin.not_biAdj, hin.not_strictOutAdj]
    · simp [hbi, hbi.not_strictOutAdj, hbi.not_strictInAdj]
  · rw [walkFinsetOfLength_one_of_not_adj _ hadj]
    have hno : ¬ StrictOutAdj G u v := fun h ↦ hadj h.toSimpleGraphInclusive_adj
    have hni : ¬ StrictInAdj G u v := fun h ↦ hadj h.toSimpleGraphInclusive_adj
    have hnb : ¬ BiAdj G u v := fun h ↦ hadj (h.toSimpleGraphInclusive_adj hG)
    simp [hno, hni, hnb]

/-- Specialization $P_{(1, 0)} = \overleftrightarrow{A}$ when `2 ≤ R`. -/
theorem isLoopless_nbtWalkCountMatrix_one_zero {G : Digraph V} (hG : G.IsLoopless) {R : ℕ}
    (hR : 2 ≤ R) : nbtWalkCountMatrix G R 1 0 = biAdjMatrix G ℤ := by
  classical have h10 := zmod_one_ne_zero_of_two_le hR
  rw [isLoopless_nbtWalkCountMatrix_one hG R 0]; simp [h10, neg_ne_zero.mpr h10]

/-- Specialization $P_{(1, 1)} = \overrightarrow{A}$ when `3 ≤ R`. -/
theorem isLoopless_nbtWalkCountMatrix_one_one {G : Digraph V} (hG : G.IsLoopless) {R : ℕ}
    (hR : 3 ≤ R) : nbtWalkCountMatrix G R 1 1 = strictOutAdjMatrix G ℤ := by
  classical rw [isLoopless_nbtWalkCountMatrix_one hG R 1]
  simp [(zmod_one_ne_zero_of_two_le (R := R) (by omega)).symm,
    (zmod_one_ne_neg_one_of_three_le hR).symm]

/-- Specialization $P_{(1, R - 1)} = \overleftarrow{A}$ when `3 ≤ R`. -/
theorem isLoopless_nbtWalkCountMatrix_one_sub_one {G : Digraph V} (hG : G.IsLoopless) {R : ℕ}
    (hR : 3 ≤ R) : nbtWalkCountMatrix G R 1 (R - 1 : ℕ) = strictInAdjMatrix G ℤ := by
  classical rw [zmod_sub_one_eq_neg_one (by omega), isLoopless_nbtWalkCountMatrix_one hG R (-1)]
  simp [(neg_ne_zero.mpr (zmod_one_ne_zero_of_two_le (R := R) (by omega))).symm,
    zmod_one_ne_neg_one_of_three_le hR]

/-- Vanishing $P_{(1, r)} = 0$ for `r ∉ {0, 1, -1}` in `ZMod R`. -/
theorem isLoopless_nbtWalkCountMatrix_one_of_ne {G : Digraph V} (hG : G.IsLoopless) (R : ℕ)
    {r : ZMod R} (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hrm1 : r ≠ -1) :
    nbtWalkCountMatrix G R 1 r = 0 := by
  classical
  rw [isLoopless_nbtWalkCountMatrix_one hG R r]
  simp [hr0.symm, hr1.symm, hrm1.symm]

/-- Rotation-weighted non-backtracking walk matrix $r_k = \sum_{r=0}^{R-1} \alpha^r P_{(k, r)}
\in \mathbb{C}^{V \times V}$ (`[NeZero R]`). -/
noncomputable def weightedNBTWalkMatrix (G : Digraph V) (R : ℕ) [NeZero R] (α : ℂ) (k : ℕ) :
    Matrix V V ℂ :=
  ∑ r : ZMod R, α ^ r.val • (nbtWalkCountMatrix G R k r).map (Int.castRingHom ℂ)

lemma weightedNBTWalkMatrix_def (G : Digraph V) (R : ℕ) [NeZero R] (α : ℂ) (k : ℕ) :
    weightedNBTWalkMatrix G R α k =
      ∑ r : ZMod R, α ^ r.val • (nbtWalkCountMatrix G R k r).map (Int.castRingHom ℂ) := by rfl

@[simp] theorem weightedNBTWalkMatrix_apply (G : Digraph V) (R : ℕ) [NeZero R] (α : ℂ) (k : ℕ)
    (u v : V) :
    weightedNBTWalkMatrix G R α k u v =
      ∑ r : ZMod R, α ^ r.val * (nbtWalkCountMatrix G R k r u v : ℂ) := by
  simp [weightedNBTWalkMatrix_def, Matrix.sum_apply]

/-- Count $n_{(k, r)}$ of rooted tailless non-backtracking mixed closed walks of length `k` and
modular rotation `r` in `G`. -/
noncomputable def taillessNBTCycleCount (G : Digraph V) (R : ℕ) (k : ℕ) (r : ZMod R) : ℕ := by
  classical exact ∑ u : V,
    #((walkFinsetOfLength G.toSimpleGraphInclusive k u u).filter
      fun C ↦ IsTaillessNBT C ∧ walkRotation G R C = r)

lemma taillessNBTCycleCount_def (G : Digraph V) (R k : ℕ) (r : ZMod R) :
    taillessNBTCycleCount G R k r = ∑ u : V,
      {C : G.toSimpleGraphInclusive.Walk u u |
        C.length = k ∧ IsTaillessNBT C ∧ walkRotation G R C = r}.ncard := by
  classical unfold taillessNBTCycleCount; refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Set.ncard_coe_finset]; congr 1; ext C; simp

/-- Tailless non-backtracking cycles in a simple graph have length at least `3`, so $n_{(k, r)} = 0$
for `k < 3`. -/
theorem taillessNBTCycleCount_eq_zero_of_lt_three (G : Digraph V) (R : ℕ) {k : ℕ} (hk : k < 3)
    (r : ZMod R) : taillessNBTCycleCount G R k r = 0 := by
  rw [taillessNBTCycleCount_def]; refine Finset.sum_eq_zero fun u _ ↦ ?_
  have hemp : {C : G.toSimpleGraphInclusive.Walk u u |
      C.length = k ∧ IsTaillessNBT C ∧ walkRotation G R C = r} = ∅ := by
    ext C; refine ⟨fun ⟨hl, hC, _⟩ ↦ ?_, by simp⟩; have h3 := hC.three_le_length; omega
  rw [hemp, Set.ncard_empty]

@[simp] theorem taillessNBTCycleCount_zero (G : Digraph V) (R : ℕ) (r : ZMod R) :
    taillessNBTCycleCount G R 0 r = 0 :=
  taillessNBTCycleCount_eq_zero_of_lt_three G R (by omega) r

@[simp] theorem taillessNBTCycleCount_one (G : Digraph V) (R : ℕ) (r : ZMod R) :
    taillessNBTCycleCount G R 1 r = 0 :=
  taillessNBTCycleCount_eq_zero_of_lt_three G R (by omega) r

@[simp] theorem taillessNBTCycleCount_two (G : Digraph V) (R : ℕ) (r : ZMod R) :
    taillessNBTCycleCount G R 2 r = 0 :=
  taillessNBTCycleCount_eq_zero_of_lt_three G R (by omega) r

/-- Dart-indexed matrix $Q_{(k, r)}$ counting non-backtracking mixed walks of length `k` and
modular rotation `r` ending with `f` to which `e` can be prepended without backtracking. -/
noncomputable def prependedNBTWalkCountMatrix (G : Digraph V) (R : ℕ) (k : ℕ) (r : ZMod R) :
    Matrix G.toSimpleGraphInclusive.Dart G.toSimpleGraphInclusive.Dart ℤ := by
  classical exact if k = 0 then if r = 0 then 1 else 0
    else Matrix.of fun e f ↦
      (#((walkFinsetOfLength G.toSimpleGraphInclusive k e.snd f.snd).filter
        fun W ↦ W.IsReduced ∧ walkRotation G R W = r ∧
          W.darts.getLast? = some f ∧ (SimpleGraph.Walk.cons e.adj W).IsReduced) : ℤ)

lemma prependedNBTWalkCountMatrix_def (G : Digraph V) (R k : ℕ) (r : ZMod R) [DecidableEq V]
    [DecidableEq (ZMod R)] :
    prependedNBTWalkCountMatrix G R k r = if k = 0 then if r = 0 then 1 else 0
      else Matrix.of fun e f ↦
        ({W : G.toSimpleGraphInclusive.Walk e.snd f.snd |
          W.length = k ∧ W.IsReduced ∧ walkRotation G R W = r ∧ W.darts.getLast? = some f ∧
            (SimpleGraph.Walk.cons e.adj W).IsReduced}.ncard : ℤ) := by
  classical by_cases hk : k = 0
  · subst hk; ext
    by_cases hr : r = 0 <;> simp [prependedNBTWalkCountMatrix, hr, Matrix.one_apply]
  · ext; simp only [prependedNBTWalkCountMatrix, hk, ↓reduceIte, Matrix.of_apply]
    congr 1; rw [← Set.ncard_coe_finset]; congr 1; ext W; simp

@[simp] theorem prependedNBTWalkCountMatrix_zero_zero [DecidableEq V] (G : Digraph V) (R : ℕ) :
    prependedNBTWalkCountMatrix G R 0 0 = 1 := by
  ext; classical simp [prependedNBTWalkCountMatrix, Matrix.one_apply]

/-- Zero length-`0` dart walk count $Q_{(0, r)} = 0$ for nonzero modular rotation `r ≠ 0`. -/
theorem prependedNBTWalkCountMatrix_zero_of_ne_zero (G : Digraph V) (R : ℕ) {r : ZMod R}
    (hr : r ≠ 0) : prependedNBTWalkCountMatrix G R 0 r = 0 := by
  ext; classical simp [prependedNBTWalkCountMatrix, hr]

/-- Entry formula for $Q_{(k, r)}$ when `k ≠ 0`. -/
theorem prependedNBTWalkCountMatrix_apply_of_ne_zero (G : Digraph V) (R : ℕ) {k : ℕ} (hk : k ≠ 0)
    (r : ZMod R) (e f : G.toSimpleGraphInclusive.Dart)
    [DecidablePred fun W : G.toSimpleGraphInclusive.Walk e.snd f.snd ↦
      W.IsReduced ∧ walkRotation G R W = r ∧ W.darts.getLast? = some f ∧
        (SimpleGraph.Walk.cons e.adj W).IsReduced] :
    prependedNBTWalkCountMatrix G R k r e f =
      (#((walkFinsetOfLength G.toSimpleGraphInclusive k e.snd f.snd).filter
        fun W ↦ W.IsReduced ∧ walkRotation G R W = r ∧
          W.darts.getLast? = some f ∧ (SimpleGraph.Walk.cons e.adj W).IsReduced) : ℤ) := by
  classical simp only [prependedNBTWalkCountMatrix, hk, ↓reduceIte, Matrix.of_apply]
  congr 2; ext W; simp

/-- Universal length-`1` decomposition of $Q_{(1, r)}$. -/
theorem prependedNBTWalkCountMatrix_one (G : Digraph V) (R : ℕ) (r : ZMod R)
    [DecidableEq (ZMod R)] :
    prependedNBTWalkCountMatrix G R 1 r =
      (if (0 : ZMod R) = r then biNonBacktrackingMatrix G ℤ else 0) +
        (if (1 : ZMod R) = r then strictOutNonBacktrackingMatrix G ℤ else 0) +
        (if (-1 : ZMod R) = r then strictInNonBacktrackingMatrix G ℤ else 0) := by
  classical
  ext e f; rw [prependedNBTWalkCountMatrix_apply_of_ne_zero G R one_ne_zero r e f]
  have hrhs : ((if (0 : ZMod R) = r then biNonBacktrackingMatrix G ℤ else 0) +
      (if (1 : ZMod R) = r then strictOutNonBacktrackingMatrix G ℤ else 0) +
      (if (-1 : ZMod R) = r then strictInNonBacktrackingMatrix G ℤ else 0)) e f =
      if (dartRotation G f : ZMod R) = r then
        nonBacktrackingMatrix G.toSimpleGraphInclusive ℤ e f else 0 := by
    simp only [Matrix.add_apply, ite_matrix_apply, biNonBacktrackingMatrix_apply,
      strictOutNonBacktrackingMatrix_apply, strictInNonBacktrackingMatrix_apply, dartRotation_def]
    rcases dart_trichotomy G f with hout | hin | hbi
    · simp [hout, hout.not_biAdj, hout.not_strictInAdj]
    · simp [hin, hin.not_biAdj, hin.not_strictOutAdj]
    · simp [hbi, hbi.not_strictOutAdj, hbi.not_strictInAdj]
  rw [hrhs, nonBacktrackingMatrix_apply]
  by_cases hsnd : e.snd = f.fst
  · have hadj : G.toSimpleGraphInclusive.Adj e.snd f.snd := hsnd ▸ f.adj
    rw [walkFinsetOfLength_one_of_adj _ hadj, Finset.filter_singleton]
    have hd_eq : (⟨(e.snd, f.snd), hadj⟩ : G.toSimpleGraphInclusive.Dart) = f := by
      ext <;> simp [hsnd]
    have hred : hadj.toWalk.IsReduced := SimpleGraph.Walk.isReduced_cons_nil hadj
    have hlast : hadj.toWalk.darts.getLast? = some f := by simp [hd_eq]
    have hcons : (SimpleGraph.Walk.cons e.adj hadj.toWalk).IsReduced ↔ e.symm ≠ f := by
      rw [isReduced_cons_iff, SimpleGraph.Adj.darts_toWalk, List.head?_singleton]
      have he_eq : (⟨(e.fst, e.snd), e.adj⟩ : G.toSimpleGraphInclusive.Dart) = e := rfl
      simp [hred, hd_eq, he_eq]
    have hrot : walkRotation G R hadj.toWalk = (dartRotation G f : ZMod R) := by
      simp [dartRotation_def, hsnd]
    simp only [hred, hlast, hcons, hrot, hsnd, true_and]
    by_cases hr_eq : (dartRotation G f : ZMod R) = r <;> by_cases hsymm : e.symm ≠ f <;>
      simp [hr_eq, hsymm]
  · simp only [hsnd, false_and, ↓reduceIte, ite_self]
    by_cases hadj : G.toSimpleGraphInclusive.Adj e.snd f.snd
    · rw [walkFinsetOfLength_one_of_adj _ hadj, Finset.filter_singleton]
      have hne_f : (⟨(e.snd, f.snd), hadj⟩ : G.toSimpleGraphInclusive.Dart) ≠ f :=
        fun h ↦ hsnd (congrArg (fun d : _ ↦ d.fst) h)
      simp [hne_f]
    · rw [walkFinsetOfLength_one_of_not_adj _ hadj]; simp

/-- Specialization $Q_{(1, 0)} = \overleftrightarrow{B}$ when `2 ≤ R`. -/
theorem prependedNBTWalkCountMatrix_one_zero (G : Digraph V) {R : ℕ} (hR : 2 ≤ R) :
    prependedNBTWalkCountMatrix G R 1 0 = biNonBacktrackingMatrix G ℤ := by
  classical have h10 := zmod_one_ne_zero_of_two_le hR
  rw [prependedNBTWalkCountMatrix_one G R 0]; simp [h10, neg_ne_zero.mpr h10]

/-- Specialization $Q_{(1, 1)} = \overrightarrow{B}$ when `3 ≤ R`. -/
theorem prependedNBTWalkCountMatrix_one_one (G : Digraph V) {R : ℕ} (hR : 3 ≤ R) :
    prependedNBTWalkCountMatrix G R 1 1 = strictOutNonBacktrackingMatrix G ℤ := by
  classical rw [prependedNBTWalkCountMatrix_one G R 1]
  simp [(zmod_one_ne_zero_of_two_le (R := R) (by omega)).symm,
    (zmod_one_ne_neg_one_of_three_le hR).symm]

/-- Specialization $Q_{(1, R - 1)} = \overleftarrow{B}$ when `3 ≤ R`. -/
theorem prependedNBTWalkCountMatrix_one_sub_one (G : Digraph V) {R : ℕ} (hR : 3 ≤ R) :
    prependedNBTWalkCountMatrix G R 1 (R - 1 : ℕ) = strictInNonBacktrackingMatrix G ℤ := by
  classical rw [zmod_sub_one_eq_neg_one (by omega), prependedNBTWalkCountMatrix_one G R (-1)]
  simp [(neg_ne_zero.mpr (zmod_one_ne_zero_of_two_le (R := R) (by omega))).symm,
    zmod_one_ne_neg_one_of_three_le hR]

/-- Vanishing $Q_{(1, r)} = 0$ for `r ∉ {0, 1, -1}` in `ZMod R`. -/
theorem prependedNBTWalkCountMatrix_one_of_ne (G : Digraph V) (R : ℕ) {r : ZMod R}
    (hr0 : r ≠ 0) (hr1 : r ≠ 1) (hrm1 : r ≠ -1) :
    prependedNBTWalkCountMatrix G R 1 r = 0 := by
  classical
  rw [prependedNBTWalkCountMatrix_one G R r]
  simp [hr0.symm, hr1.symm, hrm1.symm]

end WalkAndCycleCounts

end Papers.arxiv_2507_12503
