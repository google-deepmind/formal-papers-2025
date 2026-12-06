module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Raulet, Dmitriy Morozov, Aydin
   Buluc, Katherine Yelick, "Distributed-Memory Parallel Algorithms for Fixed-Radius Near
   Neighbor Graph Construction", arXiv:2510.14147, https://arxiv.org/abs/2510.14147. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Int.Basic
public import Mathlib.Topology.MetricSpace.Defs
public import Papers.arxiv_2510_14147.Defs

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Order.GroupWithZero.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.List.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Papers.arxiv_2510_14147.VertexSplit

/-!
# Abstract Leveled Cover Trees, Level-Pruned Queries, and Existence

Formalization of the leveled cover tree structure (`main.tex:187-198`) with (i) nesting,
(ii) covering, and (iii) relaxed sibling separation (Izbicki & Shelton 2015), top-down
level-pruned range queries (`main.tex:232-234`), and unconditional construction of a leveled
cover tree on any nonempty finite metric space via Algorithm 1 (`VertexSplit.lean`), under
standard Lean axioms.

## Main definitions

- `CoverTree`: leveled cover tree on a finite point set `points ⊆ X`.
- `CoverTree.IsDescendant`: descendant reachability across tree levels.
- `CoverTree.levelCandidates`, `CoverTree.levelQuery`: top-down level-by-level range search.

## Main results

- `CoverTree.dist_le_of_isDescendant`, `CoverTree.dist_lt_two_zpow_succ_of_isDescendant`:
  geometric-series bound `d(p, q) ≤ 2^(k+1) - 2^(k'+1) < 2^(k+1)`.
- `CoverTree.levelQuery_two_zpow_succ_eq_ballIn`: exact soundness and completeness under the
  repaired level threshold `2^(k+1) + ε`.
- `counterexample_prose_coverTree_query_threshold`: concrete valid `CoverTree ℝ` on `{0, 2, 3}`
  showing that the prose threshold `2^k + ε` at `main.tex:233` can prune the root and miss exact
  `ε`-neighbors.
- `exists_coverTree`: every nonempty finite metric space admits a valid `CoverTree`.
-/

public section

namespace Papers.arxiv_2510_14147

section AbstractCoverTree

/-- A cover tree `T` on a finite point set `points ⊆ X` (`main.tex:187-198`) with levels from
`minLevel` (leaves) up to `maxLevel` (unique root), obeying (i) nesting, (ii) covering, and
(iii) the relaxed sibling-separation invariant of Izbicki & Shelton (2015). -/
structure CoverTree (X : Type*) [MetricSpace X] where
  /-- The underlying finite set of points `S`. -/
  points : Finset X
  /-- Lowest (leaf) level of the tree. -/
  minLevel : ℤ
  /-- Highest (root) level of the tree. -/
  maxLevel : ℤ
  /-- The leaf level does not exceed the root level. -/
  min_le_max : minLevel ≤ maxLevel
  /-- The point associated with the unique root vertex at `maxLevel`. -/
  rootPt : X
  /-- Set of points appearing as vertices at level `k`. -/
  levelVerts : ℤ → Finset X
  /-- Children `ch(p^k)` of vertex `p^k` on level `k - 1`. -/
  children : X → ℤ → Finset X
  /-- The top level contains only the root vertex. -/
  levelVerts_max : levelVerts maxLevel = {rootPt}
  /-- The lowest level contains one leaf per point in `points`. -/
  levelVerts_min : levelVerts minLevel = points
  /-- Every tree vertex is associated with a point in `points`. -/
  levelVerts_subset : ∀ k, levelVerts k ⊆ points
  /-- Children of a level-`k` vertex lie in level `k - 1`. -/
  children_subset_pred : ∀ k, minLevel < k → k ≤ maxLevel →
    ∀ p ∈ levelVerts k, children p k ⊆ levelVerts (k - 1)
  /-- Every non-root vertex at level `k - 1` has a parent at level `k`. -/
  parent_exists : ∀ k, minLevel < k → k ≤ maxLevel →
    ∀ q ∈ levelVerts (k - 1), ∃ p ∈ levelVerts k, q ∈ children p k
  /-- Every non-root vertex at level `k - 1` has a unique parent at level `k`. -/
  parent_unique : ∀ k, minLevel < k → k ≤ maxLevel →
    ∀ p₁ ∈ levelVerts k, ∀ p₂ ∈ levelVerts k, ∀ q,
      q ∈ children p₁ k → q ∈ children p₂ k → p₁ = p₂
  /-- Invariant (i) Nesting (`main.tex:194`): every non-leaf vertex `p^k` has nested child
  `p^(k-1)`. -/
  nesting : ∀ k, minLevel < k → k ≤ maxLevel → ∀ p ∈ levelVerts k, p ∈ children p k
  /-- Invariant (ii) Covering (`main.tex:195`): `ch(p^k) ⊆ B(p, 2^k)`. -/
  covering : ∀ k, minLevel < k → k ≤ maxLevel →
    ∀ p ∈ levelVerts k, ∀ q ∈ children p k, dist p q ≤ (2 : ℝ) ^ k
  /-- Invariant (iii) Separating (`main.tex:196`): distinct siblings in `ch(p^k)` (at level
  `k - 1`) satisfy `d(q₁, q₂) ≥ 2^(k-1)`. -/
  separating : ∀ k, minLevel < k → k ≤ maxLevel →
    ∀ p ∈ levelVerts k, ∀ q₁ ∈ children p k, ∀ q₂ ∈ children p k,
      q₁ ≠ q₂ → (2 : ℝ) ^ (k - 1) ≤ dist q₁ q₂

variable {X : Type*} [MetricSpace X]

/-- Descendant relation in a `CoverTree`: `(q, k')` is reachable from `(p, k)` by following
parent-to-child links down the levels. -/
inductive CoverTree.IsDescendant (T : CoverTree X) : X → ℤ → X → ℤ → Prop
  | refl (p : X) (k : ℤ) (hp : p ∈ T.levelVerts k)
      (hk1 : T.minLevel ≤ k) (hk2 : k ≤ T.maxLevel) :
      CoverTree.IsDescendant T p k p k
  | step {p r q : X} {k k' : ℤ}
      (hp : p ∈ T.levelVerts k) (hk1 : T.minLevel < k) (hk2 : k ≤ T.maxLevel)
      (hr : r ∈ T.children p k) (hdesc : CoverTree.IsDescendant T r (k - 1) q k') :
      CoverTree.IsDescendant T p k q k'

/-- Geometric-series descendant distance bound: any descendant `(q, k')` of `(p, k)` in a cover
tree satisfies `d(p, q) ≤ 2^(k+1) - 2^(k'+1)`. -/
theorem CoverTree.dist_le_of_isDescendant (T : CoverTree X) {p q : X} {k k' : ℤ}
    (h : T.IsDescendant p k q k') :
    dist p q ≤ (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (k' + 1) := by
  induction h with
  | refl p k _ _ _ =>
    simp [dist_self]
  | @step p r q k k' hp hk1 hk2 hr _ ih =>
    have hstep : dist p r ≤ (2 : ℝ) ^ k := T.covering k hk1 hk2 p hp r hr
    have hpow : (2 : ℝ) ^ (k + 1) = (2 : ℝ) ^ k + (2 : ℝ) ^ k := by
      rw [zpow_add_one₀ (by norm_num : (2 : ℝ) ≠ 0)]
      ring
    have hkm : k - 1 + 1 = k := by omega
    rw [hkm] at ih
    calc
      dist p q ≤ dist p r + dist r q := dist_triangle p r q
      _ ≤ (2 : ℝ) ^ k + ((2 : ℝ) ^ k - (2 : ℝ) ^ (k' + 1)) := add_le_add hstep ih
      _ = (2 : ℝ) ^ (k + 1) - (2 : ℝ) ^ (k' + 1) := by linarith

/-- Strict descendant distance bound: `d(p, q) < 2^(k+1)` for every descendant `(q, k')` of
`(p, k)`. -/
theorem CoverTree.dist_lt_two_zpow_succ_of_isDescendant (T : CoverTree X) {p q : X} {k k' : ℤ}
    (h : T.IsDescendant p k q k') :
    dist p q < (2 : ℝ) ^ (k + 1) := by
  have hle := T.dist_le_of_isDescendant h
  have hpos : (0 : ℝ) < (2 : ℝ) ^ (k' + 1) := zpow_pos (by norm_num) _
  linarith

/-- Level-by-level top-down candidate collection after `d` steps below `T.maxLevel`, retaining at
each level `k` vertices within distance `threshold k` of `q` (`main.tex:233`). -/
noncomputable def CoverTree.levelCandidates (T : CoverTree X) (q : X) (threshold : ℤ → ℝ) :
    ℕ → Finset X
  | 0 => by
    classical exact (T.levelVerts T.maxLevel).filter fun p ↦ dist q p ≤ threshold T.maxLevel
  | d + 1 => by
    classical
    let k : ℤ := T.maxLevel - (d : ℤ)
    let prev := T.levelCandidates q threshold d
    exact (prev.biUnion fun p ↦ T.children p k).filter fun r ↦ dist q r ≤ threshold (k - 1)

/-- Top-down level-pruned cover-tree range query using level threshold `threshold : ℤ → ℝ`
(`main.tex:233`). -/
noncomputable def CoverTree.levelQuery (T : CoverTree X) (q : X) (ε : ℝ)
    (threshold : ℤ → ℝ) : Finset X := by
  classical
  exact (T.levelCandidates q threshold (T.maxLevel - T.minLevel).toNat).filter
    fun x ↦ dist q x ≤ ε

private lemma CoverTree.levelCandidates_subset_levelVerts (T : CoverTree X) (q : X)
    (threshold : ℤ → ℝ) :
    ∀ d : ℕ, (d : ℤ) ≤ T.maxLevel - T.minLevel →
      T.levelCandidates q threshold d ⊆ T.levelVerts (T.maxLevel - (d : ℤ))
  | 0, _ => by
    classical
    intro p hp
    simp only [levelCandidates, Nat.cast_zero, sub_zero, Finset.mem_filter] at hp ⊢
    exact hp.1
  | d + 1, hd => by
    classical
    intro r hr
    simp only [levelCandidates, Finset.mem_filter, Finset.mem_biUnion] at hr
    obtain ⟨⟨p, hpPrev, hrChild⟩, _⟩ := hr
    have hd' : (d : ℤ) ≤ T.maxLevel - T.minLevel := by omega
    have hpVert : p ∈ T.levelVerts (T.maxLevel - (d : ℤ)) :=
      T.levelCandidates_subset_levelVerts q threshold d hd' hpPrev
    have hk1 : T.minLevel < T.maxLevel - (d : ℤ) := by omega
    have hk2 : T.maxLevel - (d : ℤ) ≤ T.maxLevel := by omega
    have hsub := T.children_subset_pred (T.maxLevel - (d : ℤ)) hk1 hk2 p hpVert hrChild
    have heq : T.maxLevel - ((d + 1 : ℕ) : ℤ) = T.maxLevel - (d : ℤ) - 1 := by omega
    rwa [heq]

private lemma CoverTree.mem_levelCandidates_of_isDescendant (T : CoverTree X)
    {q x : X} {ε : ℝ} (hx : x ∈ ballIn T.points q ε) :
    ∀ d : ℕ, (d : ℤ) ≤ T.maxLevel - T.minLevel →
      ∀ p ∈ T.levelVerts (T.maxLevel - (d : ℤ)),
        T.IsDescendant p (T.maxLevel - (d : ℤ)) x T.minLevel →
        p ∈ T.levelCandidates q (fun k ↦ (2 : ℝ) ^ (k + 1) + ε) d
  | 0, _, p, hpVert, hdesc => by
    classical
    simp only [Nat.cast_zero, sub_zero] at hpVert hdesc
    simp only [levelCandidates, Finset.mem_filter]
    refine ⟨hpVert, ?_⟩
    have hdx : dist q x ≤ ε := (mem_ballIn_iff.mp hx).2
    have hdp : dist p x ≤ (2 : ℝ) ^ (T.maxLevel + 1) :=
      (T.dist_lt_two_zpow_succ_of_isDescendant hdesc).le
    calc
      dist q p ≤ dist q x + dist x p := dist_triangle q x p
      _ = dist q x + dist p x := by rw [dist_comm x p]
      _ ≤ ε + (2 : ℝ) ^ (T.maxLevel + 1) := add_le_add hdx hdp
      _ = (2 : ℝ) ^ (T.maxLevel + 1) + ε := add_comm _ _
  | d + 1, hd, r, hrVert, hdesc => by
    classical
    have hk1 : T.minLevel < T.maxLevel - (d : ℤ) := by omega
    have hk2 : T.maxLevel - (d : ℤ) ≤ T.maxLevel := by omega
    have hpred : T.maxLevel - (d : ℤ) - 1 = T.maxLevel - ((d + 1 : ℕ) : ℤ) := by omega
    obtain ⟨p, hpVert, hrChild⟩ := T.parent_exists (T.maxLevel - (d : ℤ)) hk1 hk2 r
      (by rwa [hpred])
    have hpDesc : T.IsDescendant p (T.maxLevel - (d : ℤ)) x T.minLevel :=
      CoverTree.IsDescendant.step hpVert hk1 hk2 hrChild (by rwa [hpred])
    have hpMem : p ∈ T.levelCandidates q (fun k ↦ (2 : ℝ) ^ (k + 1) + ε) d :=
      T.mem_levelCandidates_of_isDescendant hx d (by omega) p hpVert hpDesc
    simp only [levelCandidates, Finset.mem_filter, Finset.mem_biUnion]
    refine ⟨⟨p, hpMem, hrChild⟩, ?_⟩
    have hdx : dist q x ≤ ε := (mem_ballIn_iff.mp hx).2
    have hdr : dist r x ≤ (2 : ℝ) ^ (T.maxLevel - (d : ℤ) - 1 + 1) := by
      have := (T.dist_lt_two_zpow_succ_of_isDescendant hdesc).le
      rwa [← hpred] at this
    calc
      dist q r ≤ dist q x + dist x r := dist_triangle q x r
      _ = dist q x + dist r x := by rw [dist_comm x r]
      _ ≤ ε + (2 : ℝ) ^ (T.maxLevel - (d : ℤ) - 1 + 1) := add_le_add hdx hdr
      _ = (2 : ℝ) ^ (T.maxLevel - (d : ℤ) - 1 + 1) + ε := add_comm _ _

/-- Soundness and completeness of top-down cover-tree range queries under the repaired threshold
`2^(k+1) + ε` (replacing `2^k + ε` at `main.tex:233`). -/
theorem CoverTree.levelQuery_two_zpow_succ_eq_ballIn (T : CoverTree X) (q : X) (ε : ℝ) :
    T.levelQuery q ε (fun k ↦ (2 : ℝ) ^ (k + 1) + ε) = ballIn T.points q ε := by
  classical
  ext x
  simp only [levelQuery, Finset.mem_filter, mem_ballIn_iff]
  have hd : ((T.maxLevel - T.minLevel).toNat : ℤ) = T.maxLevel - T.minLevel :=
    Int.toNat_of_nonneg (sub_nonneg.mpr T.min_le_max)
  have hlev : T.maxLevel - ((T.maxLevel - T.minLevel).toNat : ℤ) = T.minLevel := by omega
  constructor
  · rintro ⟨hxCand, hdx⟩
    have hxMin : x ∈ T.levelVerts T.minLevel := by
      have := T.levelCandidates_subset_levelVerts q (fun k ↦ (2 : ℝ) ^ (k + 1) + ε)
        (T.maxLevel - T.minLevel).toNat (le_of_eq hd) hxCand
      rwa [hlev] at this
    rw [T.levelVerts_min] at hxMin
    exact ⟨hxMin, hdx⟩
  · rintro ⟨hxPts, hdx⟩
    have hxMin : x ∈ T.levelVerts T.minLevel := by rwa [T.levelVerts_min]
    have hxDesc : T.IsDescendant x (T.maxLevel - ((T.maxLevel - T.minLevel).toNat : ℤ)) x
        T.minLevel := by
      rw [hlev]
      exact CoverTree.IsDescendant.refl x T.minLevel hxMin le_rfl T.min_le_max
    refine ⟨T.mem_levelCandidates_of_isDescendant (mem_ballIn_iff.mpr ⟨hxPts, hdx⟩)
      (T.maxLevel - T.minLevel).toNat (le_of_eq hd) x (by rwa [hlev]) hxDesc, hdx⟩

/-- Concrete valid cover tree on `{0, 2, 3} ⊂ ℝ` witnessing that the prose threshold `2^k + ε` at
`main.tex:233` fails to find all `ε`-neighbors: at root level `k = 1`, `0^1` has descendant leaf
`3^(-1)` at distance `3 > 2^1`, so querying `q = 3` with `ε = 1/2` prunes the root and returns
`∅` instead of `{3}`. -/
theorem counterexample_prose_coverTree_query_threshold :
    ∃ (T : CoverTree ℝ) (q ε : ℝ),
      0 < ε ∧
      q ∈ T.points ∧
      q ∈ ballIn T.points q ε ∧
      q ∉ T.levelQuery q ε (fun k ↦ (2 : ℝ) ^ k + ε) := by
  let S : Finset ℝ := {0, 2, 3}
  let lV : ℤ → Finset ℝ := fun k ↦
    if k = 1 then {0} else if k = 0 then {0, 2} else if k = -1 then {0, 2, 3} else ∅
  let ch : ℝ → ℤ → Finset ℝ := fun p k ↦
    if k = 1 then (if p = 0 then {0, 2} else ∅)
    else if k = 0 then (if p = 0 then {0} else if p = 2 then {2, 3} else ∅)
    else ∅
  let T : CoverTree ℝ := {
    points := S
    minLevel := -1
    maxLevel := 1
    min_le_max := by norm_num
    rootPt := 0
    levelVerts := lV
    children := ch
    levelVerts_max := by simp [lV]
    levelVerts_min := by simp [lV, S]
    levelVerts_subset := by
      intro k x hx
      by_cases h1 : k = 1
      · subst h1; simp only [lV, ↓reduceIte, Finset.mem_singleton] at hx; subst hx; simp [S]
      · by_cases h0 : k = 0
        · subst h0
          simp only [lV, h1, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hx
          rcases hx with rfl | rfl <;> simp [S]
        · by_cases hm : k = -1
          · subst hm; simp only [lV, h1, h0, ↓reduceIte] at hx; exact hx
          · simp [lV, h1, h0, hm] at hx
    children_subset_pred := by
      intro k hk1 hk2 p hp q hq
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with rfl | rfl
      · simp only [lV, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · simp only [ch, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte, Finset.mem_singleton] at hq
          subst hq; simp [lV]
        · simp only [ch, show (0 : ℤ) ≠ 1 by decide, show (2 : ℝ) ≠ 0 by norm_num, ↓reduceIte,
            Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> simp [lV]
      · simp only [lV, ↓reduceIte, Finset.mem_singleton] at hp
        subst hp
        simp only [ch, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> simp [lV]
    parent_exists := by
      intro k hk1 hk2 q hq
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with rfl | rfl
      · simp only [show (0 : ℤ) - 1 = -1 by decide, lV, show (-1 : ℤ) ≠ 1 by decide,
          show (-1 : ℤ) ≠ 0 by decide, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at hq
        rcases hq with rfl | rfl | rfl
        · exact ⟨0, by simp [lV], by simp [ch]⟩
        · exact ⟨2, by simp [lV], by simp [ch]⟩
        · exact ⟨2, by simp [lV], by simp [ch]⟩
      · simp only [show (1 : ℤ) - 1 = 0 by decide, lV, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte,
          Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl
        · exact ⟨0, by simp [lV], by simp [ch]⟩
        · exact ⟨0, by simp [lV], by simp [ch]⟩
    parent_unique := by
      intro k hk1 hk2 p₁ hp₁ p₂ hp₂ q hq₁ hq₂
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with rfl | rfl
      · simp only [lV, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at hp₁ hp₂
        rcases hp₁ with rfl | rfl <;> rcases hp₂ with rfl | rfl
        · rfl
        · simp only [ch, show (0 : ℤ) ≠ 1 by decide, show (2 : ℝ) ≠ 0 by norm_num, ↓reduceIte,
            Finset.mem_singleton, Finset.mem_insert] at hq₁ hq₂
          rcases hq₂ with hq2 | hq2 <;> linarith
        · simp only [ch, show (0 : ℤ) ≠ 1 by decide, show (2 : ℝ) ≠ 0 by norm_num, ↓reduceIte,
            Finset.mem_singleton, Finset.mem_insert] at hq₁ hq₂
          rcases hq₁ with hq1 | hq1 <;> linarith
        · rfl
      · simp only [lV, ↓reduceIte, Finset.mem_singleton] at hp₁ hp₂
        rw [hp₁, hp₂]
    nesting := by
      intro k hk1 hk2 p hp
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with rfl | rfl
      · simp only [lV, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at hp
        rcases hp with rfl | rfl <;> simp [ch]
      · simp only [lV, ↓reduceIte, Finset.mem_singleton] at hp
        subst hp; simp [ch]
    covering := by
      intro k hk1 hk2 p hp q hq
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with rfl | rfl
      · simp only [lV, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · simp only [ch, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte, Finset.mem_singleton] at hq
          subst hq; norm_num [Real.dist_eq]
        · simp only [ch, show (0 : ℤ) ≠ 1 by decide, show (2 : ℝ) ≠ 0 by norm_num, ↓reduceIte,
            Finset.mem_insert, Finset.mem_singleton] at hq
          rcases hq with rfl | rfl <;> norm_num [Real.dist_eq]
      · simp only [lV, ↓reduceIte, Finset.mem_singleton] at hp
        subst hp
        simp only [ch, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hq
        rcases hq with rfl | rfl <;> norm_num [Real.dist_eq]
    separating := by
      intro k hk1 hk2 p hp q₁ hq₁ q₂ hq₂ hne
      have hk : k = 0 ∨ k = 1 := by omega
      rcases hk with rfl | rfl
      · simp only [lV, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte, Finset.mem_insert,
          Finset.mem_singleton] at hp
        rcases hp with rfl | rfl
        · simp only [ch, show (0 : ℤ) ≠ 1 by decide, ↓reduceIte, Finset.mem_singleton] at hq₁ hq₂
          exact (hne (hq₁.trans hq₂.symm)).elim
        · simp only [ch, show (0 : ℤ) ≠ 1 by decide, show (2 : ℝ) ≠ 0 by norm_num, ↓reduceIte,
            Finset.mem_insert, Finset.mem_singleton] at hq₁ hq₂
          rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl
          · exact (hne rfl).elim
          · norm_num [Real.dist_eq]
          · norm_num [Real.dist_eq]
          · exact (hne rfl).elim
      · simp only [lV, ↓reduceIte, Finset.mem_singleton] at hp
        subst hp
        simp only [ch, ↓reduceIte, Finset.mem_insert, Finset.mem_singleton] at hq₁ hq₂
        rcases hq₁ with rfl | rfl <;> rcases hq₂ with rfl | rfl
        · exact (hne rfl).elim
        · norm_num [Real.dist_eq]
        · norm_num [Real.dist_eq]
        · exact (hne rfl).elim
  }
  refine ⟨T, 3, 1 / 2, by norm_num, by simp [T, S], ?_, ?_⟩
  · exact self_mem_ballIn (by simp [T, S]) (by norm_num)
  · classical
    let R : ℤ → ℝ := fun k ↦ (2 : ℝ) ^ k + (1 / 2 : ℝ)
    have h0 : T.levelCandidates 3 R 0 = ∅ := by
      ext x
      simp only [CoverTree.levelCandidates, T, lV, R, ↓reduceIte, Finset.mem_filter,
        Finset.mem_singleton, Finset.notMem_empty, iff_false, not_and]
      rintro rfl
      norm_num [Real.dist_eq]
    have h1 : T.levelCandidates 3 R 1 = ∅ := by
      rw [CoverTree.levelCandidates, h0]
      simp
    have h2 : T.levelCandidates 3 R 2 = ∅ := by
      rw [CoverTree.levelCandidates, h1]
      simp
    have hnat : (T.maxLevel - T.minLevel).toNat = 2 := by decide
    change (3 : ℝ) ∉ T.levelQuery 3 (1 / 2) R
    rw [CoverTree.levelQuery, hnat, h2]
    simp

/-- Top-down level-by-level vertex-triple expansion using Algorithm 1 with stopping threshold
`τ = 2^(topL - d - 1)`. -/
private noncomputable def coverTreeLayers [DecidableEq X] (S : Finset X) (r₀ : X) (topL : ℤ) :
    ℕ → List (Finset X × X)
  | 0 => [(S, r₀)]
  | d + 1 =>
    let l : ℤ := topL - (d : ℤ)
    (coverTreeLayers S r₀ topL d).flatMap fun hr =>
      if hmem : hr.2 ∈ hr.1 then
        let τ : ℝ := (2 : ℝ) ^ (l - 1)
        let hτ : 0 < τ := zpow_pos (by norm_num) _
        let cs := splitVertexCenters hr.1 hr.2 hmem τ hτ
        (List.finRange cs.length).map fun i ↦
          (splitVertexChildCell hr.1 hr.2 hmem τ hτ i, cs[i.val]'i.isLt)
      else []

private lemma coverTreeLayers_inv [DecidableEq X] {S : Finset X} {r₀ : X} (hr₀ : r₀ ∈ S)
    {topL : ℤ} (h2M : Metric.diam (S : Set X) ≤ (2 : ℝ) ^ topL) :
    ∀ d : ℕ,
      (∀ hr ∈ coverTreeLayers S r₀ topL d, hr.2 ∈ hr.1 ∧ hr.1 ⊆ S ∧
        voronoiCellRadius hr.1 hr.2 ≤ (2 : ℝ) ^ (topL - (d : ℤ))) ∧
      (∀ x ∈ S, ∃! i : Fin (coverTreeLayers S r₀ topL d).length,
        x ∈ ((coverTreeLayers S r₀ topL d)[i.val]'i.isLt).1)
  | 0 => by
    refine ⟨fun hr hmem ↦ ?_, fun x hx ↦ ?_⟩
    · simp only [coverTreeLayers, List.mem_singleton] at hmem
      subst hmem
      refine ⟨hr₀, Finset.Subset.rfl, ?_⟩
      rw [Nat.cast_zero, sub_zero, voronoiCellRadius_le_iff ⟨r₀, hr₀⟩]
      intro p hp
      exact (Metric.dist_le_diam_of_mem S.finite_toSet.isBounded hp hr₀).trans h2M
    · refine ⟨⟨0, by simp [coverTreeLayers]⟩, by simpa [coverTreeLayers] using hx, fun j _ ↦ ?_⟩
      ext
      have hj := j.isLt
      simp only [coverTreeLayers, List.length_singleton] at hj
      change j.val = 0
      omega
  | d + 1 => by
    obtain ⟨ihCell, ihPart⟩ := coverTreeLayers_inv hr₀ h2M d
    have hflatMem : ∀ hr ∈ coverTreeLayers S r₀ topL (d + 1),
        ∃ parent ∈ coverTreeLayers S r₀ topL d, ∃ (hmem : parent.2 ∈ parent.1),
          let τ : ℝ := (2 : ℝ) ^ (topL - (d : ℤ) - 1)
          let hτ : 0 < τ := zpow_pos (by norm_num) _
          let cs := splitVertexCenters parent.1 parent.2 hmem τ hτ
          ∃ i : Fin cs.length,
            hr = (splitVertexChildCell parent.1 parent.2 hmem τ hτ i, cs[i.val]'i.isLt) := by
      intro hr hhr
      simp only [coverTreeLayers, List.mem_flatMap] at hhr
      obtain ⟨parent, hparent, hchild⟩ := hhr
      have hpmem : parent.2 ∈ parent.1 := (ihCell parent hparent).1
      simp only [hpmem, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and] at hchild
      obtain ⟨i, rfl⟩ := hchild
      exact ⟨parent, hparent, hpmem, i, rfl⟩
    refine ⟨fun hr hhr ↦ ?_, fun x hx ↦ ?_⟩
    · obtain ⟨parent, hparent, hpmem, i, rfl⟩ := hflatMem hr hhr
      have hsubP : parent.1 ⊆ S := (ihCell parent hparent).2.1
      have hpartP := splitVertex_voronoiPartition parent.1 parent.2 hpmem
        ((2 : ℝ) ^ (topL - (d : ℤ) - 1)) (zpow_pos (by norm_num) _)
      have hsub : topL - ((d + 1 : ℕ) : ℤ) = topL - (d : ℤ) - 1 := by omega
      rw [hsub]
      exact ⟨splitVertex_center_mem_childCell _ _ _ _ _ i,
        (hpartP.subset i).trans hsubP,
        splitVertex_child_radius_le _ _ _ _ _ i⟩
    · obtain ⟨ip, hxp, _⟩ := ihPart x hx
      let parent := (coverTreeLayers S r₀ topL d)[ip.val]'ip.isLt
      have hpmem : parent.2 ∈ parent.1 := (ihCell parent (List.getElem_mem ip.isLt)).1
      let τ : ℝ := (2 : ℝ) ^ (topL - (d : ℤ) - 1)
      let hτ : 0 < τ := zpow_pos (by norm_num) _
      let cs := splitVertexCenters parent.1 parent.2 hpmem τ hτ
      have hpartP := splitVertex_voronoiPartition parent.1 parent.2 hpmem τ hτ
      obtain ⟨ic, hxic⟩ := hpartP.cover x hxp
      have hchildIn : (splitVertexChildCell parent.1 parent.2 hpmem τ hτ ic, cs[ic.val]'ic.isLt) ∈
          coverTreeLayers S r₀ topL (d + 1) := by
        simp only [coverTreeLayers, List.mem_flatMap]
        refine ⟨parent, List.getElem_mem ip.isLt, ?_⟩
        simp only [hpmem, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and]
        exact ⟨ic, rfl⟩
      obtain ⟨idx, hidx, hget⟩ := List.mem_iff_getElem.mp hchildIn
      have hpw : (coverTreeLayers S r₀ topL (d + 1)).Pairwise fun u v ↦ Disjoint u.1 v.1 := by
        have hprevPw : (coverTreeLayers S r₀ topL d).Pairwise fun u v ↦ Disjoint u.1 v.1 := by
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          rw [Finset.disjoint_left]
          intro y hya hyb
          have hyS : y ∈ S := (ihCell _ (List.getElem_mem ha)).2.1 hya
          obtain ⟨_, _, huniq⟩ := ihPart y hyS
          have h1 := huniq ⟨a, ha⟩ hya
          have h2 := huniq ⟨b, hb⟩ hyb
          have : a = b := congrArg Fin.val (h1.trans h2.symm)
          omega
        simp only [coverTreeLayers]
        rw [List.pairwise_flatMap]
        refine ⟨fun par hpar ↦ ?_, ?_⟩
        · have hpmem' : par.2 ∈ par.1 := (ihCell par hpar).1
          simp only [hpmem', ↓reduceDIte, List.pairwise_map]
          rw [List.pairwise_iff_getElem]
          intro a b ha hb hab
          have habFin : (List.finRange _)[a] ≠ (List.finRange _)[b] := by
            intro heq
            have : a = b := by simpa using congrArg Fin.val heq
            omega
          exact (splitVertex_voronoiPartition par.1 par.2 hpmem'
            ((2 : ℝ) ^ (topL - (d : ℤ) - 1)) (zpow_pos (by norm_num) _)).disjoint habFin
        · exact hprevPw.imp fun {p₁ p₂} hdisjP u hu v hv ↦ by
            by_cases h1 : p₁.2 ∈ p₁.1
            · by_cases h2 : p₂.2 ∈ p₂.1
              · simp only [h1, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and] at hu
                simp only [h2, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and] at hv
                obtain ⟨i₁, rfl⟩ := hu
                obtain ⟨i₂, rfl⟩ := hv
                have hs1 := (splitVertex_voronoiPartition p₁.1 p₁.2 h1
                  ((2 : ℝ) ^ (topL - (d : ℤ) - 1)) (zpow_pos (by norm_num) _)).subset i₁
                have hs2 := (splitVertex_voronoiPartition p₂.1 p₂.2 h2
                  ((2 : ℝ) ^ (topL - (d : ℤ) - 1)) (zpow_pos (by norm_num) _)).subset i₂
                exact hdisjP.mono hs1 hs2
              · simp [h2] at hv
            · simp [h1] at hu
      have hdisj : Pairwise fun a b : Fin (coverTreeLayers S r₀ topL (d + 1)).length ↦
          Disjoint ((coverTreeLayers S r₀ topL (d + 1))[a.val]'a.isLt).1
            ((coverTreeLayers S r₀ topL (d + 1))[b.val]'b.isLt).1 := by
        intro a b hab
        rcases lt_or_gt_of_ne hab with hlt | hgt
        · exact (List.pairwise_iff_getElem.mp hpw) a.val b.val a.isLt b.isLt hlt
        · exact ((List.pairwise_iff_getElem.mp hpw) b.val a.val b.isLt a.isLt hgt).symm
      refine ⟨⟨idx, hidx⟩, ?_, fun j hj ↦ ?_⟩
      · dsimp only
        rw [hget]
        exact hxic
      · by_contra hne
        exact Finset.disjoint_left.mp (hdisj hne) hj (by rw [hget]; exact hxic)

/-- Every nonempty finite metric space `S` admits a valid leveled `CoverTree` satisfying all
three invariants (nesting, covering, and relaxed sibling separation) (`main.tex:187-198`). -/
theorem exists_coverTree (S : Finset X) (hS : S.Nonempty) :
    ∃ T : CoverTree X, T.points = S := by
  classical
  obtain ⟨r₀, hr₀⟩ := hS
  by_cases hcard : S.card ≤ 1
  · have hEq : S = {r₀} := by
      have h1 : S.card = 1 := le_antisymm hcard (Finset.one_le_card.mpr ⟨r₀, hr₀⟩)
      obtain ⟨a, rfl⟩ := Finset.card_eq_one.mp h1
      simp only [Finset.mem_singleton] at hr₀
      rw [hr₀]
    refine ⟨{
      points := S
      minLevel := 0
      maxLevel := 0
      min_le_max := le_rfl
      rootPt := r₀
      levelVerts := fun _ ↦ S
      children := fun _ _ ↦ ∅
      levelVerts_max := hEq
      levelVerts_min := rfl
      levelVerts_subset := fun _ ↦ Finset.Subset.rfl
      children_subset_pred := fun _ h1 h2 ↦ (by omega : False).elim
      parent_exists := fun _ h1 h2 ↦ (by omega : False).elim
      parent_unique := fun _ h1 h2 ↦ (by omega : False).elim
      nesting := fun _ h1 h2 ↦ (by omega : False).elim
      covering := fun _ h1 h2 ↦ (by omega : False).elim
      separating := fun _ h1 h2 ↦ (by omega : False).elim
    }, rfl⟩
  · have h2 : 2 ≤ S.card := by omega
    have hminPos : 0 < minPairwiseDist S := minPairwiseDist_pos h2
    obtain ⟨M, hM⟩ := exists_nat_gt (Metric.diam (S : Set X))
    obtain ⟨K, hK⟩ := exists_nat_gt (1 / minPairwiseDist S)
    have h2M : Metric.diam (S : Set X) ≤ (2 : ℝ) ^ (M : ℤ) := by
      have hnat : (M : ℝ) ≤ (2 : ℝ) ^ M := by exact_mod_cast Nat.lt_two_pow_self.le
      rw [zpow_natCast]
      linarith
    have h2K : (2 : ℝ) ^ (-(K : ℤ)) < minPairwiseDist S := by
      have hnat : (K : ℝ) < (2 : ℝ) ^ K := by exact_mod_cast Nat.lt_two_pow_self
      have hpos : (0 : ℝ) < (2 : ℝ) ^ K := by positivity
      rw [zpow_neg, zpow_natCast, inv_lt_comm₀ hpos hminPos]
      have h1 : 1 / minPairwiseDist S = (minPairwiseDist S)⁻¹ := one_div _
      linarith
    let topL : ℤ := M
    let botL : ℤ := -(K : ℤ)
    have hbotTop : botL ≤ topL := by omega
    have hlayerInv := fun d ↦ coverTreeLayers_inv hr₀ (topL := topL) h2M d
    let dBot : ℕ := M + K
    have hbotRoots : ((coverTreeLayers S r₀ topL dBot).map Prod.snd).toFinset = S := by
      ext x
      simp only [List.mem_toFinset, List.mem_map]
      constructor
      · rintro ⟨hr, hhr, rfl⟩
        exact ((hlayerInv dBot).1 hr hhr).2.1 ((hlayerInv dBot).1 hr hhr).1
      · intro hx
        obtain ⟨i, hxi, _⟩ := (hlayerInv dBot).2 x hx
        refine ⟨(coverTreeLayers S r₀ topL dBot)[i.val]'i.isLt, List.getElem_mem i.isLt, ?_⟩
        have hcell := (hlayerInv dBot).1 _ (List.getElem_mem i.isLt)
        have hdx : dist x ((coverTreeLayers S r₀ topL dBot)[i.val]'i.isLt).2 ≤
            (2 : ℝ) ^ (topL - (dBot : ℤ)) :=
          (dist_le_voronoiCellRadius hxi).trans hcell.2.2
        have hexp : topL - (dBot : ℤ) = -(K : ℤ) := by omega
        rw [hexp] at hdx
        by_contra hne
        have hrS : ((coverTreeLayers S r₀ topL dBot)[i.val]'i.isLt).2 ∈ S := hcell.2.1 hcell.1
        have hminLe : minPairwiseDist S ≤
            dist x ((coverTreeLayers S r₀ topL dBot)[i.val]'i.isLt).2 :=
          minPairwiseDist_le_dist hx hrS (Ne.symm hne)
        linarith
    have hrootsNodup : ∀ d : ℕ, ∀ i j : Fin (coverTreeLayers S r₀ topL d).length,
        ((coverTreeLayers S r₀ topL d)[i.val]'i.isLt).2 =
          ((coverTreeLayers S r₀ topL d)[j.val]'j.isLt).2 → i = j := by
      intro d i j heq
      have hi := (hlayerInv d).1 _ (List.getElem_mem i.isLt)
      have hj := (hlayerInv d).1 _ (List.getElem_mem j.isLt)
      obtain ⟨_, _, huniq⟩ := (hlayerInv d).2 _ (hi.2.1 hi.1)
      exact (huniq i hi.1).trans (huniq j (by rw [heq]; exact hj.1)).symm
    let lV : ℤ → Finset X := fun k ↦
      if botL ≤ k ∧ k ≤ topL then
        ((coverTreeLayers S r₀ topL (topL - k).toNat).map Prod.snd).toFinset
      else ∅
    let ch : X → ℤ → Finset X := fun p k ↦
      if botL < k ∧ k ≤ topL then
        let d := (topL - k).toNat
        match (coverTreeLayers S r₀ topL d).find? (fun hr ↦ decide (hr.2 = p)) with
        | some hr =>
          if hmem : hr.2 ∈ hr.1 then
            (splitVertexCenters hr.1 hr.2 hmem ((2 : ℝ) ^ (k - 1))
              (zpow_pos (by norm_num) _)).toFinset
          else ∅
        | none => ∅
      else ∅
    have hfind_some : ∀ d : ℕ, ∀ i : Fin (coverTreeLayers S r₀ topL d).length,
        (coverTreeLayers S r₀ topL d).find?
            (fun hr ↦ decide (hr.2 = ((coverTreeLayers S r₀ topL d)[i.val]'i.isLt).2)) =
          some ((coverTreeLayers S r₀ topL d)[i.val]'i.isLt) := by
      intro d i
      cases hres : (coverTreeLayers S r₀ topL d).find?
          (fun hr ↦ decide (hr.2 = ((coverTreeLayers S r₀ topL d)[i.val]'i.isLt).2)) with
      | none =>
        have hfalse := List.find?_eq_none.mp hres _ (List.getElem_mem i.isLt)
        simp at hfalse
      | some hr =>
        have hmem := List.mem_of_find?_eq_some hres
        have hpred := List.find?_some hres
        simp only [decide_eq_true_eq] at hpred
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp hmem
        have hij := hrootsNodup d ⟨j, hj⟩ i hpred
        have hjeq : j = i.val := congrArg Fin.val hij
        subst hjeq
        rfl
    have hstep_ch : ∀ k : ℤ, botL < k → k ≤ topL →
        ∀ i : Fin (coverTreeLayers S r₀ topL (topL - k).toNat).length,
          let hr := (coverTreeLayers S r₀ topL (topL - k).toNat)[i.val]'i.isLt
          let hmem : hr.2 ∈ hr.1 := ((hlayerInv _).1 hr (List.getElem_mem i.isLt)).1
          ch hr.2 k = (splitVertexCenters hr.1 hr.2 hmem ((2 : ℝ) ^ (k - 1))
            (zpow_pos (by norm_num) _)).toFinset := by
      intro k hk1 hk2 i
      simp only [ch, hk1, hk2, and_self, ↓reduceIte, hfind_some (topL - k).toNat i]
      have hmem : ((coverTreeLayers S r₀ topL (topL - k).toNat)[i.val]'i.isLt).2 ∈
          ((coverTreeLayers S r₀ topL (topL - k).toNat)[i.val]'i.isLt).1 :=
        ((hlayerInv _).1 _ (List.getElem_mem i.isLt)).1
      simp only [hmem, ↓reduceDIte]
    have hidx_succ : ∀ k : ℤ, botL < k → k ≤ topL →
        (topL - (k - 1)).toNat = (topL - k).toNat + 1 := fun _ _ _ ↦ by omega
    have hsub_d : ∀ k : ℤ, botL ≤ k → k ≤ topL →
        topL - ((topL - k).toNat : ℤ) = k := fun _ _ _ ↦ by omega
    have hmem_lV : ∀ k : ℤ, botL ≤ k → k ≤ topL → ∀ p : X,
        p ∈ lV k ↔ ∃ hr ∈ coverTreeLayers S r₀ topL (topL - k).toNat, hr.2 = p := by
      intro k hk1 hk2 p
      simp only [lV, hk1, hk2, and_self, ↓reduceIte, List.mem_toFinset, List.mem_map]
    have hscCongr : ∀ (H : Finset X) (r : X) (hmem : r ∈ H) {a b : ℝ} (ha : 0 < a) (hb : 0 < b),
        a = b → splitVertexCenters H r hmem a ha = splitVertexCenters H r hmem b hb := by
      rintro H r hmem a _ ha _ rfl
      rfl
    refine ⟨{
      points := S
      minLevel := botL
      maxLevel := topL
      min_le_max := hbotTop
      rootPt := r₀
      levelVerts := lV
      children := ch
      levelVerts_max := by
        simp [lV, hbotTop, coverTreeLayers]
      levelVerts_min := by
        have hnat : (topL - botL).toNat = dBot := by omega
        simp [lV, hbotTop, hnat, hbotRoots]
      levelVerts_subset := by
        intro k x hx
        by_cases h : botL ≤ k ∧ k ≤ topL
        · obtain ⟨hr, hhr, rfl⟩ := (hmem_lV k h.1 h.2 x).mp hx
          exact ((hlayerInv _).1 hr hhr).2.1 ((hlayerInv _).1 hr hhr).1
        · simp [lV, h] at hx
      children_subset_pred := by
        intro k hk1 hk2 p hp q hq
        obtain ⟨hr, hhr, rfl⟩ := (hmem_lV k hk1.le hk2 p).mp hp
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hhr
        rw [hstep_ch k hk1 hk2 ⟨i, hi⟩] at hq
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hq)
        rw [hmem_lV (k - 1) (by omega) (by omega), hidx_succ k hk1 hk2]
        have hmem := ((hlayerInv _).1 _ (List.getElem_mem hi)).1
        have hsd : topL - ((topL - k).toNat : ℤ) = k := hsub_d k hk1.le hk2
        have hEqCs : splitVertexCenters ((coverTreeLayers S r₀ topL (topL - k).toNat)[i]'hi).1
            ((coverTreeLayers S r₀ topL (topL - k).toNat)[i]'hi).2 hmem
            ((2 : ℝ) ^ (topL - ((topL - k).toNat : ℤ) - 1)) (zpow_pos (by norm_num) _) =
            splitVertexCenters ((coverTreeLayers S r₀ topL (topL - k).toNat)[i]'hi).1
            ((coverTreeLayers S r₀ topL (topL - k).toNat)[i]'hi).2 hmem
            ((2 : ℝ) ^ (k - 1)) (zpow_pos (by norm_num) _) :=
          hscCongr _ _ hmem _ _ (by rw [hsd])
        have hj' : j < (splitVertexCenters ((coverTreeLayers S r₀ topL (topL - k).toNat)[i]'hi).1
            ((coverTreeLayers S r₀ topL (topL - k).toNat)[i]'hi).2 hmem
            ((2 : ℝ) ^ (topL - ((topL - k).toNat : ℤ) - 1)) (zpow_pos (by norm_num) _)).length := by
          rw [hEqCs]; exact hj
        refine ⟨(splitVertexChildCell _ _ hmem ((2 : ℝ) ^ (topL - ((topL - k).toNat : ℤ) - 1))
          (zpow_pos (by norm_num) _) ⟨j, hj'⟩,
          (splitVertexCenters _ _ hmem ((2 : ℝ) ^ (topL - ((topL - k).toNat : ℤ) - 1))
          (zpow_pos (by norm_num) _))[j]'hj'), ?_, ?_⟩
        · simp only [coverTreeLayers, List.mem_flatMap]
          refine ⟨(coverTreeLayers S r₀ topL (topL - k).toNat)[i]'hi, List.getElem_mem hi, ?_⟩
          simp only [hmem, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and]
          exact ⟨⟨j, hj'⟩, rfl⟩
        · simp only [hEqCs]
      parent_exists := by
        intro k hk1 hk2 q hq
        rw [hmem_lV (k - 1) (by omega) (by omega), hidx_succ k hk1 hk2] at hq
        obtain ⟨_, hmemFlat, rfl⟩ := hq
        simp only [coverTreeLayers, List.mem_flatMap] at hmemFlat
        obtain ⟨parent, hparent, hchild⟩ := hmemFlat
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hparent
        have hmem := ((hlayerInv _).1 _ (List.getElem_mem hi)).1
        have hsd : topL - ((topL - k).toNat : ℤ) = k := hsub_d k hk1.le hk2
        simp only [hmem, ↓reduceDIte, List.mem_map, List.mem_finRange, true_and] at hchild
        obtain ⟨j, rfl⟩ := hchild
        refine ⟨((coverTreeLayers S r₀ topL (topL - k).toNat)[i]'hi).2, ?_, ?_⟩
        · exact (hmem_lV k hk1.le hk2 _).mpr ⟨_, List.getElem_mem hi, rfl⟩
        · rw [hstep_ch k hk1 hk2 ⟨i, hi⟩, List.mem_toFinset]
          have hmemList := List.getElem_mem j.isLt
          have hEqCs : splitVertexCenters ((coverTreeLayers S r₀ topL (topL - k).toNat)[i]'hi).1
              ((coverTreeLayers S r₀ topL (topL - k).toNat)[i]'hi).2 hmem
              ((2 : ℝ) ^ (topL - ((topL - k).toNat : ℤ) - 1)) (zpow_pos (by norm_num) _) =
              splitVertexCenters ((coverTreeLayers S r₀ topL (topL - k).toNat)[i]'hi).1
              ((coverTreeLayers S r₀ topL (topL - k).toNat)[i]'hi).2 hmem
              ((2 : ℝ) ^ (k - 1)) (zpow_pos (by norm_num) _) :=
            hscCongr _ _ hmem _ _ (by rw [hsd])
          rw [← hEqCs]
          exact hmemList
      parent_unique := by
        intro k hk1 hk2 p₁ hp₁ p₂ hp₂ q hq₁ hq₂
        obtain ⟨hr₁, hhr₁, rfl⟩ := (hmem_lV k hk1.le hk2 p₁).mp hp₁
        obtain ⟨hr₂, hhr₂, rfl⟩ := (hmem_lV k hk1.le hk2 p₂).mp hp₂
        obtain ⟨i₁, hi₁, rfl⟩ := List.mem_iff_getElem.mp hhr₁
        obtain ⟨i₂, hi₂, rfl⟩ := List.mem_iff_getElem.mp hhr₂
        rw [hstep_ch k hk1 hk2 ⟨i₁, hi₁⟩] at hq₁
        rw [hstep_ch k hk1 hk2 ⟨i₂, hi₂⟩] at hq₂
        obtain ⟨j₁, hj₁, hq1eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hq₁)
        obtain ⟨j₂, hj₂, hq2eq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hq₂)
        have hqIn1 : q ∈ ((coverTreeLayers S r₀ topL (topL - k).toNat)[i₁]'hi₁).1 :=
          hq1eq ▸ splitVertexCenters_mem _ _ _ _ _ ⟨j₁, hj₁⟩
        have hqIn2 : q ∈ ((coverTreeLayers S r₀ topL (topL - k).toNat)[i₂]'hi₂).1 :=
          hq2eq ▸ splitVertexCenters_mem _ _ _ _ _ ⟨j₂, hj₂⟩
        have hqS : q ∈ S := ((hlayerInv _).1 _ (List.getElem_mem hi₁)).2.1 hqIn1
        obtain ⟨_, _, huniq⟩ := (hlayerInv (topL - k).toNat).2 q hqS
        have heq := (huniq ⟨i₁, hi₁⟩ hqIn1).trans (huniq ⟨i₂, hi₂⟩ hqIn2).symm
        have hidxEq : i₁ = i₂ := congrArg Fin.val heq
        subst hidxEq
        rfl
      nesting := by
        intro k hk1 hk2 p hp
        obtain ⟨hr, hhr, rfl⟩ := (hmem_lV k hk1.le hk2 p).mp hp
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hhr
        rw [hstep_ch k hk1 hk2 ⟨i, hi⟩, List.mem_toFinset]
        have hmem := ((hlayerInv _).1 _ (List.getElem_mem hi)).1
        have hhd := splitVertexCenters_head ((coverTreeLayers S r₀ topL (topL - k).toNat)[i]'hi).1
          ((coverTreeLayers S r₀ topL (topL - k).toNat)[i]'hi).2 hmem
          ((2 : ℝ) ^ (k - 1)) (zpow_pos (by norm_num) _)
        have h0 := List.getElem_mem (splitVertexCenters_nonempty
          ((coverTreeLayers S r₀ topL (topL - k).toNat)[i]'hi).1
          ((coverTreeLayers S r₀ topL (topL - k).toNat)[i]'hi).2 hmem
          ((2 : ℝ) ^ (k - 1)) (zpow_pos (by norm_num) _))
        rwa [hhd] at h0
      covering := by
        intro k hk1 hk2 p hp q hq
        obtain ⟨hr, hhr, rfl⟩ := (hmem_lV k hk1.le hk2 p).mp hp
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hhr
        rw [hstep_ch k hk1 hk2 ⟨i, hi⟩] at hq
        obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hq)
        have hqMem := splitVertexCenters_mem _ _ _ _ _ ⟨j, hj⟩
        have hrad := ((hlayerInv _).1 _ (List.getElem_mem hi)).2.2
        rw [hsub_d k hk1.le hk2] at hrad
        rw [dist_comm]
        exact (dist_le_voronoiCellRadius hqMem).trans hrad
      separating := by
        intro k hk1 hk2 p hp q₁ hq₁ q₂ hq₂ hne
        obtain ⟨hr, hhr, rfl⟩ := (hmem_lV k hk1.le hk2 p).mp hp
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hhr
        rw [hstep_ch k hk1 hk2 ⟨i, hi⟩] at hq₁ hq₂
        obtain ⟨j₁, hj₁, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hq₁)
        obtain ⟨j₂, hj₂, rfl⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hq₂)
        have hjne : (⟨j₁, hj₁⟩ : Fin _) ≠ ⟨j₂, hj₂⟩ := fun heq ↦ by
          have hjEq : j₁ = j₂ := congrArg Fin.val heq
          subst hjEq
          exact hne rfl
        exact (splitVertexCenters_separating _ _ _ _ _ hjne).le
    }, rfl⟩

end AbstractCoverTree

attribute [nolint defsWithUnderscore]
  CoverTree.points CoverTree.minLevel CoverTree.maxLevel CoverTree.rootPt CoverTree.children
  CoverTree.levelVerts CoverTree.levelCandidates CoverTree.levelQuery

end Papers.arxiv_2510_14147
