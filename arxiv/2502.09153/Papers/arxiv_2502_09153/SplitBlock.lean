module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Anil, Manoj Changat, Tanja Dravec,
   Jeny Jacob, Lekshmi Kamal K. Sheela, Iztok Peterin, Polona Repolusk, Rishi Ranjan Singh, "On
   the stress transit function", arXiv:2502.09153, https://arxiv.org/abs/2502.09153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09153.Basic
public import PaperLib.NumberTheory.PseudoCographsPolar.PolarGraph
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.Block
public import TauCeti.Combinatorics.SimpleGraph.Connectivity.CutVertex
public import PaperLib.Combinatorics.SimpleGraph.Chordal.Defs
public import PaperLib.Computability.Complexity.PolynomialTime.ArrayMachine
public import PaperLib.Combinatorics.StructuralDecomposition.StringGraph

import Papers.arxiv_2502_09153.ExtremeGeodetic
import PaperLib.Computability.Complexity.PolynomialTime.Basic
import PaperLib.Computability.Complexity.PolynomialTime.Composition

/-!
# Stress Invariants and Polynomial-Time Algorithms on Split and Block Graphs

Formalizes the second half of Section 3 of Arun Anil, Manoj Changat, Tanja Dravec, Jeny Jacob,
Lekshmi Kamal K. Sheela, Iztok Peterin, Polona Repolusk, and Rishi Ranjan Singh,
*On the stress transit function* (`arXiv:2502.09153`), under standard Lean axioms:

1. **Split graphs (Theorem 25)**:
   `IsSplitGraph.isStressSet_stressExtremeSet`,
   `IsSplitGraph.stressHullNumber_eq_ncard_stressExtremeSet`, and
   `IsSplitGraph.stressNumber_eq_ncard_stressExtremeSet`, showing that `Ext_s(G)` is a stress set
   and `|Ext_s(G)| = sh(G) = sn(G)` for every finite split graph `G`.
2. **Polynomial-time computation on split graphs (Corollary 26)**:
   `isStressExtremeBool`, `splitStressNumberAlgo`, `splitStressNumberAlgo_eq_of_isSplitGraph`, and
   `computableInPolyTime_splitStressNumberAlgo`.
3. **Block graphs (Theorem 27)**:
   `IsBlockGraph`, `IsBlockGraph.isSimplicial_of_not_isCutVertex`,
   `IsBlockGraph.stressExtremeSet_eq_compl_cutVertices`,
   `IsBlockGraph.isStressSet_stressExtremeSet`,
   `IsBlockGraph.stressNumber_eq_sub_cutVertices`, and
   `IsBlockGraph.stressHullNumber_eq_sub_cutVertices`, showing that `Ext_s(G) = V(G) \ C(G)` is a
   stress set and `|Ext_s(G)| = sh(G) = sn(G) = |V(G)| - |C(G)|` for every finite block graph `G`.
4. **Polynomial-time computation on block graphs (Corollary 28)**:
   `isNotCutVertexBool`, `blockStressNumberAlgo`, `blockStressNumberAlgo_eq_of_isBlockGraph`, and
   `computableInPolyTime_blockStressNumberAlgo`.

## Source correspondence

- `main.tex`, Section 3: Theorem 25 (`\label{split}`), Corollary 26,
  Theorem 27, and Corollary 28.

## Formalization notes

- Corollary 28 (`main.tex:619`): the source paper states linear time $O(|V| + |E|)$ on an
  adjacency-list RAM model; `computableInPolyTime_blockStressNumberAlgo` proves deterministic
  polynomial-time computability (`ComputableInPolyTime`) in the `TM2` framework over the dense
  $n^2$-bit adjacency-matrix encoding `SimpleGraph.encodeFinGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2502_09153

open SimpleGraph

/-! ### 1. Split Graphs: Stress Extreme Sets and Stress Invariants (Theorem 25) -/

section SplitGraphs

variable {V : Type*}

private lemma walk_induce_compl_length {G : SimpleGraph V} (v : V) :
    ∀ {a b : V} (q : G.Walk a b) (hq : ∀ z ∈ q.support, z ∈ ({v}ᶜ : Set V)),
      (q.induce ({v}ᶜ : Set V) hq).length = q.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ w, hq => by
    simp [Walk.induce, walk_induce_compl_length v w]

private lemma mem_stressInterval_of_edist_gt_two {G : SimpleGraph V} {v x y : V}
    (hx : G.Adj v x) (hy : G.Adj v y)
    (hgt : ¬(G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ 2) :
    v ∈ stressInterval G x y := by
  let p₀ : G.Walk x y := Walk.cons hx.symm (Walk.cons hy Walk.nil)
  refine ⟨⟨p₀⟩, fun q hq ↦ ?_⟩
  by_contra hvq
  have hsub : ∀ z ∈ q.support, z ∈ ({v}ᶜ : Set V) := fun z hz hzv ↦ hvq (hzv ▸ hz)
  let q' : (G.induce ({v}ᶜ : Set V)).Walk ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ := q.induce ({v}ᶜ : Set V) hsub
  have hq'_len : q'.length ≤ 2 := by
    have hq_le : q.length ≤ p₀.length := hq.le.trans (dist_le p₀)
    dsimp [q']
    rw [walk_induce_compl_length]
    exact hq_le.trans (by simp [p₀])
  have hed : (G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ 2 := by
    calc (G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ q'.length := edist_le q'
      _ ≤ 2 := by exact_mod_cast hq'_len
  exact hgt hed

private lemma edist_compl_gt_two_imp {G : SimpleGraph V} {v x y : V}
    (hx : G.Adj v x) (hy : G.Adj v y)
    (hgt : ¬(G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ 2) :
    x ≠ y ∧ ¬G.Adj x y ∧ ∀ w : V, w ≠ v → ¬(G.Adj x w ∧ G.Adj w y) := by
  refine ⟨?_, ?_, ?_⟩
  · rintro rfl
    exact hgt (by simp)
  · intro hxy
    let p : (G.induce ({v}ᶜ : Set V)).Walk ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ :=
      Walk.cons (by exact hxy) Walk.nil
    have hed : (G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ 2 := by
      calc (G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ p.length := edist_le p
        _ = (1 : ℕ) := rfl
        _ ≤ 2 := by decide
    exact hgt hed
  · rintro w hwv ⟨hxw, hwy⟩
    let p : (G.induce ({v}ᶜ : Set V)).Walk ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ :=
      Walk.cons (v := ⟨w, Set.mem_compl_singleton_iff.mpr hwv⟩)
        (by exact hxw) (Walk.cons (by exact hwy) Walk.nil)
    have hed : (G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ 2 := by
      calc (G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ p.length := edist_le p
        _ = (2 : ℕ) := rfl
        _ ≤ 2 := le_rfl
    exact hgt hed

private lemma isStressExtreme_of_isClique_compl_mem {G : SimpleGraph V} {K : Set V}
    (hK_clique : G.IsClique K) (hK_indep : G.IsIndepSet Kᶜ) {a : V} (ha : a ∈ Kᶜ) :
    IsStressExtreme G a := by
  refine isStressExtreme_of_forall_adj_adj_or_common fun x y hax hay ↦ ?_
  have hxK : x ∈ K := by
    by_contra hxA
    exact hK_indep ha hxA (G.ne_of_adj hax) hax
  have hyK : y ∈ K := by
    by_contra hyA
    exact hK_indep ha hyA (G.ne_of_adj hay) hay
  by_cases hxy : x = y
  · exact Or.inl hxy
  · exact Or.inr (Or.inl (hK_clique hxK hyK hxy))

private lemma mem_stressInterval_of_unique_adj {G : SimpleGraph V} {x v z : V}
    (hxv : G.Adj x v) (hvz : G.Adj v z) (hxz : x ≠ z)
    (huniq : ∀ w : V, G.Adj x w → w = v) :
    v ∈ stressInterval G x z := by
  refine ⟨hxv.reachable.trans hvz.reachable, fun q _ ↦ ?_⟩
  cases q with
  | nil => exact absurd rfl hxz
  | @cons _ w _ hxw q' =>
    obtain rfl : w = v := huniq w hxw
    simp

/-- **Theorem 25 (stress-set property on split graphs)**: in any finite split graph `G`, the set
`Ext_s(G)` of stress-extreme vertices is a stress set (`S_G[Ext_s(G)] = V(G)`). -/
theorem IsSplitGraph.isStressSet_stressExtremeSet [Finite V] {G : SimpleGraph V}
    (hG : G.IsSplitGraph) : IsStressSet G (stressExtremeSet G) := by
  classical
  obtain ⟨K, hK_clique, hK_indep⟩ := hG
  set A : Set V := Kᶜ
  by_cases hK0 : K = ∅
  · have hU_univ : stressExtremeSet G = Set.univ := by
      ext v
      simp only [mem_stressExtremeSet, Set.mem_univ, iff_true]
      refine isStressExtreme_of_isClique_compl_mem hK_clique hK_indep ?_
      simp [hK0]
    rw [hU_univ]
    exact isStressSet_univ G
  · have hK_pos : 0 < K.ncard :=
      (Set.ncard_pos (Set.toFinite K)).mpr (Set.nonempty_iff_ne_empty.mpr hK0)
    have hA_sub : A ⊆ stressExtremeSet G := fun a ha ↦
      isStressExtreme_of_isClique_compl_mem hK_clique hK_indep ha
    rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt hK_pos) with hK1 | hK2
    · obtain ⟨x, rfl⟩ := Set.ncard_eq_one.mp hK1.symm
      let A₁ : Set V := {a ∈ A | G.Adj x a}
      by_cases hA1_le : A₁.ncard ≤ 1
      · have hx_ext : IsStressExtreme G x := by
          rw [isStressExtreme_iff_edist_le_two]
          intro y₁ hy₁ y₂ hy₂
          have hy₁A : y₁ ∈ A₁ := ⟨by simp [A, hy₁.ne'], hy₁⟩
          have hy₂A : y₂ ∈ A₁ := ⟨by simp [A, hy₂.ne'], hy₂⟩
          have hsubA1 : A₁.Subsingleton := (Set.ncard_le_one (Set.toFinite A₁)).mp hA1_le
          have hy12 : y₁ = y₂ := hsubA1 hy₁A hy₂A
          subst hy12
          simp
        have hU_univ : stressExtremeSet G = Set.univ := by
          ext z
          simp only [mem_stressExtremeSet, Set.mem_univ, iff_true]
          by_cases hzx : z = x
          · exact hzx ▸ hx_ext
          · exact hA_sub (by simp [A, hzx])
        rw [hU_univ]
        exact isStressSet_univ G
      · have hA1_gt : 1 < A₁.ncard := by omega
        obtain ⟨a₁, a₂, ha₁, ha₂, ha12⟩ := (Set.one_lt_ncard_iff (Set.toFinite A₁)).mp hA1_gt
        have hx_in : x ∈ stressInterval G a₁ a₂ := by
          refine mem_stressInterval_of_unique_adj ha₁.2.symm ha₂.2 ha12 fun w hw ↦ ?_
          by_contra hwx
          have hwA : w ∈ A := by simp [A, hwx]
          exact hK_indep ha₁.1 hwA (G.ne_of_adj hw) hw
        rw [isStressSet_iff]
        intro z
        by_cases hzx : z = x
        · subst hzx
          exact ⟨a₁, hA_sub ha₁.1, a₂, hA_sub ha₂.1, hx_in⟩
        · have hzU : z ∈ stressExtremeSet G := hA_sub (by simp [A, hzx])
          exact ⟨z, hzU, z, hzU, left_mem_stressInterval (Reachable.refl z)⟩
    · rw [isStressSet_iff]
      intro v
      by_cases hvU : v ∈ stressExtremeSet G
      · exact ⟨v, hvU, v, hvU, left_mem_stressInterval (Reachable.refl v)⟩
      · have hvA : v ∉ A := fun hvA ↦ hvU (hA_sub hvA)
        have hvK : v ∈ K := Set.notMem_compl_iff.mp hvA
        have hv_not_ext : ¬IsStressExtreme G v := hvU
        rw [isStressExtreme_iff_edist_le_two] at hv_not_ext
        push Not at hv_not_ext
        obtain ⟨x₀, hx₀, y₀, hy₀, hgt₀⟩ := hv_not_ext
        have hgt₀_le : ¬(G.induce ({v}ᶜ : Set V)).edist ⟨x₀, hx₀.ne'⟩ ⟨y₀, hy₀.ne'⟩ ≤ 2 :=
          not_le.mpr hgt₀
        obtain ⟨hxy₀, hnadj₀, hno_common₀⟩ := edist_compl_gt_two_imp hx₀ hy₀ hgt₀_le
        have hv_xy₀ : v ∈ stressInterval G x₀ y₀ :=
          mem_stressInterval_of_edist_gt_two hx₀ hy₀ hgt₀_le
        have hnot_bothK : ¬(x₀ ∈ K ∧ y₀ ∈ K) := fun ⟨hxK, hyK⟩ ↦
          hnadj₀ (hK_clique hxK hyK hxy₀)
        have hex_pair : ∃ x y : V, x ∈ A ∧ G.Adj v x ∧ G.Adj v y ∧ x ≠ y ∧ ¬G.Adj x y ∧
            (∀ w : V, w ≠ v → ¬(G.Adj x w ∧ G.Adj w y)) ∧ v ∈ stressInterval G x y := by
          by_cases hx₀A : x₀ ∈ A
          · exact ⟨x₀, y₀, hx₀A, hx₀, hy₀, hxy₀, hnadj₀, hno_common₀, hv_xy₀⟩
          · have hx₀K : x₀ ∈ K := Set.notMem_compl_iff.mp hx₀A
            have hy₀A : y₀ ∈ A := fun hy₀K ↦ hnot_bothK ⟨hx₀K, hy₀K⟩
            have hgt₀' : ¬(G.induce ({v}ᶜ : Set V)).edist ⟨y₀, hy₀.ne'⟩ ⟨x₀, hx₀.ne'⟩ ≤ 2 := by
              rwa [SimpleGraph.edist_comm]
            obtain ⟨hyx₀, hnadj₀', hno_common₀'⟩ := edist_compl_gt_two_imp hy₀ hx₀ hgt₀'
            exact ⟨y₀, x₀, hy₀A, hy₀, hx₀, hyx₀, hnadj₀', hno_common₀',
              stressInterval_comm G x₀ y₀ ▸ hv_xy₀⟩
        obtain ⟨x, y, hxA, hvx, hvy, hxy, hnadj_xy, hno_common, hv_xy⟩ := hex_pair
        by_cases hyA : y ∈ A
        · exact ⟨x, hA_sub hxA, y, hA_sub hyA, hv_xy⟩
        · have hyK : y ∈ K := Set.notMem_compl_iff.mp hyA
          have hx_uniq : ∀ w : V, G.Adj x w → w = v := by
            intro w hxw
            by_contra hwv
            by_cases hwA : w ∈ A
            · exact hK_indep hxA hwA (G.ne_of_adj hxw) hxw
            · have hwK : w ∈ K := Set.notMem_compl_iff.mp hwA
              have hwy : w ≠ y := fun hwy ↦ hnadj_xy (hwy ▸ hxw)
              exact hno_common w hwv ⟨hxw, hK_clique hwK hyK hwy⟩
          by_cases hUK : (stressExtremeSet G ∩ K).Nonempty
          · obtain ⟨z, hzU, hzK⟩ := hUK
            have hzv : z ≠ v := fun hzv ↦ hvU (hzv ▸ hzU)
            have hxz : x ≠ z := fun hxz ↦ hxA (hxz ▸ hzK)
            have hvz : G.Adj v z := hK_clique hvK hzK hzv.symm
            exact ⟨x, hA_sub hxA, z, hzU,
              mem_stressInterval_of_unique_adj hvx.symm hvz hxz hx_uniq⟩
          · rw [Set.not_nonempty_iff_eq_empty] at hUK
            have hy_not_ext : ¬IsStressExtreme G y := fun hy_ext ↦ by
              have hmem : y ∈ stressExtremeSet G ∩ K := ⟨hy_ext, hyK⟩
              rw [hUK] at hmem
              exact hmem
            have hy_has_A : ∃ a' ∈ A, G.Adj y a' := by
              by_contra hnoA
              push Not at hnoA
              apply hy_not_ext
              refine isStressExtreme_of_forall_adj_adj_or_common fun u₁ u₂ hyu₁ hyu₂ ↦ ?_
              have hu₁K : u₁ ∈ K := by
                by_contra hu₁A
                exact hnoA u₁ hu₁A hyu₁
              have hu₂K : u₂ ∈ K := by
                by_contra hu₂A
                exact hnoA u₂ hu₂A hyu₂
              by_cases hu12 : u₁ = u₂
              · exact Or.inl hu12
              · exact Or.inr (Or.inl (hK_clique hu₁K hu₂K hu12))
            obtain ⟨a', ha'A, hya'⟩ := hy_has_A
            have hxa' : x ≠ a' := fun hxa' ↦ hnadj_xy (hxa' ▸ hya'.symm)
            have hv_xa' : v ∈ stressInterval G x a' := by
              refine ⟨hvx.symm.reachable.trans (hvy.reachable.trans hya'.reachable),
                fun q _ ↦ ?_⟩
              cases q with
              | nil => exact absurd rfl hxa'
              | @cons _ w _ hxw q' =>
                obtain rfl : w = v := hx_uniq w hxw
                simp
            exact ⟨x, hA_sub hxA, a', hA_sub ha'A, hv_xa'⟩

private lemma stressHullNumber_eq_ncard_stressExtremeSet_of_isStressSet [Finite V]
    {G : SimpleGraph V} (hU : IsStressSet G (stressExtremeSet G)) :
    stressHullNumber G = (stressExtremeSet G).ncard := by
  classical
  let _ := Fintype.ofFinite V
  let U : Finset V := (stressExtremeSet G).toFinset
  have hU_coe : (U : Set V) = stressExtremeSet G := Set.coe_toFinset _
  have hU_card : U.card = (stressExtremeSet G).ncard := by
    rw [← Set.ncard_coe_finset U, hU_coe]
  have hU_set : IsStressSet G (U : Set V) := hU_coe ▸ hU
  have hle : stressHullNumber G ≤ (stressExtremeSet G).ncard :=
    hU_card ▸ stressHullNumber_le_card_of_isStressHullSet hU_set.isStressHullSet
  exact Nat.le_antisymm hle (card_stressExtremeSet_le_stressHullNumber G)

private lemma stressNumber_eq_ncard_stressExtremeSet_of_isStressSet [Finite V]
    {G : SimpleGraph V} (hU : IsStressSet G (stressExtremeSet G)) :
    stressNumber G = (stressExtremeSet G).ncard := by
  classical
  let _ := Fintype.ofFinite V
  have hU_card : ((stressExtremeSet G).toFinset).card = (stressExtremeSet G).ncard := by
    rw [← Set.ncard_coe_finset, Set.coe_toFinset]
  have hle : stressNumber G ≤ (stressExtremeSet G).ncard :=
    hU_card ▸ stressNumber_le_card_of_isStressSet (by simpa using hU)
  have hge : (stressExtremeSet G).ncard ≤ stressNumber G :=
    (card_stressExtremeSet_le_stressHullNumber G).trans (stressHullNumber_le_stressNumber G)
  exact Nat.le_antisymm hle hge

/-- **Theorem 25 (stress hull number of split graphs)**: for every finite split graph `G`,
`sh(G) = |Ext_s(G)|`. -/
theorem IsSplitGraph.stressHullNumber_eq_ncard_stressExtremeSet [Finite V] {G : SimpleGraph V}
    (hG : G.IsSplitGraph) : stressHullNumber G = (stressExtremeSet G).ncard :=
  stressHullNumber_eq_ncard_stressExtremeSet_of_isStressSet
    (IsSplitGraph.isStressSet_stressExtremeSet hG)

/-- **Theorem 25 (stress number of split graphs)**: for every finite split graph `G`,
`sn(G) = |Ext_s(G)|`. -/
theorem IsSplitGraph.stressNumber_eq_ncard_stressExtremeSet [Finite V] {G : SimpleGraph V}
    (hG : G.IsSplitGraph) : stressNumber G = (stressExtremeSet G).ncard :=
  stressNumber_eq_ncard_stressExtremeSet_of_isStressSet
    (IsSplitGraph.isStressSet_stressExtremeSet hG)

end SplitGraphs

/-! ### 2. Polynomial-Time Algorithm on Split Graphs (Corollary 26) -/

section SplitAlgorithm

open Computability

/-- A vertex `v` of a simple graph `G` is globally `s`-extreme if and only if every two neighbors
`x, y` of `v` are equal, adjacent, or share a common neighbor `w ≠ v`. -/
theorem isStressExtreme_iff_forall_adj_adj_or_common {V : Type*} (G : SimpleGraph V) (v : V) :
    IsStressExtreme G v ↔
      ∀ x y : V, G.Adj v x → G.Adj v y → x = y ∨ G.Adj x y ∨ ∃ w ≠ v, G.Adj x w ∧ G.Adj w y := by
  refine ⟨fun hv x y hx hy ↦ ?_, isStressExtreme_of_forall_adj_adj_or_common⟩
  have hed : (G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ 2 :=
    (isStressExtreme_iff_edist_le_two G v).mp hv x hx y hy
  have hreach : (G.induce ({v}ᶜ : Set V)).Reachable ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ :=
    edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) hed)
  obtain ⟨q', hq'⟩ := hreach.exists_walk_length_eq_dist
  have hdist_le : (G.induce ({v}ᶜ : Set V)).dist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ 2 := by
    simpa [SimpleGraph.dist] using ENat.toNat_le_toNat hed (by simp)
  have hq'_le : q'.length ≤ 2 := hq'.le.trans hdist_le
  cases q' with
  | nil => exact Or.inl rfl
  | @cons _ w _ hxw q₁ =>
    cases q₁ with
    | nil => exact Or.inr (Or.inl hxw)
    | @cons _ z _ hwy q₂ =>
      cases q₂ with
      | nil => exact Or.inr (Or.inr ⟨w.1, w.2, hxw, hwy⟩)
      | cons _ _ => simp at hq'_le

private lemma getElem?_flatMap_const {α β : Type*} {f : α → List β} {m : ℕ}
    (hf : ∀ a, (f a).length = m) : ∀ (L : List α) (k j : ℕ), j < m →
    (L.flatMap f)[k * m + j]? = (L[k]?).bind fun a ↦ (f a)[j]?
  | [], _, _, _ => by simp
  | a :: _, 0, j, hj => by
    simp only [List.flatMap_cons, zero_mul, zero_add, List.getElem?_cons_zero, Option.bind_some]
    exact List.getElem?_append_left (by rw [hf a]; exact hj)
  | a :: as, k + 1, j, hj => by
    rw [List.flatMap_cons, List.getElem?_append_right (by rw [hf]; nlinarith)]
    rw [show (k + 1) * m + j - (f a).length = k * m + j by rw [hf, Nat.add_one_mul]; omega]
    exact getElem?_flatMap_const hf as k j hj

private lemma adjBit_eq_true_iff (I : SimpleGraph.FinGraph) {u v : ℕ} (hu : u < I.1)
    (hv : v < I.1) :
    (SimpleGraph.encodeFinGraph I).getD (u * I.1 + v) false = true ↔
      I.2.Adj ⟨u, hu⟩ ⟨v, hv⟩ := by
  classical
  rw [List.getD_eq_getElem?_getD, SimpleGraph.encodeFinGraph_def,
    getElem?_flatMap_const (m := I.1) (fun _ ↦ by simp) _ u v hv]
  simp [hu, hv]

/-- Boolean decision procedure checking whether vertex `v < I.1` is globally `s`-extreme in
`I.2` by testing the local 2-step common-neighbor condition on `encodeFinGraph I`. -/
noncomputable def isStressExtremeBool (I : SimpleGraph.FinGraph) (v : ℕ) : Bool :=
  let n := I.1
  let bits := SimpleGraph.encodeFinGraph I
  let adj (a b : ℕ) : Bool := bits.getD (a * n + b) false
  (List.range n).all fun x ↦
    !(adj v x) ||
      (List.range n).all fun y ↦
        !(adj v y) ||
          (decide (x = y) || adj x y ||
            (List.range n).any fun w ↦ !(decide (w = v)) && adj x w && adj w y)

private lemma isStressExtremeBool_eq_true_iff (I : SimpleGraph.FinGraph) {v : ℕ} (hv : v < I.1) :
    isStressExtremeBool I v = true ↔ IsStressExtreme I.2 ⟨v, hv⟩ := by
  rw [isStressExtreme_iff_forall_adj_adj_or_common]
  simp only [isStressExtremeBool, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    Bool.not_eq_true', decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true,
    decide_eq_false_iff_not]
  constructor
  · intro hall x y hvx hvy
    have hx := hall x.1 x.2
    have hvx_bit : (SimpleGraph.encodeFinGraph I).getD (v * I.1 + x.1) false = true :=
      (adjBit_eq_true_iff I hv x.2).mpr hvx
    rcases hx with hx_false | hy_all
    · exact absurd (hx_false.symm.trans hvx_bit) Bool.false_ne_true
    · have hvy_bit : (SimpleGraph.encodeFinGraph I).getD (v * I.1 + y.1) false = true :=
        (adjBit_eq_true_iff I hv y.2).mpr hvy
      rcases hy_all y.1 y.2 with hy_false | ((hxy | hxy_adj) | ⟨w, hw, ⟨hwv, hxw⟩, hwy⟩)
      · exact absurd (hy_false.symm.trans hvy_bit) Bool.false_ne_true
      · exact Or.inl (Fin.ext hxy)
      · exact Or.inr (Or.inl ((adjBit_eq_true_iff I x.2 y.2).mp hxy_adj))
      · refine Or.inr (Or.inr ⟨⟨w, hw⟩, fun heq ↦ hwv (congrArg Fin.val heq), ?_, ?_⟩)
        · exact (adjBit_eq_true_iff I x.2 hw).mp hxw
        · exact (adjBit_eq_true_iff I hw y.2).mp hwy
  · intro hall x hx
    by_cases hvx : (SimpleGraph.encodeFinGraph I).getD (v * I.1 + x) false = true
    · right
      intro y hy
      by_cases hvy : (SimpleGraph.encodeFinGraph I).getD (v * I.1 + y) false = true
      · right
        have hvxG : I.2.Adj ⟨v, hv⟩ ⟨x, hx⟩ := (adjBit_eq_true_iff I hv hx).mp hvx
        have hvyG : I.2.Adj ⟨v, hv⟩ ⟨y, hy⟩ := (adjBit_eq_true_iff I hv hy).mp hvy
        rcases hall ⟨x, hx⟩ ⟨y, hy⟩ hvxG hvyG with hxy | hxy_adj | ⟨w, hwv, hxw, hwy⟩
        · exact Or.inl (Or.inl (congrArg Fin.val hxy))
        · exact Or.inl (Or.inr ((adjBit_eq_true_iff I hx hy).mpr hxy_adj))
        · refine Or.inr ⟨w.1, w.2, ⟨fun heq ↦ hwv (Fin.ext heq), ?_⟩, ?_⟩
          · exact (adjBit_eq_true_iff I hx w.2).mpr hxw
          · exact (adjBit_eq_true_iff I w.2 hy).mpr hwy
      · left
        cases h : (SimpleGraph.encodeFinGraph I).getD (v * I.1 + y) false <;> simp_all
    · left
      cases h : (SimpleGraph.encodeFinGraph I).getD (v * I.1 + x) false <;> simp_all

/-- Explicit deterministic algorithm counting the `s`-extreme vertices of
`I : SimpleGraph.FinGraph`. On every split graph, this computes both `sn(I.2)` and `sh(I.2)` in
polynomial time (Corollary 26). -/
noncomputable def splitStressNumberAlgo (I : SimpleGraph.FinGraph) : ℕ :=
  ((List.range I.1).filter fun v ↦ isStressExtremeBool I v).length

private lemma splitStressNumberAlgo_eq_ncard_stressExtremeSet (I : SimpleGraph.FinGraph) :
    splitStressNumberAlgo I = (stressExtremeSet I.2).ncard := by
  classical
  rw [splitStressNumberAlgo, Set.ncard_eq_toFinset_card']
  have hcard :
      ((List.range I.1).filter fun v ↦ isStressExtremeBool I v).length =
        (Finset.univ.filter fun v : Fin I.1 ↦ IsStressExtreme I.2 v).card := by
    rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
    refine Finset.card_bij (fun (v : ℕ) (hv : v ∈ ((List.range I.1).filter fun v ↦
          isStressExtremeBool I v).toFinset) ↦
        ⟨v, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hv)).1⟩) ?_ ?_ ?_
    · intro v hv
      have hfv := List.mem_filter.mp (List.mem_toFinset.mp hv)
      have hvlt := List.mem_range.mp hfv.1
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact (isStressExtremeBool_eq_true_iff I hvlt).mp hfv.2
    · intro v₁ _ v₂ _ h
      exact congrArg Fin.val h
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
      refine ⟨v.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr v.2, ?_⟩),
        Fin.ext rfl⟩
      exact (isStressExtremeBool_eq_true_iff I v.2).mpr hv
  rw [hcard]
  congr 1
  ext v
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_toFinset, mem_stressExtremeSet]

/-- **Corollary 26 (correctness on split graphs)**: for every `I : SimpleGraph.FinGraph` whose
underlying graph `I.2` is a split graph, `splitStressNumberAlgo I` equals both `stressNumber I.2`
and `stressHullNumber I.2`. -/
theorem splitStressNumberAlgo_eq_of_isSplitGraph (I : SimpleGraph.FinGraph)
    (hI : I.2.IsSplitGraph) :
    splitStressNumberAlgo I = stressNumber I.2 ∧
      splitStressNumberAlgo I = stressHullNumber I.2 := by
  rw [splitStressNumberAlgo_eq_ncard_stressExtremeSet I]
  exact ⟨(IsSplitGraph.stressNumber_eq_ncard_stressExtremeSet hI).symm,
    (IsSplitGraph.stressHullNumber_eq_ncard_stressExtremeSet hI).symm⟩

section SplitPolyTime

variable {α αΓ : Type} {ea : α → List αΓ}

private lemma sb_fst [Finite αΓ] {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) ea Prod.fst := computableInPolyTime_fst ea eb

private lemma sb_snd [Finite αΓ] {β βΓ : Type} [Finite βΓ] {eb : β → List βΓ} :
    ComputableInPolyTime (encodeProdList ea eb) eb Prod.snd := computableInPolyTime_snd ea eb

private lemma sb_add {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x + g x) :=
  (hf.prodMk hg).comp computableInPolyTime_add_unary

private lemma sb_mul {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea unaryUnit (fun x ↦ f x * g x) :=
  (hf.prodMk hg).comp computableInPolyTime_mul_unary

private lemma sb_eq {f g : α → ℕ} (hf : ComputableInPolyTime ea unaryUnit f)
    (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ decide (f x = g x)) :=
  (hf.prodMk hg).comp computableInPolyTime_eq_unary

private lemma sb_getD {f : α → List Bool} {g : α → ℕ}
    (hf : ComputableInPolyTime ea id f) (hg : ComputableInPolyTime ea unaryUnit g) :
    ComputableInPolyTime ea encodeBool (fun x ↦ (f x).getD (g x) false) :=
  (hf.prodMk hg).comp computableInPolyTime_list_getD

private lemma sb_numVertices :
    ComputableInPolyTime SimpleGraph.encodeFinGraph unaryUnit (fun I ↦ I.1) :=
  ((computableInPolyTime_length SimpleGraph.encodeFinGraph).comp
    computableInPolyTime_isqrt_unary).of_eq fun I ↦ by
    dsimp only [Function.comp_apply]
    rw [SimpleGraph.length_encodeFinGraph, Nat.sqrt_eq]

private lemma sb_graphBits :
    ComputableInPolyTime SimpleGraph.encodeFinGraph (id : List Bool → List Bool)
      SimpleGraph.encodeFinGraph :=
  (computableInPolyTime_id (id : List Bool → List Bool)).reencode fun _ ↦ rfl

private lemma sb_isStressExtremeBool :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) encodeBool
      (fun p : SimpleGraph.FinGraph × ℕ ↦ isStressExtremeBool p.1 p.2) := by
  let encV := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let encX := encodeProdList encV unaryUnit
  let encY := encodeProdList encX unaryUnit
  let encW := encodeProdList encY unaryUnit
  have hIV : ComputableInPolyTime encV SimpleGraph.encodeFinGraph
      (fun p : SimpleGraph.FinGraph × ℕ ↦ p.1) := sb_fst
  have hnV : ComputableInPolyTime encV unaryUnit (fun p : SimpleGraph.FinGraph × ℕ ↦ p.1.1) :=
    hIV.comp sb_numVertices
  have hIX : ComputableInPolyTime encX SimpleGraph.encodeFinGraph
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.1.1) := sb_fst.comp hIV
  have hnX : ComputableInPolyTime encX unaryUnit
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.1.1.1) := sb_fst.comp hnV
  have hbitsX : ComputableInPolyTime encX (id : List Bool → List Bool)
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph q.1.1) :=
    hIX.comp sb_graphBits
  have hvX : ComputableInPolyTime encX unaryUnit
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.1.2) := sb_fst.comp sb_snd
  have hxX : ComputableInPolyTime encX unaryUnit
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.2) := sb_snd
  have hadjVX : ComputableInPolyTime encX encodeBool
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦
        (SimpleGraph.encodeFinGraph q.1.1).getD (q.1.2 * q.1.1.1 + q.2) false) :=
    sb_getD hbitsX (sb_add (sb_mul hvX hnX) hxX)
  have hIY : ComputableInPolyTime encY SimpleGraph.encodeFinGraph
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ r.1.1.1) := sb_fst.comp hIX
  have hnY : ComputableInPolyTime encY unaryUnit
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ r.1.1.1.1) := sb_fst.comp hnX
  have hbitsY : ComputableInPolyTime encY (id : List Bool → List Bool)
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ SimpleGraph.encodeFinGraph r.1.1.1) :=
    hIY.comp sb_graphBits
  have hvY : ComputableInPolyTime encY unaryUnit
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ r.1.1.2) := sb_fst.comp hvX
  have hxY : ComputableInPolyTime encY unaryUnit
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ r.1.2) := sb_fst.comp hxX
  have hyY : ComputableInPolyTime encY unaryUnit
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ r.2) := sb_snd
  have hadjVY : ComputableInPolyTime encY encodeBool
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦
        (SimpleGraph.encodeFinGraph r.1.1.1).getD (r.1.1.2 * r.1.1.1.1 + r.2) false) :=
    sb_getD hbitsY (sb_add (sb_mul hvY hnY) hyY)
  have hadjXY : ComputableInPolyTime encY encodeBool
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦
        (SimpleGraph.encodeFinGraph r.1.1.1).getD (r.1.2 * r.1.1.1.1 + r.2) false) :=
    sb_getD hbitsY (sb_add (sb_mul hxY hnY) hyY)
  have hbitsW : ComputableInPolyTime encW (id : List Bool → List Bool)
      (fun s : (((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × ℕ ↦
        SimpleGraph.encodeFinGraph s.1.1.1.1) := sb_fst.comp hbitsY
  have hnW : ComputableInPolyTime encW unaryUnit
      (fun s : (((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.1.1.1) := sb_fst.comp hnY
  have hvW : ComputableInPolyTime encW unaryUnit
      (fun s : (((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.1.2) := sb_fst.comp hvY
  have hxW : ComputableInPolyTime encW unaryUnit
      (fun s : (((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.1.2) := sb_fst.comp hxY
  have hyW : ComputableInPolyTime encW unaryUnit
      (fun s : (((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × ℕ ↦ s.1.2) := sb_fst.comp hyY
  have hwW : ComputableInPolyTime encW unaryUnit
      (fun s : (((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ) × ℕ ↦ s.2) := sb_snd
  have hadjXW := sb_getD hbitsW (sb_add (sb_mul hxW hnW) hwW)
  have hadjWY := sb_getD hbitsW (sb_add (sb_mul hwW hnW) hyW)
  have hexW := hnY.exists_lt (((sb_eq hwW hvW).not.and hadjXW).and hadjWY)
  have hallY := hnX.forall_lt
    (hadjVY.not.or (((sb_eq hxY hyY).or hadjXY).or hexW))
  exact hnV.forall_lt (hadjVX.not.or hallY)

end SplitPolyTime

/-- **Corollary 26 (polynomial-time computability)**: `splitStressNumberAlgo` is computable in
deterministic polynomial time over `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_splitStressNumberAlgo :
    Computability.ComputableInPolyTime SimpleGraph.encodeFinGraph Computability.unaryUnit
      splitStressNumberAlgo :=
  sb_numVertices.count_lt sb_isStressExtremeBool

end SplitAlgorithm

/-! ### 3. Block Graphs: Cut Vertices, Extreme Sets, and Invariants (Theorem 27) -/

section BlockGraphs

variable {V : Type*}

/-- A simple graph `G` is a **block graph** if every block of `G` is a clique
(`main.tex`, Section 3, line 596). -/
def IsBlockGraph (G : SimpleGraph V) : Prop :=
  ∀ B : Set V, G.IsBlock B → G.IsClique B

lemma isBlockGraph_def (G : SimpleGraph V) :
    IsBlockGraph G = (∀ B : Set V, G.IsBlock B → G.IsClique B) := rfl

@[simp, grind =]
lemma isBlockGraph_iff {G : SimpleGraph V} :
    IsBlockGraph G ↔ ∀ B : Set V, G.IsBlock B → G.IsClique B := Iff.rfl

/-- **Theorem 27 (non-cut vertices of block graphs are simplicial)**: if `G` is a block
graph and `u` is not a cut vertex of `G`, then `u` is simplicial in `G`. -/
theorem IsBlockGraph.isSimplicial_of_not_isCutVertex {G : SimpleGraph V}
    (hG : IsBlockGraph G) {u : V} (hu : ¬G.IsCutVertex u) : G.IsSimplicial u := by
  obtain ⟨B, ⟨hB, huB⟩, huniq⟩ := not_isCutVertex_iff_existsUnique_isBlock_mem.mp hu
  have hclB : G.IsClique B := hG B hB
  intro x hx y hy hxy
  rw [mem_neighborSet] at hx hy
  obtain ⟨Bx, hBx, huxBx⟩ := hx.exists_isBlock_superset_pair
  obtain ⟨By, hBy, huyBy⟩ := hy.exists_isBlock_superset_pair
  have hxB : x ∈ B := by
    have hBx_eq : Bx = B := huniq Bx ⟨hBx, huxBx (by simp)⟩
    exact hBx_eq ▸ huxBx (by simp)
  have hyB : y ∈ B := by
    have hBy_eq : By = B := huniq By ⟨hBy, huyBy (by simp)⟩
    exact hBy_eq ▸ huyBy (by simp)
  exact hclB hxB hyB hxy

private lemma not_isStressExtreme_of_isCutVertex {G : SimpleGraph V} {v : V}
    (hv : G.IsCutVertex v) : ¬IsStressExtreme G v := by
  intro hext
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
  obtain ⟨u, w, huv, hwv, hreach, hall⟩ := hv
  have hv_uw : v ∈ stressInterval G u w := ⟨hreach, fun p _ ↦ hall p⟩
  exact (isStressExtreme_iff.mp hext huv hwv hv_uw) rfl

/-- **Theorem 27 (`Ext_s(G) = V(G) \ C(G)` on block graphs)**: in any block graph `G`,
the set of stress-extreme vertices coincides with the complement of the set of cut vertices. -/
theorem IsBlockGraph.stressExtremeSet_eq_compl_cutVertices {G : SimpleGraph V}
    (hG : IsBlockGraph G) : stressExtremeSet G = {v : V | G.IsCutVertex v}ᶜ := by
  ext v
  simp only [mem_stressExtremeSet, Set.mem_compl_iff, Set.mem_ofPred_eq]
  refine ⟨fun hext hcut ↦ not_isStressExtreme_of_isCutVertex hcut hext, fun hncut ↦ ?_⟩
  have hsimp : G.IsSimplicial v := IsBlockGraph.isSimplicial_of_not_isCutVertex hG hncut
  refine isStressExtreme_of_forall_adj_adj_or_common fun x y hx hy ↦ ?_
  by_cases hxy : x = y
  · exact Or.inl hxy
  · exact Or.inr (Or.inl (hsimp hx hy hxy))

private lemma exists_nonCutVertex_separated_by_cutVertex [Finite V] {G : SimpleGraph V}
    {v : V} (hv : G.IsCutVertex v) :
    ∃ x₁ x₂ : V, ¬G.IsCutVertex x₁ ∧ ¬G.IsCutVertex x₂ ∧ v ∈ stressInterval G x₁ x₂ := by
  classical
  let _ := Fintype.ofFinite V
  rw [isCutVertex_iff_exists_forall_walk_mem_support] at hv
  obtain ⟨u₀, w₀, hu₀v, hw₀v, hreach₀, hall₀⟩ := hv
  have hreach_vu₀ : G.Reachable v u₀ := by
    obtain ⟨p₀⟩ := hreach₀
    obtain ⟨p₁, _, _⟩ := Walk.mem_support_iff_exists_append.mp (hall₀ p₀)
    exact ⟨p₁.reverse⟩
  have hreach_vw₀ : G.Reachable v w₀ := by
    obtain ⟨p₀⟩ := hreach₀
    obtain ⟨_, p₂, _⟩ := Walk.mem_support_iff_exists_append.mp (hall₀ p₀)
    exact ⟨p₂⟩
  let G' := G.induce ({v}ᶜ : Set V)
  let u₀' : ({v}ᶜ : Set V) := ⟨u₀, hu₀v⟩
  let w₀' : ({v}ᶜ : Set V) := ⟨w₀, hw₀v⟩
  have hnreach_uw : ¬G'.Reachable u₀' w₀' := by
    rintro ⟨q'⟩
    have hvmem := hall₀ (q'.map (Embedding.induce ({v}ᶜ : Set V)).toHom)
    obtain ⟨z, _, hzv⟩ :=
      List.mem_map.mp (Walk.support_map (Embedding.induce ({v}ᶜ : Set V)).toHom q' ▸ hvmem)
    exact z.2 hzv
  have hmax_side : ∀ (a₀ : V) (ha₀v : a₀ ≠ v), G.Reachable v a₀ →
      ∃ x : V, (∃ hx : x ≠ v, G'.Reachable ⟨a₀, ha₀v⟩ ⟨x, hx⟩) ∧
        G.Reachable v x ∧ ¬G.IsCutVertex x := by
    intro a₀ ha₀v hva₀
    let C : Set V := {z : V | ∃ hz : z ≠ v, G'.Reachable ⟨a₀, ha₀v⟩ ⟨z, hz⟩}
    let F : Finset V := Finset.univ.filter fun z ↦ z ∈ C
    have hF_ne : F.Nonempty := ⟨a₀, by
      simp only [F, Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨ha₀v, Reachable.refl _⟩⟩
    obtain ⟨x, hxF, hx_max⟩ := Finset.exists_max_image F (fun z ↦ G.dist v z) hF_ne
    have hxC : x ∈ C := (Finset.mem_filter.mp hxF).2
    obtain ⟨hxv, hreach_ax⟩ := hxC
    have hreach_vx : G.Reachable v x := by
      obtain ⟨r'⟩ := hreach_ax
      exact hva₀.trans ⟨r'.map (Embedding.induce ({v}ᶜ : Set V)).toHom⟩
    refine ⟨x, ⟨hxv, hreach_ax⟩, hreach_vx, fun hx_cut ↦ ?_⟩
    rw [isCutVertex_iff_exists_forall_walk_mem_support] at hx_cut
    obtain ⟨a, b, hax, hbx, hreach_ab, hx_sep⟩ := hx_cut
    have hreach_xa : G.Reachable x a := by
      obtain ⟨pab⟩ := hreach_ab
      obtain ⟨p₁, _, _⟩ := Walk.mem_support_iff_exists_append.mp (hx_sep pab)
      exact ⟨p₁.reverse⟩
    have hreach_xb : G.Reachable x b := by
      obtain ⟨pab⟩ := hreach_ab
      obtain ⟨_, p₂, _⟩ := Walk.mem_support_iff_exists_append.mp (hx_sep pab)
      exact ⟨p₂⟩
    have hex_y : ∃ y : V, y ≠ x ∧ G.Reachable v y ∧ ∀ p : G.Walk v y, x ∈ p.support := by
      by_cases hva : ∀ p : G.Walk v a, x ∈ p.support
      · exact ⟨a, hax, hreach_vx.trans hreach_xa, hva⟩
      · push Not at hva
        obtain ⟨qa, hqa⟩ := hva
        refine ⟨b, hbx, hreach_vx.trans hreach_xb, fun qb ↦ ?_⟩
        by_contra hqb
        have hvab := hx_sep (qa.reverse.append qb)
        rw [Walk.mem_support_append_iff, Walk.support_reverse, List.mem_reverse] at hvab
        exact hvab.elim hqa hqb
    obtain ⟨y, hyx, hreach_vy, hy_sep⟩ := hex_y
    have hyv : y ≠ v := by
      rintro rfl
      have hnil := hy_sep Walk.nil
      simp only [Walk.support_nil, List.mem_singleton] at hnil
      exact hxv hnil
    obtain ⟨p, hp⟩ := hreach_vy.exists_walk_length_eq_dist
    obtain ⟨p₁, p₂, hp_eq⟩ := Walk.mem_support_iff_exists_append.mp (hy_sep p)
    have hp_len : p₁.length + p₂.length = G.dist v y := by
      rw [← Walk.length_append, ← hp_eq]
      exact hp
    have hp₂_pos : 1 ≤ p₂.length := by
      cases p₂ with
      | nil => exact absurd rfl hyx
      | cons _ _ => simp
    have hdist_lt : G.dist v x < G.dist v y := by
      have h1 : G.dist v x ≤ p₁.length := dist_le p₁
      omega
    have hv_not_p₂ : v ∉ p₂.support := by
      intro hvp₂
      obtain ⟨q₁, q₂, hq_eq⟩ := Walk.mem_support_iff_exists_append.mp hvp₂
      have hp₁_pos : 1 ≤ p₁.length := by
        cases p₁ with
        | nil => exact absurd rfl hxv.symm
        | cons _ _ => simp
      have h2 : G.dist v y ≤ q₂.length := dist_le q₂
      have hlen2 : q₁.length + q₂.length = p₂.length := by
        rw [← Walk.length_append, ← hq_eq]
      omega
    have hyC : y ∈ C := by
      refine ⟨hyv, hreach_ax.trans ⟨p₂.induce ({v}ᶜ : Set V) fun z hz hzv ↦ hv_not_p₂ (hzv ▸ hz)⟩⟩
    have hyF : y ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyC⟩
    have hle := hx_max y hyF
    omega
  obtain ⟨x₁, ⟨hx₁v, hx₁C₁⟩, hreach_vx₁, hx₁_ncut⟩ := hmax_side u₀ hu₀v hreach_vu₀
  obtain ⟨x₂, ⟨hx₂v, hx₂C₂⟩, hreach_vx₂, hx₂_ncut⟩ := hmax_side w₀ hw₀v hreach_vw₀
  refine ⟨x₁, x₂, hx₁_ncut, hx₂_ncut, hreach_vx₁.symm.trans hreach_vx₂, fun p _ ↦ ?_⟩
  by_contra hvp
  let p' : G'.Walk ⟨x₁, hx₁v⟩ ⟨x₂, hx₂v⟩ :=
    p.induce ({v}ᶜ : Set V) fun z hz hzv ↦ hvp (hzv ▸ hz)
  have hp'_reach : G'.Reachable ⟨x₁, hx₁v⟩ ⟨x₂, hx₂v⟩ := ⟨p'⟩
  exact hnreach_uw (hx₁C₁.trans (hp'_reach.trans hx₂C₂.symm))

/-- **Theorem 27 (stress-set property on block graphs)**: in any finite block graph `G`, the set
`Ext_s(G)` of stress-extreme vertices (equivalently, non-cut vertices) is a stress set. -/
theorem IsBlockGraph.isStressSet_stressExtremeSet [Finite V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) : IsStressSet G (stressExtremeSet G) := by
  rw [isStressSet_iff]
  intro v
  by_cases hv : G.IsCutVertex v
  · obtain ⟨x₁, x₂, hx₁, hx₂, hv_mem⟩ := exists_nonCutVertex_separated_by_cutVertex hv
    have hx₁U : x₁ ∈ stressExtremeSet G := by
      rw [IsBlockGraph.stressExtremeSet_eq_compl_cutVertices hG]
      exact hx₁
    have hx₂U : x₂ ∈ stressExtremeSet G := by
      rw [IsBlockGraph.stressExtremeSet_eq_compl_cutVertices hG]
      exact hx₂
    exact ⟨x₁, hx₁U, x₂, hx₂U, hv_mem⟩
  · have hvU : v ∈ stressExtremeSet G := by
      rw [IsBlockGraph.stressExtremeSet_eq_compl_cutVertices hG]
      exact hv
    exact ⟨v, hvU, v, hvU, left_mem_stressInterval (Reachable.refl v)⟩

/-- **Theorem 27 (stress number of block graphs)**: for every finite block graph `G`,
`sn(G) = |V(G)| - |C(G)|`. -/
theorem IsBlockGraph.stressNumber_eq_sub_cutVertices [Finite V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) :
    stressNumber G = Nat.card V - {v : V | G.IsCutVertex v}.ncard := by
  rw [stressNumber_eq_ncard_stressExtremeSet_of_isStressSet
    (IsBlockGraph.isStressSet_stressExtremeSet hG),
    IsBlockGraph.stressExtremeSet_eq_compl_cutVertices hG, Set.ncard_compl]

/-- **Theorem 27 (stress hull number of block graphs)**: for every finite block graph `G`,
`sh(G) = |V(G)| - |C(G)|`. -/
theorem IsBlockGraph.stressHullNumber_eq_sub_cutVertices [Finite V] {G : SimpleGraph V}
    (hG : IsBlockGraph G) :
    stressHullNumber G = Nat.card V - {v : V | G.IsCutVertex v}.ncard := by
  rw [stressHullNumber_eq_ncard_stressExtremeSet_of_isStressSet
    (IsBlockGraph.isStressSet_stressExtremeSet hG),
    IsBlockGraph.stressExtremeSet_eq_compl_cutVertices hG, Set.ncard_compl]

end BlockGraphs

/-! ### 4. Polynomial-Time Algorithm on Block Graphs (Corollary 28) -/

section BlockAlgorithm

open Computability

/-- Initial boolean reachability vector for BFS from `src` avoiding `forbid`. -/
def bfsInitAvoid (I : SimpleGraph.FinGraph) (src forbid : ℕ) : List Bool :=
  (List.range I.1).map fun w ↦ decide (w = src) && !decide (w = forbid)

/-- One BFS relaxation step updating reachability while avoiding `forbid`. -/
noncomputable def bfsStepAvoid
    (p : ((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) : List Bool :=
  let I := p.1.1.1
  let forbid := p.1.1.2
  let st := p.2
  (List.range I.1).map fun w ↦
    !decide (w = forbid) &&
      (st.getD w false ||
        (List.range I.1).any fun z ↦
          st.getD z false && (SimpleGraph.encodeFinGraph I).getD (z * I.1 + w) false)

/-- Bounded-step BFS reachability bit-vector from `src` avoiding `forbid`. -/
noncomputable def bfsReachAvoid
    (I : SimpleGraph.FinGraph) (src forbid steps : ℕ) : List Bool :=
  iterUnary bfsStepAvoid (fun q : SimpleGraph.FinGraph × ℕ ↦ bfsInitAvoid q.1 src q.2)
    (I, forbid) steps

private lemma length_bfsReachAvoid (I : SimpleGraph.FinGraph) (src forbid steps : ℕ) :
    (bfsReachAvoid I src forbid steps).length = I.1 := by
  cases steps with
  | zero => simp [bfsReachAvoid, bfsInitAvoid]
  | succ k => simp [bfsReachAvoid, bfsStepAvoid]

private lemma bfsReachAvoid_getD_eq_true_iff (I : SimpleGraph.FinGraph) {src dst : ℕ}
    (hsrc : src < I.1) (hdst : dst < I.1) (forbid steps : ℕ) :
    (bfsReachAvoid I src forbid steps).getD dst false = true ↔
      ∃ p : I.2.Walk ⟨src, hsrc⟩ ⟨dst, hdst⟩, p.length ≤ steps ∧ ∀ z ∈ p.support, z.1 ≠ forbid := by
  induction steps generalizing dst hdst with
  | zero =>
    have hget : (bfsReachAvoid I src forbid 0).getD dst false =
        (decide (dst = src) && !decide (dst = forbid)) := by
      dsimp only [bfsReachAvoid, bfsInitAvoid]
      rw [iterUnary_zero, List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_range hdst]
      rfl
    rw [hget]
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true', decide_eq_false_iff_not]
    constructor
    · rintro ⟨rfl, hne⟩
      refine ⟨Walk.nil, le_rfl, fun z hz ↦ ?_⟩
      simp only [Walk.support_nil, List.mem_singleton] at hz
      subst hz
      exact hne
    · rintro ⟨p, hlen, hsupp⟩
      have hlen0 : p.length = 0 := Nat.eq_zero_of_le_zero hlen
      have heq : (⟨src, hsrc⟩ : Fin I.1) = ⟨dst, hdst⟩ := Walk.eq_of_length_eq_zero hlen0
      have hdsteq : dst = src := (congrArg Fin.val heq).symm
      subst hdsteq
      exact ⟨rfl, hsupp ⟨dst, hdst⟩ (Walk.start_mem_support p)⟩
  | succ k ih =>
    have hget : (bfsReachAvoid I src forbid (k + 1)).getD dst false =
        (!decide (dst = forbid) &&
          ((bfsReachAvoid I src forbid k).getD dst false ||
            (List.range I.1).any fun z ↦
              (bfsReachAvoid I src forbid k).getD z false &&
                (SimpleGraph.encodeFinGraph I).getD (z * I.1 + dst) false)) := by
      rw [bfsReachAvoid, iterUnary_succ, bfsStepAvoid, List.getD_eq_getElem?_getD,
        List.getElem?_map, List.getElem?_range hdst]
      rfl
    rw [hget]
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, Bool.or_eq_true,
      List.any_eq_true, List.mem_range]
    constructor
    · rintro ⟨hne, hprev | ⟨z, hz, hreachz, hadj⟩⟩
      · obtain ⟨p, hlen, hsupp⟩ := (ih hdst).mp hprev
        exact ⟨p, hlen.trans (Nat.le_succ k), hsupp⟩
      · obtain ⟨q, hlen, hsupp⟩ := (ih hz).mp hreachz
        have hadjG : I.2.Adj ⟨z, hz⟩ ⟨dst, hdst⟩ := (adjBit_eq_true_iff I hz hdst).mp hadj
        refine ⟨q.concat hadjG, ?_, ?_⟩
        · rw [Walk.length_concat]; omega
        · intro w hw
          rw [Walk.support_concat, List.mem_append, List.mem_singleton] at hw
          rcases hw with hw | rfl
          · exact hsupp w hw
          · exact hne
    · rintro ⟨p, hlen, hsupp⟩
      refine ⟨hsupp ⟨dst, hdst⟩ (Walk.end_mem_support p), ?_⟩
      cases p using Walk.concatRec with
      | Hnil =>
        left
        exact (ih hsrc).mpr ⟨Walk.nil, Nat.zero_le k, hsupp⟩
      | @Hconcat _ z _ q hadj =>
        right
        rw [Walk.length_concat] at hlen
        refine ⟨z.1, z.2, (ih z.2).mpr ⟨q, by omega, fun w hw ↦ hsupp w ?_⟩,
          (adjBit_eq_true_iff I z.2 hdst).mpr hadj⟩
        rw [Walk.support_concat, List.mem_append]
        exact Or.inl hw

private lemma walk_length_le_of_fin {n : ℕ} {G : SimpleGraph (Fin n)} {u w : Fin n}
    (p : G.Walk u w) : ∃ q : G.Walk u w, q.length ≤ n ∧ ∀ z ∈ q.support, z ∈ p.support := by
  classical
  refine ⟨p.toPath, ?_, fun z hz ↦ p.support_toPath_subset_support hz⟩
  have hnodup : (p.toPath : G.Walk u w).support.Nodup := p.toPath.2.support_nodup
  have hcard : (p.toPath : G.Walk u w).support.length ≤ Fintype.card (Fin n) :=
    hnodup.length_le_card
  rw [Walk.length_support, Fintype.card_fin] at hcard
  omega

/-- Boolean decision procedure checking whether vertex `v < I.1` is NOT a cut vertex of `I.2`
via bounded-depth BFS reachability on `I.2` and `I.2 - {v}`. -/
noncomputable def isNotCutVertexBool (I : SimpleGraph.FinGraph) (v : ℕ) : Bool :=
  (List.range I.1).all fun u ↦
    decide (u = v) ||
      (List.range I.1).all fun w ↦
        decide (w = v) ||
          !((bfsReachAvoid I u I.1 I.1).getD w false) ||
            (bfsReachAvoid I u v I.1).getD w false

private lemma isNotCutVertexBool_eq_true_iff (I : SimpleGraph.FinGraph) {v : ℕ} (hv : v < I.1) :
    isNotCutVertexBool I v = true ↔ ¬I.2.IsCutVertex ⟨v, hv⟩ := by
  rw [isCutVertex_iff_exists_forall_walk_mem_support]
  simp only [isNotCutVertexBool, List.all_eq_true, List.mem_range, Bool.or_eq_true,
    decide_eq_true_eq, Bool.not_eq_true', not_exists, not_and, not_forall]
  constructor
  · intro hall u w huv hwv hreach
    have hu_branch := hall u.1 u.2
    have huv_ne : u.1 ≠ v := fun h ↦ huv (Fin.ext h)
    have hw_branch := hu_branch.resolve_left huv_ne w.1 w.2
    have hwv_ne : w.1 ≠ v := fun h ↦ hwv (Fin.ext h)
    obtain ⟨p₀⟩ := hreach
    obtain ⟨q₀, hq₀_len, _⟩ := walk_length_le_of_fin p₀
    have hreach_bfs : (bfsReachAvoid I u.1 I.1 I.1).getD w.1 false = true :=
      (bfsReachAvoid_getD_eq_true_iff I u.2 w.2 I.1 I.1).mpr
        ⟨q₀, hq₀_len, fun z _ ↦ Nat.ne_of_lt z.2⟩
    rcases hw_branch with (hwv_eq | hnot_reach) | havoid
    · exact absurd hwv_eq hwv_ne
    · exact absurd (hnot_reach.symm.trans hreach_bfs) Bool.false_ne_true
    · obtain ⟨p, _, hp_avoid⟩ := (bfsReachAvoid_getD_eq_true_iff I u.2 w.2 v I.1).mp havoid
      exact ⟨p, fun hvp ↦ hp_avoid ⟨v, hv⟩ hvp rfl⟩
  · intro hncut u hu
    by_cases huv : u = v
    · exact Or.inl huv
    · right
      intro w hw
      by_cases hwv : w = v
      · exact Or.inl (Or.inl hwv)
      · by_cases hreach_bfs : (bfsReachAvoid I u I.1 I.1).getD w false = true
        · right
          obtain ⟨p₀, _, _⟩ := (bfsReachAvoid_getD_eq_true_iff I hu hw I.1 I.1).mp hreach_bfs
          obtain ⟨p, hp⟩ := hncut ⟨u, hu⟩ ⟨w, hw⟩ (fun h ↦ huv (congrArg Fin.val h))
            (fun h ↦ hwv (congrArg Fin.val h)) ⟨p₀⟩
          obtain ⟨q, hq_len, hq_sub⟩ := walk_length_le_of_fin p
          exact (bfsReachAvoid_getD_eq_true_iff I hu hw v I.1).mpr
            ⟨q, hq_len, fun z hz hzv ↦ hp ((Fin.ext hzv : z = ⟨v, hv⟩) ▸ hq_sub z hz)⟩
        · refine Or.inl (Or.inr ?_)
          cases h : (bfsReachAvoid I u I.1 I.1).getD w false <;> simp_all

/-- Explicit deterministic algorithm counting the non-cut vertices of `I : SimpleGraph.FinGraph`.
On every block graph, this computes both `sn(I.2)` and `sh(I.2)` in polynomial time
(Corollary 28). -/
noncomputable def blockStressNumberAlgo (I : SimpleGraph.FinGraph) : ℕ :=
  ((List.range I.1).filter fun v ↦ isNotCutVertexBool I v).length

private lemma blockStressNumberAlgo_eq_sub_cutVertices (I : SimpleGraph.FinGraph) :
    blockStressNumberAlgo I = Nat.card (Fin I.1) - {v : Fin I.1 | I.2.IsCutVertex v}.ncard := by
  classical
  have hncard :
      blockStressNumberAlgo I = ({v : Fin I.1 | I.2.IsCutVertex v}ᶜ).ncard := by
    rw [blockStressNumberAlgo, Set.ncard_eq_toFinset_card']
    have hcard :
        ((List.range I.1).filter fun v ↦ isNotCutVertexBool I v).length =
          (Finset.univ.filter fun v : Fin I.1 ↦ ¬I.2.IsCutVertex v).card := by
      rw [← List.toFinset_card_of_nodup ((List.nodup_range).filter _)]
      refine Finset.card_bij (fun (v : ℕ) (hv : v ∈ ((List.range I.1).filter fun v ↦
            isNotCutVertexBool I v).toFinset) ↦
          ⟨v, List.mem_range.mp (List.mem_filter.mp (List.mem_toFinset.mp hv)).1⟩) ?_ ?_ ?_
      · intro v hv
        have hfv := List.mem_filter.mp (List.mem_toFinset.mp hv)
        have hvlt := List.mem_range.mp hfv.1
        simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        exact (isNotCutVertexBool_eq_true_iff I hvlt).mp hfv.2
      · intro v₁ _ v₂ _ h
        exact congrArg Fin.val h
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        refine ⟨v.1, List.mem_toFinset.mpr (List.mem_filter.mpr ⟨List.mem_range.mpr v.2, ?_⟩),
          Fin.ext rfl⟩
        exact (isNotCutVertexBool_eq_true_iff I v.2).mpr hv
    rw [hcard]
    congr 1
    ext v
    simp
  rw [hncard, Set.ncard_compl]

/-- **Corollary 28 (correctness on block graphs)**: for every `I : SimpleGraph.FinGraph` whose
underlying graph `I.2` is a block graph, `blockStressNumberAlgo I` equals both `stressNumber I.2`
and `stressHullNumber I.2`. -/
theorem blockStressNumberAlgo_eq_of_isBlockGraph (I : SimpleGraph.FinGraph)
    (hI : IsBlockGraph I.2) :
    blockStressNumberAlgo I = stressNumber I.2 ∧
      blockStressNumberAlgo I = stressHullNumber I.2 := by
  rw [blockStressNumberAlgo_eq_sub_cutVertices I]
  exact ⟨(IsBlockGraph.stressNumber_eq_sub_cutVertices hI).symm,
    (IsBlockGraph.stressHullNumber_eq_sub_cutVertices hI).symm⟩

section BlockPolyTime

variable {α αΓ : Type} {ea : α → List αΓ}

private lemma bg_bfsStepAvoid :
    ComputableInPolyTime
      (encodeProdList
        (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit)
        (id : List Bool → List Bool))
      (id : List Bool → List Bool) bfsStepAvoid := by
  let enc0 := encodeProdList
    (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit)
    (id : List Bool → List Bool)
  let encW := encodeProdList enc0 unaryUnit
  let encZ := encodeProdList encW unaryUnit
  have hI0 : ComputableInPolyTime enc0 SimpleGraph.encodeFinGraph
      (fun p : ((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool ↦ p.1.1.1) :=
    sb_fst.comp (sb_fst.comp sb_fst)
  have hn0 := hI0.comp sb_numVertices
  have hIW : ComputableInPolyTime encW SimpleGraph.encodeFinGraph
      (fun q : (((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ ↦ q.1.1.1.1) := sb_fst.comp hI0
  have hnW : ComputableInPolyTime encW unaryUnit
      (fun q : (((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ ↦ q.1.1.1.1.1) := sb_fst.comp hn0
  have hforbW : ComputableInPolyTime encW unaryUnit
      (fun q : (((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ ↦ q.1.1.1.2) :=
    sb_fst.comp (sb_fst.comp (sb_fst.comp sb_snd))
  have hstW : ComputableInPolyTime encW (id : List Bool → List Bool)
      (fun q : (((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ ↦ q.1.2) := sb_fst.comp sb_snd
  have hwW : ComputableInPolyTime encW unaryUnit
      (fun q : (((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ ↦ q.2) := sb_snd
  have hbitsZ : ComputableInPolyTime encZ (id : List Bool → List Bool)
      (fun r : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ) × ℕ ↦
        SimpleGraph.encodeFinGraph r.1.1.1.1.1) := (sb_fst.comp hIW).comp sb_graphBits
  have hnZ : ComputableInPolyTime encZ unaryUnit
      (fun r : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ) × ℕ ↦ r.1.1.1.1.1.1) :=
    sb_fst.comp hnW
  have hstZ : ComputableInPolyTime encZ (id : List Bool → List Bool)
      (fun r : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ) × ℕ ↦ r.1.1.2) :=
    sb_fst.comp hstW
  have hwZ : ComputableInPolyTime encZ unaryUnit
      (fun r : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ) × ℕ ↦ r.1.2) :=
    sb_fst.comp hwW
  have hzZ : ComputableInPolyTime encZ unaryUnit
      (fun r : ((((SimpleGraph.FinGraph × ℕ) × ℕ) × List Bool) × ℕ) × ℕ ↦ r.2) := sb_snd
  have hadjZ := sb_getD hbitsZ (sb_add (sb_mul hzZ hnZ) hwZ)
  have hexZ := hnW.exists_lt ((sb_getD hstZ hzZ).and hadjZ)
  exact hn0.build_bool_list ((sb_eq hwW hforbW).not.and ((sb_getD hstW hwW).or hexZ))

private lemma bg_bfsReachAvoid [Finite αΓ] {fI : α → SimpleGraph.FinGraph}
    {fsrc fforb fsteps : α → ℕ}
    (hI : ComputableInPolyTime ea SimpleGraph.encodeFinGraph fI)
    (hsrc : ComputableInPolyTime ea unaryUnit fsrc)
    (hforb : ComputableInPolyTime ea unaryUnit fforb)
    (hsteps : ComputableInPolyTime ea unaryUnit fsteps) :
    ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ bfsReachAvoid (fI x) (fsrc x) (fforb x) (fsteps x)) := by
  let encW := encodeProdList ea unaryUnit
  have hinit : ComputableInPolyTime ea (id : List Bool → List Bool)
      (fun x ↦ bfsInitAvoid (fI x) (fsrc x) (fforb x)) := by
    have hn := hI.comp sb_numVertices
    have hw : ComputableInPolyTime encW unaryUnit (fun r : α × ℕ ↦ r.2) := sb_snd
    exact hn.build_bool_list
      ((sb_eq hw (sb_fst.comp hsrc)).and (sb_eq hw (sb_fst.comp hforb)).not)
  have hstep' : ComputableInPolyTime
      (encodeProdList (encodeProdList ea unaryUnit) (id : List Bool → List Bool))
      (id : List Bool → List Bool)
      (fun p : (α × ℕ) × List Bool ↦ bfsStepAvoid (((fI p.1.1, fforb p.1.1), p.1.2), p.2)) :=
    ComputableInPolyTime.comp
      (eb := encodeProdList
        (encodeProdList (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) unaryUnit)
        (id : List Bool → List Bool))
      ((((sb_fst.comp sb_fst).comp hI).prodMk ((sb_fst.comp sb_fst).comp hforb)).prodMk
        (sb_fst.comp sb_snd) |>.prodMk sb_snd)
      bg_bfsStepAvoid
  have hiter_eq : ∀ (x : α) (j : ℕ),
      iterUnary (fun p : (α × ℕ) × List Bool ↦
          bfsStepAvoid (((fI p.1.1, fforb p.1.1), p.1.2), p.2))
        (fun y ↦ bfsInitAvoid (fI y) (fsrc y) (fforb y)) x j =
      bfsReachAvoid (fI x) (fsrc x) (fforb x) j := by
    intro x j
    induction j with
    | zero => simp only [bfsReachAvoid, iterUnary_zero]
    | succ k ih =>
      rw [iterUnary_succ, ih]
      simp only [bfsReachAvoid, iterUnary_succ]
  obtain ⟨B, hB⟩ := (hI.comp sb_numVertices).exists_output_length_poly
  exact (hsteps.iterate_unary hinit hstep' B fun x j _ ↦ by
    rw [hiter_eq x j, length_bfsReachAvoid]
    simpa [length_unaryUnit] using hB x).of_eq fun x ↦ hiter_eq x (fsteps x)

private lemma bg_isNotCutVertexBool :
    ComputableInPolyTime (encodeProdList SimpleGraph.encodeFinGraph unaryUnit) encodeBool
      (fun p : SimpleGraph.FinGraph × ℕ ↦ isNotCutVertexBool p.1 p.2) := by
  let encV := encodeProdList SimpleGraph.encodeFinGraph unaryUnit
  let encU := encodeProdList encV unaryUnit
  let encW := encodeProdList encU unaryUnit
  have hIV : ComputableInPolyTime encV SimpleGraph.encodeFinGraph
      (fun p : SimpleGraph.FinGraph × ℕ ↦ p.1) := sb_fst
  have hnV : ComputableInPolyTime encV unaryUnit (fun p : SimpleGraph.FinGraph × ℕ ↦ p.1.1) :=
    hIV.comp sb_numVertices
  have hIU : ComputableInPolyTime encU SimpleGraph.encodeFinGraph
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.1.1) := sb_fst.comp hIV
  have hnU : ComputableInPolyTime encU unaryUnit
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.1.1.1) := sb_fst.comp hnV
  have hvU : ComputableInPolyTime encU unaryUnit
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.1.2) := sb_fst.comp sb_snd
  have huU : ComputableInPolyTime encU unaryUnit
      (fun q : (SimpleGraph.FinGraph × ℕ) × ℕ ↦ q.2) := sb_snd
  have hIW : ComputableInPolyTime encW SimpleGraph.encodeFinGraph
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ r.1.1.1) := sb_fst.comp hIU
  have hnW : ComputableInPolyTime encW unaryUnit
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ r.1.1.1.1) := sb_fst.comp hnU
  have hvW : ComputableInPolyTime encW unaryUnit
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ r.1.1.2) := sb_fst.comp hvU
  have huW : ComputableInPolyTime encW unaryUnit
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ r.1.2) := sb_fst.comp huU
  have hwW : ComputableInPolyTime encW unaryUnit
      (fun r : ((SimpleGraph.FinGraph × ℕ) × ℕ) × ℕ ↦ r.2) := sb_snd
  have hbfs_all := bg_bfsReachAvoid hIW huW hnW hnW
  have hbfs_avoid := bg_bfsReachAvoid hIW huW hvW hnW
  have hallW := hnU.forall_lt
    (((sb_eq hwW hvW).or (sb_getD hbfs_all hwW).not).or (sb_getD hbfs_avoid hwW))
  exact (hnV.forall_lt ((sb_eq huU hvU).or hallW)).of_eq fun _ ↦ rfl

end BlockPolyTime

/-- **Corollary 28 (polynomial-time computability)**: `blockStressNumberAlgo` is computable in
deterministic polynomial time over `SimpleGraph.encodeFinGraph`. -/
theorem computableInPolyTime_blockStressNumberAlgo :
    Computability.ComputableInPolyTime SimpleGraph.encodeFinGraph Computability.unaryUnit
      blockStressNumberAlgo :=
  sb_numVertices.count_lt bg_isNotCutVertexBool

end BlockAlgorithm

end Papers.arxiv_2502_09153
