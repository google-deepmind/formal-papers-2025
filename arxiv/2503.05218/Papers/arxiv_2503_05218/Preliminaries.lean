module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Guo, Klas Markström, "Density
   Conditions for k Vertex‐Disjoint Triangles in Tripartite Graphs", arXiv:2503.05218v1,
   https://arxiv.org/abs/2503.05218, DOI: https://doi.org/10.1002/jgt.70079. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.ExtremalGraphTheory.CliqueJoin
public import PaperLib.Combinatorics.HypergraphRegularity.MultipartiteThreshold
public import PaperLib.Combinatorics.SimpleGraph.BipartiteMatching
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Data.Sym.Sym2
public import Papers.arxiv_2503_05218.Defs

import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Data.Set.Card
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Preliminaries for $k$ Vertex-Disjoint Triangles in Tripartite Graphs

This module formalizes the preliminary lemmas, propositions, conjectures, and open problem from
Sections 1 and 2 of Mingyang Guo and Klas Markström, *Density conditions for $k$ vertex-disjoint
triangles in tripartite graphs* (`arXiv:2503.05218v1`, DOI `10.1002/jgt.70079`), proved strictly
under standard Lean axioms.

## Main declarations

- `aharoni_howard_balanced_partite_matching`, `aharoni_howard_balanced_partite_matching_tight`:
  `Lemma 2.2` (Aharoni--Howard 2017, Observation 1.9; `arxiv.tex:202-205`) and
  its tightness construction on `Fin r × Fin n`.
- `exists_deleteEdges_cliqueFree_of_intersecting_triangles`:
  `Lemma 2.3` (`arxiv.tex:216-233`), deleting at most `2` edges per
  bipartition and `E(T)` to eliminate all triangles via König's theorem
  (`SimpleGraph.exists_isMatching_and_isVertexCover_between`).
- `isKNCyclic_of_ordered_ineqs`: `Proposition 2.4` (`arxiv.tex:238-261`).
- `isKNCyclic_iff_isKNCyclicPrime`: `Proposition 2.5` (`arxiv.tex:290-299`).
- `LinearThresholdDisjointTrianglesConjecture`: `Conjecture 1.1` (`arxiv.tex:130-132`).
- `GuaranteesMultipartiteCliquePacking`, `MultipartiteCliquePackingThresholdProblem`: `Problem 1.1`
  (`arxiv.tex:152-154`) stated via `SimpleGraph.IsMultipartiteWith` and `SimpleGraph.cliqueUnion`,
  together with basic bounds and boundary evaluations.

## Source correspondence

- `arxiv.tex:130-132`: `LinearThresholdDisjointTrianglesConjecture`
- `arxiv.tex:152-154`: `MultipartiteCliquePackingThresholdProblem`
- `arxiv.tex:202-205`: `aharoni_howard_balanced_partite_matching`,
  `aharoni_howard_balanced_partite_matching_tight`
- `arxiv.tex:216-233`: `exists_deleteEdges_cliqueFree_of_intersecting_triangles`
- `arxiv.tex:238-261`: `isKNCyclic_of_ordered_ineqs`
- `arxiv.tex:290-299`: `isKNCyclic_iff_isKNCyclicPrime`
-/

public section

namespace Papers.arxiv_2503_05218

open Finset

section AharoniHoward

/-- Aharoni--Howard matching lemma: an `n`-balanced `r`-partite `r`-uniform hypergraph with
strictly more than `(k - 1) * n ^ (r - 1)` hyperedges has matching number at least `k`. -/
theorem aharoni_howard_balanced_partite_matching
    {V : Type*} {H : Hypergraph V} {r n k : ℕ}
    (hr : 1 ≤ r) (hn : 1 ≤ n)
    (hbal : IsBalancedPartite H r n)
    (hedges : (k - 1) * n ^ (r - 1) < H.edgeSet.ncard) :
    (k : ℕ∞) ≤ H.matchingNum := by
  classical
  rcases Nat.eq_zero_or_pos k with rfl | hkpos
  · exact bot_le
  have : NeZero n := ⟨by omega⟩
  obtain ⟨P, hdisj, hunion, hcard, hmem⟩ := (isBalancedPartite_def H r n).mp hbal
  have hEfin : H.edgeSet.Finite := H.finite_edgeSet_of_finite_vertexSet hbal.finite_vertexSet
  let Efin : Finset (Set V) := hEfin.toFinset
  have hEcard : Efin.card = H.edgeSet.ncard :=
    (Set.ncard_eq_toFinset_card H.edgeSet hEfin).symm
  have hpi : ∀ i : Fin r, Fintype.card (P i) = Fintype.card (ZMod n) := fun i ↦ by
    simp [hcard i, ZMod.card n]
  let π : ∀ i : Fin r, P i ≃ ZMod n := fun i ↦ Classical.choice (Fintype.card_eq.mp (hpi i))
  let vtx (e : Set V) (he : e ∈ H.edgeSet) (i : Fin r) : V := (hmem e he i).choose
  have hvtx_mem : ∀ e he i, vtx e he i ∈ e ∧ vtx e he i ∈ (P i : Set V) :=
    fun e he i ↦ (hmem e he i).choose_spec.1
  have hvtx_uniq : ∀ e he i v, v ∈ e → v ∈ (P i : Set V) → v = vtx e he i :=
    fun e he i v hve hvP ↦ (hmem e he i).choose_spec.2 v ⟨hve, hvP⟩
  let coord (e : Set V) (he : e ∈ H.edgeSet) : Fin r → ZMod n :=
    fun i ↦ π i ⟨vtx e he i, Finset.mem_coe.mp (hvtx_mem e he i).2⟩
  have coord_inj : ∀ {e₁ e₂} (he₁ : e₁ ∈ H.edgeSet) (he₂ : e₂ ∈ H.edgeSet),
      coord e₁ he₁ = coord e₂ he₂ → e₁ = e₂ := by
    intro e₁ e₂ he₁ he₂ hceq
    have hsub : ∀ {a b} (ha : a ∈ H.edgeSet) (hb : b ∈ H.edgeSet),
        coord a ha = coord b hb → a ⊆ b := by
      intro a b ha hb heq v hva
      have hvV : v ∈ H.vertexSet := H.mem_vertexSet_of_mem_edgeSet ha hva
      rw [← hunion] at hvV
      obtain ⟨i, hvPi⟩ := Set.mem_iUnion.mp hvV
      have h1 : v = vtx a ha i := hvtx_uniq a ha i v hva hvPi
      have hci : coord a ha i = coord b hb i := congrFun heq i
      have h2 : vtx a ha i = vtx b hb i :=
        congrArg Subtype.val ((π i).injective hci)
      rw [h1, h2]
      exact (hvtx_mem b hb i).1
    exact Set.Subset.antisymm (hsub he₁ he₂ hceq) (hsub he₂ he₁ hceq.symm)
  let shiftClass (f : Fin r → ZMod n) : Fin (r - 1) → ZMod n :=
    fun j ↦ f ⟨j.1 + 1, by omega⟩ - f ⟨0, by omega⟩
  let g : Set V → Fin (r - 1) → ZMod n :=
    fun e ↦ if he : e ∈ H.edgeSet then shiftClass (coord e he) else 0
  let Tgt : Finset (Fin (r - 1) → ZMod n) := Finset.univ
  have hTcard : Tgt.card = n ^ (r - 1) := by
    simp [Tgt, ZMod.card n]
  have hlt : Tgt.card * (k - 1) < Efin.card := by
    rw [hTcard, hEcard, mul_comm]
    exact hedges
  obtain ⟨s, _, hs⟩ := Finset.exists_lt_card_fiber_of_mul_lt_card_of_maps_to
    (fun _ _ ↦ Finset.mem_univ _) hlt
  let Mfin : Finset (Set V) := Efin.filter (fun e ↦ g e = s)
  have hkM : k ≤ Mfin.card := by
    have hs' : k - 1 < Mfin.card := hs
    omega
  have hM : H.IsMatching (Mfin : Set (Set V)) := by
    rw [Hypergraph.isMatching_iff]
    refine ⟨fun e he ↦ hEfin.mem_toFinset.mp (Finset.mem_filter.mp he).1, ?_⟩
    intro e₁ he₁ e₂ he₂ hne
    by_contra hndisj
    obtain ⟨v, hv₁, hv₂⟩ := Set.not_disjoint_iff.mp hndisj
    have he₁M := Finset.mem_filter.mp (Finset.mem_coe.mp he₁)
    have he₂M := Finset.mem_filter.mp (Finset.mem_coe.mp he₂)
    have he₁H : e₁ ∈ H.edgeSet := hEfin.mem_toFinset.mp he₁M.1
    have he₂H : e₂ ∈ H.edgeSet := hEfin.mem_toFinset.mp he₂M.1
    have hshift : shiftClass (coord e₁ he₁H) = shiftClass (coord e₂ he₂H) := by
      have hg1 : g e₁ = s := he₁M.2
      have hg2 : g e₂ = s := he₂M.2
      simp only [g, he₁H, he₂H, dite_true] at hg1 hg2
      exact hg1.trans hg2.symm
    have hvV : v ∈ H.vertexSet := H.mem_vertexSet_of_mem_edgeSet he₁H hv₁
    rw [← hunion] at hvV
    obtain ⟨i, hvPi⟩ := Set.mem_iUnion.mp hvV
    have hvi1 : v = vtx e₁ he₁H i := hvtx_uniq e₁ he₁H i v hv₁ hvPi
    have hvi2 : v = vtx e₂ he₂H i := hvtx_uniq e₂ he₂H i v hv₂ hvPi
    have hci : coord e₁ he₁H i = coord e₂ he₂H i := by
      simp only [coord, ← hvi1, ← hvi2]
    have hc0 : coord e₁ he₁H ⟨0, by omega⟩ = coord e₂ he₂H ⟨0, by omega⟩ := by
      by_cases hi0 : i.1 = 0
      · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi0
        exact hieq ▸ hci
      · let j : Fin (r - 1) := ⟨i.1 - 1, by omega⟩
        have hj : shiftClass (coord e₁ he₁H) j = shiftClass (coord e₂ he₂H) j :=
          congrFun hshift j
        have hi_eq : (⟨j.1 + 1, by omega⟩ : Fin r) = i := Fin.ext (by dsimp [j]; omega)
        dsimp [shiftClass] at hj
        rw [hi_eq, hci] at hj
        exact sub_right_inj.mp hj
    have hceq : coord e₁ he₁H = coord e₂ he₂H := by
      funext i'
      by_cases hi0 : i'.1 = 0
      · have hieq : i' = ⟨0, by omega⟩ := Fin.ext hi0
        exact hieq ▸ hc0
      · let j' : Fin (r - 1) := ⟨i'.1 - 1, by omega⟩
        have hj' : shiftClass (coord e₁ he₁H) j' = shiftClass (coord e₂ he₂H) j' :=
          congrFun hshift j'
        have hi_eq : (⟨j'.1 + 1, by omega⟩ : Fin r) = i' := Fin.ext (by dsimp [j']; omega)
        dsimp [shiftClass] at hj'
        rw [hi_eq, hc0] at hj'
        exact sub_left_inj.mp hj'
    exact hne (coord_inj he₁H he₂H hceq)
  calc
    (k : ℕ∞) ≤ (Mfin.card : ℕ∞) := Nat.cast_le.mpr hkM
    _ = (Mfin : Set (Set V)).encard := (Set.encard_coe_eq_coe_finsetCard Mfin).symm
    _ ≤ H.matchingNum := hM.encard_le_matchingNum

/-- Tightness of the Aharoni--Howard matching bound: for all `1 ≤ r` and `1 ≤ k ≤ n + 1`,
there exists an `n`-balanced `r`-partite hypergraph on `Fin r × Fin n` with `(k - 1) * n ^ (r - 1)`
hyperedges and matching number `k - 1`. -/
theorem aharoni_howard_balanced_partite_matching_tight
    {r n k : ℕ} (hr : 1 ≤ r) (hk1 : 1 ≤ k) (hkn : k ≤ n + 1) :
    ∃ H : Hypergraph (Fin r × Fin n),
      IsBalancedPartite H r n ∧
      H.edgeSet.ncard = (k - 1) * n ^ (r - 1) ∧
      H.matchingNum = ((k - 1 : ℕ) : ℕ∞) := by
  classical
  let toEdge (f : Fin r → Fin n) : Set (Fin r × Fin n) := Set.range (fun i ↦ (i, f i))
  have toEdge_inj : Function.Injective toEdge := by
    intro f₁ f₂ heq
    funext i
    have hi : (i, f₁ i) ∈ toEdge f₂ := by
      rw [← heq]
      exact ⟨i, rfl⟩
    obtain ⟨j, hj⟩ := hi
    have hji : j = i := (Prod.ext_iff.mp hj).1
    subst hji
    exact (Prod.ext_iff.mp hj).2.symm
  let H : Hypergraph (Fin r × Fin n) :=
    { vertexSet := Set.univ
      edgeSet := {e | ∃ f : Fin r → Fin n, (f ⟨0, by omega⟩).1 < k - 1 ∧ e = toEdge f}
      subset_vertexSet_of_mem_edgeSet' := fun _ _ ↦ Set.subset_univ _ }
  let P : Fin r → Finset (Fin r × Fin n) :=
    fun i ↦ Finset.univ.map ⟨fun x : Fin n ↦ (i, x), fun _ _ h ↦ (Prod.ext_iff.mp h).2⟩
  have hbal : IsBalancedPartite H r n := by
    rw [isBalancedPartite_def]
    refine ⟨P, ?_, ?_, ?_, ?_⟩
    · intro i j hij
      rw [Function.onFun, Finset.disjoint_left]
      rintro ⟨i', x⟩ hi' hj'
      obtain ⟨a, _, ha⟩ := Finset.mem_map.mp hi'
      obtain ⟨b, _, hb⟩ := Finset.mem_map.mp hj'
      have ha1 : i = i' := (Prod.ext_iff.mp ha).1
      have hb1 : j = i' := (Prod.ext_iff.mp hb).1
      exact hij (ha1.trans hb1.symm)
    · ext ⟨i, x⟩
      simp only [Set.mem_iUnion, Finset.mem_coe, P, Finset.mem_map, Finset.mem_univ, true_and]
      exact ⟨fun _ ↦ Set.mem_univ _, fun _ ↦ ⟨i, x, rfl⟩⟩
    · intro i
      simp [P]
    · rintro e ⟨f, _, rfl⟩ i
      refine ⟨(i, f i), ⟨⟨i, rfl⟩, Finset.mem_coe.mpr (Finset.mem_map.mpr
        ⟨f i, Finset.mem_univ _, rfl⟩)⟩, ?_⟩
      rintro ⟨j, y⟩ ⟨⟨i', hi'⟩, hjP⟩
      obtain ⟨x, _, hx⟩ := Finset.mem_map.mp (Finset.mem_coe.mp hjP)
      have hij : i = j := (Prod.ext_iff.mp hx).1
      have hi'j : i' = j := (Prod.ext_iff.mp hi').1
      subst hij
      subst hi'j
      exact hi'.symm
  let S : Finset (Fin r → Fin n) :=
    Finset.univ.filter (fun f ↦ (f ⟨0, by omega⟩).1 < k - 1)
  have hEeq : H.edgeSet = toEdge '' (S : Set (Fin r → Fin n)) := by
    ext e
    simp only [H, Set.mem_ofPred_eq, Set.mem_image, Finset.mem_coe, S, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨f, hf, he⟩ ↦ ⟨f, hf, he.symm⟩, fun ⟨f, hf, he⟩ ↦ ⟨f, hf, he.symm⟩⟩
  let eqv : (Fin r → Fin n) ≃ Fin n × (Fin (r - 1) → Fin n) :=
    { toFun := fun f ↦ (f ⟨0, by omega⟩, fun j ↦ f ⟨j.1 + 1, by omega⟩)
      invFun := fun p i ↦ if hi : i.1 = 0 then p.1 else p.2 ⟨i.1 - 1, by omega⟩
      left_inv := fun f ↦ by
        funext i
        by_cases hi : i.1 = 0
        · have hieq : i = ⟨0, by omega⟩ := Fin.ext hi
          dsimp
          split_ifs
          rw [hieq]
        · have hieq : (⟨i.1 - 1 + 1, by omega⟩ : Fin r) = i := Fin.ext (by dsimp; omega)
          dsimp
          split_ifs
          rw [hieq]
      right_inv := fun p ↦ by
        ext
        · simp
        · simp }
  let L : Finset (Fin n) := Finset.univ.filter (fun x : Fin n ↦ x.1 < k - 1)
  have hLcard : L.card = k - 1 := by
    let ι : Fin (k - 1) ↪ L :=
      ⟨fun a ↦ ⟨Fin.castLE (by omega) a, by simp [L]⟩, fun a b hab ↦ by
        exact Fin.ext (by simpa using congrArg (fun z : L ↦ z.1.1) hab)⟩
    have hsurj : Function.Surjective ι := by
      rintro ⟨x, hx⟩
      have hxlt : x.1 < k - 1 := (Finset.mem_filter.mp hx).2
      refine ⟨⟨x.1, hxlt⟩, Subtype.ext (Fin.ext rfl)⟩
    have hcard_eq : Fintype.card (Fin (k - 1)) = Fintype.card L :=
      Fintype.card_of_bijective ⟨ι.injective, hsurj⟩
    simpa using hcard_eq.symm
  have hS_img : S.map eqv.toEmbedding = L ×ˢ (Finset.univ : Finset (Fin (r - 1) → Fin n)) := by
    ext ⟨x, g⟩
    dsimp only [L]
    rw [Finset.mem_map, Finset.mem_product, Finset.mem_filter]
    constructor
    · rintro ⟨f, hf, heq⟩
      have hf' : (f ⟨0, by omega⟩).1 < k - 1 := (Finset.mem_filter.mp hf).2
      have hx : f ⟨0, by omega⟩ = x := congrArg Prod.fst heq
      rw [← hx]
      exact ⟨⟨Finset.mem_univ _, hf'⟩, Finset.mem_univ _⟩
    · rintro ⟨⟨_, hx⟩, _⟩
      refine ⟨eqv.symm (x, g), ?_, eqv.apply_symm_apply _⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa [eqv] using hx⟩
  have hEcard : H.edgeSet.ncard = (k - 1) * n ^ (r - 1) := by
    rw [hEeq, Set.ncard_image_of_injective _ toEdge_inj, Set.ncard_coe_finset]
    have hmap := congrArg Finset.card hS_img
    rw [Finset.card_map, Finset.card_product, hLcard, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin, Fintype.card_fin] at hmap
    exact hmap
  have hnu_le : H.matchingNum ≤ ((k - 1 : ℕ) : ℕ∞) := by
    rw [Hypergraph.matchingNum_def]
    refine sSup_le ?_
    rintro _ ⟨M, hM, rfl⟩
    have hMfin : M.Finite := Set.toFinite M
    have hex : ∀ e : hMfin.toFinset,
        ∃ a : Fin (k - 1), (⟨0, by omega⟩, Fin.castLE (by omega) a) ∈ e.1 := by
      intro e
      obtain ⟨f, hf, heq⟩ := hM.1 (hMfin.mem_toFinset.mp e.2)
      refine ⟨⟨(f ⟨0, by omega⟩).1, hf⟩, ?_⟩
      rw [heq]
      refine ⟨⟨0, by omega⟩, Prod.ext rfl (Fin.ext rfl)⟩
    choose φ hφ using hex
    have hφ_inj : Function.Injective φ := by
      intro e₁ e₂ heq
      by_contra hne
      have hdisj := hM.2 (hMfin.mem_toFinset.mp e₁.2) (hMfin.mem_toFinset.mp e₂.2)
        (Subtype.coe_ne_coe.mpr hne)
      have h1 := hφ e₁
      have h2 := hφ e₂
      rw [heq] at h1
      exact Set.disjoint_left.mp hdisj h1 h2
    have hcard_le : hMfin.toFinset.card ≤ k - 1 := by
      simpa using Fintype.card_le_of_injective φ hφ_inj
    rw [hMfin.encard_eq_coe_toFinset_card, Nat.cast_le]
    exact hcard_le
  have hnu_ge : ((k - 1 : ℕ) : ℕ∞) ≤ H.matchingNum := by
    let mkConst (a : Fin (k - 1)) : Set (Fin r × Fin n) :=
      toEdge (fun _ ↦ Fin.castLE (by omega) a)
    have hmk_inj : Function.Injective mkConst := by
      intro a b hab
      have hmem : (⟨0, by omega⟩, Fin.castLE (by omega) a) ∈ mkConst b := by
        rw [← hab]
        exact ⟨⟨0, by omega⟩, rfl⟩
      obtain ⟨i, hi⟩ := hmem
      have hval := congrArg Fin.val (Prod.ext_iff.mp hi).2
      exact Fin.ext hval.symm
    let M₀ : Finset (Set (Fin r × Fin n)) := Finset.univ.image mkConst
    have hM₀ : H.IsMatching (M₀ : Set (Set (Fin r × Fin n))) := by
      rw [Hypergraph.isMatching_iff]
      refine ⟨?_, ?_⟩
      · intro e he
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
        exact ⟨fun _ ↦ Fin.castLE (by omega) a, a.isLt, rfl⟩
      · intro e₁ he₁ e₂ he₂ hne
        obtain ⟨a, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₁)
        obtain ⟨b, _, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he₂)
        rw [Set.disjoint_left]
        rintro ⟨i, x⟩ ⟨j₁, hj₁⟩ ⟨j₂, hj₂⟩
        have ha : Fin.castLE (by omega) a = x := (Prod.ext_iff.mp hj₁).2
        have hb : Fin.castLE (by omega) b = x := (Prod.ext_iff.mp hj₂).2
        have hab : a = b := Fin.ext (by simpa using congrArg Fin.val (ha.trans hb.symm))
        subst hab
        exact hne rfl
    have hM₀_card : M₀.card = k - 1 := by
      rw [Finset.card_image_of_injective _ hmk_inj, Finset.card_univ, Fintype.card_fin]
    calc
      ((k - 1 : ℕ) : ℕ∞) = (M₀.card : ℕ∞) := by rw [hM₀_card]
      _ = (M₀ : Set (Set (Fin r × Fin n))).encard :=
        (Set.encard_coe_eq_coe_finsetCard M₀).symm
      _ ≤ H.matchingNum := hM₀.encard_le_matchingNum
  exact ⟨H, hbal, hEcard, le_antisymm hnu_le hnu_ge⟩

end AharoniHoward

section IntersectingTriangles

private lemma exists_between_matching_cover
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {T : Finset V} {v : V}
    (hseen : ∀ M : G.Subgraph, M.IsMatching → Disjoint M.verts (T : Set V) →
      (∀ x y, M.Adj x y → EdgeSeesVertex G x y v) → M.edgeSet.ncard ≤ 2) :
    ∃ (M : (G.between ((G.crossNeighbors B v \ T : Finset V) : Set V)
        ((G.crossNeighbors C v \ T : Finset V) : Set V)).Subgraph)
      (X : Finset V),
      M.IsMatching ∧
      X ⊆ (G.crossNeighbors B v \ T) ∪ (G.crossNeighbors C v \ T) ∧
      (∀ u ∈ G.crossNeighbors B v \ T, ∀ w ∈ G.crossNeighbors C v \ T,
        G.Adj u w → u ∈ X ∨ w ∈ X) ∧
      M.edgeSet.ncard = X.card ∧ X.card ≤ 2 := by
  classical
  let L := G.crossNeighbors B v \ T
  let R := G.crossNeighbors C v \ T
  have hBC : Disjoint B C := ((SimpleGraph.isTripartiteWith_iff G A B C).mp hG).2.2.1
  have hLR : Disjoint L R :=
    hBC.mono ((Finset.sdiff_subset).trans (Finset.filter_subset _ _))
      ((Finset.sdiff_subset).trans (Finset.filter_subset _ _))
  obtain ⟨M, X, hM, hXsub, hXcov, _, _, hMeq, _⟩ :=
    SimpleGraph.exists_isMatching_and_isVertexCover_between G hLR
  have hle : (G.between (L : Set V) (R : Set V)) ≤ G := fun _ _ h ↦ h.1
  let M' : G.Subgraph := M.map (SimpleGraph.Hom.ofLE hle)
  have hM' : M'.IsMatching := hM.map_ofLE hle
  have hverts : M'.verts = M.verts := by simp [M']
  have hM'_disj : Disjoint M'.verts (T : Set V) := by
    rw [hverts, Set.disjoint_left]
    intro u hu huT
    obtain ⟨w, hw⟩ := hM hu
    have hadj : (G.between (L : Set V) (R : Set V)).Adj u w := M.adj_sub hw.1
    rw [SimpleGraph.between_adj] at hadj
    rcases hadj.2 with ⟨huL, _⟩ | ⟨huR, _⟩
    · exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp huL)).2 huT
    · exact (Finset.mem_sdiff.mp (Finset.mem_coe.mp huR)).2 huT
  have hM'_sees : ∀ x y, M'.Adj x y → EdgeSeesVertex G x y v := by
    intro x y hxy
    simp only [M', SimpleGraph.Subgraph.map_adj, SimpleGraph.Hom.coe_ofLE] at hxy
    obtain ⟨a, b, hab, rfl, rfl⟩ := hxy
    have hadj := M.adj_sub hab
    rw [SimpleGraph.between_adj] at hadj
    have hnb : ∀ z, z ∈ L ∨ z ∈ R → G.Adj z v := by
      intro z hz
      rcases hz with hzL | hzR
      · exact ((SimpleGraph.mem_crossNeighbors_iff G B v z).mp
          (Finset.mem_sdiff.mp hzL).1).2.symm
      · exact ((SimpleGraph.mem_crossNeighbors_iff G C v z).mp
          (Finset.mem_sdiff.mp hzR).1).2.symm
    have haLR : a ∈ L ∨ a ∈ R := by
      rcases hadj.2 with ⟨h1, _⟩ | ⟨h1, _⟩ <;> [exact Or.inl h1; exact Or.inr h1]
    have hbLR : b ∈ L ∨ b ∈ R := by
      rcases hadj.2 with ⟨_, h2⟩ | ⟨_, h2⟩ <;> [exact Or.inr h2; exact Or.inl h2]
    exact (edgeSeesVertex_iff G a b v).mpr ⟨hadj.1, hnb a haLR, hnb b hbLR⟩
  have hMeq' : M'.edgeSet.ncard = M.edgeSet.ncard := by
    have hset : M'.edgeSet = M.edgeSet := by
      ext e
      induction e using Sym2.ind with
      | _ x y =>
        simp [M', SimpleGraph.Subgraph.mem_edgeSet]
    rw [hset]
  have hcard2 : X.card ≤ 2 := by
    rw [← hMeq, ← hMeq']
    exact hseen M' hM' hM'_disj hM'_sees
  exact ⟨M, X, hM, hXsub, hXcov, hMeq, hcard2⟩

private lemma exists_deleteEdges_cliqueFree_of_max_two
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B C : Finset V} (hG : G.IsTripartiteWith A B C)
    {T : Finset V} (hT : G.IsNClique 3 T) (hno2 : ¬ HasDisjointTriangles G 2)
    {v₁ v₂ v₃ : V} (hv₁ : v₁ ∈ A) (hv₂ : v₂ ∈ B) (hv₃ : v₃ ∈ C)
    (hT_eq : T = {v₁, v₂, v₃})
    {M₁ : (G.between ((G.crossNeighbors B v₁ \ T : Finset V) : Set V)
        ((G.crossNeighbors C v₁ \ T : Finset V) : Set V)).Subgraph}
    {X₁ : Finset V} (hM₁ : M₁.IsMatching)
    (hX₁sub : X₁ ⊆ (G.crossNeighbors B v₁ \ T) ∪ (G.crossNeighbors C v₁ \ T))
    (hX₁cov : ∀ u ∈ G.crossNeighbors B v₁ \ T, ∀ w ∈ G.crossNeighbors C v₁ \ T,
      G.Adj u w → u ∈ X₁ ∨ w ∈ X₁)
    (hMX₁ : M₁.edgeSet.ncard = X₁.card) (hcard2 : X₁.card = 2) :
    ∃ E₀ : Finset (Sym2 V), E₀ ⊆ G.edgeFinset ∧
      Disjoint (E₀ : Set (Sym2 V)) (T : Set V).sym2 ∧
      E₀.card ≤ 2 ∧
      (G.deleteEdges ((E₀ : Set (Sym2 V)) ∪ (T : Set V).sym2)).CliqueFree 3 := by
  classical
  have hG' := (SimpleGraph.isTripartiteWith_iff G A B C).mp hG
  rcases hG' with ⟨hAB, hAC, hBC, -, hAind, hBind, hCind⟩
  let L₁ := G.crossNeighbors B v₁ \ T
  let R₁ := G.crossNeighbors C v₁ \ T
  have hM₁_gt : 1 < M₁.edgeSet.ncard := by omega
  obtain ⟨e₁, e₂, he₁, he₂, hne⟩ := (Set.one_lt_ncard_iff (Set.toFinite _)).mp hM₁_gt
  have extract_pair : ∀ e ∈ M₁.edgeSet,
      ∃ a ∈ L₁, ∃ b ∈ R₁, G.Adj a b ∧ e = s(a, b) ∧ M₁.Adj a b := by
    intro e he
    induction e using Sym2.ind with
    | _ x y =>
      have hxy : M₁.Adj x y := SimpleGraph.Subgraph.mem_edgeSet.mp he
      have hbet : (G.between (L₁ : Set V) (R₁ : Set V)).Adj x y := M₁.adj_sub hxy
      rw [SimpleGraph.between_adj] at hbet
      rcases hbet.2 with ⟨hxL, hyR⟩ | ⟨hxR, hyL⟩
      · exact ⟨x, hxL, y, hyR, hbet.1, rfl, hxy⟩
      · exact ⟨y, hyL, x, hxR, hbet.1.symm, Sym2.eq_swap, hxy.symm⟩
  obtain ⟨a₁, ha₁L, b₁, hb₁R, hab₁, rfl, hMa₁⟩ := extract_pair e₁ he₁
  obtain ⟨a₂, ha₂L, b₂, hb₂R, hab₂, rfl, hMa₂⟩ := extract_pair e₂ he₂
  have ha_ne : a₁ ≠ a₂ := by
    rintro rfl
    have := hM₁.eq_of_adj_left hMa₁ hMa₂
    subst this
    exact hne rfl
  have hb_ne : b₁ ≠ b₂ := by
    rintro rfl
    have := hM₁.eq_of_adj_right hMa₁ hMa₂
    subst this
    exact hne rfl
  have hmem_L₁ : ∀ a ∈ L₁, a ∈ B ∧ a ∉ T ∧ G.Adj v₁ a := fun a ha ↦ by
    have hs := Finset.mem_sdiff.mp ha
    have hn := (SimpleGraph.mem_crossNeighbors_iff G B v₁ a).mp hs.1
    exact ⟨hn.1, hs.2, hn.2⟩
  have hmem_R₁ : ∀ b ∈ R₁, b ∈ C ∧ b ∉ T ∧ G.Adj v₁ b := fun b hb ↦ by
    have hs := Finset.mem_sdiff.mp hb
    have hn := (SimpleGraph.mem_crossNeighbors_iff G C v₁ b).mp hs.1
    exact ⟨hn.1, hs.2, hn.2⟩
  have make_disj : ∀ {S₁ S₂ : Finset V},
      G.IsNClique 3 S₁ → G.IsNClique 3 S₂ → Disjoint S₁ S₂ → False := by
    intro S₁ S₂ hS₁ hS₂ hdisj
    apply hno2
    rw [hasDisjointTriangles_iff_fin]
    refine ⟨![S₁, S₂], fun i ↦ by fin_cases i <;> assumption, fun i j hij ↦ ?_⟩
    fin_cases i <;> fin_cases j
    · exact absurd rfl hij
    · exact hdisj
    · exact hdisj.symm
    · exact absurd rfl hij
  have no_other_edge : ∀ (v : V), v ∈ T → v ≠ v₁ →
      ∀ x y, x ∉ T → y ∉ T → ¬ EdgeSeesVertex G x y v := by
    intro v hvT hvv₁ x y hxT hyT hsee
    rcases (edgeSeesVertex_iff G x y v).mp hsee with ⟨hxy, hxv, hyv⟩
    have hv_cases : v = v₂ ∨ v = v₃ := by
      rw [hT_eq] at hvT
      simp only [Finset.mem_insert, Finset.mem_singleton] at hvT
      tauto
    rcases hv_cases with hvv₂ | hvv₃
    · rw [hvv₂] at hxv hyv
      have hxB : x ∉ B := fun hxB ↦ hBind v₂ hv₂ x hxB hxv.symm
      have hyB : y ∉ B := fun hyB ↦ hBind v₂ hv₂ y hyB hyv.symm
      have obtain_ac : ∃ p ∈ A, ∃ q ∈ C, G.Adj p q ∧ G.Adj v₂ p ∧ G.Adj v₂ q ∧ p ∉ T ∧ q ∉ T := by
        rcases hG.mem_parts x with hxA | hxB' | hxC
        · rcases hG.mem_parts y with hyA | hyB' | hyC
          · exact False.elim (hAind x hxA y hyA hxy)
          · exact False.elim (hyB hyB')
          · exact ⟨x, hxA, y, hyC, hxy, hxv.symm, hyv.symm, hxT, hyT⟩
        · exact False.elim (hxB hxB')
        · rcases hG.mem_parts y with hyA | hyB' | hyC
          · exact ⟨y, hyA, x, hxC, hxy.symm, hyv.symm, hxv.symm, hyT, hxT⟩
          · exact False.elim (hyB hyB')
          · exact False.elim (hCind x hxC y hyC hxy)
      obtain ⟨p, hpA, q, hqC, hpq, hv₂p, hv₂q, hpT, hqT⟩ := obtain_ac
      have pick_b : ∃ a ∈ L₁, ∃ b ∈ R₁, G.Adj a b ∧ b ≠ q := by
        by_cases hbq : b₁ = q
        · exact ⟨a₂, ha₂L, b₂, hb₂R, hab₂, hbq ▸ hb_ne.symm⟩
        · exact ⟨a₁, ha₁L, b₁, hb₁R, hab₁, hbq⟩
      obtain ⟨a, haL, b, hbR, hab, hbq⟩ := pick_b
      obtain ⟨haB, haT, hv₁a⟩ := hmem_L₁ a haL
      obtain ⟨hbC, hbT, hv₁b⟩ := hmem_R₁ b hbR
      have hS₁ : G.IsNClique 3 {p, v₂, q} :=
        SimpleGraph.is3Clique_triple_iff.mpr ⟨hv₂p.symm, hpq, hv₂q⟩
      have hS₂ : G.IsNClique 3 {v₁, a, b} :=
        SimpleGraph.is3Clique_triple_iff.mpr ⟨hv₁a, hv₁b, hab⟩
      have hdisj : Disjoint ({p, v₂, q} : Finset V) {v₁, a, b} := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
        rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h | h
        · exact hpT (by rw [hT_eq, h]; simp)
        · exact Finset.disjoint_left.mp hAB hpA (h ▸ haB)
        · exact Finset.disjoint_left.mp hAC hpA (h ▸ hbC)
        · exact Finset.disjoint_left.mp hAB (h ▸ hv₁) hv₂
        · exact haT (by rw [hT_eq, h]; simp)
        · exact Finset.disjoint_left.mp hBC hv₂ (h ▸ hbC)
        · exact Finset.disjoint_left.mp hAC (h ▸ hv₁) hqC
        · exact Finset.disjoint_left.mp hBC (h ▸ haB) hqC
        · exact hbq h.symm
      exact make_disj hS₁ hS₂ hdisj
    · rw [hvv₃] at hxv hyv
      have hxC : x ∉ C := fun hxC ↦ hCind v₃ hv₃ x hxC hxv.symm
      have hyC : y ∉ C := fun hyC ↦ hCind v₃ hv₃ y hyC hyv.symm
      have obtain_ab : ∃ p ∈ A, ∃ q ∈ B, G.Adj p q ∧ G.Adj v₃ p ∧ G.Adj v₃ q ∧ p ∉ T ∧ q ∉ T := by
        rcases hG.mem_parts x with hxA | hxB | hxC'
        · rcases hG.mem_parts y with hyA | hyB | hyC'
          · exact False.elim (hAind x hxA y hyA hxy)
          · exact ⟨x, hxA, y, hyB, hxy, hxv.symm, hyv.symm, hxT, hyT⟩
          · exact False.elim (hyC hyC')
        · rcases hG.mem_parts y with hyA | hyB | hyC'
          · exact ⟨y, hyA, x, hxB, hxy.symm, hyv.symm, hxv.symm, hyT, hxT⟩
          · exact False.elim (hBind x hxB y hyB hxy)
          · exact False.elim (hyC hyC')
        · exact False.elim (hxC hxC')
      obtain ⟨p, hpA, q, hqB, hpq, hv₃p, hv₃q, hpT, hqT⟩ := obtain_ab
      have pick_a : ∃ a ∈ L₁, ∃ b ∈ R₁, G.Adj a b ∧ a ≠ q := by
        by_cases haq : a₁ = q
        · exact ⟨a₂, ha₂L, b₂, hb₂R, hab₂, haq ▸ ha_ne.symm⟩
        · exact ⟨a₁, ha₁L, b₁, hb₁R, hab₁, haq⟩
      obtain ⟨a, haL, b, hbR, hab, haq⟩ := pick_a
      obtain ⟨haB, haT, hv₁a⟩ := hmem_L₁ a haL
      obtain ⟨hbC, hbT, hv₁b⟩ := hmem_R₁ b hbR
      have hS₁ : G.IsNClique 3 {p, q, v₃} :=
        SimpleGraph.is3Clique_triple_iff.mpr ⟨hpq, hv₃p.symm, hv₃q.symm⟩
      have hS₂ : G.IsNClique 3 {v₁, a, b} :=
        SimpleGraph.is3Clique_triple_iff.mpr ⟨hv₁a, hv₁b, hab⟩
      have hdisj : Disjoint ({p, q, v₃} : Finset V) {v₁, a, b} := by
        rw [Finset.disjoint_left]
        intro w hw1 hw2
        simp only [Finset.mem_insert, Finset.mem_singleton] at hw1 hw2
        rcases hw1 with rfl | rfl | rfl <;> rcases hw2 with h | h | h
        · exact hpT (by rw [hT_eq, h]; simp)
        · exact Finset.disjoint_left.mp hAB hpA (h ▸ haB)
        · exact Finset.disjoint_left.mp hAC hpA (h ▸ hbC)
        · exact Finset.disjoint_left.mp hAB (h ▸ hv₁) hqB
        · exact haq h.symm
        · exact Finset.disjoint_left.mp hBC hqB (h ▸ hbC)
        · exact Finset.disjoint_left.mp hAC (h ▸ hv₁) hv₃
        · exact Finset.disjoint_left.mp hBC (h ▸ haB) hv₃
        · exact hbT (by rw [hT_eq, h]; simp)
      exact make_disj hS₁ hS₂ hdisj
  let E₀ : Finset (Sym2 V) := X₁.image (fun x ↦ s(v₁, x))
  refine ⟨E₀, ?_, ?_, ?_, ?_⟩
  · intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    have hxLR := hX₁sub hx
    rw [SimpleGraph.mem_edgeFinset]
    rcases Finset.mem_union.mp hxLR with hxL | hxR
    · exact (hmem_L₁ x hxL).2.2
    · exact (hmem_R₁ x hxR).2.2
  · rw [Set.disjoint_left]
    intro e he heT
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp (Finset.mem_coe.mp he)
    have hxT : x ∉ T := by
      rcases Finset.mem_union.mp (hX₁sub hx) with hxL | hxR
      · exact (hmem_L₁ x hxL).2.1
      · exact (hmem_R₁ x hxR).2.1
    exact hxT (Set.mk_mem_sym2_iff.mp heT).2
  · exact Finset.card_image_le.trans hcard2.le
  · intro S hS
    have hSG : G.IsNClique 3 S := hS.mono (SimpleGraph.deleteEdges_le _)
    have hne_disj : ¬ Disjoint S T := by
      intro hdisj
      exact make_disj hSG hT hdisj
    obtain ⟨v, hvS, hvT⟩ := Finset.not_disjoint_iff.mp hne_disj
    have hS_sub_v : ∀ w ∈ S, w ∈ T → w = v := by
      intro w hwS hwT
      by_contra hwv
      have hadj := hS.1 hwS hvS hwv
      rw [SimpleGraph.deleteEdges_adj] at hadj
      exact hadj.2 (Or.inr (Set.mk_mem_sym2_iff.mpr ⟨hwT, hvT⟩))
    have hcard_Sv : (S.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hvS, hS.2]
    obtain ⟨x, y, hxy_ne, hS_erase⟩ := Finset.card_eq_two.mp hcard_Sv
    have hxS : x ∈ S := Finset.mem_of_mem_erase (by rw [hS_erase]; simp)
    have hyS : y ∈ S := Finset.mem_of_mem_erase (by rw [hS_erase]; simp)
    have hxv_ne : x ≠ v := Finset.ne_of_mem_erase (by rw [hS_erase]; simp)
    have hyv_ne : y ≠ v := Finset.ne_of_mem_erase (by rw [hS_erase]; simp)
    have hxT : x ∉ T := fun h ↦ hxv_ne (hS_sub_v x hxS h)
    have hyT : y ∉ T := fun h ↦ hyv_ne (hS_sub_v y hyS h)
    have hxy_del : (G.deleteEdges ((E₀ : Set (Sym2 V)) ∪ (T : Set V).sym2)).Adj x y :=
      hS.1 hxS hyS hxy_ne
    have hvx_del : (G.deleteEdges ((E₀ : Set (Sym2 V)) ∪ (T : Set V).sym2)).Adj v x :=
      hS.1 hvS hxS hxv_ne.symm
    have hvy_del : (G.deleteEdges ((E₀ : Set (Sym2 V)) ∪ (T : Set V).sym2)).Adj v y :=
      hS.1 hvS hyS hyv_ne.symm
    have hxyG : G.Adj x y := (SimpleGraph.deleteEdges_adj.mp hxy_del).1
    have hvxG : G.Adj v x := (SimpleGraph.deleteEdges_adj.mp hvx_del).1
    have hvyG : G.Adj v y := (SimpleGraph.deleteEdges_adj.mp hvy_del).1
    by_cases hvv₁ : v = v₁
    · rw [hvv₁] at hvxG hvyG hvx_del hvy_del
      have hxA : x ∉ A := fun hxA ↦ hAind v₁ hv₁ x hxA hvxG
      have hyA : y ∉ A := fun hyA ↦ hAind v₁ hv₁ y hyA hvyG
      have hcov : ∀ p ∈ L₁, ∀ q ∈ R₁, G.Adj p q → p ∈ X₁ ∨ q ∈ X₁ := hX₁cov
      have hx_or_y : x ∈ X₁ ∨ y ∈ X₁ := by
        rcases hG.mem_parts x with hxA' | hxB | hxC
        · exact False.elim (hxA hxA')
        · rcases hG.mem_parts y with hyA' | hyB | hyC
          · exact False.elim (hyA hyA')
          · exact False.elim (hBind x hxB y hyB hxyG)
          · exact hcov x (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_crossNeighbors_iff G B v₁ x).mpr
              ⟨hxB, hvxG⟩, hxT⟩) y (Finset.mem_sdiff.mpr
              ⟨(SimpleGraph.mem_crossNeighbors_iff G C v₁ y).mpr ⟨hyC, hvyG⟩, hyT⟩) hxyG
        · rcases hG.mem_parts y with hyA' | hyB | hyC
          · exact False.elim (hyA hyA')
          · exact (hcov y (Finset.mem_sdiff.mpr
              ⟨(SimpleGraph.mem_crossNeighbors_iff G B v₁ y).mpr ⟨hyB, hvyG⟩, hyT⟩) x
              (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_crossNeighbors_iff G C v₁ x).mpr
              ⟨hxC, hvxG⟩, hxT⟩) hxyG.symm).symm
          · exact False.elim (hCind x hxC y hyC hxyG)
      rcases hx_or_y with hxX | hyX
      · exact (SimpleGraph.deleteEdges_adj.mp hvx_del).2
          (Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hxX)))
      · exact (SimpleGraph.deleteEdges_adj.mp hvy_del).2
          (Or.inl (Finset.mem_coe.mpr (Finset.mem_image_of_mem _ hyX)))
    · exact no_other_edge v hvT hvv₁ x y hxT hyT
        ((edgeSeesVertex_iff G x y v).mpr ⟨hxyG, hvxG.symm, hvyG.symm⟩)

/-- Intersecting-triangle covering lemma: if a finite tripartite graph `G` contains a triangle `T`,
has no two vertex-disjoint triangles, and every vertex of `T` is seen by at most two vertex-disjoint
edges disjoint from `T`, then deleting at most `2` edges between each pair of parts together with
the edges of `T` leaves a triangle-free graph. -/
theorem exists_deleteEdges_cliqueFree_of_intersecting_triangles
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ V₃ : Finset V} (hG : G.IsTripartiteWith V₁ V₂ V₃)
    {T : Finset V} (hT : G.IsNClique 3 T) (hno2 : ¬ HasDisjointTriangles G 2)
    (hseen : ∀ v ∈ T, ∀ M : G.Subgraph, M.IsMatching →
      Disjoint M.verts (T : Set V) →
      (∀ x y, M.Adj x y → EdgeSeesVertex G x y v) → M.edgeSet.ncard ≤ 2) :
    ∃ E₀ : Finset (Sym2 V), E₀ ⊆ G.edgeFinset ∧
      Disjoint (E₀ : Set (Sym2 V)) (T : Set V).sym2 ∧
      (E₀.filter (fun e ↦ ∃ u ∈ V₁, ∃ v ∈ V₂, e = s(u, v))).card ≤ 2 ∧
      (E₀.filter (fun e ↦ ∃ u ∈ V₂, ∃ v ∈ V₃, e = s(u, v))).card ≤ 2 ∧
      (E₀.filter (fun e ↦ ∃ u ∈ V₁, ∃ v ∈ V₃, e = s(u, v))).card ≤ 2 ∧
      (G.deleteEdges ((E₀ : Set (Sym2 V)) ∪ (T : Set V).sym2)).CliqueFree 3 := by
  classical
  have hT_mem : T ∈ G.cliqueFinset 3 := SimpleGraph.mem_cliqueFinset_iff.mpr hT
  obtain ⟨⟨v₁, v₂, v₃⟩, ⟨ht_mem, hT_eq⟩, _⟩ := hG.existsUnique_mem_tripartiteTriangleFinset hT_mem
  rw [SimpleGraph.mem_tripartiteTriangleFinset_iff] at ht_mem
  rcases ht_mem with ⟨hv₁, hv₂, hv₃, -, -, -⟩
  dsimp only at hv₁ hv₂ hv₃ hT_eq
  have hv₁T : v₁ ∈ T := by rw [hT_eq]; simp
  have hv₂T : v₂ ∈ T := by rw [hT_eq]; simp
  have hv₃T : v₃ ∈ T := by rw [hT_eq]; simp
  obtain ⟨M₁, X₁, hM₁, hX₁sub, hX₁cov, hMX₁, hX₁le⟩ :=
    exists_between_matching_cover G hG (hseen v₁ hv₁T)
  obtain ⟨M₂, X₂, hM₂, hX₂sub, hX₂cov, hMX₂, hX₂le⟩ :=
    exists_between_matching_cover G hG.rotate_left (hseen v₂ hv₂T)
  obtain ⟨M₃, X₃, hM₃, hX₃sub, hX₃cov, hMX₃, hX₃le⟩ :=
    exists_between_matching_cover G hG.rotate_right (hseen v₃ hv₃T)
  have finish_from_card2 : ∀ {E₀ : Finset (Sym2 V)},
      E₀ ⊆ G.edgeFinset → Disjoint (E₀ : Set (Sym2 V)) (T : Set V).sym2 →
      E₀.card ≤ 2 →
      (G.deleteEdges ((E₀ : Set (Sym2 V)) ∪ (T : Set V).sym2)).CliqueFree 3 →
      ∃ E₀' : Finset (Sym2 V), E₀' ⊆ G.edgeFinset ∧
        Disjoint (E₀' : Set (Sym2 V)) (T : Set V).sym2 ∧
        (E₀'.filter (fun e ↦ ∃ u ∈ V₁, ∃ v ∈ V₂, e = s(u, v))).card ≤ 2 ∧
        (E₀'.filter (fun e ↦ ∃ u ∈ V₂, ∃ v ∈ V₃, e = s(u, v))).card ≤ 2 ∧
        (E₀'.filter (fun e ↦ ∃ u ∈ V₁, ∃ v ∈ V₃, e = s(u, v))).card ≤ 2 ∧
        (G.deleteEdges ((E₀' : Set (Sym2 V)) ∪ (T : Set V).sym2)).CliqueFree 3 :=
    fun {E₀} hsub hdisj hcard hcf ↦ ⟨E₀, hsub, hdisj,
      (Finset.card_filter_le _ _).trans hcard,
      (Finset.card_filter_le _ _).trans hcard,
      (Finset.card_filter_le _ _).trans hcard, hcf⟩
  by_cases h2_1 : X₁.card = 2
  · obtain ⟨E₀, hsub, hdisj, hcard, hcf⟩ :=
      exists_deleteEdges_cliqueFree_of_max_two G hG hT hno2 hv₁ hv₂ hv₃ hT_eq
        hM₁ hX₁sub hX₁cov hMX₁ h2_1
    exact finish_from_card2 hsub hdisj hcard hcf
  by_cases h2_2 : X₂.card = 2
  · have hT_eq2 : T = {v₂, v₃, v₁} := by rw [hT_eq]; ext; simp; tauto
    obtain ⟨E₀, hsub, hdisj, hcard, hcf⟩ :=
      exists_deleteEdges_cliqueFree_of_max_two G hG.rotate_left hT hno2 hv₂ hv₃ hv₁ hT_eq2
        hM₂ hX₂sub hX₂cov hMX₂ h2_2
    exact finish_from_card2 hsub hdisj hcard hcf
  by_cases h2_3 : X₃.card = 2
  · have hT_eq3 : T = {v₃, v₁, v₂} := by rw [hT_eq]; ext; simp; tauto
    obtain ⟨E₀, hsub, hdisj, hcard, hcf⟩ :=
      exists_deleteEdges_cliqueFree_of_max_two G hG.rotate_right hT hno2 hv₃ hv₁ hv₂ hT_eq3
        hM₃ hX₃sub hX₃cov hMX₃ h2_3
    exact finish_from_card2 hsub hdisj hcard hcf
  have h1_1 : X₁.card ≤ 1 := by omega
  have h1_2 : X₂.card ≤ 1 := by omega
  have h1_3 : X₃.card ≤ 1 := by omega
  have hG' := (SimpleGraph.isTripartiteWith_iff G V₁ V₂ V₃).mp hG
  rcases hG' with ⟨h12, h13, h23, -, h1ind, h2ind, h3ind⟩
  let E₁ : Finset (Sym2 V) := X₁.image (fun x ↦ s(v₁, x))
  let E₂ : Finset (Sym2 V) := X₂.image (fun x ↦ s(v₂, x))
  let E₃ : Finset (Sym2 V) := X₃.image (fun x ↦ s(v₃, x))
  let E₀ : Finset (Sym2 V) := E₁ ∪ E₂ ∪ E₃
  have hE₁_info : ∀ e ∈ E₁, e ∈ G.edgeFinset ∧ e ∉ (T : Set V).sym2 ∧
      ¬ (∃ u ∈ V₂, ∃ v ∈ V₃, e = s(u, v)) := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    rcases Finset.mem_union.mp (hX₁sub hx) with hxL | hxR
    · have hs := Finset.mem_sdiff.mp hxL
      have hn := (SimpleGraph.mem_crossNeighbors_iff G V₂ v₁ x).mp hs.1
      refine ⟨SimpleGraph.mem_edgeFinset.mpr hn.2,
        fun hTmem ↦ hs.2 (Set.mk_mem_sym2_iff.mp hTmem).2, ?_⟩
      rintro ⟨u, hu2, v, hv3, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hvu, _⟩ | ⟨hvv, _⟩
      · exact Finset.disjoint_left.mp h12 hv₁ (hvu ▸ hu2)
      · exact Finset.disjoint_left.mp h13 hv₁ (hvv ▸ hv3)
    · have hs := Finset.mem_sdiff.mp hxR
      have hn := (SimpleGraph.mem_crossNeighbors_iff G V₃ v₁ x).mp hs.1
      refine ⟨SimpleGraph.mem_edgeFinset.mpr hn.2,
        fun hTmem ↦ hs.2 (Set.mk_mem_sym2_iff.mp hTmem).2, ?_⟩
      rintro ⟨u, hu2, v, hv3, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hvu, _⟩ | ⟨hvv, _⟩
      · exact Finset.disjoint_left.mp h12 hv₁ (hvu ▸ hu2)
      · exact Finset.disjoint_left.mp h13 hv₁ (hvv ▸ hv3)
  have hE₂_info : ∀ e ∈ E₂, e ∈ G.edgeFinset ∧ e ∉ (T : Set V).sym2 ∧
      ¬ (∃ u ∈ V₁, ∃ v ∈ V₃, e = s(u, v)) := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    rcases Finset.mem_union.mp (hX₂sub hx) with hxL | hxR
    · have hs := Finset.mem_sdiff.mp hxL
      have hn := (SimpleGraph.mem_crossNeighbors_iff G V₃ v₂ x).mp hs.1
      refine ⟨SimpleGraph.mem_edgeFinset.mpr hn.2,
        fun hTmem ↦ hs.2 (Set.mk_mem_sym2_iff.mp hTmem).2, ?_⟩
      rintro ⟨u, hu1, v, hv3, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hvu, _⟩ | ⟨hvv, _⟩
      · exact Finset.disjoint_left.mp h12 (hvu ▸ hu1) hv₂
      · exact Finset.disjoint_left.mp h23 hv₂ (hvv ▸ hv3)
    · have hs := Finset.mem_sdiff.mp hxR
      have hn := (SimpleGraph.mem_crossNeighbors_iff G V₁ v₂ x).mp hs.1
      refine ⟨SimpleGraph.mem_edgeFinset.mpr hn.2,
        fun hTmem ↦ hs.2 (Set.mk_mem_sym2_iff.mp hTmem).2, ?_⟩
      rintro ⟨u, hu1, v, hv3, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hvu, _⟩ | ⟨hvv, _⟩
      · exact Finset.disjoint_left.mp h12 (hvu ▸ hu1) hv₂
      · exact Finset.disjoint_left.mp h23 hv₂ (hvv ▸ hv3)
  have hE₃_info : ∀ e ∈ E₃, e ∈ G.edgeFinset ∧ e ∉ (T : Set V).sym2 ∧
      ¬ (∃ u ∈ V₁, ∃ v ∈ V₂, e = s(u, v)) := by
    intro e he
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp he
    rcases Finset.mem_union.mp (hX₃sub hx) with hxL | hxR
    · have hs := Finset.mem_sdiff.mp hxL
      have hn := (SimpleGraph.mem_crossNeighbors_iff G V₁ v₃ x).mp hs.1
      refine ⟨SimpleGraph.mem_edgeFinset.mpr hn.2,
        fun hTmem ↦ hs.2 (Set.mk_mem_sym2_iff.mp hTmem).2, ?_⟩
      rintro ⟨u, hu1, v, hv2, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hvu, _⟩ | ⟨hvv, _⟩
      · exact Finset.disjoint_left.mp h13 (hvu ▸ hu1) hv₃
      · exact Finset.disjoint_left.mp h23 (hvv ▸ hv2) hv₃
    · have hs := Finset.mem_sdiff.mp hxR
      have hn := (SimpleGraph.mem_crossNeighbors_iff G V₂ v₃ x).mp hs.1
      refine ⟨SimpleGraph.mem_edgeFinset.mpr hn.2,
        fun hTmem ↦ hs.2 (Set.mk_mem_sym2_iff.mp hTmem).2, ?_⟩
      rintro ⟨u, hu1, v, hv2, heq⟩
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hvu, _⟩ | ⟨hvv, _⟩
      · exact Finset.disjoint_left.mp h13 (hvu ▸ hu1) hv₃
      · exact Finset.disjoint_left.mp h23 (hvv ▸ hv2) hv₃
  refine ⟨E₀, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he
    simp only [E₀, Finset.mem_union] at he
    rcases he with (he | he) | he
    · exact (hE₁_info e he).1
    · exact (hE₂_info e he).1
    · exact (hE₃_info e he).1
  · rw [Set.disjoint_left]
    intro e he heT
    simp only [E₀, Finset.mem_coe, Finset.mem_union] at he
    rcases he with (he | he) | he
    · exact (hE₁_info e he).2.1 heT
    · exact (hE₂_info e he).2.1 heT
    · exact (hE₃_info e he).2.1 heT
  · have hsub : E₀.filter (fun e ↦ ∃ u ∈ V₁, ∃ v ∈ V₂, e = s(u, v)) ⊆ E₁ ∪ E₂ := by
      intro e he
      have he' := Finset.mem_filter.mp he
      simp only [E₀, Finset.mem_union] at he'
      rcases he'.1 with (h | h) | h
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
      · exact False.elim ((hE₃_info e h).2.2 he'.2)
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le E₁ E₂)
    have hE₁c : E₁.card ≤ 1 := Finset.card_image_le.trans h1_1
    have hE₂c : E₂.card ≤ 1 := Finset.card_image_le.trans h1_2
    omega
  · have hsub : E₀.filter (fun e ↦ ∃ u ∈ V₂, ∃ v ∈ V₃, e = s(u, v)) ⊆ E₂ ∪ E₃ := by
      intro e he
      have he' := Finset.mem_filter.mp he
      simp only [E₀, Finset.mem_union] at he'
      rcases he'.1 with (h | h) | h
      · exact False.elim ((hE₁_info e h).2.2 he'.2)
      · exact Finset.mem_union_left _ h
      · exact Finset.mem_union_right _ h
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le E₂ E₃)
    have hE₂c : E₂.card ≤ 1 := Finset.card_image_le.trans h1_2
    have hE₃c : E₃.card ≤ 1 := Finset.card_image_le.trans h1_3
    omega
  · have hsub : E₀.filter (fun e ↦ ∃ u ∈ V₁, ∃ v ∈ V₃, e = s(u, v)) ⊆ E₁ ∪ E₃ := by
      intro e he
      have he' := Finset.mem_filter.mp he
      simp only [E₀, Finset.mem_union] at he'
      rcases he'.1 with (h | h) | h
      · exact Finset.mem_union_left _ h
      · exact False.elim ((hE₂_info e h).2.2 he'.2)
      · exact Finset.mem_union_right _ h
    have hc := (Finset.card_le_card hsub).trans (Finset.card_union_le E₁ E₃)
    have hE₁c : E₁.card ≤ 1 := Finset.card_image_le.trans h1_1
    have hE₃c : E₃.card ≤ 1 := Finset.card_image_le.trans h1_3
    omega
  · intro S hS
    have hSG : G.IsNClique 3 S := hS.mono (SimpleGraph.deleteEdges_le _)
    have hne_disj : ¬ Disjoint S T := by
      intro hdisj
      apply hno2
      rw [hasDisjointTriangles_iff_fin]
      refine ⟨![S, T], fun i ↦ by fin_cases i <;> assumption, fun i j hij ↦ ?_⟩
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hdisj
      · exact hdisj.symm
      · exact absurd rfl hij
    obtain ⟨v, hvS, hvT⟩ := Finset.not_disjoint_iff.mp hne_disj
    have hS_sub_v : ∀ w ∈ S, w ∈ T → w = v := by
      intro w hwS hwT
      by_contra hwv
      have hadj := hS.1 hwS hvS hwv
      rw [SimpleGraph.deleteEdges_adj] at hadj
      exact hadj.2 (Or.inr (Set.mk_mem_sym2_iff.mpr ⟨hwT, hvT⟩))
    have hcard_Sv : (S.erase v).card = 2 := by
      rw [Finset.card_erase_of_mem hvS, hS.2]
    obtain ⟨x, y, hxy_ne, hS_erase⟩ := Finset.card_eq_two.mp hcard_Sv
    have hxS : x ∈ S := Finset.mem_of_mem_erase (by rw [hS_erase]; simp)
    have hyS : y ∈ S := Finset.mem_of_mem_erase (by rw [hS_erase]; simp)
    have hxv_ne : x ≠ v := Finset.ne_of_mem_erase (by rw [hS_erase]; simp)
    have hyv_ne : y ≠ v := Finset.ne_of_mem_erase (by rw [hS_erase]; simp)
    have hxT : x ∉ T := fun h ↦ hxv_ne (hS_sub_v x hxS h)
    have hyT : y ∉ T := fun h ↦ hyv_ne (hS_sub_v y hyS h)
    have hxy_del : (G.deleteEdges ((E₀ : Set (Sym2 V)) ∪ (T : Set V).sym2)).Adj x y :=
      hS.1 hxS hyS hxy_ne
    have hvx_del : (G.deleteEdges ((E₀ : Set (Sym2 V)) ∪ (T : Set V).sym2)).Adj v x :=
      hS.1 hvS hxS hxv_ne.symm
    have hvy_del : (G.deleteEdges ((E₀ : Set (Sym2 V)) ∪ (T : Set V).sym2)).Adj v y :=
      hS.1 hvS hyS hyv_ne.symm
    have hxyG : G.Adj x y := (SimpleGraph.deleteEdges_adj.mp hxy_del).1
    have hvxG : G.Adj v x := (SimpleGraph.deleteEdges_adj.mp hvx_del).1
    have hvyG : G.Adj v y := (SimpleGraph.deleteEdges_adj.mp hvy_del).1
    have kill_vertex : ∀ {A B C : Finset V} {v' : V} {X : Finset V} {E' : Finset (Sym2 V)},
        G.IsTripartiteWith A B C → v' ∈ A →
        (∀ u ∈ G.crossNeighbors B v' \ T, ∀ w ∈ G.crossNeighbors C v' \ T,
          G.Adj u w → u ∈ X ∨ w ∈ X) →
        E' = X.image (fun z ↦ s(v', z)) → E' ⊆ E₀ →
        (G.deleteEdges ((E₀ : Set (Sym2 V)) ∪ (T : Set V).sym2)).Adj v' x →
        (G.deleteEdges ((E₀ : Set (Sym2 V)) ∪ (T : Set V).sym2)).Adj v' y → False := by
      intro A B C v' X E' htri hv'A hcov hE'eq hE'sub hv'x_del hv'y_del
      have hv'x : G.Adj v' x := (SimpleGraph.deleteEdges_adj.mp hv'x_del).1
      have hv'y : G.Adj v' y := (SimpleGraph.deleteEdges_adj.mp hv'y_del).1
      have htri' := (SimpleGraph.isTripartiteWith_iff G A B C).mp htri
      rcases htri' with ⟨-, -, -, -, hAind, hBind, hCind⟩
      have hxA : x ∉ A := fun hxA ↦ hAind v' hv'A x hxA hv'x
      have hyA : y ∉ A := fun hyA ↦ hAind v' hv'A y hyA hv'y
      have hx_or_y : x ∈ X ∨ y ∈ X := by
        rcases htri.mem_parts x with hxA' | hxB | hxC
        · exact False.elim (hxA hxA')
        · rcases htri.mem_parts y with hyA' | hyB | hyC
          · exact False.elim (hyA hyA')
          · exact False.elim (hBind x hxB y hyB hxyG)
          · exact hcov x (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_crossNeighbors_iff G B v' x).mpr
              ⟨hxB, hv'x⟩, hxT⟩) y (Finset.mem_sdiff.mpr
              ⟨(SimpleGraph.mem_crossNeighbors_iff G C v' y).mpr ⟨hyC, hv'y⟩, hyT⟩) hxyG
        · rcases htri.mem_parts y with hyA' | hyB | hyC
          · exact False.elim (hyA hyA')
          · exact (hcov y (Finset.mem_sdiff.mpr
              ⟨(SimpleGraph.mem_crossNeighbors_iff G B v' y).mpr ⟨hyB, hv'y⟩, hyT⟩) x
              (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_crossNeighbors_iff G C v' x).mpr
              ⟨hxC, hv'x⟩, hxT⟩) hxyG.symm).symm
          · exact False.elim (hCind x hxC y hyC hxyG)
      rcases hx_or_y with hxX | hyX
      · have hmem : s(v', x) ∈ E₀ := hE'sub (hE'eq ▸ Finset.mem_image_of_mem _ hxX)
        exact (SimpleGraph.deleteEdges_adj.mp hv'x_del).2 (Or.inl (Finset.mem_coe.mpr hmem))
      · have hmem : s(v', y) ∈ E₀ := hE'sub (hE'eq ▸ Finset.mem_image_of_mem _ hyX)
        exact (SimpleGraph.deleteEdges_adj.mp hv'y_del).2 (Or.inl (Finset.mem_coe.mpr hmem))
    have hv_cases : v = v₁ ∨ v = v₂ ∨ v = v₃ := by
      rw [hT_eq] at hvT
      simpa only [Finset.mem_insert, Finset.mem_singleton] using hvT
    rcases hv_cases with rfl | rfl | rfl
    · exact kill_vertex hG hv₁ hX₁cov rfl
        (Finset.Subset.trans Finset.subset_union_left Finset.subset_union_left) hvx_del hvy_del
    · exact kill_vertex hG.rotate_left hv₂ hX₂cov rfl
        (Finset.Subset.trans Finset.subset_union_right Finset.subset_union_left) hvx_del hvy_del
    · exact kill_vertex hG.rotate_right hv₃ hX₃cov rfl Finset.subset_union_right hvx_del hvy_del

end IntersectingTriangles

section CyclicConditions

/-- Simplification of `(k, n)`-cyclicity when `γ ≤ α, β`: the two inequalities involving `γ` as
the additive term imply all six cyclicity inequalities. -/
theorem isKNCyclic_of_ordered_ineqs {k n : ℕ} {α β γ : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hk : 1 ≤ k) (hkn : k < n)
    (hγα : γ ≤ α) (hγβ : γ ≤ β)
    (h1 : β * (α - ((k - 1 : ℕ) : ℝ) / n) + γ > 1)
    (h2 : α * (β - ((k - 1 : ℕ) : ℝ) / n) + γ > 1) :
    IsKNCyclic k n α β γ := by
  rw [isKNCyclic_iff]
  have hc : 0 ≤ ((k - 1 : ℕ) : ℝ) / n := by positivity
  have h3 : γ * (α - ((k - 1 : ℕ) : ℝ) / n) + β > 1 := by
    have hdiff : γ * (α - ((k - 1 : ℕ) : ℝ) / n) + β -
        (β * (α - ((k - 1 : ℕ) : ℝ) / n) + γ) =
        (β - γ) * (1 + ((k - 1 : ℕ) : ℝ) / n - α) := by ring
    have hnonneg : 0 ≤ (β - γ) * (1 + ((k - 1 : ℕ) : ℝ) / n - α) :=
      mul_nonneg (sub_nonneg.mpr hγβ) (by linarith)
    linarith
  have h4 : α * (γ - ((k - 1 : ℕ) : ℝ) / n) + β > 1 := by
    have hdiff : α * (γ - ((k - 1 : ℕ) : ℝ) / n) + β -
        (α * (β - ((k - 1 : ℕ) : ℝ) / n) + γ) =
        (β - γ) * (1 - α) := by ring
    have hnonneg : 0 ≤ (β - γ) * (1 - α) :=
      mul_nonneg (sub_nonneg.mpr hγβ) (sub_nonneg.mpr hα1)
    linarith
  have h5 : γ * (β - ((k - 1 : ℕ) : ℝ) / n) + α > 1 := by
    have hdiff : γ * (β - ((k - 1 : ℕ) : ℝ) / n) + α -
        (α * (β - ((k - 1 : ℕ) : ℝ) / n) + γ) =
        (α - γ) * (1 + ((k - 1 : ℕ) : ℝ) / n - β) := by ring
    have hnonneg : 0 ≤ (α - γ) * (1 + ((k - 1 : ℕ) : ℝ) / n - β) :=
      mul_nonneg (sub_nonneg.mpr hγα) (by linarith)
    linarith
  have h6 : β * (γ - ((k - 1 : ℕ) : ℝ) / n) + α > 1 := by
    have hdiff : β * (γ - ((k - 1 : ℕ) : ℝ) / n) + α -
        (β * (α - ((k - 1 : ℕ) : ℝ) / n) + γ) =
        (α - γ) * (1 - β) := by ring
    have hnonneg : 0 ≤ (α - γ) * (1 - β) :=
      mul_nonneg (sub_nonneg.mpr hγα) (sub_nonneg.mpr hβ1)
    linarith
  exact ⟨⟨hα0, hα1⟩, ⟨hβ0, hβ1⟩, ⟨hγ0, hγ1⟩, hk, hkn, h1, h2, h3, h4, h5, h6⟩

private lemma cyclic_ineq_iff_prime {l e m c n : ℝ} (hn : 0 < n) (hnc : 0 < n - c) :
    l * (e - c / n) + m > 1 ↔
      l * ((e * n - c) / (n - c)) + (m * n - c) / (n - c) > 1 := by
  have h1 : l * (e - c / n) + m > 1 ↔ l * (e * n - c) + m * n - c > n - c := by
    have hid : (l * (e - c / n) + m) * n = l * (e * n - c) + m * n := by
      field_simp [hn.ne']
    constructor <;> intro h
    · have := mul_lt_mul_of_pos_right h hn
      rw [hid, one_mul] at this
      linarith
    · have hlt : n < (l * (e - c / n) + m) * n := by linarith
      exact (lt_mul_iff_one_lt_left hn).mp hlt
  have h2 : l * ((e * n - c) / (n - c)) + (m * n - c) / (n - c) > 1 ↔
      l * (e * n - c) + m * n - c > n - c := by
    have hid : (l * ((e * n - c) / (n - c)) + (m * n - c) / (n - c)) * (n - c) =
        l * (e * n - c) + m * n - c := by
      field_simp [hnc.ne']
      ring
    constructor <;> intro h
    · have := mul_lt_mul_of_pos_right h hnc
      rw [hid, one_mul] at this
      exact this
    · have hlt : n - c < (l * ((e * n - c) / (n - c)) + (m * n - c) / (n - c)) * (n - c) := by
        linarith
      exact (lt_mul_iff_one_lt_left hnc).mp hlt
  exact h1.trans h2.symm

/-- Equivalence between `IsKNCyclic` and `IsKNCyclicPrime`. -/
theorem isKNCyclic_iff_isKNCyclicPrime (k n : ℕ) (α β γ : ℝ) :
    IsKNCyclic k n α β γ ↔ IsKNCyclicPrime k n α β γ := by
  rw [isKNCyclic_iff, isKNCyclicPrime_iff]
  by_cases hkn : 1 ≤ k ∧ k < n
  · have hn : (0 : ℝ) < n := Nat.cast_pos.mpr (by omega)
    have hnc : (0 : ℝ) < (n : ℝ) - ((k - 1 : ℕ) : ℝ) := by
      have : ((k - 1 : ℕ) : ℝ) < (n : ℝ) := Nat.cast_lt.mpr (by omega)
      linarith
    simp only [hkn, true_and, cyclic_ineq_iff_prime hn hnc]
  · constructor <;> intro h <;> exact absurd ⟨h.2.2.2.1, h.2.2.2.2.1⟩ hkn

end CyclicConditions

section ConjecturesAndProblems

/-- Linear-threshold conjecture for vertex-disjoint triangles: for every constant `C > 1`, for all
sufficiently large `n` and every `k ≥ 2` with `n > C * k`, any balanced `n`-tripartite graph whose
bipartite edge densities form a `(k, n)`-cyclic triple contains `k` vertex-disjoint triangles. -/
def LinearThresholdDisjointTrianglesConjecture : Prop :=
  ∀ C : ℝ, 1 < C → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ k : ℕ, 2 ≤ k → C * (k : ℝ) < (n : ℝ) →
    ∀ (G : SimpleGraph (Fin (3 * n))) [DecidableRel G.Adj]
      (V₁ V₂ V₃ : Finset (Fin (3 * n))),
      G.IsTripartiteWith V₁ V₂ V₃ → V₁.card = n → V₂.card = n → V₃.card = n →
      IsKNCyclic k n (G.edgeDensity V₁ V₂ : ℝ) (G.edgeDensity V₁ V₃ : ℝ)
        (G.edgeDensity V₂ V₃ : ℝ) →
      HasDisjointTriangles G k

/-- Definitional unfolding of `LinearThresholdDisjointTrianglesConjecture`. -/
lemma linearThresholdDisjointTrianglesConjecture_def :
    LinearThresholdDisjointTrianglesConjecture ↔
      ∀ C : ℝ, 1 < C → ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n → ∀ k : ℕ, 2 ≤ k → C * (k : ℝ) < (n : ℝ) →
        ∀ (G : SimpleGraph (Fin (3 * n))) [DecidableRel G.Adj]
          (V₁ V₂ V₃ : Finset (Fin (3 * n))),
          G.IsTripartiteWith V₁ V₂ V₃ → V₁.card = n → V₂.card = n → V₃.card = n →
          IsKNCyclic k n (G.edgeDensity V₁ V₂ : ℝ) (G.edgeDensity V₁ V₃ : ℝ)
            (G.edgeDensity V₂ V₃ : ℝ) →
          HasDisjointTriangles G k := Iff.rfl

/-- Density threshold predicate for multipartite `K_t`-packing: for all sufficiently large `n`,
every balanced `t`-partite graph with `n` vertices per part and all pairwise bipartite densities
at least `α` contains `⌊c * n⌋` vertex-disjoint copies of `K_t`. -/
def GuaranteesMultipartiteCliquePacking (t : ℕ) (c α : ℝ) : Prop :=
  ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
    ∀ (G : SimpleGraph (Fin (t * n))) [DecidableRel G.Adj]
      (P : Fin t → Finset (Fin (t * n))),
      G.IsMultipartiteWith P → (∀ i : Fin t, (P i).card = n) →
      (∀ i j : Fin t, i ≠ j → α ≤ (G.edgeDensity (P i) (P j) : ℝ)) →
      (SimpleGraph.cliqueUnion (fun _ : Fin (Nat.floor (c * (n : ℝ))) ↦ t)).IsContained G

/-- Characterization of `GuaranteesMultipartiteCliquePacking`. -/
@[simp]
lemma guaranteesMultipartiteCliquePacking_iff (t : ℕ) (c α : ℝ) :
    GuaranteesMultipartiteCliquePacking t c α ↔
      ∃ n₀ : ℕ, ∀ n : ℕ, n₀ ≤ n →
        ∀ (G : SimpleGraph (Fin (t * n))) [DecidableRel G.Adj]
          (P : Fin t → Finset (Fin (t * n))),
          G.IsMultipartiteWith P → (∀ i : Fin t, (P i).card = n) →
          (∀ i j : Fin t, i ≠ j → α ≤ (G.edgeDensity (P i) (P j) : ℝ)) →
          (SimpleGraph.cliqueUnion
            (fun _ : Fin (Nat.floor (c * (n : ℝ))) ↦ t)).IsContained G :=
  Iff.rfl

/-- Infimal bipartite edge-density threshold `α_t(c)` guaranteeing `⌊c * n⌋` vertex-disjoint
copies of `K_t` in any balanced `t`-partite graph with `n` vertices per part. -/
noncomputable def MultipartiteCliquePackingThresholdProblem (t : ℕ) (c : ℝ) : ℝ :=
  sInf {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ GuaranteesMultipartiteCliquePacking t c α}

/-- Unfolding lemma for `MultipartiteCliquePackingThresholdProblem`. -/
lemma multipartiteCliquePackingThresholdProblem_def (t : ℕ) (c : ℝ) :
    MultipartiteCliquePackingThresholdProblem t c =
      sInf {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ GuaranteesMultipartiteCliquePacking t c α} := by rfl

/-- Density `1` guarantees `⌊c * n⌋` vertex-disjoint copies of `K_t` whenever `c ≤ 1`. -/
theorem guaranteesMultipartiteCliquePacking_one {t : ℕ} {c : ℝ} (hc1 : c ≤ 1) :
    GuaranteesMultipartiteCliquePacking t c 1 := by
  classical
  rw [guaranteesMultipartiteCliquePacking_iff]
  refine ⟨1, fun n hn G _ P hP hcard hdens ↦ ?_⟩
  rcases SimpleGraph.isMultipartiteWith_iff.mp hP with ⟨hdisj, _, _⟩
  have hadj_all : ∀ i j : Fin t, i ≠ j → ∀ u ∈ P i, ∀ v ∈ P j, G.Adj u v := by
    intro i j hij u hu v hv
    have hd1 : (1 : ℝ) ≤ (G.edgeDensity (P i) (P j) : ℝ) := hdens i j hij
    have hdq : (1 : ℚ) ≤ G.edgeDensity (P i) (P j) := by exact_mod_cast hd1
    have hle1 : G.edgeDensity (P i) (P j) ≤ 1 := G.edgeDensity_le_one (P i) (P j)
    have hdeq : G.edgeDensity (P i) (P j) = 1 := le_antisymm hle1 hdq
    rw [SimpleGraph.edgeDensity_def] at hdeq
    have hpos : (0 : ℚ) < ((P i).card * (P j).card : ℚ) := by
      have : 0 < (P i).card * (P j).card := by
        rw [hcard i, hcard j]
        exact Nat.mul_pos (by omega) (by omega)
      exact_mod_cast this
    have hcard_eq : (G.interedges (P i) (P j)).card = (P i).card * (P j).card := by
      have hq : ((G.interedges (P i) (P j)).card : ℚ) = ((P i).card * (P j).card : ℚ) := by
        rw [div_eq_one_iff_eq hpos.ne'] at hdeq
        exact_mod_cast hdeq
      exact_mod_cast hq
    have hsub : G.interedges (P i) (P j) ⊆ P i ×ˢ P j := by
      intro p hp
      rw [SimpleGraph.interedges, Rel.mem_interedges_iff] at hp
      exact Finset.mem_product.mpr ⟨hp.1, hp.2.1⟩
    have heq_set : G.interedges (P i) (P j) = P i ×ˢ P j :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_eq, Finset.card_product])
    have hmem : (u, v) ∈ G.interedges (P i) (P j) := by
      rw [heq_set]
      exact Finset.mem_product.mpr ⟨hu, hv⟩
    exact (Rel.mem_interedges_iff.mp hmem).2.2
  have hpi : ∀ i : Fin t, Fintype.card (Fin n) = Fintype.card (P i) := fun i ↦ by
    simp [hcard i]
  let π : ∀ i : Fin t, Fin n ≃ P i := fun i ↦ Classical.choice (Fintype.card_eq.mp (hpi i))
  have hfl : Nat.floor (c * (n : ℝ)) ≤ n := by
    have hcn : c * (n : ℝ) ≤ (n : ℝ) := mul_le_of_le_one_left (Nat.cast_nonneg n) hc1
    exact Nat.floor_le_of_le (by exact_mod_cast hcn)
  let f : (Σ _ : Fin (Nat.floor (c * (n : ℝ))), Fin t) → Fin (t * n) :=
    fun p ↦ (π p.2 (Fin.castLE hfl p.1)).1
  have hinj : Function.Injective f := by
    rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ heq
    have hi : i₁ = i₂ := by
      by_contra hne
      have h1 : f ⟨k₁, i₁⟩ ∈ P i₁ := (π i₁ (Fin.castLE hfl k₁)).2
      have h2 : f ⟨k₂, i₂⟩ ∈ P i₂ := (π i₂ (Fin.castLE hfl k₂)).2
      rw [heq] at h1
      exact Finset.disjoint_left.mp (hdisj hne) h1 h2
    subst hi
    have hk' : Fin.castLE hfl k₁ = Fin.castLE hfl k₂ :=
      (π i₁).injective (Subtype.ext heq)
    have hk : k₁ = k₂ := Fin.ext (by simpa using congrArg Fin.val hk')
    subst hk
    rfl
  refine ⟨⟨⟨f, ?_⟩, hinj⟩⟩
  rintro ⟨k₁, i₁⟩ ⟨k₂, i₂⟩ hadj
  rw [SimpleGraph.cliqueUnion_adj] at hadj
  rcases hadj with ⟨hne, hk⟩
  dsimp only at hk
  subst hk
  have hi : i₁ ≠ i₂ := fun h ↦ hne (by subst h; rfl)
  exact hadj_all i₁ i₂ hi _ (π i₁ _).2 _ (π i₂ _).2

/-- For `c ∈ [0, 1]`, the threshold `MultipartiteCliquePackingThresholdProblem t c`
lies in `[0, 1]`. -/
theorem multipartiteCliquePackingThresholdProblem_mem_Icc {t : ℕ} {c : ℝ}
    (hc1 : c ≤ 1) :
    MultipartiteCliquePackingThresholdProblem t c ∈ Set.Icc (0 : ℝ) 1 := by
  rw [multipartiteCliquePackingThresholdProblem_def]
  set S : Set ℝ := {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ GuaranteesMultipartiteCliquePacking t c α}
  have h1 : (1 : ℝ) ∈ S := ⟨⟨zero_le_one, le_rfl⟩, guaranteesMultipartiteCliquePacking_one hc1⟩
  have hbdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
  refine ⟨le_csInf ⟨1, h1⟩ (fun _ hx ↦ hx.1.1), csInf_le hbdd h1⟩

/-- For `c = 0`, `MultipartiteCliquePackingThresholdProblem t 0 = 0`. -/
theorem multipartiteCliquePackingThresholdProblem_zero {t : ℕ} :
    MultipartiteCliquePackingThresholdProblem t 0 = 0 := by
  rw [multipartiteCliquePackingThresholdProblem_def]
  set S : Set ℝ := {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ GuaranteesMultipartiteCliquePacking t 0 α}
  have h0_guar : GuaranteesMultipartiteCliquePacking t 0 0 := by
    rw [guaranteesMultipartiteCliquePacking_iff]
    refine ⟨0, fun n _ G _ _ _ _ _ ↦ ?_⟩
    rw [zero_mul, Nat.floor_zero]
    refine ⟨⟨⟨fun p ↦ Fin.elim0 p.1, fun {p _} _ ↦ Fin.elim0 p.1⟩, fun p ↦ Fin.elim0 p.1⟩⟩
  have h0 : (0 : ℝ) ∈ S := ⟨⟨le_rfl, zero_le_one⟩, h0_guar⟩
  have hbdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
  exact le_antisymm (csInf_le hbdd h0) (le_csInf ⟨0, h0⟩ (fun _ hx ↦ hx.1.1))

/-- For `2 ≤ t` and `c = 1`, isolated vertices prevent any fixed density `α < 1` from
guaranteeing a `K_t`-factor, so `MultipartiteCliquePackingThresholdProblem t 1 = 1`. -/
theorem multipartiteCliquePackingThresholdProblem_one {t : ℕ} (ht : 2 ≤ t) :
    MultipartiteCliquePackingThresholdProblem t 1 = 1 := by
  rw [multipartiteCliquePackingThresholdProblem_def]
  set S : Set ℝ := {α : ℝ | α ∈ Set.Icc (0 : ℝ) 1 ∧ GuaranteesMultipartiteCliquePacking t 1 α}
  have h1 : (1 : ℝ) ∈ S :=
    ⟨⟨zero_le_one, le_rfl⟩, guaranteesMultipartiteCliquePacking_one le_rfl⟩
  have hbdd : BddBelow S := ⟨0, fun _ hx ↦ hx.1.1⟩
  refine le_antisymm (csInf_le hbdd h1) (le_csInf ⟨1, h1⟩ ?_)
  intro α ⟨hαIcc, hαG⟩
  by_contra! hlt
  rw [guaranteesMultipartiteCliquePacking_iff] at hαG
  obtain ⟨n₀, hn₀⟩ := hαG
  have h1α : 0 < 1 - α := sub_pos.mpr hlt
  obtain ⟨m, hm⟩ := exists_nat_gt (1 / (1 - α))
  let n : ℕ := max n₀ (max m 1)
  have hn_ge : n₀ ≤ n := le_max_left _ _
  have hn_pos : 0 < n := lt_of_lt_of_le zero_lt_one (le_trans (le_max_right _ _) (le_max_right _ _))
  have hm_lt : (m : ℝ) ≤ n := by
    exact_mod_cast le_trans (le_max_left m 1) (le_max_right n₀ (max m 1))
  have hα_bound : α ≤ 1 - 1 / (n : ℝ) := by
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hgt : 1 / (1 - α) < (n : ℝ) := lt_of_lt_of_le hm hm_lt
    have hmul : 1 < (n : ℝ) * (1 - α) := (div_lt_iff₀ h1α).mp hgt
    have hdiv : 1 / (n : ℝ) < 1 - α := (div_lt_iff₀ hn_r).mpr (by linarith)
    linarith
  let G : SimpleGraph (Fin (t * n)) :=
    { Adj := fun x y ↦ x.1 / n ≠ y.1 / n ∧ x.1 ≠ 0 ∧ y.1 ≠ 0
      symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
      loopless := ⟨fun _ h ↦ h.1 rfl⟩ }
  classical
  let P : Fin t → Finset (Fin (t * n)) := fun i ↦ Finset.univ.filter (fun x ↦ x.1 / n = i.1)
  have hP : G.IsMultipartiteWith P := by
    rw [SimpleGraph.isMultipartiteWith_iff]
    refine ⟨?_, ?_, ?_⟩
    · intro i j hij
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      have h1 := (Finset.mem_filter.mp hx1).2
      have h2 := (Finset.mem_filter.mp hx2).2
      exact hij (Fin.ext (h1.symm.trans h2))
    · ext x
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, iff_true, P, Finset.mem_filter]
      have hlt_mul : x.1 < n * t := mul_comm t n ▸ x.2
      exact ⟨⟨x.1 / n, Nat.div_lt_of_lt_mul hlt_mul⟩, rfl⟩
    · intro i u hu v hv hadj
      have hu' := (Finset.mem_filter.mp hu).2
      have hv' := (Finset.mem_filter.mp hv).2
      exact hadj.1 (hu'.trans hv'.symm)
  have hcard : ∀ i : Fin t, (P i).card = n := by
    intro i
    let φ : Fin n ↪ P i :=
      ⟨fun a ↦ ⟨⟨i.1 * n + a.1, by nlinarith [i.2, a.2]⟩, by
        simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
        rw [mul_comm i.1 n, Nat.mul_add_div hn_pos, Nat.div_eq_of_lt a.2, add_zero]⟩,
      fun a b hab ↦ by
        have hv : i.1 * n + a.1 = i.1 * n + b.1 := congrArg (fun z : P i ↦ z.1.1) hab
        exact Fin.ext (by omega)⟩
    have hsurj : Function.Surjective φ := by
      rintro ⟨x, hx⟩
      have hdiv : x.1 / n = i.1 := (Finset.mem_filter.mp hx).2
      have hmod : x.1 % n < n := Nat.mod_lt x.1 hn_pos
      refine ⟨⟨x.1 % n, hmod⟩, Subtype.ext (Fin.ext ?_)⟩
      dsimp [φ]
      calc
        i.1 * n + x.1 % n = n * (x.1 / n) + x.1 % n := by rw [hdiv, mul_comm]
        _ = x.1 := Nat.div_add_mod x.1 n
    rw [← Fintype.card_coe]
    exact (Fintype.card_of_bijective ⟨φ.injective, hsurj⟩).symm.trans (Fintype.card_fin n)
  have hdens : ∀ i j : Fin t, i ≠ j → α ≤ (G.edgeDensity (P i) (P j) : ℝ) := by
    intro i j hij
    have hsub : ((P i).erase ⟨0, by positivity⟩) ×ˢ ((P j).erase ⟨0, by positivity⟩) ⊆
        G.interedges (P i) (P j) := by
      rintro ⟨u, v⟩ huv
      rcases Finset.mem_product.mp huv with ⟨hu, hv⟩
      have huP : u ∈ P i := Finset.mem_of_mem_erase hu
      have hvP : v ∈ P j := Finset.mem_of_mem_erase hv
      have hu0 : u.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hu).1 (Fin.ext h)
      have hv0 : v.1 ≠ 0 := fun h ↦ (Finset.mem_erase.mp hv).1 (Fin.ext h)
      have huv_div : u.1 / n ≠ v.1 / n := by
        intro heq
        apply hij
        exact Fin.ext ((Finset.mem_filter.mp huP).2.symm.trans
          (heq.trans (Finset.mem_filter.mp hvP).2))
      exact Rel.mem_interedges_iff.mpr ⟨huP, hvP, ⟨huv_div, hu0, hv0⟩⟩
    have hcard_ge : (n - 1) * n ≤ (G.interedges (P i) (P j)).card := by
      have hc1 : n - 1 ≤ ((P i).erase ⟨0, by positivity⟩).card := by
        have := Finset.pred_card_le_card_erase (s := P i) (a := ⟨0, by positivity⟩)
        rw [hcard i] at this
        exact this
      have hc2 : n - 1 ≤ ((P j).erase ⟨0, by positivity⟩).card := by
        have := Finset.pred_card_le_card_erase (s := P j) (a := ⟨0, by positivity⟩)
        rw [hcard j] at this
        exact this
      by_cases hi0 : i.1 = 0
      · have hj0 : j.1 ≠ 0 := fun h ↦ hij (Fin.ext (hi0.trans h.symm))
        have h0j : (⟨0, by positivity⟩ : Fin (t * n)) ∉ P j := by
          simp only [P, Finset.mem_filter, Finset.mem_univ, Nat.zero_div, true_and]
          exact fun h ↦ hj0 h.symm
        have hc2' : ((P j).erase ⟨0, by positivity⟩).card = n := by
          rw [Finset.erase_eq_of_notMem h0j, hcard j]
        calc
          (n - 1) * n ≤ ((P i).erase ⟨0, by positivity⟩).card *
              ((P j).erase ⟨0, by positivity⟩).card := by
            rw [hc2']
            exact Nat.mul_le_mul_right n hc1
          _ = (((P i).erase ⟨0, by positivity⟩) ×ˢ ((P j).erase ⟨0, by positivity⟩)).card :=
            (Finset.card_product _ _).symm
          _ ≤ (G.interedges (P i) (P j)).card := Finset.card_le_card hsub
      · have h0i : (⟨0, by positivity⟩ : Fin (t * n)) ∉ P i := by
          simp only [P, Finset.mem_filter, Finset.mem_univ, Nat.zero_div, true_and]
          exact fun h ↦ hi0 h.symm
        have hc1' : ((P i).erase ⟨0, by positivity⟩).card = n := by
          rw [Finset.erase_eq_of_notMem h0i, hcard i]
        calc
          (n - 1) * n = n * (n - 1) := mul_comm _ _
          _ ≤ ((P i).erase ⟨0, by positivity⟩).card *
              ((P j).erase ⟨0, by positivity⟩).card := by
            rw [hc1']
            exact Nat.mul_le_mul_left n hc2
          _ = (((P i).erase ⟨0, by positivity⟩) ×ˢ ((P j).erase ⟨0, by positivity⟩)).card :=
            (Finset.card_product _ _).symm
          _ ≤ (G.interedges (P i) (P j)).card := Finset.card_le_card hsub
    have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
    have hdens_ge : 1 - 1 / (n : ℝ) ≤ (G.edgeDensity (P i) (P j) : ℝ) := by
      rw [SimpleGraph.edgeDensity_def]
      push_cast
      rw [hcard i, hcard j]
      have hcast : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
        rw [Nat.cast_sub (Nat.succ_le_of_lt hn_pos), Nat.cast_one]
      have hnum : ((n : ℝ) - 1) * (n : ℝ) ≤ ((G.interedges (P i) (P j)).card : ℝ) := by
        rw [← hcast]
        exact_mod_cast hcard_ge
      calc
        1 - 1 / (n : ℝ) = (((n : ℝ) - 1) * (n : ℝ)) / ((n : ℝ) * (n : ℝ)) := by
          field_simp [hn_r.ne']
        _ ≤ ((G.interedges (P i) (P j)).card : ℝ) / ((n : ℝ) * (n : ℝ)) := by
          gcongr
    exact hα_bound.trans hdens_ge
  have hcont := hn₀ n hn_ge G P hP hcard hdens
  rw [one_mul, Nat.floor_natCast] at hcont
  obtain ⟨emb⟩ := hcont
  let idx0 : Fin t := ⟨0, by omega⟩
  let idx1 : Fin t := ⟨1, ht⟩
  have h01 : idx0 ≠ idx1 := fun h ↦ by
    have := congrArg Fin.val h
    dsimp only [idx0, idx1] at this
    omega
  have htn_pos : 0 < t * n := Nat.mul_pos (by omega) hn_pos
  have hz0 : (⟨0, htn_pos⟩ : Fin (t * n)) ∈ P idx0 :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, Nat.zero_div n⟩
  have h_in_P0 : ∀ k : Fin n, ∃ i : Fin t, emb ⟨k, i⟩ ∈ (P idx0).erase ⟨0, htn_pos⟩ := by
    intro k
    let g_part : Fin t → Fin t := fun i ↦ ⟨(emb ⟨k, i⟩).1 / n,
      Nat.div_lt_of_lt_mul (mul_comm t n ▸ (emb ⟨k, i⟩).2)⟩
    have hg_inj : Function.Injective g_part := by
      intro i₁ i₂ heq
      by_contra hne
      have hadj_dc : (SimpleGraph.cliqueUnion (fun _ : Fin n ↦ t)).Adj ⟨k, i₁⟩ ⟨k, i₂⟩ :=
        SimpleGraph.cliqueUnion_adj_mk_self.mpr hne
      exact (emb.toHom.map_rel hadj_dc).1 (congrArg Fin.val heq)
    have hg_surj : Function.Surjective g_part := Finite.injective_iff_surjective.mp hg_inj
    obtain ⟨i, hi⟩ := hg_surj idx0
    have hmemP : emb ⟨k, i⟩ ∈ P idx0 := by
      simp only [P, Finset.mem_filter, Finset.mem_univ, true_and]
      exact congrArg Fin.val hi
    have hne_i : ∃ j : Fin t, i ≠ j := by
      by_cases hi0 : i = idx0
      · exact ⟨idx1, hi0 ▸ h01⟩
      · exact ⟨idx0, hi0⟩
    obtain ⟨j, hij⟩ := hne_i
    have hadj_dc : (SimpleGraph.cliqueUnion (fun _ : Fin n ↦ t)).Adj ⟨k, i⟩ ⟨k, j⟩ :=
      SimpleGraph.cliqueUnion_adj_mk_self.mpr hij
    have hne0 : emb ⟨k, i⟩ ≠ ⟨0, htn_pos⟩ := fun h ↦
      (emb.toHom.map_rel hadj_dc).2.1 (congrArg Fin.val h)
    exact ⟨i, Finset.mem_erase.mpr ⟨hne0, hmemP⟩⟩
  choose pick hpick using h_in_P0
  let ψ : Fin n → ((P idx0).erase ⟨0, htn_pos⟩) := fun k ↦ ⟨emb ⟨k, pick k⟩, hpick k⟩
  have hψ_inj : Function.Injective ψ := fun k₁ k₂ heq ↦ by
    have heq' := emb.injective' (congrArg Subtype.val heq)
    exact congrArg Sigma.fst heq'
  have hle_card := Fintype.card_le_of_injective ψ hψ_inj
  have hcard_erase : ((P idx0).erase ⟨0, htn_pos⟩).card = n - 1 := by
    rw [Finset.card_erase_of_mem hz0, hcard idx0]
  simp only [Fintype.card_fin, Fintype.card_coe, hcard_erase] at hle_card
  omega

end ConjecturesAndProblems

end Papers.arxiv_2503_05218

