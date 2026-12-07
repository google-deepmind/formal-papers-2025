module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adil Chhabra, Christian Schulz, Bora Uçar,
   Loris Wilwert, "Near-Optimal Minimum Cuts in Hypergraphs at Scale", arXiv:2504.19842,
   https://arxiv.org/abs/2504.19842. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_19842.ExactReductions

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Graph-Edge Exact Reduction Rules 5–7 (`arXiv:2504.19842`, Section 3.1)

This module formalizes the three graph-edge exact reduction rules (Rules 5–7, applied to
hyperedges of size 2 inside an arbitrary weighted multi-hypergraph) from Chhabra, Schulz, Uçar,
and Wilwert, *Near-Optimal Minimum Cuts in Hypergraphs at Scale* (`arXiv:2504.19842`, `main.tex`,
Section 3.1, lines 250–279).

## Main results

- **Rule 5 (`ImbalancedVertex`, `main.tex:250-261, 275-278`)**:
  `cutVal_erase_le_add_weightedDegree_sub`, `cutVal_insert_le_add_weightedDegree_sub`,
  `imbalancedVertex_single_contract_minCut` (valid even with non-strict `≤`),
  `imbalancedVertex_strict_not_cut_by_minCut`, `imbalancedVertex_strict_batch_contract_minCut`
  (simultaneous contraction under strict `<`).
- **Rule 6 (`ImbalancedTriangle`, `main.tex:263-267, 278`)**:
  `cutVal_erase_le_add_weightedDegree_sub_two`, `cutVal_insert_le_add_weightedDegree_sub_two`,
  `imbalancedTriangle_single_contract_minCut` (repaired Padberg–Rinaldi conjunctive `and`),
  `imbalancedTriangle_matching_contract_minCut` (vertex-disjoint matching contraction matching
  per-vertex marking on `main.tex:278`), `imbalancedTriangle_strict_batch_contract_minCut`.
- **Rule 7 (`HeavyNeighborhood`, `main.tex:269-273`)**:
  `heavyNeighborhood_cutVal_ge`, `heavyNeighborhood_contract_minCut`,
  `heavyNeighborhood_batch_contract_minCut`.
-/

public section

open scoped Finset

namespace Papers.arxiv_2504_19842

/-! ### Reduction Rule 5: `ImbalancedVertex` (`main.tex:250-261, 275-278`) -/

section Rule5ImbalancedVertex

variable {V W E : Type*}

/-- Core vertex-shifting inequality for a size-2 hyperedge `e = {u, v}`: removing `u` from a cut
`A` that separates `u ∈ A` from `v ∉ A` changes the cut value by at most `d_ω(u) - 2 ω(e)`.
Valid even when other edges incident to `u` are arbitrary-size hyperedges. -/
theorem cutVal_erase_le_add_weightedDegree_sub [DecidableEq V] {H : MultiHypergraph V E}
    {ω : E → ℝ} (hω : ∀ f ∈ H.edges, 0 ≤ ω f) {A : Finset V} {u v : V}
    (huA : u ∈ A) (hvA : v ∉ A) {e : E} (he : e ∈ H.edges) (hinc : H.inc e = {u, v}) :
    H.cutVal ω (A.erase u) ≤ H.cutVal ω A + weightedDegree H ω u - 2 * ω e := by
  classical
  have he_cutA : e ∈ H.cutEdges A := by
    rw [MultiHypergraph.mem_cutEdges_iff]
    exact ⟨he, ⟨u, by rw [hinc]; simp, huA⟩, ⟨v, by rw [hinc]; simp, hvA⟩⟩
  have he_notA' : e ∉ H.cutEdges (A.erase u) := by
    rw [MultiHypergraph.mem_cutEdges_iff]
    rintro ⟨_, ⟨x, hx, hxA'⟩, _⟩
    rw [hinc] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (Finset.mem_erase.mp hxA').1 rfl
    · rw [Finset.mem_singleton.mp hx] at hxA'
      exact hvA (Finset.mem_erase.mp hxA').2
  have hnew_sub : H.cutEdges (A.erase u) \ H.cutEdges A ⊆ (H.incEdges u).erase e := by
    intro f hf
    obtain ⟨hfA', hfnotA⟩ := Finset.mem_sdiff.mp hf
    have hfH : f ∈ H.edges := H.cutEdges_subset_edges _ hfA'
    have hne : f ≠ e := fun h ↦ he_notA' (h ▸ hfA')
    refine Finset.mem_erase.mpr ⟨hne, H.mem_incEdges_iff.mpr ⟨hfH, ?_⟩⟩
    by_contra hunot
    apply hfnotA
    rw [MultiHypergraph.mem_cutEdges_iff] at hfA' ⊢
    obtain ⟨_, ⟨x, hx, hxA'⟩, ⟨y, hy, hyA'⟩⟩ := hfA'
    refine ⟨hfH, ⟨x, hx, (Finset.mem_erase.mp hxA').2⟩, ⟨y, hy, ?_⟩⟩
    intro hyA
    have hyne : y ≠ u := fun h ↦ hunot (h ▸ hy)
    exact hyA' (Finset.mem_erase.mpr ⟨hyne, hyA⟩)
  have he_inc : e ∈ H.incEdges u := H.mem_incEdges_iff.mpr ⟨he, by rw [hinc]; simp⟩
  have hsum_bal :
      H.cutVal ω (A.erase u) + ∑ f ∈ H.cutEdges A \ H.cutEdges (A.erase u), ω f =
        H.cutVal ω A + ∑ f ∈ H.cutEdges (A.erase u) \ H.cutEdges A, ω f := by
    rw [MultiHypergraph.cutVal_def, MultiHypergraph.cutVal_def]
    have h1 : ∑ f ∈ H.cutEdges (A.erase u) \ H.cutEdges A, ω f +
        ∑ f ∈ H.cutEdges (A.erase u) ∩ H.cutEdges A, ω f =
        ∑ f ∈ H.cutEdges (A.erase u), ω f := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
    have h2 : ∑ f ∈ H.cutEdges A \ H.cutEdges (A.erase u), ω f +
        ∑ f ∈ H.cutEdges A ∩ H.cutEdges (A.erase u), ω f =
        ∑ f ∈ H.cutEdges A, ω f := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
    rw [Finset.inter_comm] at h2
    linarith
  have hsaved : ω e ≤ ∑ f ∈ H.cutEdges A \ H.cutEdges (A.erase u), ω f := by
    calc ω e = ∑ f ∈ ({e} : Finset E), ω f := (Finset.sum_singleton _ _).symm
      _ ≤ ∑ f ∈ H.cutEdges A \ H.cutEdges (A.erase u), ω f :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.singleton_subset_iff.mpr (Finset.mem_sdiff.mpr ⟨he_cutA, he_notA'⟩))
          (fun f hf _ ↦ hω f (H.cutEdges_subset_edges A (Finset.mem_sdiff.mp hf).1))
  have hadded : ∑ f ∈ H.cutEdges (A.erase u) \ H.cutEdges A, ω f ≤
      weightedDegree H ω u - ω e := by
    have hdeg_split : ∑ f ∈ (H.incEdges u).erase e, ω f + ω e = weightedDegree H ω u := by
      rw [weightedDegree_eq_sum]
      exact Finset.sum_erase_add _ _ he_inc
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hnew_sub
      (fun f hf _ ↦ hω f (H.incEdges_subset_edges u (Finset.mem_erase.mp hf).2))
    linarith
  linarith

/-- Symmetric vertex-shifting inequality: inserting `v ∉ A` into `A` (with `u ∈ A`, `e = {u, v}`)
changes the cut value by at most `d_ω(v) - 2 ω(e)`. -/
theorem cutVal_insert_le_add_weightedDegree_sub [DecidableEq V] {H : MultiHypergraph V E}
    {ω : E → ℝ} (hω : ∀ f ∈ H.edges, 0 ≤ ω f) {A : Finset V} {u v : V}
    (huA : u ∈ A) (hvA : v ∉ A) {e : E} (he : e ∈ H.edges) (hinc : H.inc e = {u, v}) :
    H.cutVal ω (insert v A) ≤ H.cutVal ω A + weightedDegree H ω v - 2 * ω e := by
  have hvH : v ∈ H.verts := H.inc_subset_verts he (by rw [hinc]; simp)
  have hcomp_eq : H.verts \ insert v A = (H.verts \ A).erase v := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [← H.cutVal_sdiff_verts ω (insert v A), hcomp_eq, ← H.cutVal_sdiff_verts ω A]
  exact cutVal_erase_le_add_weightedDegree_sub hω
    (Finset.mem_sdiff.mpr ⟨hvH, hvA⟩) (fun h ↦ (Finset.mem_sdiff.mp h).2 huA) he
    (by rw [hinc, Finset.pair_comm])

/-- Helper: when `H.cutVal ω A < lamHat ≤ δ_ω(H)` and no singleton edge has positive weight, both
sides of the non-trivial cut `A` have size `≥ 2`. -/
theorem minCut_blocks_card_ge_two [DecidableEq V] {H : MultiHypergraph V E} {ω : E → ℝ}
    {lamHat : ℝ} (hno_sing : ∀ f ∈ H.edges, #(H.inc f) = 1 → ω f = 0)
    (hlam_deg : lamHat ≤ minWeightedDegree H ω)
    {A : Finset V} (hA : IsNonTrivialCut H A) (hval : H.cutVal ω A < lamHat) :
    2 ≤ #A ∧ 2 ≤ #(H.verts \ A) := by
  constructor
  · by_contra hlt
    have h1 : #A = 1 := by
      have hpos : 0 < #A := Finset.card_pos.mpr hA.nonempty
      omega
    obtain ⟨u, rfl⟩ := Finset.card_eq_one.mp h1
    have huH : u ∈ H.verts := hA.subset_verts (Finset.mem_singleton_self u)
    have hcut_eq := cutVal_singleton_eq_weightedDegree ω u hno_sing
    have hle := minWeightedDegree_le ω huH
    linarith
  · by_contra hlt
    have hcomp := hA.sdiff_verts
    have h1 : #(H.verts \ A) = 1 := by
      have hpos : 0 < #(H.verts \ A) := Finset.card_pos.mpr hcomp.nonempty
      omega
    obtain ⟨v, hv_eq⟩ := Finset.card_eq_one.mp h1
    have hvH : v ∈ H.verts := hcomp.subset_verts (hv_eq ▸ Finset.mem_singleton_self v)
    have hcut_eq : H.cutVal ω A = weightedDegree H ω v := by
      rw [← H.cutVal_sdiff_verts ω A, hv_eq]
      exact cutVal_singleton_eq_weightedDegree ω v hno_sing
    have hle := minWeightedDegree_le ω hvH
    linarith

/-- Helper: a cut respecting `contractMap {u, v} u` is equivalent to `u ∈ B ↔ v ∈ B`. -/
private lemma cutRespects_pair_of_iff [DecidableEq V] {H : MultiHypergraph V E} {e : E} {u v : V}
    (he : e ∈ H.edges) (hinc : H.inc e = {u, v}) {B : Finset V} (hsame : u ∈ B ↔ v ∈ B) :
    CutRespects H (contractMap (H.inc e) u) B := by
  have hu_mem : u ∈ H.inc e := by rw [hinc]; simp
  refine (cutRespects_contractMap_iff (H.inc_subset_verts he) hu_mem).mpr ?_
  intro x hx y hy
  rw [hinc, Finset.mem_insert, Finset.mem_singleton] at hx hy
  rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto

/-- Helper: inserting `a ∉ A` into a non-trivial cut `A` with `2 ≤ #(H.verts \ A)` yields a
non-trivial cut. -/
private lemma isNonTrivialCut_insert [DecidableEq V] {H : MultiHypergraph V E} {A : Finset V}
    (hA : IsNonTrivialCut H A) (hB2 : 2 ≤ #(H.verts \ A)) {a : V} (haH : a ∈ H.verts)
    (haA : a ∉ A) : IsNonTrivialCut H (insert a A) := by
  refine isNonTrivialCut_iff_nonempty_ssubset.mpr
    ⟨⟨a, Finset.mem_insert_self a A⟩,
      Finset.ssubset_iff_subset_ne.mpr ⟨Finset.insert_subset_iff.mpr ⟨haH, hA.subset_verts⟩, ?_⟩⟩
  intro heqV
  have hcardV : #H.verts = #A + 1 := by rw [← heqV, Finset.card_insert_of_notMem haA]
  have hsum : #(H.verts \ A) + #A = #H.verts := Finset.card_sdiff_add_card_eq_card hA.subset_verts
  omega

/-- Helper: erasing `a ∈ A` from a non-trivial cut `A` with `2 ≤ #A` yields a non-trivial cut. -/
private lemma isNonTrivialCut_erase [DecidableEq V] {H : MultiHypergraph V E} {A : Finset V}
    (hA : IsNonTrivialCut H A) (hA2 : 2 ≤ #A) {a : V} (haA : a ∈ A) :
    IsNonTrivialCut H (A.erase a) :=
  isNonTrivialCut_iff_nonempty_ssubset.mpr
    ⟨Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haA]; omega),
      lt_of_lt_of_le (Finset.erase_ssubset haA) hA.subset_verts⟩

/-- **Reduction Rule 5 (`ImbalancedVertex`, `main.tex:250-254`) — single contraction (even with
non-strict `≤`)**: Contracting a size-2 hyperedge `e = {u, v}` with `d_ω(u) ≤ 2 ω(e)` or
`d_ω(v) ≤ 2 ω(e)` preserves the exact minimum-cut invariant whenever `lamHat ≤ δ_ω(H)` and no
singleton hyperedge has positive weight. -/
theorem imbalancedVertex_single_contract_minCut [DecidableEq V] {H : MultiHypergraph V E}
    {ω : E → ℝ} {lamHat : ℝ} (hV : 2 ≤ #H.verts) (hω : ∀ f ∈ H.edges, 0 ≤ ω f)
    (hle : minCut H ω ≤ lamHat)
    (hno_sing : ∀ f ∈ H.edges, #(H.inc f) = 1 → ω f = 0)
    (hlam_deg : lamHat ≤ minWeightedDegree H ω)
    {e : E} (he : e ∈ H.edges) {u v : V} (huv : u ≠ v) (hinc : H.inc e = {u, v})
    (himb : weightedDegree H ω u ≤ 2 * ω e ∨ weightedDegree H ω v ≤ 2 * ω e) :
    (#(contractEdge H e u).verts = 1 → minCut H ω = lamHat) ∧
      (2 ≤ #(contractEdge H e u).verts →
        min lamHat (minCut (contractEdge H e u) ω) = minCut H ω) := by
  have hu_mem : u ∈ H.inc e := by rw [hinc]; simp
  have hle_or_eq : minCut H ω = lamHat ∨ minCut H ω < lamHat := eq_or_lt_of_le hle
  constructor
  · intro h1
    rcases hle_or_eq with heq | hlt
    · exact heq
    · exfalso
      obtain ⟨A, hA, hval⟩ := exists_minCut ω hV
      have ⟨hA2, hB2⟩ := minCut_blocks_card_ge_two hno_sing hlam_deg hA (hval ▸ hlt)
      have hcardH : #H.verts ≤ 2 := by
        have hsub : H.verts ⊆ {u, v} := by
          intro x hx
          by_contra hxnot
          have huV' : u ∈ (contractSet H (H.inc e) u).verts :=
            mem_contractSet_verts_iff.mpr
              ⟨u, H.inc_subset_verts he hu_mem, contractMap_of_mem hu_mem⟩
          have hxnot_e : x ∉ H.inc e := by rw [hinc]; exact hxnot
          have hxV' : x ∈ (contractSet H (H.inc e) u).verts :=
            mem_contractSet_verts_iff.mpr ⟨x, hx, contractMap_of_notMem hxnot_e⟩
          have hux : u ≠ x := fun h ↦ hxnot (by simp [h])
          have h2 : 2 ≤ #(contractSet H (H.inc e) u).verts := by
            calc 2 = #({u, x} : Finset V) := (Finset.card_pair hux).symm
              _ ≤ #(contractSet H (H.inc e) u).verts := Finset.card_le_card (by
                intro y hy; rcases Finset.mem_insert.mp hy with rfl | hy
                · exact huV'
                · rw [Finset.mem_singleton.mp hy]; exact hxV')
          rw [← contractEdge_verts] at h2
          omega
        exact le_trans (Finset.card_le_card hsub) (by rw [Finset.card_pair huv])
      have hsum : #(H.verts \ A) + #A = #H.verts :=
        Finset.card_sdiff_add_card_eq_card hA.subset_verts
      omega
  · intro h2
    have h2' : 2 ≤ #(contractSet H (H.inc e) u).verts := by
      rw [← contractEdge_verts]; exact h2
    rw [minCut_contractEdge_eq_contractSet ω e u h2', contractSet_eq_contract]
    rw [contractSet_eq_contract] at h2'
    rcases hle_or_eq with heq | hlt
    · rw [heq]
      exact min_eq_left (heq ▸ minCut_le_minCut_contract ω (contractMap (H.inc e) u) h2')
    · suffices hex : ∃ B, IsNonTrivialCut H B ∧ CutRespects H (contractMap (H.inc e) u) B ∧
          H.cutVal ω B = minCut H ω by
        rw [exactContraction_minCut h2' hex]
        exact min_eq_right (le_of_lt hlt)
      obtain ⟨A, hA, hval⟩ := exists_minCut ω hV
      by_cases hsame : u ∈ A ↔ v ∈ A
      · exact ⟨A, hA, cutRespects_pair_of_iff he hinc hsame, hval⟩
      · have ⟨hA2, hB2⟩ := minCut_blocks_card_ge_two hno_sing hlam_deg hA (hval ▸ hlt)
        have hshift : ∀ (a b : V), H.inc e = {a, b} → weightedDegree H ω a ≤ 2 * ω e →
            (a ∈ A ↔ b ∉ A) →
            ∃ B, IsNonTrivialCut H B ∧ (a ∈ B ↔ b ∈ B) ∧ H.cutVal ω B = minCut H ω := by
          intro a b hinc_ab himb_a hsep_ab
          by_cases haA : a ∈ A
          · have hbA : b ∉ A := hsep_ab.mp haA
            have hBcut := isNonTrivialCut_erase hA hA2 haA
            have hleB := cutVal_erase_le_add_weightedDegree_sub hω haA hbA he hinc_ab
            have hBval : H.cutVal ω (A.erase a) = minCut H ω :=
              le_antisymm (by linarith) (minCut_le_cutVal ω hBcut)
            exact ⟨A.erase a, hBcut, by simp [Finset.mem_erase, hbA], hBval⟩
          · have hbA : b ∈ A := by tauto
            have haH : a ∈ H.verts := H.inc_subset_verts he (by rw [hinc_ab]; simp)
            have hBcut := isNonTrivialCut_insert hA hB2 haH haA
            have hleB := cutVal_insert_le_add_weightedDegree_sub hω hbA haA he
              (by rw [hinc_ab, Finset.pair_comm])
            have hBval : H.cutVal ω (insert a A) = minCut H ω :=
              le_antisymm (by linarith) (minCut_le_cutVal ω hBcut)
            exact ⟨insert a A, hBcut, by simp [Finset.mem_insert, hbA], hBval⟩
        obtain ⟨B, hBcut, hBsame, hBval⟩ :
            ∃ B, IsNonTrivialCut H B ∧ (u ∈ B ↔ v ∈ B) ∧ H.cutVal ω B = minCut H ω := by
          rcases himb with himb_u | himb_v
          · exact hshift u v hinc himb_u (by tauto)
          · obtain ⟨B, hB1, hB2, hB3⟩ :=
              hshift v u (by rw [hinc, Finset.pair_comm]) himb_v (by tauto)
            exact ⟨B, hB1, hB2.symm, hB3⟩
        exact ⟨B, hBcut, cutRespects_pair_of_iff he hinc hBsame, hBval⟩

/-- **Strict Reduction Rule 5 (`main.tex:251, 276`)**: Under strict inequality
`d_ω(u) < 2 ω(e) ∨ d_ω(v) < 2 ω(e)`, NO minimum cut of value `< lamHat ≤ δ_ω(H)` can cross `e`. -/
theorem imbalancedVertex_strict_not_cut_by_minCut [DecidableEq V] {H : MultiHypergraph V E}
    {ω : E → ℝ} {lamHat : ℝ} (hω : ∀ f ∈ H.edges, 0 ≤ ω f)
    (hno_sing : ∀ f ∈ H.edges, #(H.inc f) = 1 → ω f = 0)
    (hlam_deg : lamHat ≤ minWeightedDegree H ω)
    {e : E} (he : e ∈ H.edges) {u v : V} (hinc : H.inc e = {u, v})
    (himb : weightedDegree H ω u < 2 * ω e ∨ weightedDegree H ω v < 2 * ω e)
    {A : Finset V} (hA : IsNonTrivialCut H A) (hmin : H.cutVal ω A = minCut H ω)
    (hlt : minCut H ω < lamHat) : u ∈ A ↔ v ∈ A := by
  by_contra hsep
  have ⟨hA2, hB2⟩ := minCut_blocks_card_ge_two hno_sing hlam_deg hA (hmin ▸ hlt)
  have hcontra : ∀ (a b : V), H.inc e = {a, b} → weightedDegree H ω a < 2 * ω e →
      (a ∈ A ↔ b ∉ A) → False := by
    intro a b hinc_ab himb_a hsep_ab
    by_cases haA : a ∈ A
    · have hbA : b ∉ A := hsep_ab.mp haA
      have hBcut := isNonTrivialCut_erase hA hA2 haA
      have hleB := cutVal_erase_le_add_weightedDegree_sub hω haA hbA he hinc_ab
      have hge := minCut_le_cutVal ω hBcut
      linarith
    · have hbA : b ∈ A := by tauto
      have haH : a ∈ H.verts := H.inc_subset_verts he (by rw [hinc_ab]; simp)
      have hBcut := isNonTrivialCut_insert hA hB2 haH haA
      have hleB := cutVal_insert_le_add_weightedDegree_sub hω hbA haA he
        (by rw [hinc_ab, Finset.pair_comm])
      have hge := minCut_le_cutVal ω hBcut
      linarith
  rcases himb with himb_u | himb_v
  · exact hcontra u v hinc himb_u (by tauto)
  · exact hcontra v u (by rw [hinc, Finset.pair_comm]) himb_v (by tauto)

/-- **Strict Reduction Rule 5 (`main.tex:251, 276`) — simultaneous batch contraction**: Contracting
along ANY map `φ` whose fibers are generated by strict Rule-5 edges preserves the exact
minimum-cut invariant. -/
theorem imbalancedVertex_strict_batch_contract_minCut [DecidableEq V] {H : MultiHypergraph V E}
    {ω : E → ℝ} {φ : V → W} {lamHat : ℝ} (hV : 2 ≤ #H.verts) (hω : ∀ f ∈ H.edges, 0 ≤ ω f)
    (hle : minCut H ω ≤ lamHat)
    (hno_sing : ∀ f ∈ H.edges, #(H.inc f) = 1 → ω f = 0)
    (hlam_deg : lamHat ≤ minWeightedDegree H ω)
    (hgen : ∀ u ∈ H.verts, ∀ v ∈ H.verts, φ u = φ v →
      Relation.ReflTransGen
        (fun x y ↦ ∃ e ∈ H.edges, x ≠ y ∧ H.inc e = {x, y} ∧
          (weightedDegree H ω x < 2 * ω e ∨ weightedDegree H ω y < 2 * ω e))
        u v) :
    (#(H.contract φ).verts = 1 → minCut H ω = lamHat) ∧
      (2 ≤ #(H.contract φ).verts → min lamHat (minCut (H.contract φ) ω) = minCut H ω) := by
  apply minCutRespects_contract_minCut hV hle
  intro A hA hmin hlt
  by_contra hnot
  obtain ⟨x, y, ⟨e, he, _, hinc, himb⟩, hsep⟩ :=
    exists_rel_split_of_not_cutRespects hgen hnot
  have hsame := imbalancedVertex_strict_not_cut_by_minCut hω hno_sing hlam_deg
    he hinc himb hA hmin hlt
  tauto

end Rule5ImbalancedVertex

/-! ### Reduction Rule 6: `ImbalancedTriangle` (`main.tex:263-267, 278`) -/

section Rule6ImbalancedTriangle

variable {V W E : Type*}

/-- Triangle vertex-shifting inequality: removing `u ∈ A` when two distinct size-2 edges
`e_uv = {u, v}` and `e_uw = {u, w}` both cross `A` (`v, w ∉ A`) changes the cut value by at most
`d_ω(u) - 2 (ω(e_uv) + ω(e_uw))`. Valid even with arbitrary-size hyperedges incident to `u`. -/
theorem cutVal_erase_le_add_weightedDegree_sub_two [DecidableEq V] {H : MultiHypergraph V E}
    {ω : E → ℝ} (hω : ∀ f ∈ H.edges, 0 ≤ ω f) {A : Finset V} {u v w : V}
    (hvw : v ≠ w) (huA : u ∈ A) (hvA : v ∉ A) (hwA : w ∉ A)
    {e_uv e_uw : E} (huv_e : e_uv ∈ H.edges) (huw_e : e_uw ∈ H.edges)
    (hinc_uv : H.inc e_uv = {u, v}) (hinc_uw : H.inc e_uw = {u, w}) :
    H.cutVal ω (A.erase u) ≤ H.cutVal ω A + weightedDegree H ω u - 2 * (ω e_uv + ω e_uw) := by
  classical
  have hne_e : e_uv ≠ e_uw := by
    intro h
    have hv_in : v ∈ H.inc e_uw := h ▸ (by rw [hinc_uv]; simp)
    rw [hinc_uw] at hv_in
    rcases Finset.mem_insert.mp hv_in with rfl | hv_w
    · exact hvA huA
    · exact hvw (Finset.mem_singleton.mp hv_w)
  have huv_cutA : e_uv ∈ H.cutEdges A := by
    rw [MultiHypergraph.mem_cutEdges_iff]
    exact ⟨huv_e, ⟨u, by rw [hinc_uv]; simp, huA⟩, ⟨v, by rw [hinc_uv]; simp, hvA⟩⟩
  have huw_cutA : e_uw ∈ H.cutEdges A := by
    rw [MultiHypergraph.mem_cutEdges_iff]
    exact ⟨huw_e, ⟨u, by rw [hinc_uw]; simp, huA⟩, ⟨w, by rw [hinc_uw]; simp, hwA⟩⟩
  have huv_notA' : e_uv ∉ H.cutEdges (A.erase u) := by
    rw [MultiHypergraph.mem_cutEdges_iff]
    rintro ⟨_, ⟨x, hx, hxA'⟩, _⟩
    rw [hinc_uv] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (Finset.mem_erase.mp hxA').1 rfl
    · rw [Finset.mem_singleton.mp hx] at hxA'
      exact hvA (Finset.mem_erase.mp hxA').2
  have huw_notA' : e_uw ∉ H.cutEdges (A.erase u) := by
    rw [MultiHypergraph.mem_cutEdges_iff]
    rintro ⟨_, ⟨x, hx, hxA'⟩, _⟩
    rw [hinc_uw] at hx
    rcases Finset.mem_insert.mp hx with rfl | hx
    · exact (Finset.mem_erase.mp hxA').1 rfl
    · rw [Finset.mem_singleton.mp hx] at hxA'
      exact hwA (Finset.mem_erase.mp hxA').2
  have hnew_sub : H.cutEdges (A.erase u) \ H.cutEdges A ⊆ H.incEdges u \ {e_uv, e_uw} := by
    intro f hf
    obtain ⟨hfA', hfnotA⟩ := Finset.mem_sdiff.mp hf
    have hfH : f ∈ H.edges := H.cutEdges_subset_edges _ hfA'
    have hnotpair : f ∉ ({e_uv, e_uw} : Finset E) := by
      intro hp
      rcases Finset.mem_insert.mp hp with rfl | hp
      · exact huv_notA' hfA'
      · rw [Finset.mem_singleton.mp hp] at hfA'; exact huw_notA' hfA'
    refine Finset.mem_sdiff.mpr ⟨H.mem_incEdges_iff.mpr ⟨hfH, ?_⟩, hnotpair⟩
    by_contra hunot
    apply hfnotA
    rw [MultiHypergraph.mem_cutEdges_iff] at hfA' ⊢
    obtain ⟨_, ⟨x, hx, hxA'⟩, ⟨y, hy, hyA'⟩⟩ := hfA'
    refine ⟨hfH, ⟨x, hx, (Finset.mem_erase.mp hxA').2⟩, ⟨y, hy, ?_⟩⟩
    intro hyA
    have hyne : y ≠ u := fun h ↦ hunot (h ▸ hy)
    exact hyA' (Finset.mem_erase.mpr ⟨hyne, hyA⟩)
  have hpair_inc : ({e_uv, e_uw} : Finset E) ⊆ H.incEdges u := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact H.mem_incEdges_iff.mpr ⟨huv_e, by rw [hinc_uv]; simp⟩
    · rw [Finset.mem_singleton.mp hf]
      exact H.mem_incEdges_iff.mpr ⟨huw_e, by rw [hinc_uw]; simp⟩
  have hsum_bal :
      H.cutVal ω (A.erase u) + ∑ f ∈ H.cutEdges A \ H.cutEdges (A.erase u), ω f =
        H.cutVal ω A + ∑ f ∈ H.cutEdges (A.erase u) \ H.cutEdges A, ω f := by
    rw [MultiHypergraph.cutVal_def, MultiHypergraph.cutVal_def]
    have h1 : ∑ f ∈ H.cutEdges (A.erase u) \ H.cutEdges A, ω f +
        ∑ f ∈ H.cutEdges (A.erase u) ∩ H.cutEdges A, ω f =
        ∑ f ∈ H.cutEdges (A.erase u), ω f := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
    have h2 : ∑ f ∈ H.cutEdges A \ H.cutEdges (A.erase u), ω f +
        ∑ f ∈ H.cutEdges A ∩ H.cutEdges (A.erase u), ω f =
        ∑ f ∈ H.cutEdges A, ω f := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter _ _), Finset.sdiff_union_inter]
    rw [Finset.inter_comm] at h2
    linarith
  have hsaved : ω e_uv + ω e_uw ≤ ∑ f ∈ H.cutEdges A \ H.cutEdges (A.erase u), ω f := by
    calc ω e_uv + ω e_uw = ∑ f ∈ ({e_uv, e_uw} : Finset E), ω f := (Finset.sum_pair hne_e).symm
      _ ≤ ∑ f ∈ H.cutEdges A \ H.cutEdges (A.erase u), ω f :=
        Finset.sum_le_sum_of_subset_of_nonneg (by
          intro f hf; rcases Finset.mem_insert.mp hf with rfl | hf
          · exact Finset.mem_sdiff.mpr ⟨huv_cutA, huv_notA'⟩
          · rw [Finset.mem_singleton.mp hf]; exact Finset.mem_sdiff.mpr ⟨huw_cutA, huw_notA'⟩)
          (fun f hf _ ↦ hω f (H.cutEdges_subset_edges A (Finset.mem_sdiff.mp hf).1))
  have hadded : ∑ f ∈ H.cutEdges (A.erase u) \ H.cutEdges A, ω f ≤
      weightedDegree H ω u - (ω e_uv + ω e_uw) := by
    have hdeg_split :
        ∑ f ∈ H.incEdges u \ {e_uv, e_uw}, ω f + ∑ f ∈ ({e_uv, e_uw} : Finset E), ω f =
          weightedDegree H ω u := by
      rw [weightedDegree_eq_sum]
      exact Finset.sum_sdiff hpair_inc
    rw [Finset.sum_pair hne_e] at hdeg_split
    have hle := Finset.sum_le_sum_of_subset_of_nonneg hnew_sub
      (fun f hf _ ↦ hω f (H.incEdges_subset_edges u (Finset.mem_sdiff.mp hf).1))
    linarith
  linarith

/-- Symmetric triangle vertex-shifting inequality: inserting `v ∉ A` when `u ∈ A`, `w ∈ A`,
`u ≠ w`, `e_uv = {u, v}`, `e_vw = {v, w}` changes cut value by at most
`d_ω(v) - 2 (ω(e_uv) + ω(e_vw))`. -/
theorem cutVal_insert_le_add_weightedDegree_sub_two [DecidableEq V] {H : MultiHypergraph V E}
    {ω : E → ℝ} (hω : ∀ f ∈ H.edges, 0 ≤ ω f) {A : Finset V} {u v w : V}
    (huw : u ≠ w) (huA : u ∈ A) (hvA : v ∉ A) (hwA : w ∈ A)
    {e_uv e_vw : E} (huv_e : e_uv ∈ H.edges) (hvw_e : e_vw ∈ H.edges)
    (hinc_uv : H.inc e_uv = {u, v}) (hinc_vw : H.inc e_vw = {v, w}) :
    H.cutVal ω (insert v A) ≤ H.cutVal ω A + weightedDegree H ω v - 2 * (ω e_uv + ω e_vw) := by
  have hvH : v ∈ H.verts := H.inc_subset_verts huv_e (by rw [hinc_uv]; simp)
  have hcomp_eq : H.verts \ insert v A = (H.verts \ A).erase v := by
    ext x
    simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_erase]
    tauto
  rw [← H.cutVal_sdiff_verts ω (insert v A), hcomp_eq, ← H.cutVal_sdiff_verts ω A]
  exact cutVal_erase_le_add_weightedDegree_sub_two hω huw
    (Finset.mem_sdiff.mpr ⟨hvH, hvA⟩)
    (fun h ↦ (Finset.mem_sdiff.mp h).2 huA)
    (fun h ↦ (Finset.mem_sdiff.mp h).2 hwA)
    huv_e hvw_e (by rw [hinc_uv, Finset.pair_comm]) hinc_vw

/-- Core single-step triangle contraction lemma (requiring only endpoint singleton-cut bounds
`lamHat ≤ cutVal {u}` and `lamHat ≤ cutVal {v}`). -/
private lemma imbalancedTriangle_single_core [DecidableEq V] {H : MultiHypergraph V E}
    {ω : E → ℝ} {lamHat : ℝ} (hV : 2 ≤ #H.verts) (hω : ∀ f ∈ H.edges, 0 ≤ ω f)
    (hle : minCut H ω ≤ lamHat)
    {u v w : V} (huw : u ≠ w) (hvw : v ≠ w)
    {e_uv e_uw e_vw : E} (huv_e : e_uv ∈ H.edges) (huw_e : e_uw ∈ H.edges) (hvw_e : e_vw ∈ H.edges)
    (hinc_uv : H.inc e_uv = {u, v}) (hinc_uw : H.inc e_uw = {u, w}) (hinc_vw : H.inc e_vw = {v, w})
    (hcut_u : lamHat ≤ H.cutVal ω {u}) (hcut_v : lamHat ≤ H.cutVal ω {v})
    (himb_u : weightedDegree H ω u ≤ 2 * (ω e_uv + ω e_uw))
    (himb_v : weightedDegree H ω v ≤ 2 * (ω e_uv + ω e_vw)) :
    2 ≤ #(contractEdge H e_uv u).verts ∧
      min lamHat (minCut (contractEdge H e_uv u) ω) = minCut H ω := by
  have hu_mem : u ∈ H.inc e_uv := by rw [hinc_uv]; simp
  have hwH : w ∈ H.verts := H.inc_subset_verts huw_e (by rw [hinc_uw]; simp)
  have hw_not : w ∉ H.inc e_uv := by rw [hinc_uv]; simp [huw.symm, hvw.symm]
  have h2' : 2 ≤ #(contractSet H (H.inc e_uv) u).verts := by
    have huV' : u ∈ (contractSet H (H.inc e_uv) u).verts :=
      mem_contractSet_verts_iff.mpr
        ⟨u, H.inc_subset_verts huv_e hu_mem, contractMap_of_mem hu_mem⟩
    have hwV' : w ∈ (contractSet H (H.inc e_uv) u).verts :=
      mem_contractSet_verts_iff.mpr ⟨w, hwH, contractMap_of_notMem hw_not⟩
    calc 2 = #({u, w} : Finset V) := (Finset.card_pair huw).symm
      _ ≤ #(contractSet H (H.inc e_uv) u).verts := Finset.card_le_card (by
        intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact huV'
        · rw [Finset.mem_singleton.mp hx]; exact hwV')
  refine ⟨by rw [contractEdge_verts]; exact h2', ?_⟩
  rw [minCut_contractEdge_eq_contractSet ω e_uv u h2', contractSet_eq_contract]
  rw [contractSet_eq_contract] at h2'
  rcases eq_or_lt_of_le hle with heq | hlt
  · rw [heq]
    exact min_eq_left (heq ▸ minCut_le_minCut_contract ω (contractMap (H.inc e_uv) u) h2')
  · suffices hex : ∃ B, IsNonTrivialCut H B ∧ CutRespects H (contractMap (H.inc e_uv) u) B ∧
        H.cutVal ω B = minCut H ω by
      rw [exactContraction_minCut h2' hex]
      exact min_eq_right (le_of_lt hlt)
    obtain ⟨A, hA, hval⟩ := exists_minCut ω hV
    by_cases hsame : u ∈ A ↔ v ∈ A
    · exact ⟨A, hA, cutRespects_pair_of_iff huv_e hinc_uv hsame, hval⟩
    · have hresolve : ∀ (C : Finset V), IsNonTrivialCut H C → H.cutVal ω C = minCut H ω →
          u ∈ C → v ∉ C →
          ∃ B, IsNonTrivialCut H B ∧ (u ∈ B ↔ v ∈ B) ∧ H.cutVal ω B = minCut H ω := by
        intro C hC hvalC huC hvC
        have hC2 : 2 ≤ #C := by
          by_contra hlt2
          have h1 : #C = 1 := by have := Finset.card_pos.mpr hC.nonempty; omega
          obtain ⟨x, rfl⟩ := Finset.card_eq_one.mp h1
          have hxu : x = u := (Finset.mem_singleton.mp huC).symm
          subst hxu; linarith
        have hD2 : 2 ≤ #(H.verts \ C) := by
          by_contra hlt2
          have h1 : #(H.verts \ C) = 1 := by
            have := Finset.card_pos.mpr hC.sdiff_verts.nonempty; omega
          obtain ⟨x, hx_eq⟩ := Finset.card_eq_one.mp h1
          have hv_in : v ∈ H.verts \ C :=
            Finset.mem_sdiff.mpr ⟨H.inc_subset_verts huv_e (by rw [hinc_uv]; simp), hvC⟩
          rw [hx_eq, Finset.mem_singleton] at hv_in
          subst hv_in
          have hcut_eq : H.cutVal ω C = H.cutVal ω {v} := by
            rw [← H.cutVal_sdiff_verts ω C, hx_eq]
          linarith
        by_cases hwC : w ∈ C
        · have hvH : v ∈ H.verts := H.inc_subset_verts huv_e (by rw [hinc_uv]; simp)
          have hBcut := isNonTrivialCut_insert hC hD2 hvH hvC
          have hleB := cutVal_insert_le_add_weightedDegree_sub_two hω huw huC hvC hwC
            huv_e hvw_e hinc_uv hinc_vw
          have hBval : H.cutVal ω (insert v C) = minCut H ω :=
            le_antisymm (by linarith) (minCut_le_cutVal ω hBcut)
          exact ⟨insert v C, hBcut, by simp [Finset.mem_insert, huC], hBval⟩
        · have hBcut := isNonTrivialCut_erase hC hC2 huC
          have hleB := cutVal_erase_le_add_weightedDegree_sub_two hω hvw huC hvC hwC
            huv_e huw_e hinc_uv hinc_uw
          have hBval : H.cutVal ω (C.erase u) = minCut H ω :=
            le_antisymm (by linarith) (minCut_le_cutVal ω hBcut)
          exact ⟨C.erase u, hBcut, by simp [Finset.mem_erase, hvC], hBval⟩
      by_cases huA : u ∈ A
      · obtain ⟨B, hB1, hB2, hB3⟩ := hresolve A hA hval huA (by tauto)
        exact ⟨B, hB1, cutRespects_pair_of_iff huv_e hinc_uv hB2, hB3⟩
      · have hvA : v ∈ A := by tauto
        have hAc : IsNonTrivialCut H (H.verts \ A) := hA.sdiff_verts
        have hvalAc : H.cutVal ω (H.verts \ A) = minCut H ω := by
          rw [H.cutVal_sdiff_verts]; exact hval
        have huAc : u ∈ H.verts \ A :=
          Finset.mem_sdiff.mpr ⟨H.inc_subset_verts huv_e hu_mem, huA⟩
        have hvAc : v ∉ H.verts \ A := fun h ↦ (Finset.mem_sdiff.mp h).2 hvA
        obtain ⟨B, hB1, hB2, hB3⟩ := hresolve (H.verts \ A) hAc hvalAc huAc hvAc
        exact ⟨B, hB1, cutRespects_pair_of_iff huv_e hinc_uv hB2, hB3⟩

/-- **Sharp Repaired Reduction Rule 6 (`ImbalancedTriangle`, `main.tex:263-267`)**: Replacing the
source paper's `or` with Padberg–Rinaldi's conjunction `and`: for pairwise distinct `u, v, w`
forming a size-2 triangle `e_uv = {u, v}`, `e_uw = {u, w}`, `e_vw = {v, w}`, if
`d_ω(u) ≤ 2 (ω(e_uv) + ω(e_uw))` AND `d_ω(v) ≤ 2 (ω(e_uv) + ω(e_vw))`, then contracting `e_uv`
preserves `min lamHat (λ(H')) = λ(H)` (and `2 ≤ #V'` automatically since `w ∉ {u, v}`). -/
theorem imbalancedTriangle_single_contract_minCut [DecidableEq V] {H : MultiHypergraph V E}
    {ω : E → ℝ} {lamHat : ℝ} (hV : 2 ≤ #H.verts) (hω : ∀ f ∈ H.edges, 0 ≤ ω f)
    (hle : minCut H ω ≤ lamHat)
    (hno_sing : ∀ f ∈ H.edges, #(H.inc f) = 1 → ω f = 0)
    (hlam_deg : lamHat ≤ minWeightedDegree H ω)
    {u v w : V} (huw : u ≠ w) (hvw : v ≠ w)
    {e_uv e_uw e_vw : E} (huv_e : e_uv ∈ H.edges) (huw_e : e_uw ∈ H.edges) (hvw_e : e_vw ∈ H.edges)
    (hinc_uv : H.inc e_uv = {u, v}) (hinc_uw : H.inc e_uw = {u, w}) (hinc_vw : H.inc e_vw = {v, w})
    (himb_u : weightedDegree H ω u ≤ 2 * (ω e_uv + ω e_uw))
    (himb_v : weightedDegree H ω v ≤ 2 * (ω e_uv + ω e_vw)) :
    2 ≤ #(contractEdge H e_uv u).verts ∧
      min lamHat (minCut (contractEdge H e_uv u) ω) = minCut H ω := by
  have huV : u ∈ H.verts := H.inc_subset_verts huv_e (by rw [hinc_uv]; simp)
  have hvV : v ∈ H.verts := H.inc_subset_verts huv_e (by rw [hinc_uv]; simp)
  have hcut_u : lamHat ≤ H.cutVal ω {u} := by
    rw [cutVal_singleton_eq_weightedDegree ω u hno_sing]
    exact le_trans hlam_deg (minWeightedDegree_le ω huV)
  have hcut_v : lamHat ≤ H.cutVal ω {v} := by
    rw [cutVal_singleton_eq_weightedDegree ω v hno_sing]
    exact le_trans hlam_deg (minWeightedDegree_le ω hvV)
  exact imbalancedTriangle_single_core hV hω hle huw hvw huv_e huw_e hvw_e
    hinc_uv hinc_uw hinc_vw hcut_u hcut_v himb_u himb_v

/-- **Strict Repaired Reduction Rule 6 — simultaneous batch contraction**: If both endpoints
satisfy strict `<` (`d_ω(u) < 2(ω(e_uv) + ω(e_uw)) ∧ d_ω(v) < 2(ω(e_uv) + ω(e_vw))`), NO minimum
cut of value `< lamHat` crosses `e_uv`, so arbitrary simultaneous contraction preserves the exact
minimum-cut invariant. -/
theorem imbalancedTriangle_strict_batch_contract_minCut [DecidableEq V] {H : MultiHypergraph V E}
    {ω : E → ℝ} {φ : V → W} {lamHat : ℝ} (hV : 2 ≤ #H.verts) (hω : ∀ f ∈ H.edges, 0 ≤ ω f)
    (hle : minCut H ω ≤ lamHat)
    (hno_sing : ∀ f ∈ H.edges, #(H.inc f) = 1 → ω f = 0)
    (hlam_deg : lamHat ≤ minWeightedDegree H ω)
    (hgen : ∀ u ∈ H.verts, ∀ v ∈ H.verts, φ u = φ v →
      Relation.ReflTransGen
        (fun x y ↦ ∃ (w : V) (e_xy e_xw e_yw : E), x ≠ y ∧ x ≠ w ∧ y ≠ w ∧
          e_xy ∈ H.edges ∧ e_xw ∈ H.edges ∧ e_yw ∈ H.edges ∧
          H.inc e_xy = {x, y} ∧ H.inc e_xw = {x, w} ∧ H.inc e_yw = {y, w} ∧
          weightedDegree H ω x < 2 * (ω e_xy + ω e_xw) ∧
          weightedDegree H ω y < 2 * (ω e_xy + ω e_yw))
        u v) :
    (#(H.contract φ).verts = 1 → minCut H ω = lamHat) ∧
      (2 ≤ #(H.contract φ).verts → min lamHat (minCut (H.contract φ) ω) = minCut H ω) := by
  apply minCutRespects_contract_minCut hV hle
  intro A hA hmin hlt
  by_contra hnot
  obtain ⟨u, v, ⟨w, e_uv, e_uw, e_vw, _, huw, hvw, huv_e, huw_e, hvw_e,
      hinc_uv, hinc_uw, hinc_vw, himb_u, himb_v⟩, hsep⟩ :=
    exists_rel_split_of_not_cutRespects hgen hnot
  have ⟨hA2, hB2⟩ := minCut_blocks_card_ge_two hno_sing hlam_deg hA (hmin ▸ hlt)
  have hcontra : ∀ (C : Finset V), IsNonTrivialCut H C → H.cutVal ω C = minCut H ω →
      2 ≤ #C → 2 ≤ #(H.verts \ C) → u ∈ C → v ∉ C → False := by
    intro C hC hvalC hC2 hD2 huC hvC
    by_cases hwC : w ∈ C
    · have hvH : v ∈ H.verts := H.inc_subset_verts huv_e (by rw [hinc_uv]; simp)
      have hBcut := isNonTrivialCut_insert hC hD2 hvH hvC
      have hleB := cutVal_insert_le_add_weightedDegree_sub_two hω huw huC hvC hwC
        huv_e hvw_e hinc_uv hinc_vw
      have hge := minCut_le_cutVal ω hBcut
      linarith
    · have hBcut := isNonTrivialCut_erase hC hC2 huC
      have hleB := cutVal_erase_le_add_weightedDegree_sub_two hω hvw huC hvC hwC
        huv_e huw_e hinc_uv hinc_uw
      have hge := minCut_le_cutVal ω hBcut
      linarith
  by_cases huA : u ∈ A
  · exact hcontra A hA hmin hA2 hB2 huA (hsep.mp huA)
  · have hvA : v ∈ A := by tauto
    have hAc : IsNonTrivialCut H (H.verts \ A) := hA.sdiff_verts
    have hvalAc : H.cutVal ω (H.verts \ A) = minCut H ω := by
      rw [H.cutVal_sdiff_verts]; exact hmin
    have hAc_sdiff : H.verts \ (H.verts \ A) = A := Finset.sdiff_sdiff_eq_self hA.subset_verts
    have huAc : u ∈ H.verts \ A :=
      Finset.mem_sdiff.mpr ⟨H.inc_subset_verts huv_e (by rw [hinc_uv]; simp), huA⟩
    have hvAc : v ∉ H.verts \ A := fun h ↦ (Finset.mem_sdiff.mp h).2 hvA
    exact hcontra (H.verts \ A) hAc hvalAc hB2 (by rw [hAc_sdiff]; exact hA2) huAc hvAc

/-- A qualifying conjunctive Rule-6 triangle witness for a size-2 edge `e = {u, v}` in `H`. -/
def IsImbalancedTriangleWitness [DecidableEq V] (H : MultiHypergraph V E) (ω : E → ℝ) (e : E)
    (u v : V) : Prop :=
  u ≠ v ∧ e ∈ H.edges ∧ H.inc e = {u, v} ∧
    ∃ (w : V) (e_uw e_vw : E), u ≠ w ∧ v ≠ w ∧ e_uw ∈ H.edges ∧ e_vw ∈ H.edges ∧
      H.inc e_uw = {u, w} ∧ H.inc e_vw = {v, w} ∧
      weightedDegree H ω u ≤ 2 * (ω e + ω e_uw) ∧
      weightedDegree H ω v ≤ 2 * (ω e + ω e_vw)

/-- Sequential contraction of a list of `(edge, u, v)` triples. -/
noncomputable def contractEdgeList (H : MultiHypergraph V E) : List (E × V × V) →
    MultiHypergraph V E
  | [] => H
  | (e, u, _) :: rest => contractEdgeList (contractEdge H e u) rest

/-- Contracting a size-2 edge `e = {u, v}` leaves incident hyperedges of every `x ∉ {u, v}`
unchanged. -/
private lemma contractEdge_incEdges_of_ne [DecidableEq V] {H : MultiHypergraph V E} {e : E}
    {u v x : V} (hinc_e : H.inc e = {u, v}) (hxu : x ≠ u) (hxv : x ≠ v) :
    (contractEdge H e u).incEdges x = H.incEdges x := by
  ext f
  simp only [MultiHypergraph.mem_incEdges_iff, mem_contractEdge_edges_iff]
  constructor
  · rintro ⟨⟨hfH, hfne⟩, hxinc⟩
    rw [contractEdge_inc_of_ne hfne, mem_contractSet_inc_iff] at hxinc
    rcases hxinc with ⟨y, hyf, hmap⟩
    by_cases hye : y ∈ H.inc e
    · rw [contractMap_of_mem hye] at hmap
      exact False.elim (hxu hmap.symm)
    · rw [contractMap_of_notMem hye] at hmap
      subst hmap
      exact ⟨hfH, hyf⟩
  · rintro ⟨hfH, hxf⟩
    have hfne : f ≠ e := by
      intro h; subst h; rw [hinc_e] at hxf
      rcases Finset.mem_insert.mp hxf with rfl | hxf
      · exact hxu rfl
      · exact hxv (Finset.mem_singleton.mp hxf)
    refine ⟨⟨hfH, hfne⟩, ?_⟩
    rw [contractEdge_inc_of_ne hfne, mem_contractSet_inc_iff]
    have hxnot : x ∉ H.inc e := by rw [hinc_e]; simp [hxu, hxv]
    exact ⟨x, hxf, contractMap_of_notMem hxnot⟩

/-- Contracting a size-2 edge `e = {u, v}` preserves `IsImbalancedTriangleWitness` on any
vertex-disjoint edge `e' = {u', v'}` (even when the triangle apex `w'` lies in `{u, v}`). -/
private lemma contractEdge_preserves_triangleWitness [DecidableEq V] {H : MultiHypergraph V E}
    {ω : E → ℝ} {e e' : E} {u v u' v' : V} (hinc_e : H.inc e = {u, v})
    (hu_u' : u ≠ u') (hu_v' : u ≠ v') (hv_u' : v ≠ u') (hv_v' : v ≠ v')
    (hwit : IsImbalancedTriangleWitness H ω e' u' v') :
    IsImbalancedTriangleWitness (contractEdge H e u) ω e' u' v' := by
  rcases hwit with ⟨hu'v', he'H, hinc_e', w', e'_uw, e'_vw, hu'w', hv'w', he'_uwH, he'_vwH,
    hinc_e'uw, hinc_e'vw, himb_u', himb_v'⟩
  have hnot_u' : u' ∉ H.inc e := by rw [hinc_e]; simp [Ne.symm hu_u', Ne.symm hv_u']
  have hnot_v' : v' ∉ H.inc e := by rw [hinc_e]; simp [Ne.symm hu_v', Ne.symm hv_v']
  have hmap_u' : contractMap (H.inc e) u u' = u' := contractMap_of_notMem hnot_u'
  have hmap_v' : contractMap (H.inc e) u v' = v' := contractMap_of_notMem hnot_v'
  have hne_e' : e' ≠ e := fun h ↦ hnot_u' (h ▸ (by rw [hinc_e']; simp))
  have hne_uw' : e'_uw ≠ e := fun h ↦ hnot_u' (h ▸ (by rw [hinc_e'uw]; simp))
  have hne_vw' : e'_vw ≠ e := fun h ↦ hnot_v' (h ▸ (by rw [hinc_e'vw]; simp))
  let w'' := contractMap (H.inc e) u w'
  have hu'w'' : u' ≠ w'' := by
    by_cases hw'e : w' ∈ H.inc e
    · rw [show w'' = u from contractMap_of_mem hw'e]; exact Ne.symm hu_u'
    · rw [show w'' = w' from contractMap_of_notMem hw'e]; exact hu'w'
  have hv'w'' : v' ≠ w'' := by
    by_cases hw'e : w' ∈ H.inc e
    · rw [show w'' = u from contractMap_of_mem hw'e]; exact Ne.symm hu_v'
    · rw [show w'' = w' from contractMap_of_notMem hw'e]; exact hv'w'
  have hpair_img : ∀ (f : E) (a b : V), f ≠ e → H.inc f = {a, b} →
      (contractEdge H e u).inc f = {contractMap (H.inc e) u a, contractMap (H.inc e) u b} := by
    intro f a b hne hincf
    ext z
    rw [contractEdge_inc_of_ne hne, mem_contractSet_inc_iff, hincf]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨x, rfl | rfl, rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨b, Or.inr rfl, rfl⟩
  have hdeg_u' : weightedDegree (contractEdge H e u) ω u' = weightedDegree H ω u' := by
    rw [weightedDegree_eq_sum, weightedDegree_eq_sum,
      contractEdge_incEdges_of_ne hinc_e (Ne.symm hu_u') (Ne.symm hv_u')]
  have hdeg_v' : weightedDegree (contractEdge H e u) ω v' = weightedDegree H ω v' := by
    rw [weightedDegree_eq_sum, weightedDegree_eq_sum,
      contractEdge_incEdges_of_ne hinc_e (Ne.symm hu_v') (Ne.symm hv_v')]
  refine ⟨hu'v', mem_contractEdge_edges_iff.mpr ⟨he'H, hne_e'⟩,
    by simpa only [hmap_u', hmap_v'] using hpair_img e' u' v' hne_e' hinc_e',
    w'', e'_uw, e'_vw, hu'w'', hv'w'',
    mem_contractEdge_edges_iff.mpr ⟨he'_uwH, hne_uw'⟩,
    mem_contractEdge_edges_iff.mpr ⟨he'_vwH, hne_vw'⟩,
    by simpa only [hmap_u'] using hpair_img e'_uw u' w' hne_uw' hinc_e'uw,
    by simpa only [hmap_v'] using hpair_img e'_vw v' w' hne_vw' hinc_e'vw,
    hdeg_u'.symm ▸ himb_u', hdeg_v'.symm ▸ himb_v'⟩

/-- Contracting a vertex-disjoint list of Rule-6 edges never decreases `minCut` and keeps `≥ 2`
vertices. -/
private lemma minCut_le_contractEdgeList [DecidableEq V] {ω : E → ℝ} :
    ∀ (L : List (E × V × V)) (H : MultiHypergraph V E),
      2 ≤ #H.verts →
      (∀ t ∈ L, IsImbalancedTriangleWitness H ω t.1 t.2.1 t.2.2) →
      L.Pairwise (fun t₁ t₂ ↦
        t₁.2.1 ≠ t₂.2.1 ∧ t₁.2.1 ≠ t₂.2.2 ∧ t₁.2.2 ≠ t₂.2.1 ∧ t₁.2.2 ≠ t₂.2.2) →
      2 ≤ #(contractEdgeList H L).verts ∧ minCut H ω ≤ minCut (contractEdgeList H L) ω := by
  intro L
  induction L with
  | nil => intro H hV _ _; exact ⟨hV, le_rfl⟩
  | cons hd tl ih =>
    intro H hV hwit hpw
    rcases hd with ⟨e, u, v⟩
    rcases hwit _ (List.mem_cons_self ..) with
      ⟨_, heH, hinc_e, w, e_uw, _, huw, hvw, huw_e, _, hinc_uw, _, _, _⟩
    have hdisj_hd := (List.pairwise_cons.mp hpw).1
    have hpw_tl := (List.pairwise_cons.mp hpw).2
    have hu_mem : u ∈ H.inc e := by rw [hinc_e]; simp
    have hwH : w ∈ H.verts := H.inc_subset_verts huw_e (by rw [hinc_uw]; simp)
    have hw_not : w ∉ H.inc e := by rw [hinc_e]; simp [huw.symm, hvw.symm]
    have hV1' : 2 ≤ #(contractSet H (H.inc e) u).verts := by
      have huV' : u ∈ (contractSet H (H.inc e) u).verts :=
        mem_contractSet_verts_iff.mpr
          ⟨u, H.inc_subset_verts heH hu_mem, contractMap_of_mem hu_mem⟩
      have hwV' : w ∈ (contractSet H (H.inc e) u).verts :=
        mem_contractSet_verts_iff.mpr ⟨w, hwH, contractMap_of_notMem hw_not⟩
      calc 2 = #({u, w} : Finset V) := (Finset.card_pair huw).symm
        _ ≤ #(contractSet H (H.inc e) u).verts := Finset.card_le_card (by
          intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
          · exact huV'
          · rw [Finset.mem_singleton.mp hx]; exact hwV')
    have hV1 : 2 ≤ #(contractEdge H e u).verts := by rw [contractEdge_verts]; exact hV1'
    have hle1 : minCut H ω ≤ minCut (contractEdge H e u) ω := by
      rw [minCut_contractEdge_eq_contractSet ω e u hV1', contractSet_eq_contract]
      exact minCut_le_minCut_contract ω (contractMap (H.inc e) u)
        (by rw [← contractSet_eq_contract]; exact hV1')
    have hwit' : ∀ t ∈ tl,
        IsImbalancedTriangleWitness (contractEdge H e u) ω t.1 t.2.1 t.2.2 := by
      intro t ht
      obtain ⟨h1, h2, h3, h4⟩ := hdisj_hd t ht
      exact contractEdge_preserves_triangleWitness hinc_e h1 h2 h3 h4
        (hwit t (List.mem_cons_of_mem _ ht))
    obtain ⟨hVend, hle2⟩ := ih (contractEdge H e u) hV1 hwit' hpw_tl
    exact ⟨hVend, le_trans hle1 hle2⟩

/-- Internal induction for vertex-disjoint conjunctive Rule-6 matching contraction. -/
private lemma imbalancedTriangle_matching_contract_aux [DecidableEq V] {ω : E → ℝ} {lamHat : ℝ} :
    ∀ (L : List (E × V × V)) (H : MultiHypergraph V E),
      2 ≤ #H.verts → (∀ f ∈ H.edges, 0 ≤ ω f) → minCut H ω ≤ lamHat →
      (∀ t ∈ L, lamHat ≤ H.cutVal ω {t.2.1} ∧ lamHat ≤ H.cutVal ω {t.2.2}) →
      (∀ t ∈ L, IsImbalancedTriangleWitness H ω t.1 t.2.1 t.2.2) →
      L.Pairwise (fun t₁ t₂ ↦
        t₁.2.1 ≠ t₂.2.1 ∧ t₁.2.1 ≠ t₂.2.2 ∧ t₁.2.2 ≠ t₂.2.1 ∧ t₁.2.2 ≠ t₂.2.2) →
      2 ≤ #(contractEdgeList H L).verts ∧
        min lamHat (minCut (contractEdgeList H L) ω) = minCut H ω := by
  intro L
  induction L with
  | nil => intro H hV _ hle _ _ _; exact ⟨hV, min_eq_right hle⟩
  | cons hd tl ih =>
    intro H hV hω hle hcut_ge hwit hpw
    rcases hd with ⟨e, u, v⟩
    have hdisj_hd := (List.pairwise_cons.mp hpw).1
    have hpw_tl := (List.pairwise_cons.mp hpw).2
    rcases hwit _ (List.mem_cons_self ..) with
      ⟨_, heH, hinc_e, w, e_uw, e_vw, huw, hvw, huw_e, hvw_e, hinc_uw, hinc_vw, himb_u, himb_v⟩
    have hcut_uv := hcut_ge _ (List.mem_cons_self ..)
    rcases eq_or_lt_of_le hle with heq | hlt
    · obtain ⟨hVend, hle_all⟩ :=
        minCut_le_contractEdgeList ((e, u, v) :: tl) H hV hwit hpw
      exact ⟨hVend, by rw [heq]; exact min_eq_left (heq ▸ hle_all)⟩
    · obtain ⟨hV1, hstep1⟩ := imbalancedTriangle_single_core hV hω hle huw hvw heH huw_e hvw_e
        hinc_e hinc_uw hinc_vw hcut_uv.1 hcut_uv.2 himb_u himb_v
      have hmin1 : minCut (contractEdge H e u) ω = minCut H ω := by
        rcases min_cases lamHat (minCut (contractEdge H e u) ω) with ⟨h, _⟩ | ⟨h, _⟩
        · exfalso; linarith
        · linarith
      have hω' : ∀ f ∈ (contractEdge H e u).edges, 0 ≤ ω f := fun f hf ↦
        hω f (mem_contractEdge_edges_iff.mp hf).1
      -- Singleton cut value of any `x ∉ {u, v}` is preserved identically by `contractEdge H e u`!
      have hcut_eq : ∀ x : V, x ≠ u → x ≠ v →
          (contractEdge H e u).cutVal ω {x} = H.cutVal ω {x} := by
        intro x hxu hxv
        rw [cutVal_contractEdge_eq_contractSet, contractSet_eq_contract,
          cutVal_contract_eq_preimage]
        have hpb : pullbackCut H (contractMap (H.inc e) u) {x} =
            if x ∈ H.verts then {x} else ∅ := by
          ext y
          rw [mem_pullbackCut_iff]
          by_cases hye : y ∈ H.inc e
          · rw [contractMap_of_mem hye, Finset.mem_singleton]
            split_ifs with hxV
            · simp only [Finset.mem_singleton]
              exact ⟨fun h ↦ False.elim (hxu h.2.symm),
                fun h ↦ False.elim (by subst h; rw [hinc_e] at hye; simp [hxu, hxv] at hye)⟩
            · simp only [Finset.notMem_empty, iff_false]
              exact fun h ↦ hxu h.2.symm
          · rw [contractMap_of_notMem hye, Finset.mem_singleton]
            split_ifs with hxV
            · simp only [Finset.mem_singleton]
              exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hxV, h⟩⟩
            · simp only [Finset.notMem_empty, iff_false]
              exact fun h ↦ hxV (h.2 ▸ h.1)
        rw [hpb]
        split_ifs with hxV
        · rfl
        · rw [MultiHypergraph.cutVal_empty]
          have hempty : H.cutEdges {x} = ∅ := by
            ext f
            simp only [mem_cutEdges_singleton_iff, H.incEdges_eq_empty_of_notMem hxV,
              Finset.notMem_empty, false_and]
          rw [MultiHypergraph.cutVal_def, hempty, Finset.sum_empty]
      have hcut_ge' : ∀ t ∈ tl, lamHat ≤ (contractEdge H e u).cutVal ω {t.2.1} ∧
          lamHat ≤ (contractEdge H e u).cutVal ω {t.2.2} := by
        intro t ht
        obtain ⟨h1, h2, h3, h4⟩ := hdisj_hd t ht
        have hct := hcut_ge t (List.mem_cons_of_mem _ ht)
        rw [hcut_eq t.2.1 (Ne.symm h1) (Ne.symm h3), hcut_eq t.2.2 (Ne.symm h2) (Ne.symm h4)]
        exact hct
      have hwit' : ∀ t ∈ tl,
          IsImbalancedTriangleWitness (contractEdge H e u) ω t.1 t.2.1 t.2.2 := by
        intro t ht
        obtain ⟨h1, h2, h3, h4⟩ := hdisj_hd t ht
        exact contractEdge_preserves_triangleWitness hinc_e h1 h2 h3 h4
          (hwit t (List.mem_cons_of_mem _ ht))
      obtain ⟨hVend, hrec⟩ :=
        ih (contractEdge H e u) hV1 hω' (hmin1.symm ▸ hle) hcut_ge' hwit' hpw_tl
      exact ⟨hVend, hrec.trans hmin1⟩

/-- **Vertex-disjoint matching contraction for Repaired Reduction Rule 6 (`main.tex:278`)**:
When each vertex participates in at most one contraction per round (pairwise disjoint endpoint
pairs `{u_i, v_i}`), contracting every qualifying conjunctive Rule-6 edge in a matching preserves
the exact minimum-cut invariant (even with non-strict `≤`). -/
theorem imbalancedTriangle_matching_contract_minCut [DecidableEq V] {H : MultiHypergraph V E}
    {ω : E → ℝ} {lamHat : ℝ} {L : List (E × V × V)}
    (hV : 2 ≤ #H.verts) (hω : ∀ f ∈ H.edges, 0 ≤ ω f) (hle : minCut H ω ≤ lamHat)
    (hno_sing : ∀ f ∈ H.edges, #(H.inc f) = 1 → ω f = 0)
    (hlam_deg : lamHat ≤ minWeightedDegree H ω)
    (hwit : ∀ t ∈ L, IsImbalancedTriangleWitness H ω t.1 t.2.1 t.2.2)
    (hpw : L.Pairwise (fun t₁ t₂ ↦
      t₁.2.1 ≠ t₂.2.1 ∧ t₁.2.1 ≠ t₂.2.2 ∧ t₁.2.2 ≠ t₂.2.1 ∧ t₁.2.2 ≠ t₂.2.2)) :
    2 ≤ #(contractEdgeList H L).verts ∧
      min lamHat (minCut (contractEdgeList H L) ω) = minCut H ω := by
  refine imbalancedTriangle_matching_contract_aux L H hV hω hle (fun t ht ↦ ?_) hwit hpw
  rcases hwit t ht with ⟨_, he, hinc, _⟩
  have huV : t.2.1 ∈ H.verts := H.inc_subset_verts he (by rw [hinc]; simp)
  have hvV : t.2.2 ∈ H.verts := H.inc_subset_verts he (by rw [hinc]; simp)
  rw [cutVal_singleton_eq_weightedDegree ω t.2.1 hno_sing,
    cutVal_singleton_eq_weightedDegree ω t.2.2 hno_sing]
  exact ⟨le_trans hlam_deg (minWeightedDegree_le ω huV),
    le_trans hlam_deg (minWeightedDegree_le ω hvV)⟩

end Rule6ImbalancedTriangle

/-! ### Reduction Rule 7: `HeavyNeighborhood` (`main.tex:269-273`) -/

section Rule7HeavyNeighborhood

variable {V W E : Type*}

/-- Core lower bound for Reduction Rule 7 (`main.tex:269-273`): if `e_uv = {u, v}` and for each
common neighbor `w ∈ U ⊆ V \ {u, v}` there are size-2 edges `eu w = {u, w}` and `ev w = {v, w}`,
then EVERY cut `A` separating `u` and `v` has value at least
`ω(e_uv) + ∑_{w ∈ U} min(ω(eu w), ω(ev w))`. -/
theorem heavyNeighborhood_cutVal_ge [DecidableEq V] {H : MultiHypergraph V E} {ω : E → ℝ}
    (hω : ∀ f ∈ H.edges, 0 ≤ ω f) {u v : V}
    {e_uv : E} (huv_e : e_uv ∈ H.edges) (hinc_uv : H.inc e_uv = {u, v})
    {U : Finset V} (huU : u ∉ U) (hvU : v ∉ U) (eu ev : V → E)
    (hU : ∀ w ∈ U, eu w ∈ H.edges ∧ H.inc (eu w) = {u, w} ∧
      ev w ∈ H.edges ∧ H.inc (ev w) = {v, w})
    {A : Finset V} (hsep : u ∈ A ↔ v ∉ A) :
    ω e_uv + ∑ w ∈ U, min (ω (eu w)) (ω (ev w)) ≤ H.cutVal ω A := by
  classical
  let pick : V → E := fun w ↦ if (w ∈ A ↔ u ∈ A) then ev w else eu w
  have hpick_cut : ∀ w ∈ U, pick w ∈ H.cutEdges A := by
    intro w hw
    obtain ⟨heu_e, hinc_eu, hev_e, hinc_ev⟩ := hU w hw
    simp only [pick]
    by_cases hwu : w ∈ A ↔ u ∈ A
    · simp only [hwu, ↓reduceIte, MultiHypergraph.mem_cutEdges_iff]
      by_cases hwA : w ∈ A
      · exact ⟨hev_e, ⟨w, by rw [hinc_ev]; simp, hwA⟩,
          ⟨v, by rw [hinc_ev]; simp, hsep.mp (hwu.mp hwA)⟩⟩
      · exact ⟨hev_e, ⟨v, by rw [hinc_ev]; simp, by tauto⟩,
          ⟨w, by rw [hinc_ev]; simp, hwA⟩⟩
    · simp only [hwu, ↓reduceIte, MultiHypergraph.mem_cutEdges_iff]
      by_cases huA : u ∈ A
      · exact ⟨heu_e, ⟨u, by rw [hinc_eu]; simp, huA⟩,
          ⟨w, by rw [hinc_eu]; simp, by tauto⟩⟩
      · exact ⟨heu_e, ⟨w, by rw [hinc_eu]; simp, by tauto⟩,
          ⟨u, by rw [hinc_eu]; simp, huA⟩⟩
  have hpick_inc : ∀ w ∈ U, w ∈ H.inc (pick w) ∧
      (H.inc (pick w) = {u, w} ∨ H.inc (pick w) = {v, w}) := by
    intro w hw
    obtain ⟨_, hinc_eu, _, hinc_ev⟩ := hU w hw
    simp only [pick]
    split_ifs
    · exact ⟨by rw [hinc_ev]; simp, Or.inr hinc_ev⟩
    · exact ⟨by rw [hinc_eu]; simp, Or.inl hinc_eu⟩
  have hpick_inj : Set.InjOn pick U := by
    intro w₁ hw₁ w₂ hw₂ heq
    have h1 := hpick_inc w₁ hw₁
    have h2 := hpick_inc w₂ hw₂
    have hw₁_in : w₁ ∈ H.inc (pick w₂) := heq ▸ h1.1
    rcases h2.2 with h2u | h2v
    · rw [h2u] at hw₁_in
      rcases Finset.mem_insert.mp hw₁_in with rfl | hw
      · exact False.elim (huU hw₁)
      · exact Finset.mem_singleton.mp hw
    · rw [h2v] at hw₁_in
      rcases Finset.mem_insert.mp hw₁_in with rfl | hw
      · exact False.elim (hvU hw₁)
      · exact Finset.mem_singleton.mp hw
  have huv_not_img : e_uv ∉ U.image pick := by
    intro hmem
    rcases Finset.mem_image.mp hmem with ⟨w, hw, heq⟩
    have hw_in : w ∈ H.inc e_uv := heq ▸ (hpick_inc w hw).1
    rw [hinc_uv] at hw_in
    rcases Finset.mem_insert.mp hw_in with rfl | hwv
    · exact huU hw
    · exact hvU (Finset.mem_singleton.mp hwv ▸ hw)
  have huv_cut : e_uv ∈ H.cutEdges A := by
    rw [MultiHypergraph.mem_cutEdges_iff]
    by_cases huA : u ∈ A
    · exact ⟨huv_e, ⟨u, by rw [hinc_uv]; simp, huA⟩, ⟨v, by rw [hinc_uv]; simp, hsep.mp huA⟩⟩
    · exact ⟨huv_e, ⟨v, by rw [hinc_uv]; simp, by tauto⟩, ⟨u, by rw [hinc_uv]; simp, huA⟩⟩
  have hsub : insert e_uv (U.image pick) ⊆ H.cutEdges A := by
    intro f hf
    rcases Finset.mem_insert.mp hf with rfl | hf
    · exact huv_cut
    · rcases Finset.mem_image.mp hf with ⟨w, hw, rfl⟩
      exact hpick_cut w hw
  have hmin_le : ∑ w ∈ U, min (ω (eu w)) (ω (ev w)) ≤ ∑ w ∈ U, ω (pick w) := by
    apply Finset.sum_le_sum
    intro w _
    simp only [pick]
    split_ifs
    · exact min_le_right _ _
    · exact min_le_left _ _
  rw [H.cutVal_def]
  calc ω e_uv + ∑ w ∈ U, min (ω (eu w)) (ω (ev w))
      ≤ ω e_uv + ∑ w ∈ U, ω (pick w) := by linarith
    _ = ω e_uv + ∑ f ∈ U.image pick, ω f := by rw [Finset.sum_image hpick_inj]
    _ = ∑ f ∈ insert e_uv (U.image pick), ω f := (Finset.sum_insert huv_not_img).symm
    _ ≤ ∑ f ∈ H.cutEdges A, ω f :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub
        (fun f hf _ ↦ hω f (H.cutEdges_subset_edges A hf))

/-- **Reduction Rule 7 (`HeavyNeighborhood`, `main.tex:269-273`)**: Contracting a size-2 hyperedge
`e_uv = {u, v}` whose weight plus common-neighbor triangle capacity satisfies
`ω(e_uv) + ∑_{w ∈ U} min(ω(eu w), ω(ev w)) ≥ lamHat` preserves the exact minimum-cut invariant. -/
theorem heavyNeighborhood_contract_minCut [DecidableEq V] {H : MultiHypergraph V E} {ω : E → ℝ}
    {lamHat : ℝ} (hV : 2 ≤ #H.verts) (hω : ∀ f ∈ H.edges, 0 ≤ ω f) (hle : minCut H ω ≤ lamHat)
    {u v : V} {e_uv : E} (huv_e : e_uv ∈ H.edges) (hinc_uv : H.inc e_uv = {u, v})
    {U : Finset V} (huU : u ∉ U) (hvU : v ∉ U) (eu ev : V → E)
    (hU : ∀ w ∈ U, eu w ∈ H.edges ∧ H.inc (eu w) = {u, w} ∧
      ev w ∈ H.edges ∧ H.inc (ev w) = {v, w})
    (hheavy : lamHat ≤ ω e_uv + ∑ w ∈ U, min (ω (eu w)) (ω (ev w))) :
    (#(contractEdge H e_uv u).verts = 1 → minCut H ω = lamHat) ∧
      (2 ≤ #(contractEdge H e_uv u).verts →
        min lamHat (minCut (contractEdge H e_uv u) ω) = minCut H ω) := by
  have hu_mem : u ∈ H.inc e_uv := by rw [hinc_uv]; simp
  have hsafe : ∀ A, IsNonTrivialCut H A → ¬ CutRespects H (contractMap (H.inc e_uv) u) A →
      lamHat ≤ H.cutVal ω A := by
    intro A _ hnot
    rw [cutRespects_contractMap_iff (H.inc_subset_verts huv_e) hu_mem] at hnot
    push Not at hnot
    rcases hnot with ⟨x, hx, y, hy, hsep⟩
    have hsep_uv : u ∈ A ↔ v ∉ A := by
      rw [hinc_uv, Finset.mem_insert, Finset.mem_singleton] at hx hy
      rcases hx with rfl | rfl <;> rcases hy with rfl | rfl <;> tauto
    exact le_trans hheavy (heavyNeighborhood_cutVal_ge hω huv_e hinc_uv huU hvU eu ev hU hsep_uv)
  have hmaster := safeContraction_minCut (φ := contractMap (H.inc e_uv) u) hV hle hsafe
  have hverts : (contractEdge H e_uv u).verts =
      (H.contract (contractMap (H.inc e_uv) u)).verts := by
    rw [contractEdge_verts, contractSet_eq_contract]
  refine ⟨fun h1 ↦ hmaster.1 (hverts ▸ h1), fun h2 ↦ ?_⟩
  have h2' : 2 ≤ #(contractSet H (H.inc e_uv) u).verts := by
    rw [← contractEdge_verts]; exact h2
  rw [minCut_contractEdge_eq_contractSet ω e_uv u h2', contractSet_eq_contract]
  exact hmaster.2 (hverts ▸ h2)

/-- **Reduction Rule 7 (`HeavyNeighborhood`) — simultaneous batch contraction**: Contracting along
any map `φ` whose fibers are generated by Rule-7 edges preserves the exact minimum-cut invariant. -/
theorem heavyNeighborhood_batch_contract_minCut [DecidableEq V] {H : MultiHypergraph V E}
    {ω : E → ℝ} {φ : V → W} {lamHat : ℝ} (hV : 2 ≤ #H.verts) (hω : ∀ f ∈ H.edges, 0 ≤ ω f)
    (hle : minCut H ω ≤ lamHat)
    (hgen : ∀ u ∈ H.verts, ∀ v ∈ H.verts, φ u = φ v →
      Relation.ReflTransGen
        (fun x y ↦ ∃ (e_xy : E) (U : Finset V) (ex ey : V → E),
          e_xy ∈ H.edges ∧ H.inc e_xy = {x, y} ∧ x ∉ U ∧ y ∉ U ∧
          (∀ w ∈ U, ex w ∈ H.edges ∧ H.inc (ex w) = {x, w} ∧
            ey w ∈ H.edges ∧ H.inc (ey w) = {y, w}) ∧
          lamHat ≤ ω e_xy + ∑ w ∈ U, min (ω (ex w)) (ω (ey w)))
        u v) :
    (#(H.contract φ).verts = 1 → minCut H ω = lamHat) ∧
      (2 ≤ #(H.contract φ).verts → min lamHat (minCut (H.contract φ) ω) = minCut H ω) := by
  apply safeContraction_minCut hV hle
  intro A _ hnot
  obtain ⟨x, y, ⟨e_xy, U, ex, ey, hxy_e, hinc_xy, hxU, hyU, hU, hheavy⟩, hsep⟩ :=
    exists_rel_split_of_not_cutRespects hgen hnot
  exact le_trans hheavy (heavyNeighborhood_cutVal_ge hω hxy_e hinc_xy hxU hyU ex ey hU hsep)

end Rule7HeavyNeighborhood

end Papers.arxiv_2504_19842
