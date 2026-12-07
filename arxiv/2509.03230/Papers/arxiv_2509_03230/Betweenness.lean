module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Noschese, Lothar Reichel, "Network
   connectivity analysis via shortest paths", arXiv:2509.03230 (v2),
   https://arxiv.org/abs/2509.03230. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_03230.Centrality

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Edge and Node $K$-Betweenness Centrality and Undirected Symmetry

This module formalizes node betweenness centrality (Section 1, lines 207–210; Section 4, lines
588–591), edge $K$-betweenness centrality $\hat{b}_{i,j}^{(K)}$ (Section 4, `\label{kb}` and
`\label{ineq_he2}`, lines 593–625), and undirected edge-betweenness symmetry (Remark 5, lines
875–883) of Silvia Noschese and Lothar Reichel, *"Network connectivity
analysis via shortest paths"* (`arXiv:2509.03230v2`):

1. **Edge $K$-betweenness centrality and shortest-path decomposition**:
   `walkUsesArc`, `kShortestPathsThroughArc`, `edgeKBetweennessCentrality`,
   `edgeBetweennessCentrality`, and `kShortestPathsThroughArc_eq_mul`.
2. **Monotonicity of edge $K$-betweenness centrality**:
   `edgeKBetweennessCentrality_one_eq_one`, `edgeKBetweennessCentrality_mono`, and
   `prop_ineq_he2`.
3. **Node $K$-betweenness centrality and Brandes-style vertex decomposition**:
   `walkUsesInteriorNode`, `kShortestPathsThroughNode`, `nodeKBetweennessCentrality`,
   `nodeBetweennessCentrality`, `nodeKBetweennessCentrality_mono`, and
   `kShortestPathsThroughNode_eq_mul`.
4. **Undirected symmetry of edge betweenness**:
   `kShortestPathsThroughArc_symm_of_isSymmetric`,
   `edgeKBetweennessCentrality_symm_of_isSymmetric`, and
   `edgeBetweennessCentrality_symm_of_isSymmetric`.

## Source correspondence

- `paperR5_after_galley_proof.tex` (`arXiv:2509.03230v2`):
  - Section 1 (lines 207–210) & Section 4 (lines 588–591): `walkUsesInteriorNode`,
    `kShortestPathsThroughNode`, `nodeKBetweennessCentrality`, `nodeBetweennessCentrality`,
    `kShortestPathsThroughNode_eq_mul`.
  - `\label{kb}` (lines 601–606): `walkUsesArc`, `kShortestPathsThroughArc`,
    `edgeKBetweennessCentrality`, `edgeBetweennessCentrality`.
  - `\label{ineq_he2}` (lines 610–617): `edgeKBetweennessCentrality_one_eq_one`,
    `edgeKBetweennessCentrality_mono`, `prop_ineq_he2`.
  - `\label{rmk_5}` (lines 875–883): `kShortestPathsThroughArc_symm_of_isSymmetric`,
    `edgeKBetweennessCentrality_symm_of_isSymmetric`,
    `edgeBetweennessCentrality_symm_of_isSymmetric`.

-/

@[expose] public section

open Finset Function Relation

namespace Papers.arxiv_2509_03230

/-! ### Edge $K$-Betweenness Centrality and Shortest-Path Decomposition -/

section EdgeBetweenness

/-- Whether the directed walk `p` from `h` to `k` traverses an arc from `i` to `j`. -/
def walkUsesArc {V : Type*} {D : Digraph V} {h k : V}
    (p : TauCeti.ArrowWalk D.AdjHom h k) (i j : V) : Prop :=
  ∃ (e : D.AdjHom i j), ⟨i, j, e⟩ ∈ p.arrows

/-- Definitional unfolding of `walkUsesArc`. -/
lemma walkUsesArc_def {V : Type*} {D : Digraph V} {h k : V}
    (p : TauCeti.ArrowWalk D.AdjHom h k) (i j : V) :
    walkUsesArc p i j ↔ ∃ (e : D.AdjHom i j), ⟨i, j, e⟩ ∈ p.arrows :=
  Iff.rfl

/-- Classical decidability of `walkUsesArc`. -/
noncomputable instance instDecidablePredWalkUsesArc {V : Type*} {D : Digraph V} {h k : V}
    (i j : V) : DecidablePred fun p : TauCeti.ArrowWalk D.AdjHom h k ↦ walkUsesArc p i j := by
  classical
  infer_instance

/-- Number of shortest directed walks from `h` to `k` of length at most `K` that traverse the
arc `(i, j)`. -/
noncomputable def kShortestPathsThroughArc {V : Type*} [Fintype V] (D : Digraph V) (K : ℕ)
    (i j h k : V) : ℕ :=
  if D.edist h k ≤ (K : ℕ∞) then
    #(D.finsetWalkLength (D.dist h k) h k |>.filter fun p ↦ walkUsesArc p i j)
  else 0

/-- Definitional unfolding of `kShortestPathsThroughArc`. -/
lemma kShortestPathsThroughArc_def {V : Type*} [Fintype V] (D : Digraph V) (K : ℕ)
    (i j h k : V) :
    kShortestPathsThroughArc D K i j h k =
      if D.edist h k ≤ (K : ℕ∞) then
        #(D.finsetWalkLength (D.dist h k) h k |>.filter fun p ↦ walkUsesArc p i j)
      else 0 :=
  rfl

/-- When `D.edist h k ≤ (K : ℕ∞)`, `kShortestPathsThroughArc D K i j h k` counts the shortest
walks from `h` to `k` using `(i, j)`. -/
theorem kShortestPathsThroughArc_of_le {V : Type*} [Fintype V] {D : Digraph V} {K : ℕ}
    {i j h k : V} (hle : D.edist h k ≤ (K : ℕ∞)) :
    kShortestPathsThroughArc D K i j h k =
      #(D.finsetWalkLength (D.dist h k) h k |>.filter fun p ↦ walkUsesArc p i j) := by
  simp [kShortestPathsThroughArc_def, hle]

/-- When `(K : ℕ∞) < D.edist h k`, `kShortestPathsThroughArc D K i j h k = 0`. -/
theorem kShortestPathsThroughArc_of_gt {V : Type*} [Fintype V] {D : Digraph V} {K : ℕ}
    {i j h k : V} (hgt : (K : ℕ∞) < D.edist h k) :
    kShortestPathsThroughArc D K i j h k = 0 := by
  simp [kShortestPathsThroughArc_def, not_le_of_gt hgt]

/-- At most `kPathCounter D K h k` shortest walks from `h` to `k` of length `≤ K` pass through
`(i, j)`. -/
theorem kShortestPathsThroughArc_le_kPathCounter {V : Type*} [Fintype V] (D : Digraph V) (K : ℕ)
    (i j h k : V) :
    kShortestPathsThroughArc D K i j h k ≤ kPathCounter D K h k := by
  rw [kShortestPathsThroughArc_def, kPathCounter_def, walkCount_def]
  split_ifs with hle
  · exact Finset.card_filter_le _ _
  · exact le_rfl

/-- **Definition 4**: edge $K$-betweenness centrality $\hat{b}_{i,j}^{(K)}$ of the
directed arc `(i, j)`. -/
noncomputable def edgeKBetweennessCentrality {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (K : ℕ) (i j : V) : ℝ :=
  ∑ h : V, ∑ k ∈ Finset.univ.erase h,
    if 0 < kPathCounter D K h k then
      (kShortestPathsThroughArc D K i j h k : ℝ) / (kPathCounter D K h k : ℝ)
    else 0

/-- Definitional unfolding of `edgeKBetweennessCentrality`. -/
lemma edgeKBetweennessCentrality_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (K : ℕ) (i j : V) :
    edgeKBetweennessCentrality D K i j =
      ∑ h : V, ∑ k ∈ Finset.univ.erase h,
        if 0 < kPathCounter D K h k then
          (kShortestPathsThroughArc D K i j h k : ℝ) / (kPathCounter D K h k : ℝ)
        else 0 :=
  rfl

/-- Edge betweenness centrality $\hat{b}_{i,j} = \hat{b}_{i,j}^{(n-1)}$ (Section 4, line 593).
-/
noncomputable def edgeBetweennessCentrality {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (i j : V) : ℝ :=
  edgeKBetweennessCentrality D (Fintype.card V - 1) i j

/-- Definitional unfolding of `edgeBetweennessCentrality`. -/
lemma edgeBetweennessCentrality_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (i j : V) :
    edgeBetweennessCentrality D i j =
      edgeKBetweennessCentrality D (Fintype.card V - 1) i j :=
  rfl

private theorem list_append_cons_inj_of_nodup {α : Type*} {l₁ l₂ l₁' l₂' : List α} {a : α}
    (hnodup : (l₁ ++ a :: l₂).Nodup) (heq : l₁ ++ a :: l₂ = l₁' ++ a :: l₂') :
    l₁ = l₁' ∧ l₂ = l₂' := by
  have hnodup' : (l₁' ++ a :: l₂').Nodup := heq ▸ hnodup
  have ha1 : a ∉ l₁ := fun h ↦ (List.nodup_append.mp hnodup).2.2 a h a List.mem_cons_self rfl
  have ha1' : a ∉ l₁' := fun h ↦ (List.nodup_append.mp hnodup').2.2 a h a List.mem_cons_self rfl
  have hlen : l₁.length = l₁'.length := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hget := congrArg (fun l ↦ l[l₁.length]?) heq
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_append_left hlt] at hget
      exact ha1' (List.mem_of_getElem? hget.symm)
    · have hget := congrArg (fun l ↦ l[l₁'.length]?) heq
      rw [List.getElem?_append_right le_rfl, Nat.sub_self, List.getElem?_cons_zero,
        List.getElem?_append_left hgt] at hget
      exact ha1 (List.mem_of_getElem? hget)
  have hl1 : l₁ = l₁' := by
    have htake := congrArg (List.take l₁.length) heq
    rw [List.take_left, hlen, List.take_left] at htake
    exact htake
  subst hl1
  exact ⟨rfl, List.cons.inj (List.append_cancel_left heq) |>.2⟩

private theorem arrowWalk_length_comp_cons {V : Type*} {Q : V → V → Type*} {h i j k : V}
    (p₁ : TauCeti.ArrowWalk Q h i) (e : Q i j) (p₂ : TauCeti.ArrowWalk Q j k) :
    (p₁.comp (((TauCeti.ArrowWalk.nil i).cons e).comp p₂)).length =
      p₁.length + 1 + p₂.length := by
  rw [← TauCeti.ArrowWalk.length_arrows, TauCeti.ArrowWalk.arrows_comp,
    TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons, TauCeti.ArrowWalk.arrows_nil,
    List.nil_append, List.singleton_append, List.length_append, List.length_cons,
    TauCeti.ArrowWalk.length_arrows, TauCeti.ArrowWalk.length_arrows]
  omega

private theorem enat_add_eq_of_le_of_ne_top {a b c d : ℕ∞} (hac : a ≤ c) (hbd : b ≤ d)
    (heq : c + d = a + b) (htop : a + b ≠ ⊤) : c = a ∧ d = b := by
  have hcb : c + b = a + b := le_antisymm (heq ▸ by gcongr) (by gcongr)
  have hctop : c ≠ ⊤ := fun hc ↦ htop (by rw [hc] at heq; simpa using heq.symm)
  have hbtop : b ≠ ⊤ := fun hb ↦ htop (by rw [hb] at htop; simp at htop)
  have hatop : a ≠ ⊤ := fun ha ↦ htop (by rw [ha] at htop; simp at htop)
  have hdtop : d ≠ ⊤ := fun hd ↦ htop (by rw [hd] at heq; simpa using heq.symm)
  lift a to ℕ using hatop; lift b to ℕ using hbtop; lift c to ℕ using hctop; lift d to ℕ using hdtop
  norm_cast at heq hcb
  exact ⟨by exact_mod_cast (show c = a by omega), by exact_mod_cast (show d = b by omega)⟩

private theorem enat_add_eq_add_of_le_of_ne_top {a b c d : ℕ∞} (hac : a ≤ c) (hbd : b ≤ d)
    (heq : c + 1 + d = a + 1 + b) (htop : a + 1 + b ≠ ⊤) : c = a ∧ d = b := by
  obtain ⟨hc1, hd⟩ := enat_add_eq_of_le_of_ne_top (by gcongr : a + 1 ≤ c + 1) hbd heq htop
  have hctop : c ≠ ⊤ := fun hc ↦ htop (by rw [hc] at heq; simpa using heq.symm)
  have hatop : a ≠ ⊤ := fun ha ↦ htop (by rw [ha] at htop; simp at htop)
  lift a to ℕ using hatop; lift c to ℕ using hctop
  norm_cast at hc1
  exact ⟨by exact_mod_cast (show c = a by omega), hd⟩

private theorem arrowWalk_eq_of_arrows_eq {V : Type*} {D : Digraph V} {u v : V}
    {p₁ p₂ : TauCeti.ArrowWalk D.AdjHom u v} (ha : p₁.arrows = p₂.arrows) : p₁ = p₂ := by
  apply TauCeti.ArrowWalk.vertices_injective
  rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows,
    TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows, ha]

private theorem pathCounter_eq_card_finsetWalkLength {V : Type*} [Fintype V] (D : Digraph V)
    {u v : V} (htop : D.edist u v ≠ ⊤) :
    pathCounter D u v = #(D.finsetWalkLength (D.dist u v) u v) :=
  (kPathCounter_of_le (K := Fintype.card V - 1)
    (edist_le_card_sub_one_of_ne_top htop)).trans (walkCount_def D (D.dist u v) u v)

private theorem length_eq_dist_of_cast_eq_edist {V : Type*} (D : Digraph V) {u v : V} {n : ℕ}
    (hn : (n : ℕ∞) = D.edist u v) (htop : D.edist u v ≠ ⊤) : n = D.dist u v := by
  apply Nat.cast_injective (R := ℕ∞); rw [hn, D.dist_def, ENat.natCast_toNat htop]

private theorem dist_eq_cast_edist {V : Type*} (D : Digraph V) {u v : V}
    (htop : D.edist u v ≠ ⊤) : (D.dist u v : ℕ∞) = D.edist u v := by
  rw [D.dist_def, ENat.natCast_toNat htop]

private theorem ne_top_left_of_add_eq {a b c : ℕ∞} (heq : a + b = c) (hc : c ≠ ⊤) : a ≠ ⊤ :=
  fun ha ↦ hc (by rw [ha, top_add] at heq; exact heq.symm)

private theorem ne_top_right_of_add_eq {a b c : ℕ∞} (heq : a + b = c) (hc : c ≠ ⊤) : b ≠ ⊤ :=
  fun hb ↦ hc (by rw [hb, add_top] at heq; exact heq.symm)

private theorem card_bij_concat_paths {V : Type*} [Fintype V] (D : Digraph V) {h k : V}
    {α β : Type*} (s₁ : Finset α) (s₂ : Finset β)
    (P : TauCeti.ArrowWalk D.AdjHom h k → Prop) [DecidablePred P]
    (join : α → β → TauCeti.ArrowWalk D.AdjHom h k)
    (hmem : ∀ a ∈ s₁, ∀ b ∈ s₂, (join a b).length = D.dist h k ∧ P (join a b))
    (hinj : ∀ a₁ ∈ s₁, ∀ b₁ ∈ s₂, ∀ a₂ ∈ s₁, ∀ b₂ ∈ s₂,
      join a₁ b₁ = join a₂ b₂ → a₁ = a₂ ∧ b₁ = b₂)
    (hsurj : ∀ p, p.length = D.dist h k → P p → ∃ a ∈ s₁, ∃ b ∈ s₂, join a b = p) :
    #(D.finsetWalkLength (D.dist h k) h k |>.filter P) = #s₁ * #s₂ := by
  rw [← Finset.card_product]; symm
  refine Finset.card_bij (fun q _ ↦ join q.1 q.2)
    (fun q hq ↦ ?_) (fun q₁ hq₁ q₂ hq₂ heq ↦ ?_) (fun p hp ↦ ?_)
  · obtain ⟨hq1, hq2⟩ := Finset.mem_product.mp hq
    rw [Finset.mem_filter, D.mem_finsetWalkLength_iff]; exact hmem q.1 hq1 q.2 hq2
  · obtain ⟨hq1_a, hq1_b⟩ := Finset.mem_product.mp hq₁
    obtain ⟨hq2_a, hq2_b⟩ := Finset.mem_product.mp hq₂
    obtain ⟨ha, hb⟩ := hinj q₁.1 hq1_a q₁.2 hq1_b q₂.1 hq2_a q₂.2 hq2_b heq
    exact Prod.ext ha hb
  · rw [Finset.mem_filter, D.mem_finsetWalkLength_iff] at hp
    obtain ⟨a, ha, b, hb, hab⟩ := hsurj p hp.1 hp.2
    exact ⟨(a, b), Finset.mem_product.mpr ⟨ha, hb⟩, hab⟩

/-- **Brandes-style shortest-path decomposition**: for an arc `(i, j)` with `i ≠ j` and
vertices `h, k`, the number of shortest walks from `h` to `k` of length at most `K` passing
through `(i, j)` equals `pathCounter D h i * pathCounter D j k` when `D.edist h k ≤ K` and
`D.edist h i + 1 + D.edist j k = D.edist h k`, and `0` otherwise. -/
theorem kShortestPathsThroughArc_eq_mul {V : Type*} [Fintype V] (D : Digraph V) (K : ℕ)
    {i j h k : V} (hadj : D.Adj i j) (hne : i ≠ j) :
    kShortestPathsThroughArc D K i j h k =
      if D.edist h k ≤ (K : ℕ∞) ∧ D.edist h i + 1 + D.edist j k = D.edist h k then
        pathCounter D h i * pathCounter D j k
      else 0 := by
  classical
  let e : D.AdjHom i j := ⟨hadj⟩
  have hed_ij : D.edist i j = 1 := D.edist_eq_one_of_adj_of_ne hadj hne
  by_cases hleK : D.edist h k ≤ (K : ℕ∞)
  · have htop_hk : D.edist h k ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top K) hleK
    have hed_hk : (D.dist h k : ℕ∞) = D.edist h k := dist_eq_cast_edist D htop_hk
    have htri : D.edist h k ≤ D.edist h i + 1 + D.edist j k := by
      calc D.edist h k ≤ D.edist h i + D.edist i k := D.edist_triangle h i k
        _ ≤ D.edist h i + (D.edist i j + D.edist j k) :=
            add_le_add_right (D.edist_triangle i j k) _
        _ = D.edist h i + 1 + D.edist j k := by rw [hed_ij, add_assoc]
    by_cases hsplit : D.edist h i + 1 + D.edist j k = D.edist h k
    · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hleK, hsplit⟩ hn),
        kShortestPathsThroughArc_of_le hleK]
      have htop_hi : D.edist h i ≠ ⊤ :=
        ne_top_left_of_add_eq rfl (ne_top_left_of_add_eq hsplit htop_hk)
      have htop_jk : D.edist j k ≠ ⊤ := ne_top_right_of_add_eq hsplit htop_hk
      have hdist_sum : D.dist h i + 1 + D.dist j k = D.dist h k := by
        apply length_eq_dist_of_cast_eq_edist D _ htop_hk; push_cast
        rw [dist_eq_cast_edist D htop_hi, dist_eq_cast_edist D htop_jk, hsplit]
      rw [pathCounter_eq_card_finsetWalkLength D htop_hi,
        pathCounter_eq_card_finsetWalkLength D htop_jk]
      refine card_bij_concat_paths D _ _ _
        (fun p₁ p₂ ↦ p₁.comp (((TauCeti.ArrowWalk.nil i).cons e).comp p₂))
        (fun p₁ hp₁ p₂ hp₂ ↦ ?_) (fun a₁ ha₁ b₁ hb₁ a₂ _ b₂ _ heq ↦ ?_) (fun p hp ⟨e', he'⟩ ↦ ?_)
      · rw [D.mem_finsetWalkLength_iff] at hp₁ hp₂
        refine ⟨by rw [arrowWalk_length_comp_cons, hp₁, hp₂, hdist_sum], ⟨e, ?_⟩⟩
        simp [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons,
          TauCeti.ArrowWalk.arrows_nil]
      · rw [D.mem_finsetWalkLength_iff] at ha₁ hb₁
        have hshort : IsShortestWalk D (a₁.comp (((TauCeti.ArrowWalk.nil i).cons e).comp b₁)) :=
          show ((a₁.comp (((TauCeti.ArrowWalk.nil i).cons e).comp b₁)).length : ℕ∞) = D.edist h k by
            rw [arrowWalk_length_comp_cons, ha₁, hb₁, hdist_sum, hed_hk]
        have harrows :
            a₁.arrows ++ ⟨i, j, e⟩ :: b₁.arrows = a₂.arrows ++ ⟨i, j, e⟩ :: b₂.arrows := by
          simpa [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons] using
            congrArg TauCeti.ArrowWalk.arrows heq
        have hnodup' : (a₁.arrows ++ ⟨i, j, e⟩ :: b₁.arrows).Nodup := by
          simpa [TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons] using
            hshort.isPath.nodup_arrows
        obtain ⟨ha, hb⟩ := list_append_cons_inj_of_nodup hnodup' harrows
        exact ⟨arrowWalk_eq_of_arrows_eq ha, arrowWalk_eq_of_arrows_eq hb⟩
      · obtain rfl : e' = e := Subsingleton.elim e' e
        obtain ⟨p₁, p₂, hp_eq⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he'
        have hlen_sum :
            (p₁.length : ℕ∞) + 1 + (p₂.length : ℕ∞) = D.edist h i + 1 + D.edist j k := by
          have hlen_p : p.length = p₁.length + 1 + p₂.length := by
            rw [hp_eq, arrowWalk_length_comp_cons]
          exact_mod_cast (show ((p₁.length + 1 + p₂.length : ℕ) : ℕ∞) = _ by
            rw [← hlen_p, hp, hed_hk, hsplit])
        obtain ⟨hp1_ed, hp2_ed⟩ := enat_add_eq_add_of_le_of_ne_top
          (D.edist_le_length p₁) (D.edist_le_length p₂) hlen_sum (hsplit ▸ htop_hk)
        exact ⟨p₁,
          D.mem_finsetWalkLength_iff.mpr (length_eq_dist_of_cast_eq_edist D hp1_ed htop_hi),
          p₂,
          D.mem_finsetWalkLength_iff.mpr (length_eq_dist_of_cast_eq_edist D hp2_ed htop_jk),
          hp_eq.symm⟩
    · rw [ite_eq_right_iff.mpr (fun hcond ↦ absurd hcond.2 hsplit),
        kShortestPathsThroughArc_of_le hleK, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p hp ⟨e', he'⟩
      rw [D.mem_finsetWalkLength_iff] at hp
      obtain rfl : e' = e := Subsingleton.elim e' e
      obtain ⟨p₁, p₂, hp_eq⟩ := TauCeti.ArrowWalk.exists_eq_comp_cons_comp_of_mem_arrows he'
      have hle_split : D.edist h i + 1 + D.edist j k ≤ D.edist h k := by
        have hp1 := D.edist_le_length p₁; have hp2 := D.edist_le_length p₂
        have hlen_p : ((p₁.length + 1 + p₂.length : ℕ) : ℕ∞) = D.edist h k := by
          rw [← arrowWalk_length_comp_cons p₁ e p₂, ← hp_eq, hp, hed_hk]
        calc D.edist h i + 1 + D.edist j k
            ≤ (p₁.length : ℕ∞) + 1 + (p₂.length : ℕ∞) := by gcongr
          _ = ((p₁.length + 1 + p₂.length : ℕ) : ℕ∞) := by push_cast; rfl
          _ = D.edist h k := hlen_p
      exact hsplit (le_antisymm hle_split htri)
  · rw [ite_eq_right_iff.mpr (fun hcond ↦ absurd hcond.1 hleK),
      kShortestPathsThroughArc_of_gt (lt_of_not_ge hleK)]

end EdgeBetweenness

/-! ### Proposition 10: Monotonicity of Edge $K$-Betweenness Centrality -/

section Proposition10

private theorem pathCounter_self_eq_one {V : Type*} [Fintype V] (D : Digraph V) (v : V) :
    pathCounter D v v = 1 :=
  kPathCounter_self D (Fintype.card V - 1) v

private theorem betweenness_sum_mono {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (f : ℕ → V → V → ℕ) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂)
    (hf : ∀ h k, D.edist h k ≤ (K₁ : ℕ∞) → f K₁ h k = f K₂ h k) :
    (∑ h : V, ∑ k ∈ Finset.univ.erase h,
      if 0 < kPathCounter D K₁ h k then (f K₁ h k : ℝ) / (kPathCounter D K₁ h k : ℝ) else 0) ≤
    (∑ h : V, ∑ k ∈ Finset.univ.erase h,
      if 0 < kPathCounter D K₂ h k then (f K₂ h k : ℝ) / (kPathCounter D K₂ h k : ℝ) else 0) := by
  refine Finset.sum_le_sum fun h _ ↦ Finset.sum_le_sum fun k _ ↦ ?_
  by_cases h1 : D.edist h k ≤ (K₁ : ℕ∞)
  · have h2 : D.edist h k ≤ (K₂ : ℕ∞) := h1.trans (Nat.cast_le.mpr hK)
    rw [kPathCounter_of_le h1, kPathCounter_of_le h2, hf h k h1]
  · rw [kPathCounter_of_gt (lt_of_not_ge h1)]
    simp only [lt_self_iff_false, ↓reduceIte]
    split_ifs
    · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
    · exact le_rfl

/-- For `K = 1` in a loopless digraph, any arc `(i, j)` has $\hat{b}_{i,j}^{(1)} = 1$
(proof of Proposition `\label{ineq_he2}`, lines 620–621). -/
theorem edgeKBetweennessCentrality_one_eq_one {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsLoopless) {i j : V} (hadj : D.Adj i j) :
    edgeKBetweennessCentrality D 1 i j = 1 := by
  have hne : i ≠ j := hD.ne_of_adj hadj
  rw [edgeKBetweennessCentrality_def]
  have hsum_h : ∀ h : V,
      (∑ k ∈ Finset.univ.erase h,
        if 0 < kPathCounter D 1 h k then
          (kShortestPathsThroughArc D 1 i j h k : ℝ) / (kPathCounter D 1 h k : ℝ)
        else 0) = if h = i then 1 else 0 := by
    intro h
    by_cases hhi : h = i
    · subst hhi
      have hj_mem : j ∈ Finset.univ.erase h := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
      rw [ite_eq_left_iff.mpr (fun hn ↦ absurd rfl hn), ← Finset.add_sum_erase _ _ hj_mem]
      have hself_term :
          (if 0 < kPathCounter D 1 h j then
            (kShortestPathsThroughArc D 1 h j h j : ℝ) / (kPathCounter D 1 h j : ℝ)
          else 0) = 1 := by
        have hcnt : kPathCounter D 1 h j = 1 := kPathCounter_one_of_adj le_rfl hne hadj
        have hed : D.edist h j = 1 := D.edist_eq_one_of_adj_of_ne hadj hne
        have hthrough : kShortestPathsThroughArc D 1 h j h j = 1 := by
          rw [kShortestPathsThroughArc_eq_mul D 1 hadj hne]
          have hcond : D.edist h j ≤ ((1 : ℕ) : ℕ∞) ∧
              D.edist h h + 1 + D.edist j j = D.edist h j := by simp [hed]
          rw [ite_eq_left_iff.mpr (fun hn ↦ absurd hcond hn),
            pathCounter_self_eq_one D h, pathCounter_self_eq_one D j]
        rw [hcnt, hthrough]; simp
      have hrest :
          ∑ k ∈ (Finset.univ.erase h).erase j,
            (if 0 < kPathCounter D 1 h k then
              (kShortestPathsThroughArc D 1 h j h k : ℝ) / (kPathCounter D 1 h k : ℝ)
            else 0) = 0 := by
        refine Finset.sum_eq_zero fun k hk ↦ ?_
        have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
        split_ifs with hpos
        · have hle1 : D.edist h k ≤ (1 : ℕ∞) := kPathCounter_pos_iff.mp hpos
          have hthrough : kShortestPathsThroughArc D 1 h j h k = 0 := by
            rw [kShortestPathsThroughArc_eq_mul D 1 hadj hne, ite_eq_right_iff]
            rintro ⟨_, hsplit⟩
            have h1 : D.edist j k ≤ (1 : ℕ∞) := by
              calc D.edist j k ≤ 0 + 1 + D.edist j k := by simp
                _ = D.edist h h + 1 + D.edist j k := by simp
                _ = D.edist h k := hsplit
                _ ≤ 1 := hle1
            rcases eq_or_lt_of_le (zero_le (a := D.edist j k)) with h0 | hpos_jk
            · exact absurd (D.edist_eq_zero_iff.mp h0.symm).symm hkj
            · have heq1 : D.edist j k = 1 := le_antisymm h1 (Order.one_le_iff_pos.mpr hpos_jk)
              rw [D.edist_self, heq1] at hsplit
              exact absurd (hle1.trans_eq' hsplit.symm) (by decide)
          simp [hthrough]
        · rfl
      rw [hself_term, hrest, add_zero]
    · rw [ite_eq_right_iff.mpr (fun heq ↦ absurd heq hhi)]
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      split_ifs with hpos
      · have hle1 : D.edist h k ≤ (1 : ℕ∞) := kPathCounter_pos_iff.mp hpos
        have hthrough : kShortestPathsThroughArc D 1 i j h k = 0 := by
          rw [kShortestPathsThroughArc_eq_mul D 1 hadj hne, ite_eq_right_iff]
          rintro ⟨_, hsplit⟩
          have hpos_hi : 1 ≤ D.edist h i := Order.one_le_iff_pos.mpr (D.edist_pos_of_ne hhi)
          have hle_add : (2 : ℕ∞) ≤ 1 := by
            calc (2 : ℕ∞) = 1 + 1 + 0 := rfl
              _ ≤ D.edist h i + 1 + D.edist j k := by gcongr; exact bot_le
              _ = D.edist h k := hsplit
              _ ≤ 1 := hle1
          exact absurd hle_add (by decide)
        simp [hthrough]
      · rfl
  simp [hsum_h]

/-- Edge $K$-betweenness centrality is monotone nondecreasing in `K` (`K₁ ≤ K₂`). -/
theorem edgeKBetweennessCentrality_mono {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (i j : V) :
    edgeKBetweennessCentrality D K₁ i j ≤ edgeKBetweennessCentrality D K₂ i j :=
  betweenness_sum_mono D (fun K h k ↦ kShortestPathsThroughArc D K i j h k) hK fun h k h1 ↦ by
    rw [kShortestPathsThroughArc_of_le h1,
      kShortestPathsThroughArc_of_le (h1.trans (Nat.cast_le.mpr hK))]

/-- **Proposition 10**: for `1 ≤ K ≤ n - 1` in a loopless digraph, any
directed arc `(i, j)` satisfies
`1 = \hat{b}_{i,j}^{(1)} \le \hat{b}_{i,j}^{(K)} \le \hat{b}_{i,j}`. -/
theorem prop_ineq_he2 {V : Type*} [Fintype V] [DecidableEq V] {D : Digraph V}
    (hD : D.IsLoopless) {i j : V} (hadj : D.Adj i j) {K : ℕ} (hK1 : 1 ≤ K)
    (hKn : K ≤ Fintype.card V - 1) :
    1 = edgeKBetweennessCentrality D 1 i j ∧
      edgeKBetweennessCentrality D 1 i j ≤ edgeKBetweennessCentrality D K i j ∧
      edgeKBetweennessCentrality D K i j ≤ edgeBetweennessCentrality D i j :=
  ⟨(edgeKBetweennessCentrality_one_eq_one hD hadj).symm,
    edgeKBetweennessCentrality_mono D hK1 i j,
    edgeKBetweennessCentrality_mono D hKn i j⟩

end Proposition10

/-! ### Node $K$-Betweenness Centrality and Shortest-Path Decomposition (Sections 1 & 4) -/

section NodeBetweenness

/-- Whether the directed walk `p` from `h` to `k` visits `i` as an interior vertex
(`i ∈ p.vertices` with `i ≠ h` and `i ≠ k`). -/
def walkUsesInteriorNode {V : Type*} {D : Digraph V} {h k : V}
    (p : TauCeti.ArrowWalk D.AdjHom h k) (i : V) : Prop :=
  i ∈ p.vertices ∧ i ≠ h ∧ i ≠ k

/-- Definitional unfolding of `walkUsesInteriorNode`. -/
lemma walkUsesInteriorNode_def {V : Type*} {D : Digraph V} {h k : V}
    (p : TauCeti.ArrowWalk D.AdjHom h k) (i : V) :
    walkUsesInteriorNode p i ↔ i ∈ p.vertices ∧ i ≠ h ∧ i ≠ k :=
  Iff.rfl

/-- Classical decidability of `walkUsesInteriorNode`. -/
noncomputable instance instDecidablePredWalkUsesInteriorNode {V : Type*} {D : Digraph V} {h k : V}
    (i : V) : DecidablePred fun p : TauCeti.ArrowWalk D.AdjHom h k ↦ walkUsesInteriorNode p i := by
  classical
  infer_instance

/-- Number of shortest directed walks from `h` to `k` of length at most `K` that pass through
node `i` as an interior vertex. -/
noncomputable def kShortestPathsThroughNode {V : Type*} [Fintype V] (D : Digraph V) (K : ℕ)
    (i h k : V) : ℕ :=
  if D.edist h k ≤ (K : ℕ∞) then
    #(D.finsetWalkLength (D.dist h k) h k |>.filter fun p ↦ walkUsesInteriorNode p i)
  else 0

/-- Definitional unfolding of `kShortestPathsThroughNode`. -/
lemma kShortestPathsThroughNode_def {V : Type*} [Fintype V] (D : Digraph V) (K : ℕ)
    (i h k : V) :
    kShortestPathsThroughNode D K i h k =
      if D.edist h k ≤ (K : ℕ∞) then
        #(D.finsetWalkLength (D.dist h k) h k |>.filter fun p ↦ walkUsesInteriorNode p i)
      else 0 :=
  rfl

/-- When `D.edist h k ≤ (K : ℕ∞)`, `kShortestPathsThroughNode D K i h k` counts the shortest
walks from `h` to `k` passing through interior node `i`. -/
theorem kShortestPathsThroughNode_of_le {V : Type*} [Fintype V] {D : Digraph V} {K : ℕ}
    {i h k : V} (hle : D.edist h k ≤ (K : ℕ∞)) :
    kShortestPathsThroughNode D K i h k =
      #(D.finsetWalkLength (D.dist h k) h k |>.filter fun p ↦ walkUsesInteriorNode p i) := by
  simp [kShortestPathsThroughNode_def, hle]

/-- When `(K : ℕ∞) < D.edist h k`, `kShortestPathsThroughNode D K i h k = 0`. -/
theorem kShortestPathsThroughNode_of_gt {V : Type*} [Fintype V] {D : Digraph V} {K : ℕ}
    {i h k : V} (hgt : (K : ℕ∞) < D.edist h k) :
    kShortestPathsThroughNode D K i h k = 0 := by
  simp [kShortestPathsThroughNode_def, not_le_of_gt hgt]

/-- At most `kPathCounter D K h k` shortest walks from `h` to `k` of length `≤ K` pass through
interior node `i`. -/
theorem kShortestPathsThroughNode_le_kPathCounter {V : Type*} [Fintype V] (D : Digraph V) (K : ℕ)
    (i h k : V) :
    kShortestPathsThroughNode D K i h k ≤ kPathCounter D K h k := by
  rw [kShortestPathsThroughNode_def, kPathCounter_def, walkCount_def]
  split_ifs with hle
  · exact Finset.card_filter_le _ _
  · exact le_rfl

/-- Node $K$-betweenness centrality of node `i` (Section 1, lines 207–210; Section 4, lines
588–591): the sum over all ordered pairs of distinct nodes `(h, k)` of the fraction of shortest
walks from `h` to `k` of length at most `K` that pass through interior node `i`. -/
noncomputable def nodeKBetweennessCentrality {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (K : ℕ) (i : V) : ℝ :=
  ∑ h : V, ∑ k ∈ Finset.univ.erase h,
    if 0 < kPathCounter D K h k then
      (kShortestPathsThroughNode D K i h k : ℝ) / (kPathCounter D K h k : ℝ)
    else 0

/-- Definitional unfolding of `nodeKBetweennessCentrality`. -/
lemma nodeKBetweennessCentrality_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (K : ℕ) (i : V) :
    nodeKBetweennessCentrality D K i =
      ∑ h : V, ∑ k ∈ Finset.univ.erase h,
        if 0 < kPathCounter D K h k then
          (kShortestPathsThroughNode D K i h k : ℝ) / (kPathCounter D K h k : ℝ)
        else 0 :=
  rfl

/-- Node betweenness centrality $b_i = b_i^{(n-1)}$ of node `i` (Section 1, lines 207–210;
Section 4, lines 588–591). -/
noncomputable def nodeBetweennessCentrality {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (i : V) : ℝ :=
  nodeKBetweennessCentrality D (Fintype.card V - 1) i

/-- Definitional unfolding of `nodeBetweennessCentrality`. -/
lemma nodeBetweennessCentrality_def {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) (i : V) :
    nodeBetweennessCentrality D i = nodeKBetweennessCentrality D (Fintype.card V - 1) i :=
  rfl

/-- Node $K$-betweenness centrality is monotone nondecreasing in `K` (`K₁ ≤ K₂`). -/
theorem nodeKBetweennessCentrality_mono {V : Type*} [Fintype V] [DecidableEq V]
    (D : Digraph V) {K₁ K₂ : ℕ} (hK : K₁ ≤ K₂) (i : V) :
    nodeKBetweennessCentrality D K₁ i ≤ nodeKBetweennessCentrality D K₂ i :=
  betweenness_sum_mono D (fun K h k ↦ kShortestPathsThroughNode D K i h k) hK fun h k h1 ↦ by
    rw [kShortestPathsThroughNode_of_le h1,
      kShortestPathsThroughNode_of_le (h1.trans (Nat.cast_le.mpr hK))]

private theorem arrowWalk_length_comp {V : Type*} {Q : V → V → Type*} {h i k : V}
    (p₁ : TauCeti.ArrowWalk Q h i) (p₂ : TauCeti.ArrowWalk Q i k) :
    (p₁.comp p₂).length = p₁.length + p₂.length := by
  rw [← TauCeti.ArrowWalk.length_arrows, TauCeti.ArrowWalk.arrows_comp,
    List.length_append, TauCeti.ArrowWalk.length_arrows, TauCeti.ArrowWalk.length_arrows]

private theorem arrowWalk_exists_comp_of_mem_vertices {V : Type*} {Q : V → V → Type*} {h k i : V}
    (p : TauCeti.ArrowWalk Q h k) (hi : i ∈ p.vertices) :
    ∃ (p₁ : TauCeti.ArrowWalk Q h i) (p₂ : TauCeti.ArrowWalk Q i k), p = p₁.comp p₂ := by
  let _ : Quiver V := ⟨Q⟩
  induction p with
  | nil =>
    rw [TauCeti.ArrowWalk.vertices_nil, List.mem_singleton] at hi
    subst hi; exact ⟨TauCeti.ArrowWalk.nil _, TauCeti.ArrowWalk.nil _, rfl⟩
  | cons q e ih =>
    rw [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.mem_append,
      List.mem_singleton] at hi
    rcases hi with hiq | rfl
    · obtain ⟨p₁, p₂, hq⟩ := ih hiq; exact ⟨p₁, p₂.cons e, by rw [hq, ← Quiver.Path.comp_cons]⟩
    · exact ⟨q.cons e, TauCeti.ArrowWalk.nil _, (Quiver.Path.comp_nil (q.cons e)).symm⟩

private theorem arrowWalk_mem_vertices_comp {V : Type*} {Q : V → V → Type*} {h i k : V}
    (p₁ : TauCeti.ArrowWalk Q h i) (p₂ : TauCeti.ArrowWalk Q i k) :
    i ∈ (p₁.comp p₂).vertices := by
  rw [TauCeti.ArrowWalk.vertices_comp, List.mem_append]
  right; rw [TauCeti.ArrowWalk.vertices_eq_cons_map_target_arrows]; exact List.mem_cons_self

/-- **Brandes-style vertex decomposition**: for vertices `i, h, k : V`, the number of shortest
walks from `h` to `k` of length at most `K` passing through interior node `i` equals
`pathCounter D h i * pathCounter D i k` when `i ≠ h`, `i ≠ k`, `D.edist h k ≤ K`, and
`D.edist h i + D.edist i k = D.edist h k`, and `0` otherwise. -/
theorem kShortestPathsThroughNode_eq_mul {V : Type*} [Fintype V] (D : Digraph V) (K : ℕ)
    (i h k : V) :
    kShortestPathsThroughNode D K i h k =
      by classical exact
        if i ≠ h ∧ i ≠ k ∧ D.edist h k ≤ (K : ℕ∞) ∧ D.edist h i + D.edist i k = D.edist h k then
          pathCounter D h i * pathCounter D i k
        else 0 := by
  classical
  by_cases hne : i ≠ h ∧ i ≠ k
  · obtain ⟨hih, hik⟩ := hne
    by_cases hleK : D.edist h k ≤ (K : ℕ∞)
    · have htop_hk : D.edist h k ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top K) hleK
      have hed_hk : (D.dist h k : ℕ∞) = D.edist h k := dist_eq_cast_edist D htop_hk
      have htri : D.edist h k ≤ D.edist h i + D.edist i k := D.edist_triangle h i k
      by_cases hsplit : D.edist h i + D.edist i k = D.edist h k
      · rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨hih, hik, hleK, hsplit⟩ hn),
          kShortestPathsThroughNode_of_le hleK]
        have htop_hi : D.edist h i ≠ ⊤ := ne_top_left_of_add_eq hsplit htop_hk
        have htop_ik : D.edist i k ≠ ⊤ := ne_top_right_of_add_eq hsplit htop_hk
        have hdist_sum : D.dist h i + D.dist i k = D.dist h k := by
          apply length_eq_dist_of_cast_eq_edist D _ htop_hk; push_cast
          rw [dist_eq_cast_edist D htop_hi, dist_eq_cast_edist D htop_ik, hsplit]
        rw [pathCounter_eq_card_finsetWalkLength D htop_hi,
          pathCounter_eq_card_finsetWalkLength D htop_ik]
        refine card_bij_concat_paths D _ _ _
          (fun p₁ p₂ ↦ p₁.comp p₂)
          (fun p₁ hp₁ p₂ hp₂ ↦ ?_) (fun a₁ ha₁ b₁ _ a₂ ha₂ b₂ _ heq ↦ ?_)
          (fun p hp ⟨hmem, _, _⟩ ↦ ?_)
        · rw [D.mem_finsetWalkLength_iff] at hp₁ hp₂
          exact ⟨by rw [arrowWalk_length_comp, hp₁, hp₂, hdist_sum],
            ⟨arrowWalk_mem_vertices_comp p₁ p₂, hih, hik⟩⟩
        · rw [D.mem_finsetWalkLength_iff] at ha₁ ha₂
          have hlen_a : a₁.arrows.length = a₂.arrows.length := by
            rw [TauCeti.ArrowWalk.length_arrows, TauCeti.ArrowWalk.length_arrows, ha₁, ha₂]
          have harrows : a₁.arrows ++ b₁.arrows = a₂.arrows ++ b₂.arrows := by
            simpa [TauCeti.ArrowWalk.arrows_comp] using congrArg TauCeti.ArrowWalk.arrows heq
          obtain ⟨ha, hb⟩ := List.append_inj harrows hlen_a
          exact ⟨arrowWalk_eq_of_arrows_eq ha, arrowWalk_eq_of_arrows_eq hb⟩
        · obtain ⟨p₁, p₂, hp_eq⟩ := arrowWalk_exists_comp_of_mem_vertices p hmem
          have hlen_sum :
              (p₁.length : ℕ∞) + (p₂.length : ℕ∞) = D.edist h i + D.edist i k := by
            have hlen_p : p.length = p₁.length + p₂.length := by
              rw [hp_eq, arrowWalk_length_comp]
            exact_mod_cast (show ((p₁.length + p₂.length : ℕ) : ℕ∞) = _ by
              rw [← hlen_p, hp, hed_hk, hsplit])
          obtain ⟨hp1_ed, hp2_ed⟩ := enat_add_eq_of_le_of_ne_top
            (D.edist_le_length p₁) (D.edist_le_length p₂) hlen_sum (hsplit ▸ htop_hk)
          exact ⟨p₁,
            D.mem_finsetWalkLength_iff.mpr (length_eq_dist_of_cast_eq_edist D hp1_ed htop_hi),
            p₂,
            D.mem_finsetWalkLength_iff.mpr (length_eq_dist_of_cast_eq_edist D hp2_ed htop_ik),
            hp_eq.symm⟩
      · rw [ite_eq_right_iff.mpr (fun hcond ↦ absurd hcond.2.2.2 hsplit),
          kShortestPathsThroughNode_of_le hleK, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro p hp ⟨hmem, _, _⟩
        rw [D.mem_finsetWalkLength_iff] at hp
        obtain ⟨p₁, p₂, hp_eq⟩ := arrowWalk_exists_comp_of_mem_vertices p hmem
        have hle_split : D.edist h i + D.edist i k ≤ D.edist h k := by
          have hp1 := D.edist_le_length p₁; have hp2 := D.edist_le_length p₂
          have hlen_p : ((p₁.length + p₂.length : ℕ) : ℕ∞) = D.edist h k := by
            rw [← arrowWalk_length_comp p₁ p₂, ← hp_eq, hp, hed_hk]
          calc D.edist h i + D.edist i k
              ≤ (p₁.length : ℕ∞) + (p₂.length : ℕ∞) := add_le_add hp1 hp2
            _ = ((p₁.length + p₂.length : ℕ) : ℕ∞) := by push_cast; rfl
            _ = D.edist h k := hlen_p
        exact hsplit (le_antisymm hle_split htri)
    · rw [ite_eq_right_iff.mpr (fun hcond ↦ absurd hcond.2.2.1 hleK),
        kShortestPathsThroughNode_of_gt (lt_of_not_ge hleK)]
  · rw [ite_eq_right_iff.mpr (fun hcond ↦ absurd ⟨hcond.1, hcond.2.1⟩ hne),
      kShortestPathsThroughNode_def]
    split_ifs with hleK
    · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      intro p _ ⟨_, hih, hik⟩; exact hne ⟨hih, hik⟩
    · rfl

end NodeBetweenness

/-! ### Undirected Symmetry of Edge Betweenness -/

section SymmetricEdgeBetweenness

private def walkReverse {V : Type*} {D : Digraph V} (hD : D.IsSymmetric) {h : V} :
    {k : V} → TauCeti.ArrowWalk D.AdjHom h k → TauCeti.ArrowWalk D.AdjHom k h
  | _, @Quiver.Path.nil _ .(_) _ => TauCeti.ArrowWalk.nil h
  | _, @Quiver.Path.cons _ .(_) _ _ x q e =>
    ((TauCeti.ArrowWalk.nil x).cons ⟨hD e.down⟩).comp (walkReverse hD q)

private theorem vertices_walkReverse {V : Type*} {D : Digraph V} (hD : D.IsSymmetric) {h k : V}
    (p : TauCeti.ArrowWalk D.AdjHom h k) :
    (walkReverse hD p).vertices = p.vertices.reverse := by
  induction p with
  | nil => rfl
  | cons q e ih =>
    rw [walkReverse, TauCeti.ArrowWalk.vertices_nil_cons_comp, ih,
      TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append, List.reverse_append]
    rfl

private theorem walkReverse_involutive {V : Type*} {D : Digraph V} (hD : D.IsSymmetric) {h k : V}
    (p : TauCeti.ArrowWalk D.AdjHom h k) :
    walkReverse hD (walkReverse hD p) = p := by
  apply TauCeti.ArrowWalk.vertices_injective
  rw [vertices_walkReverse, vertices_walkReverse, List.reverse_reverse]

private theorem arrows_walkReverse {V : Type*} {D : Digraph V} (hD : D.IsSymmetric) {h k : V}
    (p : TauCeti.ArrowWalk D.AdjHom h k) :
    (walkReverse hD p).arrows =
      (p.arrows.map fun a ↦ ⟨a.2.1, a.1, ⟨hD a.2.2.down⟩⟩).reverse := by
  induction p with
  | nil => simp [walkReverse, TauCeti.ArrowWalk.arrows_nil]
  | cons q e ih =>
    simp [walkReverse, TauCeti.ArrowWalk.arrows_comp, TauCeti.ArrowWalk.arrows_cons,
      TauCeti.ArrowWalk.arrows_nil, ih]

private theorem length_walkReverse {V : Type*} {D : Digraph V} (hD : D.IsSymmetric) {h k : V}
    (p : TauCeti.ArrowWalk D.AdjHom h k) :
    (walkReverse hD p).length = p.length := by
  rw [← TauCeti.ArrowWalk.length_arrows, arrows_walkReverse, List.length_reverse,
    List.length_map, TauCeti.ArrowWalk.length_arrows]

private theorem walkUsesArc_walkReverse_iff {V : Type*} {D : Digraph V} (hD : D.IsSymmetric)
    {h k i j : V} (p : TauCeti.ArrowWalk D.AdjHom h k) :
    walkUsesArc (walkReverse hD p) j i ↔ walkUsesArc p i j := by
  simp only [walkUsesArc_def, arrows_walkReverse, List.mem_reverse, List.mem_map]
  refine ⟨?_, fun ⟨e, he⟩ ↦ ⟨⟨hD e.down⟩, ⟨i, j, e⟩, he, rfl⟩⟩
  rintro ⟨e', ⟨u, v, e⟩, he, heq⟩
  simp only [Sigma.mk.injEq] at heq
  obtain ⟨rfl, rfl, _⟩ := heq
  exact ⟨e, he⟩

/-- **Remark 5 (`\label{rmk_5}`, path count symmetry)**: in a symmetric (undirected) digraph
`D`, the number of shortest walks from `h` to `k` of length `≤ K` traversing `(i, j)` equals
the number of shortest walks from `k` to `h` of length `≤ K` traversing `(j, i)`. -/
theorem kShortestPathsThroughArc_symm_of_isSymmetric {V : Type*} [Fintype V] {D : Digraph V}
    (hD : D.IsSymmetric) (K : ℕ) (i j h k : V) :
    kShortestPathsThroughArc D K i j h k = kShortestPathsThroughArc D K j i k h := by
  by_cases hle : D.edist h k ≤ (K : ℕ∞)
  · have hle' : D.edist k h ≤ (K : ℕ∞) := by rwa [edist_symm_of_isSymmetric hD k h]
    rw [kShortestPathsThroughArc_of_le hle, kShortestPathsThroughArc_of_le hle',
      dist_symm_of_isSymmetric hD h k]
    refine Finset.card_bij
      (fun p _ ↦ walkReverse hD p)
      (fun p hp ↦ ?_)
      (fun p₁ _ p₂ _ heq ↦ ?_)
      (fun q hq ↦ ?_)
    · rw [Finset.mem_filter, D.mem_finsetWalkLength_iff] at hp ⊢
      exact ⟨(length_walkReverse hD p).trans hp.1, (walkUsesArc_walkReverse_iff hD p).mpr hp.2⟩
    · calc p₁ = walkReverse hD (walkReverse hD p₁) := (walkReverse_involutive hD p₁).symm
        _ = walkReverse hD (walkReverse hD p₂) := by rw [heq]
        _ = p₂ := walkReverse_involutive hD p₂
    · rw [Finset.mem_filter, D.mem_finsetWalkLength_iff] at hq
      refine ⟨walkReverse hD q, ?_, walkReverse_involutive hD q⟩
      rw [Finset.mem_filter, D.mem_finsetWalkLength_iff]
      refine ⟨(length_walkReverse hD q).trans hq.1, ?_⟩
      have h1 := (walkUsesArc_walkReverse_iff hD (i := i) (j := j) (walkReverse hD q)).mp
      rw [walkReverse_involutive hD q] at h1
      exact h1 hq.2
  · have hgt : (K : ℕ∞) < D.edist h k := lt_of_not_ge hle
    have hgt' : (K : ℕ∞) < D.edist k h := by rwa [edist_symm_of_isSymmetric hD k h]
    rw [kShortestPathsThroughArc_of_gt hgt, kShortestPathsThroughArc_of_gt hgt']

/-- **Remark 5 (`\label{rmk_5}`, edge $K$-betweenness symmetry)**: in a symmetric (undirected)
digraph `D`, edge $K$-betweenness centrality is symmetric:
$\hat{b}_{i,j}^{(K)} = \hat{b}_{j,i}^{(K)}$. -/
theorem edgeKBetweennessCentrality_symm_of_isSymmetric {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsSymmetric) (K : ℕ) (i j : V) :
    edgeKBetweennessCentrality D K i j = edgeKBetweennessCentrality D K j i := by
  rw [edgeKBetweennessCentrality_def, edgeKBetweennessCentrality_def]
  have hterm : ∀ h k : V,
      (if 0 < kPathCounter D K h k then
        (kShortestPathsThroughArc D K i j h k : ℝ) / (kPathCounter D K h k : ℝ)
      else 0) =
      (if 0 < kPathCounter D K k h then
        (kShortestPathsThroughArc D K j i k h : ℝ) / (kPathCounter D K k h : ℝ)
      else 0) := fun h k ↦ by
    rw [kPathCounter_symm_of_isSymmetric hD K h k,
      kShortestPathsThroughArc_symm_of_isSymmetric hD K i j h k]
  simp_rw [hterm]
  simp only [Finset.sum_erase_eq_sub (Finset.mem_univ _), Finset.sum_sub_distrib]
  congr 1
  rw [Finset.sum_comm]

/-- **Remark 5 (`\label{rmk_5}`, edge betweenness symmetry)**: in a symmetric (undirected)
digraph `D`, edge betweenness centrality is symmetric: $\hat{b}_{i,j} = \hat{b}_{j,i}$. -/
theorem edgeBetweennessCentrality_symm_of_isSymmetric {V : Type*} [Fintype V] [DecidableEq V]
    {D : Digraph V} (hD : D.IsSymmetric) (i j : V) :
    edgeBetweennessCentrality D i j = edgeBetweennessCentrality D j i :=
  edgeKBetweennessCentrality_symm_of_isSymmetric hD (Fintype.card V - 1) i j

end SymmetricEdgeBetweenness

end Papers.arxiv_2509_03230
