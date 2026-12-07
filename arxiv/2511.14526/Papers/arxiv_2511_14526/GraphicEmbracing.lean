module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Kristóf Bérczi and Benedek Nádor, "A note on embracing exchange sequences in oriented matroids",
arXiv:2511.14526v2, https://arxiv.org/abs/2511.14526v2. Original paper copyright (c) 2025 the
authors, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Combinatorics.OrientedMatroid.GraphicMatroid
public import Papers.arxiv_2511_14526.AffineReduction
public import Papers.arxiv_2511_14526.DirectedTrees

/-!
# Oriented Graphic Matroid Embracing Exchange Theory

This module connects the graph-theoretic embracing exchange theory from `DirectedTrees` with the
signed-circuit oriented matroid framework of `GraphicMatroid`, formalizing the oriented-matroid
form of Section 2 of Bérczi and Nádor (*A note on embracing exchange sequences in oriented
matroids*, arXiv:2511.14526v2).

We establish:
1. Exact unique-path inclusion (`B[s, v₁] = T'[s, v₁]`) and full `s`–`t` directed-path structure in
   the one-step embracing exchange, proving uniqueness of the `s`–`v₁` path
   in `T'` together with both cases `e ∉ T[s, t]` and `e ∈ T[s, t]`.
2. Exact equivalences between `e`-embracing bases of `o.graphicSignedMatroid hE` and
   `IsEmbracingSpanningForest o` / `IsEmbracingSpanningTree o` avoiding `e`.
3. The monotone oriented graphic matroid theorem, proving that any two
   `e`-embracing bases `A, B` of `o.graphicSignedMatroid hE` admit a monotone `e`-embracing
   exchange sequence of length `q ≤ rank` staying inside `A ∪ B`, and verifying
   `EmbracingExchangeConjectureFor` at every rank `r`.
4. The disjoint-bases lower bound and strict monotonicity, both for
   spanning trees (`V(G).ncard - 1`) and in `graphicSignedMatroid`.

## Main declarations

* `Papers.arxiv_2511_14526.one_step_embracing_exchange_path_eq_isBase`,
  `Papers.arxiv_2511_14526.one_step_embracing_exchange_path_eq`: exact uniqueness of the
  `s`–`v₁` path in `T'` and full `s`–`t` directed-path characterization for the one-step exchange.
* `Papers.arxiv_2511_14526.graphicSignedMatroid_isEmbracing_iff`,
  `Papers.arxiv_2511_14526.graphicSignedMatroid_isEmbracing_of_isLoopAt`,
  `Papers.arxiv_2511_14526.graphicSignedMatroid_isEmbracing_iff_isEmbracingSpanningForest`,
  `Papers.arxiv_2511_14526.graphicSignedMatroid_isEmbracing_iff_isEmbracingSpanningTree`:
  directed-path, self-loop, `IsEmbracingSpanningForest`, and `IsEmbracingSpanningTree`
  characterizations of `IsEmbracing (o.graphicSignedMatroid hE) e B`.
* `Papers.arxiv_2511_14526.graphicSignedMatroid_exists_monotone_embracing_seq`,
  `Papers.arxiv_2511_14526.graphicSignedMatroid_embracingExchangeDist_le_rank`,
  `Papers.arxiv_2511_14526.graphicSignedMatroid_embracingExchangeConjectureFor`: existence of
  monotone `e`-embracing exchange sequences of length at most `rank` and verification of the
  conjecture on every graphic signed-circuit oriented matroid.
* `Papers.arxiv_2511_14526.exists_strictlyMonotone_embracing_spanningTree_seq_of_disjoint`,
  `Papers.arxiv_2511_14526.graphicSignedMatroid_strictlyMonotone_of_disjoint`: lower bound and
  strict monotonicity for disjoint embracing bases.

## Source correspondence

Source file: `simplex.tex`:

* Section 1.1 (lines 212–218):
  `Papers.arxiv_2511_14526.graphicSignedMatroid_isEmbracing_iff`,
  `Papers.arxiv_2511_14526.graphicSignedMatroid_isEmbracing_of_isLoopAt`.
* Claim 2.3 (line 282):
  `Papers.arxiv_2511_14526.one_step_embracing_exchange_path_eq_isBase`,
  `Papers.arxiv_2511_14526.one_step_embracing_exchange_path_eq`.
* Theorem 2.2 (lines 237, 274):
  `Papers.arxiv_2511_14526.graphicSignedMatroid_isEmbracing_iff_isEmbracingSpanningForest`,
  `Papers.arxiv_2511_14526.graphicSignedMatroid_isEmbracing_iff_isEmbracingSpanningTree`,
  `Papers.arxiv_2511_14526.graphicSignedMatroid_exists_monotone_embracing_seq`,
  `Papers.arxiv_2511_14526.graphicSignedMatroid_embracingExchangeDist_le_rank`,
  `Papers.arxiv_2511_14526.graphicSignedMatroid_embracingExchangeConjectureFor`.
* Section 2 (line 293):
  `Papers.arxiv_2511_14526.exists_strictlyMonotone_embracing_spanningTree_seq_of_disjoint`,
  `Papers.arxiv_2511_14526.graphicSignedMatroid_strictlyMonotone_of_disjoint`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_14526

open Set Matroid OrientedMatroid Graph
open scoped Graph

/-! ### 1. Exact Path Inclusion and Uniqueness for One-Step Exchange -/

section OneStepPathEq

variable {α β : Type*} {G : Graph α β}

private lemma isPath_left_of_append {x y z : α} {p : G.Walk x y} {q : G.Walk y z}
    (h : (p.append q).IsPath) : p.IsPath := by
  rw [Walk.isPath_def, Walk.support_append, List.nodup_append] at h
  exact (Walk.isPath_def p).mpr h.1

private lemma isPath_right_of_append {x y z : α} {p : G.Walk x y} {q : G.Walk y z}
    (h : (p.append q).IsPath) : q.IsPath := by
  rw [Walk.isPath_def, Walk.support_append_eq_support_dropLast_append, List.nodup_append] at h
  exact (Walk.isPath_def q).mpr h.2.1

private lemma eq_of_isPath_mem_edges_of_isBase {T : Set β} (hT : G.cycleMatroid.IsBase T)
    {u v : α} {p q : G.Walk u v} (hp : p.IsPath) (hq : q.IsPath)
    (hpT : ∀ g ∈ p.edges, g ∈ T) (hqT : ∀ g ∈ q.edges, g ∈ T) : p = q := by
  have hF : (G.restrict T).IsForest := (G.cycleMatroid_isBase_iff.mp hT).2.isForest
  let pT : (G.restrict T).Walk u v :=
    p.transfer restrict_le fun g hg ↦ ⟨p.edges_subset_edgeSet hg, hpT g hg⟩
  let qT : (G.restrict T).Walk u v :=
    q.transfer restrict_le fun g hg ↦ ⟨q.edges_subset_edgeSet hg, hqT g hg⟩
  have hpT_path : pT.IsPath := (Walk.isPath_transfer restrict_le p _).mpr hp
  have hqT_path : qT.IsPath := (Walk.isPath_transfer restrict_le q _).mpr hq
  calc
    p = pT.mapLe restrict_le := (Walk.mapLe_transfer _ _ _).symm
    _ = qT.mapLe restrict_le :=
      congrArg (Walk.mapLe restrict_le) (hF.eq_of_isPath hpT_path hqT_path)
    _ = q := Walk.mapLe_transfer _ _ _

private lemma one_step_path_props_of_exchange (o : G.Orientation)
    {s t v₀ v₁ : α} {B T : Set β} {f e : β}
    (hB : IsEmbracingSpanningForest o s t B)
    {q : G.Walk s t} (hq : IsDirectedTreePath o B q)
    {q₁ : G.Walk s v₀} (h : G.IsLink f v₀ v₁) {q₂ : G.Walk v₁ t}
    (hq_eq : q = q₁.append (.cons f h q₂))
    (hT : IsEmbracingSpanningForest o s t T) (hfT : f ∉ T) (heT : e ∈ T)
    (hT' : IsEmbracingSpanningForest o s t (insert f (T \ {e})))
    (hq₁fT' : ∀ g ∈ (q₁.append (.cons f h .nil)).edges, g ∈ insert f (T \ {e})) :
    (let T' := insert f (T \ {e})
    IsDirectedTreePath o T' (q₁.append (.cons f h .nil)) ∧
      (∀ r : G.Walk s v₁, r.IsPath → (∀ g ∈ r.edges, g ∈ T') →
        r = q₁.append (.cons f h .nil)) ∧
      (∀ r : G.Walk s v₁, r.IsPath → (∀ g ∈ r.edges, g ∈ B) →
        r = q₁.append (.cons f h .nil)) ∧
      (∀ pT : G.Walk s t, IsDirectedTreePath o T pT →
        (e ∉ pT.edges →
          IsDirectedTreePath o T' pT ∧
          ∀ r : G.Walk s t, r.IsPath → (∀ g ∈ r.edges, g ∈ T') → r = pT) ∧
        (e ∈ pT.edges →
          ∀ r : G.Walk s t, r.IsPath → (∀ g ∈ r.edges, g ∈ T') →
            ∃ p₂' : G.Walk v₁ t,
              IsDirectedTreePath o T' p₂' ∧
              r = (q₁.append (.cons f h .nil)).append p₂'))) := by
  intro T'
  have hq_assoc : q = (q₁.append (.cons f h .nil)).append q₂ := by
    rw [hq_eq, ← Walk.append_assoc, Walk.cons_append, Walk.nil_append]
  have hprefix_path : (q₁.append (.cons f h .nil)).IsPath :=
    isPath_left_of_append (hq_assoc ▸ hq.isPath)
  have hq_fo := hq.followsOrientation
  rw [hq_assoc, Walk.followsOrientation_append] at hq_fo
  have hprefix_dir : IsDirectedTreePath o T' (q₁.append (.cons f h .nil)) :=
    (isDirectedTreePath_iff o T' _).mpr ⟨hprefix_path, hq₁fT', hq_fo.1⟩
  have hprefix_B : ∀ g ∈ (q₁.append (.cons f h .nil)).edges, g ∈ B := fun g hg ↦
    hq.mem_of_mem_edges (by rw [hq_assoc, Walk.edges_append]; exact List.mem_append_left _ hg)
  have huniq_T' : ∀ r : G.Walk s v₁, r.IsPath → (∀ g ∈ r.edges, g ∈ T') →
      r = q₁.append (.cons f h .nil) := fun r hr hrT' ↦
    eq_of_isPath_mem_edges_of_isBase hT'.isBase hr hprefix_path hrT' hq₁fT'
  have huniq_B : ∀ r : G.Walk s v₁, r.IsPath → (∀ g ∈ r.edges, g ∈ B) →
      r = q₁.append (.cons f h .nil) := fun r hr hrB ↦
    eq_of_isPath_mem_edges_of_isBase hB.isBase hr hprefix_path hrB hprefix_B
  refine ⟨hprefix_dir, huniq_T', huniq_B, fun pT hpT ↦ ⟨fun hepT ↦ ?_, fun hepT r hr hrT' ↦ ?_⟩⟩
  · have hpT_T' : ∀ g ∈ pT.edges, g ∈ T' := fun g hg ↦
      mem_insert_of_mem f ⟨hpT.mem_of_mem_edges hg, fun hge ↦ hepT (hge ▸ hg)⟩
    have hpT_dir' : IsDirectedTreePath o T' pT :=
      (isDirectedTreePath_iff o T' pT).mpr ⟨hpT.isPath, hpT_T', hpT.followsOrientation⟩
    exact ⟨hpT_dir', fun r hr hrT' ↦
      eq_of_isPath_mem_edges_of_isBase hT'.isBase hr hpT.isPath hrT' hpT_T'⟩
  · obtain ⟨pT', hpT'⟩ := hT'.exists_isDirectedTreePath
    have hr_eq_pT' : r = pT' :=
      eq_of_isPath_mem_edges_of_isBase hT'.isBase hr hpT'.isPath hrT'
        (fun g hg ↦ hpT'.mem_of_mem_edges hg)
    have hr_fo : r.FollowsOrientation o := hr_eq_pT' ▸ hpT'.followsOrientation
    have hf_mem : f ∈ r.edges := by
      by_contra hfr
      have hrT : ∀ g ∈ r.edges, g ∈ T := fun g hg ↦ by
        rcases hrT' g hg with rfl | hgT
        · exact (hfr hg).elim
        · exact hgT.1
      have hfe : f ≠ e := fun hfe ↦ hfT (hfe ▸ heT)
      have he_not_r : e ∉ r.edges := fun her ↦ by
        rcases hrT' e her with hfe' | he'
        · exact hfe hfe'.symm
        · exact he'.2 rfl
      have hr_eq_pT : r = pT :=
        eq_of_isPath_mem_edges_of_isBase hT.isBase hr hpT.isPath hrT
          (fun g hg ↦ hpT.mem_of_mem_edges hg)
      exact he_not_r (hr_eq_pT ▸ hepT)
    obtain ⟨u', v', hf', r₁, r₂, hr_split⟩ := Walk.mem_edges_iff_exists_append.mp hf_mem
    have hf_fo : (o.tail ⟨f, h.edge_mem⟩).1 = v₀ ∧ (o.head ⟨f, h.edge_mem⟩).1 = v₁ := by
      have hq' := hq.followsOrientation
      rw [hq_eq, Walk.followsOrientation_append, Walk.followsOrientation_cons] at hq'
      exact ⟨hq'.2.1, hq'.2.2.1⟩
    have hf'_fo : (o.tail ⟨f, hf'.edge_mem⟩).1 = u' ∧ (o.head ⟨f, hf'.edge_mem⟩).1 = v' := by
      have hr'' := hr_fo
      rw [hr_split, Walk.followsOrientation_append, Walk.followsOrientation_cons] at hr''
      exact ⟨hr''.2.1, hr''.2.2.1⟩
    have hu' : v₀ = u' := hf_fo.1.symm.trans hf'_fo.1
    have hv' : v₁ = v' := hf_fo.2.symm.trans hf'_fo.2
    subst u'
    subst v'
    have hr₁_path : r₁.IsPath := isPath_left_of_append (hr_split ▸ hr)
    have hr₁_T' : ∀ g ∈ r₁.edges, g ∈ T' := fun g hg ↦
      hrT' g (by rw [hr_split, Walk.edges_append]; exact List.mem_append_left _ hg)
    have hq₁_path : q₁.IsPath := isPath_left_of_append (hq_eq ▸ hq.isPath)
    have hq₁_T' : ∀ g ∈ q₁.edges, g ∈ T' := fun g hg ↦
      hq₁fT' g (by rw [Walk.edges_append]; exact List.mem_append_left _ hg)
    have hr₁_eq_q₁ : r₁ = q₁ :=
      eq_of_isPath_mem_edges_of_isBase hT'.isBase hr₁_path hq₁_path hr₁_T' hq₁_T'
    have hr₂_path : r₂.IsPath :=
      ((Walk.isPath_cons f hf' r₂).mp (isPath_right_of_append (hr_split ▸ hr))).1
    have hr₂_T' : ∀ g ∈ r₂.edges, g ∈ T' := fun g hg ↦
      hrT' g (by
        rw [hr_split, Walk.edges_append, Walk.edges_cons]
        exact List.mem_append_right _ (List.mem_cons_of_mem _ hg))
    have hr₂_fo : r₂.FollowsOrientation o := by
      have hr'' := hr_fo
      rw [hr_split, Walk.followsOrientation_append, Walk.followsOrientation_cons] at hr''
      exact hr''.2.2.2
    refine ⟨r₂, (isDirectedTreePath_iff o T' r₂).mpr ⟨hr₂_path, hr₂_T', hr₂_fo⟩, ?_⟩
    rw [hr_split, hr₁_eq_q₁, ← Walk.append_assoc, Walk.cons_append, Walk.nil_append]

/-- Exact path uniqueness and full `s`–`t` directed-path structure for the one-step embracing
exchange on spanning forests: given `st`-embracing spanning forests `B` and `T`, a directed
`s`–`t` path `q = q₁.append (.cons f h q₂)` in `B` with `q₁` in `T` and `f ∉ T`, there exists
`e ∈ T` outside `q₁` such that for `T' := insert f (T \ {e})`:
1. `q₁.append (.cons f h .nil)` is a directed tree path in `T'` and every `s`–`v₁` path in `T'`
   (and in `B`) equals `q₁.append (.cons f h .nil)`;
2. for any directed `s`–`t` path `pT` in `T`, if `e ∉ pT.edges` then every `s`–`t` path in `T'`
   equals `pT`, while if `e ∈ pT.edges` then every `s`–`t` path `r` in `T'` factors as
   `(q₁.append (.cons f h .nil)).append p₂'` for a directed `v₁`–`t` path `p₂'` in `T'`. -/
theorem one_step_embracing_exchange_path_eq_isBase (o : G.Orientation) [Finite E(G)]
    {s t v₀ v₁ : α} {B T : Set β} {f : β}
    (hB : IsEmbracingSpanningForest o s t B)
    {q : G.Walk s t} (hq : IsDirectedTreePath o B q)
    {q₁ : G.Walk s v₀} (h : G.IsLink f v₀ v₁) {q₂ : G.Walk v₁ t}
    (hq_eq : q = q₁.append (.cons f h q₂))
    (hT : IsEmbracingSpanningForest o s t T)
    (hq₁T : ∀ g ∈ q₁.edges, g ∈ T) (hfT : f ∉ T) :
    ∃ e ∈ T,
      (let T' := insert f (T \ {e})
      IsEmbracingSpanningForest o s t T' ∧
      e ∉ q₁.edges ∧
      IsDirectedTreePath o T' (q₁.append (.cons f h .nil)) ∧
      (∀ r : G.Walk s v₁, r.IsPath → (∀ g ∈ r.edges, g ∈ T') →
        r = q₁.append (.cons f h .nil)) ∧
      (∀ r : G.Walk s v₁, r.IsPath → (∀ g ∈ r.edges, g ∈ B) →
        r = q₁.append (.cons f h .nil)) ∧
      (∀ pT : G.Walk s t, IsDirectedTreePath o T pT →
        (e ∉ pT.edges →
          IsDirectedTreePath o T' pT ∧
          ∀ r : G.Walk s t, r.IsPath → (∀ g ∈ r.edges, g ∈ T') → r = pT) ∧
        (e ∈ pT.edges →
          ∀ r : G.Walk s t, r.IsPath → (∀ g ∈ r.edges, g ∈ T') →
            ∃ p₂' : G.Walk v₁ t,
              IsDirectedTreePath o T' p₂' ∧
              r = (q₁.append (.cons f h .nil)).append p₂')) ∧
      (T ∩ B).ncard ≤ (T' ∩ B).ncard ∧
      (symmDiff T T').ncard = 2 ∧
      T' ⊆ T ∪ B) := by
  obtain ⟨e, heT, hT', heq₁, hq₁fT', hcard, hsymm, hsub⟩ :=
    one_step_embracing_exchange_isBase o hB hq h hq_eq hT hq₁T hfT
  obtain ⟨hdir, huniq_T', huniq_B, hpT_cases⟩ :=
    one_step_path_props_of_exchange o hB hq h hq_eq hT hfT heT hT' hq₁fT'
  exact ⟨e, heT, hT', heq₁, hdir, huniq_T', huniq_B, hpT_cases, hcard, hsymm, hsub⟩

/-- Exact path uniqueness and full `s`–`t` directed-path structure for the one-step embracing
exchange on spanning trees: given `st`-embracing spanning trees `B` and `T`, a directed `s`–`t`
path `q = q₁.append (.cons f h q₂)` in `B` with `q₁` in `T` and `f ∉ T`, there exists `e ∈ T`
outside `q₁` such that `T' := insert f (T \ {e})` is an `st`-embracing spanning tree satisfying
exact equality of the unique `s`–`v₁` paths in `T'` and `B` (`q₁.append (.cons f h .nil)`) and
the full `e ∉ T[s, t]` vs. `e ∈ T[s, t]` directed-path characterization. -/
theorem one_step_embracing_exchange_path_eq (o : G.Orientation) [Finite E(G)]
    {s t v₀ v₁ : α} {B T : Set β} {f : β}
    (hB : IsEmbracingSpanningTree o s t B)
    {q : G.Walk s t} (hq : IsDirectedTreePath o B q)
    {q₁ : G.Walk s v₀} (h : G.IsLink f v₀ v₁) {q₂ : G.Walk v₁ t}
    (hq_eq : q = q₁.append (.cons f h q₂))
    (hT : IsEmbracingSpanningTree o s t T)
    (hq₁T : ∀ g ∈ q₁.edges, g ∈ T) (hfT : f ∉ T) :
    ∃ e ∈ T,
      (let T' := insert f (T \ {e})
      IsEmbracingSpanningTree o s t T' ∧
      e ∉ q₁.edges ∧
      IsDirectedTreePath o T' (q₁.append (.cons f h .nil)) ∧
      (∀ r : G.Walk s v₁, r.IsPath → (∀ g ∈ r.edges, g ∈ T') →
        r = q₁.append (.cons f h .nil)) ∧
      (∀ r : G.Walk s v₁, r.IsPath → (∀ g ∈ r.edges, g ∈ B) →
        r = q₁.append (.cons f h .nil)) ∧
      (∀ pT : G.Walk s t, IsDirectedTreePath o T pT →
        (e ∉ pT.edges →
          IsDirectedTreePath o T' pT ∧
          ∀ r : G.Walk s t, r.IsPath → (∀ g ∈ r.edges, g ∈ T') → r = pT) ∧
        (e ∈ pT.edges →
          ∀ r : G.Walk s t, r.IsPath → (∀ g ∈ r.edges, g ∈ T') →
            ∃ p₂' : G.Walk v₁ t,
              IsDirectedTreePath o T' p₂' ∧
              r = (q₁.append (.cons f h .nil)).append p₂')) ∧
      (T ∩ B).ncard ≤ (T' ∩ B).ncard ∧
      (symmDiff T T').ncard = 2 ∧
      T' ⊆ T ∪ B) := by
  obtain ⟨e, heT, hT', heq₁, hdir, huniq_T', huniq_B, hpT_cases, hcard, hsymm, hsub⟩ :=
    one_step_embracing_exchange_path_eq_isBase o hB.isEmbracingSpanningForest hq h hq_eq
      hT.isEmbracingSpanningForest hq₁T hfT
  exact ⟨e, heT, hT'.isEmbracingSpanningTree hB.connected, heq₁, hdir, huniq_T', huniq_B,
    hpT_cases, hcard, hsymm, hsub⟩

end OneStepPathEq

/-! ### 2. Graphic Signed-Matroid Bridge and Monotone Embracing Sequences -/

section GraphicSignedBridge

variable {α β : Type*} {G : Graph α β}

/-- Directed-path characterization of `e`-embracing bases in `o.graphicSignedMatroid hE`:
`IsEmbracing (o.graphicSignedMatroid hE) e B` holds if and only if `B` is a basis of
`G.cycleMatroid`, `e ∈ E(G) \ B`, and `G` admits a directed path from `(o.tail ⟨e, he.1⟩).1` to
`(o.head ⟨e, he.1⟩).1` inside `B` following `o`. -/
theorem graphicSignedMatroid_isEmbracing_iff
    (o : G.Orientation) (hE : E(G).Finite) {e : β} {B : Set β} :
    IsEmbracing (o.graphicSignedMatroid hE) e B ↔
      G.cycleMatroid.IsBase B ∧
        ∃ (he : e ∈ E(G) \ B),
          ∃ p : G.Walk (o.tail ⟨e, he.1⟩).1 (o.head ⟨e, he.1⟩).1,
            p.IsPath ∧ (∀ g ∈ p.edges, g ∈ B) ∧ p.FollowsOrientation o :=
  isEmbracing_iff_neg_eq_singleton.trans
    (o.graphicSignedMatroid_anchoredFundCircuit_neg_eq_singleton_iff hE)

/-- Every basis `B` of `G.cycleMatroid` is `e`-embracing in `o.graphicSignedMatroid hE` for any
self-loop `e` of `G`. -/
theorem graphicSignedMatroid_isEmbracing_of_isLoopAt
    (o : G.Orientation) (hE : E(G).Finite) {e : β} {u : α} (hl : G.IsLoopAt e u)
    {B : Set β} (hB : G.cycleMatroid.IsBase B) :
    IsEmbracing (o.graphicSignedMatroid hE) e B :=
  isEmbracing_iff_neg_eq_singleton.mpr
    (o.graphicSignedMatroid_anchoredFundCircuit_neg_of_isLoopAt hE hl hB)

/-- A basis `B` is `e`-embracing in the graphic signed-circuit oriented matroid
`o.graphicSignedMatroid hE` (for `he : e ∈ E(G)`) if and only if `e ∉ B` and `B` is an
`st`-embracing spanning forest from `s = (o.tail ⟨e, he⟩).1` to `t = (o.head ⟨e, he⟩).1`. -/
theorem graphicSignedMatroid_isEmbracing_iff_isEmbracingSpanningForest
    (o : G.Orientation) (hE : E(G).Finite) {e : β} (he : e ∈ E(G)) {B : Set β} :
    IsEmbracing (o.graphicSignedMatroid hE) e B ↔
      e ∉ B ∧ IsEmbracingSpanningForest o (o.tail ⟨e, he⟩).1 (o.head ⟨e, he⟩).1 B := by
  rw [graphicSignedMatroid_isEmbracing_iff o hE, isEmbracingSpanningForest_iff]
  constructor
  · rintro ⟨hB, heB, p, hp_path, hp_edges, hp_fo⟩
    exact ⟨heB.2, hB, (o.tail ⟨e, he⟩).2, (o.head ⟨e, he⟩).2, p,
      (isDirectedTreePath_iff o B p).mpr ⟨hp_path, hp_edges, hp_fo⟩⟩
  · rintro ⟨heB, hB, _, _, p, hp⟩
    rw [isDirectedTreePath_iff] at hp
    exact ⟨hB, ⟨he, heB⟩, p, hp⟩

/-- On a connected multigraph `G`, a set `B` is `e`-embracing in `o.graphicSignedMatroid hE`
(for `he : e ∈ E(G)`) if and only if `e ∉ B` and `B` is an `st`-embracing spanning tree from
`s = (o.tail ⟨e, he⟩).1` to `t = (o.head ⟨e, he⟩).1`. -/
theorem graphicSignedMatroid_isEmbracing_iff_isEmbracingSpanningTree
    (o : G.Orientation) (hE : E(G).Finite) (hG : G.Connected) {e : β} (he : e ∈ E(G))
    {B : Set β} :
    IsEmbracing (o.graphicSignedMatroid hE) e B ↔
      e ∉ B ∧ IsEmbracingSpanningTree o (o.tail ⟨e, he⟩).1 (o.head ⟨e, he⟩).1 B := by
  rw [graphicSignedMatroid_isEmbracing_iff_isEmbracingSpanningForest o hE he]
  exact and_congr_right fun _ ↦
    ⟨fun hF ↦ hF.isEmbracingSpanningTree hG, fun hT ↦ hT.isEmbracingSpanningForest⟩

/-- **Monotone embracing exchange sequences in graphic oriented matroids**: for any multigraph `G`
with finite edge set `hE : E(G).Finite`, orientation `o : G.Orientation`, element `e : β`, and
`e`-embracing bases `A, B` of `o.graphicSignedMatroid hE`, there exist
`q ≤ (o.graphicSignedMatroid hE).toMatroid.rank` and `T : Fin (q + 1) → Set β` such that
`IsMonotoneEmbracingSeq (o.graphicSignedMatroid hE) e A B T` and `T i ⊆ A ∪ B` for all `i`. -/
theorem graphicSignedMatroid_exists_monotone_embracing_seq
    (o : G.Orientation) (hE : E(G).Finite) {e : β} {A B : Set β}
    (hA : IsEmbracing (o.graphicSignedMatroid hE) e A)
    (hB : IsEmbracing (o.graphicSignedMatroid hE) e B) :
    ∃ (q : ℕ) (T : Fin (q + 1) → Set β),
      q ≤ (o.graphicSignedMatroid hE).toMatroid.rank ∧
      IsMonotoneEmbracingSeq (o.graphicSignedMatroid hE) e A B T ∧
      ∀ i : Fin (q + 1), T i ⊆ A ∪ B := by
  have he : e ∈ E(G) := hA.mem_ground_sdiff.1
  obtain ⟨heA, hAF⟩ :=
    (graphicSignedMatroid_isEmbracing_iff_isEmbracingSpanningForest o hE he).mp hA
  obtain ⟨heB, hBF⟩ :=
    (graphicSignedMatroid_isEmbracing_iff_isEmbracingSpanningForest o hE he).mp hB
  have : Finite E(G) := hE.to_subtype
  obtain ⟨q, T, hq, hT0, hTlast, hTF, hTsub, hTsymm, hTcard⟩ :=
    exists_monotone_embracing_exchange_seq_isBase o hAF hBF
  have heTi : ∀ i : Fin (q + 1), e ∉ T i := fun i hmem ↦ (hTsub i hmem).elim heA heB
  refine ⟨q, T, ?_, ?_, hTsub⟩
  · rwa [o.graphicSignedMatroid_toMatroid_eq hE]
  · rw [isMonotoneEmbracingSeq_def, isEmbracingExchangeSeq_def]
    exact ⟨⟨hT0, hTlast,
      fun i ↦ (graphicSignedMatroid_isEmbracing_iff_isEmbracingSpanningForest o hE he).mpr
        ⟨heTi i, hTF i⟩,
      hTsymm⟩, hTcard⟩

/-- The `e`-embracing exchange distance between any two `e`-embracing bases of a graphic
signed-circuit oriented matroid `o.graphicSignedMatroid hE` is at most its rank. -/
theorem graphicSignedMatroid_embracingExchangeDist_le_rank
    (o : G.Orientation) (hE : E(G).Finite) {e : β} {A B : Set β}
    (hA : IsEmbracing (o.graphicSignedMatroid hE) e A)
    (hB : IsEmbracing (o.graphicSignedMatroid hE) e B) :
    embracingExchangeDist (o.graphicSignedMatroid hE) e A B ≤
      (o.graphicSignedMatroid hE).toMatroid.rank := by
  obtain ⟨q, T, hq, hT, _⟩ := graphicSignedMatroid_exists_monotone_embracing_seq o hE hA hB
  exact (embracingExchangeDist_le_of_isEmbracingExchangeSeq
    (isMonotoneEmbracingSeq_iff.mp hT).1).trans (Nat.cast_le.mpr hq)

/-- Every graphic signed-circuit oriented matroid `o.graphicSignedMatroid hE` satisfies the
Embracing Exchange Conjecture at every rank `r : ℕ`. -/
theorem graphicSignedMatroid_embracingExchangeConjectureFor
    (o : G.Orientation) (hE : E(G).Finite) (r : ℕ) :
    EmbracingExchangeConjectureFor (o.graphicSignedMatroid hE) r := by
  rw [embracingExchangeConjectureFor_iff]
  intro hr e A B hA hB
  simpa only [hr] using graphicSignedMatroid_embracingExchangeDist_le_rank o hE hA hB

end GraphicSignedBridge

/-! ### 3. Disjoint-Trees Lower Bound and Strict Monotonicity -/

section DisjointStrictMonotone

variable {α β : Type*} {G : Graph α β}

private lemma ncard_sdiff_le_of_isBase_seq {N : Matroid β} {A B : Set β} (hAfin : A.Finite)
    {q : ℕ} {T : Fin (q + 1) → Set β} (h0 : T 0 = A) (hlast : T (Fin.last q) = B)
    (hBase : ∀ i : Fin (q + 1), N.IsBase (T i))
    (hDiff : ∀ i : Fin q, (symmDiff (T i.castSucc) (T i.succ)).ncard = 2) :
    (A \ B).ncard ≤ q := by
  have hstep : ∀ k : ℕ, (hk : k ≤ q) → (A \ T ⟨k, Nat.lt_succ_of_le hk⟩).ncard ≤ k := by
    intro k hk
    induction k with
    | zero =>
      rw [show T ⟨0, Nat.lt_succ_of_le hk⟩ = A from h0, sdiff_self, ncard_empty]
    | succ m ih =>
      have hm : m ≤ q := Nat.le_of_lt hk
      obtain ⟨x, _, y, _, h_eq⟩ := (symmDiff_ncard_eq_two_iff_exists_exchange
        (hBase ⟨m, Nat.lt_succ_of_le hm⟩) (hBase ⟨m + 1, Nat.lt_succ_of_le hk⟩)).mp
        (by simpa using hDiff ⟨m, hk⟩)
      have hsub : A \ T ⟨m + 1, Nat.lt_succ_of_le hk⟩ ⊆
          insert x (A \ T ⟨m, Nat.lt_succ_of_le hm⟩) := by
        intro z hz
        by_cases hzx : z = x
        · exact hzx ▸ mem_insert _ _
        · refine mem_insert_of_mem _ ⟨hz.1, fun hzm ↦ hz.2 ?_⟩
          rw [h_eq]
          exact mem_insert_of_mem _ ⟨hzm, hzx⟩
      have h_ih := ih hm
      exact (ncard_le_ncard hsub (hAfin.sdiff.insert x)).trans
        ((ncard_insert_le _ _).trans (by omega))
  have hq_last : T ⟨q, Nat.lt_succ_of_le le_rfl⟩ = B := hlast
  simpa [hq_last] using hstep q le_rfl

private lemma ncard_inter_eq_of_disjoint_seq {N : Matroid β} {A B : Set β}
    (hAfin : A.Finite) (hdisj : Disjoint A B)
    {r : ℕ} (hBrank : B.ncard = r) {T : Fin (r + 1) → Set β}
    (h0 : T 0 = A) (hlast : T (Fin.last r) = B)
    (hBase : ∀ i : Fin (r + 1), N.IsBase (T i))
    (hDiff : ∀ i : Fin r, (symmDiff (T i.castSucc) (T i.succ)).ncard = 2) :
    ∀ k : ℕ, (hk : k ≤ r) → (T ⟨k, Nat.lt_succ_of_le hk⟩ ∩ B).ncard = k := by
  have hTfin : ∀ i : Fin (r + 1), (T i).Finite := fun i ↦ by
    have henc : (T i).encard = A.encard :=
      (hBase i).encard_eq_encard_of_isBase (h0 ▸ hBase 0)
    exact finite_of_encard_eq_coe (henc.trans hAfin.encard_eq_coe)
  have hstep : ∀ j : Fin r, (T j.succ ∩ B).ncard ≤ (T j.castSucc ∩ B).ncard + 1 := by
    intro j
    obtain ⟨x, _, y, _, h_eq⟩ := (symmDiff_ncard_eq_two_iff_exists_exchange
      (hBase j.castSucc) (hBase j.succ)).mp (hDiff j)
    have hsub : T j.succ ∩ B ⊆ insert y (T j.castSucc ∩ B) := by
      intro z hz
      rw [h_eq] at hz
      rcases hz.1 with rfl | ⟨hzT, _⟩
      · exact mem_insert _ _
      · exact mem_insert_of_mem _ ⟨hzT, hz.2⟩
    exact (ncard_le_ncard hsub ((hTfin j.castSucc).inter_of_left B |>.insert y)).trans
      (ncard_insert_le _ _)
  have h_lower : ∀ k : ℕ, (hk : k ≤ r) →
      (T ⟨k, Nat.lt_succ_of_le hk⟩ ∩ B).ncard ≤ k := by
    intro k hk
    induction k with
    | zero => rw [show T ⟨0, Nat.lt_succ_of_le hk⟩ = A from h0, hdisj.inter_eq, ncard_empty]
    | succ m ih =>
      have hm : m ≤ r := Nat.le_of_lt hk
      have h_ih := ih hm
      have h_st := hstep ⟨m, hk⟩
      change (T ⟨m + 1, Nat.lt_succ_of_le hk⟩ ∩ B).ncard ≤
        (T ⟨m, Nat.lt_succ_of_le hm⟩ ∩ B).ncard + 1 at h_st
      omega
  have h_upper : ∀ k : ℕ, (hk : k ≤ r) →
      r ≤ (T ⟨k, Nat.lt_succ_of_le hk⟩ ∩ B).ncard + (r - k) := by
    intro k hk
    have h_rec : ∀ d : ℕ, (hd : k + d ≤ r) →
        (T ⟨k + d, Nat.lt_succ_of_le hd⟩ ∩ B).ncard ≤
          (T ⟨k, Nat.lt_succ_of_le hk⟩ ∩ B).ncard + d := by
      intro d hd
      induction d with
      | zero => simp
      | succ d ih =>
        have hd' : k + d ≤ r := by omega
        have h_st := hstep ⟨k + d, hd⟩
        have h_ih := ih hd'
        have heq1 : (⟨k + (d + 1), Nat.lt_succ_of_le hd⟩ : Fin (r + 1)) =
            (⟨k + d, hd⟩ : Fin r).succ := Fin.ext (by simp; omega)
        have heq2 : (⟨k + d, Nat.lt_succ_of_le hd'⟩ : Fin (r + 1)) =
            (⟨k + d, hd⟩ : Fin r).castSucc := rfl
        rw [heq1]; rw [heq2] at h_ih; omega
    have h_full := h_rec (r - k) (by omega)
    have h_last : (⟨k + (r - k), Nat.lt_succ_of_le (by omega)⟩ : Fin (r + 1)) = Fin.last r :=
      Fin.ext (by simp; omega)
    rw [h_last, hlast, inter_self, hBrank] at h_full; exact h_full
  intro k hk; have h1 := h_lower k hk; have h2 := h_upper k hk; omega

private lemma isEmbracingSpanningTree_ncard_eq {o : G.Orientation} [Finite V(G)]
    {s t : α} {T : Set β} (hT : IsEmbracingSpanningTree o s t T) :
    T.ncard = V(G).ncard - 1 := by
  have hVfin : Finite V(G.restrict T) := by rw [vertexSet_restrict]; infer_instance
  have hcard := hT.isSpanningTree.isTree.ncard_vertexSet_eq_ncard_edgeSet_add_one
  rw [vertexSet_restrict, edgeSet_restrict, inter_eq_right.mpr hT.subset_edgeSet] at hcard; omega

/-- **Disjoint-trees lower bound and strict monotonicity**: for disjoint `st`-embracing spanning
trees `A` and `B` of a finite connected directed multigraph `(G, o)`, every `st`-embracing
spanning-tree exchange sequence from `A` to `B` has length at least `V(G).ncard - 1`, and there
exists an `st`-embracing spanning-tree exchange sequence of exact length `V(G).ncard - 1` inside
`A ∪ B` that is strictly monotone (`|T i.succ ∩ B| = |T i.castSucc ∩ B| + 1` and
`V(G).ncard - 1 = |A \ B|`). -/
theorem exists_strictlyMonotone_embracing_spanningTree_seq_of_disjoint
    (o : G.Orientation) [Finite V(G)] [Finite E(G)] {s t : α} {A B : Set β}
    (hA : IsEmbracingSpanningTree o s t A) (hB : IsEmbracingSpanningTree o s t B)
    (hdisj : Disjoint A B) :
    (∀ (q : ℕ) (T : Fin (q + 1) → Set β),
      T 0 = A → T (Fin.last q) = B →
      (∀ i : Fin (q + 1), IsEmbracingSpanningTree o s t (T i)) →
      (∀ i : Fin q, (symmDiff (T i.castSucc) (T i.succ)).ncard = 2) →
      V(G).ncard - 1 ≤ q) ∧
    ∃ T : Fin ((V(G).ncard - 1) + 1) → Set β,
      T 0 = A ∧ T (Fin.last (V(G).ncard - 1)) = B ∧
      (∀ i : Fin ((V(G).ncard - 1) + 1), IsEmbracingSpanningTree o s t (T i)) ∧
      (∀ i : Fin ((V(G).ncard - 1) + 1), T i ⊆ A ∪ B) ∧
      (∀ i : Fin (V(G).ncard - 1), (symmDiff (T i.castSucc) (T i.succ)).ncard = 2) ∧
      (∀ i : Fin (V(G).ncard - 1), (T i.succ ∩ B).ncard = (T i.castSucc ∩ B).ncard + 1) ∧
      V(G).ncard - 1 = (A \ B).ncard := by
  have hAfin : A.Finite := (Set.toFinite E(G)).subset hA.subset_edgeSet
  have hA_card : A.ncard = V(G).ncard - 1 := isEmbracingSpanningTree_ncard_eq hA
  have hB_card : B.ncard = V(G).ncard - 1 := isEmbracingSpanningTree_ncard_eq hB
  have hsdiff_eq : (A \ B).ncard = V(G).ncard - 1 := by rw [hdisj.sdiff_eq_left, hA_card]
  have hlower : ∀ (q : ℕ) (T : Fin (q + 1) → Set β),
      T 0 = A → T (Fin.last q) = B →
      (∀ i : Fin (q + 1), IsEmbracingSpanningTree o s t (T i)) →
      (∀ i : Fin q, (symmDiff (T i.castSucc) (T i.succ)).ncard = 2) →
      V(G).ncard - 1 ≤ q := fun q T h0 hlast hST hDiff ↦
    hsdiff_eq ▸ ncard_sdiff_le_of_isBase_seq hAfin h0 hlast (fun i ↦ (hST i).isBase) hDiff
  refine ⟨hlower, ?_⟩
  obtain ⟨q, T, hq_le, hT0, hTlast, hTST, hTsub, hTsymm, _⟩ :=
    exists_monotone_embracing_exchange_seq o hA hB
  have hq_eq : q = V(G).ncard - 1 := le_antisymm hq_le (hlower q T hT0 hTlast hTST hTsymm)
  subst q
  have hstep_eq := ncard_inter_eq_of_disjoint_seq hAfin hdisj hB_card hT0 hTlast
    (fun i ↦ (hTST i).isBase) hTsymm
  refine ⟨T, hT0, hTlast, hTST, hTsub, hTsymm, fun i ↦ ?_, hsdiff_eq.symm⟩
  have h1 := hstep_eq i.val (Nat.le_of_lt i.isLt)
  have h2 := hstep_eq (i.val + 1) i.isLt
  change (T ⟨i.val + 1, Nat.lt_succ_of_le i.isLt⟩ ∩ B).ncard =
    (T ⟨i.val, Nat.lt_succ_of_le (Nat.le_of_lt i.isLt)⟩ ∩ B).ncard + 1
  rw [h1, h2]

/-- Oriented-matroid strict monotonicity for disjoint `e`-embracing bases: if `A` and `B` are
disjoint `e`-embracing bases of `o.graphicSignedMatroid hE`, then the `e`-embracing exchange
distance between `A` and `B` equals `(o.graphicSignedMatroid hE).toMatroid.rank`, and there exists
a strictly monotone `e`-embracing exchange sequence of length `rank` transforming `A` into `B`. -/
theorem graphicSignedMatroid_strictlyMonotone_of_disjoint
    (o : G.Orientation) (hE : E(G).Finite) {e : β} {A B : Set β}
    (hA : IsEmbracing (o.graphicSignedMatroid hE) e A)
    (hB : IsEmbracing (o.graphicSignedMatroid hE) e B) (hdisj : Disjoint A B) :
    embracingExchangeDist (o.graphicSignedMatroid hE) e A B =
        (o.graphicSignedMatroid hE).toMatroid.rank ∧
      ∃ T : Fin ((o.graphicSignedMatroid hE).toMatroid.rank + 1) → Set β,
        IsStrictlyMonotoneEmbracingSeq (o.graphicSignedMatroid hE) e A B T := by
  have hle := graphicSignedMatroid_embracingExchangeDist_le_rank o hE hA hB
  have hge := embracingExchangeDist_ge_rank_of_disjoint (o.graphicSignedMatroid hE) e hdisj
  exact ⟨le_antisymm hle hge,
    exists_strictlyMonotone_of_embracingExchangeDist_le hdisj hle⟩

end DisjointStrictMonotone

end Papers.arxiv_2511_14526
