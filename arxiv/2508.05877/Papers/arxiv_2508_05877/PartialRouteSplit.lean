module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robin Legault, Panca Jodiawan,
   Jean-François Côté, Leandro C. Coelho, "Superadditivity-based valid inequalities and
   asymptotic bounds for the vehicle routing problem with stochastic demands", arXiv:2508.05877
   (v2), https://arxiv.org/abs/2508.05877. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import Papers.arxiv_2508_05877.DLShaped
public import Papers.arxiv_2508_05877.Defs
public import Papers.arxiv_2508_05877.FirstStageMIP
public import Papers.arxiv_2508_05877.ORRecourse

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Relation Between E-Cuts and Partial Route-Split Inequalities

This module formalizes Section 5.2 of Legault et al. (`arXiv:2508.05877`
v2): partial routes, adherence, partial route activation functions, partial route-split
inequalities (Eq. (5.2)), Theorem 5, and Remark 4.

## Main declarations

- **Partial routes & adherence**: `Papers.arxiv_2508_05877.PartialRoute`,
  `Papers.arxiv_2508_05877.PartialRoute.nodes`,
  `Papers.arxiv_2508_05877.PartialRoute.isFullyStructured`,
  `Papers.arxiv_2508_05877.PartialRoute.edgeSet`,
  `Papers.arxiv_2508_05877.PartialRoute.adheresOriented`,
  `Papers.arxiv_2508_05877.PartialRoute.adheres`,
  `Papers.arxiv_2508_05877.PartialRoute.NoBoundaryAdjacentUnstructured`.
- **Activation & PRS cuts**: `Papers.arxiv_2508_05877.IsPartialRouteActivation`,
  `Papers.arxiv_2508_05877.partialRouteActivation`,
  `Papers.arxiv_2508_05877.partialRouteActivation_isPartialRouteActivation`,
  `Papers.arxiv_2508_05877.SatisfiesPartialRouteSplit`.
- **Theorem 5**:
  `Papers.arxiv_2508_05877.partialRoute_adheres_of_edgeSet`,
  `Papers.arxiv_2508_05877.isValidECutSpec_partialRoute`,
  `Papers.arxiv_2508_05877.incrementalTheta_satisfiesECut_partialRoute`,
  `Papers.arxiv_2508_05877.ecut_prs_dominates`,
  `Papers.arxiv_2508_05877.ecut_prs_theta_dominates`,
  `Papers.arxiv_2508_05877.ecut_prs_strict_witness`,
  `Papers.arxiv_2508_05877.partialRoute_adheres_of_edgeSet_counterexample`,
  `Papers.arxiv_2508_05877.thm_ecut_prs_validity_counterexample`.
- **Remark 4**:
  `Papers.arxiv_2508_05877.remark5Qfn`,
  `Papers.arxiv_2508_05877.remark5_pCut_active`,
  `Papers.arxiv_2508_05877.remark5_individual_cuts_overestimate`,
  `Papers.arxiv_2508_05877.remark5_aggregated_ecuts_tight`.

## Source correspondence

- `main_v2.tex`, Section 5.2 (lines 720--753): Eq. (5.2), Theorem 5 (Eq. (5.3)),
  and Remark 4.

## Formalization notes

In `main_v2.tex` (Theorem 5, lines 732--748), the
proof of E-cut validity asserts that every Hamiltonian path `p` on `(N(h), E_S^h)` traverses each
unstructured component `U_j` (`|U_j| ≥ 2`) as a contiguous block. When `h` has `b ≥ 3` components
and an unstructured component lies at an endpoint (`U_1` or `U_{b-1}` for `b = 3`) or adjacent to
an endpoint singleton (`U_2` or `U_{b-2}` for `b ≥ 4`), a path in `(N(h), E_S^h)` can split that
unstructured component by visiting the boundary singleton in between (for example `p = [0, 2, 1]`
for `comps = [{0, 1}, {2}]`). Moreover, `thm_ecut_prs_validity_counterexample` exhibits a 3-customer
OR-recourse instance satisfying all standing assumptions where `IsValidECutSpec` fails for
`P_h = 21`. Adding the sharp condition `PartialRoute.NoBoundaryAdjacentUnstructured` (satisfied
whenever `h.comps.length = 1` or `h.isFullyStructured`) repairs `partialRoute_adheres_of_edgeSet`
and `isValidECutSpec_partialRoute`. The dominance inequality `ecut_prs_dominates`, its strict
witness `ecut_prs_strict_witness`, and Remark 4 hold unconditionally for all `PartialRoute`.
-/

public section

namespace Papers.arxiv_2508_05877

/-! ### 1. Partial routes, customer node set, and edge set -/

section PartialRoutes

variable {ι : Type*}

/-- A partial route `h = (U_0, U_1, ..., U_b)` (`b ≥ 2`, `U_0 = U_b = {depot}`) represented by its
ordered sequence `comps = (U_1, ..., U_{b-1})` of nonempty, pairwise disjoint customer subsets such
that no two consecutive components both have cardinality at least `2`. -/
@[ext]
structure PartialRoute (ι : Type*) where
  /-- Ordered customer components `(U_1, ..., U_{b-1})`. -/
  comps : List (Finset ι)
  /-- At least one customer component is present (`b ≥ 2`). -/
  comps_ne_nil : comps ≠ []
  /-- Every component `U_j` is nonempty. -/
  nonempty_of_mem : ∀ U ∈ comps, U.Nonempty
  /-- Distinct components are pairwise disjoint. -/
  pairwise_disjoint : comps.Pairwise Disjoint
  /-- At least one of any two consecutive components is a singleton. -/
  consec_unstructured :
    ∀ j : ℕ, (hj : j + 1 < comps.length) →
      2 ≤ (comps[j]'(by omega)).card → comps[j + 1].card = 1

lemma PartialRoute.comps_length_pos (h : PartialRoute ι) : 0 < h.comps.length :=
  List.length_pos_iff.mpr h.comps_ne_nil

lemma PartialRoute.card_pos_getElem (h : PartialRoute ι) {j : ℕ} (hj : j < h.comps.length) :
    0 < h.comps[j].card := Finset.card_pos.mpr (h.nonempty_of_mem _ (List.getElem_mem hj))

lemma PartialRoute.prev_card_eq_one_of_two_le (h : PartialRoute ι) {j : ℕ}
    (hj : j + 1 < h.comps.length) (hcard : 2 ≤ h.comps[j + 1].card) :
    (h.comps[j]'(by omega)).card = 1 := by
  have hpos := h.card_pos_getElem (j := j) (by omega)
  by_contra hne1; have h1 := h.consec_unstructured j hj (by omega); omega

lemma PartialRoute.disjoint_getElem (h : PartialRoute ι) {j₁ j₂ : ℕ}
    (hj₁ : j₁ < h.comps.length) (hj₂ : j₂ < h.comps.length) (hne : j₁ ≠ j₂) :
    Disjoint h.comps[j₁] h.comps[j₂] := by
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · exact (List.pairwise_iff_getElem.mp h.pairwise_disjoint) j₁ j₂ hj₁ hj₂ hlt
  · exact ((List.pairwise_iff_getElem.mp h.pairwise_disjoint) j₂ j₁ hj₂ hj₁ hlt).symm

private lemma mem_foldr_union {L : List (Finset ι)} {i : ι} [DecidableEq ι] :
    i ∈ L.foldr (· ∪ ·) ∅ ↔ ∃ U ∈ L, i ∈ U := by
  induction L with | nil => simp | cons U rest ih =>
    simp only [List.foldr_cons, Finset.mem_union, List.mem_cons, exists_eq_or_imp, ih]

/-- Customer set covered by partial route `h` ($N(h) := \bigcup_{j=1}^{b-1} U_j$). -/
@[expose]
noncomputable def PartialRoute.nodes (h : PartialRoute ι) : Finset ι :=
  let _ : DecidableEq ι := Classical.decEq ι; h.comps.foldr (· ∪ ·) ∅

lemma PartialRoute.nodes_def (h : PartialRoute ι) :
    h.nodes = let _ : DecidableEq ι := Classical.decEq ι; h.comps.foldr (· ∪ ·) ∅ := rfl

@[simp, grind =]
lemma PartialRoute.mem_nodes_iff {h : PartialRoute ι} {i : ι} :
    i ∈ h.nodes ↔ ∃ U ∈ h.comps, i ∈ U := by
  classical
  exact mem_foldr_union

lemma PartialRoute.nodes_nonempty (h : PartialRoute ι) : h.nodes.Nonempty := by
  obtain ⟨U, hU⟩ := List.exists_mem_of_ne_nil h.comps h.comps_ne_nil
  obtain ⟨i, hi⟩ := h.nonempty_of_mem U hU; exact ⟨i, mem_nodes_iff.mpr ⟨U, hU, hi⟩⟩

lemma PartialRoute.subset_nodes_of_mem {h : PartialRoute ι} {U : Finset ι} (hU : U ∈ h.comps) :
    U ⊆ h.nodes := fun _ hi ↦ mem_nodes_iff.mpr ⟨U, hU, hi⟩

lemma PartialRoute.mem_nodes_of_getElem {h : PartialRoute ι} {j : ℕ} (hj : j < h.comps.length)
    {i : ι} (hi : i ∈ h.comps[j]) : i ∈ h.nodes :=
  mem_nodes_iff.mpr ⟨h.comps[j], List.getElem_mem hj, hi⟩

lemma PartialRoute.exists_unique_comp_of_mem_nodes (h : PartialRoute ι) {i : ι}
    (hi : i ∈ h.nodes) : ∃! j : Fin h.comps.length, i ∈ h.comps[j.1] := by
  rcases mem_nodes_iff.mp hi with ⟨U, hU, hiU⟩
  rcases List.mem_iff_getElem.mp hU with ⟨j, hj, rfl⟩
  refine ⟨⟨j, hj⟩, hiU, fun k hk ↦ ?_⟩; ext; by_contra hne
  exact Finset.disjoint_left.mp (h.disjoint_getElem k.isLt hj hne) hk hiU

/-- A partial route is fully structured if every component `U ∈ h.comps` is a singleton. -/
@[expose]
def PartialRoute.isFullyStructured (h : PartialRoute ι) : Prop :=
  ∀ U ∈ h.comps, U.card = 1

lemma PartialRoute.isFullyStructured_def (h : PartialRoute ι) :
    h.isFullyStructured ↔ ∀ U ∈ h.comps, U.card = 1 := by rfl

private noncomputable def consecEdgeUnion : List (Finset ι) → Finset (Sym2 (Option ι))
  | [] => ∅
  | [U] => edgeSetOf U
  | U :: V :: rest =>
    let _ : DecidableEq ι := Classical.decEq ι
    edgeSetOf U ∪ (U ×ˢ V).image (fun p ↦ s(some p.1, some p.2)) ∪ consecEdgeUnion (V :: rest)

private lemma mem_consecEdgeUnion_iff (L : List (Finset ι)) (e : Sym2 (Option ι)) :
    e ∈ consecEdgeUnion L ↔ (∃ U ∈ L, e ∈ edgeSetOf U) ∨
      (∃ (j : ℕ) (hj : j + 1 < L.length),
        ∃ u ∈ L[j]'(by omega), ∃ v ∈ L[j + 1], e = s(some u, some v)) := by
  classical
  induction L with
  | nil => simp [consecEdgeUnion]
  | cons U tail ih => cases tail with
    | nil =>
      simp only [consecEdgeUnion, List.mem_singleton, exists_eq_left, List.length_singleton]
      exact ⟨Or.inl, fun h ↦ h.elim id fun ⟨_, hj, _⟩ ↦ by omega⟩
    | cons V rest =>
      rw [consecEdgeUnion, Finset.mem_union, Finset.mem_union, Finset.mem_image, ih]
      refine ⟨?_, ?_⟩
      · rintro ((he | ⟨⟨u, v⟩, huv, rfl⟩) | (⟨W, hW, he⟩ | ⟨j, hj, u, hu, v, hv, rfl⟩))
        · exact Or.inl ⟨U, List.mem_cons_self, he⟩
        · rw [Finset.mem_product] at huv; exact Or.inr ⟨0, by simp, u, huv.1, v, huv.2, rfl⟩
        · exact Or.inl ⟨W, List.mem_cons_of_mem _ hW, he⟩
        · exact Or.inr ⟨j + 1, by simp at hj ⊢; omega, u, hu, v, hv, rfl⟩
      · rintro (⟨W, hW, he⟩ | ⟨j, hj, u, hu, v, hv, rfl⟩)
        · rcases List.mem_cons.mp hW with rfl | hW' <;>
            [exact Or.inl (Or.inl he); exact Or.inr (Or.inl ⟨W, hW', he⟩)]
        · cases j with
          | zero => exact Or.inl (Or.inr ⟨(u, v), Finset.mem_product.mpr ⟨hu, hv⟩, rfl⟩)
          | succ k => exact Or.inr (Or.inr ⟨k, by simp at hj ⊢; omega, u, hu, v, hv, rfl⟩)

/-- Undirected customer edge set $E_S^h := \bigcup_j E(U_j) \cup \bigcup_j \delta(U_j, U_{j+1})$
associated with partial route `h`. -/
noncomputable def PartialRoute.edgeSet (h : PartialRoute ι) : Finset (Sym2 (Option ι)) :=
  consecEdgeUnion h.comps

lemma PartialRoute.mem_edgeSet_iff {h : PartialRoute ι} {e : Sym2 (Option ι)} :
    e ∈ h.edgeSet ↔ (∃ U ∈ h.comps, e ∈ edgeSetOf U) ∨
      (∃ (j : ℕ) (hj : j + 1 < h.comps.length),
        ∃ u ∈ h.comps[j]'(by omega), ∃ v ∈ h.comps[j + 1], e = s(some u, some v)) :=
  mem_consecEdgeUnion_iff h.comps e

lemma PartialRoute.edgeSet_subset_edgeSetOf (h : PartialRoute ι) :
    h.edgeSet ⊆ edgeSetOf h.nodes := fun e he ↦ by
  rcases mem_edgeSet_iff.mp he with ⟨U, hU, heU⟩ | ⟨j, hj, u, hu, v, hv, rfl⟩
  · exact edgeSetOf_mono (subset_nodes_of_mem hU) heU
  · have hne : u ≠ v := fun huv ↦
      Finset.disjoint_left.mp (h.disjoint_getElem (by omega) hj (by omega)) hu (huv ▸ hv)
    exact mem_edgeSetOf_iff.mpr ⟨u, h.mem_nodes_of_getElem (by omega) hu,
      v, h.mem_nodes_of_getElem hj hv, hne, rfl⟩

@[simp]
lemma PartialRoute.edgeSet_singleton (h : PartialRoute ι) {i : ι} (hc : h.comps = [{i}]) :
    h.edgeSet = ∅ := by
  classical
  ext e; simp only [Finset.notMem_empty, iff_false]; intro he
  rcases mem_edgeSet_iff.mp he with ⟨U, hU, heU⟩ | ⟨_, hj, _⟩
  · rw [hc, List.mem_singleton] at hU; subst hU
    rcases mem_edgeSetOf_iff.mp heU with ⟨a, ha, b, hb, hab, _⟩
    rw [Finset.mem_singleton] at ha hb; exact hab (ha.trans hb.symm)
  · rw [hc] at hj; simp at hj

end PartialRoutes

/-! ### 2. Adherence to a partial route and edge-set characterization -/

section Adherence

variable {ι : Type*}

/-- Path `p : List ι` adheres to partial route `h` in the forward orientation if `p` partitions into
contiguous `Nodup` segments matching `h.comps` in order. -/
@[expose]
def PartialRoute.adheresOriented (h : PartialRoute ι) (p : List ι) : Prop :=
  ∃ segs : List (List ι), segs.flatten = p ∧ segs.length = h.comps.length ∧
    ∀ (j : ℕ) (hjl : j < segs.length) (hjr : j < h.comps.length),
      pathNodes segs[j] = h.comps[j] ∧ segs[j].Nodup

lemma PartialRoute.adheresOriented_def (h : PartialRoute ι) (p : List ι) :
    h.adheresOriented p ↔
      ∃ segs : List (List ι), segs.flatten = p ∧ segs.length = h.comps.length ∧
        ∀ (j : ℕ) (hjl : j < segs.length) (hjr : j < h.comps.length),
          pathNodes segs[j] = h.comps[j] ∧ segs[j].Nodup := by rfl

/-- Path `p` adheres to partial route `h` ($p \in R_h$) if `p` or `p.reverse` adheres to `h` in
forward order. -/
@[expose]
def PartialRoute.adheres (h : PartialRoute ι) (p : List ι) : Prop :=
  h.adheresOriented p ∨ h.adheresOriented p.reverse

lemma PartialRoute.adheres_def (h : PartialRoute ι) (p : List ι) :
    h.adheres p ↔ h.adheresOriented p ∨ h.adheresOriented p.reverse := by rfl

lemma PartialRoute.adheres_reverse (h : PartialRoute ι) (p : List ι) :
    h.adheres p.reverse ↔ h.adheres p := by
  simp only [h.adheres_def, List.reverse_reverse, or_comm]

private lemma flatten_eq_implies_pathNodes_and_nodup {L : List (Finset ι)}
    (hdisj : L.Pairwise Disjoint) {segs : List (List ι)} (hlen : segs.length = L.length)
    (hseg : ∀ (j : ℕ) (hjl : j < segs.length) (hjr : j < L.length),
      pathNodes segs[j] = L[j] ∧ segs[j].Nodup) :
    (let _ : DecidableEq ι := Classical.decEq ι
     pathNodes segs.flatten = L.foldr (· ∪ ·) ∅) ∧ segs.flatten.Nodup := by
  classical
  induction L generalizing segs with
  | nil => have hs := List.length_eq_zero_iff.mp hlen; subst hs; simp
  | cons U Lrest ih =>
    cases segs with
    | nil => simp at hlen
    | cons s srest =>
      have hlen' : srest.length = Lrest.length := by simpa using hlen
      have hseg0 := hseg 0 (by simp) (by simp); simp only [List.getElem_cons_zero] at hseg0
      obtain ⟨hnodes_rest, hnodup_rest⟩ := ih hdisj.of_cons hlen'
        (fun j hjl hjr ↦ hseg (j + 1) (Nat.succ_lt_succ hjl) (Nat.succ_lt_succ hjr))
      have hdisj_s : Disjoint (pathNodes s) (pathNodes srest.flatten) := by
        rw [hnodes_rest, hseg0.1, Finset.disjoint_left]
        intro x hxU hxR; rcases mem_foldr_union.mp hxR with ⟨V, hV, hxV⟩
        exact Finset.disjoint_left.mp ((List.pairwise_cons.mp hdisj).1 V hV) hxU hxV
      refine ⟨?_, ?_⟩
      · simp only [List.flatten_cons, pathNodes_append, List.foldr_cons]
        rw [hseg0.1, hnodes_rest]
      · simp only [List.flatten_cons, List.nodup_append]
        exact ⟨hseg0.2, hnodup_rest, fun x hxs y hys hxy ↦ by
          subst hxy; exact Finset.disjoint_left.mp hdisj_s
            (mem_pathNodes_iff.mpr hxs) (mem_pathNodes_iff.mpr hys)⟩

lemma PartialRoute.pathNodes_eq_of_adheresOriented {h : PartialRoute ι} {p : List ι}
    (hp : h.adheresOriented p) : pathNodes p = h.nodes ∧ p.Nodup ∧ p ≠ [] := by
  rcases hp with ⟨segs, rfl, hlen, hseg⟩
  obtain ⟨hn, hnd⟩ := flatten_eq_implies_pathNodes_and_nodup h.pairwise_disjoint hlen hseg
  refine ⟨hn.trans (nodes_def h).symm, hnd, fun hnil ↦ ?_⟩
  obtain ⟨i, hi⟩ := h.nodes_nonempty
  have h1 : i ∈ pathNodes segs.flatten := (hn.trans (nodes_def h).symm).symm ▸ hi
  rw [hnil, pathNodes_nil] at h1; simp at h1

lemma PartialRoute.pathNodes_eq_of_adheres {h : PartialRoute ι} {p : List ι} (hp : h.adheres p) :
    pathNodes p = h.nodes ∧ p.Nodup ∧ p ≠ [] := by
  rcases hp with hfwd | hrev
  · exact pathNodes_eq_of_adheresOriented hfwd
  · obtain ⟨hn, hnd, hne⟩ := pathNodes_eq_of_adheresOriented hrev
    exact ⟨by simpa [pathNodes_reverse] using hn, List.nodup_reverse.mp hnd,
      List.reverse_ne_nil_iff.mp hne⟩

private lemma mem_pathEdges_append_elim {q₁ q₂ : List ι} (hq₁ : q₁ ≠ []) (hq₂ : q₂ ≠ [])
    {e : Sym2 (Option ι)} (he : e ∈ pathEdges (q₁ ++ q₂)) :
    e = s(some (q₁.getLast hq₁), some (q₂.head hq₂)) ∨ e ∈ pathEdges q₁ ∨ e ∈ pathEdges q₂ := by
  classical
  induction q₁ with | nil => exact absurd rfl hq₁ | cons x xs ih => cases q₂ with
    | nil => exact absurd rfl hq₂
    | cons y ys => cases xs with
      | nil =>
        change e ∈ pathEdges (x :: y :: ys) at he; rw [pathEdges_cons_cons, Finset.mem_insert] at he
        rcases he with rfl | he' <;> [exact Or.inl rfl; exact Or.inr (Or.inr he')]
      | cons z zs =>
        change e ∈ pathEdges (x :: z :: (zs ++ y :: ys)) at he
        rw [pathEdges_cons_cons, Finset.mem_insert] at he
        rcases he with rfl | he'
        · exact Or.inr (Or.inl (by rw [pathEdges_cons_cons]; exact Finset.mem_insert_self _ _))
        · rcases ih (List.cons_ne_nil z zs) he' with rfl | h1 | h2
          · exact Or.inl rfl
          · exact Or.inr (Or.inl (by rw [pathEdges_cons_cons]; exact Finset.mem_insert_of_mem h1))
          · exact Or.inr (Or.inr h2)

private lemma pathEdges_flatten_subset_consecEdgeUnion :
    ∀ (L : List (Finset ι)) (segs : List (List ι)),
      (∀ U ∈ L, U.Nonempty) → segs.length = L.length →
      (∀ (j : ℕ) (hjl : j < segs.length) (hjr : j < L.length),
        pathNodes segs[j] = L[j] ∧ segs[j].Nodup) →
      pathEdges segs.flatten ⊆ consecEdgeUnion L := by
  classical
  intro L; induction L with
  | nil => intro segs _ hlen _; have hs := List.length_eq_zero_iff.mp hlen; subst hs; simp
  | cons U tail ih =>
    intro segs hne hlen hseg; cases segs with | nil => simp at hlen | cons s srest =>
    have hlen' : srest.length = tail.length := by simpa using hlen
    have hs0 := hseg 0 (by simp) (by simp); simp only [List.getElem_cons_zero] at hs0
    have hne_s : s ≠ [] := fun hnil ↦ by
      obtain ⟨a, ha⟩ := hne U List.mem_cons_self
      have ha' : a ∈ pathNodes s := hs0.1.symm ▸ ha; rw [hnil, pathNodes_nil] at ha'; simp at ha'
    cases tail with
    | nil =>
      have hsrest := List.length_eq_zero_iff.mp hlen'; subst hsrest
      simpa [consecEdgeUnion, hs0.1] using pathEdges_subset_edgeSetOf hs0.2
    | cons V rest => cases srest with | nil => simp at hlen' | cons s₂ srest' =>
      have hseg_rest : ∀ (j : ℕ) (hjl : j < (s₂ :: srest').length) (hjr : j < (V :: rest).length),
          pathNodes (s₂ :: srest')[j] = (V :: rest)[j] ∧ (s₂ :: srest')[j].Nodup :=
        fun j hjl hjr ↦ hseg (j + 1) (Nat.succ_lt_succ hjl) (Nat.succ_lt_succ hjr)
      have hs₂0 := hseg_rest 0 (by simp) (by simp); simp only [List.getElem_cons_zero] at hs₂0
      have hne_s₂ : s₂ ≠ [] := fun hnil ↦ by
        obtain ⟨b, hb⟩ := hne V (List.mem_cons_of_mem _ List.mem_cons_self)
        have hb' : b ∈ pathNodes s₂ :=
          hs₂0.1.symm ▸ hb; rw [hnil, pathNodes_nil] at hb'; simp at hb'
      have hne_flat : (s₂ :: srest').flatten ≠ [] := by
        simp [List.append_ne_nil_of_left_ne_nil hne_s₂]
      have hih := ih (s₂ :: srest') (fun W hW ↦ hne W (List.mem_cons_of_mem _ hW)) hlen' hseg_rest
      intro e he; rw [List.flatten_cons] at he
      rw [consecEdgeUnion, Finset.mem_union, Finset.mem_union]
      rcases mem_pathEdges_append_elim hne_s hne_flat he with rfl | hs_edge | hrest_edge
      · left; right; rw [Finset.mem_image]
        have hhead : (s₂ :: srest').flatten.head hne_flat = s₂.head hne_s₂ := by
          cases s₂ with | nil => exact absurd rfl hne_s₂ | cons _ _ => rfl
        refine ⟨(s.getLast hne_s, (s₂ :: srest').flatten.head hne_flat), Finset.mem_product.mpr
          ⟨hs0.1 ▸ mem_pathNodes_iff.mpr (List.getLast_mem hne_s),
           by rw [hhead]; exact hs₂0.1 ▸ mem_pathNodes_iff.mpr (List.head_mem hne_s₂)⟩, rfl⟩
      · exact Or.inl (Or.inl (hs0.1 ▸ pathEdges_subset_edgeSetOf hs0.2 hs_edge))
      · exact Or.inr (hih hrest_edge)

lemma PartialRoute.pathEdges_subset_edgeSet_of_adheresOriented {h : PartialRoute ι} {p : List ι}
    (hp : h.adheresOriented p) : pathEdges p ⊆ h.edgeSet := by
  rcases hp with ⟨segs, rfl, hlen, hseg⟩
  exact pathEdges_flatten_subset_consecEdgeUnion h.comps segs h.nonempty_of_mem hlen hseg

lemma PartialRoute.pathEdges_subset_edgeSet_of_adheres {h : PartialRoute ι} {p : List ι}
    (hp : h.adheres p) : pathEdges p ⊆ h.edgeSet := by
  rcases hp with hfwd | hrev
  · exact pathEdges_subset_edgeSet_of_adheresOriented hfwd
  · rw [← pathEdges_reverse p]; exact pathEdges_subset_edgeSet_of_adheresOriented hrev

/-- Sharp regularity condition ensuring that every Hamiltonian path on `(h.nodes, h.edgeSet)`
adheres to `h`: either `h` has a single customer component (`h.comps.length = 1`), or neither
`h.comps[1]` nor `h.comps[h.comps.length - 2]` is unstructured. -/
@[expose]
def PartialRoute.NoBoundaryAdjacentUnstructured (h : PartialRoute ι) : Prop :=
  h.comps.length = 1 ∨
    ∀ j : ℕ, (hj : j < h.comps.length) → (j = 1 ∨ j + 2 = h.comps.length) →
      h.comps[j].card = 1

lemma PartialRoute.noBoundaryAdjacentUnstructured_def (h : PartialRoute ι) :
    h.NoBoundaryAdjacentUnstructured ↔
      h.comps.length = 1 ∨
        ∀ j : ℕ, (hj : j < h.comps.length) → (j = 1 ∨ j + 2 = h.comps.length) →
          h.comps[j].card = 1 := by rfl

lemma PartialRoute.isFullyStructured.noBoundaryAdjacentUnstructured {h : PartialRoute ι}
    (hs : h.isFullyStructured) : h.NoBoundaryAdjacentUnstructured :=
  Or.inr fun j hj _ ↦ hs h.comps[j] (List.getElem_mem hj)

private lemma exists_component_partition_adj {h : PartialRoute ι} {q : List ι}
    {Left Right : Finset ι} (hLR : ∀ x y, x ∈ Left → y ∈ Right → s(some x, some y) ∉ h.edgeSet)
    (hq_nodes : ∀ x ∈ q, x ∈ Left ∨ x ∈ Right) (hq_edges : pathEdges q ⊆ h.edgeSet)
    {a b : ι} (ha : a ∈ q) (hb : b ∈ q) (haL : a ∈ Left) : b ∈ Left := by
  classical
  induction q generalizing a b with
  | nil => simp at ha
  | cons x xs ih => cases xs with
    | nil =>
      rcases List.mem_singleton.mp ha with rfl; rcases List.mem_singleton.mp hb with rfl; exact haL
    | cons y ys =>
      have hxy_edge : s(some x, some y) ∈ h.edgeSet :=
        hq_edges (by rw [pathEdges_cons_cons]; exact Finset.mem_insert_self _ _)
      have hsame : x ∈ Left ↔ y ∈ Left :=
        ⟨fun hxL ↦ (hq_nodes y (List.mem_cons_of_mem _ List.mem_cons_self)).elim id
            fun hyR ↦ absurd hxy_edge (hLR x y hxL hyR),
          fun hyL ↦ (hq_nodes x List.mem_cons_self).elim id
            fun hxR ↦ absurd (Sym2.eq_swap ▸ hxy_edge) (hLR y x hyL hxR)⟩
      have htn : ∀ z ∈ y :: ys, z ∈ Left ∨ z ∈ Right :=
        fun z hz ↦ hq_nodes z (List.mem_cons_of_mem _ hz)
      have hte : pathEdges (y :: ys) ⊆ h.edgeSet := fun e he ↦
        hq_edges (by rw [pathEdges_cons_cons]; exact Finset.mem_insert_of_mem he)
      rcases List.mem_cons.mp ha with rfl | hat <;> rcases List.mem_cons.mp hb with rfl | hbt
      · exact haL
      · exact ih htn hte List.mem_cons_self hbt (hsame.mp haL)
      · exact hsame.mpr (ih htn hte hat List.mem_cons_self haL)
      · exact ih htn hte hat hbt haL

private lemma cut_vertex_separates_list [DecidableEq ι] {h : PartialRoute ι} {p : List ι}
    (hnodes : pathNodes p = h.nodes) (hnodup : p.Nodup) (hedges : pathEdges p ⊆ h.edgeSet)
    {j : ℕ} (hj_lo : 1 ≤ j) (hj_hi : j + 1 < h.comps.length)
    {w : ι} (hw_eq : h.comps[j]'(by omega) = {w}) :
    (∀ k₁ : ℕ, (hk₁ : k₁ < j) → ∀ k₂ : ℕ, j < k₂ → ∀ hk₂ : k₂ < h.comps.length,
      ∀ u ∈ h.comps[k₁]'(Nat.lt_trans hk₁ (Nat.lt_trans (Nat.lt_succ_self j) hj_hi)),
      ∀ v ∈ h.comps[k₂], p.idxOf u < p.idxOf w ∧ p.idxOf w < p.idxOf v) ∨
    (∀ k₁ : ℕ, (hk₁ : k₁ < j) → ∀ k₂ : ℕ, j < k₂ → ∀ hk₂ : k₂ < h.comps.length,
      ∀ u ∈ h.comps[k₁]'(Nat.lt_trans hk₁ (Nat.lt_trans (Nat.lt_succ_self j) hj_hi)),
      ∀ v ∈ h.comps[k₂], p.idxOf v < p.idxOf w ∧ p.idxOf w < p.idxOf u) := by
  classical
  let Left : Finset ι := h.nodes.filter (fun i ↦ ∃ k : ℕ, ∃ hk : k < j,
    i ∈ h.comps[k]'(Nat.lt_trans hk (Nat.lt_trans (Nat.lt_succ_self j) hj_hi)))
  let Right : Finset ι :=
    h.nodes.filter (fun i ↦ ∃ k, j < k ∧ ∃ hk : k < h.comps.length, i ∈ h.comps[k])
  have hmem_Left {k : ℕ} (hk : k < j)
      {u : ι} (hu : u ∈ h.comps[k]'(Nat.lt_trans hk (Nat.lt_trans (Nat.lt_succ_self j) hj_hi))) :
      u ∈ Left := Finset.mem_filter.mpr
    ⟨h.mem_nodes_of_getElem (Nat.lt_trans hk (Nat.lt_trans (Nat.lt_succ_self j) hj_hi)) hu,
      k, hk, hu⟩
  have hmem_Right {k : ℕ} (hk_lo : j < k) (hk_hi : k < h.comps.length) {v : ι}
      (hv : v ∈ h.comps[k]) : v ∈ Right :=
    Finset.mem_filter.mpr ⟨h.mem_nodes_of_getElem hk_hi hv, k, hk_lo, hk_hi, hv⟩
  have hLR_disj : Disjoint Left Right := by
    rw [Finset.disjoint_left]; intro z hzL hzR
    rcases Finset.mem_filter.mp hzL with ⟨_, k₁, _, hzk₁⟩
    rcases Finset.mem_filter.mp hzR with ⟨_, k₂, _, hk₂_lt, hzk₂⟩
    exact Finset.disjoint_left.mp (h.disjoint_getElem (by omega) hk₂_lt (by omega)) hzk₁ hzk₂
  have hLR_no_edge : ∀ x y, x ∈ Left → y ∈ Right → s(some x, some y) ∉ h.edgeSet := by
    intro x y hx hy he
    rcases Finset.mem_filter.mp hx with ⟨_, k₁, hk₁, hxk₁⟩
    rcases Finset.mem_filter.mp hy with ⟨_, k₂, hk₂, hk₂_lt, hyk₂⟩
    have hk_uniq : ∀ {m k : ℕ} (hm : m < h.comps.length) (hk : k < h.comps.length) {a : ι},
        a ∈ h.comps[m] → a ∈ h.comps[k] → m = k := by
      intro m k hm hk a ham hak; by_contra hne
      exact Finset.disjoint_left.mp (h.disjoint_getElem hm hk hne) ham hak
    rcases h.mem_edgeSet_iff.mp he with ⟨U, hU, heU⟩ | ⟨m, hm, a, ha, b, hb, heq⟩
    · rcases List.mem_iff_getElem.mp hU with ⟨m, hm, rfl⟩
      rcases mem_edgeSetOf_iff.mp heU with ⟨a, ha, b, hb, _, heq⟩; rw [Sym2.eq_iff] at heq
      rcases heq with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;>
        [cases Option.some.inj ha'; cases Option.some.inj ha'] <;> cases Option.some.inj hb'
      · have := hk_uniq hm (by omega) ha hxk₁; have := hk_uniq hm hk₂_lt hb hyk₂; omega
      · have := hk_uniq hm hk₂_lt ha hyk₂; have := hk_uniq hm (by omega) hb hxk₁; omega
    · rw [Sym2.eq_iff] at heq; rcases heq with ⟨ha', hb'⟩ | ⟨ha', hb'⟩ <;>
        [cases Option.some.inj ha'; cases Option.some.inj ha'] <;> cases Option.some.inj hb'
      · have := hk_uniq (by omega) (by omega) ha hxk₁; have := hk_uniq hm hk₂_lt hb hyk₂; omega
      · have := hk_uniq (by omega) hk₂_lt ha hyk₂; have := hk_uniq hm (by omega) hb hxk₁; omega
  have hw_mem : w ∈ p := mem_pathNodes_iff.mp
    (hnodes.symm ▸ h.mem_nodes_of_getElem (by omega) (hw_eq ▸ Finset.mem_singleton_self w))
  obtain ⟨p₁, p₂, hp_eq⟩ := List.append_of_mem hw_mem
  have hnodup' : (p₁ ++ w :: p₂).Nodup := hp_eq ▸ hnodup
  have hw1 : w ∉ p₁ := fun hm ↦ (List.nodup_append.mp hnodup').2.2 w hm w List.mem_cons_self rfl
  have hw2 : w ∉ p₂ := (List.nodup_cons.mp (List.nodup_append.mp hnodup').2.1).1
  have hpart_nodes : ∀ q : List ι, q <:+: p → w ∉ q → ∀ z ∈ q, z ∈ Left ∨ z ∈ Right := by
    intro q hq hwq z hz
    rcases h.mem_nodes_iff.mp (hnodes ▸ pathNodes_subset_of_infix hq
      (mem_pathNodes_iff.mpr hz)) with ⟨U, hU, hzU⟩
    rcases List.mem_iff_getElem.mp hU with ⟨k, hk, rfl⟩
    have hkj : k ≠ j := fun hkj ↦ by
      subst hkj; exact hwq ((Finset.mem_singleton.mp (hw_eq ▸ hzU)) ▸ hz)
    rcases Nat.lt_or_gt_of_ne hkj with hlt | hgt
    · exact Or.inl (hmem_Left hlt hzU)
    · exact Or.inr (hmem_Right hgt hk hzU)
  obtain ⟨u₀, hu₀_mem⟩ := h.nonempty_of_mem _ (List.getElem_mem (by omega : 0 < h.comps.length))
  obtain ⟨v₀, hv₀_mem⟩ := h.nonempty_of_mem _ (List.getElem_mem hj_hi)
  have hu₀ : u₀ ∈ Left := hmem_Left hj_lo hu₀_mem
  have hv₀ : v₀ ∈ Right := hmem_Right (Nat.lt_succ_self j) hj_hi hv₀_mem
  have hmem_split : ∀ z ∈ h.nodes, z ≠ w → z ∈ p₁ ∨ z ∈ p₂ := fun z hz hzw ↦ by
    have hzp := mem_pathNodes_iff.mp (hnodes.symm ▸ hz)
    rw [hp_eq, List.mem_append, List.mem_cons] at hzp
    rcases hzp with h1 | rfl | h2 <;> [exact Or.inl h1; exact absurd rfl hzw; exact Or.inr h2]
  have hne_w : ∀ {k : ℕ} (hk : k < h.comps.length) (hne : k ≠ j) {z : ι}, z ∈ h.comps[k] → z ≠ w :=
    fun hk hne _ hz heq ↦ Finset.disjoint_left.mp (h.disjoint_getElem hk (by omega) hne) hz
      (heq ▸ hw_eq ▸ Finset.mem_singleton_self w)
  have hu₀_ne : u₀ ≠ w := hne_w (by omega) (by omega) hu₀_mem
  have hv₀_ne : v₀ ≠ w := hne_w hj_hi (by omega) hv₀_mem
  have hidx_p1 : ∀ x ∈ p₁, p.idxOf x < p.idxOf w := fun x hx ↦ by
    rw [hp_eq]; have := List.idxOf_lt_length_of_mem hx
    rw [List.idxOf_append_of_mem hx, List.idxOf_append_of_notMem hw1, List.idxOf_cons_self]; omega
  have hidx_p2 : ∀ x ∈ p₂, p.idxOf w < p.idxOf x := fun x hx ↦ by
    rw [hp_eq]
    have hx_not_p1 : x ∉ p₁ := fun hm ↦
      (List.nodup_append.mp hnodup').2.2 x hm x (List.mem_cons_of_mem _ hx) rfl
    rw [List.idxOf_append_of_notMem hw1, List.idxOf_cons_self,
      List.idxOf_append_of_notMem hx_not_p1, List.idxOf_cons_ne p₂
        (fun (heq : w = x) ↦ hw2 (heq ▸ hx))]; omega
  have horient : ∀ (qL qR : List ι), (∀ x ∈ qL, x ∈ Left ∨ x ∈ Right) →
      (∀ x ∈ qR, x ∈ Left ∨ x ∈ Right) → pathEdges qL ⊆ h.edgeSet →
      pathEdges qR ⊆ h.edgeSet → u₀ ∈ qL → (∀ z ∈ h.nodes, z ≠ w → z ∈ qL ∨ z ∈ qR) →
      ∀ k₁ : ℕ, (hk₁ : k₁ < j) → ∀ k₂ : ℕ, j < k₂ → ∀ hk₂ : k₂ < h.comps.length,
      ∀ u ∈ h.comps[k₁]'(Nat.lt_trans hk₁ (Nat.lt_trans (Nat.lt_succ_self j) hj_hi)),
      ∀ v ∈ h.comps[k₂], u ∈ qL ∧ v ∈ qR := by
    intro qL qR hqL_sub hqR_sub hqL_e hqR_e huL hsplit k₁ hk₁ k₂ hk₂ hk₂_lt u hu v hv
    have hqL : ∀ x ∈ qL, x ∈ Left := fun x hx ↦
      exists_component_partition_adj hLR_no_edge hqL_sub hqL_e huL hx hu₀
    have hvR : v₀ ∈ qR := (hsplit v₀ (Finset.mem_filter.mp hv₀).1 hv₀_ne).resolve_left fun hv1 ↦
      Finset.disjoint_right.mp hLR_disj hv₀ (hqL v₀ hv1)
    have hqR : ∀ y ∈ qR, y ∈ Right := fun y hy ↦ (hqR_sub y hy).elim
      (fun hyL ↦ absurd (exists_component_partition_adj hLR_no_edge hqR_sub hqR_e hy hvR hyL)
        (Finset.disjoint_right.mp hLR_disj hv₀)) id
    exact ⟨(hsplit u (h.mem_nodes_of_getElem (by omega) hu)
      (hne_w (by omega) hk₁.ne hu)).resolve_right
        fun huR ↦ Finset.disjoint_left.mp hLR_disj (hmem_Left hk₁ hu) (hqR u huR),
      (hsplit v (h.mem_nodes_of_getElem hk₂_lt hv) (hne_w hk₂_lt hk₂.ne' hv)).resolve_left
        fun hvL ↦ Finset.disjoint_left.mp hLR_disj (hqL v hvL) (hmem_Right hk₂ hk₂_lt hv)⟩
  have hp1_inf : p₁ <:+: p := ⟨[], w :: p₂, by simpa using hp_eq.symm⟩
  have hp2_inf : p₂ <:+: p := ⟨p₁ ++ [w], [], by simpa [List.append_assoc] using hp_eq.symm⟩
  rcases hmem_split u₀ (Finset.mem_filter.mp hu₀).1 hu₀_ne with hu1 | hu2
  · left; intro k₁ hk₁ k₂ hk₂ hk₂_lt u hu v hv
    obtain ⟨hu1', hv2'⟩ := horient p₁ p₂ (hpart_nodes p₁ hp1_inf hw1) (hpart_nodes p₂ hp2_inf hw2)
      (Finset.Subset.trans (pathEdges_subset_of_infix hp1_inf) hedges)
      (Finset.Subset.trans (pathEdges_subset_of_infix hp2_inf) hedges)
      hu1 hmem_split k₁ hk₁ k₂ hk₂ hk₂_lt u hu v hv
    exact ⟨hidx_p1 u hu1', hidx_p2 v hv2'⟩
  · right; intro k₁ hk₁ k₂ hk₂ hk₂_lt u hu v hv
    obtain ⟨hu2', hv1'⟩ := horient p₂ p₁ (hpart_nodes p₂ hp2_inf hw2) (hpart_nodes p₁ hp1_inf hw1)
      (Finset.Subset.trans (pathEdges_subset_of_infix hp2_inf) hedges)
      (Finset.Subset.trans (pathEdges_subset_of_infix hp1_inf) hedges) hu2
      (fun z hz hzw ↦ (hmem_split z hz hzw).symm) k₁ hk₁ k₂ hk₂ hk₂_lt u hu v hv
    exact ⟨hidx_p1 v hv1', hidx_p2 u hu2'⟩

private lemma list_eq_flatten_ofFn_filter {α : Type*} (L : ℕ) (f : α → ℕ) (q : List α)
    (hf : ∀ x ∈ q, f x < L) (hmono : q.Pairwise (fun x y ↦ f x ≤ f y)) :
    (List.ofFn fun j : Fin L ↦ q.filter (fun x ↦ decide (f x = j.1))).flatten = q := by
  induction q with | nil => rw [List.flatten_eq_nil_iff]; simp | cons a q ih =>
    have ihq := ih (fun x hx ↦ hf x (List.mem_cons_of_mem a hx)) (List.pairwise_cons.mp hmono).2
    have hgeneral : ∀ (n : ℕ) (_ : n ≤ L),
        (List.ofFn fun j : Fin n ↦ (a :: q).filter (fun x ↦ decide (f x = j.1))).flatten =
        (if f a < n then [a] else []) ++
          (List.ofFn fun j : Fin n ↦ q.filter (fun x ↦ decide (f x = j.1))).flatten := by
      intro n _; induction n with | zero => simp | succ m ihn =>
        rw [List.ofFn_succ', List.ofFn_succ', List.concat_eq_append, List.concat_eq_append,
          List.flatten_append, List.flatten_append, List.flatten_singleton,
          List.flatten_singleton]
        simp only [Fin.val_castSucc, Fin.val_last]; rw [ihn (Nat.le_of_lt ‹_›)]
        by_cases hlt : f a < m
        · simp only [hlt, ↓reduceIte, show f a < m + 1 by omega, List.filter_cons,
            decide_eq_true_eq, show f a ≠ m by omega, List.append_assoc]
        · by_cases heq : f a = m
          · subst heq
            have hleft_empty : (List.ofFn fun j : Fin (f a) ↦
                q.filter (fun x ↦ decide (f x = j.1))).flatten = [] := by
              rw [List.flatten_eq_nil_iff]
              simp only [List.mem_ofFn, forall_exists_index, forall_apply_eq_imp_iff,
                List.filter_eq_nil_iff, decide_eq_true_eq]
              intro j x hx; have := (List.pairwise_cons.mp hmono).1 x hx; omega
            simp only [lt_irrefl, ↓reduceIte, Nat.lt_succ_self, hleft_empty, List.nil_append,
              List.filter_cons, decide_eq_true_eq, List.cons_append]
          · simp only [hlt, ↓reduceIte, show ¬ f a < m + 1 by omega, List.nil_append,
              List.filter_cons, decide_eq_true_eq, show f a ≠ m by omega]
    rw [hgeneral L le_rfl, ite_eq_left_iff.mpr fun h ↦ absurd (hf a List.mem_cons_self) h,
      List.singleton_append, ihq]

private lemma adheresOriented_of_ordered_indices [DecidableEq ι] {h : PartialRoute ι}
    {p : List ι} (hnodes : pathNodes p = h.nodes) (hnodup : p.Nodup)
    (hord : ∀ (j₁ j₂ : ℕ) (hj₁ : j₁ < h.comps.length) (hj₂ : j₂ < h.comps.length),
      j₁ < j₂ → ∀ u ∈ h.comps[j₁], ∀ v ∈ h.comps[j₂], p.idxOf u < p.idxOf v) :
    h.adheresOriented p := by
  classical
  let compIdx (x : ι) : ℕ :=
    if hx : x ∈ h.nodes then (Classical.choose (h.exists_unique_comp_of_mem_nodes hx)).1 else 0
  have hcompIdx_lt (x : ι) (hx : x ∈ h.nodes) : compIdx x < h.comps.length := by
    simp only [compIdx, hx, ↓reduceDIte]
    exact (Classical.choose (h.exists_unique_comp_of_mem_nodes hx)).isLt
  have hcompIdx_mem (x : ι) (hx : x ∈ h.nodes) : x ∈ h.comps[compIdx x]'(hcompIdx_lt x hx) := by
    simp only [compIdx, hx, ↓reduceDIte]
    exact (Classical.choose_spec (h.exists_unique_comp_of_mem_nodes hx)).1
  have hcompIdx_eq {j : ℕ} (hj : j < h.comps.length) {x : ι} (hx : x ∈ h.comps[j]) :
      compIdx x = j := by
    have hxn := h.mem_nodes_of_getElem hj hx
    simp only [compIdx, hxn, ↓reduceDIte]
    exact congrArg Fin.val
      ((Classical.choose_spec (h.exists_unique_comp_of_mem_nodes hxn)).2 ⟨j, hj⟩ hx).symm
  have hpair : p.Pairwise (fun x y ↦ compIdx x ≤ compIdx y) := by
    rw [List.pairwise_iff_getElem]; intro a b ha hb hab
    have hxa : p[a] ∈ h.nodes := hnodes ▸ mem_pathNodes_iff.mpr (List.getElem_mem ha)
    have hxb : p[b] ∈ h.nodes := hnodes ▸ mem_pathNodes_iff.mpr (List.getElem_mem hb)
    by_contra hgt
    have hidx := hord (compIdx p[b]) (compIdx p[a]) (hcompIdx_lt _ hxb) (hcompIdx_lt _ hxa)
      (Nat.lt_of_not_le hgt) p[b] (hcompIdx_mem _ hxb) p[a] (hcompIdx_mem _ hxa)
    rw [(hnodup.getElem_inj_iff).mp (List.getElem_idxOf (List.idxOf_lt_length_of_mem
        (List.getElem_mem ha))), (hnodup.getElem_inj_iff).mp (List.getElem_idxOf
        (List.idxOf_lt_length_of_mem (List.getElem_mem hb)))] at hidx
    omega
  let segs := List.ofFn fun j : Fin h.comps.length ↦ p.filter (fun x ↦ decide (compIdx x = j.1))
  refine ⟨segs, list_eq_flatten_ofFn_filter h.comps.length compIdx p
      (fun x hx ↦ hcompIdx_lt x (hnodes ▸ mem_pathNodes_iff.mpr hx)) hpair,
    by simp [segs], fun j _ hjr ↦ ?_⟩
  rw [show segs[j] = p.filter (fun x ↦ decide (compIdx x = j)) by simp [segs]]
  refine ⟨?_, hnodup.filter _⟩; ext x
  rw [mem_pathNodes_iff, List.mem_filter, decide_eq_true_eq]
  exact ⟨fun ⟨hxp, hcx⟩ ↦ hcx ▸ hcompIdx_mem x (hnodes ▸ mem_pathNodes_iff.mpr hxp),
    fun hxj ↦ ⟨mem_pathNodes_iff.mp (hnodes.symm ▸ h.mem_nodes_of_getElem hjr hxj),
      hcompIdx_eq hjr hxj⟩⟩

/-- **Adherence from edge-set containment** (repaired Theorem 5 hypothesis): under
`h.NoBoundaryAdjacentUnstructured`, every `Nodup` path `p` visiting `h.nodes` using only edges in
`h.edgeSet` adheres to `h`. -/
theorem partialRoute_adheres_of_edgeSet {h : PartialRoute ι}
    (hnb : h.NoBoundaryAdjacentUnstructured) {p : List ι}
    (hnodes : pathNodes p = h.nodes) (hnodup : p.Nodup) (hedges : pathEdges p ⊆ h.edgeSet) :
    h.adheres p := by
  classical
  have hlen := h.comps_length_pos
  rcases Nat.lt_trichotomy h.comps.length 2 with hlt2 | heq2 | hge3
  · refine Or.inl ⟨[p], by simp, by simp; omega, fun j hjl hjr ↦ ?_⟩
    have hj0 : j = 0 := by omega
    subst hj0; simp only [List.getElem_singleton, hnodes, hnodup, and_true]; ext x
    rw [h.mem_nodes_iff]
    exact ⟨fun ⟨U, hU, hxU⟩ ↦ by
      rcases List.mem_iff_getElem.mp hU with ⟨k, hk, rfl⟩
      have : k = 0 := by omega
      subst this; exact hxU, fun hx ↦ ⟨h.comps[0], List.getElem_mem hlen, hx⟩⟩
  · have hnb' := hnb.resolve_left (by omega)
    rcases Finset.card_eq_one.mp (hnb' 0 (by omega) (Or.inr (by omega))) with ⟨u₀, hu₀⟩
    rcases Finset.card_eq_one.mp (hnb' 1 (by omega) (Or.inl rfl)) with ⟨u₁, hu₁⟩
    have hnodes2 : h.nodes = {u₀, u₁} := by
      ext x; rw [h.mem_nodes_iff]; refine ⟨fun ⟨U, hU, hxU⟩ ↦ ?_, fun hx ↦ ?_⟩
      · rcases List.mem_iff_getElem.mp hU with ⟨k, hk, rfl⟩
        rcases (by omega : k = 0 ∨ k = 1) with rfl | rfl <;>
          [rw [hu₀, Finset.mem_singleton] at hxU; rw [hu₁, Finset.mem_singleton] at hxU] <;>
          simp [hxU]
      · rcases Finset.mem_insert.mp hx with rfl | hx'
        · exact ⟨h.comps[0], List.getElem_mem (by omega), hu₀ ▸ Finset.mem_singleton_self _⟩
        · rw [Finset.mem_singleton.mp hx']
          exact ⟨h.comps[1], List.getElem_mem (by omega), hu₁ ▸ Finset.mem_singleton_self _⟩
    have hne01 : u₀ ≠ u₁ := fun heq ↦ Finset.disjoint_left.mp
      (h.disjoint_getElem (by omega) (by omega) (by omega))
      (hu₀ ▸ Finset.mem_singleton_self u₀) (heq ▸ hu₁ ▸ Finset.mem_singleton_self u₁)
    have hplen : p.length = 2 := by
      rw [← pathNodes_card_eq_length hnodup, hnodes, hnodes2, Finset.card_pair hne01]
    rcases (List.length_eq_two).mp hplen with ⟨a, b, rfl⟩
    have ha_mem : a ∈ ({u₀, u₁} : Finset ι) := by
      rw [← hnodes2, ← hnodes, mem_pathNodes_iff]; exact List.mem_cons_self
    have hb_mem : b ∈ ({u₀, u₁} : Finset ι) := by
      rw [← hnodes2, ← hnodes, mem_pathNodes_iff]; exact List.mem_cons_of_mem _ List.mem_cons_self
    have hab : a ≠ b := fun heq ↦ by subst heq; simp at hnodup
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha_mem hb_mem
    have hadh_pair : h.adheresOriented [u₀, u₁] :=
      ⟨[[u₀], [u₁]], by simp, by simp [heq2], fun j hjl hjr ↦ by
        rcases (by omega : j = 0 ∨ j = 1) with rfl | rfl <;> simp [hu₀, hu₁]⟩
    rcases ha_mem with rfl | rfl <;> rcases hb_mem with hbu0 | hbu1 <;>
      first | exact absurd hbu0.symm hab | exact absurd hbu1.symm hab |
        exact Or.inl (hbu1 ▸ hadh_pair) | exact Or.inr (hbu0 ▸ by simpa using hadh_pair)
  · have hnb' := hnb.resolve_left (by omega)
    have hc1 := hnb' 1 (by omega) (Or.inl rfl)
    rcases Finset.card_eq_one.mp hc1 with ⟨w₁, hw₁⟩
    have hsep1 := cut_vertex_separates_list hnodes hnodup hedges (j := 1) le_rfl hge3 hw₁
    have hdir : ∀ (q : List ι), pathNodes q = h.nodes → q.Nodup → pathEdges q ⊆ h.edgeSet →
        (∀ k₁ : ℕ, (hk₁ : k₁ < 1) → ∀ k₂ : ℕ, 1 < k₂ → ∀ hk₂ : k₂ < h.comps.length,
          ∀ u ∈ h.comps[k₁]'(Nat.lt_trans hk₁ (Nat.lt_trans (Nat.lt_succ_self 1) hge3)),
          ∀ v ∈ h.comps[k₂], q.idxOf u < q.idxOf w₁ ∧ q.idxOf w₁ < q.idxOf v) →
        h.adheresOriented q := by
      intro q hqn hqnd hqe hqdir
      have hinterior : ∀ (j : ℕ) (hj_lo : 1 ≤ j) (hj_hi : j + 1 < h.comps.length)
          {w : ι} (hw : h.comps[j]'(by omega) = {w}),
          ∀ k₁ : ℕ, (hk₁ : k₁ < j) → ∀ k₂ : ℕ, j < k₂ → ∀ hk₂ : k₂ < h.comps.length,
            ∀ u ∈ h.comps[k₁]'(Nat.lt_trans hk₁ (Nat.lt_trans (Nat.lt_succ_self j) hj_hi)),
            ∀ v ∈ h.comps[k₂], q.idxOf u < q.idxOf w ∧ q.idxOf w < q.idxOf v := by
        intro j hj_lo hj_hi w hw k₁ hk₁ k₂ hk₂ hk₂_lt u hu v hv
        rcases cut_vertex_separates_list hqn hqnd hqe hj_lo hj_hi hw with hfwd | hrev
        · exact hfwd k₁ hk₁ k₂ hk₂ hk₂_lt u hu v hv
        · exfalso; by_cases hj1 : j = 1
          · subst hj1
            have hw_eq1 : w = w₁ := Finset.mem_singleton.mp (hw₁ ▸ hw ▸ Finset.mem_singleton_self w)
            subst hw_eq1
            have hk₁0 : k₁ = 0 := by omega
            subst hk₁0
            have := hqdir 0 hk₁ k₂ hk₂ hk₂_lt u hu v hv
            have := hrev 0 hk₁ k₂ hk₂ hk₂_lt u hu v hv; omega
          · have hj_gt1 : 1 < j := by omega
            obtain ⟨u₀, hu₀⟩ :=
              h.nonempty_of_mem _ (List.getElem_mem (by omega : 0 < h.comps.length))
            have h1 := hqdir 0 Nat.zero_lt_one j hj_gt1 (by omega) u₀ hu₀ w
              (hw ▸ Finset.mem_singleton_self w)
            have h2 := hrev 0 hj_lo k₂ hk₂ hk₂_lt u₀ hu₀ v hv
            have h3 := hrev 1 hj_gt1 k₂ hk₂ hk₂_lt w₁ (hw₁ ▸ Finset.mem_singleton_self w₁) v hv
            omega
      refine adheresOriented_of_ordered_indices hqn hqnd fun j₁ j₂ hj₁ hj₂ hj12 u hu v hv ↦ ?_
      by_cases h1 : 1 ≤ j₁ ∧ j₁ + 1 < h.comps.length ∧ h.comps[j₁].card = 1
      · rcases Finset.card_eq_one.mp h1.2.2 with ⟨w, hw⟩
        have huw : u = w := Finset.mem_singleton.mp (hw ▸ hu); subst huw
        obtain ⟨u₀, hu₀⟩ := h.nonempty_of_mem _ (List.getElem_mem (by omega : 0 < h.comps.length))
        exact (hinterior j₁ h1.1 h1.2.1 hw 0 (by omega) j₂ hj12 hj₂ u₀ hu₀ v hv).2
      · by_cases h2 : 1 ≤ j₂ ∧ j₂ + 1 < h.comps.length ∧ h.comps[j₂].card = 1
        · rcases Finset.card_eq_one.mp h2.2.2 with ⟨w, hw⟩
          have hvw : v = w := Finset.mem_singleton.mp (hw ▸ hv); subst hvw
          obtain ⟨v₀, hv₀⟩ :=
            h.nonempty_of_mem _ (List.getElem_mem (by omega : j₂ + 1 < h.comps.length))
          exact (hinterior j₂ h2.1 h2.2.1 hw j₁ hj12 (j₂ + 1) (Nat.lt_succ_self j₂)
            (by omega) u hu v₀ hv₀).1
        · by_cases hj_gap : j₁ + 2 ≤ j₂
          · by_cases hmid : h.comps[j₁ + 1].card = 1
            · rcases Finset.card_eq_one.mp hmid with ⟨w, hw⟩
              have hidx := hinterior (j₁ + 1) (by omega) (by omega) hw j₁ (Nat.lt_succ_self j₁)
                j₂ (by omega) hj₂ u hu v hv
              exact hidx.1.trans hidx.2
            · have hmid2 : 2 ≤ h.comps[j₁ + 1].card := by
                have hpos := h.card_pos_getElem (j := j₁ + 1) (by omega); omega
              have hj1_pos : 1 ≤ j₁ := by
                by_contra hj10; have : j₁ = 0 := by omega
                subst this; rw [hc1] at hmid2; simp at hmid2
              exact absurd ⟨hj1_pos, by omega,
                h.prev_card_eq_one_of_two_le (j := j₁) (by omega) hmid2⟩ h1
          · have hj2_eq : j₂ = j₁ + 1 := by omega
            subst hj2_eq
            by_cases hj1_zero : j₁ = 0
            · subst hj1_zero; exact absurd ⟨le_rfl, hge3, hc1⟩ h2
            · have hj1_pos : 1 ≤ j₁ := by omega
              have hj1_ge2 : 2 ≤ h.comps[j₁].card := by
                have hpos := h.card_pos_getElem hj₁; by_contra hlt2; exact h1 ⟨hj1_pos, hj₂,
                  by omega⟩
              have hsucc1 := h.consec_unstructured j₁ hj₂ hj1_ge2
              have hj_last : j₁ + 2 = h.comps.length := by
                by_contra hne_last; exact h2 ⟨by omega, by omega, hsucc1⟩
              have hc_penult := hnb' j₁ hj₁ (Or.inr hj_last); rw [hc_penult] at hj1_ge2; omega
    rcases hsep1 with hfwd | hrev
    · exact Or.inl (hdir p hnodes hnodup hedges hfwd)
    · refine Or.inr (hdir p.reverse (by simpa [pathNodes_reverse] using hnodes)
        (List.nodup_reverse.mpr hnodup) (by simpa [pathEdges_reverse] using hedges) ?_)
      intro k₁ hk₁ k₂ hk₂ hk₂_lt u hu v hv
      have hr := hrev k₁ hk₁ k₂ hk₂ hk₂_lt u hu v hv
      have hrev_idx : ∀ x ∈ p, p.reverse.idxOf x + p.idxOf x + 1 = p.length := fun x hx ↦ by
        have hlt1 := List.idxOf_lt_length_of_mem (List.mem_reverse.mpr hx)
        have hlt1' : p.reverse.idxOf x < p.length := by simpa [List.length_reverse] using hlt1
        have hget : p.reverse[p.reverse.idxOf x] = x := List.getElem_idxOf hlt1
        rw [List.getElem_reverse hlt1] at hget
        have := (hnodup.getElem_inj_iff).mp (hget.trans (List.getElem_idxOf
          (List.idxOf_lt_length_of_mem hx)).symm); omega
      have := hrev_idx u (mem_pathNodes_iff.mp (hnodes.symm ▸ h.mem_nodes_of_getElem (by omega) hu))
      have := hrev_idx v (mem_pathNodes_iff.mp (hnodes.symm ▸ h.mem_nodes_of_getElem hk₂_lt hv))
      have := hrev_idx w₁ (mem_pathNodes_iff.mp (hnodes.symm ▸ h.mem_nodes_of_getElem (by omega)
        (hw₁ ▸ Finset.mem_singleton_self w₁)))
      omega

theorem partialRoute_adheres_of_edgeSet_of_isFullyStructured {h : PartialRoute ι}
    (hs : h.isFullyStructured) {p : List ι}
    (hnodes : pathNodes p = h.nodes) (hnodup : p.Nodup) (hedges : pathEdges p ⊆ h.edgeSet) :
    h.adheres p :=
  partialRoute_adheres_of_edgeSet hs.noBoundaryAdjacentUnstructured hnodes hnodup hedges

end Adherence

/-! ### 3. Partial route activation function and PRS inequality -/

section ActivationAndPRS

variable {ι : Type*}

/-- Specification of a partial route activation function $W_h$ for `h`: equals `1` at every integer
feasible route partition containing a route adhering to `h`, and is nonpositive otherwise. -/
@[expose]
def IsPartialRouteActivation [Fintype ι] (μ : ι → ℝ) (f Q : ℝ) (h : PartialRoute ι)
    (W : (Sym2 (Option ι) → ℝ) → ℝ) : Prop :=
  (∀ (m : ℕ) (π : Finset (List ι)),
    IsPathPartition μ f Q Finset.univ m π → (∃ p ∈ π, h.adheres p) →
      W (partitionEdgeFlow π) = 1) ∧
  (∀ (m : ℕ) (π : Finset (List ι)),
    IsPathPartition μ f Q Finset.univ m π → ¬ (∃ p ∈ π, h.adheres p) →
      W (partitionEdgeFlow π) ≤ 0)

lemma isPartialRouteActivation_def [Fintype ι] (μ : ι → ℝ) (f Q : ℝ) (h : PartialRoute ι)
    (W : (Sym2 (Option ι) → ℝ) → ℝ) :
    IsPartialRouteActivation μ f Q h W ↔
      (∀ (m : ℕ) (π : Finset (List ι)),
        IsPathPartition μ f Q Finset.univ m π → (∃ p ∈ π, h.adheres p) →
          W (partitionEdgeFlow π) = 1) ∧
      (∀ (m : ℕ) (π : Finset (List ι)),
        IsPathPartition μ f Q Finset.univ m π → ¬ (∃ p ∈ π, h.adheres p) →
          W (partitionEdgeFlow π) ≤ 0) := by rfl

/-- Canonical `{0, 1}`-valued activation function `W_h(x)` checking whether `x` agrees on all edges
incident to `h.nodes` with `routeEdgeFlow p` for some `p` adhering to `h`. -/
@[expose]
noncomputable def partialRouteActivation (h : PartialRoute ι)
    (x : Sym2 (Option ι) → ℝ) : ℝ :=
  let _ := Classical.propDecidable
  if ∃ p : List ι, h.adheres p ∧
      ∀ e : Sym2 (Option ι), (∃ i ∈ h.nodes, some i ∈ e) → x e = routeEdgeFlow p e
  then 1 else 0

lemma partialRouteActivation_def (h : PartialRoute ι) (x : Sym2 (Option ι) → ℝ) :
    partialRouteActivation h x =
      let _ := Classical.propDecidable
      if ∃ p : List ι, h.adheres p ∧
          ∀ e : Sym2 (Option ι), (∃ i ∈ h.nodes, some i ∈ e) → x e = routeEdgeFlow p e
      then 1 else 0 := rfl

private lemma routeEdgeFlow_eq_zero_of_not_mem_local {p : List ι} {e : Sym2 (Option ι)} {i : ι}
    (hi : i ∉ p) (hinc : some i ∈ e) : routeEdgeFlow p e = 0 := by
  classical
  cases p with
  | nil => simp
  | cons a rest =>
    rw [routeEdgeFlow_def]
    have hne_dep : ∀ x ∈ a :: rest, e ≠ s(none, some x) := fun x hx h ↦ by
      subst h; simp only [Sym2.mem_iff, Option.some.injEq, reduceCtorEq, false_or] at hinc
      exact hi (hinc ▸ hx)
    have hpe : e ∉ pathEdges (a :: rest) := fun hm ↦ by
      induction e using Sym2.ind with | _ u v =>
      rcases mem_pathEdges_endpoints hm with ⟨x, hx, y, hy, hxy⟩
      rw [hxy, Sym2.mem_iff, Option.some.injEq, Option.some.injEq] at hinc
      rcases hinc with rfl | rfl <;> exact hi ‹_›
    simp [hne_dep a List.mem_cons_self, hne_dep _ (List.getLast_mem (List.cons_ne_nil a rest)), hpe]

private lemma partitionEdgeFlow_eq_routeEdgeFlow_of_mem {μ : ι → ℝ} {f Q : ℝ} {S : Finset ι}
    {m : ℕ} {π : Finset (List ι)} (hπ : IsPathPartition μ f Q S m π) {p : List ι}
    (hp : p ∈ π) {e : Sym2 (Option ι)} {i : ι} (hi : i ∈ pathNodes p) (hinc : some i ∈ e) :
    partitionEdgeFlow π e = routeEdgeFlow p e := by
  rw [partitionEdgeFlow_def]
  refine Finset.sum_eq_single p (fun q hq hne ↦ ?_) (fun h ↦ absurd hp h)
  exact routeEdgeFlow_eq_zero_of_not_mem_local
    (fun hm ↦ Finset.disjoint_left.mp (hπ.2.2.1 hp hq hne.symm) hi (mem_pathNodes_iff.mpr hm)) hinc

private lemma routeEdgeFlow_head_eq_one {r : List ι} (hr_nd : r.Nodup) (hr2 : 2 ≤ r.length) :
    routeEdgeFlow r s(none, some (r.head (List.ne_nil_of_length_pos (by omega)))) = 1 := by
  classical
  cases r with | nil => simp at hr2 | cons a tail => cases tail with
    | nil => simp at hr2
    | cons b rest =>
      have hne_hl : a ≠ (b :: rest).getLast (List.cons_ne_nil b rest) := fun h ↦
        (List.nodup_cons.mp hr_nd).1 (h ▸ List.getLast_mem (List.cons_ne_nil b rest))
      have hnot_dep : s(none, some a) ∉ pathEdges (a :: b :: rest) := fun hm ↦ by
        rcases mem_pathEdges_endpoints hm with ⟨_, _, _, _, huv⟩
        rw [Sym2.eq_iff] at huv; rcases huv with ⟨h1, _⟩ | ⟨_, h2⟩ <;> simp at *
      rw [routeEdgeFlow_def]; simp [hne_hl, hnot_dep]

private lemma routeEdgeFlow_depot_end_ne_one_of_prefix_nonempty {r q : List ι}
    (hr_nd : r.Nodup) (hq_nd : q.Nodup) {l rr : List ι} (hl : l ≠ []) (hq_eq : l ++ r ++ rr = q)
    (hr2 : 2 ≤ r.length) :
    routeEdgeFlow q s(none, some (r.head (List.ne_nil_of_length_pos (by omega)))) = 0 := by
  classical
  have hr_ne : r ≠ [] := List.ne_nil_of_length_pos (by omega)
  have hq_ne : q ≠ [] := by rw [← hq_eq]; simp [hr_ne]
  have hnd_full : (l ++ r ++ rr).Nodup := hq_eq ▸ hq_nd
  have hne_head : r.head hr_ne ≠ q.head hq_ne := by
    have hql : q.head hq_ne = l.head hl := by
      cases l with | nil => exact absurd rfl hl | cons a as =>
        simp [show q = a :: (as ++ r ++ rr) by simpa [List.append_assoc] using hq_eq.symm]
    rw [hql]; intro heq
    exact (List.nodup_append.mp (List.nodup_append.mp hnd_full).1).2.2
      (l.head hl) (List.head_mem hl) (r.head hr_ne) (List.head_mem hr_ne) heq.symm
  have hne_last : r.head hr_ne ≠ q.getLast hq_ne := by
    have hrl_ne : r.head hr_ne ≠ r.getLast hr_ne := by
      cases r with | nil => exact absurd rfl hr_ne | cons a tail => cases tail with
        | nil => simp at hr2 | cons b bs =>
          intro heq; rw [List.head_cons] at heq
          exact (List.nodup_cons.mp hr_nd).1 (heq ▸ List.getLast_mem (List.cons_ne_nil b bs))
    cases rr with
    | nil =>
      simpa [show q = l ++ r by simpa using hq_eq.symm,
        List.getLast_append_of_ne_nil _ hr_ne] using hrl_ne
    | cons c cs =>
      subst hq_eq
      rw [show (l ++ r ++ c :: cs).getLast hq_ne = (c :: cs).getLast (List.cons_ne_nil c cs) by
        simp [List.append_assoc]]
      intro heq; exact (List.nodup_append.mp hnd_full).2.2 (r.head hr_ne)
        (List.mem_append_right l (List.head_mem hr_ne)) _
        (List.getLast_mem (List.cons_ne_nil c cs)) heq
  cases q with | nil => exact absurd rfl hq_ne | cons x xs =>
    have hnot_dep : s(none, some (r.head hr_ne)) ∉ pathEdges (x :: xs) := fun hm ↦ by
      rcases mem_pathEdges_endpoints hm with ⟨_, _, _, _, huv⟩
      rw [Sym2.eq_iff] at huv; rcases huv with ⟨h1, _⟩ | ⟨_, h2⟩ <;> simp at *
    have h1 : s(none, some (r.head hr_ne)) ≠ s(none, some x) := fun h ↦ by
      rw [Sym2.eq_iff] at h; rcases h with ⟨_, h'⟩ | ⟨h', _⟩ <;>
        [exact hne_head (Option.some.inj h'); simp at h']
    have h2 : s(none, some (r.head hr_ne)) ≠ s(none, some ((x :: xs).getLast hq_ne)) := fun h ↦ by
      rw [Sym2.eq_iff] at h; rcases h with ⟨_, h'⟩ | ⟨h', _⟩ <;>
        [exact hne_last (Option.some.inj h'); simp at h']
    rw [routeEdgeFlow_def]; simp [h1, h2, hnot_dep]

private lemma routeEdgeFlow_singleton_ne_two_of_ge_two {q : List ι} (hq_nd : q.Nodup)
    (hq2 : 2 ≤ q.length) (a : ι) : routeEdgeFlow q s(none, some a) ≠ 2 := by
  classical
  cases q with | nil => simp at hq2 | cons x xs => cases xs with
    | nil => simp at hq2
    | cons y ys =>
      have hlast_ne : x ≠ (y :: ys).getLast (List.cons_ne_nil y ys) := fun h ↦
        (List.nodup_cons.mp hq_nd).1 (h ▸ List.getLast_mem (List.cons_ne_nil y ys))
      have hnot_dep : s(none, some a) ∉ pathEdges (x :: y :: ys) := fun hm ↦ by
        rcases mem_pathEdges_endpoints hm with ⟨_, _, _, _, huv⟩
        rw [Sym2.eq_iff] at huv; rcases huv with ⟨h1, _⟩ | ⟨_, h2⟩ <;> simp at *
      rw [routeEdgeFlow_def]
      simp only [List.getLast_cons (List.cons_ne_nil y ys), hnot_dep, ↓reduceIte, add_zero]
      by_cases hax : s(none, some a) = s(none, some x) <;>
        by_cases hal : s(none, some a) = s(none, some ((y :: ys).getLast (List.cons_ne_nil y ys)))
      · rw [Sym2.eq_iff] at hax hal
        rcases hax with ⟨_, h1⟩ | ⟨h1, _⟩ <;> [skip; simp at h1]
        rcases hal with ⟨_, h2'⟩ | ⟨h2', _⟩ <;> [skip; simp at h2']
        exact absurd ((Option.some.inj h1).symm.trans (Option.some.inj h2')) hlast_ne
      · simp [hax, hlast_ne]
      · simp [hal, hlast_ne.symm]
      · simp [hax, hal]

/-- `partialRouteActivation h` satisfies `IsPartialRouteActivation μ f Q h`. -/
theorem partialRouteActivation_isPartialRouteActivation [Fintype ι] {μ : ι → ℝ} {f Q : ℝ}
    (h : PartialRoute ι) : IsPartialRouteActivation μ f Q h (partialRouteActivation h) := by
  classical
  rw [isPartialRouteActivation_def]
  refine ⟨fun m π hπ ⟨p, hp, hadh⟩ ↦ ?_, fun m π hπ hno ↦ ?_⟩
  · rw [partialRouteActivation_def]
    have hex : ∃ p' : List ι, h.adheres p' ∧
        ∀ e : Sym2 (Option ι), (∃ i ∈ h.nodes, some i ∈ e) →
          partitionEdgeFlow π e = routeEdgeFlow p' e :=
      ⟨p, hadh, fun e ⟨i, hi, hinc⟩ ↦ partitionEdgeFlow_eq_routeEdgeFlow_of_mem hπ hp
        ((h.pathNodes_eq_of_adheres hadh).1.symm ▸ hi) hinc⟩
    simp only [hex, ↓reduceIte]
  · rw [partialRouteActivation_def]
    by_cases hex : ∃ p' : List ι, h.adheres p' ∧
        ∀ e : Sym2 (Option ι), (∃ i ∈ h.nodes, some i ∈ e) →
          partitionEdgeFlow π e = routeEdgeFlow p' e
    · exfalso; rcases hex with ⟨p', hadh', hmatch⟩
      obtain ⟨hp'_nodes, hp'_nd, hp'_ne⟩ := h.pathNodes_eq_of_adheres hadh'
      have hpf_eq : pathFlow (partitionEdgeFlow π) p' = (p'.length : ℝ) - 1 := by
        rw [pathFlow_eq_sum_pathEdges _ hp'_nd]
        have hpe1 : ∀ e ∈ pathEdges p', partitionEdgeFlow π e = 1 := fun e he ↦ by
          induction e using Sym2.ind with | _ u v =>
          rcases mem_pathEdges_endpoints he with ⟨a, ha, _, _, huv⟩
          rw [hmatch _ ⟨a, hp'_nodes ▸ mem_pathNodes_iff.mpr ha, huv ▸ Sym2.mem_mk_left _ _⟩]
          cases p' with | nil => exact absurd rfl hp'_ne | cons z zs =>
            rw [routeEdgeFlow_def]
            have hne_d : ∀ z' : ι, s(u, v) ≠ s(none, some z') := fun z' h' ↦ by
              rw [huv, Sym2.eq_iff] at h'; rcases h' with ⟨h1, _⟩ | ⟨_, h2⟩ <;> simp at *
            simp [hne_d z, hne_d _, he]
        rw [Finset.sum_congr rfl hpe1, Finset.sum_const, nsmul_eq_mul, mul_one,
          card_pathEdges_of_nodup hp'_nd,
          Nat.cast_sub (Nat.pos_of_ne_zero (List.length_pos_iff.mpr hp'_ne).ne'), Nat.cast_one]
      have hex_inf : ∃ q ∈ π, p' <:+: q ∨ p'.reverse <:+: q := by
        by_contra hnot
        linarith [pathFlow_partitionEdgeFlow_le_sub_two_of_not_infix hπ hp'_ne hp'_nd hnot]
      rcases hex_inf with ⟨q, hq, hinf⟩
      have hq_nd := (hπ.2.1 q hq).2.1
      have hadh_q_or : q = p' ∨ q = p'.reverse := by
        by_contra hne_both; push Not at hne_both
        have check_side : ∀ (r : List ι), h.adheres r → r <:+: q → q ≠ r →
            (∀ e : Sym2 (Option ι), (∃ i ∈ h.nodes, some i ∈ e) →
              partitionEdgeFlow π e = routeEdgeFlow r e) → False := by
          intro r hr ⟨l, rr, hq_eq⟩ hqr hr_match
          obtain ⟨hr_nodes, hr_nd, hr_ne⟩ := h.pathNodes_eq_of_adheres hr
          have hlr : l ≠ [] ∨ rr ≠ [] := by
            by_contra hno'; push Not at hno'; rcases hno' with ⟨rfl, rfl⟩
            exact hqr (by simpa using hq_eq.symm)
          have hdep_eq : ∀ z ∈ r, routeEdgeFlow q s(none, some z) =
              routeEdgeFlow r s(none, some z) := fun z hz ↦ by
            have hzq : z ∈ q := by rw [← hq_eq]; simp [hz]
            rw [← partitionEdgeFlow_eq_routeEdgeFlow_of_mem hπ hq (mem_pathNodes_iff.mpr hzq)
              (Sym2.mem_mk_right _ _), hr_match _ ⟨z, hr_nodes ▸ mem_pathNodes_iff.mpr hz,
              Sym2.mem_mk_right _ _⟩]
          rcases Nat.lt_or_ge r.length 2 with hr1 | hr2
          · have hrl1 : r.length = 1 := by have := List.length_pos_iff.mpr hr_ne; omega
            rcases List.length_eq_one_iff.mp hrl1 with ⟨a, rfl⟩
            have hq2 : 2 ≤ q.length := by
              have hl_eq := congrArg List.length hq_eq
              rcases hlr with hl | hrr <;> have := List.length_pos_iff.mpr ‹_› <;>
                simp [List.length_append] at hl_eq <;> omega
            apply routeEdgeFlow_singleton_ne_two_of_ge_two hq_nd hq2 a
            rw [hdep_eq a List.mem_cons_self, routeEdgeFlow_singleton]; simp
          · rcases hlr with hl | hrr
            · have h0 := routeEdgeFlow_depot_end_ne_one_of_prefix_nonempty hr_nd hq_nd hl hq_eq hr2
              have h1 := routeEdgeFlow_head_eq_one hr_nd hr2
              linarith [hdep_eq (r.head hr_ne) (List.head_mem hr_ne)]
            · have hrev_eq : rr.reverse ++ r.reverse ++ l.reverse = q.reverse := by
                simpa [List.append_assoc] using congrArg List.reverse hq_eq
              have hr_rev2 : 2 ≤ r.reverse.length := by simpa using hr2
              have h0 := routeEdgeFlow_depot_end_ne_one_of_prefix_nonempty
                (List.nodup_reverse.mpr hr_nd) (List.nodup_reverse.mpr hq_nd)
                (List.reverse_ne_nil_iff.mpr hrr) hrev_eq hr_rev2
              have h1 := routeEdgeFlow_head_eq_one (List.nodup_reverse.mpr hr_nd) hr_rev2
              rw [routeEdgeFlow_reverse] at h0 h1
              linarith [hdep_eq _ (List.mem_reverse.mp (List.head_mem
                (List.ne_nil_of_length_pos (by omega))))]
        rcases hinf with hfwd | hrev <;>
          [exact check_side p' hadh' hfwd hne_both.1 hmatch;
           exact check_side p'.reverse ((h.adheres_reverse p').mpr hadh') hrev hne_both.2
             fun e he ↦ (hmatch e he).trans (routeEdgeFlow_reverse p' e).symm]
      rcases hadh_q_or with rfl | rfl <;>
        [exact hno ⟨q, hq, hadh'⟩; exact hno ⟨p'.reverse, hq, (h.adheres_reverse p').mpr hadh'⟩]
    · simp only [hex, ↓reduceIte, le_rfl]

/-- Partial route-split (PRS) inequality (Eq. (5.2)) for partial route `h`, lower bound `Ph`,
activation function `W`, customer `v` (such as $v(h)$), edge flow `x`, and recourse variables `θ`:
$\theta_v \ge P_h W_h(x)$. -/
@[expose] def SatisfiesPartialRouteSplit (_h : PartialRoute ι) (Ph : ℝ)
    (W : (Sym2 (Option ι) → ℝ) → ℝ) (v : ι) (x : Sym2 (Option ι) → ℝ) (θ : ι → ℝ) : Prop :=
  Ph * W x ≤ θ v

lemma satisfiesPartialRouteSplit_def (h : PartialRoute ι) (Ph : ℝ)
    (W : (Sym2 (Option ι) → ℝ) → ℝ) (v : ι) (x : Sym2 (Option ι) → ℝ) (θ : ι → ℝ) :
    SatisfiesPartialRouteSplit h Ph W v x θ ↔ Ph * W x ≤ θ v := by rfl

end ActivationAndPRS

/-! ### 4. Theorem 5: E-cut validity (repaired), dominance, and strict inequality -/

section Theorem5

variable {ι : Type*}

/-- **Theorem 5, part 1 (repaired E-cut validity for partial routes)**: under
`h.NoBoundaryAdjacentUnstructured` (in particular whenever `h.comps.length = 1` or
`h.isFullyStructured`), if `∀ i ∈ h.nodes, μ i ≤ f * Q`, `0 ≤ Ph`, and `Ph ≤ Qfn p` for every
feasible path `p` adhering to `h`, then `(h.edgeSet, 1, Ph)` is a valid E-cut specification on
`h.nodes`. -/
theorem isValidECutSpec_partialRoute {μ : ι → ℝ} {f Q : ℝ} {Qfn : List ι → ℝ}
    {h : PartialRoute ι} (hnb : h.NoBoundaryAdjacentUnstructured)
    (hμ_le : ∀ i ∈ h.nodes, μ i ≤ f * Q) {Ph : ℝ} (hPh_nonneg : 0 ≤ Ph)
    (hPh_le : ∀ p : List ι, h.adheres p → IsFeasiblePath μ f Q p → Ph ≤ Qfn p) :
    IsValidECutSpec Qfn μ f Q h.nodes h.edgeSet 1 Ph := by
  classical
  rw [isValidECutSpec_def]
  refine ⟨h.edgeSet_subset_edgeSetOf, le_rfl,
    one_le_minEdgeSubgraphVehicles h.edgeSet h.nodes_nonempty hμ_le, hPh_nonneg, ?_⟩
  rw [minRecoursePartitionEdges_def]
  let Pset : Set (Finset (List ι)) :=
    {π | IsPathPartition μ f Q h.nodes 1 π ∧ ∀ p ∈ π, pathEdges p ⊆ h.edgeSet}
  rcases Set.eq_empty_or_nonempty Pset with hempty | ⟨π₀, hπ₀⟩
  · change (Ph : WithTop ℝ) ≤ sInf ((fun π ↦ ((∑ p ∈ π, Qfn p : ℝ) : WithTop ℝ)) '' Pset)
    rw [hempty, Set.image_empty, WithTop.sInf_empty]; exact le_top
  · refine le_csInf ⟨((∑ p ∈ π₀, Qfn p : ℝ) : WithTop ℝ), π₀, hπ₀, rfl⟩ ?_
    rintro _ ⟨π, ⟨hπ, hE⟩, rfl⟩; rcases Finset.card_eq_one.mp hπ.1 with ⟨p, rfl⟩
    have hp_feas := hπ.2.1 p (Finset.mem_singleton_self p)
    have hp_adh := partialRoute_adheres_of_edgeSet hnb (by ext i; simpa using (hπ.2.2.2 i).symm)
      hp_feas.2.1 (hE p (Finset.mem_singleton_self p))
    dsimp only; rw [Finset.sum_singleton]; exact WithTop.coe_le_coe.mpr (hPh_le p hp_adh hp_feas)

/-- Specialization of `isValidECutSpec_partialRoute` to fully structured partial routes (route-split
inequalities). -/
theorem isValidECutSpec_partialRoute_of_isFullyStructured {μ : ι → ℝ} {f Q : ℝ}
    {Qfn : List ι → ℝ} {h : PartialRoute ι} (hs : h.isFullyStructured)
    (hμ_le : ∀ i ∈ h.nodes, μ i ≤ f * Q) {Ph : ℝ} (hPh_nonneg : 0 ≤ Ph)
    (hPh_le : ∀ p : List ι, h.adheres p → IsFeasiblePath μ f Q p → Ph ≤ Qfn p) :
    IsValidECutSpec Qfn μ f Q h.nodes h.edgeSet 1 Ph :=
  isValidECutSpec_partialRoute hs.noBoundaryAdjacentUnstructured hμ_le hPh_nonneg hPh_le

/-- Under superadditivity and `h.NoBoundaryAdjacentUnstructured`, the incremental allocation
`incrementalTheta π Qfn` satisfies the E-cut of partial route `h` at `partitionEdgeFlow π`. -/
theorem incrementalTheta_satisfiesECut_partialRoute [Fintype ι] {μ : ι → ℝ}
    (hμ : ∀ i, 0 ≤ μ i) {f Q : ℝ} {h : PartialRoute ι} (hμ_le : ∀ i ∈ h.nodes, μ i ≤ f * Q)
    {Qfn : List ι → ℝ} (hQ_nonneg : ∀ p, IsFeasiblePath μ f Q p → 0 ≤ Qfn p)
    (hsup : IsSuperadditive μ f Q Qfn) (hnb : h.NoBoundaryAdjacentUnstructured)
    {Ph : ℝ} (hPh_nonneg : 0 ≤ Ph)
    (hPh_le : ∀ p : List ι, h.adheres p → IsFeasiblePath μ f Q p → Ph ≤ Qfn p)
    {m : ℕ} {π : Finset (List ι)} (hπ : IsPathPartition μ f Q Finset.univ m π) :
    SatisfiesECut h.edgeSet h.nodes 1 Ph (partitionEdgeFlow π) (incrementalTheta π Qfn) :=
  incrementalTheta_satisfiesECut hμ hQ_nonneg hsup hπ
    (isValidECutSpec_partialRoute hnb hμ_le hPh_nonneg hPh_le)

/-- **Theorem 5, part 2 (E-cut vs. PRS dominance)**: at every integer feasible route partition `π`,
for any `Ph ≥ 0` and valid activation `W`, the minimum aggregate recourse enforced by the E-cut on
`h.nodes` dominates that of the partial route-split inequality (Eq. (5.2)). -/
theorem ecut_prs_dominates [Fintype ι] {μ : ι → ℝ} (_hμ : ∀ i, 0 ≤ μ i) {f Q : ℝ}
    {m : ℕ} {π : Finset (List ι)} (hπ : IsPathPartition μ f Q Finset.univ m π)
    {h : PartialRoute ι} {Ph : ℝ} (hPh : 0 ≤ Ph)
    {W : (Sym2 (Option ι) → ℝ) → ℝ} (hW : IsPartialRouteActivation μ f Q h W) :
    max 0 (Ph * W (partitionEdgeFlow π)) ≤
      max 0 (Ph * ((∑ e ∈ h.edgeSet, partitionEdgeFlow π e) - (h.nodes.card : ℝ) + 2)) := by
  classical
  by_cases hex : ∃ p ∈ π, h.adheres p
  · rcases hex with ⟨p, hp, hadh⟩
    rw [hW.1 m π hπ ⟨p, hp, hadh⟩, mul_one, max_eq_right hPh]
    obtain ⟨hp_nodes, hp_nd, hp_ne⟩ := h.pathNodes_eq_of_adheres hadh
    have hflow_pe : ∑ e ∈ pathEdges p, partitionEdgeFlow π e = (h.nodes.card : ℝ) - 1 := by
      rw [← pathFlow_eq_sum_pathEdges _ hp_nd,
        pathFlow_partitionEdgeFlow_eq_of_infix hπ hp_ne hp_nd ⟨p, hp, Or.inl List.infix_rfl⟩,
        ← pathNodes_card_eq_length hp_nd, hp_nodes]
    have hnonneg : ∀ e ∈ h.edgeSet, 0 ≤ partitionEdgeFlow π e := fun _ _ ↦ by
      rw [partitionEdgeFlow_def]; exact Finset.sum_nonneg fun q _ ↦ by
        rw [routeEdgeFlow_def]; cases q with | nil => exact le_rfl | cons _ _ => positivity
    have hsum_ge : (h.nodes.card : ℝ) - 1 ≤ ∑ e ∈ h.edgeSet, partitionEdgeFlow π e :=
      hflow_pe ▸ Finset.sum_le_sum_of_subset_of_nonneg
        (h.pathEdges_subset_edgeSet_of_adheres hadh) (fun e he _ ↦ hnonneg e he)
    exact (le_mul_of_one_le_right hPh (by linarith)).trans (le_max_right _ _)
  · rw [max_eq_left (mul_nonpos_of_nonneg_of_nonpos hPh (hW.2 m π hπ hex))]; exact le_max_left _ _

/-- Lower bound for `∑ i ∈ h.nodes, θ i` under nonnegativity and `SatisfiesECut`. -/
lemma sum_ge_ecut_min {h : PartialRoute ι} {Ph : ℝ} {x : Sym2 (Option ι) → ℝ} {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hecut : SatisfiesECut h.edgeSet h.nodes 1 Ph x θ) :
    max 0 (Ph * ((∑ e ∈ h.edgeSet, x e) - (h.nodes.card : ℝ) + 2)) ≤ ∑ i ∈ h.nodes, θ i := by
  rw [satisfiesECut_def, Nat.cast_one] at hecut
  exact max_le (Finset.sum_nonneg fun i _ ↦ hθ i) (by linarith)

/-- Attainment of the minimum aggregate recourse under `SatisfiesECut` and `θ ≥ 0`. -/
lemma exists_theta_eq_ecut_min {h : PartialRoute ι} {v : ι} (hv : v ∈ h.nodes) (Ph : ℝ)
    (x : Sym2 (Option ι) → ℝ) :
    ∃ θ : ι → ℝ, (∀ i, 0 ≤ θ i) ∧ SatisfiesECut h.edgeSet h.nodes 1 Ph x θ ∧
      ∑ i ∈ h.nodes, θ i = max 0 (Ph * ((∑ e ∈ h.edgeSet, x e) - (h.nodes.card : ℝ) + 2)) := by
  classical
  let val := max 0 (Ph * ((∑ e ∈ h.edgeSet, x e) - (h.nodes.card : ℝ) + 2))
  let θ : ι → ℝ := fun i ↦ if i = v then val else 0
  have hsum : ∑ i ∈ h.nodes, θ i = val := by
    rw [Finset.sum_eq_single v (fun i _ hne ↦ by simp [θ, hne]) (fun h ↦ absurd hv h)]; simp [θ]
  refine ⟨θ, fun i ↦ by by_cases hi : i = v <;> simp [θ, hi, val], ?_, hsum⟩
  rw [satisfiesECut_def, hsum, Nat.cast_one]; exact le_trans (le_of_eq (by ring)) (le_max_right _ _)

/-- Lower bound for `∑ i ∈ h.nodes, θ i` under nonnegativity and `SatisfiesPartialRouteSplit`. -/
lemma sum_ge_prs_min {h : PartialRoute ι} {v : ι} (hv : v ∈ h.nodes) {Ph : ℝ}
    {W : (Sym2 (Option ι) → ℝ) → ℝ} {x : Sym2 (Option ι) → ℝ} {θ : ι → ℝ}
    (hθ : ∀ i, 0 ≤ θ i) (hprs : SatisfiesPartialRouteSplit h Ph W v x θ) :
    max 0 (Ph * W x) ≤ ∑ i ∈ h.nodes, θ i := by
  rw [satisfiesPartialRouteSplit_def] at hprs
  exact max_le (Finset.sum_nonneg fun i _ ↦ hθ i)
    (hprs.trans (Finset.single_le_sum (fun i _ ↦ hθ i) hv))

/-- Attainment of the minimum aggregate recourse under `SatisfiesPartialRouteSplit` and `θ ≥ 0`. -/
lemma exists_theta_eq_prs_min {h : PartialRoute ι} {v : ι} (hv : v ∈ h.nodes) (Ph : ℝ)
    (W : (Sym2 (Option ι) → ℝ) → ℝ) (x : Sym2 (Option ι) → ℝ) :
    ∃ θ : ι → ℝ, (∀ i, 0 ≤ θ i) ∧ SatisfiesPartialRouteSplit h Ph W v x θ ∧
      ∑ i ∈ h.nodes, θ i = max 0 (Ph * W x) := by
  classical
  let val := max 0 (Ph * W x)
  let θ : ι → ℝ := fun i ↦ if i = v then val else 0
  have hsum : ∑ i ∈ h.nodes, θ i = val := by
    rw [Finset.sum_eq_single v (fun i _ hne ↦ by simp [θ, hne]) (fun h ↦ absurd hv h)]; simp [θ]
  refine ⟨θ, fun i ↦ by by_cases hi : i = v <;> simp [θ, hi, val], ?_, hsum⟩
  rw [satisfiesPartialRouteSplit_def]; simp only [θ, ↓reduceIte, val]; exact le_max_right _ _

/-- **Constrained-`θ` min characterization (Eq. (5.3))**: every nonnegative `θ`
satisfying the E-cut of `h` at `partitionEdgeFlow π` dominates (in aggregate over `h.nodes`) an
optimal nonnegative `θ'` satisfying the PRS inequality (Eq. (5.2)). -/
theorem ecut_prs_theta_dominates [Fintype ι] {μ : ι → ℝ} (hμ : ∀ i, 0 ≤ μ i) {f Q : ℝ}
    {m : ℕ} {π : Finset (List ι)} (hπ : IsPathPartition μ f Q Finset.univ m π)
    {h : PartialRoute ι} {v : ι} (hv : v ∈ h.nodes) {Ph : ℝ} (hPh : 0 ≤ Ph)
    {W : (Sym2 (Option ι) → ℝ) → ℝ} (hW : IsPartialRouteActivation μ f Q h W)
    {θ : ι → ℝ} (hθ : ∀ i, 0 ≤ θ i)
    (hecut : SatisfiesECut h.edgeSet h.nodes 1 Ph (partitionEdgeFlow π) θ) :
    ∃ θ' : ι → ℝ, (∀ i, 0 ≤ θ' i) ∧
      SatisfiesPartialRouteSplit h Ph W v (partitionEdgeFlow π) θ' ∧
      ∑ i ∈ h.nodes, θ' i ≤ ∑ i ∈ h.nodes, θ i := by
  obtain ⟨θ', hθ', hprs', hsum'⟩ := exists_theta_eq_prs_min hv Ph W (partitionEdgeFlow π)
  exact ⟨θ', hθ', hprs', hsum' ▸ (ecut_prs_dominates hμ hπ hPh hW).trans
    (sum_ge_ecut_min hθ hecut)⟩

/-- **Strict inequality witness (Theorem 5, part 3)**: on `Fin 2` with partial route
`h = ({0}, {1}, {0})` (`comps = [{1}]`), `Ph > 0`, and single-route partition `{[0, 1]}` (not
containing `[1]`), the E-cut minimum equals `Ph > 0` while the PRS minimum equals `0`. -/
theorem ecut_prs_strict_witness {μ : Fin 2 → ℝ} {f Q : ℝ} (hcap : μ 0 + μ 1 ≤ f * Q)
    {Ph : ℝ} (hPh : 0 < Ph) {W : (Sym2 (Option (Fin 2)) → ℝ) → ℝ} :
    let h : PartialRoute (Fin 2) :=
      { comps := [{1}], comps_ne_nil := List.cons_ne_nil _ _,
        nonempty_of_mem := fun _ hU ↦ (List.mem_singleton.mp hU) ▸ ⟨1, by simp⟩,
        pairwise_disjoint := List.pairwise_singleton _ _,
        consec_unstructured := fun _ hj _ ↦ by simp at hj }
    IsPartialRouteActivation μ f Q h W →
    IsPathPartition μ f Q Finset.univ 1 {[0, 1]} ∧
      max 0 (Ph * ((∑ e ∈ h.edgeSet, partitionEdgeFlow {[0, 1]} e) - (h.nodes.card : ℝ) + 2)) =
        Ph ∧ max 0 (Ph * W (partitionEdgeFlow {[0, 1]})) = 0 ∧ 0 < Ph := by
  intro h hW
  have hπ : IsPathPartition μ f Q Finset.univ 1 {[0, 1]} := by
    refine ⟨Finset.card_singleton _, fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_, fun i ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hp]; refine ⟨List.cons_ne_nil _ _, by decide, ?_⟩
      have hpn : pathNodes ([0, 1] : List (Fin 2)) = {0, 1} := by ext x; fin_cases x <;> simp
      rw [hpn, Finset.sum_pair (by decide)]; exact hcap
    · rw [Finset.mem_coe, Finset.mem_singleton] at hp₁ hp₂; exact absurd (hp₁.trans hp₂.symm) hne
    · simp only [Finset.mem_univ, Finset.mem_singleton, exists_eq_left, mem_pathNodes_iff,
        true_iff]; fin_cases i <;> simp
  have hnodes1 : h.nodes = {1} := by ext x; simp [h]
  have hno : ¬ ∃ p ∈ ({[0, 1]} : Finset (List (Fin 2))), h.adheres p := by
    rintro ⟨p, hp, hadh⟩; rw [Finset.mem_singleton.mp hp] at hadh
    have h0 : (0 : Fin 2) ∈ pathNodes ([0, 1] : List (Fin 2)) := by simp
    rw [(h.pathNodes_eq_of_adheres hadh).1, hnodes1, Finset.mem_singleton] at h0; contradiction
  refine ⟨hπ, ?_, max_eq_left (mul_nonpos_of_nonneg_of_nonpos hPh.le (hW.2 1 {[0, 1]} hπ hno)), hPh⟩
  rw [h.edgeSet_singleton (i := 1) rfl, Finset.sum_empty, hnodes1, Finset.card_singleton]
  have hval : Ph * (0 - ((1 : ℕ) : ℝ) + 2) = Ph := by norm_num
  rw [hval, max_eq_right hPh.le]

end Theorem5

/-! ### 5. Counterexamples to unguarded Theorem 5 validity -/

section Counterexamples

private def ceCostFun (u v : Option (Fin 3)) : ℝ :=
  if u = v then 0 else match u, v with
  | none, some 2 => 1 | some 2, none => 1 | some 0, some 1 => 0 | some 1, some 0 => 0 | _, _ => 10

private lemma ceCostFun_symm (u v : Option (Fin 3)) : ceCostFun u v = ceCostFun v u := by
  rcases u with _ | u <;> rcases v with _ | v <;>
    first | rfl | (try fin_cases u) <;> (try fin_cases v) <;> rfl

private noncomputable def ceCost : MetricCost (Fin 3) where
  cost := Sym2.lift ⟨ceCostFun, ceCostFun_symm⟩
  nonneg e := by induction e using Sym2.ind with | _ u v =>
    rcases u with _ | u <;> rcases v with _ | v <;>
      first | (try fin_cases u) <;> (try fin_cases v) <;> norm_num [ceCostFun]
  diag_zero u := by simp [ceCostFun]
  triangle u v w := by
    change ceCostFun u w ≤ ceCostFun u v + ceCostFun v w
    rcases u with _ | u <;> rcases v with _ | v <;> rcases w with _ | w <;>
      first | (try fin_cases u) <;> (try fin_cases v) <;> (try fin_cases w) <;> norm_num [ceCostFun]

private def cePartialRoute : PartialRoute (Fin 3) where
  comps := [{0, 1}, {2}]; comps_ne_nil := List.cons_ne_nil _ _
  nonempty_of_mem := fun _ hU ↦ by
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hU
    rcases hU with rfl | rfl <;> [exact ⟨0, by simp⟩; exact ⟨2, by simp⟩]
  pairwise_disjoint := by
    rw [List.pairwise_cons]; refine ⟨fun U hU ↦ ?_, List.pairwise_singleton _ _⟩
    rw [List.mem_singleton.mp hU]; decide
  consec_unstructured := fun j hj _ ↦ by
    have : j = 0 := by simp only [List.length_cons, List.length_nil] at hj; omega
    subst this; simp

private lemma cePartialRoute_nodes : cePartialRoute.nodes = Finset.univ := by
  ext x; fin_cases x <;> simp [cePartialRoute]

private lemma cePartialRoute_adheres_iff {p : List (Fin 3)} :
    cePartialRoute.adheres p →
      p = [0, 1, 2] ∨ p = [1, 0, 2] ∨ p = [2, 1, 0] ∨ p = [2, 0, 1] := by
  have hfwd : ∀ q : List (Fin 3), cePartialRoute.adheresOriented q →
      q = [0, 1, 2] ∨ q = [1, 0, 2] := by
    intro q ⟨segs, hflat, hlen, hseg⟩
    cases segs with | nil => simp [cePartialRoute] at hlen | cons s₀ tail =>
    cases tail with | nil => simp [cePartialRoute] at hlen | cons s₁ rest =>
    cases rest with | cons _ _ => simp [cePartialRoute] at hlen | nil =>
    have hs₀ := hseg 0 (by simp) (by simp [cePartialRoute])
    have hs₁ := hseg 1 (by simp) (by simp [cePartialRoute])
    simp only [cePartialRoute, List.getElem_cons_zero, List.getElem_cons_succ] at hs₀ hs₁
    rcases List.length_eq_one_iff.mp (by rw [← pathNodes_card_eq_length hs₁.2, hs₁.1,
      Finset.card_singleton]) with ⟨x₁, rfl⟩
    have hx₁ : x₁ = 2 := by
      have hm : x₁ ∈ pathNodes [x₁] := by simp
      rw [hs₁.1, Finset.mem_singleton] at hm; exact hm
    subst hx₁
    rcases List.length_eq_two.mp (by rw [← pathNodes_card_eq_length hs₀.2, hs₀.1]; decide) with
      ⟨a, b, rfl⟩
    have hab : a ≠ b := fun heq ↦ by
      subst heq; exact (List.nodup_cons.mp hs₀.2).1 List.mem_cons_self
    have ha : a ∈ ({0, 1} : Finset (Fin 3)) := by rw [← hs₀.1, mem_pathNodes_iff]; simp
    have hb : b ∈ ({0, 1} : Finset (Fin 3)) := by rw [← hs₀.1, mem_pathNodes_iff]; simp
    simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact absurd rfl hab | (left; simpa using hflat.symm) |
        (right; simpa using hflat.symm)
  intro hp; rcases hp with h | h
  · rcases hfwd p h with rfl | rfl <;> simp
  · rcases hfwd p.reverse h with hr | hr
    · exact Or.inr (Or.inr (Or.inl (by simpa using congrArg List.reverse hr)))
    · exact Or.inr (Or.inr (Or.inr (by simpa using congrArg List.reverse hr)))

private lemma pathEdges_021_subset_ce :
    pathEdges ([0, 2, 1] : List (Fin 3)) ⊆ cePartialRoute.edgeSet := by
  classical
  intro e he
  simp only [pathEdges_cons_cons, pathEdges_singleton, Finset.mem_insert,
    Finset.notMem_empty, or_false] at he
  rw [cePartialRoute.mem_edgeSet_iff]
  rcases he with rfl | rfl
  · exact Or.inr ⟨0, by simp [cePartialRoute], 0, by simp [cePartialRoute],
      2, by simp [cePartialRoute], rfl⟩
  · exact Or.inr ⟨0, by simp [cePartialRoute], 1, by simp [cePartialRoute],
      2, by simp [cePartialRoute], Sym2.eq_swap⟩

/-- Explicit counterexample showing `partialRoute_adheres_of_edgeSet` fails without
`NoBoundaryAdjacentUnstructured`: for `comps = [{0, 1}, {2}]`, `p = [0, 2, 1]` visits all nodes
of `h` using only edges in `h.edgeSet`, yet does not adhere to `h`. -/
theorem partialRoute_adheres_of_edgeSet_counterexample :
    ∃ (h : PartialRoute (Fin 3)) (p : List (Fin 3)),
      pathNodes p = h.nodes ∧ p.Nodup ∧ pathEdges p ⊆ h.edgeSet ∧ ¬ h.adheres p := by
  refine ⟨cePartialRoute, [0, 2, 1], ?_, by decide, pathEdges_021_subset_ce, ?_⟩
  · rw [cePartialRoute_nodes]; ext x; fin_cases x <;> simp
  · intro hadh; rcases cePartialRoute_adheres_iff hadh with h1 | h2 | h3 | h4 <;> contradiction

private lemma orProceed_dirac (c : MetricCost (Fin 3)) (bF bP : ℝ) (Q : ℕ)
    (d : Fin 3 → ℕ) (v : Fin 3) (rest : List (Fin 3)) (q : ℕ) :
    orProceed c bF bP Q (fun i ↦ MeasureTheory.Measure.dirac (d i)) v rest q =
      failureCost c bF v * (failureTrips Q (d v) q : ℝ) +
        orCostToGo c bF bP Q (fun i ↦ MeasureTheory.Measure.dirac (d i)) (some v) rest
          (residualAfter Q (d v) q) := by
  rw [orProceed_def]
  have hterm : ∀ s : ℕ, (failureCost c bF v * (failureTrips Q s q : ℝ) +
      orCostToGo c bF bP Q (fun i ↦ MeasureTheory.Measure.dirac (d i)) (some v) rest
        (residualAfter Q s q)) * (MeasureTheory.Measure.dirac (d v)).real {s} =
      if s = d v then failureCost c bF v * (failureTrips Q (d v) q : ℝ) +
        orCostToGo c bF bP Q (fun i ↦ MeasureTheory.Measure.dirac (d i)) (some v) rest
          (residualAfter Q (d v) q) else 0 := fun s ↦ by
    by_cases hs : s = d v
    · subst hs; simp [MeasureTheory.Measure.real]
    · simp [MeasureTheory.Measure.real, MeasureTheory.Measure.dirac_apply' _
        (MeasurableSet.singleton s), hs]
  simp_rw [hterm]; exact tsum_ite_eq (d v) _

private def ceDemands : Fin 3 → ℕ | 0 => 2 | 1 => 2 | 2 => 1
private noncomputable def ceMeasures : Fin 3 → MeasureTheory.Measure ℕ :=
  fun i ↦ MeasureTheory.Measure.dirac (ceDemands i)
private def ceMu : Fin 3 → ℝ := fun i ↦ (ceDemands i : ℝ)

private lemma ce_orOriented_eval (a b c' : Fin 3) :
    orOrientedRecourse ceCost 0 0 2 ceMeasures [a, b, c'] =
      failureCost ceCost 0 a * (failureTrips 2 (ceDemands a) 2 : ℝ) +
        min (failureCost ceCost 0 b *
              (failureTrips 2 (ceDemands b) (residualAfter 2 (ceDemands a) 2) : ℝ) +
            min (failureCost ceCost 0 c' * (failureTrips 2 (ceDemands c')
                  (residualAfter 2 (ceDemands b) (residualAfter 2 (ceDemands a) 2)) : ℝ))
              (preventiveCost ceCost 0 (some b) (some c') +
                failureCost ceCost 0 c' * (failureTrips 2 (ceDemands c') 2 : ℝ)))
          (preventiveCost ceCost 0 (some a) (some b) +
            (failureCost ceCost 0 b * (failureTrips 2 (ceDemands b) 2 : ℝ) +
              min (failureCost ceCost 0 c' *
                  (failureTrips 2 (ceDemands c') (residualAfter 2 (ceDemands b) 2) : ℝ))
                (preventiveCost ceCost 0 (some b) (some c') +
                  failureCost ceCost 0 c' * (failureTrips 2 (ceDemands c') 2 : ℝ)))) := by
  rw [orOrientedRecourse_def, orCostToGo_full ceCost 0 le_rfl 2]
  change orProceed ceCost 0 0 2 (fun i ↦ MeasureTheory.Measure.dirac (ceDemands i)) a [b, c'] 2 = _
  rw [orProceed_dirac, orCostToGo_cons, orProceed_dirac, orProceed_dirac, orCostToGo_cons,
    orProceed_dirac, orProceed_dirac, orCostToGo_nil, orCostToGo_nil, orCostToGo_cons,
    orProceed_dirac, orProceed_dirac, orCostToGo_nil, orCostToGo_nil]; simp only [add_zero]

private lemma ce_orRecourse_adheres {p : List (Fin 3)} (hp : cePartialRoute.adheres p) :
    orRecourse ceCost 0 0 2 ceMeasures p = 21 := by
  have hev : ∀ x y : Fin 3, (x = 0 ∧ y = 1) ∨ (x = 1 ∧ y = 0) →
      orRecourse ceCost 0 0 2 ceMeasures [x, y, 2] = 21 := fun x y h ↦ by
    rcases h with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      simp only [orRecourse_def, show ([0, 1, 2] : List (Fin 3)).reverse = [2, 1, 0] from rfl,
        show ([1, 0, 2] : List (Fin 3)).reverse = [2, 0, 1] from rfl] <;>
      rw [ce_orOriented_eval, ce_orOriented_eval] <;>
      norm_num [ceDemands, failureCost_def, preventiveCost_def, ceCost, ceCostFun, failureTrips_def,
        residualAfter_def]
  rcases cePartialRoute_adheres_iff hp with rfl | rfl | rfl | rfl
  · exact hev 0 1 (Or.inl ⟨rfl, rfl⟩)
  · exact hev 1 0 (Or.inr ⟨rfl, rfl⟩)
  · rw [show ([2, 1, 0] : List (Fin 3)) = [0, 1, 2].reverse from rfl, orRecourse_reverse]
    exact hev 0 1 (Or.inl ⟨rfl, rfl⟩)
  · rw [show ([2, 0, 1] : List (Fin 3)) = [1, 0, 2].reverse from rfl, orRecourse_reverse]
    exact hev 1 0 (Or.inr ⟨rfl, rfl⟩)

/-- **Counterexample to unguarded Theorem 5 validity**: on a genuine 3-customer OR-recourse VRPSD
instance satisfying all standing assumptions (positive demands, `IsSuperadditive`, `0 ≤ Ph`, and
`∀ p, h.adheres p → Ph ≤ orRecourse ... p`), omitting `NoBoundaryAdjacentUnstructured` makes
`IsValidECutSpec` false (here `comps = [{0, 1}, {2}]`, `Ph = 21`, while `[0, 2, 1]` uses only
edges of `h.edgeSet` and has OR recourse `≤ 2`). -/
theorem thm_ecut_prs_validity_counterexample :
    ∃ (c : MetricCost (Fin 3)) (ν : Fin 3 → MeasureTheory.Measure ℕ) (μ : Fin 3 → ℝ)
      (f : ℝ) (Q : ℕ) (h : PartialRoute (Fin 3)) (Ph : ℝ),
      0 < f ∧ 0 < Q ∧ (∀ i, 0 < μ i) ∧ 0 < f * (Q : ℝ) ∧ (∀ i, μ i ≤ f * (Q : ℝ)) ∧
      (∀ i, MeasureTheory.IsProbabilityMeasure (ν i)) ∧
      (∀ i, MeasureTheory.Integrable (fun s : ℕ ↦ (s : ℝ)) (ν i)) ∧
      (∀ i, ∫ s : ℕ, (s : ℝ) ∂(ν i) = μ i) ∧
      IsSuperadditive μ f (Q : ℝ) (orRecourse c 0 0 Q ν) ∧ 0 ≤ Ph ∧
      (∀ p, h.adheres p → IsFeasiblePath μ f (Q : ℝ) p → Ph ≤ orRecourse c 0 0 Q ν p) ∧
      ¬ IsValidECutSpec (orRecourse c 0 0 Q ν) μ f (Q : ℝ) h.nodes h.edgeSet 1 Ph := by
  classical
  refine ⟨ceCost, ceMeasures, ceMu, 3, 2, cePartialRoute, 21,
    by norm_num, by decide,
    fun i ↦ by fin_cases i <;> norm_num [ceMu, ceDemands], by norm_num,
    fun i ↦ by fin_cases i <;> norm_num [ceMu, ceDemands],
    fun i ↦ by dsimp only [ceMeasures]; infer_instance,
    fun i ↦ by dsimp only [ceMeasures]; exact MeasureTheory.integrable_dirac (by simp),
    fun i ↦ by
      dsimp only [ceMeasures, ceMu]
      exact MeasureTheory.integral_dirac' _ (ceDemands i)
        (Measurable.of_discrete.stronglyMeasurable),
    orRecourse_isSuperadditive ceCost le_rfl le_rfl (by norm_num)
      (fun i ↦ MeasureTheory.integrable_dirac (by simp)) ceMu 3,
    by norm_num, fun p hp _ ↦ by rw [ce_orRecourse_adheres hp], ?_⟩
  intro hspec; rcases hspec with ⟨_, _, _, _, hL⟩
  have hp021 : IsFeasiblePath ceMu 3 (2 : ℝ) [0, 2, 1] := by
    refine ⟨List.cons_ne_nil _ _, by decide, ?_⟩
    rw [show pathNodes ([0, 2, 1] : List (Fin 3)) = Finset.univ by ext x; fin_cases x <;> simp,
      Fin.sum_univ_three]; norm_num [ceMu, ceDemands]
  have hpart : IsPathPartition ceMu 3 (2 : ℝ) cePartialRoute.nodes 1 {[0, 2, 1]} :=
    ⟨Finset.card_singleton _, fun p hp ↦ (Finset.mem_singleton.mp hp) ▸ hp021,
      fun p₁ hp₁ p₂ hp₂ hne ↦ absurd ((Finset.mem_singleton.mp hp₁).trans
        (Finset.mem_singleton.mp hp₂).symm) hne, fun i ↦ by
      rw [cePartialRoute_nodes]
      simp only [Finset.mem_univ, Finset.mem_singleton, exists_eq_left, mem_pathNodes_iff,
        true_iff]; fin_cases i <;> simp⟩
  have hmin_le := minRecoursePartitionEdges_le_of_isPathPartition
    (Qfn := orRecourse ceCost 0 0 2 ceMeasures) hpart
    (fun p hp ↦ (Finset.mem_singleton.mp hp) ▸ pathEdges_021_subset_ce)
  rw [Finset.sum_singleton] at hmin_le
  have h21_le := WithTop.coe_le_coe.mp (hL.trans hmin_le)
  have h021_le : orRecourse ceCost 0 0 2 ceMeasures [0, 2, 1] ≤ 2 := by
    have hfwd : orOrientedRecourse ceCost 0 0 2 ceMeasures [0, 2, 1] = 2 := by
      rw [ce_orOriented_eval]; norm_num [ceDemands, failureCost_def, preventiveCost_def, ceCost,
        ceCostFun, failureTrips_def, residualAfter_def]
    rw [orRecourse_def, ← hfwd]; exact min_le_left _ _
  linarith

end Counterexamples

/-! ### 6. Remark 4: Compounding of individual-variable cuts versus aggregated E-cuts -/

section Remark5

/-- Recourse functional on `Fin 2` modeling the Remark 4 example:
`Q([1]) = 1` and `Q([0, 1]) = Q([1, 0]) = 2` (matching 1-indexed `p = (2)`, `p' = (1, 2)` with
`Q_p = 1`, `Q_{p'} = 2`). -/
@[expose] def remark5Qfn (p : List (Fin 2)) : ℝ :=
  if p = [1] then 1 else if p = [0, 1] ∨ p = [1, 0] then 2 else 0

lemma remark5Qfn_def (p : List (Fin 2)) :
    remark5Qfn p = if p = [1] then 1 else if p = [0, 1] ∨ p = [1, 0] then 2 else 0 := rfl

@[simp] lemma remark5Qfn_singleton_one : remark5Qfn [1] = 1 := by simp [remark5Qfn_def]
@[simp] lemma remark5Qfn_pair_01 : remark5Qfn [0, 1] = 2 := by simp [remark5Qfn_def]

/-- At the route `x = partitionEdgeFlow {[0, 1]}`, both the P-cut for `p = [1]` and the P-cut for
`p' = [0, 1]` are active, reducing to `1 ≤ θ 1` and `2 ≤ θ 0 + θ 1`. -/
theorem remark5_pCut_active (θ : Fin 2 → ℝ) :
    let x := partitionEdgeFlow ({[0, 1]} : Finset (List (Fin 2)))
    (SatisfiesPCut remark5Qfn [1] x θ ↔ 1 ≤ θ 1) ∧
    (SatisfiesPCut remark5Qfn [0, 1] x θ ↔ 2 ≤ θ 0 + θ 1) ∧
    (SatisfiesECut ∅ {1} 1 1 x θ ↔ 1 ≤ θ 1) ∧
    (SatisfiesECut {s(some 0, some 1)} {0, 1} 1 2 x θ ↔ 2 ≤ θ 0 + θ 1) := by
  classical
  intro x
  have hpart : IsPathPartition (fun _ : Fin 2 ↦ (1 : ℝ)) 1 2 Finset.univ 1 {[0, 1]} := by
    refine ⟨Finset.card_singleton _, fun p hp ↦ ?_, fun p₁ hp₁ p₂ hp₂ hne ↦ ?_, fun i ↦ ?_⟩
    · rw [Finset.mem_singleton.mp hp]; refine ⟨List.cons_ne_nil _ _, by decide, ?_⟩
      have hpn : pathNodes ([0, 1] : List (Fin 2)) = {0, 1} := by ext z; fin_cases z <;> simp
      rw [hpn, Finset.sum_pair (by decide)]; norm_num
    · rw [Finset.mem_coe, Finset.mem_singleton] at hp₁ hp₂; exact absurd (hp₁.trans hp₂.symm) hne
    · simp only [Finset.mem_univ, Finset.mem_singleton, exists_eq_left, mem_pathNodes_iff,
        true_iff]; fin_cases i <;> simp
  have hx_edge : x s(some 0, some 1) = 1 := by
    have hpf := pathFlow_partitionEdgeFlow_eq_of_infix hpart (p' := [0, 1]) (List.cons_ne_nil _ _)
      (by decide) ⟨[0, 1], Finset.mem_singleton_self _, Or.inl List.infix_rfl⟩
    rw [pathFlow_cons_cons, pathFlow_singleton, add_zero] at hpf; norm_num at hpf; exact hpf
  have hsum_01 : ∑ i ∈ ({0, 1} : Finset (Fin 2)), θ i = θ 0 + θ 1 := Finset.sum_pair (by decide)
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [satisfiesPCut_def, remark5Qfn_singleton_one, pathNodes_singleton, Finset.sum_singleton,
      Finset.card_singleton, pathFlow_singleton]; norm_num
  · rw [satisfiesPCut_def, remark5Qfn_pair_01,
      show pathNodes ([0, 1] : List (Fin 2)) = {0, 1} by ext i; fin_cases i <;> simp,
      hsum_01, Finset.card_pair (by decide), pathFlow_cons_cons, pathFlow_singleton, hx_edge]
    norm_num
  · rw [satisfiesECut_def, Finset.sum_empty, Finset.sum_singleton, Finset.card_singleton]; norm_num
  · rw [satisfiesECut_def, Finset.sum_singleton, hx_edge, hsum_01, Finset.card_pair (by decide)]
    norm_num

/-- **Remark 4 (compounding of individual-variable cuts)**: if the active P-cuts for `[1]` and
`[0, 1]` were indexed onto individual variables as `θ 1 ≥ 1` and `θ 0 ≥ 2`, their sum would force
`θ 0 + θ 1 ≥ 3 > 2 = remark5Qfn [0, 1]`. -/
theorem remark5_individual_cuts_overestimate {θ : Fin 2 → ℝ} (h1 : 1 ≤ θ 1) (h0 : 2 ≤ θ 0) :
    remark5Qfn [0, 1] < θ 0 + θ 1 ∧ 3 ≤ θ 0 + θ 1 := by
  rw [remark5Qfn_pair_01]; exact ⟨by linarith, by linarith⟩

/-- **Remark 4 (aggregated E-cuts remain tight)**: the aggregated E-cuts `θ 1 ≥ 1` and
`θ 0 + θ 1 ≥ 2` are jointly satisfied at `x = partitionEdgeFlow {[0, 1]}` by `θ = (1, 1)`, achieving
the exact true recourse cost `θ 0 + θ 1 = 2 = remark5Qfn [0, 1]`. -/
theorem remark5_aggregated_ecuts_tight :
    let x := partitionEdgeFlow ({[0, 1]} : Finset (List (Fin 2)))
    let θ : Fin 2 → ℝ := fun _ ↦ 1
    (∀ i, 0 ≤ θ i) ∧ SatisfiesPCut remark5Qfn [1] x θ ∧ SatisfiesPCut remark5Qfn [0, 1] x θ ∧
      SatisfiesECut ∅ {1} 1 1 x θ ∧ SatisfiesECut {s(some 0, some 1)} {0, 1} 1 2 x θ ∧
      ∑ i : Fin 2, θ i = remark5Qfn [0, 1] := by
  intro x θ; have hact := remark5_pCut_active θ; dsimp only at hact
  refine ⟨fun _ ↦ by norm_num, hact.1.mpr (by norm_num [θ]), hact.2.1.mpr (by norm_num [θ]),
    hact.2.2.1.mpr (by norm_num [θ]), hact.2.2.2.mpr (by norm_num [θ]), ?_⟩
  rw [Fin.sum_univ_two, remark5Qfn_pair_01]; norm_num [θ]

end Remark5

attribute [nolint defsWithUnderscore] PartialRoute.comps PartialRoute.nodes
  PartialRoute.isFullyStructured PartialRoute.edgeSet PartialRoute.adheresOriented
  PartialRoute.adheres PartialRoute.NoBoundaryAdjacentUnstructured IsPartialRouteActivation
  partialRouteActivation SatisfiesPartialRouteSplit remark5Qfn

end Papers.arxiv_2508_05877
