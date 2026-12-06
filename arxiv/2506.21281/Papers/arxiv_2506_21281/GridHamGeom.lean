module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Denise Graafsma, Bodo Manthey, Alexander
   Skopalik, "Playing Snake on a Graph", arXiv:2506.21281, https://arxiv.org/abs/2506.21281.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_21281.GridHamCompile
import CslibFrontier.Computability.Complexity.Problems.Graph.OrthogonalDrawing.Routes
import CslibFrontier.Foundations.Geometry.Orthogonal.Subdivision
import CslibFrontier.Logics.Propositional.CNF.Occurrence
import Mathlib.Data.List.GetD
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Geometric Separation and Degree Bounds for `toUnitGrid`

This module proves the geometric and graph-theoretic invariants of the macrocell compiler
`toUnitGrid : CNF ℕ → UnitGridGraph`:
- subdivision exactness and endpoint orientation for every compiled edge (`compiledRoute_props`);
- pairwise disjointness of all vertex and interior route macrocells (`compiled_cells_disjoint`);
- distinct cardinal exit sides at every vertex (`compiled_exit_sides_distinct`) and incidence
  degree bounds `[1..3]` (`vertexActSide_bounds`);
- border-port symmetry between adjacent macrocells (`rotCell_opp_port`).

## Main results

* `Papers.arxiv_2506_21281.compiledEdges_length`, `Papers.arxiv_2506_21281.compiledRoute_props`:
  exact indexing and geometric specification of every compiled edge record.
* `Papers.arxiv_2506_21281.compiled_cells_disjoint`,
  `Papers.arxiv_2506_21281.compiled_exit_sides_distinct`,
  `Papers.arxiv_2506_21281.vertexActSide_bounds`: cell separation and degree bounds.
* `Papers.arxiv_2506_21281.rotCell_opp_port`: border-port matching across opposite sides.
-/

public section

namespace Papers.arxiv_2506_21281

open Cslib.Logic.PL Cslib.Logic.PL.CNF Cslib.Complexity Cslib.Orthogonal

/-! ### Section 1: Compiled Route Properties, Cell Disjointness, and Degree Bounds -/

private theorem consecutivePairs_reverse (r : List (ℤ × ℤ)) :
    r.reverse.consecutivePairs = (r.consecutivePairs.map Prod.swap).reverse := by
  induction r with
  | nil => rfl
  | cons a t ih =>
    cases t with
    | nil => rfl
    | cons b t' =>
      have h1 : ((a :: b :: t').reverse).consecutivePairs =
          (b :: t').reverse.consecutivePairs ++ [(b, a)] := by
        rw [List.reverse_cons]
        have hlast : (b :: t').reverse.getLast? = some b := by
          rw [List.getLast?_reverse]; rfl
        have hjoin := consecutivePairs_join hlast (r := [b, a]) (by rfl)
        simpa [List.consecutivePairs] using hjoin
      rw [h1, ih]
      simp [List.consecutivePairs, List.map_cons, List.reverse_cons]

private theorem support_reverse (r : List (ℤ × ℤ)) : support r.reverse = support r := by
  ext p
  simp only [support, Set.mem_ofPred_eq, List.mem_reverse, consecutivePairs_reverse, List.mem_map]
  constructor
  · rintro (⟨a, ha, rfl⟩ | ⟨e, ⟨f, hf, rfl⟩, hp⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · refine Or.inr ⟨f, hf, ?_⟩
      simpa only [Cslib.Orthogonal.segment, Prod.fst_swap, Prod.snd_swap, segment_symm] using hp
  · rintro (⟨a, ha, rfl⟩ | ⟨f, hf, hp⟩)
    · exact Or.inl ⟨a, ha, rfl⟩
    · refine Or.inr ⟨f.swap, ⟨f, hf, rfl⟩, ?_⟩
      simpa only [Cslib.Orthogonal.segment, Prod.fst_swap, Prod.snd_swap, segment_symm] using hp

private theorem midpoint_mem_segment_not_realPoint {a b : ℤ × ℤ} (h : intGridGraph.Adj a b) :
    ∃ m : ℝ × ℝ, m ∈ Cslib.Orthogonal.segment a b ∧ ∀ z : ℤ × ℤ, m ≠ realPoint z := by
  refine ⟨(1 / 2 : ℝ) • realPoint a + (1 / 2 : ℝ) • realPoint b,
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, rfl⟩, fun z hz => ?_⟩
  change (a.1 - b.1).natAbs + (a.2 - b.2).natAbs = 1 at h
  simp only [realPoint, Prod.smul_mk, smul_eq_mul, Prod.mk_add_mk, Prod.mk.injEq] at hz
  have hx : (2 * z.1 : ℤ) = a.1 + b.1 := by exact_mod_cast (by linarith : (2 * z.1 : ℝ) = a.1 + b.1)
  have hy : (2 * z.2 : ℤ) = a.2 + b.2 := by exact_mod_cast (by linarith : (2 * z.2 : ℝ) = a.2 + b.2)
  omega

/-- Length of `compiledEdges φ` matches `(SAT.incidenceGraph ψ).edges.length`. -/
theorem compiledEdges_length (φ : CNF ℕ) :
    (compiledEdges φ).length =
      (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length := by
  exact compiledEdges_length_eq φ

/-- Full geometric and indexing specification of each compiled edge record
`(compiledEdges φ)[i]`. -/
theorem compiledRoute_props (φ : CNF ℕ) (i : ℕ)
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length) :
    let inst := toConnectedPlanarThreeSAT φ
    let ψ := inst.formula
    let G := SAT.incidenceGraph ψ
    let d := inst.drawing
    let e := (compiledEdges φ)[i]'(by rwa [compiledEdges_length])
    e.1 = G.edges[i]'hi ∧
    e.1.1 < ψ.distinctVars.length ∧
    ψ.distinctVars.length ≤ e.1.2 ∧
    e.1.2 < G.vertices.length ∧
    e.2.1 = ((Cslib.Logic.PL.occurrences ψ)[i]'(by
      simpa [SAT.incidenceGraph] using hi)).lit.2 ∧
    e.2.2.1 = (bfsSpanningTree G).2.contains i ∧
    e.2.2.2.Nodup ∧
    2 ≤ e.2.2.2.length ∧
    e.2.2.2.head? = some (Graph.drawingPosition G d e.1.1) ∧
    e.2.2.2.getLast? = some (Graph.drawingPosition G d e.1.2) ∧
    (∀ seg ∈ e.2.2.2.consecutivePairs, intGridGraph.Adj seg.1 seg.2) ∧
    support e.2.2.2 = support (d.2.getD i []) := by
  have ⟨_, _, _, hd, hfits, _, _⟩ := toConnectedPlanarThreeSAT_props φ
  set inst := toConnectedPlanarThreeSAT φ
  set ψ := inst.formula
  set G := SAT.incidenceGraph ψ
  set d := inst.drawing
  have hget : (compiledEdges φ)[i]'(by rwa [compiledEdges_length]) =
      let u := (G.edges[i]'hi).1
      let c := (G.edges[i]'hi).2
      let posU := Graph.drawingPosition G d u
      let raw := subdivideWithin (routeBudget φ) (d.2.getD i [])
      let rt := if raw.head? == some posU then raw else raw.reverse
      let pol := ((Cslib.Logic.PL.occurrences ψ).getD i ⟨0, 0, (0, false)⟩).lit.2
      let inT := (bfsSpanningTree G).2.contains i
      ((u, c), (pol, inT, rt)) := by
    exact compiledEdges_getElem φ hi
  have hbipart := SAT.incidenceGraph_bipartite (List.getElem_mem hi)
  have hvlen : G.vertices.length = ψ.distinctVars.length + ψ.length := by
    simp [G, SAT.incidenceGraph]
  have hocc_lt : i < (Cslib.Logic.PL.occurrences ψ).length := by
    simpa [G, SAT.incidenceGraph] using hi
  have hpol_eq : ((Cslib.Logic.PL.occurrences ψ).getD i ⟨0, 0, (0, false)⟩).lit.2 =
      ((Cslib.Logic.PL.occurrences ψ)[i]'hocc_lt).lit.2 := by
    rw [List.getD_eq_getElem _ _ hocc_lt]
  set r := d.2.getD i []
  have hr_mem : r ∈ d.2 := by
    have hlt2 : i < d.2.length := by rw [hd.edgeCount]; exact hi
    rw [show r = d.2[i]'hlt2 from List.getD_eq_getElem _ _ hlt2]
    exact List.getElem_mem hlt2
  have horth : IsOrthogonal r := hd.orthogonal i hi
  have hsimp : IsSimple r := hd.simple i hi
  have hsub_eq : subdivideWithin (routeBudget φ) r = subdivide r := by
    apply subdivideWithin_eq_subdivide horth
    intro seg hseg
    have h1 := hfits.2 r hr_mem seg.1 (List.of_mem_zip hseg).1
    have h2 := hfits.2 r hr_mem seg.2 (List.mem_of_mem_tail (List.of_mem_zip hseg).2)
    dsimp only [Cslib.Orthogonal.length]; rw [routeBudget_eq]
    omega
  set raw := subdivide r
  have hraw_nd : raw.Nodup := subdivide_nodup horth hsimp
  have hraw_hd : raw.head? = r.head? := subdivide_head r
  have hraw_last : raw.getLast? = r.getLast? := subdivide_last horth
  have hraw_sup : support raw = support r := support_subdivide horth
  have hraw_unit : ∀ seg ∈ raw.consecutivePairs, intGridGraph.Adj seg.1 seg.2 := fun seg hseg => by
    have hlen1 := subdivide_unit horth hseg
    unfold Cslib.Orthogonal.length at hlen1
    change (seg.1.1 - seg.2.1).natAbs + (seg.1.2 - seg.2.2).natAbs = 1
    omega
  have hend := hd.endpoints i hi
  have hne_pos : Graph.drawingPosition G d (G.edges[i]'hi).1 ≠
      Graph.drawingPosition G d (G.edges[i]'hi).2 := fun hEq => by
    have hv1 : (G.edges[i]'hi).1 ∈ G.vertices := (hd.endpointsDeclared _ (List.getElem_mem hi)).1
    have hv2 : (G.edges[i]'hi).2 ∈ G.vertices := (hd.endpointsDeclared _ (List.getElem_mem hi)).2
    exact hd.loopless _ (List.getElem_mem hi)
      (Graph.OrthogonalDrawing.drawingPosition_injOn hd hv1 hv2 hEq)
  set posU := Graph.drawingPosition G d (G.edges[i]'hi).1
  set posC := Graph.drawingPosition G d (G.edges[i]'hi).2
  set rt := if raw.head? == some posU then raw else raw.reverse
  have hrt_props : rt.Nodup ∧ 2 ≤ rt.length ∧ rt.head? = some posU ∧ rt.getLast? = some posC ∧
      (∀ seg ∈ rt.consecutivePairs, intGridGraph.Adj seg.1 seg.2) ∧ support rt = support r := by
    rcases hend with ⟨hhd, hlast⟩ | ⟨hhd, hlast⟩
    · have hcond : (raw.head? == some posU) = true := by rw [hraw_hd, hhd]; simp
      have hrteq : rt = raw := by simp [rt, hcond]
      rw [hrteq]
      have hlen2 : 2 ≤ raw.length := by
        cases hraw : raw with
        | nil => rw [hraw] at hraw_hd; rw [hhd] at hraw_hd; simp at hraw_hd
        | cons a t =>
          cases t with
          | nil =>
            rw [hraw] at hraw_hd hraw_last
            rw [hhd] at hraw_hd; rw [hlast] at hraw_last
            simp only [List.head?_cons, List.getLast?_singleton,
              Option.some.injEq] at hraw_hd hraw_last
            exact absurd (hraw_hd.symm.trans hraw_last) hne_pos
          | cons b t' => simp
      exact ⟨hraw_nd, hlen2, hraw_hd.trans hhd, hraw_last.trans hlast, hraw_unit, hraw_sup⟩
    · have hcond : (raw.head? == some posU) = false := by
        rw [hraw_hd, hhd, beq_eq_false_iff_ne]
        intro hEq; exact hne_pos (Option.some.inj hEq).symm
      have hrteq : rt = raw.reverse := by simp [rt, hcond]
      rw [hrteq]
      have hrev_hd : raw.reverse.head? = some posU := by rw [List.head?_reverse, hraw_last, hlast]
      have hrev_last : raw.reverse.getLast? = some posC := by
        rw [List.getLast?_reverse, hraw_hd, hhd]
      have hlen2 : 2 ≤ raw.reverse.length := by
        cases hrev : raw.reverse with
        | nil => rw [hrev] at hrev_hd; simp at hrev_hd
        | cons a t =>
          cases t with
          | nil =>
            rw [hrev] at hrev_hd hrev_last
            simp only [List.head?_cons, List.getLast?_singleton,
              Option.some.injEq] at hrev_hd hrev_last
            exact absurd (hrev_hd.symm.trans hrev_last) hne_pos
          | cons b t' => simp
      refine ⟨List.nodup_reverse.mpr hraw_nd, hlen2, hrev_hd, hrev_last, ?_,
        (support_reverse raw).trans hraw_sup⟩
      intro seg hseg
      rw [consecutivePairs_reverse, List.mem_reverse, List.mem_map] at hseg
      rcases hseg with ⟨f, hf, rfl⟩
      exact intGridGraph.symm.symm _ _ (hraw_unit f hf)
  dsimp only
  rw [hget]
  dsimp only
  rw [hsub_eq, hpol_eq]
  have hc_lt : (G.edges[i]'hi).2 < G.vertices.length := by omega
  exact ⟨rfl, hbipart.1, hbipart.2.1, hc_lt, rfl, rfl, hrt_props.1, hrt_props.2.1,
    hrt_props.2.2.1, hrt_props.2.2.2.1, hrt_props.2.2.2.2.1, hrt_props.2.2.2.2.2⟩

/-- All vertex macrocells and all interior route macrocells occupy pairwise distinct grid cells. -/
theorem compiled_cells_disjoint (φ : CNF ℕ) :
    let inst := toConnectedPlanarThreeSAT φ
    let ψ := inst.formula
    let G := SAT.incidenceGraph ψ
    let d := inst.drawing
    (G.vertices.map (Graph.drawingPosition G d)).Nodup ∧
    (∀ (i : ℕ) (hi : i < G.edges.length),
      let rt := ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2
      ∀ p ∈ rt.tail.dropLast,
        (∀ v ∈ G.vertices, p ≠ Graph.drawingPosition G d v) ∧
        (∀ (j : ℕ) (hj : j < G.edges.length), i ≠ j →
          p ∉ (((compiledEdges φ)[j]'(by rwa [compiledEdges_length])).2.2.2).tail.dropLast)) := by
  have ⟨_, _, _, hd, _, _, _⟩ := toConnectedPlanarThreeSAT_props φ
  set inst := toConnectedPlanarThreeSAT φ
  set ψ := inst.formula
  set G := SAT.incidenceGraph ψ
  set d := inst.drawing
  have hpos_nd : (G.vertices.map (Graph.drawingPosition G d)).Nodup :=
    hd.labelsNodup.map_on fun u hu v hv hEq =>
      Graph.OrthogonalDrawing.drawingPosition_injOn hd hu hv hEq
  have hmem_int_ne_ends : ∀ (rt : List (ℤ × ℤ)) (a b p : ℤ × ℤ),
      rt.Nodup → 2 ≤ rt.length → rt.head? = some a → rt.getLast? = some b →
      p ∈ rt.tail.dropLast → p ∈ rt ∧ p ≠ a ∧ p ≠ b := by
    intro rt a b p hnd hlen hhd hlast hp
    cases rt with
    | nil => simp at hlen
    | cons x xs =>
      simp only [List.head?_cons, Option.some.injEq] at hhd; subst hhd
      cases xs with
      | nil => simp at hlen
      | cons y ys =>
        have hne : y :: ys ≠ [] := List.cons_ne_nil _ _
        rw [List.getLast?_cons_cons, List.getLast?_eq_some_getLast hne] at hlast
        have hlast_eq : (y :: ys).getLast hne = b := Option.some.inj hlast
        simp only [List.tail_cons] at hp
        have hdl := List.dropLast_append_getLast hne
        rw [hlast_eq] at hdl
        have hnd1 := List.nodup_cons.mp hnd
        have hnd2 := hnd1.2; rw [← hdl, List.nodup_append] at hnd2
        have hp_xs : p ∈ y :: ys := by rw [← hdl]; exact List.mem_append_left _ hp
        refine ⟨List.mem_cons_of_mem _ hp_xs, fun hEq => hnd1.1 (hEq ▸ hp_xs),
          fun hEq => hnd2.2.2 p hp b (List.mem_singleton_self b) hEq⟩
  have hnot_vert : ∀ (i : ℕ) (hi : i < G.edges.length),
      let rt := ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])).2.2.2
      ∀ p ∈ rt.tail.dropLast, ∀ v ∈ G.vertices, p ≠ Graph.drawingPosition G d v := by
    intro i hi rt p hp v hv hEq
    have hpr := compiledRoute_props φ i hi
    dsimp only at hpr
    rcases hmem_int_ne_ends rt _ _ p hpr.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.1
      hpr.2.2.2.2.2.2.2.2.1 hpr.2.2.2.2.2.2.2.2.2.1 hp with ⟨hp_rt, hneU, hneC⟩
    have hsup : realPoint (Graph.drawingPosition G d v) ∈ support (d.2.getD i []) := by
      rw [← hpr.2.2.2.2.2.2.2.2.2.2.2, ← hEq]
      exact Or.inl ⟨p, hp_rt, rfl⟩
    rcases hd.avoidsVertices i hi v hv hsup with rfl | rfl
    · exact hneU (by rw [hpr.1]; exact hEq)
    · exact hneC (by rw [hpr.1]; exact hEq)
  refine ⟨hpos_nd, fun i hi p hp => ⟨hnot_vert i hi p hp, fun j hj hij hpj => ?_⟩⟩
  have hpri := compiledRoute_props φ i hi
  have hprj := compiledRoute_props φ j hj
  dsimp only at hpri hprj
  have hpi := (hmem_int_ne_ends _ _ _ p hpri.2.2.2.2.2.2.1 hpri.2.2.2.2.2.2.2.1
    hpri.2.2.2.2.2.2.2.2.1 hpri.2.2.2.2.2.2.2.2.2.1 hp).1
  have hpj' := (hmem_int_ne_ends _ _ _ p hprj.2.2.2.2.2.2.1 hprj.2.2.2.2.2.2.2.1
    hprj.2.2.2.2.2.2.2.2.1 hprj.2.2.2.2.2.2.2.2.2.1 hpj).1
  have hsi : realPoint p ∈ support (d.2.getD i []) := by
    rw [← hpri.2.2.2.2.2.2.2.2.2.2.2]; exact Or.inl ⟨p, hpi, rfl⟩
  have hsj : realPoint p ∈ support (d.2.getD j []) := by
    rw [← hprj.2.2.2.2.2.2.2.2.2.2.2]; exact Or.inl ⟨p, hpj', rfl⟩
  obtain ⟨v, hv, _, _, hvEq⟩ := hd.contacts i hi j hj hij (realPoint p) hsi hsj
  exact hnot_vert i hi p hp v hv (realPoint_injective hvEq)

/-- Distinct compiled edges incident to the same vertex exit along distinct cardinal sides. -/
theorem compiled_exit_sides_distinct (φ : CNF ℕ) {v : ℕ}
    {s : Fin 4} {i j : ℕ}
    (hi : i < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (hj : j < (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).edges.length)
    (h1 : edgeAtSide (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s
      ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])) = true)
    (h2 : edgeAtSide (decide (v < (toConnectedPlanarThreeSAT φ).formula.distinctVars.length)) v s
      ((compiledEdges φ)[j]'(by rwa [compiledEdges_length])) = true) : i = j := by
  by_contra hij
  have ⟨_, _, _, hd, _, _, _⟩ := toConnectedPlanarThreeSAT_props φ
  set inst := toConnectedPlanarThreeSAT φ
  set ψ := inst.formula
  set G := SAT.incidenceGraph ψ
  set d := inst.drawing
  have hpri := compiledRoute_props φ i hi
  have hprj := compiledRoute_props φ j hj
  dsimp only at hpri hprj
  set ei := (compiledEdges φ)[i]'(by rwa [compiledEdges_length])
  set ej := (compiledEdges φ)[j]'(by rwa [compiledEdges_length])
  have hseg_of_first : ∀ (rt : List (ℤ × ℤ)), 2 ≤ rt.length →
      (rt.getD 0 (0, 0), rt.getD 1 (0, 0)) ∈ rt.consecutivePairs := fun rt hlen => by
    cases rt with
    | nil => simp at hlen
    | cons a t =>
      cases t with
      | nil => simp at hlen
      | cons b t' => simp [List.consecutivePairs]
  have hseg_of_last : ∀ (rt : List (ℤ × ℤ)), 2 ≤ rt.length →
      (rt.getD (rt.length - 2) (0, 0), rt.getD (rt.length - 1) (0, 0)) ∈ rt.consecutivePairs := by
    intro rt hlen
    rw [List.getD_eq_getElem _ _ (by omega), List.getD_eq_getElem _ _ (by omega)]
    have hidx : rt.length - 2 < (rt.zip rt.tail).length := by simp; omega
    have hg : (rt.zip rt.tail)[rt.length - 2]'hidx =
        (rt[rt.length - 2]'(by omega), rt[rt.length - 1]'(by omega)) := by
      simp only [List.getElem_zip, List.getElem_tail]
      congr 1; congr 1; omega
    rw [← hg]; exact List.getElem_mem hidx
  have hcommon_seg : ∃ a b : ℤ × ℤ, intGridGraph.Adj a b ∧
      Cslib.Orthogonal.segment a b ⊆ support ei.2.2.2 ∧
      Cslib.Orthogonal.segment a b ⊆ support ej.2.2.2 := by
    by_cases hv : v < ψ.distinctVars.length
    · simp only [hv, decide_true, edgeAtSide_true_iff] at h1 h2
      have hsi := hseg_of_first ei.2.2.2 hpri.2.2.2.2.2.2.2.1
      have hsj := hseg_of_first ej.2.2.2 hprj.2.2.2.2.2.2.2.1
      have ha_i : ei.2.2.2.getD 0 (0, 0) = Graph.drawingPosition G d v := by
        have hhd := hpri.2.2.2.2.2.2.2.2.1
        cases hrt : ei.2.2.2 with
        | nil => rw [hrt] at hhd; simp at hhd
        | cons x xs =>
          rw [hrt] at hhd; simp only [List.head?_cons, Option.some.injEq] at hhd
          simpa [h1.1.1] using hhd
      have ha_j : ej.2.2.2.getD 0 (0, 0) = Graph.drawingPosition G d v := by
        have hhd := hprj.2.2.2.2.2.2.2.2.1
        cases hrt : ej.2.2.2 with
        | nil => rw [hrt] at hhd; simp at hhd
        | cons x xs =>
          rw [hrt] at hhd; simp only [List.head?_cons, Option.some.injEq] at hhd
          simpa [h2.1.1] using hhd
      have hadj_i : intGridGraph.Adj (Graph.drawingPosition G d v) (ei.2.2.2.getD 1 (0, 0)) := by
        have h := hpri.2.2.2.2.2.2.2.2.2.2.1 _ hsi
        dsimp only at h; rwa [ha_i] at h
      have hadj_j : intGridGraph.Adj (Graph.drawingPosition G d v) (ej.2.2.2.getD 1 (0, 0)) := by
        have h := hprj.2.2.2.2.2.2.2.2.2.2.1 _ hsj
        dsimp only at h; rwa [ha_j] at h
      have hb_eq : ei.2.2.2.getD 1 (0, 0) = ej.2.2.2.getD 1 (0, 0) :=
        eq_of_unitStepDir_eq hadj_i hadj_j (by rw [← ha_i, h1.2, ← h2.2, ha_j, ← ha_i])
      refine ⟨Graph.drawingPosition G d v, ei.2.2.2.getD 1 (0, 0), hadj_i,
        fun p hp => Or.inr ⟨_, hsi, by dsimp only; rwa [ha_i]⟩,
        fun p hp => Or.inr ⟨_, hsj, by dsimp only; rwa [ha_j, ← hb_eq]⟩⟩
    · simp only [hv, decide_false, edgeAtSide_false_iff] at h1 h2
      have hsi := hseg_of_last ei.2.2.2 hpri.2.2.2.2.2.2.2.1
      have hsj := hseg_of_last ej.2.2.2 hprj.2.2.2.2.2.2.2.1
      have ha_i : ei.2.2.2.getD (ei.2.2.2.length - 1) (0, 0) = Graph.drawingPosition G d v := by
        have hlast := hpri.2.2.2.2.2.2.2.2.2.1
        have hne : ei.2.2.2 ≠ [] := by intro h; rw [h] at hlast; simp at hlast
        rw [List.getD_eq_getElem _ _ (by omega), ← List.getLast_eq_getElem hne]
        rw [List.getLast?_eq_some_getLast hne] at hlast
        simpa [h1.1.1] using Option.some.inj hlast
      have ha_j : ej.2.2.2.getD (ej.2.2.2.length - 1) (0, 0) = Graph.drawingPosition G d v := by
        have hlast := hprj.2.2.2.2.2.2.2.2.2.1
        have hne : ej.2.2.2 ≠ [] := by intro h; rw [h] at hlast; simp at hlast
        rw [List.getD_eq_getElem _ _ (by omega), ← List.getLast_eq_getElem hne]
        rw [List.getLast?_eq_some_getLast hne] at hlast
        simpa [h2.1.1] using Option.some.inj hlast
      have hadj_i : intGridGraph.Adj (Graph.drawingPosition G d v)
          (ei.2.2.2.getD (ei.2.2.2.length - 2) (0, 0)) := by
        have h := intGridGraph.symm.symm _ _ (hpri.2.2.2.2.2.2.2.2.2.2.1 _ hsi)
        dsimp only at h; rwa [ha_i] at h
      have hadj_j : intGridGraph.Adj (Graph.drawingPosition G d v)
          (ej.2.2.2.getD (ej.2.2.2.length - 2) (0, 0)) := by
        have h := intGridGraph.symm.symm _ _ (hprj.2.2.2.2.2.2.2.2.2.2.1 _ hsj)
        dsimp only at h; rwa [ha_j] at h
      have hb_eq : ei.2.2.2.getD (ei.2.2.2.length - 2) (0, 0) =
          ej.2.2.2.getD (ej.2.2.2.length - 2) (0, 0) :=
        eq_of_unitStepDir_eq hadj_i hadj_j (by rw [← ha_i, h1.2, ← h2.2, ha_j, ← ha_i])
      refine ⟨Graph.drawingPosition G d v, ei.2.2.2.getD (ei.2.2.2.length - 2) (0, 0), hadj_i,
        fun p hp => Or.inr ⟨_, hsi, by
          dsimp only; rw [ha_i]; simpa only [Cslib.Orthogonal.segment, segment_symm] using hp⟩,
        fun p hp => Or.inr ⟨_, hsj, by
          dsimp only; rw [ha_j, ← hb_eq]
          simpa only [Cslib.Orthogonal.segment, segment_symm] using hp⟩⟩
  obtain ⟨a, b, hab, hsub_i, hsub_j⟩ := hcommon_seg
  obtain ⟨m, hm_seg, hm_not⟩ := midpoint_mem_segment_not_realPoint hab
  have hmi : m ∈ support (d.2.getD i []) := by
    rw [← hpri.2.2.2.2.2.2.2.2.2.2.2]; exact hsub_i hm_seg
  have hmj : m ∈ support (d.2.getD j []) := by
    rw [← hprj.2.2.2.2.2.2.2.2.2.2.2]; exact hsub_j hm_seg
  obtain ⟨w, _, _, _, hwEq⟩ := hd.contacts i hi j hj hij m hmi hmj
  exact hm_not (Graph.drawingPosition G d w) hwEq

/-- Every vertex of `SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula` has between `1`
and `3` active cardinal sides, and every tree side is an active side. -/
theorem vertexActSide_bounds (φ : CNF ℕ) {v : ℕ}
    (hv : v ∈ (SAT.incidenceGraph (toConnectedPlanarThreeSAT φ).formula).vertices) :
    let ψ := (toConnectedPlanarThreeSAT φ).formula
    let isVar := decide (v < ψ.distinctVars.length)
    let act := vertexActSide (compiledEdges φ) isVar v
    let tr := vertexTreeSide (compiledEdges φ) isVar v
    1 ≤ (([0, 1, 2, 3] : List (Fin 4)).filter act).length ∧
    (([0, 1, 2, 3] : List (Fin 4)).filter act).length ≤ 3 ∧
    ∀ s : Fin 4, tr s = true → act s = true := by
  have ⟨_, hw, hocc3, _, _, _, _⟩ := toConnectedPlanarThreeSAT_props φ
  set inst := toConnectedPlanarThreeSAT φ
  set ψ := inst.formula
  set G := SAT.incidenceGraph ψ
  set isVar := decide (v < ψ.distinctVars.length)
  set act := vertexActSide (compiledEdges φ) isVar v
  set tr := vertexTreeSide (compiledEdges φ) isVar v
  have htr_act : ∀ s : Fin 4, tr s = true → act s = true := by
    intro s hs
    simp only [tr, vertexTreeSide_eq_true_iff] at hs
    rcases hs with ⟨e, he, hside, _⟩
    exact List.any_eq_true.mpr ⟨e, he, hside⟩
  have hside_of_edge : ∀ (i : ℕ) (hi : i < G.edges.length),
      (isVar = true → (G.edges[i]'hi).1 = v) →
      (isVar = false → (G.edges[i]'hi).2 = v) →
      ∃ s : Fin 4, edgeAtSide isVar v s
        ((compiledEdges φ)[i]'(by rwa [compiledEdges_length])) = true := by
    intro i hi h1 h2
    have hpr := compiledRoute_props φ i hi
    dsimp only at hpr
    set e := (compiledEdges φ)[i]'(by rwa [compiledEdges_length])
    cases hV : isVar
    · refine ⟨unitStepDir (e.2.2.2.getD (e.2.2.2.length - 1) (0, 0))
          (e.2.2.2.getD (e.2.2.2.length - 2) (0, 0)), ?_⟩
      rw [edgeAtSide_false_iff]; refine ⟨?_, rfl⟩
      exact ⟨by rw [congrArg Prod.snd hpr.1]; exact h2 hV, hpr.2.2.2.2.2.2.2.1⟩
    · refine ⟨unitStepDir (e.2.2.2.getD 0 (0, 0)) (e.2.2.2.getD 1 (0, 0)), ?_⟩
      rw [edgeAtSide_true_iff]; refine ⟨?_, rfl⟩
      exact ⟨by rw [congrArg Prod.fst hpr.1]; exact h1 hV, hpr.2.2.2.2.2.2.2.1⟩
  have hge1 : 1 ≤ (([0, 1, 2, 3] : List (Fin 4)).filter act).length := by
    have hex_edge : ∃ (i : ℕ) (hi : i < G.edges.length),
        (isVar = true → (G.edges[i]'hi).1 = v) ∧ (isVar = false → (G.edges[i]'hi).2 = v) := by
      simp only [G, SAT.incidenceGraph, List.mem_range] at hv
      by_cases hlt : v < ψ.distinctVars.length
      · have hmem_vars : ψ.distinctVars[v]'hlt ∈ ψ.vars :=
          CNF.mem_distinctVars.mp (List.getElem_mem hlt)
        simp only [CNF.vars, List.mem_map, List.mem_flatten] at hmem_vars
        rcases hmem_vars with ⟨l, ⟨c, hc, hl⟩, hl_eq⟩
        obtain ⟨ci, hci, rfl⟩ := List.getElem_of_mem hc
        obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem hl
        have ho : ⟨ci, j, l⟩ ∈ Cslib.Logic.PL.occurrences ψ := by
          have hci' : (ψ[ci]'hci, ci) ∈ ψ.zipIdx := by
            have hg : ψ.zipIdx[ci]'(by simp [hci]) = (ψ[ci]'hci, ci) := by simp
            rw [← hg]; exact List.getElem_mem _
          have hj' : (l, j) ∈ (ψ[ci]'hci).zipIdx := by
            have hg : (ψ[ci]'hci).zipIdx[j]'(by simp [hj]) = (l, j) := by simp [hgetj]
            rw [← hg]; exact List.getElem_mem _
          exact mk_mem_occurrences_of_mem_zipIdx hci' hj'
        obtain ⟨idx, hidx, hgeto⟩ := List.getElem_of_mem ho
        have hidxG : idx < G.edges.length := by simpa [G, SAT.incidenceGraph] using hidx
        refine ⟨idx, hidxG, fun _ => ?_, fun hF => by simp [isVar, hlt] at hF⟩
        simp only [G, SAT.incidenceGraph, List.getElem_map, hgeto, hl_eq]
        exact (CNF.nodup_distinctVars ψ).idxOf_getElem v hlt
      · let ci := v - ψ.distinctVars.length
        have hci : ci < ψ.length := by omega
        have hne_c : ψ[ci]'hci ≠ [] :=
          List.ne_nil_of_length_pos
            (Nat.lt_of_lt_of_le Nat.zero_lt_one (hw _ (List.getElem_mem hci)).1)
        obtain ⟨l, hl⟩ := List.exists_mem_of_ne_nil _ hne_c
        obtain ⟨j, hj, hgetj⟩ := List.getElem_of_mem hl
        have ho : ⟨ci, j, l⟩ ∈ Cslib.Logic.PL.occurrences ψ := by
          have hci' : (ψ[ci]'hci, ci) ∈ ψ.zipIdx := by
            have hg : ψ.zipIdx[ci]'(by simp [hci]) = (ψ[ci]'hci, ci) := by simp
            rw [← hg]; exact List.getElem_mem _
          have hj' : (l, j) ∈ (ψ[ci]'hci).zipIdx := by
            have hg : (ψ[ci]'hci).zipIdx[j]'(by simp [hj]) = (l, j) := by simp [hgetj]
            rw [← hg]; exact List.getElem_mem _
          exact mk_mem_occurrences_of_mem_zipIdx hci' hj'
        obtain ⟨idx, hidx, hgeto⟩ := List.getElem_of_mem ho
        have hidxG : idx < G.edges.length := by simpa [G, SAT.incidenceGraph] using hidx
        refine ⟨idx, hidxG, fun hT => by simp [isVar, hlt] at hT, fun _ => ?_⟩
        simp only [G, SAT.incidenceGraph, List.getElem_map, hgeto]; omega
    rcases hex_edge with ⟨i, hi, h1, h2⟩
    obtain ⟨s, hs⟩ := hside_of_edge i hi h1 h2
    have hact_s : act s = true :=
      List.any_eq_true.mpr ⟨_, List.getElem_mem (by rwa [compiledEdges_length]), hs⟩
    exact List.length_pos_of_mem (List.mem_filter.mpr ⟨by fin_cases s <;> decide, hact_s⟩)
  have hle3 : (([0, 1, 2, 3] : List (Fin 4)).filter act).length ≤ 3 := by
    let incEdges := (compiledEdges φ).filter fun e =>
      if isVar then e.1.1 == v else e.1.2 == v
    let exitOf (e : (ℕ × ℕ) × (Bool × Bool × List (ℤ × ℤ))) : Fin 4 :=
      if isVar then unitStepDir (e.2.2.2.getD 0 (0, 0)) (e.2.2.2.getD 1 (0, 0))
      else unitStepDir (e.2.2.2.getD (e.2.2.2.length - 1) (0, 0))
        (e.2.2.2.getD (e.2.2.2.length - 2) (0, 0))
    have hsub_map : ∀ s ∈ ([0, 1, 2, 3] : List (Fin 4)).filter act, s ∈ incEdges.map exitOf := by
      intro s hs
      rw [List.mem_filter] at hs
      rcases List.any_eq_true.mp hs.2 with ⟨e, he, hside⟩
      refine List.mem_map.mpr ⟨e, List.mem_filter.mpr ⟨he, ?_⟩, ?_⟩
      · cases hV : isVar <;>
          simp only [hV, edgeAtSide_true_iff, edgeAtSide_false_iff, Bool.false_eq_true,
            ↓reduceIte, beq_iff_eq] at hside ⊢ <;>
          exact hside.1.1
      · cases hV : isVar <;>
          simp only [exitOf, hV, edgeAtSide_true_iff, edgeAtSide_false_iff, Bool.false_eq_true,
            ↓reduceIte] at hside ⊢ <;>
          exact hside.2
    have hcard_le : (([0, 1, 2, 3] : List (Fin 4)).filter act).length ≤ incEdges.length := by
      have hnd_s : (([0, 1, 2, 3] : List (Fin 4)).filter act).Nodup :=
        (by decide : ([0, 1, 2, 3] : List (Fin 4)).Nodup).filter _
      have h1 := (List.toFinset_card_of_nodup hnd_s).symm.le
      have h2 : (([0, 1, 2, 3] : List (Fin 4)).filter act).toFinset.card ≤
          (incEdges.map exitOf).toFinset.card :=
        Finset.card_le_card fun s hs =>
          List.mem_toFinset.mpr (hsub_map s (List.mem_toFinset.mp hs))
      have h3 := List.toFinset_card_le (incEdges.map exitOf)
      rw [List.length_map] at h3
      exact h1.trans (h2.trans h3)
    have hinc_eq : incEdges.length =
        ((Cslib.Logic.PL.occurrences ψ).filter fun o =>
          if isVar then decide (ψ.distinctVars.idxOf o.lit.1 = v)
          else decide (ψ.distinctVars.length + o.clause = v)).length := by
      have hfst : (compiledEdges φ).map Prod.fst = G.edges := by
        apply List.ext_getElem (by simp only [List.length_map, compiledEdges_length]; rfl)
        intro i hi1 hi2
        have hpr := compiledRoute_props φ i hi2
        dsimp only at hpr
        simp only [List.getElem_map]
        exact hpr.1
      have h1 : incEdges.length =
          (G.edges.filter fun e => if isVar then e.1 == v else e.2 == v).length := by
        rw [← hfst, List.filter_map, List.length_map]
        rfl
      rw [h1]
      simp only [G, SAT.incidenceGraph, List.filter_map, List.length_map]
      apply congrArg List.length
      apply List.filter_congr
      intro o _
      cases isVar <;> exact Bool.eq_iff_iff.mpr (by simp)
    have hinc_le3 : incEdges.length ≤ 3 := by
      rw [hinc_eq]
      simp only [G, SAT.incidenceGraph, List.mem_range] at hv
      by_cases hlt : v < ψ.distinctVars.length
      · have hV : isVar = true := decide_eq_true hlt
        simp only [hV, ↓reduceIte]
        set w := ψ.distinctVars[v]'hlt
        have hmap_zip : ∀ {α : Type} (l : List α), l.zipIdx.map Prod.fst = l := fun l =>
          List.ext_getElem (by simp) fun k hk _ => by simp
        have hvars_eq : (Cslib.Logic.PL.occurrences ψ).map (fun o => o.lit.1) = ψ.vars := by
          unfold Cslib.Logic.PL.occurrences CNF.vars
          rw [List.map_flatMap, List.flatten_eq_flatMap, List.map_flatMap]
          have h1 : ∀ ci : Clause ℕ × ℕ,
              (ci.1.zipIdx.map (fun lj => (⟨ci.2, lj.2, lj.1⟩ : Occurrence ℕ))).map
                (fun o => o.lit.1) = ci.1.map Prod.fst := fun ⟨c, i⟩ => by
            simp only [List.map_map, Function.comp_def]
            have hfst : (fun x : Literal ℕ × ℕ => x.1.1) = Prod.fst ∘ Prod.fst := rfl
            rw [hfst, ← List.map_map, hmap_zip]
          calc
            (ψ.zipIdx.flatMap fun ci =>
              (ci.1.zipIdx.map fun lj => (⟨ci.2, lj.2, lj.1⟩ : Occurrence ℕ)).map
                fun o => o.lit.1)
              = ψ.zipIdx.flatMap fun ci => ci.1.map Prod.fst :=
                List.flatMap_congr fun ci _ => h1 ci
            _ = (ψ.zipIdx.map Prod.fst).flatMap fun c => c.map Prod.fst := by
                rw [List.flatMap_map]
            _ = ψ.flatMap fun c => c.map Prod.fst := by rw [hmap_zip]
        have hsub_cnt : ((Cslib.Logic.PL.occurrences ψ).filter fun o =>
            decide (ψ.distinctVars.idxOf o.lit.1 = v)).length ≤ ψ.vars.count w := by
          rw [← hvars_eq, List.count_eq_countP, List.countP_map, List.countP_eq_length_filter]
          have hle : ∀ (l : List (Occurrence ℕ)) (p q : Occurrence ℕ → Bool),
              (∀ x ∈ l, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length := by
            intro l p q hpq
            induction l with
            | nil => simp
            | cons x xs ih =>
              simp only [List.filter_cons]
              have ih' := ih fun y hy => hpq y (List.mem_cons_of_mem _ hy)
              cases hp : p x
              · cases q x <;> simp <;> omega
              · have hq := hpq x List.mem_cons_self hp
                simp [hq]; omega
          refine hle _ _ _ fun o ho hidx => ?_
          simp only [decide_eq_true_eq] at hidx
          simp only [Function.comp_def, beq_iff_eq]
          have hmem_dv : o.lit.1 ∈ ψ.distinctVars :=
            CNF.mem_distinctVars.mpr (variable_mem_of_mem_occurrences ho)
          have hget : ψ.distinctVars[ψ.distinctVars.idxOf o.lit.1]'(
              List.idxOf_lt_length_of_mem hmem_dv) = o.lit.1 :=
            List.getElem_idxOf (List.idxOf_lt_length_of_mem hmem_dv)
          simpa only [hidx, w] using hget.symm
        exact hsub_cnt.trans (hocc3 w)
      · have hV : isVar = false := decide_eq_false hlt
        simp only [hV, Bool.false_eq_true, ↓reduceIte]
        let ci := v - ψ.distinctVars.length
        have hci : ci < ψ.length := by omega
        have hfilt_le : ((Cslib.Logic.PL.occurrences ψ).filter fun o =>
            decide (ψ.distinctVars.length + o.clause = v)).length ≤ (ψ[ci]'hci).length := by
          let flt := (Cslib.Logic.PL.occurrences ψ).filter fun o =>
            decide (ψ.distinctVars.length + o.clause = v)
          have hnd_f : flt.Nodup := (occurrences_nodup ψ).filter _
          have hmap_nd : (flt.map Occurrence.pos).Nodup := by
            refine hnd_f.map_on fun o1 ho1 o2 ho2 hpos => ?_
            simp only [flt, List.mem_filter, decide_eq_true_eq] at ho1 ho2
            have hc1 : o1.clause = ci := by omega
            have hc2 : o2.clause = ci := by omega
            have hm1 := Cslib.Logic.PL.mem_occurrences.mp ho1.1
            have hm2 := Cslib.Logic.PL.mem_occurrences.mp ho2.1
            cases o1 with | mk c1 p1 l1 =>
            cases o2 with | mk c2 p2 l2 =>
            dsimp only at hc1 hc2 hpos hm1 hm2
            subst hc1; subst hc2; subst hpos
            have hl : l1 = l2 := hm1.2.2.trans hm2.2.2.symm
            subst hl; rfl
          have hsub : ∀ p ∈ flt.map Occurrence.pos, p ∈ List.range (ψ[ci]'hci).length := by
            intro p hp
            rcases List.mem_map.mp hp with ⟨o, ho, rfl⟩
            simp only [flt, List.mem_filter, decide_eq_true_eq] at ho
            have hc : o.clause = ci := by omega
            have hm := Cslib.Logic.PL.mem_occurrences.mp ho.1
            rw [List.mem_range]
            simpa only [hc] using hm.2.1
          have hlen_le := (List.toFinset_card_of_nodup hmap_nd).symm.le.trans
            ((Finset.card_le_card fun p hp => List.mem_toFinset.mpr
              (hsub p (List.mem_toFinset.mp hp))).trans
              (by rw [List.toFinset_card_of_nodup List.nodup_range, List.length_range]))
          simpa only [List.length_map] using hlen_le
        exact hfilt_le.trans (hw _ (List.getElem_mem hci)).2
    omega
  exact ⟨hge1, hle3, htr_act⟩

end Papers.arxiv_2506_21281
