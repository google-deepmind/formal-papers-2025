module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Borinsky, Mathijs Fraaije,
   "Tropical sampling from Feynman measures", arXiv:2504.09613 (v2),
   https://arxiv.org/abs/2504.09613, DOI: https://doi.org/10.1016/j.cpc.2025.109846. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_09613.WeightBounds
public import Papers.arxiv_2504_09613.LoopCholesky
public import Papers.arxiv_2504_09613.TropicalFlattening

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Double-Triangle Worked Example and Spherical Parametrization

Formalizes Appendix A (`feynsamp.tex:1058-1330`) and the Section 3.2 spherical parametrization
(`feynsamp.tex:533-550`), together with Errata 3, 4, and 5 (`arXiv:2504.09613v2`), under standard
Lean axioms. (Section 4 topology examples and Section 6 multi-channelling live in
`Papers.«arxiv-2504.09613».MultiChannelling`.)

## Implementation notes

- Erratum 3 (`feynsamp.tex:1316`, `arXiv:2504.09613v2`): `Q⁻¹` prints `-x_3 / √(x_1+x_2+x_3)` at
  `(0,1)` instead of `+x_3 / √(x_1+x_2+x_3)`; `dtQ` (`1301-1308`) satisfies `Qᵀ * Q = L` (`332`).
- Erratum 4 (`feynsamp.tex:1118, 1180-1188`, `arXiv:2504.09613v2`): line 1118 drops `-ω₀` from the
  outer denominator, and lines 1180-1188 subtract all later `ω(γ_j)` terms instead of `ω(γ_{k+1})`.
- Erratum 5 (`feynsamp.tex:535-536`, `arXiv:2504.09613v2`): `√(z(z-1))` has negative radicand on
  `(0, 1)` (totalized `‖...‖ = 0 ≠ 1` at `z = 1/2`), replacing `√(z(1-z))`.
-/

public section

namespace Papers.arxiv_2504_09613

open Set Matrix MeasureTheory
open scoped Graph InnerProductSpace ENNReal

/-! ### 1. Appendix A: Double-Triangle Worked Example and Errata 3–4 -/

section AppendixADoubleTriangle

/-- The 4-vertex, 5-edge double-triangle graph (`0=(0,1), 1=(0,2), 2=(1,2), 3=(1,3), 4=(2,3)`). -/
def dtGraph : Graph (Fin 4) (Fin 5) where
  vertexSet := Set.univ
  edgeSet := Set.univ
  IsLink e u v :=
    let p : Fin 4 × Fin 4 := ![(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)] e
    (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1)
  isLink_symm _ _ := ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
  eq_or_eq_of_isLink_of_isLink _ _ _ _ _ h₁ h₂ := by
    rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
  edge_mem_iff_exists_isLink _ := ⟨fun _ ↦ ⟨_, _, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
  left_mem_of_isLink _ _ _ _ := trivial

/-- Unfolding characterization of `dtGraph`. -/
theorem dtGraph_def : dtGraph = {
    vertexSet := Set.univ
    edgeSet := Set.univ
    IsLink := fun (e : Fin 5) (u v : Fin 4) ↦
      let p : Fin 4 × Fin 4 := ![(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)] e
      (u = p.1 ∧ v = p.2) ∨ (u = p.2 ∧ v = p.1)
    isLink_symm := fun _ _ ↦ ⟨fun _ _ h ↦ h.symm.imp And.symm And.symm⟩
    eq_or_eq_of_isLink_of_isLink := fun _ _ _ _ _ h₁ h₂ ↦ by
      rcases h₁ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rcases h₂ with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> simp
    edge_mem_iff_exists_isLink := fun _ ↦ ⟨fun _ ↦ ⟨_, _, Or.inl ⟨rfl, rfl⟩⟩, fun _ ↦ trivial⟩
    left_mem_of_isLink := fun _ _ _ _ ↦ trivial } :=
  Graph.ext (by rw [dtGraph]) fun _ _ _ ↦ by rw [dtGraph]

@[simp] theorem dtGraph_vertexSet : V(dtGraph) = Set.univ := by rw [dtGraph]
@[simp] theorem dtGraph_edgeSet : E(dtGraph) = Set.univ := by rw [dtGraph]

private lemma dt_rlink {S : Set (Fin 5)} {e : Fin 5} {a b : Fin 4}
    (he : e ∈ S) (hl : dtGraph.IsLink e a b) : (dtGraph.restrict S).Reachable a b :=
  Graph.IsLink.reachable (e := e) (by rw [Graph.restrict_isLink]; exact ⟨he, hl⟩)

private lemma dt_restrict_connected_of {S : Set (Fin 5)}
    (h1 : (dtGraph.restrict S).Reachable 0 1) (h2 : (dtGraph.restrict S).Reachable 0 2)
    (h3 : (dtGraph.restrict S).Reachable 0 3) : (dtGraph.restrict S).Connected := by
  have hr0 : ∀ v : Fin 4, (dtGraph.restrict S).Reachable 0 v := fun v ↦ by
    fin_cases v
    · exact Graph.Reachable.refl (by simp)
    · exact h1
    · exact h2
    · exact h3
  exact Graph.connected_iff_forall_reachable.mpr
    ⟨⟨0, by simp⟩, fun x y _ _ ↦ (hr0 x).symm.trans (hr0 y)⟩

private lemma dt_not_reachable_of_avoid {S : Set (Fin 5)} {v₀ w₀ : Fin 4}
    (havoid : ∀ e ∈ S, ∀ a b, dtGraph.IsLink e a b → a ≠ w₀ ∧ b ≠ w₀) (hvw : v₀ ≠ w₀) :
    ¬ (dtGraph.restrict S).Reachable v₀ w₀ := fun hr ↦ hr.elim fun p ↦ by
  suffices h : ∀ {x y : Fin 4}, (dtGraph.restrict S).Walk x y → x ≠ w₀ → y ≠ w₀ from h p hvw rfl
  intro x y q; induction q with
  | nil => exact id
  | @cons _ z _ e he _ ih => exact fun _ ↦ ih (havoid e he.1 _ _ he.2).2

private def dtTreeFinsets : Finset (Finset (Fin 5)) :=
  {{0, 2, 3}, {0, 2, 4}, {0, 3, 4}, {1, 2, 3}, {1, 2, 4}, {1, 3, 4}, {0, 1, 3}, {0, 1, 4}}

private lemma dt_mem_spanningTreeSets_of_mem_dtTreeFinsets {s : Finset (Fin 5)}
    (hs : s ∈ dtTreeFinsets) : (s : Set (Fin 5)) ∈ dtGraph.spanningTreeSets := by
  have hcard : (s : Set (Fin 5)).ncard = 3 := by
    rw [Set.ncard_coe_finset]; revert s hs; decide
  have r01 (h : (0 : Fin 5) ∈ s) :=
    dt_rlink (Finset.mem_coe.mpr h) (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)
  have r02 (h : (1 : Fin 5) ∈ s) :=
    dt_rlink (Finset.mem_coe.mpr h) (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)
  have r12 (h : (2 : Fin 5) ∈ s) :=
    dt_rlink (Finset.mem_coe.mpr h) (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)
  have r13 (h : (3 : Fin 5) ∈ s) :=
    dt_rlink (Finset.mem_coe.mpr h) (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)
  have r23 (h : (4 : Fin 5) ∈ s) :=
    dt_rlink (Finset.mem_coe.mpr h) (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)
  have hconn : (dtGraph.restrict (s : Set (Fin 5))).Connected := by
    simp only [dtTreeFinsets, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact dt_restrict_connected_of (r01 (by simp)) ((r01 (by simp)).trans (r12 (by simp)))
        ((r01 (by simp)).trans (r13 (by simp)))
    · exact dt_restrict_connected_of (r01 (by simp)) ((r01 (by simp)).trans (r12 (by simp)))
        ((r01 (by simp)).trans ((r12 (by simp)).trans (r23 (by simp))))
    · exact dt_restrict_connected_of (r01 (by simp))
        (((r01 (by simp)).trans (r13 (by simp))).trans (r23 (by simp)).symm)
        ((r01 (by simp)).trans (r13 (by simp)))
    · exact dt_restrict_connected_of ((r02 (by simp)).trans (r12 (by simp)).symm) (r02 (by simp))
        (((r02 (by simp)).trans (r12 (by simp)).symm).trans (r13 (by simp)))
    · exact dt_restrict_connected_of ((r02 (by simp)).trans (r12 (by simp)).symm) (r02 (by simp))
        ((r02 (by simp)).trans (r23 (by simp)))
    · exact dt_restrict_connected_of
        (((r02 (by simp)).trans (r23 (by simp))).trans (r13 (by simp)).symm)
        (r02 (by simp)) ((r02 (by simp)).trans (r23 (by simp)))
    · exact dt_restrict_connected_of (r01 (by simp)) (r02 (by simp))
        ((r01 (by simp)).trans (r13 (by simp)))
    · exact dt_restrict_connected_of (r01 (by simp)) (r02 (by simp))
        ((r02 (by simp)).trans (r23 (by simp)))
  exact dtGraph.mem_spanningTreeSets_iff_connected_and_ncard.mpr
    ⟨Set.subset_univ _, hconn, by simp [hcard]⟩

private lemma dt_spanningTreeSets_eq :
    dtGraph.spanningTreeSets =
      ((dtTreeFinsets.image fun s : Finset (Fin 5) ↦ (s : Set (Fin 5))) : Set (Set (Fin 5))) := by
  ext T; simp only [Finset.mem_coe, Finset.mem_image]
  refine ⟨fun hT ↦ ?_, fun ⟨s, hs, hEq⟩ ↦ hEq ▸ dt_mem_spanningTreeSets_of_mem_dtTreeFinsets hs⟩
  obtain ⟨_, hconn, hcard⟩ := dtGraph.mem_spanningTreeSets_iff_connected_and_ncard.mp hT
  have hV : V(dtGraph).ncard = 4 := by simp
  let Tf : Finset (Fin 5) := (Set.toFinite T).toFinset
  have hTf_eq : (Tf : Set (Fin 5)) = T := Set.Finite.coe_toFinset _
  have hTf_card : Tf.card = 3 := by rw [← Set.ncard_coe_finset, hTf_eq]; omega
  have hne1 : Tf ≠ {0, 1, 2} := fun heq ↦ by
    have hT012 : T = ({0, 1, 2} : Set (Fin 5)) := by rw [← hTf_eq, heq]; simp
    exact dt_not_reachable_of_avoid (S := T) (v₀ := 0) (w₀ := 3) (fun e he a b hl ↦ by
      rw [hT012] at he; rw [dtGraph] at hl
      rcases he with rfl | rfl | rfl <;> rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      (by decide) (hconn.reachable (by simp) (by simp))
  have hne2 : Tf ≠ {2, 3, 4} := fun heq ↦ by
    have hT234 : T = ({2, 3, 4} : Set (Fin 5)) := by rw [← hTf_eq, heq]; simp
    exact dt_not_reachable_of_avoid (S := T) (v₀ := 3) (w₀ := 0) (fun e he a b hl ↦ by
      rw [hT234] at he; rw [dtGraph] at hl
      rcases he with rfl | rfl | rfl <;> rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
      (by decide) (hconn.reachable (by simp) (by simp))
  exact ⟨Tf, (by decide : ∀ s : Finset (Fin 5), s.card = 3 → s ≠ {0, 1, 2} → s ≠ {2, 3, 4} →
    s ∈ dtTreeFinsets) Tf hTf_card hne1 hne2, hTf_eq⟩

/-- The double-triangle graph `dtGraph` is connected. -/
theorem dtGraph_connected : dtGraph.Connected :=
  (dt_mem_spanningTreeSets_of_mem_dtTreeFinsets (s := {0, 2, 3}) (by decide)).2.connected

/-- The double-triangle graph has `2` independent loops (`cyclomaticNumber = 2`). -/
theorem dtGraph_cyclomaticNumber : dtGraph.cyclomaticNumber = 2 := by
  have h := dtGraph.ncard_vertexSet_add_cyclomaticNumber
  rw [Graph.componentCount_eq_one_iff.mpr dtGraph_connected,
    dtGraph_vertexSet, dtGraph_edgeSet] at h
  simp_rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin] at h
  omega

/-- The double-triangle graph has `8` spanning trees. -/
theorem dtGraph_spanningTreeCount : dtGraph.spanningTreeCount = 8 := by
  rw [Graph.spanningTreeCount_def, dt_spanningTreeSets_eq, Set.ncard_coe_finset,
    Finset.card_image_of_injective _ Finset.coe_injective]
  decide

/-- Explicit first Symanzik polynomial of `dtGraph` (`feynsamp.tex:1063-1064`). -/
theorem dtGraph_firstSymanzikPoly (x : Fin 5 → ℝ) :
    dtGraph.firstSymanzikPoly x =
      x 0 * x 2 + x 0 * x 3 + x 0 * x 4 + x 1 * x 2 + x 1 * x 3 + x 1 * x 4 +
        x 2 * x 3 + x 2 * x 4 := by
  rw [Graph.firstSymanzikPoly_def, dt_spanningTreeSets_eq,
    finsum_mem_eq_finite_toFinset_sum _ (Finset.finite_toSet _),
    Finset.coe_injective (Set.Finite.coe_toFinset _),
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.coe_injective h)]
  have hterm (s : Finset (Fin 5)) :
      ∏ᶠ e ∈ E(dtGraph) \ (s : Set (Fin 5)), x e = ∏ e : Fin 5, if e ∈ s then 1 else x e := by
    rw [dtGraph_edgeSet, ← Finset.coe_univ, ← Finset.coe_sdiff,
      finprod_mem_eq_finite_toFinset_prod _ (Finset.finite_toSet _),
      Finset.coe_injective (Set.Finite.coe_toFinset _), Finset.sdiff_eq_filter, Finset.prod_filter]
    exact Finset.prod_congr rfl fun e _ ↦ by by_cases h : e ∈ s <;> simp [h]
  simp_rw [hterm]
  rw [dtTreeFinsets]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  simp only [Fin.prod_univ_five, Finset.mem_insert, Finset.mem_singleton]
  norm_num; ring

/-- Appendix A loop-edge momentum matrix `M` (`feynsamp.tex:1262-1268`). -/
def dtM : Matrix (Fin 5) (Fin 2) ℝ :=
  Matrix.of ![![1, 0], ![1, 0], ![1, -1], ![0, 1], ![0, 1]]

/-- Unfolding characterization of `dtM`. -/
theorem dtM_def : dtM = Matrix.of ![![1, 0], ![1, 0], ![1, -1], ![0, 1], ![0, 1]] := by rw [dtM]

/-- Appendix A edge external momentum shifts (`p_1 = p_4 = p`, others `0`). -/
def dtEdgeMom {D : ℕ} (p : EuclideanSpace ℝ (Fin D)) : Fin 5 → EuclideanSpace ℝ (Fin D) :=
  fun e ↦ if e = 1 ∨ e = 4 then p else 0

/-- Unfolding characterization of `dtEdgeMom`. -/
theorem dtEdgeMom_def {D : ℕ} (p : EuclideanSpace ℝ (Fin D)) :
    dtEdgeMom p = fun e ↦ if e = 1 ∨ e = 4 then p else 0 := by funext e; rw [dtEdgeMom]

/-- Conserved vertex external momenta for `dtGraph` (`P 0 = p`, `P 3 = -p`, others `0`). -/
def dtExtMom {D : ℕ} (p : EuclideanSpace ℝ (Fin D)) : Fin 4 → EuclideanSpace ℝ (Fin D) :=
  fun v ↦ if v = 0 then p else if v = 3 then -p else 0

/-- Unfolding characterization of `dtExtMom`. -/
theorem dtExtMom_def {D : ℕ} (p : EuclideanSpace ℝ (Fin D)) :
    dtExtMom p = fun v ↦ if v = 0 then p else if v = 3 then -p else 0 := by
  funext v; rw [dtExtMom]

/-- Appendix A edge masses (`m_1 = m_2 = m₀`, others `0`, `feynsamp.tex:1060`). -/
def dtMass (m₀ : ℝ) : Fin 5 → ℝ := fun e ↦ if e = 1 ∨ e = 2 then m₀ else 0

/-- Unfolding characterization of `dtMass`. -/
theorem dtMass_def (m₀ : ℝ) : dtMass m₀ = fun e ↦ if e = 1 ∨ e = 2 then m₀ else 0 := by
  funext e; rw [dtMass]

private def dtTwoForestFinsets : Finset (Finset (Fin 5)) :=
  {{0, 1}, {0, 2}, {0, 3}, {0, 4}, {1, 2}, {1, 3}, {1, 4}, {2, 3}, {2, 4}, {3, 4}}

private lemma dt_twoForestSets_eq :
    dtGraph.twoForestSets =
      ((dtTwoForestFinsets.image fun s : Finset (Fin 5) ↦ (s : Set (Fin 5))) :
        Set (Set (Fin 5))) := by
  have hbi :
      (dtTreeFinsets.biUnion fun s : Finset (Fin 5) ↦ s.image fun e ↦ s.erase e) =
        dtTwoForestFinsets := by
    decide
  ext F
  rw [dtGraph_connected.mem_twoForestSets_iff_exists_sdiff_singleton, Finset.mem_coe,
    Finset.mem_image, ← hbi]
  simp only [Finset.mem_biUnion, Finset.mem_image]
  constructor
  · rintro ⟨T, hT, e, he, rfl⟩
    rw [dt_spanningTreeSets_eq, Finset.mem_coe, Finset.mem_image] at hT
    obtain ⟨s, hs, rfl⟩ := hT
    exact ⟨s.erase e, ⟨s, hs, e, Finset.mem_coe.mp he, rfl⟩, by simp [Finset.coe_erase]⟩
  · rintro ⟨s', ⟨s, hs, e, he, rfl⟩, rfl⟩
    exact ⟨s, dt_mem_spanningTreeSets_of_mem_dtTreeFinsets hs, e, Finset.mem_coe.mpr he,
      by simp [Finset.coe_erase]⟩

private lemma dt_twoForestOtherVerts_eq {s : Finset (Fin 5)} {c : Finset (Fin 4)}
    (h0 : (0 : Fin 4) ∉ c)
    (hsep : ∀ e ∈ s,
      ((![(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)] : Fin 5 → Fin 4 × Fin 4) e).1 ∈ c ↔
        ((![(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)] : Fin 5 → Fin 4 × Fin 4) e).2 ∈ c)
    (hreach : ∀ v : Fin 4, v ∉ c → (dtGraph.restrict (s : Set (Fin 5))).Reachable 0 v) :
    dtGraph.twoForestOtherVerts (s : Set (Fin 5)) ⟨0, by simp⟩ = (c : Set (Fin 4)) := by
  ext v
  simp only [Graph.mem_twoForestOtherVerts_iff, dtGraph_vertexSet, Set.mem_univ, true_and,
    Finset.mem_coe]
  refine ⟨fun hnr ↦ by_contra fun hvc ↦ hnr (hreach v hvc), fun hvc hr ↦ hr.elim fun w ↦ ?_⟩
  have hinv : ∀ {x y : Fin 4}, (dtGraph.restrict (s : Set (Fin 5))).Walk x y → x ∉ c → y ∉ c := by
    intro x y q hx; induction q with
    | nil => exact hx
    | @cons _ z _ e he _ ih =>
      rw [Graph.restrict_isLink] at he; rw [dtGraph] at he
      rcases he.2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ih (fun hz ↦ hx ((hsep e he.1).mpr hz))
      · exact ih (fun hz ↦ hx ((hsep e he.1).mp hz))
  exact hinv w h0 hvc

/-- Explicit second Symanzik polynomial of `dtGraph` (`feynsamp.tex:1065-1067`). -/
theorem dtGraph_secondSymanzikPoly {D : ℕ} (p : EuclideanSpace ℝ (Fin D)) (m₀ : ℝ)
    (x : Fin 5 → ℝ) :
    dtGraph.secondSymanzikPoly D (dtExtMom p) (fun e ↦ dtMass m₀ e ^ 2) x =
      ‖p‖ ^ 2 * (x 1 * x 2 * x 3 + x 0 * x 2 * x 4 + x 0 * x 1 * x 2 + x 2 * x 3 * x 4 +
          x 1 * x 3 * x 4 + x 0 * x 3 * x 4 + x 0 * x 1 * x 4 + x 0 * x 1 * x 3) +
        m₀ ^ 2 * dtGraph.firstSymanzikPoly x * (x 1 + x 2) := by
  have hPcons : ∑ᶠ v ∈ V(dtGraph), dtExtMom p v = 0 := by
    rw [dtGraph_vertexSet, finsum_mem_eq_finite_toFinset_sum _ Set.finite_univ,
      Set.Finite.toFinset_univ, Fin.sum_univ_four, dtExtMom_def]
    simp
  rw [dtGraph.secondSymanzikPoly_eq_twoForestOtherVerts hPcons (fun e ↦ dtMass m₀ e ^ 2) x
    ⟨0, by simp⟩]
  have hm : ∑ᶠ e ∈ E(dtGraph), x e * dtMass m₀ e ^ 2 = m₀ ^ 2 * (x 1 + x 2) := by
    rw [dtGraph_edgeSet, finsum_mem_eq_finite_toFinset_sum _ Set.finite_univ,
      Set.Finite.toFinset_univ, Fin.sum_univ_five, dtMass_def]
    simp only [Fin.isValue, zero_ne_one, ↓reduceIte, or_self, true_or, or_true, Fin.reduceEq]
    ring
  rw [hm, dt_twoForestSets_eq, finsum_mem_eq_finite_toFinset_sum _ (Finset.finite_toSet _),
    Finset.coe_injective (Set.Finite.coe_toFinset _),
    Finset.sum_image (fun _ _ _ _ h ↦ Finset.coe_injective h)]
  have hprod (s : Finset (Fin 5)) :
      ∏ᶠ e ∈ E(dtGraph) \ (s : Set (Fin 5)), x e = ∏ e : Fin 5, if e ∈ s then 1 else x e := by
    rw [dtGraph_edgeSet, ← Finset.coe_univ, ← Finset.coe_sdiff,
      finprod_mem_eq_finite_toFinset_prod _ (Finset.finite_toSet _),
      Finset.coe_injective (Set.Finite.coe_toFinset _), Finset.sdiff_eq_filter, Finset.prod_filter]
    exact Finset.prod_congr rfl fun e _ ↦ by by_cases h : e ∈ s <;> simp [h]
  have hf_sum (s : Finset (Fin 5)) (c : Finset (Fin 4))
      (h : dtGraph.twoForestOtherVerts (s : Set (Fin 5)) ⟨0, by simp⟩ = (c : Set (Fin 4))) :
      ‖∑ᶠ v ∈ dtGraph.twoForestOtherVerts (s : Set (Fin 5)) ⟨0, by simp⟩, dtExtMom p v‖ ^ 2 =
        ‖∑ v ∈ c, dtExtMom p v‖ ^ 2 := by
    rw [h, finsum_mem_eq_finite_toFinset_sum _ (Finset.finite_toSet _),
      Finset.coe_injective (Set.Finite.coe_toFinset _)]
  have r01 {s : Finset (Fin 5)} (h : (0 : Fin 5) ∈ s) :=
    dt_rlink (Finset.mem_coe.mpr h) (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)
  have r02 {s : Finset (Fin 5)} (h : (1 : Fin 5) ∈ s) :=
    dt_rlink (Finset.mem_coe.mpr h) (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)
  have r12 {s : Finset (Fin 5)} (h : (2 : Fin 5) ∈ s) :=
    dt_rlink (Finset.mem_coe.mpr h) (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)
  have r13 {s : Finset (Fin 5)} (h : (3 : Fin 5) ∈ s) :=
    dt_rlink (Finset.mem_coe.mpr h) (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)
  have r23 {s : Finset (Fin 5)} (h : (4 : Fin 5) ∈ s) :=
    dt_rlink (Finset.mem_coe.mpr h) (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)
  have ov01 := dt_twoForestOtherVerts_eq (s := {0, 1}) (c := {3}) (by decide) (by decide)
    fun v hv ↦ by
      fin_cases v <;> first | exact .refl (by simp) | exact r01 (by decide) |
        exact r02 (by decide) | exact absurd hv (by decide)
  have ov02 := dt_twoForestOtherVerts_eq (s := {0, 2}) (c := {3}) (by decide) (by decide)
    fun v hv ↦ by
      fin_cases v <;> first | exact .refl (by simp) | exact r01 (by decide) |
        exact (r01 (by decide)).trans (r12 (by decide)) | exact absurd hv (by decide)
  have ov03 := dt_twoForestOtherVerts_eq (s := {0, 3}) (c := {2}) (by decide) (by decide)
    fun v hv ↦ by
      fin_cases v <;> first | exact .refl (by simp) | exact r01 (by decide) |
        exact (r01 (by decide)).trans (r13 (by decide)) | exact absurd hv (by decide)
  have ov04 := dt_twoForestOtherVerts_eq (s := {0, 4}) (c := {2, 3}) (by decide) (by decide)
    fun v hv ↦ by
      fin_cases v <;> first | exact .refl (by simp) | exact r01 (by decide) |
        exact absurd hv (by decide)
  have ov12 := dt_twoForestOtherVerts_eq (s := {1, 2}) (c := {3}) (by decide) (by decide)
    fun v hv ↦ by
      fin_cases v <;> first | exact .refl (by simp) | exact r02 (by decide) |
        exact (r02 (by decide)).trans (r12 (by decide)).symm | exact absurd hv (by decide)
  have ov13 := dt_twoForestOtherVerts_eq (s := {1, 3}) (c := {1, 3}) (by decide) (by decide)
    fun v hv ↦ by
      fin_cases v <;> first | exact .refl (by simp) | exact r02 (by decide) |
        exact absurd hv (by decide)
  have ov14 := dt_twoForestOtherVerts_eq (s := {1, 4}) (c := {1}) (by decide) (by decide)
    fun v hv ↦ by
      fin_cases v <;> first | exact .refl (by simp) | exact r02 (by decide) |
        exact (r02 (by decide)).trans (r23 (by decide)) | exact absurd hv (by decide)
  have ov23 := dt_twoForestOtherVerts_eq (s := {2, 3}) (c := {1, 2, 3}) (by decide) (by decide)
    fun v hv ↦ by fin_cases v <;> first | exact .refl (by simp) | exact absurd hv (by decide)
  have ov24 := dt_twoForestOtherVerts_eq (s := {2, 4}) (c := {1, 2, 3}) (by decide) (by decide)
    fun v hv ↦ by fin_cases v <;> first | exact .refl (by simp) | exact absurd hv (by decide)
  have ov34 := dt_twoForestOtherVerts_eq (s := {3, 4}) (c := {1, 2, 3}) (by decide) (by decide)
    fun v hv ↦ by fin_cases v <;> first | exact .refl (by simp) | exact absurd hv (by decide)
  simp_rw [hprod]
  rw [dtTwoForestFinsets]
  repeat rw [Finset.sum_insert (by decide)]
  rw [Finset.sum_singleton]
  rw [hf_sum _ _ ov01, hf_sum _ _ ov02, hf_sum _ _ ov03, hf_sum _ _ ov04, hf_sum _ _ ov12,
    hf_sum _ _ ov13, hf_sum _ _ ov14, hf_sum _ _ ov23, hf_sum _ _ ov24, hf_sum _ _ ov34]
  simp only [Fin.prod_univ_five, Finset.mem_insert, Finset.mem_singleton, Finset.sum_singleton,
    dtExtMom_def, Fin.isValue, Fin.reduceEq, ↓reduceIte]
  simp only [norm_neg, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    zero_mul, zero_add]
  norm_num; ring

/-- Explicit loop Laplacian `L` of `dtM` (`feynsamp.tex:1273-1277`). -/
theorem schwingerLaplacian_dtM (x : Fin 5 → ℝ) :
    schwingerLaplacian dtM x =
      Matrix.of ![![x 0 + x 1 + x 2, -x 2], ![-x 2, x 2 + x 3 + x 4]] := by
  ext i j; rw [schwingerLaplacian_apply, dtM_def, Fin.sum_univ_five]
  fin_cases i <;> fin_cases j <;> norm_num

/-- Determinant of `schwingerLaplacian dtM x` equals `dtGraph.firstSymanzikPoly x`. -/
theorem det_schwingerLaplacian_dtM (x : Fin 5 → ℝ) :
    (schwingerLaplacian dtM x).det = dtGraph.firstSymanzikPoly x := by
  rw [schwingerLaplacian_dtM, Matrix.det_fin_two, dtGraph_firstSymanzikPoly]; norm_num; ring

/-- Inverse loop Laplacian `L⁻¹` (`feynsamp.tex:1291-1295`). -/
theorem inv_schwingerLaplacian_dtM {x : Fin 5 → ℝ} (hx : dtGraph.firstSymanzikPoly x ≠ 0) :
    (schwingerLaplacian dtM x)⁻¹ =
      (dtGraph.firstSymanzikPoly x)⁻¹ •
        Matrix.of ![![x 2 + x 3 + x 4, x 2], ![x 2, x 0 + x 1 + x 2]] := by
  refine Matrix.inv_eq_right_inv ?_
  have hU := dtGraph_firstSymanzikPoly x
  ext i j; rw [schwingerLaplacian_dtM, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero] <;>
    field_simp [hx] <;> rw [hU] <;> ring

/-- Explicit shift vector `u` for `dtM` (`feynsamp.tex:1323-1326`). -/
theorem loopShiftVec_dtM {D : ℕ} (p : EuclideanSpace ℝ (Fin D)) (x : Fin 5 → ℝ) :
    loopShiftVec dtM (dtEdgeMom p) x = ![x 1 • p, x 4 • p] := by
  ext ℓ; rw [loopShiftVec_apply, dtM_def, dtEdgeMom_def, Fin.sum_univ_five]
  fin_cases ℓ <;> simp

/-- Explicit upper-triangular Cholesky factor `Q` (`feynsamp.tex:1301-1308`, `L = Qᵀ * Q`). -/
noncomputable def dtQ (x : Fin 5 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![
    ![Real.sqrt (x 0 + x 1 + x 2), -x 2 / Real.sqrt (x 0 + x 1 + x 2)],
    ![0, Real.sqrt (dtGraph.firstSymanzikPoly x / (x 0 + x 1 + x 2))]]

/-- Unfolding characterization of `dtQ`. -/
theorem dtQ_def (x : Fin 5 → ℝ) : dtQ x = Matrix.of ![
    ![Real.sqrt (x 0 + x 1 + x 2), -x 2 / Real.sqrt (x 0 + x 1 + x 2)],
    ![0, Real.sqrt (dtGraph.firstSymanzikPoly x / (x 0 + x 1 + x 2))]] := by rw [dtQ]

/-- `(dtQ x)ᵀ` is lower triangular and `(dtQ x)ᵀ * dtQ x = L`. -/
theorem dtQ_transpose_mul_self {x : Fin 5 → ℝ} (hx : ∀ e, 0 < x e) :
    (dtQ x)ᵀ.IsLowerTriangular ∧ (dtQ x)ᵀ * dtQ x = schwingerLaplacian dtM x := by
  have hs : 0 < x 0 + x 1 + x 2 := by linarith [hx 0, hx 1, hx 2]
  have hs_ne : Real.sqrt (x 0 + x 1 + x 2) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hU : 0 ≤ dtGraph.firstSymanzikPoly x := dtGraph.firstSymanzikPoly_nonneg fun e _ ↦ (hx e).le
  have hUeq : dtGraph.firstSymanzikPoly x = (x 0 + x 1 + x 2) * (x 2 + x 3 + x 4) - x 2 ^ 2 := by
    rw [dtGraph_firstSymanzikPoly]; ring
  refine ⟨fun i j (hij : i < j) ↦ by
    fin_cases i <;> fin_cases j <;> first | exact absurd hij (by decide) | simp [dtQ_def], ?_⟩
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two, schwingerLaplacian_dtM, dtQ_def]
  fin_cases i <;> fin_cases j <;> simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one,
    Matrix.transpose_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    mul_zero, zero_mul, add_zero]
  · exact Real.mul_self_sqrt hs.le
  · field_simp
  · field_simp
  · rw [Real.mul_self_sqrt (div_nonneg hU hs.le), neg_div, mul_neg, neg_mul, neg_neg,
      div_mul_div_comm, Real.mul_self_sqrt hs.le, ← sq, ← add_div, hUeq]
    field_simp [hs.ne']; ring

/-- Repaired inverse `Q⁻¹` (`+x 2 / √(x 0 + x 1 + x 2)` at `(0,1)`, `feynsamp.tex:1314-1318`). -/
noncomputable def dtQInvTrue (x : Fin 5 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (dtGraph.firstSymanzikPoly x))⁻¹ • Matrix.of ![
    ![Real.sqrt (dtGraph.firstSymanzikPoly x / (x 0 + x 1 + x 2)),
      x 2 / Real.sqrt (x 0 + x 1 + x 2)],
    ![0, Real.sqrt (x 0 + x 1 + x 2)]]

/-- Unfolding characterization of `dtQInvTrue`. -/
theorem dtQInvTrue_def (x : Fin 5 → ℝ) : dtQInvTrue x =
    (Real.sqrt (dtGraph.firstSymanzikPoly x))⁻¹ • Matrix.of ![
      ![Real.sqrt (dtGraph.firstSymanzikPoly x / (x 0 + x 1 + x 2)),
        x 2 / Real.sqrt (x 0 + x 1 + x 2)],
      ![0, Real.sqrt (x 0 + x 1 + x 2)]] := by rw [dtQInvTrue]

/-- Literal source `Q⁻¹` with `-x 2 / √(x 0 + x 1 + x 2)` at `(0,1)` (`feynsamp.tex:1316`). -/
noncomputable def dtQInvLit (x : Fin 5 → ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  (Real.sqrt (dtGraph.firstSymanzikPoly x))⁻¹ • Matrix.of ![
    ![Real.sqrt (dtGraph.firstSymanzikPoly x / (x 0 + x 1 + x 2)),
      -x 2 / Real.sqrt (x 0 + x 1 + x 2)],
    ![0, Real.sqrt (x 0 + x 1 + x 2)]]

/-- Unfolding characterization of `dtQInvLit`. -/
theorem dtQInvLit_def (x : Fin 5 → ℝ) : dtQInvLit x =
    (Real.sqrt (dtGraph.firstSymanzikPoly x))⁻¹ • Matrix.of ![
      ![Real.sqrt (dtGraph.firstSymanzikPoly x / (x 0 + x 1 + x 2)),
        -x 2 / Real.sqrt (x 0 + x 1 + x 2)],
      ![0, Real.sqrt (x 0 + x 1 + x 2)]] := by rw [dtQInvLit]

/-- `dtQ x * dtQInvTrue x = 1` for all `x > 0`. -/
theorem dtQ_mul_dtQInvTrue {x : Fin 5 → ℝ} (hx : ∀ e, 0 < x e) : dtQ x * dtQInvTrue x = 1 := by
  have hs : 0 < x 0 + x 1 + x 2 := by linarith [hx 0, hx 1, hx 2]
  have hs_ne : Real.sqrt (x 0 + x 1 + x 2) ≠ 0 := (Real.sqrt_pos.mpr hs).ne'
  have hU : 0 < dtGraph.firstSymanzikPoly x := dtGraph.firstSymanzikPoly_pos dtGraph_connected
    fun e _ ↦ hx e
  ext i j; rw [dtQ_def, dtQInvTrue_def, Matrix.mul_smul, Matrix.smul_apply, Matrix.mul_apply,
    Fin.sum_univ_two, smul_eq_mul]
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.isValue, Fin.zero_eta, Fin.mk_one, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.one_apply, ↓reduceIte, zero_ne_one, one_ne_zero, mul_zero,
      zero_mul, add_zero, zero_add]
  · rw [← Real.sqrt_mul hs.le, mul_div_cancel₀ _ hs.ne', inv_mul_cancel₀ (Real.sqrt_pos.mpr hU).ne']
  · field_simp; ring
  · rw [← Real.sqrt_mul (div_nonneg hU.le hs.le), div_mul_cancel₀ _ hs.ne',
      inv_mul_cancel₀ (Real.sqrt_pos.mpr hU).ne']

/-- **Erratum 3 (`feynsamp.tex:1316`)**: `dtQ (fun _ ↦ 1) * dtQInvLit (fun _ ↦ 1) ≠ 1`. -/
theorem dtQ_mul_dtQInvLit_ne_one : dtQ (fun _ ↦ 1) * dtQInvLit (fun _ ↦ 1) ≠ 1 := by
  intro h
  have h01 := congr_fun (congr_fun h 0) 1
  rw [Matrix.mul_apply, Fin.sum_univ_two, dtQ_def, dtQInvLit_def] at h01
  simp only [Matrix.smul_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
    smul_eq_mul, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1)] at h01
  have hU : dtGraph.firstSymanzikPoly (fun _ ↦ (1 : ℝ)) = 8 := by
    rw [dtGraph_firstSymanzikPoly]; norm_num
  have hs3 : Real.sqrt ((1 : ℝ) + 1 + 1) ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [hU] at h01; field_simp at h01; linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 8)]

private lemma prod_finset_card_two_le {x : Fin 5 → ℝ} (hx : ∀ e, 0 < x e) (hanti : StrictAnti x)
    {s : Finset (Fin 5)} (hs : s.card = 3) (hne : Finset.univ \ s ≠ {0, 1}) :
    ∏ e ∈ Finset.univ \ s, x e ≤ x 0 * x 2 := by
  have hsc : (Finset.univ \ s).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ s), Finset.card_univ, Fintype.card_fin, hs]
  obtain ⟨a, b, hab, heq⟩ := Finset.card_eq_two.mp hsc
  wlog hlt : a < b
  · exact this hx hanti hs hne hsc b a hab.symm (by rw [heq, Finset.pair_comm])
      (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  rw [heq, Finset.prod_pair hab]
  rcases eq_or_ne a 0 with rfl | ha0
  · have hb1 : b ≠ 1 := fun hb1 ↦ hne (heq ▸ hb1 ▸ rfl)
    have h2b : (2 : Fin 5) ≤ b := Fin.le_def.mpr (by
      have : (0 : ℕ) < b.val := hlt; have : b.val ≠ 1 := fun h ↦ hb1 (Fin.ext h); omega)
    exact mul_le_mul_of_nonneg_left (hanti.antitone h2b) (hx 0).le
  · have h2b : (2 : Fin 5) ≤ b := Fin.le_def.mpr (by
      have : (1 : ℕ) ≤ a.val := Fin.pos_iff_ne_zero.mpr ha0
      have : a.val < b.val := hlt; omega)
    exact mul_le_mul (hanti.antitone (Fin.zero_le a)) (hanti.antitone h2b) (hx b).le (hx 0).le

/-- In sector `σ` (`x 0 > x 1 > x 2 > x 3 > x 4 > 0`), `firstSymanzikTrop dtGraph x = x 0 * x 2`. -/
theorem dtGraph_firstSymanzikTrop {x : Fin 5 → ℝ} (hx : ∀ e, 0 < x e) (hanti : StrictAnti x) :
    firstSymanzikTrop dtGraph x = x 0 * x 2 := by
  have h134 : ({1, 3, 4} : Set (Fin 5)) ∈ dtGraph.spanningTreeSets := by
    simpa using dt_mem_spanningTreeSets_of_mem_dtTreeFinsets (s := {1, 3, 4}) (by decide)
  rw [firstSymanzikTrop_eq_sup_spanningTrees dtGraph ⟨{1, 3, 4}, h134⟩ x]
  refine le_antisymm (Finset.sup'_le _ _ fun T hT ↦ ?_) ?_
  · rw [dtGraph.finite_spanningTreeSets.mem_toFinset, dt_spanningTreeSets_eq, Finset.mem_coe,
      Finset.mem_image] at hT
    obtain ⟨s, hs, rfl⟩ := hT
    have hs_card : s.card = 3 := by revert s hs; decide
    have hs_ne : Finset.univ \ s ≠ {0, 1} := by revert s hs; decide
    rw [dtGraph_edgeSet, ← Finset.coe_univ, ← Finset.coe_sdiff,
      finprod_mem_eq_finite_toFinset_prod _ (Finset.finite_toSet _),
      Finset.coe_injective (Set.Finite.coe_toFinset _)]
    exact prod_finset_card_two_le hx hanti hs_card hs_ne
  · refine le_trans ?_ (Finset.le_sup' _ (dtGraph.finite_spanningTreeSets.mem_toFinset.mpr h134))
    rw [dtGraph_edgeSet, show (Set.univ \ ({1, 3, 4} : Set (Fin 5))) = {0, 2} from by
      ext e; fin_cases e <;> decide, finprod_mem_pair (by decide : (0 : Fin 5) ≠ 2)]

/-- In sector `σ` under `0 < ‖p‖ ^ 2 ∨ 0 < m₀ ^ 2`, `secondSymanzikTrop = x 0 * x 1 * x 2`. -/
theorem dtGraph_secondSymanzikTrop {D : ℕ} {p : EuclideanSpace ℝ (Fin D)} {m₀ : ℝ}
    (hpm : 0 < ‖p‖ ^ 2 ∨ 0 < m₀ ^ 2) {x : Fin 5 → ℝ} (hx : ∀ e, 0 < x e) (hanti : StrictAnti x) :
    secondSymanzikTrop dtGraph D (dtExtMom p) (dtMass m₀) x = x 0 * x 1 * x 2 := by
  have h134 : ({1, 3, 4} : Set (Fin 5)) ∈ dtGraph.spanningTreeSets := by
    simpa using dt_mem_spanningTreeSets_of_mem_dtTreeFinsets (s := {1, 3, 4}) (by decide)
  have hPcons : ∑ᶠ v ∈ V(dtGraph), dtExtMom p v = 0 := by
    rw [dtGraph_vertexSet, finsum_mem_eq_finite_toFinset_sum _ Set.finite_univ,
      Set.Finite.toFinset_univ, Fin.sum_univ_four, dtExtMom_def]
    simp
  have hF34_mem : ({3, 4} : Set (Fin 5)) ∈ dtGraph.twoForestSets :=
    dtGraph_connected.mem_twoForestSets_iff_exists_sdiff_singleton.mpr
      ⟨{1, 3, 4}, h134, 1, by simp, by ext e; fin_cases e <;> decide⟩
  have hF34_cut : ‖dtGraph.twoForestCutFlow {3, 4} (dtExtMom p)‖ = ‖p‖ := by
    have hsq := dtGraph.norm_twoForestCutFlow_sq_eq_twoForestOtherVerts hF34_mem hPcons
      ⟨3, by simp⟩
    have hother : dtGraph.twoForestOtherVerts {3, 4} ⟨3, by simp⟩ = {0} := by
      ext v; rw [Graph.mem_twoForestOtherVerts_iff]; simp only [dtGraph_vertexSet, Set.mem_univ,
        true_and, Set.mem_singleton_iff]
      refine ⟨fun hnr ↦ ?_, fun hv ↦ hv ▸ dt_not_reachable_of_avoid (S := {3, 4}) (v₀ := 3)
        (w₀ := 0) (fun e he _ _ hl ↦ by
          rw [dtGraph] at hl
          rcases he with rfl | rfl <;> rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
        (by decide)⟩
      fin_cases v
      · rfl
      · exact absurd (dt_rlink (e := 3) (by simp) (by rw [dtGraph]; exact .inr ⟨rfl, rfl⟩)) hnr
      · exact absurd (dt_rlink (e := 4) (by simp) (by rw [dtGraph]; exact .inr ⟨rfl, rfl⟩)) hnr
      · exact absurd (Graph.Reachable.refl (by simp)) hnr
    rw [hother, finsum_mem_singleton, dtExtMom_def] at hsq
    simp only [↓reduceIte] at hsq
    exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
  have hp_ne : 0 < ‖p‖ ^ 2 → ‖p‖ ≠ 0 := fun hp h0 ↦ by simp [h0] at hp
  have hsupp : (dtGraph.secondSymanzikMvPoly D (dtExtMom p)
      (fun e ↦ (dtMass m₀ e) ^ 2)).support.Nonempty := by
    rcases hpm with hp | hm
    · exact ⟨_, (support_secondSymanzikMvPoly dtGraph D (dtExtMom p) (dtMass m₀)).mpr
        (.inl ⟨{3, 4}, hF34_mem, by rw [hF34_cut]; exact hp_ne hp, rfl⟩)⟩
    · exact ⟨_, (support_secondSymanzikMvPoly dtGraph D (dtExtMom p) (dtMass m₀)).mpr
        (.inr ⟨{1, 3, 4}, h134, 1, by simp,
          by rw [dtMass_def]; norm_num; exact sq_pos_iff.mp hm, rfl⟩)⟩
  refine le_antisymm (secondSymanzikTrop_le hsupp (fun F hF _ ↦ ?_) (fun T hT e _ hm ↦ ?_)) ?_
  · obtain ⟨T, hT, e₀, he₀, rfl⟩ :=
      dtGraph_connected.mem_twoForestSets_iff_exists_sdiff_singleton.mp hF
    have hTcard : T.ncard = 3 := by
      have := (dtGraph.mem_spanningTreeSets_iff_connected_and_ncard.mp hT).2.2
      simp at this; omega
    have hFcard : (T \ {e₀}).ncard = 2 := by
      rw [Set.ncard_sdiff (Set.singleton_subset_iff.mpr he₀), Set.ncard_singleton, hTcard]
    let Sf : Finset (Fin 5) := (Set.toFinite (E(dtGraph) \ (T \ {e₀}))).toFinset
    have hS_card : Sf.card = 3 := by
      rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
      have hd := Set.ncard_sdiff_add_ncard_of_subset (s := T \ {e₀}) (t := E(dtGraph))
        (Set.sdiff_subset.trans (Set.subset_univ _)) (Set.toFinite _)
      rw [dtGraph_edgeSet] at hd ⊢
      rw [Set.ncard_univ, Nat.card_eq_fintype_card, Fintype.card_fin, hFcard] at hd
      omega
    let g := Sf.orderEmbOfFin hS_card
    have hg01 : g 0 < g 1 := g.strictMono (by decide : (0 : Fin 3) < 1)
    have hg12 : g 1 < g 2 := g.strictMono (by decide : (1 : Fin 3) < 2)
    have h1le : (1 : Fin 5) ≤ g 1 := Fin.pos_iff_ne_zero.mpr fun h0 ↦ Fin.not_lt_zero _ (h0 ▸ hg01)
    have h2le : (2 : Fin 5) ≤ g 2 := by
      have : (g 0).val < (g 1).val := hg01; have : (g 1).val < (g 2).val := hg12
      exact Fin.le_def.mpr (by omega)
    have himg : Finset.image g Finset.univ = Sf := Finset.coe_injective (by simp [g])
    rw [finprod_mem_eq_finite_toFinset_prod _ (Set.toFinite _),
      show (Set.toFinite _).toFinset = Sf from Finset.coe_injective (by simp [Sf]),
      ← himg, Finset.prod_image (fun _ _ _ _ h ↦ g.injective h), Fin.prod_univ_three]
    exact mul_le_mul (mul_le_mul (hanti.antitone (Fin.zero_le _)) (hanti.antitone h1le)
      (hx _).le (hx 0).le) (hanti.antitone h2le) (hx _).le (mul_pos (hx 0) (hx 1)).le
  · rw [dt_spanningTreeSets_eq, Finset.mem_coe, Finset.mem_image] at hT
    obtain ⟨s, hs, rfl⟩ := hT
    have hs_card : s.card = 3 := by revert s hs; decide
    have hs_ne : Finset.univ \ s ≠ {0, 1} := by revert s hs; decide
    have hleU : ∏ᶠ f ∈ E(dtGraph) \ (s : Set (Fin 5)), x f ≤ x 0 * x 2 := by
      rw [dtGraph_edgeSet, ← Finset.coe_univ, ← Finset.coe_sdiff,
        finprod_mem_eq_finite_toFinset_prod _ (Finset.finite_toSet _),
        Finset.coe_injective (Set.Finite.coe_toFinset _)]
      exact prod_finset_card_two_le hx hanti hs_card hs_ne
    have he12 : e = 1 ∨ e = 2 := by rw [dtMass_def] at hm; by_contra h; simp [h] at hm
    have hxe : x e ≤ x 1 := he12.elim (fun h ↦ h ▸ le_rfl)
      (fun h ↦ h ▸ hanti.antitone (by decide : (1 : Fin 5) ≤ 2))
    exact (mul_le_mul hleU hxe (hx e).le (mul_pos (hx 0) (hx 2)).le).trans_eq (by ring)
  · rcases hpm with hp | hm
    · rw [show x 0 * x 1 * x 2 = ∏ᶠ e ∈ E(dtGraph) \ ({3, 4} : Set (Fin 5)), x e from by
        rw [dtGraph_edgeSet, show (Set.univ \ ({3, 4} : Set (Fin 5))) = {0, 1, 2} from by
          ext e; fin_cases e <;> decide,
          finprod_mem_insert _ (by decide) (Set.toFinite _),
          finprod_mem_pair (by decide : (1 : Fin 5) ≠ 2)]; ring]
      exact le_secondSymanzikTrop_of_mem_twoForestSets x hF34_mem (by rw [hF34_cut]; exact hp_ne hp)
    · rw [show x 0 * x 1 * x 2 = (∏ᶠ f ∈ E(dtGraph) \ ({1, 3, 4} : Set (Fin 5)), x f) * x 1 from by
        rw [dtGraph_edgeSet, show (Set.univ \ ({1, 3, 4} : Set (Fin 5))) = {0, 2} from by
          ext e; fin_cases e <;> decide,
          finprod_mem_pair (by decide : (0 : Fin 5) ≠ 2)]; ring]
      exact le_secondSymanzikTrop_of_massive x h134 (by simp)
        (by rw [dtMass_def]; norm_num; exact sq_pos_iff.mp hm)

/-- On `tropGaugeSector 4` (with `x 0 = 1`), `symanzikTropQuot = x 1` (`feynsamp.tex:1086`). -/
theorem dtGraph_symanzikTropQuot {D : ℕ} {p : EuclideanSpace ℝ (Fin D)} {m₀ : ℝ}
    (hpm : 0 < ‖p‖ ^ 2 ∨ 0 < m₀ ^ 2) {y : Fin 4 → ℝ} (hy : y ∈ tropGaugeSector 4) :
    symanzikTropQuot dtGraph D (dtExtMom p) (dtMass m₀) (Fin.cons 1 y) = y 0 := by
  have hy' := (mem_tropGaugeSector_iff 4 y).mp hy
  have hx : ∀ e : Fin 5, 0 < Fin.cons (α := fun _ ↦ ℝ) 1 y e := Fin.cases one_pos hy'.1
  have hanti : StrictAnti (Fin.cons (α := fun _ ↦ ℝ) 1 y) := fun i j hij ↦ by
    induction i using Fin.cases with
    | zero => induction j using Fin.cases with
      | zero => exact absurd hij (lt_irrefl _)
      | succ j' => exact hy'.2.1 j'
    | succ i' => induction j using Fin.cases with
      | zero => exact absurd hij (Fin.not_lt_zero _)
      | succ j' => exact hy'.2.2 i' j' (Fin.succ_lt_succ_iff.mp hij)
  rw [symanzikTropQuot_def, dtGraph_secondSymanzikTrop hpm hx hanti,
    dtGraph_firstSymanzikTrop hx hanti]
  simp only [Fin.cons_zero, one_mul]
  exact mul_div_cancel_right₀ _ (hx 2).ne'

private lemma dt_componentCount_of_map {S : Set (Fin 5)} {k : ℕ} (f : Fin 4 → Fin k)
    (hinv : ∀ e ∈ S, ∀ a b, dtGraph.IsLink e a b → f a = f b)
    (hinj : ∀ a b, f a = f b → (dtGraph.restrict S).Reachable a b)
    (hsurj : Function.Surjective f) : (dtGraph.restrict S).componentCount = k := by
  let H := dtGraph.restrict S
  have hwell : ∀ ⦃a b : V(H)⦄ (p : H.toSimpleGraph.Walk a b), p.IsPath → f a.1 = f b.1 :=
    fun a b p hp ↦ by
      induction p with
      | nil => rfl
      | @cons _ z _ hadj _ ih =>
        rw [H.toSimpleGraph_adj] at hadj
        obtain ⟨_, e, he⟩ := hadj
        rw [Graph.restrict_isLink] at he
        exact (hinv e he.1 _ _ he.2).trans (ih hp.of_cons)
  let φ : H.toSimpleGraph.ConnectedComponent → Fin k :=
    SimpleGraph.ConnectedComponent.lift (fun v ↦ f v.1) hwell
  have hφ_bij : Function.Bijective φ := by
    refine ⟨fun C₁ C₂ hC ↦ ?_, fun j ↦ ?_⟩
    · induction C₁ using SimpleGraph.ConnectedComponent.ind with | h a =>
      induction C₂ using SimpleGraph.ConnectedComponent.ind with | h b =>
      exact H.toSimpleGraph_connectedComponentMk_eq_iff.mpr (hinj a.1 b.1 hC)
    · obtain ⟨a, rfl⟩ := hsurj j
      exact ⟨H.toSimpleGraph.connectedComponentMk ⟨a, by simp [H]⟩, rfl⟩
  rw [H.componentCount_eq_natCard_toSimpleGraph, Nat.card_congr (Equiv.ofBijective φ hφ_bij),
    Nat.card_eq_fintype_card, Fintype.card_fin]

private lemma dt_loopCount_eq {S : Set (Fin 5)} {k m : ℕ}
    (hk : (dtGraph.restrict S).componentCount = k) (hS : S.ncard = m) :
    loopCount dtGraph S = m + k - 4 := by
  have h := (dtGraph.restrict S).ncard_vertexSet_add_cyclomaticNumber
  rw [← loopCount_def, hk, Graph.vertexSet_restrict, dtGraph_vertexSet, Graph.edgeSet_restrict,
    dtGraph_edgeSet, Set.univ_inter, hS, Set.ncard_univ, Nat.card_eq_fintype_card,
    Fintype.card_fin] at h
  omega

private lemma dt_deltaMM_zero_of_avoid {D : ℕ} {p : EuclideanSpace ℝ (Fin D)} {m₀ : ℝ}
    (hpm : 0 < ‖p‖ ^ 2 ∨ 0 < m₀ ^ 2) {S : Set (Fin 5)} (h1 : (1 : Fin 5) ∉ S)
    (havoid0 : ∀ e ∈ S, ∀ a b, dtGraph.IsLink e a b → a ≠ 0 ∧ b ≠ 0) :
    deltaMM dtGraph (dtExtMom p) (dtMass m₀) S = 0 := by
  rw [deltaMM_eq_zero_iff, isMassMomentumSpanning_iff]
  rintro ⟨_, hm, hcomp⟩
  rcases hpm with hp | hm0
  · let H := dtGraph.restrict S
    let C := H.connectedComponentOf 0 (by simp [H])
    have hV : V(C.1) = {0} := by
      ext v; rw [H.mem_vertexSet_connectedComponentOf_iff (by simp [H]), Set.mem_singleton_iff]
      refine ⟨fun hr ↦ by_contra fun hv0 ↦
          dt_not_reachable_of_avoid havoid0 hv0 hr.symm,
        fun h0 ↦ h0 ▸ Graph.Reachable.refl (by simp [H])⟩
    have hsum := hcomp C; rw [hV, finsum_mem_singleton, dtExtMom_def] at hsum
    simp only [↓reduceIte] at hsum; rw [hsum, norm_zero, sq, zero_mul] at hp
    exact lt_irrefl _ hp
  · exact h1 (hm 1 trivial (by rw [dtMass_def]; norm_num; exact sq_pos_iff.mp hm0))

/-- Generalized degree `ω({4}) = ν 4` (`feynsamp.tex:1125`). -/
theorem genDeg_dt_e5 (D : ℕ) (ν : Fin 5 → ℝ) {p : EuclideanSpace ℝ (Fin D)} {m₀ : ℝ}
    (hpm : 0 < ‖p‖ ^ 2 ∨ 0 < m₀ ^ 2) :
    genDeg dtGraph D ν (dtExtMom p) (dtMass m₀) {4} = ν 4 := by
  have hcomp : (dtGraph.restrict ({4} : Set (Fin 5))).componentCount = 3 :=
    dt_componentCount_of_map ![0, 1, 2, 2]
      (fun e he _ _ hl ↦ by
        rw [Set.mem_singleton_iff] at he; subst he; rw [dtGraph] at hl
        rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
      (fun a b hf ↦ by
        fin_cases a <;> fin_cases b <;> first
          | exact absurd hf (by decide)
          | exact Graph.Reachable.refl (by simp)
          | exact dt_rlink rfl (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)
          | exact dt_rlink rfl (by rw [dtGraph]; exact .inr ⟨rfl, rfl⟩))
      (fun j ↦ by fin_cases j <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩ | exact ⟨2, rfl⟩)
  have hl := dt_loopCount_eq hcomp (Set.ncard_singleton 4)
  have hd := dt_deltaMM_zero_of_avoid hpm (by decide : (1 : Fin 5) ∉ ({4} : Set (Fin 5)))
    (fun e he _ _ hl ↦ by
      rw [Set.mem_singleton_iff] at he; subst he; rw [dtGraph] at hl
      rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  rw [genDeg_of_nonempty dtGraph D ν _ _ (Set.singleton_nonempty 4), dtGraph_edgeSet,
    Set.inter_univ, finsum_mem_singleton, hl, hd]
  norm_num

/-- Generalized degree `ω({3, 4}) = ν 3 + ν 4` (`feynsamp.tex:1126`). -/
theorem genDeg_dt_e45 (D : ℕ) (ν : Fin 5 → ℝ) {p : EuclideanSpace ℝ (Fin D)} {m₀ : ℝ}
    (hpm : 0 < ‖p‖ ^ 2 ∨ 0 < m₀ ^ 2) :
    genDeg dtGraph D ν (dtExtMom p) (dtMass m₀) {3, 4} = ν 3 + ν 4 := by
  have hcomp : (dtGraph.restrict ({3, 4} : Set (Fin 5))).componentCount = 2 :=
    dt_componentCount_of_map ![0, 1, 1, 1]
      (fun e he _ _ hl ↦ by
        rw [dtGraph] at hl
        rcases he with rfl | rfl <;> rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
      (fun a b hf ↦ by
        have r13 := dt_rlink (S := {3, 4}) (e := 3) (by simp)
          (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)
        have r23 := dt_rlink (S := {3, 4}) (e := 4) (by simp)
          (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)
        fin_cases a <;> fin_cases b <;> first
          | exact absurd hf (by decide)
          | exact Graph.Reachable.refl (by simp)
          | exact r13 | exact r13.symm | exact r23 | exact r23.symm
          | exact r13.trans r23.symm | exact r23.trans r13.symm)
      (fun j ↦ by fin_cases j <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩)
  have hl := dt_loopCount_eq hcomp (Set.ncard_pair (by decide : (3 : Fin 5) ≠ 4))
  have hd := dt_deltaMM_zero_of_avoid hpm (by decide : (1 : Fin 5) ∉ ({3, 4} : Set (Fin 5)))
    (fun e he _ _ hl ↦ by
      rw [dtGraph] at hl
      rcases he with rfl | rfl <;> rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  rw [genDeg_of_nonempty dtGraph D ν _ _ (Set.insert_nonempty _ _), dtGraph_edgeSet,
    Set.inter_univ, finsum_mem_pair (by decide : (3 : Fin 5) ≠ 4), hl, hd]
  norm_num

/-- Generalized degree `ω({2, 3, 4}) = ν 2 + ν 3 + ν 4 - D/2` (`feynsamp.tex:1126`). -/
theorem genDeg_dt_e345 (D : ℕ) (ν : Fin 5 → ℝ) {p : EuclideanSpace ℝ (Fin D)} {m₀ : ℝ}
    (hpm : 0 < ‖p‖ ^ 2 ∨ 0 < m₀ ^ 2) :
    genDeg dtGraph D ν (dtExtMom p) (dtMass m₀) {2, 3, 4} = ν 2 + ν 3 + ν 4 - (D : ℝ) / 2 := by
  have hcomp : (dtGraph.restrict ({2, 3, 4} : Set (Fin 5))).componentCount = 2 :=
    dt_componentCount_of_map ![0, 1, 1, 1]
      (fun e he _ _ hl ↦ by
        rw [dtGraph] at hl
        rcases he with rfl | rfl | rfl <;> rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> rfl)
      (fun a b hf ↦ by
        have r13 := dt_rlink (S := {2, 3, 4}) (e := 3) (by simp)
          (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)
        have r23 := dt_rlink (S := {2, 3, 4}) (e := 4) (by simp)
          (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)
        fin_cases a <;> fin_cases b <;> first
          | exact absurd hf (by decide)
          | exact Graph.Reachable.refl (by simp)
          | exact r13 | exact r13.symm | exact r23 | exact r23.symm
          | exact r13.trans r23.symm | exact r23.trans r13.symm)
      (fun j ↦ by fin_cases j <;> first | exact ⟨0, rfl⟩ | exact ⟨1, rfl⟩)
  have hcard : ({2, 3, 4} : Set (Fin 5)).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
      Set.ncard_pair (by decide : (3 : Fin 5) ≠ 4)]
  have hl := dt_loopCount_eq hcomp hcard
  have hd := dt_deltaMM_zero_of_avoid hpm (by decide : (1 : Fin 5) ∉ ({2, 3, 4} : Set (Fin 5)))
    (fun e he _ _ hl ↦ by
      rw [dtGraph] at hl
      rcases he with rfl | rfl | rfl <;> rcases hl with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> decide)
  rw [genDeg_of_nonempty dtGraph D ν _ _ (Set.insert_nonempty _ _), dtGraph_edgeSet,
    Set.inter_univ, finsum_mem_insert _ (by decide) (Set.toFinite _),
    finsum_mem_pair (by decide : (3 : Fin 5) ≠ 4), hl, hd]
  norm_num; ring

/-- Generalized degree `ω({1, 2, 3, 4}) = ν 1 + ν 2 + ν 3 + ν 4 - D/2 - ω₀`. -/
theorem genDeg_dt_e2345 (D : ℕ) (ν : Fin 5 → ℝ) (p : EuclideanSpace ℝ (Fin D)) (m₀ : ℝ) :
    genDeg dtGraph D ν (dtExtMom p) (dtMass m₀) {1, 2, 3, 4} =
      ν 1 + ν 2 + ν 3 + ν 4 - (D : ℝ) / 2 - superficialDeg dtGraph D ν := by
  have r02 := dt_rlink (S := {1, 2, 3, 4}) (e := 1) (by simp)
    (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)
  have r21 := dt_rlink (S := {1, 2, 3, 4}) (e := 2) (by simp)
    (by rw [dtGraph]; exact .inr ⟨rfl, rfl⟩)
  have r23 := dt_rlink (S := {1, 2, 3, 4}) (e := 4) (by simp)
    (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)
  have hconn : (dtGraph.restrict ({1, 2, 3, 4} : Set (Fin 5))).Connected :=
    dt_restrict_connected_of (r02.trans r21) r02 (r02.trans r23)
  have hcard : ({1, 2, 3, 4} : Set (Fin 5)).ncard = 4 := by
    rw [Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
      Set.ncard_insert_of_notMem (by decide) (Set.toFinite _),
      Set.ncard_pair (by decide : (3 : Fin 5) ≠ 4)]
  have hl := dt_loopCount_eq (Graph.componentCount_eq_one_iff.mpr hconn) hcard
  have hd : deltaMM dtGraph (dtExtMom p) (dtMass m₀) {1, 2, 3, 4} = 1 := by
    rw [deltaMM_eq_one_iff, isMassMomentumSpanning_iff]
    refine ⟨Set.subset_univ _, fun e _ hm ↦ ?_, fun C ↦ ?_⟩
    · rw [dtMass_def] at hm; by_contra hmem
      exact hm (ite_eq_right fun h ↦ hmem (by rcases h with rfl | rfl <;> simp))
    · have hV : V(C.1) = Set.univ := by
        ext v; refine ⟨fun _ ↦ trivial, fun _ ↦ ?_⟩
        obtain ⟨u, hu⟩ := C.property.nonempty
        rw [C.eq_connectedComponentOf hu,
          (dtGraph.restrict _).mem_vertexSet_connectedComponentOf_iff
            (C.property.le.vertexSet_mono hu)]
        exact hconn.reachable (C.property.le.vertexSet_mono hu) (by simp)
      rw [hV, finsum_mem_eq_finite_toFinset_sum _ Set.finite_univ, Set.Finite.toFinset_univ,
        Fin.sum_univ_four, dtExtMom_def]
      simp
  rw [genDeg_of_nonempty dtGraph D ν _ _ (Set.insert_nonempty _ _), dtGraph_edgeSet,
    Set.inter_univ, finsum_mem_insert _ (by decide) (Set.toFinite _),
    finsum_mem_insert _ (by decide) (Set.toFinite _),
    finsum_mem_pair (by decide : (3 : Fin 5) ≠ 4), hl, hd]
  norm_num; ring

/-- Sector exponents for the double-triangle sector `σ` (`feynsamp.tex:1105-1107`). -/
noncomputable def dtSectorExp (D : ℕ) (ν : Fin 5 → ℝ) : Fin 4 → ℝ :=
  ![ν 1 - superficialDeg dtGraph D ν - 1, ν 2 - (D : ℝ) / 2 - 1, ν 3 - 1, ν 4 - 1]

/-- Unfolding characterization of `dtSectorExp`. -/
theorem dtSectorExp_def (D : ℕ) (ν : Fin 5 → ℝ) : dtSectorExp D ν =
    ![ν 1 - superficialDeg dtGraph D ν - 1, ν 2 - (D : ℝ) / 2 - 1, ν 3 - 1, ν 4 - 1] := by
  rw [dtSectorExp]

/-- Exact sector integral over `tropGaugeSector 4` via `lintegral_tropGaugeSector_tropFlatten`. -/
theorem lintegral_dtSector (D : ℕ) (ν : Fin 5 → ℝ) {p : EuclideanSpace ℝ (Fin D)} {m₀ : ℝ}
    (hpm : 0 < ‖p‖ ^ 2 ∨ 0 < m₀ ^ 2)
    (hω4 : 0 < genDeg dtGraph D ν (dtExtMom p) (dtMass m₀) {4})
    (hω34 : 0 < genDeg dtGraph D ν (dtExtMom p) (dtMass m₀) {3, 4})
    (hω234 : 0 < genDeg dtGraph D ν (dtExtMom p) (dtMass m₀) {2, 3, 4})
    (hω1234 : 0 < genDeg dtGraph D ν (dtExtMom p) (dtMass m₀) {1, 2, 3, 4}) :
    ∫⁻ y in tropGaugeSector 4, ∏ k : Fin 4, ENNReal.ofReal ((y k) ^ (dtSectorExp D ν k)) =
      ENNReal.ofReal ((genDeg dtGraph D ν (dtExtMom p) (dtMass m₀) {4} *
        genDeg dtGraph D ν (dtExtMom p) (dtMass m₀) {3, 4} *
        genDeg dtGraph D ν (dtExtMom p) (dtMass m₀) {2, 3, 4} *
        genDeg dtGraph D ν (dtExtMom p) (dtMass m₀) {1, 2, 3, 4})⁻¹) := by
  let ωs : Fin 4 → ℝ := ![
    genDeg dtGraph D ν (dtExtMom p) (dtMass m₀) {1, 2, 3, 4},
    genDeg dtGraph D ν (dtExtMom p) (dtMass m₀) {2, 3, 4},
    genDeg dtGraph D ν (dtExtMom p) (dtMass m₀) {3, 4},
    genDeg dtGraph D ν (dtExtMom p) (dtMass m₀) {4}]
  have hω : ∀ i, 0 < ωs i := fun i ↦ by fin_cases i <;> assumption
  have hα : ∀ k, dtSectorExp D ν k = ωs k - omegaNext ωs k - 1 := fun k ↦ by
    fin_cases k <;> simp [dtSectorExp_def, ωs, omegaNext_def,
      genDeg_dt_e5 D ν hpm, genDeg_dt_e45 D ν hpm, genDeg_dt_e345 D ν hpm,
      genDeg_dt_e2345 D ν p m₀] <;> ring
  have hmain := lintegral_tropGaugeSector_tropFlatten hω hα (fun _ ↦ 1)
  simp only [mul_one] at hmain
  rw [hmain, setLIntegral_one, MeasureTheory.volume_pi_pi, Real.volume_Ioo]
  simp only [sub_zero, ENNReal.ofReal_one, Finset.prod_const_one, mul_one, Fin.prod_univ_four]
  rw [← ENNReal.ofReal_mul (inv_pos.mpr (hω 0)).le,
    ← ENNReal.ofReal_mul (mul_nonneg (inv_pos.mpr (hω 0)).le (inv_pos.mpr (hω 1)).le),
    ← ENNReal.ofReal_mul (mul_nonneg (mul_nonneg (inv_pos.mpr (hω 0)).le (inv_pos.mpr (hω 1)).le)
      (inv_pos.mpr (hω 2)).le)]
  congr 1; dsimp [ωs]; field_simp [hω4.ne', hω34.ne', hω234.ne', hω1234.ne']

/-- Literal sector integral formula printed at `feynsamp.tex:1118` (missing `-ω₀`). -/
noncomputable def literalSourceDTSectorIntegral (D : ℕ) (ν : Fin 5 → ℝ) : ℝ :=
  (ν 4 * (ν 3 + ν 4) * (ν 2 + ν 3 + ν 4 - (D : ℝ) / 2) *
    (ν 1 + ν 2 + ν 3 + ν 4 - (D : ℝ) / 2))⁻¹

/-- Unfolding characterization of `literalSourceDTSectorIntegral`. -/
theorem literalSourceDTSectorIntegral_def (D : ℕ) (ν : Fin 5 → ℝ) :
    literalSourceDTSectorIntegral D ν =
      (ν 4 * (ν 3 + ν 4) * (ν 2 + ν 3 + ν 4 - (D : ℝ) / 2) *
        (ν 1 + ν 2 + ν 3 + ν 4 - (D : ℝ) / 2))⁻¹ := by
  rw [literalSourceDTSectorIntegral]

/-- Literal integrand exponents printed at `feynsamp.tex:1180-1192`. -/
noncomputable def literalSourceDTExponents (D : ℕ) (ν : Fin 5 → ℝ)
    (P : Fin 4 → EuclideanSpace ℝ (Fin D)) (m : Fin 5 → ℝ) : Fin 4 → ℝ :=
  let ω₁ := genDeg dtGraph D ν P m {1, 2, 3, 4}
  let ω₂ := genDeg dtGraph D ν P m {2, 3, 4}
  let ω₃ := genDeg dtGraph D ν P m {3, 4}
  let ω₄ := genDeg dtGraph D ν P m {4}
  ![ω₁ - ω₂ - ω₃ - ω₄ - 1, ω₂ - ω₃ - ω₄ - 1, ω₃ - ω₄ - 1, ω₄ - 1]

/-- Unfolding characterization of `literalSourceDTExponents`. -/
theorem literalSourceDTExponents_def (D : ℕ) (ν : Fin 5 → ℝ)
    (P : Fin 4 → EuclideanSpace ℝ (Fin D)) (m : Fin 5 → ℝ) :
    literalSourceDTExponents D ν P m =
      ![genDeg dtGraph D ν P m {1, 2, 3, 4} - genDeg dtGraph D ν P m {2, 3, 4} -
          genDeg dtGraph D ν P m {3, 4} - genDeg dtGraph D ν P m {4} - 1,
        genDeg dtGraph D ν P m {2, 3, 4} - genDeg dtGraph D ν P m {3, 4} -
          genDeg dtGraph D ν P m {4} - 1,
        genDeg dtGraph D ν P m {3, 4} - genDeg dtGraph D ν P m {4} - 1,
        genDeg dtGraph D ν P m {4} - 1] := by
  rw [literalSourceDTExponents]

private lemma dt_componentCount_le_three_of_edge {S : Set (Fin 5)} {e : Fin 5} (he : e ∈ S) :
    (dtGraph.restrict S).componentCount ≤ 3 := by
  classical
  let H := dtGraph.restrict S
  have hlink : ∀ e : Fin 5, ∃ a b : Fin 4, a ≠ b ∧ dtGraph.IsLink e a b := fun e ↦ by
    fin_cases e
    · exact ⟨0, 1, by decide, by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩⟩
    · exact ⟨0, 2, by decide, by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, 2, by decide, by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩⟩
    · exact ⟨1, 3, by decide, by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩⟩
    · exact ⟨2, 3, by decide, by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩⟩
  obtain ⟨u, v, huv, hl⟩ := hlink e
  have hr : H.Reachable u v := dt_rlink he hl
  let A : Finset (Fin 4) := Finset.univ.erase v
  have hAcard : A.card = 3 := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  let f : A → H.toSimpleGraph.ConnectedComponent :=
    fun w ↦ H.toSimpleGraph.connectedComponentMk ⟨w.1, by simp [H]⟩
  have hf : Function.Surjective f := fun C ↦ by
    induction C using SimpleGraph.ConnectedComponent.ind with | h x =>
    by_cases hxv : x.1 = v
    · exact ⟨⟨u, Finset.mem_erase.mpr ⟨huv, Finset.mem_univ _⟩⟩,
        H.toSimpleGraph_connectedComponentMk_eq_iff.mpr (by rw [hxv]; exact hr)⟩
    · exact ⟨⟨x.1, Finset.mem_erase.mpr ⟨hxv, Finset.mem_univ _⟩⟩, rfl⟩
  have _ : Finite H.toSimpleGraph.ConnectedComponent :=
    Finite.of_surjective f hf
  let _ : Fintype H.toSimpleGraph.ConnectedComponent := Fintype.ofFinite _
  rw [H.componentCount_eq_natCard_toSimpleGraph, Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_surjective f hf).trans_eq <| by rw [Fintype.card_coe, hAcard]

private lemma dt_componentCount_le_two_of_two_edges {S : Set (Fin 5)} {e₁ e₂ : Fin 5}
    (he₁ : e₁ ∈ S) (he₂ : e₂ ∈ S) (hne : e₁ ≠ e₂) :
    (dtGraph.restrict S).componentCount ≤ 2 := by
  classical
  let H := dtGraph.restrict S
  let endpts : Fin 5 → Fin 4 × Fin 4 := ![(0, 1), (0, 2), (1, 2), (1, 3), (2, 3)]
  have hend (e : Fin 5) :
      (endpts e).1 ≠ (endpts e).2 ∧ dtGraph.IsLink e (endpts e).1 (endpts e).2 := by
    fin_cases e <;> exact ⟨by decide, by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩⟩
  have hdiff_all : ∀ a b : Fin 5, a ≠ b →
      ¬ ((endpts a).1 = (endpts b).1 ∧ (endpts a).2 = (endpts b).2 ∨
        (endpts a).1 = (endpts b).2 ∧ (endpts a).2 = (endpts b).1) := by
    decide
  have hdiff := hdiff_all e₁ e₂ hne
  have hr₁ : H.Reachable (endpts e₁).1 (endpts e₁).2 := dt_rlink he₁ (hend e₁).2
  have hr₂ : H.Reachable (endpts e₂).1 (endpts e₂).2 := dt_rlink he₂ (hend e₂).2
  have hex : ∃ a b : Fin 4, a ≠ b ∧
      (∃ a' ∈ (Finset.univ.erase a).erase b, H.Reachable a' a) ∧
      (∃ b' ∈ (Finset.univ.erase a).erase b, H.Reachable b' b) := by
    set u₁ := (endpts e₁).1; set v₁ := (endpts e₁).2
    set u₂ := (endpts e₂).1; set v₂ := (endpts e₂).2
    have h1 : u₁ ≠ v₁ := (hend e₁).1; have h2 : u₂ ≠ v₂ := (hend e₂).1
    by_cases hv : v₁ = v₂
    · have hu : u₁ ≠ u₂ := fun hu ↦ hdiff (Or.inl ⟨hu, hv⟩)
      have hv_mem : v₁ ∈ (Finset.univ.erase u₁).erase u₂ :=
        Finset.mem_erase.mpr ⟨fun h ↦ h2 (hv ▸ h.symm),
          Finset.mem_erase.mpr ⟨h1.symm, Finset.mem_univ _⟩⟩
      exact ⟨u₁, u₂, hu, ⟨v₁, hv_mem, hr₁.symm⟩, ⟨v₁, hv_mem, by rw [hv]; exact hr₂.symm⟩⟩
    · by_cases hu₁v₂ : u₁ = v₂
      · have hu₂v₁ : u₂ ≠ v₁ := fun h ↦ hdiff (Or.inr ⟨hu₁v₂, h.symm⟩)
        have hu₂_mem : u₂ ∈ (Finset.univ.erase v₁).erase v₂ :=
          Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨hu₂v₁, Finset.mem_univ _⟩⟩
        exact ⟨v₁, v₂, hv,
          ⟨u₂, hu₂_mem, hr₂.trans (by rw [← hu₁v₂]; exact hr₁)⟩,
          ⟨u₂, hu₂_mem, hr₂⟩⟩
      · have hu₁_mem : u₁ ∈ (Finset.univ.erase v₁).erase v₂ :=
          Finset.mem_erase.mpr ⟨hu₁v₂, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ _⟩⟩
        refine ⟨v₁, v₂, hv, ⟨u₁, hu₁_mem, hr₁⟩, ?_⟩
        by_cases hu₂v₁ : u₂ = v₁
        · exact ⟨u₁, hu₁_mem, hr₁.trans (by rw [← hu₂v₁]; exact hr₂)⟩
        · exact ⟨u₂, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨hu₂v₁, Finset.mem_univ _⟩⟩,
            hr₂⟩
  obtain ⟨a, b, hab, ⟨a', ha', hra⟩, ⟨b', hb', hrb⟩⟩ := hex
  let A : Finset (Fin 4) := (Finset.univ.erase a).erase b
  have hAcard : A.card = 2 := by
    rw [Finset.card_erase_of_mem (Finset.mem_erase.mpr ⟨hab.symm, Finset.mem_univ _⟩),
      Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  let f : A → H.toSimpleGraph.ConnectedComponent :=
    fun w ↦ H.toSimpleGraph.connectedComponentMk ⟨w.1, by simp [H]⟩
  have hf : Function.Surjective f := fun C ↦ by
    induction C using SimpleGraph.ConnectedComponent.ind with | h x =>
    by_cases hxa : x.1 = a
    · exact ⟨⟨a', ha'⟩, H.toSimpleGraph_connectedComponentMk_eq_iff.mpr (by rw [hxa]; exact hra)⟩
    · by_cases hxb : x.1 = b
      · exact ⟨⟨b', hb'⟩, H.toSimpleGraph_connectedComponentMk_eq_iff.mpr (by rw [hxb]; exact hrb)⟩
      · exact ⟨⟨x.1, Finset.mem_erase.mpr ⟨hxb, Finset.mem_erase.mpr ⟨hxa, Finset.mem_univ _⟩⟩⟩,
          rfl⟩
  have _ : Finite H.toSimpleGraph.ConnectedComponent :=
    Finite.of_surjective f hf
  let _ : Fintype H.toSimpleGraph.ConnectedComponent := Fintype.ofFinite _
  rw [H.componentCount_eq_natCard_toSimpleGraph, Nat.card_eq_fintype_card]
  exact (Fintype.card_le_of_surjective f hf).trans_eq <| by rw [Fintype.card_coe, hAcard]

private lemma dt_restrict_sdiff_singleton_connected (e₀ : Fin 5) :
    (dtGraph.restrict ({e₀}ᶜ : Set (Fin 5))).Connected := by
  have hlink (e : Fin 5) (he : e ≠ e₀) (a b : Fin 4) (hl : dtGraph.IsLink e a b) :=
    dt_rlink (S := ({e₀}ᶜ : Set (Fin 5))) (by simp [he]) hl
  fin_cases e₀
  · exact dt_restrict_connected_of
      ((hlink 1 (by decide) 0 2 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)).trans
        (hlink 2 (by decide) 1 2 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)).symm)
      (hlink 1 (by decide) 0 2 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩))
      ((hlink 1 (by decide) 0 2 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)).trans
        (hlink 4 (by decide) 2 3 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)))
  · exact dt_restrict_connected_of
      (hlink 0 (by decide) 0 1 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩))
      ((hlink 0 (by decide) 0 1 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)).trans
        (hlink 2 (by decide) 1 2 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)))
      ((hlink 0 (by decide) 0 1 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)).trans
        (hlink 3 (by decide) 1 3 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)))
  · exact dt_restrict_connected_of
      (hlink 0 (by decide) 0 1 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩))
      (hlink 1 (by decide) 0 2 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩))
      ((hlink 0 (by decide) 0 1 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)).trans
        (hlink 3 (by decide) 1 3 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)))
  · exact dt_restrict_connected_of
      (hlink 0 (by decide) 0 1 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩))
      (hlink 1 (by decide) 0 2 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩))
      ((hlink 1 (by decide) 0 2 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)).trans
        (hlink 4 (by decide) 2 3 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)))
  · exact dt_restrict_connected_of
      (hlink 0 (by decide) 0 1 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩))
      (hlink 1 (by decide) 0 2 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩))
      ((hlink 0 (by decide) 0 1 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)).trans
        (hlink 3 (by decide) 1 3 (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)))

private lemma dt_genDeg_pos_witness {S : Set (Fin 5)} (hSne : S.Nonempty) (hSuniv : S ≠ Set.univ) :
    let p : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]
    0 < genDeg dtGraph 4 (fun _ ↦ 1) (dtExtMom p) (dtMass 1) S := by
  classical
  intro p
  let sf := (Set.toFinite S).toFinset
  have hsf_eq : (sf : Set (Fin 5)) = S := Set.Finite.coe_toFinset _
  have hsf_ne : sf.Nonempty := (Set.Finite.toFinset_nonempty _).mpr hSne
  have hsf_lt : sf ≠ Finset.univ := fun h ↦ hSuniv (by rw [← hsf_eq, h]; simp)
  have hsf_card_pos : 1 ≤ sf.card := hsf_ne.card_pos
  have hsf_card_le : sf.card ≤ 4 := by
    have := Finset.card_lt_card (Finset.ssubset_univ_iff.mpr hsf_lt)
    rw [Finset.card_univ, Fintype.card_fin] at this; omega
  have hScard : S.ncard = sf.card := by rw [← hsf_eq, Set.ncard_coe_finset]
  have hω₀ : superficialDeg dtGraph 4 (fun _ ↦ 1) = 1 := by
    rw [superficialDeg_def, dtGraph_edgeSet, dtGraph_cyclomaticNumber,
      finsum_mem_eq_finite_toFinset_sum _ Set.finite_univ, Set.Finite.toFinset_univ,
      Fin.sum_univ_five]
    norm_num
  have hgen : genDeg dtGraph 4 (fun _ ↦ 1) (dtExtMom p) (dtMass 1) S =
      (sf.card : ℝ) - 2 * (loopCount dtGraph S : ℝ) -
        deltaMM dtGraph (dtExtMom p) (dtMass 1) S := by
    rw [genDeg_of_nonempty dtGraph 4 _ _ _ hSne, dtGraph_edgeSet, Set.inter_univ,
      finsum_mem_eq_finite_toFinset_sum _ (Set.toFinite S), Finset.sum_const, nsmul_eq_mul,
      mul_one, hω₀, one_mul]
    norm_num [sf]; ring
  have hcyc : loopCount dtGraph S + 4 = sf.card + (dtGraph.restrict S).componentCount := by
    have h := (dtGraph.restrict S).ncard_vertexSet_add_cyclomaticNumber
    rw [← loopCount_def, Graph.vertexSet_restrict, dtGraph_vertexSet, Graph.edgeSet_restrict,
      dtGraph_edgeSet, Set.univ_inter, hScard, Set.ncard_univ, Nat.card_eq_fintype_card,
      Fintype.card_fin] at h
    omega
  have hdelta_le : deltaMM dtGraph (dtExtMom p) (dtMass 1) S ≤ 1 := by
    rw [deltaMM_def]; split_ifs <;> norm_num
  have hc_pos : 1 ≤ (dtGraph.restrict S).componentCount := by
    let H := dtGraph.restrict S
    have : Nonempty H.toSimpleGraph.ConnectedComponent :=
      ⟨H.toSimpleGraph.connectedComponentMk ⟨0, by simp [H]⟩⟩
    rw [H.componentCount_eq_natCard_toSimpleGraph]
    exact Nat.card_pos
  have hrw : sf.card = 1 ∨ sf.card = 2 ∨ sf.card = 3 ∨ sf.card = 4 := by omega
  rcases hrw with h1 | h2 | h3 | h4
  · obtain ⟨e, he⟩ := Finset.card_eq_one.mp h1
    have hSe : S = {e} := by rw [← hsf_eq, he]; simp
    have hcomp := dt_componentCount_le_three_of_edge (S := S) (e := e) (by rw [hSe]; simp)
    have hl0 : loopCount dtGraph S = 0 := by omega
    have hd0 : deltaMM dtGraph (dtExtMom p) (dtMass 1) S = 0 := by
      rw [deltaMM_eq_zero_iff, isMassMomentumSpanning_iff]
      rintro ⟨_, hm, _⟩
      have hm1 : dtMass (1 : ℝ) 1 ≠ 0 := by rw [dtMass_def]; norm_num
      have hm2 : dtMass (1 : ℝ) 2 ≠ 0 := by rw [dtMass_def]; norm_num
      have h1S := hm 1 trivial hm1; have h2S := hm 2 trivial hm2
      rw [hSe, Set.mem_singleton_iff] at h1S h2S
      exact (by decide : (1 : Fin 5) ≠ 2) (h1S.trans h2S.symm)
    rw [hgen, h1, hl0, hd0]; norm_num
  · obtain ⟨e₁, e₂, hne, hsf2⟩ := Finset.card_eq_two.mp h2
    have he₁ : e₁ ∈ S := by rw [← hsf_eq, hsf2]; simp
    have he₂ : e₂ ∈ S := by rw [← hsf_eq, hsf2]; simp
    have hcomp := dt_componentCount_le_two_of_two_edges he₁ he₂ hne
    have hl0 : loopCount dtGraph S = 0 := by omega
    rw [hgen, h2, hl0]; norm_num; linarith
  · have htwo : ∃ e₁ ∈ sf, ∃ e₂ ∈ sf, e₁ ≠ e₂ := by
      obtain ⟨e₁, he₁⟩ := hsf_ne
      have hne_er : (sf.erase e₁).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem he₁, h3]; norm_num
      obtain ⟨e₂, he₂⟩ := hne_er
      exact ⟨e₁, he₁, e₂, (Finset.mem_erase.mp he₂).2, (Finset.mem_erase.mp he₂).1.symm⟩
    obtain ⟨e₁, he₁, e₂, he₂, hne⟩ := htwo
    have hcomp := dt_componentCount_le_two_of_two_edges (hsf_eq ▸ Finset.mem_coe.mpr he₁)
      (hsf_eq ▸ Finset.mem_coe.mpr he₂) hne
    have h12 : (dtGraph.restrict S).componentCount = 1 ∨
        (dtGraph.restrict S).componentCount = 2 := by omega
    rcases h12 with hc1 | hc2
    · have hl0 : loopCount dtGraph S = 0 := by omega
      rw [hgen, h3, hl0]; norm_num; linarith
    · have hl1 : loopCount dtGraph S = 1 := by omega
      have hd0 : deltaMM dtGraph (dtExtMom p) (dtMass 1) S = 0 := by
        rw [deltaMM_eq_zero_iff, isMassMomentumSpanning_iff]
        rintro ⟨_, hm, hcomp_sum⟩
        have h1S := hm 1 trivial (by rw [dtMass_def]; norm_num)
        have h2S := hm 2 trivial (by rw [dtMass_def]; norm_num)
        have r02 := dt_rlink h1S (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)
        have r12 := dt_rlink h2S (by rw [dtGraph]; exact .inl ⟨rfl, rfl⟩)
        have hr03 : (dtGraph.restrict S).Reachable 0 3 := by
          by_contra hnr
          let C := (dtGraph.restrict S).connectedComponentOf 0 (by simp)
          have hVC : V(C.1) ⊆ ({0, 1, 2} : Set (Fin 4)) := fun v hv ↦ by
            rw [(dtGraph.restrict S).mem_vertexSet_connectedComponentOf_iff (by simp)] at hv
            fin_cases v
            · simp
            · simp
            · simp
            · dsimp at hv; exact absurd hv hnr
          have hVfin : V(C.1).Finite := Set.toFinite _
          have hsum := hcomp_sum C
          rw [finsum_mem_eq_finite_toFinset_sum _ hVfin] at hsum
          have hzero : ∑ v ∈ hVfin.toFinset, dtExtMom p v = p := by
            have huniv : hVfin.toFinset = Finset.univ.filter (fun v : Fin 4 ↦ v ∈ V(C.1)) := by
              ext v; simp
            have h0C : (0 : Fin 4) ∈ V(C.1) :=
              (dtGraph.restrict S).mem_vertexSet_connectedComponentOf_self (by simp)
            have h3C : (3 : Fin 4) ∉ V(C.1) := fun h ↦ by
              have := hVC h; simp at this
            rw [huniv, Finset.sum_filter, Fin.sum_univ_four]
            simp [dtExtMom_def, h0C, h3C]
          have hp0 : p.ofLp 0 = 0 := by
            have := congr_arg (fun v : EuclideanSpace ℝ (Fin 4) ↦ v.ofLp 0) (hzero.symm.trans hsum)
            simpa using this
          simp [p] at hp0
        have hconn : (dtGraph.restrict S).Connected :=
          dt_restrict_connected_of (r02.trans r12.symm) r02 hr03
        rw [Graph.componentCount_eq_one_iff.mpr hconn] at hc2
        omega
      rw [hgen, h3, hl1, hd0]; norm_num
  · obtain ⟨e₀, he₀⟩ : ∃ e₀ : Fin 5, e₀ ∉ sf := by
      by_contra h
      exact hsf_lt (Finset.eq_univ_iff_forall.mpr fun e ↦ not_not.mp fun hne ↦ h ⟨e, hne⟩)
    have hsf_eq_erase : sf = Finset.univ.erase e₀ := Finset.eq_of_subset_of_card_le
      (fun e he ↦ Finset.mem_erase.mpr ⟨fun h ↦ he₀ (h ▸ he), Finset.mem_univ _⟩)
      (by rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin, h4])
    have hSe₀ : S = ({e₀}ᶜ : Set (Fin 5)) := by
      rw [← hsf_eq, hsf_eq_erase]; ext e; simp
    have hcomp : (dtGraph.restrict S).componentCount = 1 :=
      Graph.componentCount_eq_one_iff.mpr (hSe₀ ▸ dt_restrict_sdiff_singleton_connected e₀)
    have hl1 : loopCount dtGraph S = 1 := by omega
    rw [hgen, h4, hl1]; norm_num; linarith

/-- **Erratum 4 (`feynsamp.tex:1118, 1180-1188`)**: on a convergent parameter choice
(`D = 4`, `ν ≡ 1`, `p = (1, 0, 0, 0)`, `m₀ = 1` satisfying `ω₀ = 1 > 0`,
`¬ IsMassMomentumSpanning ∅`, and `0 < genDeg` for every nonempty proper subgraph `γ`),
`literalSourceDTSectorIntegral` and `literalSourceDTExponents` disagree with the convergent
`lintegral_dtSector` value `1 / 2` and `dtSectorExp` exponents `-1, -2`. -/
theorem exists_literalSourceDT_erratum4 :
    let ν : Fin 5 → ℝ := fun _ ↦ 1
    let p : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, 0, 0, 0]
    let P := dtExtMom p
    let m := dtMass 1
    superficialDeg dtGraph 4 ν = 1 ∧ 0 < superficialDeg dtGraph 4 ν ∧
      ¬ IsMassMomentumSpanning dtGraph P m ∅ ∧
      (∀ γ : Finset (Fin 5), γ.Nonempty → γ ≠ Finset.univ →
        0 < genDeg dtGraph 4 ν P m (γ : Set (Fin 5))) ∧
      (genDeg dtGraph 4 ν P m {4} * genDeg dtGraph 4 ν P m {3, 4} *
        genDeg dtGraph 4 ν P m {2, 3, 4} * genDeg dtGraph 4 ν P m {1, 2, 3, 4})⁻¹ = 1 / 2 ∧
      ∫⁻ y in tropGaugeSector 4, ∏ k : Fin 4, ENNReal.ofReal ((y k) ^ (dtSectorExp 4 ν k)) =
        ENNReal.ofReal (1 / 2) ∧
      literalSourceDTSectorIntegral 4 ν = 1 / 4 ∧
      literalSourceDTSectorIntegral 4 ν ≠
        (genDeg dtGraph 4 ν P m {4} * genDeg dtGraph 4 ν P m {3, 4} *
          genDeg dtGraph 4 ν P m {2, 3, 4} * genDeg dtGraph 4 ν P m {1, 2, 3, 4})⁻¹ ∧
      literalSourceDTExponents 4 ν P m 0 = -4 ∧ dtSectorExp 4 ν 0 = -1 ∧
      literalSourceDTExponents 4 ν P m 0 ≠ dtSectorExp 4 ν 0 ∧
      literalSourceDTExponents 4 ν P m 1 = -3 ∧ dtSectorExp 4 ν 1 = -2 ∧
      literalSourceDTExponents 4 ν P m 1 ≠ dtSectorExp 4 ν 1 := by
  intro ν p P m
  have hpm : 0 < ‖p‖ ^ 2 ∨ (0 : ℝ) < 1 ^ 2 := Or.inr (by norm_num)
  have hω₀ : superficialDeg dtGraph 4 ν = 1 := by
    rw [superficialDeg_def, dtGraph_edgeSet, dtGraph_cyclomaticNumber,
      finsum_mem_eq_finite_toFinset_sum _ Set.finite_univ, Set.Finite.toFinset_univ,
      Fin.sum_univ_five]
    norm_num [ν]
  have hne0 : ¬ IsMassMomentumSpanning dtGraph P m ∅ := by
    rw [isMassMomentumSpanning_iff]; rintro ⟨_, hm, _⟩
    have hm1 : m 1 ≠ 0 := by dsimp only [m]; rw [dtMass_def]; norm_num
    exact absurd (hm 1 trivial hm1) (by simp)
  have hall : ∀ γ : Finset (Fin 5), γ.Nonempty → γ ≠ Finset.univ →
      0 < genDeg dtGraph 4 ν P m (γ : Set (Fin 5)) := fun γ hγne hγuniv ↦
    dt_genDeg_pos_witness hγne.to_set fun heq ↦
      hγuniv (Finset.coe_injective (by simpa using heq))
  have hω4 : genDeg dtGraph 4 ν P m {4} = 1 := by
    rw [genDeg_dt_e5 4 ν hpm]
  have hω34 : genDeg dtGraph 4 ν P m {3, 4} = 2 := by
    rw [genDeg_dt_e45 4 ν hpm]; norm_num [ν]
  have hω234 : genDeg dtGraph 4 ν P m {2, 3, 4} = 1 := by
    rw [genDeg_dt_e345 4 ν hpm]; norm_num [ν]
  have hω1234 : genDeg dtGraph 4 ν P m {1, 2, 3, 4} = 1 := by
    rw [genDeg_dt_e2345 4 ν p 1, hω₀]; norm_num [ν]
  have htrue : (genDeg dtGraph 4 ν P m {4} * genDeg dtGraph 4 ν P m {3, 4} *
      genDeg dtGraph 4 ν P m {2, 3, 4} * genDeg dtGraph 4 ν P m {1, 2, 3, 4})⁻¹ = 1 / 2 := by
    rw [hω4, hω34, hω234, hω1234]; norm_num
  have hint : ∫⁻ y in tropGaugeSector 4,
      ∏ k : Fin 4, ENNReal.ofReal ((y k) ^ (dtSectorExp 4 ν k)) = ENNReal.ofReal (1 / 2) := by
    rw [lintegral_dtSector 4 ν hpm (by rw [hω4]; norm_num) (by rw [hω34]; norm_num)
      (by rw [hω234]; norm_num) (by rw [hω1234]; norm_num), htrue]
  have hlit : literalSourceDTSectorIntegral 4 ν = 1 / 4 := by
    rw [literalSourceDTSectorIntegral_def]; norm_num [ν]
  have hexp0 : literalSourceDTExponents 4 ν P m 0 = -4 := by
    rw [literalSourceDTExponents_def]; dsimp only [P, m]
    rw [Matrix.cons_val_zero, hω4, hω34, hω234, hω1234]; norm_num
  have hexp1 : literalSourceDTExponents 4 ν P m 1 = -3 := by
    rw [literalSourceDTExponents_def]; dsimp only [P, m]
    rw [Matrix.cons_val_one, hω4, hω34, hω234]; norm_num
  have htrue0 : dtSectorExp 4 ν 0 = -1 := by rw [dtSectorExp_def]; simp [hω₀, ν]
  have htrue1 : dtSectorExp 4 ν 1 = -2 := by rw [dtSectorExp_def]; simp [ν]; norm_num
  exact ⟨hω₀, hω₀ ▸ one_pos, hne0, hall, htrue, hint, hlit, by rw [hlit, htrue]; norm_num,
    hexp0, htrue0, by rw [hexp0, htrue0]; norm_num, hexp1, htrue1, by rw [hexp1, htrue1]; norm_num⟩

end AppendixADoubleTriangle

/-! ### 2. Section 3.2: Spherical Parametrization and Erratum 5 -/

section Section3Spherical

/-- Repaired spherical direction vector `(2√(z(1-z)) cos(2πy), 2√(z(1-z)) sin(2πy), -1 + 2z)`. -/
noncomputable def sphericalDir (y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    2 * Real.sqrt (z * (1 - z)) * Real.cos (2 * Real.pi * y),
    2 * Real.sqrt (z * (1 - z)) * Real.sin (2 * Real.pi * y),
    -1 + 2 * z]

/-- Unfolding characterization of `sphericalDir`. -/
theorem sphericalDir_def (y z : ℝ) : sphericalDir y z = WithLp.toLp 2 ![
    2 * Real.sqrt (z * (1 - z)) * Real.cos (2 * Real.pi * y),
    2 * Real.sqrt (z * (1 - z)) * Real.sin (2 * Real.pi * y),
    -1 + 2 * z] := by rw [sphericalDir]

/-- Naive Section 3.2 spherical loop-momentum parametrization (`feynsamp.tex:533-539`). -/
noncomputable def sphericalParam (b Q x y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  (b * Q * ((1 - x)⁻¹ - x⁻¹)) • sphericalDir y z

/-- Unfolding characterization of `sphericalParam`. -/
theorem sphericalParam_def (b Q x y z : ℝ) :
    sphericalParam b Q x y z = (b * Q * ((1 - x)⁻¹ - x⁻¹)) • sphericalDir y z := by
  rw [sphericalParam]

/-- For `z ∈ [0, 1]`, `sphericalDir y z` is a unit vector (`‖sphericalDir y z‖ = 1`). -/
theorem norm_sphericalDir_eq_one {y z : ℝ} (hz : z ∈ Set.Icc (0 : ℝ) 1) :
    ‖sphericalDir y z‖ = 1 := by
  have hz01 : 0 ≤ z * (1 - z) := mul_nonneg hz.1 (sub_nonneg.mpr hz.2)
  have hsq : ‖sphericalDir y z‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp only [sphericalDir_def, PiLp.toLp_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val, Real.norm_eq_abs, sq_abs]
    rw [show (2 * Real.sqrt (z * (1 - z)) * Real.cos (2 * Real.pi * y)) ^ 2 +
        (2 * Real.sqrt (z * (1 - z)) * Real.sin (2 * Real.pi * y)) ^ 2 =
        4 * (Real.sqrt (z * (1 - z))) ^ 2 *
          (Real.cos (2 * Real.pi * y) ^ 2 + Real.sin (2 * Real.pi * y) ^ 2) by ring,
      Real.cos_sq_add_sin_sq, mul_one, Real.sq_sqrt hz01]
    ring
  nlinarith [norm_nonneg (sphericalDir y z)]

/-- Literal source direction vector (`feynsamp.tex:535-536`) with `√(z(z - 1))`. -/
noncomputable def literalSourceSphericalDir (y z : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![
    2 * Real.sqrt (z * (z - 1)) * Real.cos (2 * Real.pi * y),
    2 * Real.sqrt (z * (z - 1)) * Real.sin (2 * Real.pi * y),
    -1 + 2 * z]

/-- Unfolding characterization of `literalSourceSphericalDir`. -/
theorem literalSourceSphericalDir_def (y z : ℝ) : literalSourceSphericalDir y z = WithLp.toLp 2 ![
    2 * Real.sqrt (z * (z - 1)) * Real.cos (2 * Real.pi * y),
    2 * Real.sqrt (z * (z - 1)) * Real.sin (2 * Real.pi * y),
    -1 + 2 * z] := by rw [literalSourceSphericalDir]

/-- **Erratum 5 (`feynsamp.tex:535-536`)**: for `z = 1/2 ∈ (0, 1)`, the radicand `z * (z - 1) < 0`
admits no real square root, and totalized `‖literalSourceSphericalDir y (1/2)‖ = 0 ≠ 1`. -/
theorem exists_literalSourceSphericalDir_norm_ne_one (y : ℝ) :
    (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 ∧ ((1 / 2 : ℝ) * (1 / 2 - 1)) < 0 ∧
      (¬ ∃ r : ℝ, r ^ 2 = (1 / 2 : ℝ) * (1 / 2 - 1)) ∧
      ‖literalSourceSphericalDir y (1 / 2)‖ = 0 ∧ ‖literalSourceSphericalDir y (1 / 2)‖ ≠ 1 := by
  have hneg : (1 / 2 : ℝ) * (1 / 2 - 1) < 0 := by norm_num
  have hno_sqrt : ¬ ∃ r : ℝ, r ^ 2 = (1 / 2 : ℝ) * (1 / 2 - 1) :=
    fun ⟨r, hr⟩ ↦ by nlinarith [sq_nonneg r]
  have hzero : literalSourceSphericalDir y (1 / 2) = 0 := by
    rw [literalSourceSphericalDir_def, Real.sqrt_eq_zero_of_nonpos hneg.le]
    ext i; fin_cases i <;> simp
  have hnorm : ‖literalSourceSphericalDir y (1 / 2)‖ = 0 := by rw [hzero, norm_zero]
  exact ⟨⟨by norm_num, by norm_num⟩, hneg, hno_sqrt, hnorm, by rw [hnorm]; norm_num⟩

end Section3Spherical

end Papers.arxiv_2504_09613
