module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jing Huang, Ying Ying Ye, "Chordal signed
   graphs and signed bigraphs", arXiv:2512.14886, https://arxiv.org/abs/2512.14886. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_14886.Forbidden
public import Papers.arxiv_2512_14886.Separators
public import Papers.arxiv_2512_14886.TadpoleBridge

import Papers.arxiv_2512_14886.ForbiddenBip
import Papers.arxiv_2512_14886.ForbiddenProps
import Papers.arxiv_2512_14886.TadpoleWitnesses
import Mathlib.Tactic.FinCases

/-!
# Induced Tadpoles Incident with a Unique Signed Simplicial Edge

Formalizes Lemma `s2` (Section 4.2 of Huang and Ye, `arXiv:2512.14886v3`):
- an 8-vertex connected chordal separable signed bigraph (`edgesS2Ex`, `posS2Ex`, `s2Ex`,
  `s2_counterexample`) whose signed simplicial edges `s(0, 1)` and `s(4, 3)` share edge `1 — 3`
  while no induced tadpole has its end incident with `s(0, 1)`, showing that the two-simplicial-edge
  hypothesis of Lemma `s2` does not suffice when `|H₁| = 2`;
- auxiliary-graph separator tadpole extraction (`exists_tadpole_at_separator_of_separable`,
  `exists_tadpole_at_separator`), producing an induced tadpole in `G.induce (H₂ ∪ S)` intersecting a
  minimal separator `S` solely at its end when `G.induce (H₂ ∪ S)` is separable, `3 ≤ H₁.ncard`,
  `H₂` has no signed simplicial edge of `G`, and proper induced subgraphs of `G` are chordal;
- the sharp unique-signed-simplicial-edge theorem
  (`exists_tadpole_end_adj_of_unique_signedSimplicialEdge`).
-/

public section

namespace Papers.arxiv_2512_14886

open SimpleGraph SimpleGraph.SignedSimpleGraph

universe u

section CounterexampleS2

/-- Underlying edge pairs of the 8-vertex counterexample `s2Ex` to unguarded Lemma `s2`. -/
@[expose] def edgesS2Ex : List (Fin 8 × Fin 8) :=
  [(0, 1), (1, 3), (4, 3), (2, 3), (1, 6), (1, 7), (5, 6), (5, 7), (2, 6), (2, 7)]

theorem edgesS2Ex_def : edgesS2Ex =
    [(0, 1), (1, 3), (4, 3), (2, 3), (1, 6), (1, 7), (5, 6), (5, 7), (2, 6), (2, 7)] := rfl

/-- Positive edge pairs of the 8-vertex counterexample `s2Ex` (unique negative edges `(2, 6)` and
`(2, 7)`). -/
@[expose] def posS2Ex : List (Fin 8 × Fin 8) :=
  [(0, 1), (1, 3), (4, 3), (2, 3), (1, 6), (1, 7), (5, 6), (5, 7)]

theorem posS2Ex_def : posS2Ex =
    [(0, 1), (1, 3), (4, 3), (2, 3), (1, 6), (1, 7), (5, 6), (5, 7)] := rfl

/-- Concrete 8-vertex connected chordal separable signed bigraph on bipartition
`({1, 2, 4, 5}, {0, 3, 6, 7})` whose two signed simplicial edges `s(0, 1)` and `s(4, 3)` are
joined by edge `1 — 3`, while no induced tadpole has its end incident with `s(0, 1)`. -/
@[expose] def s2Ex : SignedSimpleGraph (Fin 8) where
  toSimpleGraph := graphOfList edgesS2Ex (by decide)
  posGraph := graphOfList posS2Ex (by decide)
  posGraph_le := by intro u v h; change pairSym posS2Ex u v = true at h; revert u v h; decide

/-- Decidable adjacency instance for `s2Ex.toSimpleGraph`. -/
local instance instDecidableS2ExToSimpleGraphAdj : DecidableRel s2Ex.toSimpleGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (pairSym edgesS2Ex u v = true))

/-- Decidable adjacency instance for `s2Ex.posGraph`. -/
local instance instDecidableS2ExPosGraphAdj : DecidableRel s2Ex.posGraph.Adj :=
  fun u v ↦ inferInstanceAs (Decidable (pairSym posS2Ex u v = true))

@[simp] theorem s2Ex_adj_iff (u v : Fin 8) : s2Ex.Adj u v ↔ pairSym edgesS2Ex u v = true := Iff.rfl
@[simp] theorem s2Ex_posAdj_iff (u v : Fin 8) : s2Ex.PosAdj u v ↔ pairSym posS2Ex u v = true :=
  Iff.rfl

private lemma s2Ex_negAdj_iff (u v : Fin 8) :
    s2Ex.NegAdj u v ↔ (u = 2 ∧ (v = 6 ∨ v = 7)) ∨ (v = 2 ∧ (u = 6 ∨ u = 7)) := by
  revert u v; decide

private def s2DelSet (L : List (Fin 8 × Fin 8)) : Set (Sym2 (Fin 8)) :=
  {e | ∃ p ∈ L, e = s(p.1, p.2)}

private lemma mem_s2DelSet_iff (L : List (Fin 8 × Fin 8)) (u v : Fin 8) :
    s(u, v) ∈ s2DelSet L ↔ pairSym L u v = true := by
  simp only [s2DelSet, Set.mem_ofPred_eq, Sym2.eq_iff, pairSym_def, List.any_eq_true,
    Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq]
  exact ⟨fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)
      fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩⟩,
    fun ⟨p, hp, h⟩ ↦ ⟨p, hp, h.imp (fun ⟨h1, h2⟩ ↦ ⟨h1.symm, h2.symm⟩)
      fun ⟨h1, h2⟩ ↦ ⟨h2.symm, h1.symm⟩⟩⟩

private lemma s2Ex_del_step (L : List (Fin 8 × Fin 8)) (a b : Fin 8)
    (hadj : pairSym edgesS2Ex a b = true ∧ pairSym L a b = false)
    (hbic : ∀ x y : Fin 8, pairSym edgesS2Ex b x = true → pairSym L b x = false → x ≠ a →
      pairSym edgesS2Ex a y = true → pairSym L a y = false → y ≠ b →
      pairSym posS2Ex x y = true ∧ pairSym L x y = false)
    (hnext : (s2Ex.deleteEdges (s2DelSet ((a, b) :: L))).IsChordalSignedBigraph) :
    (s2Ex.deleteEdges (s2DelSet L)).IsChordalSignedBigraph := by
  have hsim : (s2Ex.deleteEdges (s2DelSet L)).IsSignedSimplicialEdge s(a, b) := by
    rw [isSignedSimplicialEdge_mk]
    refine ⟨(SignedSimpleGraph.deleteEdges_adj s2Ex _ a b).mpr
      ⟨hadj.1, by rw [mem_s2DelSet_iff, hadj.2]; exact Bool.false_ne_true⟩, fun x hx y hy ↦ ?_⟩
    obtain ⟨hbx, hbxL⟩ := (SignedSimpleGraph.deleteEdges_adj s2Ex _ b x).mp hx.1
    obtain ⟨hay, hayL⟩ := (SignedSimpleGraph.deleteEdges_adj s2Ex _ a y).mp hy.1
    rw [mem_s2DelSet_iff, Bool.not_eq_true] at hbxL hayL
    obtain ⟨hxyP, hxyL⟩ := hbic x y hbx hbxL hx.2 hay hayL hy.2
    exact (SignedSimpleGraph.deleteEdges_posAdj s2Ex _ x y).mpr
      ⟨hxyP, by rw [mem_s2DelSet_iff, hxyL]; exact Bool.false_ne_true⟩
  have hset : s2DelSet L ∪ {s(a, b)} = s2DelSet ((a, b) :: L) := by
    ext e; simp only [Set.mem_union, Set.mem_singleton_iff, s2DelSet, Set.mem_ofPred_eq,
      List.mem_cons]
    exact ⟨fun h ↦ h.elim (fun ⟨p, hp, he⟩ ↦ ⟨p, .inr hp, he⟩) (fun he ↦ ⟨(a, b), .inl rfl, he⟩),
      fun ⟨p, hp, he⟩ ↦ hp.elim (fun hab ↦ .inr (by subst hab; exact he))
        (fun hpL ↦ .inl ⟨p, hpL, he⟩)⟩
  apply IsChordalSignedBigraph.of_deleteEdges_singleton hsim
  rw [SignedSimpleGraph.deleteEdges_deleteEdges, hset]; exact hnext

private lemma s2Ex_isChordalSignedBigraph : s2Ex.IsChordalSignedBigraph := by
  have h0 : s2DelSet [] = ∅ := by ext e; simp [s2DelSet]
  rw [← SignedSimpleGraph.deleteEdges_empty s2Ex, ← h0]
  apply s2Ex_del_step [] 0 1 (by decide) (by decide)
  apply s2Ex_del_step _ 4 3 (by decide) (by decide)
  apply s2Ex_del_step _ 2 3 (by decide) (by decide)
  apply s2Ex_del_step _ 1 3 (by decide) (by decide)
  apply s2Ex_del_step _ 2 6 (by decide) (by decide)
  apply s2Ex_del_step _ 2 7 (by decide) (by decide)
  apply s2Ex_del_step _ 1 6 (by decide) (by decide)
  apply s2Ex_del_step _ 1 7 (by decide) (by decide)
  apply s2Ex_del_step _ 5 6 (by decide) (by decide)
  apply s2Ex_del_step _ 5 7 (by decide) (by decide)
  have hbot : s2Ex.deleteEdges (s2DelSet
      [(5, 7), (5, 6), (1, 7), (1, 6), (2, 7), (2, 6), (1, 3), (2, 3), (4, 3), (0, 1)]) =
      SignedSimpleGraph.bot := SignedSimpleGraph.ext_adj
    (fun u v ↦ iff_of_false
      (by rw [SignedSimpleGraph.deleteEdges_adj, s2Ex_adj_iff, mem_s2DelSet_iff]
          revert u v; decide)
      (SignedSimpleGraph.bot_adj u v))
    (fun u v ↦ iff_of_false
      (by rw [SignedSimpleGraph.deleteEdges_posAdj, s2Ex_posAdj_iff, mem_s2DelSet_iff]; revert u v;
          decide)
      (SignedSimpleGraph.bot_posAdj u v))
  rw [hbot]; exact isChordalSignedBigraph_bot

private lemma s2Ex_connected : s2Ex.toSimpleGraph.Connected := by
  have r01 : s2Ex.toSimpleGraph.Reachable 0 1 := Adj.reachable (by decide)
  have r03 : s2Ex.toSimpleGraph.Reachable 0 3 := r01.trans (Adj.reachable (by decide))
  have r06 : s2Ex.toSimpleGraph.Reachable 0 6 := r01.trans (Adj.reachable (by decide))
  have hreach : ∀ v : Fin 8, s2Ex.toSimpleGraph.Reachable 0 v := fun v ↦ by
    fin_cases v
    exacts [.refl 0, r01, r03.trans (Adj.reachable (by decide)), r03,
      r03.trans (Adj.reachable (by decide)), r06.trans (Adj.reachable (by decide)),
      r06, r01.trans (Adj.reachable (by decide))]
  exact ⟨fun u v ↦ (hreach u).symm.trans (hreach v)⟩

private lemma s2Ex_simplicial_only (u v : Fin 8) (h : s2Ex.IsSignedSimplicialAdj u v) :
    s(u, v) = s(0, 1) ∨ s(u, v) = s(4, 3) := by
  by_contra hne
  have hbad : ∀ a b : Fin 8, pairSym edgesS2Ex a b = true →
      ¬ ((a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) ∨ (a = 4 ∧ b = 3) ∨ (a = 3 ∧ b = 4)) →
      ∃ p ∈ ([(4, 6), (6, 4), (5, 0), (0, 5), (2, 7), (7, 2), (2, 6), (6, 2), (5, 3), (3, 5)] :
          List (Fin 8 × Fin 8)),
        pairSym edgesS2Ex b p.1 = true ∧ p.1 ≠ a ∧
        pairSym edgesS2Ex a p.2 = true ∧ p.2 ≠ b ∧ pairSym posS2Ex p.1 p.2 = false := by decide
  have hne' : ¬ ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 4 ∧ v = 3) ∨ (u = 3 ∧ v = 4)) := by
    rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
    exacts [hne (.inl rfl), hne (.inl Sym2.eq_swap), hne (.inr rfl), hne (.inr Sym2.eq_swap)]
  obtain ⟨p, _, hbp, hpa, hap, hpb, hn⟩ := hbad u v h.adj hne'
  exact Bool.false_ne_true (hn.symm.trans (h.2 ⟨hbp, hpa⟩ ⟨hap, hpb⟩))

/-- Counterexample to the unguarded statement of Lemma `s2` (`arXiv:2512.14886v3`, lines 1696–1700):
`s2Ex` is a connected chordal separable signed bigraph in which no two signed simplicial edges
induce a `2K₂` and `s(0, 1)` is a signed simplicial edge, yet no induced tadpole in `s2Ex` has its
end incident with `s(0, 1)`. -/
theorem s2_counterexample :
    s2Ex.toSimpleGraph.Connected ∧ s2Ex.IsChordalSignedBigraph ∧ s2Ex.IsSeparableBigraph ∧
      (∀ e₁ e₂ : Sym2 (Fin 8), s2Ex.IsSignedSimplicialEdge e₁ → s2Ex.IsSignedSimplicialEdge e₂ →
        ∀ a₁ b₁ a₂ b₂, e₁ = s(a₁, b₁) → e₂ = s(a₂, b₂) →
        a₁ ≠ a₂ → a₁ ≠ b₂ → b₁ ≠ a₂ → b₁ ≠ b₂ →
        s2Ex.Adj a₁ a₂ ∨ s2Ex.Adj a₁ b₂ ∨ s2Ex.Adj b₁ a₂ ∨ s2Ex.Adj b₁ b₂) ∧
      s2Ex.IsSignedSimplicialEdge s(0, 1) ∧
      ¬ ∃ (s : TadpoleShape) (φ : TadpoleVert s → Fin 8),
        s2Ex.MatchesTemplate (tadpoleTemplate s) φ ∧ φ (tadpoleEnd s) ∈ s(0, 1) := by
  have h0_nb : ∀ z : Fin 8, s2Ex.Adj 0 z → z = 1 := by decide
  have hsim01 : s2Ex.IsSignedSimplicialEdge s(0, 1) := isSignedSimplicialEdge_mk.mpr
    (isSignedSimplicialAdj_of_neighborSet_subsingleton (by decide)
      (.inl fun x hx y hy ↦ (h0_nb x hx).trans (h0_nb y hy).symm))
  let f2k2 : Fin 2 ⊕ Fin 2 → Fin 8
    | .inl 0 => 4 | .inl 1 => 3 | .inr 0 => 5 | .inr 1 => 6
  have hsep : s2Ex.IsSeparableBigraph := ⟨s2Ex_isChordalSignedBigraph.isSignedBigraph,
    ⟨⟨⟨f2k2, by decide⟩, fun {x y} ↦ by revert x y; decide⟩⟩⟩
  refine ⟨s2Ex_connected, s2Ex_isChordalSignedBigraph, hsep, ?_, hsim01, ?_⟩
  · intro e₁ e₂ he₁ he₂ a₁ b₁ a₂ b₂ h₁ h₂ hne1 hne2 _ _
    subst h₁; subst h₂
    have hs₁ := s2Ex_simplicial_only a₁ b₁ (isSignedSimplicialEdge_mk.mp he₁)
    have hs₂ := s2Ex_simplicial_only a₂ b₂ (isSignedSimplicialEdge_mk.mp he₂)
    have hadj13 : s2Ex.Adj 1 3 := by decide
    rcases hs₁ with h1 | h1 <;> rcases hs₂ with h2 | h2
    · exact (Sym2.eq_iff.mp (h1.trans h2.symm)).elim (fun ⟨ha, _⟩ ↦ absurd ha hne1)
        (fun ⟨ha, _⟩ ↦ absurd ha hne2)
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inr (.inr (.inr hadj13)), .inr (.inr (.inl hadj13)),
        .inr (.inl hadj13), .inl hadj13]
    · rcases Sym2.eq_iff.mp h1 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
        rcases Sym2.eq_iff.mp h2 with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [.inr (.inr (.inr hadj13.symm)), .inr (.inr (.inl hadj13.symm)),
        .inr (.inl hadj13.symm), .inl hadj13.symm]
    · exact (Sym2.eq_iff.mp (h1.trans h2.symm)).elim (fun ⟨ha, _⟩ ↦ absurd ha hne1)
        (fun ⟨ha, _⟩ ↦ absurd ha hne2)
  · rintro ⟨s, φ, hT, hend⟩
    have hny := (s2Ex_negAdj_iff _ _).mp (hT.2.2.2 _ _ (tadpole_neg_neck_y s))
    have hnz := (s2Ex_negAdj_iff _ _).mp (hT.2.2.2 _ _ (tadpole_neg_neck_z s))
    have hneck2 : φ (tadpoleNeck s) = 2 ∧ (φ (tadpoleY s) = 6 ∨ φ (tadpoleY s) = 7) := by
      rcases hny with ⟨h2, hy⟩ | ⟨hy2, h67⟩
      · exact ⟨h2, hy⟩
      · rcases hnz with ⟨h2, _⟩ | ⟨hz2, _⟩
        · exfalso; rw [h2] at h67; revert h67; decide
        · exact absurd (hy2.trans hz2.symm) (hT.1.ne (tadpoleY_ne_z s))
    have hadj_1y : s2Ex.Adj 1 (φ (tadpoleY s)) := by
      rcases hneck2.2 with hy | hy <;> rw [hy] <;> decide
    have not_inr_1 : ∀ i : Fin s.len, φ (.inr i) ≠ 1 := by
      intro i hi1
      have hadj_iy := (hT.2.1 (.inr i) (tadpoleY s)).mpr (hi1.symm ▸ hadj_1y)
      rw [tadpoleY_def, tadpoleTemplate_adj, tadpoleAdjPred_inr_inl, tadpoleNegPred_inr_inl]
        at hadj_iy
      have hi_neck : (Sum.inr i : TadpoleVert s) = tadpoleNeck s := by
        rw [tadpoleNeck_def]
        rcases hadj_iy with ⟨h1, _⟩ | ⟨_, hb, _⟩
        exacts [congrArg Sum.inr (Fin.ext h1), absurd hb (by decide)]
      exact absurd (hi1.symm.trans ((congrArg φ hi_neck).trans hneck2.1)) (by decide)
    rcases Sym2.mem_iff.mp hend with h0 | h1
    · have hlen2 : 2 ≤ s.len := by
        by_contra hlt
        have hend_neck : tadpoleEnd s = tadpoleNeck s := by
          rw [tadpoleEnd_def, tadpoleNeck_def]
          exact congrArg Sum.inr (Fin.ext (by have := s.len_pos; omega))
        exact absurd (h0.symm.trans ((congrArg φ hend_neck).trans hneck2.1)) (by decide)
      have hadj0 : s2Ex.Adj 0 (φ (.inr ⟨1, hlen2⟩)) :=
        h0 ▸ (hT.2.1 (tadpoleEnd s) (.inr ⟨1, hlen2⟩)).mp (tadpole_adj_tail s (.inl rfl))
      exact not_inr_1 ⟨1, hlen2⟩ (h0_nb _ hadj0)
    · exact not_inr_1 ⟨0, s.len_pos⟩ h1

end CounterexampleS2

section SeparableSeparator

private lemma tadpole_inr_adj_of_not_reqNeg {s : TadpoleShape} {i : Fin s.len} {w : TadpoleVert s}
    (hadj : (tadpoleTemplate s).toSimpleGraph.Adj (.inr i) w)
    (hnneg : ¬ (tadpoleTemplate s).reqNeg.Adj (.inr i) w) :
    ∃ j : Fin s.len, w = .inr j ∧ (i.val + 1 = j.val ∨ j.val + 1 = i.val) := by
  rcases w with c | j
  · rw [tadpoleTemplate_adj, tadpoleAdjPred_inr_inl, ← tadpoleTemplate_reqNeg] at hadj
    exact absurd hadj hnneg
  · rw [tadpoleTemplate_adj, tadpoleAdjPred_inr_inr] at hadj
    exact ⟨j, rfl, hadj⟩

private lemma extract_tadpole_from_star {V : Type u} {G : SignedSimpleGraph V}
    {S H₂ S₁ S₂ U : Set V} {G_star : SignedSimpleGraph U} {a₀ b₀ : U} (ha₀_out : a₀.1 ∉ H₂ ∪ S)
    (hmem_or : ∀ z : U, z = a₀ ∨ z = b₀ ∨ z.1 ∈ H₂ ∪ S)
    (hagree_adj : ∀ x y : U, x.1 ∈ H₂ ∪ S → y.1 ∈ H₂ ∪ S → (G_star.Adj x y ↔ G.Adj x.1 y.1))
    (hagree_pos : ∀ x y : U, x.1 ∈ H₂ ∪ S → y.1 ∈ H₂ ∪ S → (G_star.PosAdj x y ↔ G.PosAdj x.1 y.1))
    (hab_adj : G_star.Adj a₀ b₀) (ha₀_nonneg : ∀ z : U, ¬ G_star.NegAdj a₀ z)
    (hb₀_nonneg : ∀ z : U, ¬ G_star.NegAdj b₀ z)
    (ha₀_nb : ∀ z : U, z ≠ b₀ → (G_star.Adj a₀ z ↔ z.1 ∈ S₁))
    (hb₀_nb : ∀ z : U, z ≠ a₀ → (G_star.Adj b₀ z ↔ z.1 ∈ S₂))
    (hS_union : S = S₁ ∪ S₂) (hS_bic : ∀ x ∈ S₁, ∀ y ∈ S₂, G.PosAdj x y)
    {s : TadpoleShape} {φ : TadpoleVert s → U} (hT : G_star.MatchesTemplate (tadpoleTemplate s) φ)
    (hend : φ (tadpoleEnd s) = a₀) :
    ∃ s' : TadpoleShape, ContainsTemplateAt (G.induce (H₂ ∪ S)) (tadpoleTemplate s')
      (Subtype.val ⁻¹' S) {tadpoleEnd s'} := by
  have hno_neg_end : ∀ w, ¬ (tadpoleTemplate s).reqNeg.Adj (tadpoleEnd s) w :=
    fun w hn ↦ (hend ▸ ha₀_nonneg) (φ w) (hT.2.2.2 _ _ hn)
  have hlen2 : 2 ≤ s.len := by
    by_contra hlt
    have heq : tadpoleEnd s = tadpoleNeck s := by
      rw [tadpoleEnd_def, tadpoleNeck_def]
      exact congrArg Sum.inr (Fin.ext (by have := s.len_pos; omega))
    exact hno_neg_end (tadpoleY s) (heq ▸ tadpole_neg_neck_y s)
  let q₁ : TadpoleVert s := .inr ⟨1, hlen2⟩
  have hend_nb : ∀ w : TadpoleVert s, G_star.Adj a₀ (φ w) ↔ w = q₁ := by
    intro w; rw [← hend, ← hT.2.1 (tadpoleEnd s) w]
    refine ⟨fun hadj ↦ ?_, fun h ↦ h ▸ tadpole_adj_tail s (.inl rfl)⟩
    rw [tadpoleEnd_def] at hadj
    obtain ⟨j, rfl, hj⟩ := tadpole_inr_adj_of_not_reqNeg hadj
      (fun hn ↦ hno_neg_end w (by rwa [tadpoleEnd_def]))
    dsimp only at hj; exact congrArg Sum.inr (Fin.ext (by dsimp [q₁]; omega))
  have hnot_lt : ∀ (m : ℕ) (hm : m < s.len) (u : TadpoleVert (truncateTadpole s m hm))
      (i : Fin s.len), i.val < m → truncateTadpoleVert s m hm u ≠ .inr i := by
    rintro m hm (a | j) i hi
    · simp
    · obtain ⟨_, heq⟩ := truncateTadpoleVert_inr_val s m hm j
      rw [heq]; intro h; have hv := congrArg Fin.val (Sum.inr.inj h); dsimp at hv; omega
  have hlift : ∀ (m : ℕ) (hm : m < s.len),
      (∀ u : TadpoleVert (truncateTadpole s m hm),
        (φ (truncateTadpoleVert s m hm u)).1 ∈ H₂ ∪ S) →
      (∀ u : TadpoleVert (truncateTadpole s m hm),
        (φ (truncateTadpoleVert s m hm u)).1 ∈ S ↔ u = tadpoleEnd (truncateTadpole s m hm)) →
      ∃ s' : TadpoleShape, ContainsTemplateAt (G.induce (H₂ ∪ S)) (tadpoleTemplate s')
        (Subtype.val ⁻¹' S) {tadpoleEnd s'} := by
    intro m hm hin hS_iff
    let s' := truncateTadpole s m hm; let τ := φ ∘ truncateTadpoleVert s m hm
    have hτ_match := truncateTadpole_matchesTemplate hT m hm
    let ψ : TadpoleVert s' → (H₂ ∪ S : Set V) := fun u ↦ ⟨(τ u).1, hin u⟩
    have hinj : Function.Injective ψ := fun u v huv ↦
      hτ_match.1 (Subtype.ext (congrArg (Subtype.val : (H₂ ∪ S : Set V) → V) huv))
    refine ⟨s', ψ, ⟨hinj,
      fun u v ↦ (hτ_match.2.1 u v).trans (hagree_adj (τ u) (τ v) (hin u) (hin v)),
      fun _ _ hp ↦ False.elim hp, fun u v hn ↦ ?_⟩, fun u ↦ hS_iff u⟩
    have hneg := hτ_match.2.2.2 u v hn
    exact ⟨(hagree_adj (τ u) (τ v) (hin u) (hin v)).mp hneg.1,
      fun hp ↦ hneg.2 ((hagree_pos (τ u) (τ v) (hin u) (hin v)).mpr hp)⟩
  have hS₁_sub : S₁ ⊆ S := hS_union ▸ Set.subset_union_left
  have hS₂_sub : S₂ ⊆ S := hS_union ▸ Set.subset_union_right
  by_cases hb_range : ∃ w₀, φ w₀ = b₀
  · obtain ⟨w₀, hw₀⟩ := hb_range
    have hq₁_b₀ : φ q₁ = b₀ := ((hend_nb w₀).mp (hw₀ ▸ hab_adj)) ▸ hw₀
    have hno_neg_q₁ : ∀ w, ¬ (tadpoleTemplate s).reqNeg.Adj q₁ w :=
      fun w hn ↦ (hq₁_b₀ ▸ hb₀_nonneg) (φ w) (hT.2.2.2 _ _ hn)
    have hlen3 : 2 < s.len := by
      by_contra hlt
      have heq : q₁ = tadpoleNeck s := by
        rw [tadpoleNeck_def]; exact congrArg Sum.inr (Fin.ext (by dsimp [q₁]; omega))
      exact hno_neg_q₁ (tadpoleY s) (heq ▸ tadpole_neg_neck_y s)
    let q₂ : TadpoleVert s := .inr ⟨2, hlen3⟩
    have hq₁_nb : ∀ w : TadpoleVert s, G_star.Adj b₀ (φ w) ↔ w = tadpoleEnd s ∨ w = q₂ := by
      intro w; rw [← hq₁_b₀, ← hT.2.1 q₁ w]; refine ⟨fun hadj ↦ ?_, ?_⟩
      · obtain ⟨j, rfl, hj⟩ := tadpole_inr_adj_of_not_reqNeg hadj (hno_neg_q₁ w)
        dsimp [q₁] at hj; rcases hj with hj2 | hj0
        · exact .inr (congrArg Sum.inr (Fin.ext hj2.symm))
        · rw [tadpoleEnd_def]; exact .inl (congrArg Sum.inr (Fin.ext (by dsimp; omega)))
      · rintro (rfl | rfl); exacts [tadpole_adj_tail s (.inr rfl), tadpole_adj_tail s (.inl rfl)]
    apply hlift 2 hlen3
    · intro u; rcases hmem_or (φ (truncateTadpoleVert s 2 hlen3 u)) with ha | hb | hin
      · exact absurd (hT.1 (ha.trans hend.symm))
          (hnot_lt 2 hlen3 u ⟨0, s.len_pos⟩ Nat.zero_lt_two)
      · exact absurd (hT.1 (hb.trans hq₁_b₀.symm)) (hnot_lt 2 hlen3 u ⟨1, hlen2⟩ one_lt_two)
      · exact hin
    · intro u; let w := truncateTadpoleVert s 2 hlen3 u
      have hne0 : w ≠ tadpoleEnd s := hnot_lt 2 hlen3 u ⟨0, s.len_pos⟩ Nat.zero_lt_two
      have hne1 : w ≠ q₁ := hnot_lt 2 hlen3 u ⟨1, hlen2⟩ one_lt_two
      have h_eq_q₂ : w = q₂ ↔ u = tadpoleEnd (truncateTadpole s 2 hlen3) := by
        rw [← (truncateTadpoleVert_injective s 2 hlen3).eq_iff, truncateTadpoleVert_end]
      rw [hS_union, Set.mem_union,
        ← ha₀_nb (φ w) (fun h ↦ hne1 (hT.1 (h.trans hq₁_b₀.symm))),
        ← hb₀_nb (φ w) (fun h ↦ hne0 (hT.1 (h.trans hend.symm))), hend_nb, hq₁_nb]
      exact ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1 hne1)
        (fun h2 ↦ h2.elim (fun h0 ↦ absurd h0 hne0) h_eq_q₂.mp),
        fun hu ↦ .inr (.inr (h_eq_q₂.mpr hu))⟩
  · have hne_b₀ : ∀ w : TadpoleVert s, φ w ≠ b₀ := fun w h ↦ hb_range ⟨w, h⟩
    have hq₁_S₁ : (φ q₁).1 ∈ S₁ := (ha₀_nb (φ q₁) (hne_b₀ q₁)).mp ((hend_nb q₁).mpr rfl)
    have hq₁_in : (φ q₁).1 ∈ H₂ ∪ S := Or.inr (hS₁_sub hq₁_S₁)
    have hS₁_iff : ∀ w : TadpoleVert s, (φ w).1 ∈ S₁ ↔ w = q₁ :=
      fun w ↦ (ha₀_nb (φ w) (hne_b₀ w)).symm.trans (hend_nb w)
    by_cases hex_S₂ : ∃ w₂, (φ w₂).1 ∈ S₂
    · have hS₂_char : ∀ w : TadpoleVert s, (φ w).1 ∈ S₂ →
          ∃ hlen3 : 2 < s.len, w = .inr ⟨2, hlen3⟩ := by
        intro w hwS₂; have hw_in : (φ w).1 ∈ H₂ ∪ S := Or.inr (hS₂_sub hwS₂)
        have hw_ne_end : w ≠ tadpoleEnd s := fun heq ↦
          ha₀_out (by rw [← congrArg Subtype.val hend, ← heq]; exact hw_in)
        have hpos_star : G_star.PosAdj (φ q₁) (φ w) :=
          (hagree_pos (φ q₁) (φ w) hq₁_in hw_in).mpr (hS_bic _ hq₁_S₁ _ hwS₂)
        obtain ⟨j, rfl, hj⟩ := tadpole_inr_adj_of_not_reqNeg ((hT.2.1 q₁ w).mpr hpos_star.adj)
          (fun hn ↦ (hT.2.2.2 q₁ w hn).2 hpos_star)
        have := j.isLt; dsimp [q₁] at hj; rcases hj with hj2 | hj0
        · exact ⟨by omega, congrArg Sum.inr (Fin.ext hj2.symm)⟩
        · exact absurd (by rw [tadpoleEnd_def]; exact congrArg Sum.inr (Fin.ext (by dsimp; omega)))
            hw_ne_end
      obtain ⟨w₂, hw₂S₂⟩ := hex_S₂; obtain ⟨hlen3, hw₂_eq⟩ := hS₂_char w₂ hw₂S₂
      let q₂ : TadpoleVert s := .inr ⟨2, hlen3⟩
      have hq₂_S₂ : (φ q₂).1 ∈ S₂ := by change (φ (.inr ⟨2, hlen3⟩)).1 ∈ S₂; rwa [← hw₂_eq]
      apply hlift 2 hlen3
      · intro u; rcases hmem_or (φ (truncateTadpoleVert s 2 hlen3 u)) with ha | hb | hin
        exacts [absurd (hT.1 (ha.trans hend.symm))
          (hnot_lt 2 hlen3 u ⟨0, s.len_pos⟩ Nat.zero_lt_two), absurd hb (hne_b₀ _), hin]
      · intro u; let w := truncateTadpoleVert s 2 hlen3 u
        have hne1 : w ≠ q₁ := hnot_lt 2 hlen3 u ⟨1, hlen2⟩ one_lt_two
        have h_eq_q₂ : w = q₂ ↔ u = tadpoleEnd (truncateTadpole s 2 hlen3) := by
          rw [← (truncateTadpoleVert_injective s 2 hlen3).eq_iff, truncateTadpoleVert_end]
        rw [hS_union, Set.mem_union, hS₁_iff]
        refine ⟨fun h ↦ h.elim (fun h1 ↦ absurd h1 hne1)
          (fun h2 ↦ h_eq_q₂.mp (hS₂_char w h2).2), fun hu ↦ .inr ?_⟩
        change (φ w).1 ∈ S₂; rw [h_eq_q₂.mpr hu]; exact hq₂_S₂
    · apply hlift 1 hlen2
      · intro u; rcases hmem_or (φ (truncateTadpoleVert s 1 hlen2 u)) with ha | hb | hin
        exacts [absurd (hT.1 (ha.trans hend.symm)) (hnot_lt 1 hlen2 u ⟨0, s.len_pos⟩ zero_lt_one),
          absurd hb (hne_b₀ _), hin]
      · intro u; let w := truncateTadpoleVert s 1 hlen2 u
        have h_eq_q₁ : w = q₁ ↔ u = tadpoleEnd (truncateTadpole s 1 hlen2) := by
          rw [← (truncateTadpoleVert_injective s 1 hlen2).eq_iff, truncateTadpoleVert_end]
        rw [hS_union, Set.mem_union, hS₁_iff]
        exact ⟨fun h ↦ h.elim h_eq_q₁.mp (fun h2 ↦ False.elim (hex_S₂ ⟨w, h2⟩)),
          fun hu ↦ .inl (h_eq_q₁.mpr hu)⟩

private lemma star_unique_isSignedSimplicialEdge {V : Type u}
    {G : SignedSimpleGraph V} {X Y S H₁ H₂ U : Set V} {G_star : SignedSimpleGraph U} {u' v' : U}
    (huniv : X ∪ Y = Set.univ) (hsep : MinimallySeparates G S H₁ H₂)
    (hH₂_nosim : ∀ a ∈ H₂, ∀ b ∈ H₂, ¬ G.IsSignedSimplicialEdge s(a, b))
    (hsub_U : H₂ ∪ S ⊆ U) (hmem_or : ∀ z : U, z = u' ∨ z = v' ∨ z.1 ∈ H₂ ∪ S)
    (hne_u' : ∀ {z : U}, z.1 ∈ H₂ ∪ S → z ≠ u') (hne_v' : ∀ {z : U}, z.1 ∈ H₂ ∪ S → z ≠ v')
    (hagree_adj : ∀ x y : U, x.1 ∈ H₂ ∪ S → y.1 ∈ H₂ ∪ S → (G_star.Adj x y ↔ G.Adj x.1 y.1))
    (hagree_pos : ∀ x y : U, x.1 ∈ H₂ ∪ S → y.1 ∈ H₂ ∪ S → (G_star.PosAdj x y ↔ G.PosAdj x.1 y.1))
    (huv_adj : G_star.Adj u' v')
    (hu'_nb : ∀ z : U, z ≠ v' → (G_star.Adj u' z ↔ z.1 ∈ S ∩ X))
    (hv'_nb : ∀ z : U, z ≠ u' → (G_star.Adj v' z ↔ z.1 ∈ S ∩ Y)) :
    ∀ e'' : Sym2 U, G_star.IsSignedSimplicialEdge e'' → e'' = s(u', v') := by
  intro e'' hsim_e
  induction e'' using Sym2.ind with | _ a b =>
    by_contra hne_e
    have hsim : G_star.IsSignedSimplicialAdj a b := isSignedSimplicialEdge_mk.mp hsim_e
    have hnot_H₂_uv : ∀ {w : U}, w.1 ∈ H₂ → ¬ G_star.Adj w u' ∧ ¬ G_star.Adj w v' := fun hwH₂ ↦
      ⟨fun h ↦ hsep.notMem_S_of_mem_H2 hwH₂ ((hu'_nb _ (hne_v' (.inl hwH₂))).mp h.symm).1,
       fun h ↦ hsep.notMem_S_of_mem_H2 hwH₂ ((hv'_nb _ (hne_u' (.inl hwH₂))).mp h.symm).1⟩
    have hnb_H₂ : ∀ {z : U}, z.1 ∈ H₂ ∪ S → ∃ w : U, w.1 ∈ H₂ ∧ G_star.Adj z w := by
      rintro z (hzH₂ | hzS)
      · obtain ⟨e₀, he₀⟩ := hsep.nontrivial_right
        induction e₀ using Sym2.ind with | _ c d =>
          if hzc : z.1 = c.1 then
            exact ⟨⟨d.1, hsub_U (.inl d.2)⟩, d.2,
              (hagree_adj z _ (.inl hzH₂) (.inl d.2)).mpr (hzc ▸ he₀)⟩
          else
            obtain ⟨p⟩ := hsep.connected_right.preconnected ⟨z.1, hzH₂⟩ c
            cases p with
            | nil => exact absurd rfl hzc
            | @cons _ w _ hzw _ =>
              exact ⟨⟨w.1, hsub_U (.inl w.2)⟩, w.2,
                (hagree_adj z _ (.inl hzH₂) (.inl w.2)).mpr hzw⟩
      · obtain ⟨w, hwH₂, hzw⟩ := (hsep.adj_of_mem hzS).2
        exact ⟨⟨w, hsub_U (.inl hwH₂)⟩, hwH₂, (hagree_adj z _ (.inr hzS) (.inl hwH₂)).mpr hzw⟩
    have hnot_uv : ∀ {x y : U}, G_star.IsSignedSimplicialAdj x y →
        s(x, y) ≠ s(u', v') → x ≠ u' ∧ x ≠ v' := by
      intro x y hs hne; refine ⟨fun hxu ↦ ?_, fun hxv ↦ ?_⟩
      · subst hxu; have hyv : y ≠ v' := fun h ↦ hne (by rw [h])
        obtain ⟨w, hwH₂, hyw⟩ := hnb_H₂ (z := y) (.inr ((hu'_nb y hyv).mp hs.adj).1)
        exact (hnot_H₂_uv hwH₂).2 (hs.2 ⟨hyw, hne_u' (.inl hwH₂)⟩ ⟨huv_adj, hyv.symm⟩).adj
      · subst hxv; have hyu : y ≠ u' := fun h ↦ hne (by rw [h]; exact Sym2.eq_swap)
        obtain ⟨w, hwH₂, hyw⟩ := hnb_H₂ (z := y) (.inr ((hv'_nb y hyu).mp hs.adj).1)
        exact (hnot_H₂_uv hwH₂).1 (hs.2 ⟨hyw, hne_v' (.inl hwH₂)⟩ ⟨huv_adj.symm, hyu.symm⟩).adj
    obtain ⟨hau, hav⟩ := hnot_uv hsim hne_e
    obtain ⟨hbu, hbv⟩ := hnot_uv hsim.symm (Sym2.eq_swap.trans_ne hne_e)
    have ha_HS : a.1 ∈ H₂ ∪ S := (hmem_or a).resolve_left hau |>.resolve_left hav
    have hb_HS : b.1 ∈ H₂ ∪ S := (hmem_or b).resolve_left hbu |>.resolve_left hbv
    have hnot_S : ∀ {x y : U}, G_star.IsSignedSimplicialAdj x y →
        y.1 ∈ H₂ ∪ S → y ≠ u' → y ≠ v' → x.1 ∉ S := by
      intro x y hs hyHS hyu hyv hxS
      obtain ⟨w, hwH₂, hyw⟩ := hnb_H₂ hyHS
      have hwx : w ≠ x := fun h ↦ hsep.notMem_S_of_mem_H2 hwH₂ (congrArg Subtype.val h ▸ hxS)
      rcases Set.eq_univ_iff_forall.mp huniv x.1 with hxX | hxY
      · have hxu := ((hu'_nb x (hne_v' (.inr hxS))).mpr ⟨hxS, hxX⟩).symm
        exact (hnot_H₂_uv hwH₂).1 (hs.2 ⟨hyw, hwx⟩ ⟨hxu, hyu.symm⟩).adj
      · have hxv := ((hv'_nb x (hne_u' (.inr hxS))).mpr ⟨hxS, hxY⟩).symm
        exact (hnot_H₂_uv hwH₂).2 (hs.2 ⟨hyw, hwx⟩ ⟨hxv, hyv.symm⟩).adj
    have haH₂ : a.1 ∈ H₂ := ha_HS.resolve_right (hnot_S hsim hb_HS hbu hbv)
    have hbH₂ : b.1 ∈ H₂ := hb_HS.resolve_right (hnot_S hsim.symm ha_HS hau hav)
    have mem_HS : ∀ {z w : V}, z ∈ H₂ → G.Adj z w → w ∈ H₂ ∪ S := fun {z w} hz hzw ↦ by
      classical
      exact if hwS : w ∈ S then .inr hwS else if hwH₂ : w ∈ H₂ then .inl hwH₂
        else absurd hzw (hsep.closed_right hz ⟨hwS, hwH₂⟩)
    refine hH₂_nosim a.1 haH₂ b.1 hbH₂ (isSignedSimplicialEdge_mk.mpr
      ⟨(hagree_adj a b ha_HS hb_HS).mp hsim.adj, fun x hx y hy ↦ ?_⟩)
    have hxHS := mem_HS hbH₂ hx.1; have hyHS := mem_HS haH₂ hy.1
    exact (hagree_pos ⟨x, hsub_U hxHS⟩ ⟨y, hsub_U hyHS⟩ hxHS hyHS).mp (hsim.2
      ⟨(hagree_adj b ⟨x, hsub_U hxHS⟩ hb_HS hxHS).mpr hx.1,
        fun h ↦ hx.2 (congrArg Subtype.val h)⟩
      ⟨(hagree_adj a ⟨y, hsub_U hyHS⟩ ha_HS hyHS).mpr hy.1,
        fun h ↦ hy.2 (congrArg Subtype.val h)⟩)

private lemma exists_tadpole_at_separator_of_separable_aux {V : Type u} [Finite V]
    {G : SignedSimpleGraph V} {X Y S H₁ H₂ : Set V}
    (hXY : G.IsSignedBigraphWith X Y) (huniv : X ∪ Y = Set.univ)
    (hsep : MinimallySeparates G S H₁ H₂)
    (hC : ∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k)) (hD : ¬ G.ContainsTemplate D)
    (hG_ind : ∀ A : Set V, A.ncard < (Set.univ : Set V).ncard → (G.induce A).IsChordalSignedBigraph)
    (hH₁_card : 3 ≤ H₁.ncard) (hS_ne : S.Nonempty)
    (hG₂_sep : (G.induce (H₂ ∪ S)).IsSeparableBigraph)
    (hH₂_nosim : ∀ a ∈ H₂, ∀ b ∈ H₂, ¬ G.IsSignedSimplicialEdge s(a, b))
    (ih : ∀ {W : Type u} [Finite W] (G' : SignedSimpleGraph W),
      (Set.univ : Set W).ncard < (Set.univ : Set V).ncard →
      G'.toSimpleGraph.Connected → G'.IsChordalSignedBigraph → G'.IsSeparableBigraph →
      ∀ {e' : Sym2 W}, G'.IsSignedSimplicialEdge e' →
      (∀ e'' : Sym2 W, G'.IsSignedSimplicialEdge e'' → e'' = e') →
      ∃ (s : TadpoleShape) (φ : TadpoleVert s → W),
        G'.MatchesTemplate (tadpoleTemplate s) φ ∧ φ (tadpoleEnd s) ∈ e') :
    ∃ s : TadpoleShape, ContainsTemplateAt (G.induce (H₂ ∪ S)) (tadpoleTemplate s)
      (Subtype.val ⁻¹' S) {tadpoleEnd s} := by
  classical
  obtain ⟨hS_bic, _⟩ := minimallySeparates_positiveBiclique_and_commonNeighbor hXY hsep hC hD
  obtain ⟨u, hu, v, hv, huS, hvS⟩ := exists_common_neighbors_of_minSep hXY hsep hC hD
  have huv_ne : u ≠ v := fun h ↦ Set.disjoint_right.mp hXY.disjoint hu.2 (h ▸ hv.2)
  let U : Set V := (H₂ ∪ S) ∪ {u, v}
  have hU_lt : U.ncard < (Set.univ : Set V).ncard := by
    have hnot_sub : ¬ H₁ ⊆ {u, v} := fun hsub ↦ by
      have hle1 := Set.ncard_le_ncard hsub (Set.toFinite _)
      have hle2 : ({u, v} : Set V).ncard ≤ 2 := (Set.ncard_insert_le u {v}).trans (by simp)
      omega
    obtain ⟨w, hwH₁, hw_uv⟩ := Set.not_subset.mp hnot_sub
    have hw_not_U : w ∉ U := fun hU ↦ hU.elim
      (fun hHS ↦ hHS.elim (Set.disjoint_left.mp hsep.disjoint hwH₁)
        (hsep.notMem_S_of_mem_H1 hwH₁)) hw_uv
    exact Set.ncard_lt_ncard ⟨Set.subset_univ U, fun h ↦ hw_not_U (h (Set.mem_univ w))⟩
      (Set.toFinite _)
  have hu_out : u ∉ H₂ ∪ S := fun h ↦ h.elim (Set.disjoint_left.mp hsep.disjoint hu.1)
    (hsep.notMem_S_of_mem_H1 hu.1)
  have hv_out : v ∉ H₂ ∪ S := fun h ↦ h.elim (Set.disjoint_left.mp hsep.disjoint hv.1)
    (hsep.notMem_S_of_mem_H1 hv.1)
  let u' : U := ⟨u, .inr (.inl rfl)⟩; let v' : U := ⟨v, .inr (.inr rfl)⟩
  have huv'_ne : u' ≠ v' := fun h ↦ huv_ne (congrArg Subtype.val h)
  have hne_u' : ∀ {z : U}, z.1 ∈ H₂ ∪ S → z ≠ u' := fun hz h ↦ by subst h; exact hu_out hz
  have hne_v' : ∀ {z : U}, z.1 ∈ H₂ ∪ S → z ≠ v' := fun hz h ↦ by subst h; exact hv_out hz
  let E_uv : Set (Sym2 U) := {e | ∃ b : U, e = s(u', b) ∨ e = s(v', b)}
  let G₁ : SignedSimpleGraph U := (G.induce U).makePositiveOn E_uv
  let G_star : SignedSimpleGraph U := G₁.withEdge u' v' true
  have hmem_or : ∀ z : U, z = u' ∨ z = v' ∨ z.1 ∈ H₂ ∪ S := by
    intro z; rcases z.2 with h | (h | h)
    exacts [.inr (.inr h), .inl (Subtype.ext h), .inr (.inl (Subtype.ext h))]
  have hnot_Euv : ∀ {x y : U}, x.1 ∈ H₂ ∪ S → y.1 ∈ H₂ ∪ S →
      s(x, y) ∉ E_uv ∧ s(x, y) ≠ s(u', v') := fun hx hy ↦
    ⟨fun ⟨b, hb⟩ ↦ hb.elim
      (fun h ↦ (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ ↦ hne_u' hx h1) (fun ⟨_, h2⟩ ↦ hne_u' hy h2))
      (fun h ↦ (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ ↦ hne_v' hx h1) (fun ⟨_, h2⟩ ↦ hne_v' hy h2)),
     fun h ↦ (Sym2.eq_iff.mp h).elim (fun ⟨h1, _⟩ ↦ hne_u' hx h1) (fun ⟨h1, _⟩ ↦ hne_v' hx h1)⟩
  have hagree_adj : ∀ x y : U, x.1 ∈ H₂ ∪ S → y.1 ∈ H₂ ∪ S →
      (G_star.Adj x y ↔ G.Adj x.1 y.1) := fun x y hx hy ↦ by
    rw [withEdge_adj, makePositiveOn_adj, SignedSimpleGraph.induce_adj]
    exact ⟨fun h ↦ h.elim id (fun ⟨heq, _⟩ ↦ absurd heq (hnot_Euv hx hy).2), Or.inl⟩
  have hagree_pos : ∀ x y : U, x.1 ∈ H₂ ∪ S → y.1 ∈ H₂ ∪ S →
      (G_star.PosAdj x y ↔ G.PosAdj x.1 y.1) := fun x y hx hy ↦ by
    obtain ⟨hnE, hne_uv⟩ := hnot_Euv hx hy
    rw [withEdge_posAdj_true, makePositiveOn_posAdj, SignedSimpleGraph.induce_posAdj,
      SignedSimpleGraph.induce_adj]
    exact ⟨fun h ↦ h.elim (fun h1 ↦ h1.elim id (fun ⟨_, he⟩ ↦ absurd he hnE))
      (fun ⟨heq, _⟩ ↦ absurd heq hne_uv), fun hp ↦ .inl (.inl hp)⟩
  have huv'_pos : G_star.PosAdj u' v' :=
    (G₁.withEdge_posAdj_true u' v' u' v').mpr (.inr ⟨rfl, huv'_ne⟩)
  have hu'_nonneg : ∀ z : U, ¬ G_star.NegAdj u' z := fun z hz ↦ by
    rw [SignedSimpleGraph.negAdj_iff] at hz; apply hz.2; rw [withEdge_posAdj_true]
    exact ((G₁.withEdge_adj u' v' true u' z).mp hz.1).imp
      (fun h1 ↦ (makePositiveOn_posAdj _ _ u' z).mpr (.inr ⟨h1, ⟨z, .inl rfl⟩⟩)) id
  have hv'_nonneg : ∀ z : U, ¬ G_star.NegAdj v' z := fun z hz ↦ by
    rw [SignedSimpleGraph.negAdj_iff] at hz; apply hz.2; rw [withEdge_posAdj_true]
    exact ((G₁.withEdge_adj u' v' true v' z).mp hz.1).imp
      (fun h1 ↦ (makePositiveOn_posAdj _ _ v' z).mpr (.inr ⟨h1, ⟨z, .inr rfl⟩⟩)) id
  have hu'_nb : ∀ z : U, z ≠ v' → (G_star.Adj u' z ↔ z.1 ∈ S ∩ X) := fun z hzv ↦ by
    rw [withEdge_adj, makePositiveOn_adj, SignedSimpleGraph.induce_adj]
    refine ⟨?_, fun hz ↦ .inl (huS z.1 hz)⟩; rintro (hadj | ⟨heq, hne⟩)
    · have hzX : z.1 ∈ X := hXY.mem_of_mem_adj' hu.2 hadj.symm
      rcases hmem_or z with rfl | rfl | (hzH₂ | hzS)
      exacts [absurd hadj (G.not_adj_self u), absurd rfl hzv,
        absurd hadj (hsep.not_adj_between hu.1 hzH₂), ⟨hzS, hzX⟩]
    · exact (Sym2.eq_iff.mp heq).elim (fun ⟨_, h2⟩ ↦ absurd h2 hzv)
        (fun ⟨_, h2⟩ ↦ absurd h2.symm hne)
  have hv'_nb : ∀ z : U, z ≠ u' → (G_star.Adj v' z ↔ z.1 ∈ S ∩ Y) := fun z hzu ↦ by
    rw [withEdge_adj, makePositiveOn_adj, SignedSimpleGraph.induce_adj]
    refine ⟨?_, fun hz ↦ .inl (hvS z.1 hz)⟩; rintro (hadj | ⟨heq, hne⟩)
    · have hzY : z.1 ∈ Y := hXY.mem_of_mem_adj hv.2 hadj
      rcases hmem_or z with rfl | rfl | (hzH₂ | hzS)
      exacts [absurd rfl hzu, absurd hadj (G.not_adj_self v),
        absurd hadj (hsep.not_adj_between hv.1 hzH₂), ⟨hzS, hzY⟩]
    · exact (Sym2.eq_iff.mp heq).elim (fun ⟨_, h2⟩ ↦ absurd h2.symm hne)
        (fun ⟨_, h2⟩ ↦ absurd h2 hzu)
  have hsim_uv : G_star.IsSignedSimplicialEdge s(u', v') := isSignedSimplicialEdge_mk.mpr
    ⟨huv'_pos.adj, fun x hx y hy ↦ (hagree_pos x y
      (.inr ((hv'_nb x hx.2).mp hx.1).1) (.inr ((hu'_nb y hy.2).mp hy.1).1)).mpr
      (hS_bic ((hu'_nb y hy.2).mp hy.1) ((hv'_nb x hx.2).mp hx.1)).symm⟩
  have hG_star_chord : G_star.IsChordalSignedBigraph := by
    have hG₁_chord := (signLE_makePositiveOn (G.induce U) E_uv).isChordalSignedBigraph
      (hG_ind U hU_lt)
    by_cases hadj_uv : G₁.Adj u' v'
    · exact (signLE_withEdge_true hadj_uv).isChordalSignedBigraph hG₁_chord
    · apply IsChordalSignedBigraph.of_deleteEdges_singleton hsim_uv
      rw [G₁.deleteEdges_withEdge_of_not_adj hadj_uv true]; exact hG₁_chord
  have hG_star_conn : G_star.toSimpleGraph.Connected := by
    obtain ⟨s₀, hs₀⟩ := hS_ne; let s₀' : U := ⟨s₀, .inl (.inr hs₀)⟩
    let homHS : (G.induce (H₂ ∪ S)).toSimpleGraph →g G_star.toSimpleGraph :=
      { toFun := fun w ↦ ⟨w.1, .inl w.2⟩
        map_rel' := fun {a b} hab ↦ (hagree_adj ⟨a.1, .inl a.2⟩ ⟨b.1, .inl b.2⟩ a.2 b.2).mpr hab }
    have hlift_HS : ∀ z : (H₂ ∪ S : Set V), G_star.toSimpleGraph.Reachable s₀' ⟨z.1, .inl z.2⟩ :=
      fun z ↦ let ⟨p⟩ := hsep.induce_union_connected_right.preconnected ⟨s₀, .inr hs₀⟩ z
        ⟨p.map homHS⟩
    have hreach_uv : G_star.toSimpleGraph.Reachable s₀' u' ∧
        G_star.toSimpleGraph.Reachable s₀' v' := by
      rcases Set.eq_univ_iff_forall.mp huniv s₀ with hsX | hsY
      · have ru := Adj.reachable ((hu'_nb s₀' (hne_v' (.inr hs₀))).mpr ⟨hs₀, hsX⟩).symm
        exact ⟨ru, ru.trans (Adj.reachable huv'_pos.adj)⟩
      · have rv := Adj.reachable ((hv'_nb s₀' (hne_u' (.inr hs₀))).mpr ⟨hs₀, hsY⟩).symm
        exact ⟨rv.trans (Adj.reachable huv'_pos.adj.symm), rv⟩
    have hreach : ∀ z : U, G_star.toSimpleGraph.Reachable s₀' z := fun z ↦
      (hmem_or z).elim (fun h ↦ h ▸ hreach_uv.1) fun h ↦
        h.elim (fun h ↦ h ▸ hreach_uv.2) fun hz ↦ hlift_HS ⟨z.1, hz⟩
    have : Nonempty U := ⟨s₀'⟩; exact ⟨fun a b ↦ (hreach a).symm.trans (hreach b)⟩
  have hG_star_sep : G_star.IsSeparableBigraph := by
    obtain ⟨_, ⟨f⟩⟩ := hG₂_sep
    let emb : (G.induce (H₂ ∪ S)).toSimpleGraph ↪g G_star.toSimpleGraph :=
      { toFun := fun z ↦ ⟨z.1, .inl z.2⟩
        inj' := fun _ _ h ↦ Subtype.ext (congrArg (Subtype.val : U → V) h)
        map_rel_iff' := fun {a b} ↦ hagree_adj ⟨a.1, .inl a.2⟩ ⟨b.1, .inl b.2⟩ a.2 b.2 }
    exact ⟨hG_star_chord.isSignedBigraph, ⟨f.trans emb⟩⟩
  have huniq_uv := star_unique_isSignedSimplicialEdge huniv hsep hH₂_nosim Set.subset_union_left
    hmem_or hne_u' hne_v' hagree_adj hagree_pos huv'_pos.adj hu'_nb hv'_nb
  have h_univ_U : (Set.univ : Set U).ncard = U.ncard := by
    rw [← Set.ncard_image_of_injective Set.univ Subtype.val_injective, Subtype.coe_image_univ]
  obtain ⟨s_star, φ_star, hT_star, hend_star⟩ :=
    ih G_star (h_univ_U ▸ hU_lt) hG_star_conn hG_star_chord hG_star_sep hsim_uv huniq_uv
  have hS_split : S = (S ∩ X) ∪ (S ∩ Y) := by
    rw [← Set.inter_union_distrib_left, huniv, Set.inter_univ]
  rcases Sym2.mem_iff.mp hend_star with heq_u | heq_v
  · exact extract_tadpole_from_star hu_out hmem_or hagree_adj hagree_pos huv'_pos.adj
      hu'_nonneg hv'_nonneg hu'_nb hv'_nb hS_split (fun x hx y hy ↦ hS_bic hx hy) hT_star heq_u
  · have hmem_or' : ∀ z : U, z = v' ∨ z = u' ∨ z.1 ∈ H₂ ∪ S := fun z ↦
      (hmem_or z).elim (.inr ∘ .inl) fun h ↦ h.elim .inl (.inr ∘ .inr)
    exact extract_tadpole_from_star hv_out hmem_or' hagree_adj hagree_pos huv'_pos.adj.symm
      hv'_nonneg hu'_nonneg hv'_nb hu'_nb (hS_split.trans (Set.union_comm _ _))
      (fun x hx y hy ↦ (hS_bic hy hx).symm) hT_star heq_v

/-- Separable-side tadpole extraction across a minimal separator (`arXiv:2512.14886v3`, lines
1749–1777): if `S` minimally separates `H₁` and `H₂` in a finite `{C_{2k} (k ≥ 3), D}`-free signed
bigraph `G` with `3 ≤ H₁.ncard`, proper induced subgraphs of `G` are chordal, `G.induce (H₂ ∪ S)`
is separable, and `H₂` has no signed simplicial edge of `G`, then given the inductive Lemma `s2`
hypothesis `ih` on smaller vertex sets, `G.induce (H₂ ∪ S)` contains an induced tadpole meeting `S`
solely at its end. -/
theorem exists_tadpole_at_separator_of_separable {V : Type u} [Finite V]
    {G : SignedSimpleGraph V} {X Y S H₁ H₂ : Set V}
    (hXY : G.IsSignedBigraphWith X Y) (huniv : X ∪ Y = Set.univ)
    (hsep : MinimallySeparates G S H₁ H₂)
    (hC : ∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k)) (hD : ¬ G.ContainsTemplate D)
    (hG_ind : ∀ A : Set V, A.ncard < (Set.univ : Set V).ncard → (G.induce A).IsChordalSignedBigraph)
    (hH₁_card : 3 ≤ H₁.ncard)
    (hG₂_sep : (G.induce (H₂ ∪ S)).IsSeparableBigraph)
    (hH₂_nosim : ∀ a ∈ H₂, ∀ b ∈ H₂, ¬ G.IsSignedSimplicialEdge s(a, b))
    (ih : ∀ {W : Type u} [Finite W] (G' : SignedSimpleGraph W),
      (Set.univ : Set W).ncard < (Set.univ : Set V).ncard →
      G'.toSimpleGraph.Connected → G'.IsChordalSignedBigraph → G'.IsSeparableBigraph →
      ∀ {e' : Sym2 W}, G'.IsSignedSimplicialEdge e' →
      (∀ e'' : Sym2 W, G'.IsSignedSimplicialEdge e'' → e'' = e') →
      ∃ (s : TadpoleShape) (φ : TadpoleVert s → W),
        G'.MatchesTemplate (tadpoleTemplate s) φ ∧ φ (tadpoleEnd s) ∈ e') :
    ∃ s : TadpoleShape, ContainsTemplateAt (G.induce (H₂ ∪ S)) (tadpoleTemplate s)
      (Subtype.val ⁻¹' S) {tadpoleEnd s} := by
  have hS_ne : S.Nonempty := by
    by_contra hS; have hS0 : S = ∅ := Set.not_nonempty_iff_eq_empty.mp hS
    obtain ⟨u₀⟩ := hsep.connected_left.nonempty
    have hH₂_lt : H₂.ncard < (Set.univ : Set V).ncard :=
      Set.ncard_lt_ncard ⟨Set.subset_univ H₂,
        fun h ↦ Set.disjoint_left.mp hsep.disjoint u₀.2 (h (Set.mem_univ u₀.1))⟩ (Set.toFinite _)
    obtain ⟨e₂, he₂⟩ := (hG_ind H₂ hH₂_lt).exists_isSignedSimplicialEdge hsep.nontrivial_right
    induction e₂ using Sym2.ind with | _ a b =>
      have hsim := isSignedSimplicialEdge_mk.mp he₂
      have mem_H₂ : ∀ {z w : V}, z ∈ H₂ → G.Adj z w → w ∈ H₂ := fun hz hzw ↦
        by_contra fun hw ↦ hsep.closed_right hz ⟨by simp [hS0], hw⟩ hzw
      exact hH₂_nosim a.1 a.2 b.1 b.2 (isSignedSimplicialEdge_mk.mpr ⟨hsim.adj, fun x hx y hy ↦
        hsim.2 (x := ⟨x, mem_H₂ b.2 hx.1⟩) ⟨hx.1, fun h ↦ hx.2 (congrArg Subtype.val h)⟩
          (y := ⟨y, mem_H₂ a.2 hy.1⟩) ⟨hy.1, fun h ↦ hy.2 (congrArg Subtype.val h)⟩⟩)
  exact exists_tadpole_at_separator_of_separable_aux hXY huniv hsep hC hD hG_ind hH₁_card hS_ne
    hG₂_sep hH₂_nosim ih

end SeparableSeparator

section RepairedLemmaS2

/-- **Repaired Lemma `s2`** (`arXiv:2512.14886v3`, lines 1696–1780): if `G` is a finite connected
chordal separable signed bigraph and `e` is the unique signed simplicial edge of `G`, then `G`
contains an induced tadpole whose end is incident with `e`. -/
theorem exists_tadpole_end_adj_of_unique_signedSimplicialEdge {V : Type*} [Finite V]
    {G : SignedSimpleGraph V} (hconn : G.toSimpleGraph.Connected)
    (hG : G.IsChordalSignedBigraph) (hsep : G.IsSeparableBigraph)
    {e : Sym2 V} (he : G.IsSignedSimplicialEdge e)
    (huniq : ∀ e' : Sym2 V, G.IsSignedSimplicialEdge e' → e' = e) :
    ∃ (s : TadpoleShape) (φ : TadpoleVert s → V),
      G.MatchesTemplate (tadpoleTemplate s) φ ∧ φ (tadpoleEnd s) ∈ e := by
  suffices hmain : ∀ (n : ℕ) {W : Type _} [Finite W] (G' : SignedSimpleGraph W),
      (Set.univ : Set W).ncard = n →
      G'.toSimpleGraph.Connected → G'.IsChordalSignedBigraph → G'.IsSeparableBigraph →
      ∀ {e' : Sym2 W}, G'.IsSignedSimplicialEdge e' →
      (∀ e'' : Sym2 W, G'.IsSignedSimplicialEdge e'' → e'' = e') →
      ∃ (s : TadpoleShape) (φ : TadpoleVert s → W),
        G'.MatchesTemplate (tadpoleTemplate s) φ ∧ φ (tadpoleEnd s) ∈ e' from
    hmain (Set.univ : Set V).ncard G rfl hconn hG hsep he huniq
  intro n; induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro W _ G' hn hconn' hG' hsep' e' he' huniq'
    obtain ⟨X, Y, hXY, huniv⟩ := hG'.isSignedBigraph.exists_bipartition
    have hF := IsChordalSignedBigraph.isCalFFree hG'
    have hF5 : ¬ G'.ContainsTemplate F5 := hF.2.2.2.2.1
    have hC : ∀ k : ℕ, 3 ≤ k → ¬ G'.ContainsTemplate (C2k k) := hF.2.2.2.2.2.2.1
    have hD : ¬ G'.ContainsTemplate D := hF.2.2.2.2.2.2.2.1
    induction e' using Sym2.ind with | _ e₁ e₂ =>
      have he_adj : G'.Adj e₁ e₂ := (isSignedSimplicialEdge_mk.mp he').adj
      have orient_sep : ∀ {S A B : Set W}, MinimallySeparates G' S A B →
          (e₁ ∈ A ∧ e₂ ∈ A ∧ ∀ a ∈ B, ∀ b ∈ B, ¬ G'.IsSignedSimplicialEdge s(a, b)) ∨
          (e₁ ∈ B ∧ e₂ ∈ B ∧ ∀ a ∈ A, ∀ b ∈ A, ¬ G'.IsSignedSimplicialEdge s(a, b)) := by
        intro S A B hs
        have hnosim : ∀ {C D' : Set W}, Disjoint C D' → e₁ ∈ C →
            ∀ a ∈ D', ∀ b ∈ D', ¬ G'.IsSignedSimplicialEdge s(a, b) := by
          intro C D' hdisj he₁C a ha b hb hsim
          rcases Sym2.eq_iff.mp (huniq' s(a, b) hsim) with ⟨rfl, _⟩ | ⟨_, rfl⟩
          exacts [Set.disjoint_left.mp hdisj he₁C ha, Set.disjoint_left.mp hdisj he₁C hb]
        rcases exists_isSignedSimplicialEdge_of_minimallySeparates hG' hs with
          ⟨x, y, hx, hy, hxy⟩ | ⟨x, y, hx, hy, hxy⟩
        · rcases Sym2.eq_iff.mp (huniq' s(x, y) hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [.inl ⟨hx, hy, hnosim hs.disjoint hx⟩, .inl ⟨hy, hx, hnosim hs.disjoint hy⟩]
        · rcases Sym2.eq_iff.mp (huniq' s(x, y) hxy) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [.inr ⟨hx, hy, hnosim hs.disjoint.symm hx⟩,
            .inr ⟨hy, hx, hnosim hs.disjoint.symm hy⟩]
      obtain ⟨S₀, A₀, B₀, hsep₀⟩ := exists_minimallySeparates_of_isSeparableBigraph hsep'
      obtain ⟨S, H₁, H₂, hsep₁, he₁H₁, he₂H₁, hH₂_nosim⟩ :
          ∃ S H₁ H₂ : Set W, MinimallySeparates G' S H₁ H₂ ∧ e₁ ∈ H₁ ∧ e₂ ∈ H₁ ∧
            ∀ a ∈ H₂, ∀ b ∈ H₂, ¬ G'.IsSignedSimplicialEdge s(a, b) := by
        rcases orient_sep hsep₀ with ⟨h1, h2, hn'⟩ | ⟨h1, h2, hn'⟩
        exacts [⟨S₀, A₀, B₀, hsep₀, h1, h2, hn'⟩, ⟨S₀, B₀, A₀, hsep₀.symm, h1, h2, hn'⟩]
      have finish_sep : ∀ {S' H₁' H₂' : Set W} {s : TadpoleShape},
          MinimallySeparates G' S' H₁' H₂' → e₁ ∈ H₁' →
          ContainsTemplateAt (G'.induce (H₂' ∪ S')) (tadpoleTemplate s)
            (Subtype.val ⁻¹' S') {tadpoleEnd s} →
          ∃ (s' : TadpoleShape) (φ' : TadpoleVert s' → W),
            G'.MatchesTemplate (tadpoleTemplate s') φ' ∧ φ' (tadpoleEnd s') ∈ s(e₁, e₂) :=
        fun hs he₁ hT₂ ↦
          let ⟨s', φ', hT, hend⟩ :=
            exists_tadpole_end_eq_of_containsTemplateAt_separator hs hT₂ he₁
          ⟨s', φ', hT, Sym2.mem_iff.mpr (.inl hend)⟩
      by_cases hG₂_sep : (G'.induce (H₂ ∪ S)).IsSeparableBigraph
      · obtain ⟨_, ⟨f₂⟩⟩ := hG₂_sep
        let fG : twoK2Graph ↪g G'.toSimpleGraph := f₂.trans (SimpleGraph.Embedding.induce (H₂ ∪ S))
        obtain ⟨S', A', B', habA', hcdB', hsep'₀⟩ := exists_minimallySeparates_between_twoK2 fG
        have hdisj_H₁_HS : Disjoint H₁ (H₂ ∪ S) :=
          Disjoint.union_right hsep₁.disjoint hsep₁.disjoint_left_H1.symm
        obtain ⟨S'', H₁', H₂', hsep'', he₁', he₂', hH₂'_nosim, w', hw'H₁', hw'HS⟩ :
            ∃ S'' H₁' H₂' : Set W, MinimallySeparates G' S'' H₁' H₂' ∧ e₁ ∈ H₁' ∧ e₂ ∈ H₁' ∧
              (∀ a ∈ H₂', ∀ b ∈ H₂', ¬ G'.IsSignedSimplicialEdge s(a, b)) ∧
              ∃ w' ∈ H₁', w' ∈ H₂ ∪ S := by
          rcases orient_sep hsep'₀ with ⟨h1, h2, hn'⟩ | ⟨h1, h2, hn'⟩
          exacts [⟨S', A', B', hsep'₀, h1, h2, hn', (f₂ (.inl 0)).1,
              habA' (.inl rfl), (f₂ (.inl 0)).2⟩,
            ⟨S', B', A', hsep'₀.symm, h1, h2, hn', (f₂ (.inr 0)).1,
              hcdB' (.inl rfl), (f₂ (.inr 0)).2⟩]
        have hcard3 : 3 ≤ H₁'.ncard := by
          have hsub : ({e₁, e₂, w'} : Set W) ⊆ H₁' := by
            rintro x (rfl | rfl | rfl); exacts [he₁', he₂', hw'H₁']
          have he₁_ne_w : e₁ ≠ w' := fun h ↦ Set.disjoint_left.mp hdisj_H₁_HS he₁H₁ (h ▸ hw'HS)
          have he₂_ne_w : e₂ ≠ w' := fun h ↦ Set.disjoint_left.mp hdisj_H₁_HS he₂H₁ (h ▸ hw'HS)
          have hc3 : ({e₁, e₂, w'} : Set W).ncard = 3 := by
            rw [Set.ncard_insert_of_notMem (by simp [he_adj.ne, he₁_ne_w]),
              Set.ncard_insert_of_notMem (by simp [he₂_ne_w]), Set.ncard_singleton]
          exact hc3 ▸ Set.ncard_le_ncard hsub (Set.toFinite _)
        by_cases hG₂'_sep : (G'.induce (H₂' ∪ S'')).IsSeparableBigraph
        · obtain ⟨s, hT₂⟩ := exists_tadpole_at_separator_of_separable_aux hXY huniv hsep'' hC hD
            (fun A _ ↦ hG'.induce A) hcard3 (hsep''.nonempty_of_connected hconn')
            hG₂'_sep hH₂'_nosim
            (fun {W''} _ G'' hlt hc'' hch'' hs'' {e''} he'' hu'' ↦
              ih (Set.univ : Set W'').ncard (hn ▸ hlt) G'' rfl hc'' hch'' hs'' he'' hu'')
          exact finish_sep hsep'' he₁' hT₂
        · obtain ⟨s, hT₂⟩ := exists_tadpole_at_separator_of_nonSeparable hXY huniv hsep'' hF5 hC hD
            (hG'.induce _) hG₂'_sep hH₂'_nosim
          exact finish_sep hsep'' he₁' hT₂
      · obtain ⟨s, hT₂⟩ := exists_tadpole_at_separator_of_nonSeparable hXY huniv hsep₁ hF5 hC hD
          (hG'.induce _) hG₂_sep hH₂_nosim
        exact finish_sep hsep₁ he₁H₁ hT₂

/-- Unconditional separator tadpole extraction theorem: if `S` minimally separates `H₁` and `H₂`
in a finite `{C_{2k} (k ≥ 3), D}`-free signed bigraph `G` with `3 ≤ H₁.ncard`, every proper
induced subgraph of `G` is chordal, `G.induce (H₂ ∪ S)` is separable, and `H₂` has no signed
simplicial edge of `G`, then `G.induce (H₂ ∪ S)` contains an induced tadpole intersecting `S`
solely at its end. -/
theorem exists_tadpole_at_separator {V : Type*} [Finite V]
    {G : SignedSimpleGraph V} {X Y S H₁ H₂ : Set V}
    (hXY : G.IsSignedBigraphWith X Y) (huniv : X ∪ Y = Set.univ)
    (hsep : MinimallySeparates G S H₁ H₂)
    (hC : ∀ k : ℕ, 3 ≤ k → ¬ G.ContainsTemplate (C2k k)) (hD : ¬ G.ContainsTemplate D)
    (hG_ind : ∀ A : Set V, A.ncard < (Set.univ : Set V).ncard →
      (G.induce A).IsChordalSignedBigraph)
    (hH₁_card : 3 ≤ H₁.ncard)
    (hG₂_sep : (G.induce (H₂ ∪ S)).IsSeparableBigraph)
    (hH₂_nosim : ∀ a ∈ H₂, ∀ b ∈ H₂, ¬ G.IsSignedSimplicialEdge s(a, b)) :
    ∃ s : TadpoleShape, ContainsTemplateAt (G.induce (H₂ ∪ S)) (tadpoleTemplate s)
      (Subtype.val ⁻¹' S) {tadpoleEnd s} :=
  exists_tadpole_at_separator_of_separable hXY huniv hsep hC hD hG_ind hH₁_card hG₂_sep hH₂_nosim
    fun _ _ ↦ exists_tadpole_end_adj_of_unique_signedSimplicialEdge

end RepairedLemmaS2

end Papers.arxiv_2512_14886
