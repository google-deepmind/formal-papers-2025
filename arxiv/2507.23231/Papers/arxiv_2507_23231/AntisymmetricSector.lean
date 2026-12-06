module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hartosh Singh Bal, "Perfecting the Line
   Graph", arXiv:2507.23231, https://arxiv.org/abs/2507.23231. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.LineGraph.Whitney
public import PaperLib.Combinatorics.SignedGraph.Spectrum
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Papers.arxiv_2507_23231.PerfectionAndBox

/-!
# Antisymmetric Sector, Switching Equivalence, Gram Factorization, and Whitney Refinement

This module formalizes the antisymmetric signed-graph theory of Sections 3 and 4 of
*Perfecting the Line Graph* (`arXiv:2507.23231`):
- **Lemma 3 (`lem:switching-welldefined`)**: switching well-definedness of the antisymmetric signed
  overlap graph $\mathcal{A}(G)$ and diagonal $\pm 1$ matrix conjugation $M' = D M D$ under
  reorienting any subset of edges.
- **Section 4.2 Gram factorization & Theorem 12 (`thm:Whitney-refined`)**:
  $M + 2I = D^\top D \succeq 0$ (all eigenvalues $\ge -2$), separation of Whitney's exceptional pair
  $\{K_3, K_{1,3}\}$, and the Whitney refinement ($L(G) \cong L(H)$ and
  $[\mathcal{A}(G)] = [\mathcal{A}(H)]$ imply $G \cong H$ for finite connected simple graphs).
- **Theorem 11 (`Theorem 11`)**: rule-based signed overlap matrix $M$ representing the adjacency
  operator of $\mathrm{HL}'_2(G)$ restricted to the antisymmetric subspace
  $\mathcal{A} = \{f : V(\mathrm{HL}'_2(G)) \to \mathbb{R} \mid f(u, v) = -f(v, u)\}$, together with
  the symmetric/antisymmetric basis actions used by Theorem 8 in `SpectrumAndRegular.lean`.
-/

@[expose] public section

namespace Papers.arxiv_2507_23231

open SimpleGraph
open scoped Matrix

/-! ### 1. Edge Orientations, Antisymmetric Signed Graph `𝒜(G)`, and Lemma 3 -/

section AntisymmetricSignedGraph

variable {V : Type*}

/-- Choice of one oriented representative `(u, v) : SymLiftVert G` for each undirected edge
`e : G.edgeSet`. -/
structure EdgeOrientation (G : SimpleGraph V) where
  /-- Assigned ordered edge `(tail e, head e)` for each `e ∈ E(G)`. -/
  toSymLiftVert : G.edgeSet → SymLiftVert G
  /-- Compatibility with the underlying unordered edge `e.1 : Sym2 V`. -/
  mk_eq : ∀ e : G.edgeSet, s((toSymLiftVert e).1.1, (toSymLiftVert e).1.2) = e.1

namespace EdgeOrientation

/-- Tail vertex `u` of the oriented edge `ω.toSymLiftVert e = (u, v)`. -/
def tail {G : SimpleGraph V} (ω : EdgeOrientation G) (e : G.edgeSet) : V :=
  (ω.toSymLiftVert e).1.1

/-- Head vertex `v` of the oriented edge `ω.toSymLiftVert e = (u, v)`. -/
def head {G : SimpleGraph V} (ω : EdgeOrientation G) (e : G.edgeSet) : V :=
  (ω.toSymLiftVert e).1.2

theorem tail_def {G : SimpleGraph V} (ω : EdgeOrientation G) (e : G.edgeSet) :
    ω.tail e = (ω.toSymLiftVert e).1.1 :=
  rfl

theorem head_def {G : SimpleGraph V} (ω : EdgeOrientation G) (e : G.edgeSet) :
    ω.head e = (ω.toSymLiftVert e).1.2 :=
  rfl

@[simp]
theorem mk_tail_head {G : SimpleGraph V} (ω : EdgeOrientation G) (e : G.edgeSet) :
    s(ω.tail e, ω.head e) = e.1 :=
  ω.mk_eq e

theorem adj {G : SimpleGraph V} (ω : EdgeOrientation G) (e : G.edgeSet) :
    G.Adj (ω.tail e) (ω.head e) :=
  (ω.toSymLiftVert e).2

theorem tail_ne_head {G : SimpleGraph V} (ω : EdgeOrientation G) (e : G.edgeSet) :
    ω.tail e ≠ ω.head e :=
  G.ne_of_adj (ω.adj e)

theorem toSymLiftVert_injective {G : SimpleGraph V} (ω : EdgeOrientation G) :
    Function.Injective ω.toSymLiftVert := by
  intro e₁ e₂ h
  apply Subtype.ext
  rw [← ω.mk_eq e₁, ← ω.mk_eq e₂, h]

/-- Every ordered edge `p : SymLiftVert G` is either `ω.toSymLiftVert e` or its reversal
`liftInvolutionIntrinsic G (ω.toSymLiftVert e)` for `e = ⟨s(p.1.1, p.1.2), p.2⟩`. -/
theorem eq_or_eq_involution {G : SimpleGraph V} (ω : EdgeOrientation G) (p : SymLiftVert G) :
    let e : G.edgeSet := ⟨s(p.1.1, p.1.2), p.2⟩
    p = ω.toSymLiftVert e ∨ p = liftInvolutionIntrinsic G (ω.toSymLiftVert e) := by
  intro e
  have hsym : s((ω.toSymLiftVert e).1.1, (ω.toSymLiftVert e).1.2) = s(p.1.1, p.1.2) := ω.mk_eq e
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · left
    exact Subtype.ext (Prod.ext h1.symm h2.symm)
  · right
    exact Subtype.ext (Prod.ext h2.symm h1.symm)

theorem exists_edge_eq_or_eq_involution {G : SimpleGraph V} (ω : EdgeOrientation G)
    (p : SymLiftVert G) :
    ∃ e : G.edgeSet,
      (⟨s(p.1.1, p.1.2), p.2⟩ : G.edgeSet) = e ∧
        (p = ω.toSymLiftVert e ∨ p = liftInvolutionIntrinsic G (ω.toSymLiftVert e)) :=
  ⟨⟨s(p.1.1, p.1.2), p.2⟩, rfl, ω.eq_or_eq_involution p⟩

/-- Canonical orientation on any graph via classical choice of an endpoint ordering on each edge. -/
noncomputable def arbitrary (G : SimpleGraph V) : EdgeOrientation G := by
  have hex : ∀ e : G.edgeSet, ∃ p : SymLiftVert G, s(p.1.1, p.1.2) = e.1 := by
    rintro ⟨d, hd⟩
    induction d using Sym2.ind with
    | _ u v =>
      rw [mem_edgeSet] at hd
      exact ⟨⟨(u, v), hd⟩, rfl⟩
  exact ⟨fun e ↦ Classical.choose (hex e), fun e ↦ Classical.choose_spec (hex e)⟩

theorem exists_lt_symLiftVert [LinearOrder V] (G : SimpleGraph V) (e : G.edgeSet) :
    ∃ p : SymLiftVert G, p.1.1 < p.1.2 ∧ s(p.1.1, p.1.2) = e.1 := by
  rcases e with ⟨d, hd⟩
  induction d using Sym2.ind with
  | _ u v =>
    rw [mem_edgeSet] at hd
    rcases lt_or_gt_of_ne (G.ne_of_adj hd) with huv | hvu
    · exact ⟨⟨(u, v), hd⟩, huv, rfl⟩
    · exact ⟨⟨(v, u), hd.symm⟩, hvu, Sym2.eq_swap⟩

/-- Canonical edge orientation induced by a linear order on `V`, orienting each `{u, v} ∈ E(G)` as
`(u, v)` with `u < v`. -/
noncomputable def ofLinearOrder [LinearOrder V] (G : SimpleGraph V) : EdgeOrientation G :=
  ⟨fun e ↦ Classical.choose (exists_lt_symLiftVert G e),
    fun e ↦ (Classical.choose_spec (exists_lt_symLiftVert G e)).2⟩

theorem tail_lt_head_ofLinearOrder [LinearOrder V] (G : SimpleGraph V) (e : G.edgeSet) :
    (ofLinearOrder G).tail e < (ofLinearOrder G).head e := by
  dsimp [ofLinearOrder, tail]
  exact (Classical.choose_spec (exists_lt_symLiftVert G e)).1

@[simp]
theorem ofLinearOrder_toSymLiftVert_of_lt [LinearOrder V] (G : SimpleGraph V) {u v : V}
    (huv : G.Adj u v) (hlt : u < v) :
    (ofLinearOrder G).toSymLiftVert ⟨s(u, v), huv⟩ = ⟨(u, v), huv⟩ := by
  let e : G.edgeSet := ⟨s(u, v), huv⟩
  have hlt' := tail_lt_head_ofLinearOrder G e
  have hmk := (ofLinearOrder G).mk_eq e
  change s((ofLinearOrder G).tail e, (ofLinearOrder G).head e) = s(u, v) at hmk
  rcases Sym2.eq_iff.mp hmk with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Subtype.ext (Prod.ext h1 h2)
  · exfalso
    rw [h1, h2] at hlt'
    exact lt_asymm hlt hlt'

/-- Reorient an arbitrary subset `S ⊆ E(G)` of edges by reversing `ω.toSymLiftVert e` for `e ∈ S`.
-/
noncomputable def flipSet {G : SimpleGraph V} (ω : EdgeOrientation G) (S : Set G.edgeSet) :
    EdgeOrientation G where
  toSymLiftVert e :=
    if (Classical.propDecidable (e ∈ S)).decide then
      liftInvolutionIntrinsic G (ω.toSymLiftVert e)
    else
      ω.toSymLiftVert e
  mk_eq e := by
    by_cases he : e ∈ S
    · simp [he, liftInvolutionIntrinsic_apply, Sym2.eq_swap, ω.mk_eq e]
    · simp [he, ω.mk_eq e]

/-- Push an `EdgeOrientation` forward along a graph isomorphism `φ : G ≃g H`. -/
noncomputable def mapIso {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}
    (ω : EdgeOrientation G) (φ : G ≃g H) : EdgeOrientation H where
  toSymLiftVert e :=
    let p := ω.toSymLiftVert (φ.symm.lineGraph e)
    ⟨(φ p.1.1, φ p.1.2), φ.map_adj_iff.mpr p.2⟩
  mk_eq e := by
    have hmk := ω.mk_eq (φ.symm.lineGraph e)
    have hmap := congrArg (Sym2.map φ) hmk
    change s(φ (ω.toSymLiftVert (φ.symm.lineGraph e)).1.1,
      φ (ω.toSymLiftVert (φ.symm.lineGraph e)).1.2) =
      Sym2.map φ (φ.symm.lineGraph e).1 at hmap
    exact hmap.trans (congrArg Subtype.val (φ.lineGraph.apply_symm_apply e))

end EdgeOrientation

/-- Symmetric overlap sign in `ℤˣ` for two oriented edges under `ω`: `+1` on same-end overlaps
(`tail e = tail f ∨ head e = head f`), `-1` otherwise. -/
noncomputable def overlapSign {G : SimpleGraph V} (ω : EdgeOrientation G)
    (e f : G.edgeSet) : ℤˣ := by
  classical
  exact if ω.tail e = ω.tail f ∨ ω.head e = ω.head f then 1 else -1

theorem overlapSign_symm {G : SimpleGraph V} (ω : EdgeOrientation G) (e f : G.edgeSet) :
    overlapSign ω e f = overlapSign ω f e := by
  classical
  dsimp [overlapSign]
  have hiff : (ω.tail e = ω.tail f ∨ ω.head e = ω.head f) ↔
      (ω.tail f = ω.tail e ∨ ω.head f = ω.head e) := by
    tauto
  by_cases h : ω.tail e = ω.tail f ∨ ω.head e = ω.head f
  · have h' := hiff.mp h
    simp [h, h']
  · have h' : ¬ (ω.tail f = ω.tail e ∨ ω.head f = ω.head e) := fun hf ↦ h (hiff.mpr hf)
    simp [h, h']

/-- Pairwise exclusivity of same-end and crossed overlaps on edges of a simple graph. -/
theorem sameEnd_and_crossed_disjoint {G : SimpleGraph V} (ω : EdgeOrientation G)
    {e f : G.edgeSet} :
    ¬ ((ω.tail e = ω.tail f ∨ ω.head e = ω.head f) ∧
        (ω.tail e = ω.head f ∨ ω.head e = ω.tail f)) := by
  rintro ⟨hsame, hcross⟩
  rcases hsame with htt | hhh <;> rcases hcross with hth | hht
  · exact ω.tail_ne_head f (htt.symm.trans hth)
  · exact ω.tail_ne_head e (htt.trans hht.symm)
  · exact ω.tail_ne_head e (hth.trans hhh.symm)
  · exact ω.tail_ne_head f (hht.symm.trans hhh)

/-- Characterization of `G.lineGraph.Adj e f` via the four endpoint overlap cases of `ω`. -/
theorem lineGraph_adj_iff_overlap {G : SimpleGraph V} (ω : EdgeOrientation G) (e f : G.edgeSet) :
    G.lineGraph.Adj e f ↔
      e ≠ f ∧
        ((ω.tail e = ω.tail f ∨ ω.head e = ω.head f) ∨
          (ω.tail e = ω.head f ∨ ω.head e = ω.tail f)) := by
  rw [lineGraph_adj_iff_exists]
  refine and_congr_right fun _ ↦ ?_
  constructor
  · rintro ⟨z, hze, hzf⟩
    rw [← ω.mk_tail_head e, Sym2.mem_iff] at hze
    rw [← ω.mk_tail_head f, Sym2.mem_iff] at hzf
    rcases hze with rfl | rfl <;> rcases hzf with h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr h)
    · exact Or.inl (Or.inr h)
  · rintro ((htt | hhh) | (hth | hht))
    · exact ⟨ω.tail e, by rw [← ω.mk_tail_head e]; exact Sym2.mem_mk_left _ _,
        by rw [← ω.mk_tail_head f, htt]; exact Sym2.mem_mk_left _ _⟩
    · exact ⟨ω.head e, by rw [← ω.mk_tail_head e]; exact Sym2.mem_mk_right _ _,
        by rw [← ω.mk_tail_head f, hhh]; exact Sym2.mem_mk_right _ _⟩
    · exact ⟨ω.tail e, by rw [← ω.mk_tail_head e]; exact Sym2.mem_mk_left _ _,
        by rw [← ω.mk_tail_head f, hth]; exact Sym2.mem_mk_right _ _⟩
    · exact ⟨ω.head e, by rw [← ω.mk_tail_head e]; exact Sym2.mem_mk_right _ _,
        by rw [← ω.mk_tail_head f, hht]; exact Sym2.mem_mk_left _ _⟩

/-- The antisymmetric signed overlap graph $\mathcal{A}(G, \omega)$ on `G.edgeSet` with ground graph
`G.lineGraph`, edge sign `+1` on same-end overlaps (tail–tail or head–head), and `-1` on crossed
overlaps (tail–head or head–tail). -/
noncomputable def antisymSignedGraph (G : SimpleGraph V) (ω : EdgeOrientation G) :
    SignedGraph G.edgeSet where
  ground := G.lineGraph
  sign d := Sym2.lift ⟨overlapSign ω, overlapSign_symm ω⟩ d.1

@[simp]
theorem antisymSignedGraph_ground (G : SimpleGraph V) (ω : EdgeOrientation G) :
    (antisymSignedGraph G ω).ground = G.lineGraph :=
  rfl

theorem antisymSignedGraph_edgeSign {G : SimpleGraph V} (ω : EdgeOrientation G)
    {e f : G.edgeSet} (hadj : G.lineGraph.Adj e f) :
    (antisymSignedGraph G ω).edgeSign hadj = overlapSign ω e f :=
  rfl

/-- Exact rule-based evaluation of `(antisymSignedGraph G ω).adjMatrix ℝ e f`: `+1` on same-end
overlaps, `-1` on crossed overlaps, and `0` otherwise. -/
theorem adjMatrix_antisymSignedGraph_apply [DecidableEq V] {G : SimpleGraph V}
    (ω : EdgeOrientation G) (e f : G.edgeSet) :
    (antisymSignedGraph G ω).adjMatrix ℝ e f =
      if e ≠ f ∧ (ω.tail e = ω.tail f ∨ ω.head e = ω.head f) then 1
      else if e ≠ f ∧ (ω.tail e = ω.head f ∨ ω.head e = ω.tail f) then -1
      else 0 := by
  by_cases hadj : G.lineGraph.Adj e f
  · have hadj' : (antisymSignedGraph G ω).ground.Adj e f := hadj
    rw [(antisymSignedGraph G ω).adjMatrix_apply_of_adj ℝ hadj']
    change ((overlapSign ω e f : ℤ) : ℝ) = _
    obtain ⟨hne, hor⟩ := (lineGraph_adj_iff_overlap ω e f).mp hadj
    by_cases hsame : ω.tail e = ω.tail f ∨ ω.head e = ω.head f
    · simp [overlapSign, hne, hsame]
    · have hcross : ω.tail e = ω.head f ∨ ω.head e = ω.tail f := hor.resolve_left hsame
      simp [overlapSign, hne, hsame, hcross]
  · have hadj' : ¬ (antisymSignedGraph G ω).ground.Adj e f := hadj
    rw [(antisymSignedGraph G ω).adjMatrix_apply_of_not_adj ℝ hadj']
    have hnsame : ¬ (e ≠ f ∧ (ω.tail e = ω.tail f ∨ ω.head e = ω.head f)) :=
      fun ⟨hne, hs⟩ ↦ hadj ((lineGraph_adj_iff_overlap ω e f).mpr ⟨hne, Or.inl hs⟩)
    have hncross : ¬ (e ≠ f ∧ (ω.tail e = ω.head f ∨ ω.head e = ω.tail f)) :=
      fun ⟨hne, hc⟩ ↦ hadj ((lineGraph_adj_iff_overlap ω e f).mpr ⟨hne, Or.inr hc⟩)
    simp [hnsame, hncross]

/-- Diagonal switching potential `s(e) ∈ {±1}` comparing two orientations `ω₁, ω₂` of `G`: `+1` if
`ω₁` and `ω₂` agree on `e`, and `-1` if `e` is reversed. -/
noncomputable def orientationSwitchSign {G : SimpleGraph V} (ω₁ ω₂ : EdgeOrientation G)
    (e : G.edgeSet) : ℤˣ := by
  classical
  exact if ω₂.toSymLiftVert e = ω₁.toSymLiftVert e then 1 else -1

theorem toSymLiftVert_eq_or_involution_of_orientation {G : SimpleGraph V}
    (ω₁ ω₂ : EdgeOrientation G) (e : G.edgeSet) :
    ω₂.toSymLiftVert e = ω₁.toSymLiftVert e ∨
      ω₂.toSymLiftVert e = liftInvolutionIntrinsic G (ω₁.toSymLiftVert e) := by
  have hsym : s(ω₂.tail e, ω₂.head e) = s(ω₁.tail e, ω₁.head e) :=
    (ω₂.mk_eq e).trans (ω₁.mk_eq e).symm
  rcases Sym2.eq_iff.mp hsym with ⟨h1, h2⟩ | ⟨h1, h2⟩
  · exact Or.inl (Subtype.ext (Prod.ext h1 h2))
  · exact Or.inr (Subtype.ext (Prod.ext h1 h2))

/-- **Lemma 3 (`\label{lem:switching-welldefined}`, potential switching identity)**:
Changing edge orientation from `ω₁` to `ω₂` switches `antisymSignedGraph G ω₁` by
`orientationSwitchSign ω₁ ω₂ : G.edgeSet → ℤˣ`. -/
theorem antisymSignedGraph_eq_switchBy {G : SimpleGraph V} (ω₁ ω₂ : EdgeOrientation G) :
    antisymSignedGraph G ω₂ =
      (antisymSignedGraph G ω₁).switchBy (orientationSwitchSign ω₁ ω₂) := by
  refine SignedGraph.ext_edgeSign rfl fun e f hadj _ ↦ ?_
  classical
  rw [(antisymSignedGraph G ω₁).edgeSign_switchBy _ hadj,
    antisymSignedGraph_edgeSign ω₂ hadj, antisymSignedGraph_edgeSign ω₁ hadj]
  obtain ⟨_, hor₁⟩ := (lineGraph_adj_iff_overlap ω₁ e f).mp hadj
  have hdisj₁ := sameEnd_and_crossed_disjoint ω₁ (e := e) (f := f)
  rcases toSymLiftVert_eq_or_involution_of_orientation ω₁ ω₂ e with he_eq | he_rev <;>
    rcases toSymLiftVert_eq_or_involution_of_orientation ω₁ ω₂ f with hf_eq | hf_rev
  · have ht_e : ω₂.tail e = ω₁.tail e := congrArg (fun p ↦ p.1.1) he_eq
    have hh_e : ω₂.head e = ω₁.head e := congrArg (fun p ↦ p.1.2) he_eq
    have ht_f : ω₂.tail f = ω₁.tail f := congrArg (fun p ↦ p.1.1) hf_eq
    have hh_f : ω₂.head f = ω₁.head f := congrArg (fun p ↦ p.1.2) hf_eq
    simp [orientationSwitchSign, he_eq, hf_eq, overlapSign, ht_e, hh_e, ht_f, hh_f]
  · have hne_f : ω₂.toSymLiftVert f ≠ ω₁.toSymLiftVert f := by
      rw [hf_rev]
      exact liftInvolutionIntrinsic_ne_self G _
    have ht_e : ω₂.tail e = ω₁.tail e := congrArg (fun p ↦ p.1.1) he_eq
    have hh_e : ω₂.head e = ω₁.head e := congrArg (fun p ↦ p.1.2) he_eq
    have ht_f : ω₂.tail f = ω₁.head f := congrArg (fun p ↦ p.1.1) hf_rev
    have hh_f : ω₂.head f = ω₁.tail f := congrArg (fun p ↦ p.1.2) hf_rev
    simp only [orientationSwitchSign, he_eq, ↓reduceIte, hne_f, one_mul, mul_neg, mul_one,
      overlapSign, ht_e, hh_e, ht_f, hh_f]
    rcases hor₁ with hs₁ | hc₁
    · have hnc₁ : ¬ (ω₁.tail e = ω₁.head f ∨ ω₁.head e = ω₁.tail f) := fun hc ↦ hdisj₁ ⟨hs₁, hc⟩
      simp [hs₁, hnc₁]
    · have hns₁ : ¬ (ω₁.tail e = ω₁.tail f ∨ ω₁.head e = ω₁.head f) := fun hs ↦ hdisj₁ ⟨hs, hc₁⟩
      simp [hc₁, hns₁]
  · have hne_e : ω₂.toSymLiftVert e ≠ ω₁.toSymLiftVert e := by
      rw [he_rev]
      exact liftInvolutionIntrinsic_ne_self G _
    have ht_e : ω₂.tail e = ω₁.head e := congrArg (fun p ↦ p.1.1) he_rev
    have hh_e : ω₂.head e = ω₁.tail e := congrArg (fun p ↦ p.1.2) he_rev
    have ht_f : ω₂.tail f = ω₁.tail f := congrArg (fun p ↦ p.1.1) hf_eq
    have hh_f : ω₂.head f = ω₁.head f := congrArg (fun p ↦ p.1.2) hf_eq
    simp only [orientationSwitchSign, hne_e, ↓reduceIte, hf_eq, mul_one, neg_one_mul,
      overlapSign, ht_e, hh_e, ht_f, hh_f]
    rcases hor₁ with hs₁ | hc₁
    · have hnc₁ : ¬ (ω₁.head e = ω₁.tail f ∨ ω₁.tail e = ω₁.head f) :=
        fun hc ↦ hdisj₁ ⟨hs₁, hc.symm⟩
      simp [hs₁, hnc₁]
    · have hns₁ : ¬ (ω₁.tail e = ω₁.tail f ∨ ω₁.head e = ω₁.head f) := fun hs ↦ hdisj₁ ⟨hs, hc₁⟩
      have hc₁' : ω₁.head e = ω₁.tail f ∨ ω₁.tail e = ω₁.head f := hc₁.symm
      simp [hc₁', hns₁]
  · have hne_e : ω₂.toSymLiftVert e ≠ ω₁.toSymLiftVert e := by
      rw [he_rev]
      exact liftInvolutionIntrinsic_ne_self G _
    have hne_f : ω₂.toSymLiftVert f ≠ ω₁.toSymLiftVert f := by
      rw [hf_rev]
      exact liftInvolutionIntrinsic_ne_self G _
    have ht_e : ω₂.tail e = ω₁.head e := congrArg (fun p ↦ p.1.1) he_rev
    have hh_e : ω₂.head e = ω₁.tail e := congrArg (fun p ↦ p.1.2) he_rev
    have ht_f : ω₂.tail f = ω₁.head f := congrArg (fun p ↦ p.1.1) hf_rev
    have hh_f : ω₂.head f = ω₁.tail f := congrArg (fun p ↦ p.1.2) hf_rev
    simp only [orientationSwitchSign, hne_e, hne_f, ↓reduceIte, neg_one_mul, mul_neg, mul_one,
      neg_neg, overlapSign, ht_e, hh_e, ht_f, hh_f]
    have hcomm : (ω₁.head e = ω₁.head f ∨ ω₁.tail e = ω₁.tail f) ↔
        (ω₁.tail e = ω₁.tail f ∨ ω₁.head e = ω₁.head f) := or_comm
    by_cases hs₁ : ω₁.tail e = ω₁.tail f ∨ ω₁.head e = ω₁.head f
    · simp [hs₁, hcomm.mpr hs₁]
    · have hs₁' : ¬ (ω₁.head e = ω₁.head f ∨ ω₁.tail e = ω₁.tail f) := fun h ↦ hs₁ (hcomm.mp h)
      simp [hs₁, hs₁']

/-- **Lemma 3 (`\label{lem:switching-welldefined}`, switching equivalence)**:
For any two edge orientations `ω₁, ω₂` of a finite graph `G` (in particular when `ω₂ = ω₁.flipSet S`
reorients an arbitrary subset `S ⊆ E(G)`), `antisymSignedGraph G ω₁` and `antisymSignedGraph G ω₂`
are switching-equivalent. -/
theorem isSwitchingEquiv_antisymSignedGraph [Finite V] {G : SimpleGraph V}
    (ω₁ ω₂ : EdgeOrientation G) :
    (antisymSignedGraph G ω₁).IsSwitchingEquiv (antisymSignedGraph G ω₂) := by
  have : Finite (Sym2 V) := Finite.of_surjective _ Sym2.mk_surjective
  rw [antisymSignedGraph_eq_switchBy ω₁ ω₂]
  exact SignedGraph.isSwitchingEquiv_of_switchBy _ _

/-- **Lemma 3 (`\label{lem:switching-welldefined}`, diagonal matrix conjugation $M' = D M D$)**:
On a finite simple graph `G`, changing orientation from `ω₁` to `ω₂` conjugates the signed
adjacency matrix by a diagonal matrix `D = diag(s)` with `s(e) ∈ {1, -1}` (`M' = D * M * D`). -/
theorem adjMatrix_antisymSignedGraph_conj_diagonal
    (G : SimpleGraph V) [Fintype G.edgeSet] [DecidableEq G.edgeSet] (ω₁ ω₂ : EdgeOrientation G) :
    ∃ s : G.edgeSet → ℝ,
      (∀ e : G.edgeSet, s e = 1 ∨ s e = -1) ∧
      (antisymSignedGraph G ω₂).adjMatrix ℝ =
        Matrix.diagonal s * (antisymSignedGraph G ω₁).adjMatrix ℝ * Matrix.diagonal s := by
  refine ⟨fun e ↦ (orientationSwitchSign ω₁ ω₂ e : ℝ), fun e ↦ ?_, ?_⟩
  · rcases Int.units_eq_one_or (orientationSwitchSign ω₁ ω₂ e) with h1 | hm1
    · exact Or.inl (by simp [h1])
    · exact Or.inr (by simp [hm1])
  · rw [antisymSignedGraph_eq_switchBy ω₁ ω₂, (antisymSignedGraph G ω₁).adjMatrix_switchBy _ ℝ]

end AntisymmetricSignedGraph

/-! ### 2. Oriented Incidence Matrix, Gram PSD `-2` Bound, and Theorem 12 (Whitney Refined) -/

section GramAndWhitneyRefined

/-- Oriented vertex–edge incidence matrix $D = T - H \in \mathbb{R}^{V \times E(G)}$ associated to
an edge orientation `ω`, with `D v e = +1` at `v = ω.tail e`, `-1` at `v = ω.head e`, and `0`
otherwise. -/
def orientedIncMatrix {V : Type*} [DecidableEq V] (G : SimpleGraph V) (ω : EdgeOrientation G) :
    Matrix V G.edgeSet ℝ :=
  Matrix.of fun v e ↦ (if v = ω.tail e then 1 else 0) - (if v = ω.head e then 1 else 0)

@[simp]
theorem orientedIncMatrix_apply {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    (ω : EdgeOrientation G) (v : V) (e : G.edgeSet) :
    orientedIncMatrix G ω v e =
      (if v = ω.tail e then 1 else 0) - (if v = ω.head e then 1 else 0) :=
  rfl

/-- **Section 4.2 Gram factorization (`perfect_anew__18_.tex:L1026-L1031`)**:
$D^\top D = M(\mathcal{A}(G, \omega)) + 2 I$. -/
theorem transpose_mul_orientedIncMatrix {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) (ω : EdgeOrientation G) :
    (orientedIncMatrix G ω)ᵀ * orientedIncMatrix G ω =
      (antisymSignedGraph G ω).adjMatrix ℝ + (2 : ℝ) • 1 := by
  classical
  ext e f
  have hite_mul : ∀ (P Q : Prop) [Decidable P] [Decidable Q],
      (if P then (1 : ℝ) else 0) * (if Q then 1 else 0) = if P ∧ Q then 1 else 0 := by
    intro P Q _ _
    by_cases hP : P <;> simp [hP]
  have hexpand :
      ((orientedIncMatrix G ω)ᵀ * orientedIncMatrix G ω) e f =
        (if ω.tail e = ω.tail f then (1 : ℝ) else 0) -
        (if ω.tail e = ω.head f then 1 else 0) -
        (if ω.head e = ω.tail f then 1 else 0) +
        (if ω.head e = ω.head f then 1 else 0) := by
    rw [Matrix.mul_apply]
    simp only [Matrix.transpose_apply, orientedIncMatrix_apply]
    have hmul : ∀ v : V,
        ((if v = ω.tail e then (1 : ℝ) else 0) - (if v = ω.head e then 1 else 0)) *
          ((if v = ω.tail f then 1 else 0) - (if v = ω.head f then 1 else 0)) =
        (if v = ω.tail e ∧ v = ω.tail f then 1 else 0) -
        (if v = ω.tail e ∧ v = ω.head f then 1 else 0) -
        (if v = ω.head e ∧ v = ω.tail f then 1 else 0) +
        (if v = ω.head e ∧ v = ω.head f then 1 else 0) := by
      intro v
      rw [sub_mul, mul_sub, mul_sub, hite_mul, hite_mul, hite_mul, hite_mul]
      ring
    have hpair : ∀ a b : V,
        ∑ v : V, (if v = a ∧ v = b then (1 : ℝ) else 0) = if a = b then 1 else 0 := by
      intro a b
      by_cases hab : a = b
      · subst hab; simp
      · have h0 : ∀ v : V, (if v = a ∧ v = b then (1 : ℝ) else 0) = 0 := by
          intro v
          by_cases hva : v = a
          · subst hva; simp [hab]
          · simp [hva]
        simp [h0, hab]
    simp_rw [hmul, Finset.sum_add_distrib, Finset.sum_sub_distrib, hpair]
  rw [hexpand, Matrix.add_apply, Matrix.smul_apply, Matrix.one_apply,
    adjMatrix_antisymSignedGraph_apply]
  by_cases hef : e = f
  · subst hef
    have hne := ω.tail_ne_head e
    simp [hne, hne.symm]
    norm_num
  · simp only [hef, ne_eq, not_false_eq_true, true_and, ↓reduceIte, smul_zero, add_zero]
    have hdisj := sameEnd_and_crossed_disjoint ω (e := e) (f := f)
    have hboth_same : ¬ (ω.tail e = ω.tail f ∧ ω.head e = ω.head f) := by
      rintro ⟨htt, hhh⟩
      apply hef
      apply Subtype.ext
      rw [← ω.mk_tail_head e, ← ω.mk_tail_head f, htt, hhh]
    have hboth_cross : ¬ (ω.tail e = ω.head f ∧ ω.head e = ω.tail f) := by
      rintro ⟨hth, hht⟩
      apply hef
      apply Subtype.ext
      rw [← ω.mk_tail_head e, ← ω.mk_tail_head f, hth, hht]
      exact Sym2.eq_swap
    by_cases hsame : ω.tail e = ω.tail f ∨ ω.head e = ω.head f
    · have hncross : ¬ (ω.tail e = ω.head f ∨ ω.head e = ω.tail f) :=
        fun hc ↦ hdisj ⟨hsame, hc⟩
      have hnth : ω.tail e ≠ ω.head f := fun h ↦ hncross (Or.inl h)
      have hnht : ω.head e ≠ ω.tail f := fun h ↦ hncross (Or.inr h)
      by_cases htt : ω.tail e = ω.tail f
      · have hnhh : ω.head e ≠ ω.head f := fun h ↦ hboth_same ⟨htt, h⟩
        rw [ite_eq_left htt, ite_eq_right hnth, ite_eq_right hnht, ite_eq_right hnhh,
          ite_eq_left hsame]
        norm_num
      · have hhh : ω.head e = ω.head f := hsame.resolve_left htt
        rw [ite_eq_right htt, ite_eq_right hnth, ite_eq_right hnht, ite_eq_left hhh,
          ite_eq_left hsame]
        norm_num
    · have hntt : ω.tail e ≠ ω.tail f := fun h ↦ hsame (Or.inl h)
      have hnhh : ω.head e ≠ ω.head f := fun h ↦ hsame (Or.inr h)
      by_cases hcross : ω.tail e = ω.head f ∨ ω.head e = ω.tail f
      · by_cases hth : ω.tail e = ω.head f
        · have hnht : ω.head e ≠ ω.tail f := fun h ↦ hboth_cross ⟨hth, h⟩
          rw [ite_eq_right hntt, ite_eq_left hth, ite_eq_right hnht, ite_eq_right hnhh,
            ite_eq_right hsame, ite_eq_left hcross]
          norm_num
        · have hht : ω.head e = ω.tail f := hcross.resolve_left hth
          rw [ite_eq_right hntt, ite_eq_right hth, ite_eq_left hht, ite_eq_right hnhh,
            ite_eq_right hsame, ite_eq_left hcross]
          norm_num
      · have hnth : ω.tail e ≠ ω.head f := fun h ↦ hcross (Or.inl h)
        have hnht : ω.head e ≠ ω.tail f := fun h ↦ hcross (Or.inr h)
        rw [ite_eq_right hntt, ite_eq_right hnth, ite_eq_right hnht, ite_eq_right hnhh,
          ite_eq_right hsame, ite_eq_right hcross]
        norm_num

/-- **Section 4.2 PSD property (`perfect_anew__18_.tex:L1030-L1032`)**:
$M(\mathcal{A}(G, \omega)) + 2 I$ is positive semidefinite. -/
theorem posSemidef_antisymAdjMatrix_add_two {V : Type*} [Finite V] [DecidableEq V]
    (G : SimpleGraph V) (ω : EdgeOrientation G) :
    ((antisymSignedGraph G ω).adjMatrix ℝ + (2 : ℝ) • 1).PosSemidef := by
  let _ : Fintype V := Fintype.ofFinite V
  let _ : Fintype G.edgeSet := Fintype.ofFinite G.edgeSet
  rw [← transpose_mul_orientedIncMatrix G ω, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact Matrix.posSemidef_conjTranspose_mul_self (orientedIncMatrix G ω)

/-- Every real eigenvalue of $\mathcal{A}(G, \omega)$ is bounded below by `-2`. -/
theorem neg_two_le_of_mem_antisym_spectrumMultiset {V : Type*} [Finite V]
    (G : SimpleGraph V) [Fintype G.edgeSet] (ω : EdgeOrientation G) {μ : ℝ}
    (hμ : μ ∈ (antisymSignedGraph G ω).spectrumMultiset) :
    -2 ≤ μ := by
  classical
  let _ : Fintype V := Fintype.ofFinite V
  let S := antisymSignedGraph G ω
  let hH := S.isHermitian_adjMatrix_real
  have hroot : Polynomial.IsRoot S.charpoly μ :=
    (Polynomial.mem_roots S.monic_charpoly.ne_zero).mp hμ
  rw [Polynomial.IsRoot.def, S.charpoly_eq_charpoly, hH.charpoly_eq, Polynomial.eval_prod] at hroot
  obtain ⟨j, -, hj⟩ := Finset.prod_eq_zero_iff.mp hroot
  simp only [Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C, sub_eq_zero] at hj
  change μ = hH.eigenvalues j at hj
  subst hj
  let v : G.edgeSet → ℝ := ⇑(hH.eigenvectorBasis j)
  have hv_ne : v ≠ 0 := by
    intro hv0
    apply hH.eigenvectorBasis.orthonormal.ne_zero j
    ext i
    exact congrFun hv0 i
  have hv_eig : S.adjMatrix ℝ *ᵥ v = hH.eigenvalues j • v := hH.mulVec_eigenvectorBasis j
  have hpsd := (posSemidef_antisymAdjMatrix_add_two G ω).dotProduct_mulVec_nonneg v
  have hexp : v ⬝ᵥ ((S.adjMatrix ℝ + (2 : ℝ) • 1) *ᵥ v) =
      (hH.eigenvalues j + 2) * (v ⬝ᵥ v) := by
    rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec, hv_eig, dotProduct_add,
      dotProduct_smul, dotProduct_smul, smul_eq_mul, smul_eq_mul]
    ring
  obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hv_ne
  have hpos : 0 < v ⬝ᵥ v :=
    Finset.sum_pos' (fun i _ ↦ mul_self_nonneg (v i))
      ⟨j₀, Finset.mem_univ j₀, mul_self_pos.mpr hj₀⟩
  rw [star_trivial, hexp] at hpsd
  have hnn : 0 ≤ hH.eigenvalues j + 2 := nonneg_of_mul_nonneg_left hpsd hpos
  linarith

/-- Pushing a base graph isomorphism `φ : G ≃g H` forward gives a switching isomorphism between
`antisymSignedGraph G ωG` and `antisymSignedGraph H ωH`. -/
theorem Iso.isSwitchingIso_antisymSignedGraph {V₁ V₂ : Type*} [Finite V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂} (φ : G ≃g H)
    (ωG : EdgeOrientation G) (ωH : EdgeOrientation H) :
    (antisymSignedGraph G ωG).IsSwitchingIso (antisymSignedGraph H ωH) := by
  let ωH' := ωG.mapIso φ
  have hsigned : (antisymSignedGraph G ωG).IsSignedIso (antisymSignedGraph H ωH') := by
    refine ⟨{ toIso := φ.lineGraph, map_edgeSign' := fun {e f} _ ↦ ?_ }⟩
    classical
    change overlapSign ωH' (φ.lineGraph e) (φ.lineGraph f) = overlapSign ωG e f
    dsimp [overlapSign]
    refine if_congr ?_ rfl rfl
    dsimp [EdgeOrientation.tail, EdgeOrientation.head, ωH', EdgeOrientation.mapIso]
    have h1 : φ.symm.lineGraph (φ.lineGraph e) = e := φ.lineGraph.symm_apply_apply e
    have h2 : φ.symm.lineGraph (φ.lineGraph f) = f := φ.lineGraph.symm_apply_apply f
    rw [h1, h2, φ.injective.eq_iff, φ.injective.eq_iff]
  exact hsigned.isSwitchingIso.trans (isSwitchingEquiv_antisymSignedGraph ωH' ωH).isSwitchingIso

/-- Explicit separation of Whitney's exceptional pair `{K₃, K_{1,3}}` via the antisymmetric signed
graph: `𝒜(K₃)` is an unbalanced signed triangle (`negTriangleDegree > 0`), whereas `𝒜(K_{1,3})` is
switching-equivalent to the balanced all-positive triangle (`negTriangleDegree = 0`). -/
theorem not_isSwitchingIso_antisym_completeGraph_three_starGraph_four
    (ω₁ : EdgeOrientation (completeGraph (Fin 3)))
    (ω₂ : EdgeOrientation (starGraph (0 : Fin 4))) :
    ¬ (antisymSignedGraph (completeGraph (Fin 3)) ω₁).IsSwitchingIso
        (antisymSignedGraph (starGraph (0 : Fin 4)) ω₂) := by
  classical
  intro hsw
  let ωK3 := EdgeOrientation.ofLinearOrder (completeGraph (Fin 3))
  let ωStar := EdgeOrientation.ofLinearOrder (starGraph (0 : Fin 4))
  have hsw' :
      (antisymSignedGraph (completeGraph (Fin 3)) ωK3).IsSwitchingIso
        (antisymSignedGraph (starGraph (0 : Fin 4)) ωStar) :=
    (isSwitchingEquiv_antisymSignedGraph ωK3 ω₁).isSwitchingIso.trans
      (hsw.trans (isSwitchingEquiv_antisymSignedGraph ω₂ ωStar).isSwitchingIso)
  have hstar_pos :
      antisymSignedGraph (starGraph (0 : Fin 4)) ωStar =
        (starGraph (0 : Fin 4)).lineGraph.toAllPos := by
    have htail0 : ∀ e : (starGraph (0 : Fin 4)).edgeSet, ωStar.tail e = 0 := by
      intro e
      have hadj := ωStar.adj e
      have hlt : ωStar.tail e < ωStar.head e :=
        EdgeOrientation.tail_lt_head_ofLinearOrder (starGraph (0 : Fin 4)) e
      rw [starGraph_adj] at hadj
      rcases hadj.2 with h0 | h0
      · exact h0
      · exfalso
        rw [h0] at hlt
        exact not_lt_of_ge (Fin.zero_le _) hlt
    refine SignedGraph.ext_edgeSign rfl fun e f hadj _ ↦ ?_
    change overlapSign ωStar e f = 1
    dsimp [overlapSign]
    have ht : ωStar.tail e = ωStar.tail f := (htail0 e).trans (htail0 f).symm
    simp [ht]
  obtain ⟨eqv, hdeg_eq⟩ := hsw'.exists_equiv_negTriangleDegree_eq
  let e01 : (completeGraph (Fin 3)).edgeSet := ⟨s(0, 1), by decide⟩
  let e02 : (completeGraph (Fin 3)).edgeSet := ⟨s(0, 2), by decide⟩
  let e12 : (completeGraph (Fin 3)).edgeSet := ⟨s(1, 2), by decide⟩
  have hdeg0 :
      (antisymSignedGraph (starGraph (0 : Fin 4)) ωStar).negTriangleDegree (eqv e01) = 0 := by
    rw [hstar_pos]
    exact SignedGraph.negTriangleDegree_toAllPos _ _
  have hdeg_pos :
      0 < (antisymSignedGraph (completeGraph (Fin 3)) ωK3).negTriangleDegree e01 := by
    rw [SignedGraph.negTriangleDegree_def, Finset.card_pos]
    refine ⟨(e02, e12), Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩⟩
    have h01 : ωK3.toSymLiftVert e01 = ⟨(0, 1), by decide⟩ :=
      EdgeOrientation.ofLinearOrder_toSymLiftVert_of_lt _ (by decide) (by decide)
    have h02 : ωK3.toSymLiftVert e02 = ⟨(0, 2), by decide⟩ :=
      EdgeOrientation.ofLinearOrder_toSymLiftVert_of_lt _ (by decide) (by decide)
    have h12 : ωK3.toSymLiftVert e12 = ⟨(1, 2), by decide⟩ :=
      EdgeOrientation.ofLinearOrder_toSymLiftVert_of_lt _ (by decide) (by decide)
    have ht01 : ωK3.tail e01 = 0 := congrArg (fun p ↦ p.1.1) h01
    have hh01 : ωK3.head e01 = 1 := congrArg (fun p ↦ p.1.2) h01
    have ht02 : ωK3.tail e02 = 0 := congrArg (fun p ↦ p.1.1) h02
    have hh02 : ωK3.head e02 = 2 := congrArg (fun p ↦ p.1.2) h02
    have ht12 : ωK3.tail e12 = 1 := congrArg (fun p ↦ p.1.1) h12
    have hh12 : ωK3.head e12 = 2 := congrArg (fun p ↦ p.1.2) h12
    have hadj1 : (completeGraph (Fin 3)).lineGraph.Adj e01 e02 :=
      lineGraph_adj_iff_exists.mpr ⟨by decide, 0, Sym2.mem_mk_left 0 1, Sym2.mem_mk_left 0 2⟩
    have hadj2 : (completeGraph (Fin 3)).lineGraph.Adj e02 e12 :=
      lineGraph_adj_iff_exists.mpr ⟨by decide, 2, Sym2.mem_mk_right 0 2, Sym2.mem_mk_right 1 2⟩
    have hadj3 : (completeGraph (Fin 3)).lineGraph.Adj e12 e01 :=
      lineGraph_adj_iff_exists.mpr ⟨by decide, 1, Sym2.mem_mk_left 1 2, Sym2.mem_mk_right 0 1⟩
    refine ⟨hadj1, hadj2, hadj3, ?_⟩
    rw [antisymSignedGraph_edgeSign ωK3 hadj1, antisymSignedGraph_edgeSign ωK3 hadj2,
      antisymSignedGraph_edgeSign ωK3 hadj3]
    have hs1 : overlapSign ωK3 e01 e02 = 1 := by simp [overlapSign, ht01, hh01, ht02, hh02]
    have hs2 : overlapSign ωK3 e02 e12 = 1 := by simp [overlapSign, ht02, hh02, ht12, hh12]
    have hs3 : overlapSign ωK3 e12 e01 = -1 := by simp [overlapSign, ht12, hh12, ht01, hh01]
    rw [hs1, hs2, hs3]
    decide
  have hEq := hdeg_eq e01
  omega

/-- **Theorem 12 (`\label{thm:Whitney-refined}`, Whitney refinement via the antisymmetric
sector)**:
Let `G` and `H` be finite connected simple graphs. If `L(G) ≃g L(H)` and `[𝒜(G)] = [𝒜(H)]`
(`SignedGraph.IsSwitchingIso`), then `G ≃g H`. -/
theorem whitney_refined {V₁ V₂ : Type*} [Finite V₁] [Finite V₂]
    {G : SimpleGraph V₁} {H : SimpleGraph V₂}
    (hG : G.Connected) (hH : H.Connected)
    (ωG : EdgeOrientation G) (ωH : EdgeOrientation H)
    (hL : Nonempty (G.lineGraph ≃g H.lineGraph))
    (hA : (antisymSignedGraph G ωG).IsSwitchingIso (antisymSignedGraph H ωH)) :
    Nonempty (G ≃g H) := by
  obtain ⟨φL⟩ := hL
  rcases G.edgeSet.eq_empty_or_nonempty with hG_emp | hG_ne
  · have hE₁ : IsEmpty G.edgeSet := Set.isEmpty_coe_sort.mpr hG_emp
    have hE₂ : IsEmpty H.edgeSet := φL.toEquiv.symm.isEmpty
    obtain ⟨v₀⟩ := hG.nonempty
    obtain ⟨w₀⟩ := hH.nonempty
    have hsub₁ : ∀ v : V₁, v = v₀ := by
      intro v
      obtain ⟨p⟩ := hG.preconnected v v₀
      cases p with
      | nil => rfl
      | @cons _ b _ hab _ => exact False.elim (hE₁.false ⟨s(v, b), hab⟩)
    have hsub₂ : ∀ w : V₂, w = w₀ := by
      intro w
      obtain ⟨p⟩ := hH.preconnected w w₀
      cases p with
      | nil => rfl
      | @cons _ b _ hab _ => exact False.elim (hE₂.false ⟨s(w, b), hab⟩)
    refine ⟨{ toEquiv :=
                { toFun := fun _ ↦ w₀
                  invFun := fun _ ↦ v₀
                  left_inv := fun v ↦ (hsub₁ v).symm
                  right_inv := fun w ↦ (hsub₂ w).symm }
              map_rel_iff' := fun {a b} ↦ ?_ }⟩
    rw [hsub₁ a, hsub₁ b]
    exact ⟨fun h ↦ False.elim (H.loopless.irrefl w₀ h),
      fun h ↦ False.elim (G.loopless.irrefl v₀ h)⟩
  · obtain ⟨e₀, he₀⟩ := hG_ne
    have hH_ne : H.edgeSet.Nonempty := ⟨(φL ⟨e₀, he₀⟩).1, (φL ⟨e₀, he₀⟩).2⟩
    have hG_no := nonempty_neighborSet_of_connected_nonempty_edgeSet hG ⟨e₀, he₀⟩
    have hH_no := nonempty_neighborSet_of_connected_nonempty_edgeSet hH hH_ne
    rcases (PaperLib.SimpleGraph.lineGraph_iso_iff hG hH hG_no hH_no).mp ⟨φL⟩ with
      hiso | ⟨⟨eG⟩, ⟨eH⟩⟩ | ⟨⟨eG⟩, ⟨eH⟩⟩
    · exact hiso
    · exfalso
      let ωK3 := EdgeOrientation.ofLinearOrder (completeGraph (Fin 3))
      let ωStar := EdgeOrientation.ofLinearOrder (starGraph (0 : Fin 4))
      have hbad :
          (antisymSignedGraph (completeGraph (Fin 3)) ωK3).IsSwitchingIso
            (antisymSignedGraph (starGraph (0 : Fin 4)) ωStar) :=
        (Iso.isSwitchingIso_antisymSignedGraph eG.symm ωK3 ωG).trans
          (hA.trans (Iso.isSwitchingIso_antisymSignedGraph eH ωH ωStar))
      exact not_isSwitchingIso_antisym_completeGraph_three_starGraph_four ωK3 ωStar hbad
    · exfalso
      let ωK3 := EdgeOrientation.ofLinearOrder (completeGraph (Fin 3))
      let ωStar := EdgeOrientation.ofLinearOrder (starGraph (0 : Fin 4))
      have hbad :
          (antisymSignedGraph (completeGraph (Fin 3)) ωK3).IsSwitchingIso
            (antisymSignedGraph (starGraph (0 : Fin 4)) ωStar) :=
        (Iso.isSwitchingIso_antisymSignedGraph eH.symm ωK3 ωH).trans
          (hA.symm.trans (Iso.isSwitchingIso_antisymSignedGraph eG ωG ωStar))
      exact not_isSwitchingIso_antisym_completeGraph_three_starGraph_four ωK3 ωStar hbad

end GramAndWhitneyRefined

/-! ### 3. Symmetric/Antisymmetric Basis Actions and Theorem 11 (Antisymmetric Subspace Matrix) -/

section AntisymmetricSubspaceAndTheorem11

variable {V : Type*}

/-- Symmetric basis vector $s_e = \delta_{(u,v)} + \delta_{(v,u)}$ on `SymLiftVert G → ℝ`. -/
noncomputable def symBasisVec {G : SimpleGraph V} (ω : EdgeOrientation G) (e : G.edgeSet) :
    SymLiftVert G → ℝ :=
  by
    classical
    exact Pi.single (ω.toSymLiftVert e) 1 +
      Pi.single (liftInvolutionIntrinsic G (ω.toSymLiftVert e)) 1

/-- Antisymmetric basis vector $a_e = \delta_{(u,v)} - \delta_{(v,u)}$ on `SymLiftVert G → ℝ`. -/
noncomputable def antisymBasisVec {G : SimpleGraph V} (ω : EdgeOrientation G) (e : G.edgeSet) :
    SymLiftVert G → ℝ :=
  by
    classical
    exact Pi.single (ω.toSymLiftVert e) 1 -
      Pi.single (liftInvolutionIntrinsic G (ω.toSymLiftVert e)) 1

theorem symBasisVec_apply {G : SimpleGraph V} (ω : EdgeOrientation G) (e : G.edgeSet)
    (p : SymLiftVert G) :
    symBasisVec ω e p =
      (by classical exact if p = ω.toSymLiftVert e then (1 : ℝ) else 0) +
        (by
          classical
          exact if p = liftInvolutionIntrinsic G (ω.toSymLiftVert e) then 1 else 0) := by
  classical
  simp [symBasisVec, Pi.single_apply]

theorem antisymBasisVec_apply {G : SimpleGraph V} (ω : EdgeOrientation G) (e : G.edgeSet)
    (p : SymLiftVert G) :
    antisymBasisVec ω e p =
      (by classical exact if p = ω.toSymLiftVert e then (1 : ℝ) else 0) -
        (by
          classical
          exact if p = liftInvolutionIntrinsic G (ω.toSymLiftVert e) then 1 else 0) := by
  classical
  simp [antisymBasisVec, Pi.single_apply]

theorem symBasisVec_involution {G : SimpleGraph V} (ω : EdgeOrientation G) (e : G.edgeSet)
    (p : SymLiftVert G) :
    symBasisVec ω e (liftInvolutionIntrinsic G p) = symBasisVec ω e p := by
  classical
  have h1 : (liftInvolutionIntrinsic G p = ω.toSymLiftVert e) ↔
      (p = liftInvolutionIntrinsic G (ω.toSymLiftVert e)) :=
    ⟨fun h ↦ by rw [← h, liftInvolutionIntrinsic_apply_apply],
     fun h ↦ by rw [h, liftInvolutionIntrinsic_apply_apply]⟩
  have h2 : (liftInvolutionIntrinsic G p = liftInvolutionIntrinsic G (ω.toSymLiftVert e)) ↔
      (p = ω.toSymLiftVert e) :=
    (liftInvolutionIntrinsic G).injective.eq_iff
  rw [symBasisVec_apply, symBasisVec_apply, if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  ring

theorem antisymBasisVec_involution {G : SimpleGraph V} (ω : EdgeOrientation G) (e : G.edgeSet)
    (p : SymLiftVert G) :
    antisymBasisVec ω e (liftInvolutionIntrinsic G p) = -antisymBasisVec ω e p := by
  classical
  have h1 : (liftInvolutionIntrinsic G p = ω.toSymLiftVert e) ↔
      (p = liftInvolutionIntrinsic G (ω.toSymLiftVert e)) :=
    ⟨fun h ↦ by rw [← h, liftInvolutionIntrinsic_apply_apply],
     fun h ↦ by rw [h, liftInvolutionIntrinsic_apply_apply]⟩
  have h2 : (liftInvolutionIntrinsic G p = liftInvolutionIntrinsic G (ω.toSymLiftVert e)) ↔
      (p = ω.toSymLiftVert e) :=
    (liftInvolutionIntrinsic G).injective.eq_iff
  rw [antisymBasisVec_apply, antisymBasisVec_apply, if_congr h1 rfl rfl, if_congr h2 rfl rfl]
  ring

private lemma adj_liftInvolutionIntrinsic_left {G : SimpleGraph V} (a q : SymLiftVert G) :
    (symmetricLiftIntrinsic G).Adj (liftInvolutionIntrinsic G a) q ↔
      (symmetricLiftIntrinsic G).Adj a ((liftInvolutionIntrinsic G).toEquiv q) := by
  change (symmetricLiftIntrinsic G).Adj (liftInvolutionIntrinsic G a) q ↔
    (symmetricLiftIntrinsic G).Adj a (liftInvolutionIntrinsic G q)
  rw [← (liftInvolutionIntrinsic G).map_adj_iff, liftInvolutionIntrinsic_apply_apply]

private lemma adj_toSymLiftVert_iff {G : SimpleGraph V} (ω : EdgeOrientation G)
    (f e : G.edgeSet) :
    ((symmetricLiftIntrinsic G).Adj (ω.toSymLiftVert f) (ω.toSymLiftVert e) ↔
      f ≠ e ∧ (ω.tail f = ω.tail e ∨ ω.head f = ω.head e)) ∧
    ((symmetricLiftIntrinsic G).Adj (ω.toSymLiftVert f)
        (liftInvolutionIntrinsic G (ω.toSymLiftVert e)) ↔
      f ≠ e ∧ (ω.tail f = ω.head e ∨ ω.head f = ω.tail e)) := by
  refine ⟨?_, ?_⟩
  · rw [symmetricLiftIntrinsic_adj_iff, ne_eq, ω.toSymLiftVert_injective.eq_iff]
    rfl
  · rw [symmetricLiftIntrinsic_adj_iff]
    constructor
    · rintro ⟨_, hcross⟩
      refine ⟨?_, hcross⟩
      rintro rfl
      rcases hcross with h | h
      · exact ω.tail_ne_head f h
      · exact ω.tail_ne_head f h.symm
    · rintro ⟨hfe, hcross⟩
      refine ⟨?_, hcross⟩
      intro heq
      apply hfe
      apply Subtype.ext
      rw [← ω.mk_tail_head f, ← ω.mk_tail_head e]
      have h1 : ω.tail f = ω.head e := congrArg (fun q : SymLiftVert G ↦ q.1.1) heq
      have h2 : ω.head f = ω.tail e := congrArg (fun q : SymLiftVert G ↦ q.1.2) heq
      rw [h1, h2]
      exact Sym2.eq_swap

/-- Action of `(symmetricLiftIntrinsic G).adjMatrix ℝ` on `symBasisVec ω e`. -/
theorem adjMatrix_symmetricLiftIntrinsic_mulVec_symBasisVec [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableRel G.lineGraph.Adj]
    (ω : EdgeOrientation G) (e : G.edgeSet) :
    (symmetricLiftIntrinsic G).adjMatrix ℝ *ᵥ symBasisVec ω e =
      ∑ f : G.edgeSet, (G.lineGraph.adjMatrix ℝ f e) • symBasisVec ω f := by
  classical
  have hval_pos : ∀ f : G.edgeSet,
      ((symmetricLiftIntrinsic G).adjMatrix ℝ *ᵥ symBasisVec ω e) (ω.toSymLiftVert f) =
        G.lineGraph.adjMatrix ℝ f e := by
    intro f
    have hmul :
        ((symmetricLiftIntrinsic G).adjMatrix ℝ *ᵥ symBasisVec ω e) (ω.toSymLiftVert f) =
        (if (symmetricLiftIntrinsic G).Adj (ω.toSymLiftVert f) (ω.toSymLiftVert e) then (1 : ℝ)
          else 0) +
        (if (symmetricLiftIntrinsic G).Adj (ω.toSymLiftVert f)
            (liftInvolutionIntrinsic G (ω.toSymLiftVert e)) then 1 else 0) := by
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
      have hne_inv : ω.toSymLiftVert e ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert e) :=
        (liftInvolutionIntrinsic_ne_self G _).symm
      rw [← Finset.sum_subset (s₁ := {ω.toSymLiftVert e,
          liftInvolutionIntrinsic G (ω.toSymLiftVert e)}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne_inv, symBasisVec_apply, symBasisVec_apply]
        simp [hne_inv, hne_inv.symm]
      · intro q _ hq
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        rw [symBasisVec_apply]
        simp [hq.1, hq.2]
    rw [hmul, if_congr (adj_toSymLiftVert_iff ω f e).1 rfl rfl,
      if_congr (adj_toSymLiftVert_iff ω f e).2 rfl rfl, SimpleGraph.adjMatrix_apply,
      if_congr (lineGraph_adj_iff_overlap ω f e) rfl rfl]
    by_cases hfe : f = e
    · simp [hfe]
    · have hdisj := sameEnd_and_crossed_disjoint ω (e := f) (f := e)
      by_cases hs : ω.tail f = ω.tail e ∨ ω.head f = ω.head e <;>
        by_cases hc : ω.tail f = ω.head e ∨ ω.head f = ω.tail e
      · exact False.elim (hdisj ⟨hs, hc⟩)
      · simp [hfe, hs, hc]
      · simp [hfe, hs, hc]
      · simp [hfe, hs, hc]
  ext p
  have hrhs_at : ∀ q : SymLiftVert G,
      (∑ f : G.edgeSet, (G.lineGraph.adjMatrix ℝ f e) • symBasisVec ω f) q =
        G.lineGraph.adjMatrix ℝ ⟨s(q.1.1, q.1.2), q.2⟩ e := by
    intro q
    obtain ⟨fq, hfq_eq, hq_or⟩ := ω.exists_edge_eq_or_eq_involution q
    rw [hfq_eq, Finset.sum_apply, Finset.sum_eq_single fq]
    · simp only [Pi.smul_apply, smul_eq_mul, symBasisVec_apply]
      rcases hq_or with hq1 | hq2
      · have hne2 : q ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert fq) := by
          rw [hq1]; exact (liftInvolutionIntrinsic_ne_self G _).symm
        rw [ite_eq_left hq1, ite_eq_right hne2]
        ring
      · have hne1 : q ≠ ω.toSymLiftVert fq := by
          rw [hq2]; exact liftInvolutionIntrinsic_ne_self G _
        rw [ite_eq_right hne1, ite_eq_left hq2]
        ring
    · intro f _ hne_f
      simp only [Pi.smul_apply, smul_eq_mul, symBasisVec_apply]
      have h1 : q ≠ ω.toSymLiftVert f := by
        rintro rfl
        exact hne_f ((Subtype.ext (ω.mk_eq f)).symm.trans hfq_eq)
      have h2 : q ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert f) := by
        rintro rfl
        exact hne_f ((Subtype.ext (Sym2.eq_swap.trans (ω.mk_eq f))).symm.trans hfq_eq)
      rw [ite_eq_right h1, ite_eq_right h2]
      ring
    · intro habs
      exact False.elim (habs (Finset.mem_univ fq))
  rw [hrhs_at p]
  obtain ⟨f₀, hf₀_eq, hp1 | hp2⟩ := ω.exists_edge_eq_or_eq_involution p
  · rw [hf₀_eq, hp1, hval_pos f₀]
  · have hinv_comm :
        ((symmetricLiftIntrinsic G).adjMatrix ℝ *ᵥ symBasisVec ω e)
          (liftInvolutionIntrinsic G (ω.toSymLiftVert f₀)) =
        ((symmetricLiftIntrinsic G).adjMatrix ℝ *ᵥ symBasisVec ω e) (ω.toSymLiftVert f₀) := by
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
      refine Finset.sum_equiv (liftInvolutionIntrinsic G).toEquiv (fun _ ↦ by simp) fun q _ ↦ ?_
      rw [if_congr (adj_liftInvolutionIntrinsic_left (ω.toSymLiftVert f₀) q) rfl rfl]
      have hsym_q : symBasisVec ω e ((liftInvolutionIntrinsic G).toEquiv q) =
          symBasisVec ω e q :=
        symBasisVec_involution ω e q
      rw [hsym_q]
    rw [hf₀_eq, hp2, hinv_comm, hval_pos f₀]

/-- Action of `(symmetricLiftIntrinsic G).adjMatrix ℝ` on `antisymBasisVec ω e`. -/
theorem adjMatrix_symmetricLiftIntrinsic_mulVec_antisymBasisVec [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet]
    (ω : EdgeOrientation G) (e : G.edgeSet) :
    (symmetricLiftIntrinsic G).adjMatrix ℝ *ᵥ antisymBasisVec ω e =
      ∑ f : G.edgeSet, ((antisymSignedGraph G ω).adjMatrix ℝ f e) • antisymBasisVec ω f := by
  classical
  have hval_pos : ∀ f : G.edgeSet,
      ((symmetricLiftIntrinsic G).adjMatrix ℝ *ᵥ antisymBasisVec ω e) (ω.toSymLiftVert f) =
        (antisymSignedGraph G ω).adjMatrix ℝ f e := by
    intro f
    have hmul :
        ((symmetricLiftIntrinsic G).adjMatrix ℝ *ᵥ antisymBasisVec ω e) (ω.toSymLiftVert f) =
        (if (symmetricLiftIntrinsic G).Adj (ω.toSymLiftVert f) (ω.toSymLiftVert e) then (1 : ℝ)
          else 0) -
        (if (symmetricLiftIntrinsic G).Adj (ω.toSymLiftVert f)
            (liftInvolutionIntrinsic G (ω.toSymLiftVert e)) then 1 else 0) := by
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
      have hne_inv : ω.toSymLiftVert e ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert e) :=
        (liftInvolutionIntrinsic_ne_self G _).symm
      rw [← Finset.sum_subset (s₁ := {ω.toSymLiftVert e,
          liftInvolutionIntrinsic G (ω.toSymLiftVert e)}) (Finset.subset_univ _)]
      · rw [Finset.sum_pair hne_inv, antisymBasisVec_apply, antisymBasisVec_apply]
        simp [hne_inv, hne_inv.symm]
        ring
      · intro q _ hq
        rw [Finset.mem_insert, Finset.mem_singleton, not_or] at hq
        rw [antisymBasisVec_apply]
        simp [hq.1, hq.2]
    rw [hmul, if_congr (adj_toSymLiftVert_iff ω f e).1 rfl rfl,
      if_congr (adj_toSymLiftVert_iff ω f e).2 rfl rfl,
      adjMatrix_antisymSignedGraph_apply]
    by_cases hfe : f = e
    · simp [hfe]
    · have hdisj := sameEnd_and_crossed_disjoint ω (e := f) (f := e)
      by_cases hs : ω.tail f = ω.tail e ∨ ω.head f = ω.head e <;>
        by_cases hc : ω.tail f = ω.head e ∨ ω.head f = ω.tail e
      · exact False.elim (hdisj ⟨hs, hc⟩)
      · simp [hfe, hs, hc]
      · simp [hfe, hs, hc]
      · simp [hfe, hs, hc]
  ext p
  have hrhs_at : ∀ q : SymLiftVert G,
      (∑ f : G.edgeSet, ((antisymSignedGraph G ω).adjMatrix ℝ f e) • antisymBasisVec ω f) q =
        if q = ω.toSymLiftVert ⟨s(q.1.1, q.1.2), q.2⟩ then
          (antisymSignedGraph G ω).adjMatrix ℝ ⟨s(q.1.1, q.1.2), q.2⟩ e
        else
          -(antisymSignedGraph G ω).adjMatrix ℝ ⟨s(q.1.1, q.1.2), q.2⟩ e := by
    intro q
    obtain ⟨fq, hfq_eq, hq_or⟩ := ω.exists_edge_eq_or_eq_involution q
    rw [hfq_eq, Finset.sum_apply, Finset.sum_eq_single fq]
    · simp only [Pi.smul_apply, smul_eq_mul, antisymBasisVec_apply]
      rcases hq_or with hq1 | hq2
      · have hne2 : q ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert fq) := by
          rw [hq1]; exact (liftInvolutionIntrinsic_ne_self G _).symm
        rw [ite_eq_left hq1, ite_eq_right hne2, ite_eq_left hq1]
        ring
      · have hne1 : q ≠ ω.toSymLiftVert fq := by
          rw [hq2]; exact liftInvolutionIntrinsic_ne_self G _
        rw [ite_eq_right hne1, ite_eq_left hq2, ite_eq_right hne1]
        ring
    · intro f _ hne_f
      simp only [Pi.smul_apply, smul_eq_mul, antisymBasisVec_apply]
      have h1 : q ≠ ω.toSymLiftVert f := by
        rintro rfl
        exact hne_f ((Subtype.ext (ω.mk_eq f)).symm.trans hfq_eq)
      have h2 : q ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert f) := by
        rintro rfl
        exact hne_f ((Subtype.ext (Sym2.eq_swap.trans (ω.mk_eq f))).symm.trans hfq_eq)
      rw [ite_eq_right h1, ite_eq_right h2]
      ring
    · intro habs
      exact False.elim (habs (Finset.mem_univ fq))
  rw [hrhs_at p]
  obtain ⟨f₀, hf₀_eq, hp1 | hp2⟩ := ω.exists_edge_eq_or_eq_involution p
  · rw [hf₀_eq, ite_eq_left hp1, hp1, hval_pos f₀]
  · have hne1 : p ≠ ω.toSymLiftVert f₀ := by
      rw [hp2]; exact liftInvolutionIntrinsic_ne_self G _
    have hinv_anticomm :
        ((symmetricLiftIntrinsic G).adjMatrix ℝ *ᵥ antisymBasisVec ω e)
          (liftInvolutionIntrinsic G (ω.toSymLiftVert f₀)) =
        -((symmetricLiftIntrinsic G).adjMatrix ℝ *ᵥ antisymBasisVec ω e) (ω.toSymLiftVert f₀) := by
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_equiv (liftInvolutionIntrinsic G).toEquiv (fun _ ↦ by simp) fun q _ ↦ ?_
      rw [if_congr (adj_liftInvolutionIntrinsic_left (ω.toSymLiftVert f₀) q) rfl rfl]
      have hanti_q : antisymBasisVec ω e ((liftInvolutionIntrinsic G).toEquiv q) =
          -antisymBasisVec ω e q :=
        antisymBasisVec_involution ω e q
      rw [hanti_q]
      ring
    rw [hf₀_eq, ite_eq_right hne1, hp2, hinv_anticomm, hval_pos f₀]

/-- The antisymmetric subspace
$\mathcal{A} = \{f : V(\mathrm{HL}'_2(G)) \to \mathbb{R} \mid f(\iota(p)) = -f(p)\}$. -/
def antisymSubspace (G : SimpleGraph V) : Submodule ℝ (SymLiftVert G → ℝ) where
  carrier := {f | ∀ p : SymLiftVert G, f (liftInvolutionIntrinsic G p) = -f p}
  add_mem' {f g} hf hg p := by simp [hf p, hg p]; ring
  zero_mem' _ := by simp
  smul_mem' c {f} hf p := by simp [hf p]

@[simp]
theorem mem_antisymSubspace_iff (G : SimpleGraph V) (f : SymLiftVert G → ℝ) :
    f ∈ antisymSubspace G ↔ ∀ p : SymLiftVert G, f (liftInvolutionIntrinsic G p) = -f p :=
  Iff.rfl

/-- Oriented-edge basis `{antisymBasisVec ω e}_{e ∈ E(G)}` of `antisymSubspace G`. -/
noncomputable def antisymSubspaceBasis (G : SimpleGraph V)
    [Fintype G.edgeSet] (ω : EdgeOrientation G) :
    Module.Basis G.edgeSet ℝ (antisymSubspace G) :=
  Module.Basis.ofEquivFun
    { toFun := fun f e ↦ f.1 (ω.toSymLiftVert e)
      invFun := fun c ↦
        ⟨∑ e : G.edgeSet, c e • antisymBasisVec ω e, fun p ↦ by
          simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, antisymBasisVec_involution,
            mul_neg, Finset.sum_neg_distrib]⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl
      left_inv := fun ⟨f, hf⟩ ↦ by
        ext p
        obtain ⟨e₀, he₀_eq, hp_or⟩ := ω.exists_edge_eq_or_eq_involution p
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single e₀]
        · rw [antisymBasisVec_apply]
          rcases hp_or with hp1 | hp2
          · have hne2 : p ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert e₀) := by
              rw [hp1]; exact (liftInvolutionIntrinsic_ne_self G _).symm
            rw [ite_eq_left hp1, ite_eq_right hne2, ← hp1]
            ring
          · have hne1 : p ≠ ω.toSymLiftVert e₀ := by
              rw [hp2]; exact liftInvolutionIntrinsic_ne_self G _
            have hfp : f p = -f (ω.toSymLiftVert e₀) := by
              rw [hp2]; exact hf (ω.toSymLiftVert e₀)
            rw [ite_eq_right hne1, ite_eq_left hp2, hfp]
            ring
        · intro e _ hne
          rw [antisymBasisVec_apply]
          have h1 : p ≠ ω.toSymLiftVert e := by
            rintro rfl
            exact hne ((Subtype.ext (ω.mk_eq e)).symm.trans he₀_eq)
          have h2 : p ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert e) := by
            rintro rfl
            exact hne ((Subtype.ext (Sym2.eq_swap.trans (ω.mk_eq e))).symm.trans he₀_eq)
          rw [ite_eq_right h1, ite_eq_right h2]
          ring
        · intro habs
          exact False.elim (habs (Finset.mem_univ e₀))
      right_inv := fun c ↦ by
        ext e
        simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
        rw [Finset.sum_eq_single e]
        · rw [antisymBasisVec_apply]
          have hne : ω.toSymLiftVert e ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert e) :=
            (liftInvolutionIntrinsic_ne_self G _).symm
          simp [hne]
        · intro f _ hfe
          rw [antisymBasisVec_apply]
          have h1 : ω.toSymLiftVert e ≠ ω.toSymLiftVert f :=
            ω.toSymLiftVert_injective.ne hfe.symm
          have h2 : ω.toSymLiftVert e ≠ liftInvolutionIntrinsic G (ω.toSymLiftVert f) := by
            intro heq
            apply hfe
            apply Subtype.ext
            rw [← ω.mk_tail_head f, ← Sym2.eq_swap]
            have ht : ω.tail e = ω.head f := congrArg (fun q : SymLiftVert G ↦ q.1.1) heq
            have hh : ω.head e = ω.tail f := congrArg (fun q : SymLiftVert G ↦ q.1.2) heq
            rw [← ht, ← hh, ω.mk_tail_head e]
          simp [h1, h2]
        · intro habs
          exact False.elim (habs (Finset.mem_univ e)) }

@[simp]
theorem antisymSubspaceBasis_coe_apply (G : SimpleGraph V)
    [Fintype G.edgeSet] (ω : EdgeOrientation G) (e : G.edgeSet) :
    (antisymSubspaceBasis G ω e : SymLiftVert G → ℝ) = antisymBasisVec ω e := by
  classical
  ext p
  simp [antisymSubspaceBasis, Module.Basis.ofEquivFun]

/-- Adjacency operator of `symmetricLiftIntrinsic G` restricted to `antisymSubspace G`. -/
noncomputable def antisymAdjEndo [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : Module.End ℝ (antisymSubspace G) where
  toFun f :=
    ⟨(symmetricLiftIntrinsic G).adjMatrix ℝ *ᵥ f.1, fun p ↦ by
      simp only [Matrix.mulVec, dotProduct, SimpleGraph.adjMatrix_apply]
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_equiv (liftInvolutionIntrinsic G).toEquiv (fun _ ↦ by simp) fun q _ ↦ ?_
      rw [if_congr (adj_liftInvolutionIntrinsic_left p q) rfl rfl]
      have hfq : f.1 ((liftInvolutionIntrinsic G).toEquiv q) = -f.1 q := f.2 q
      rw [hfq]
      ring⟩
  map_add' f g := Subtype.ext (Matrix.mulVec_add _ f.1 g.1)
  map_smul' c f := Subtype.ext (Matrix.mulVec_smul _ c f.1)

@[simp]
theorem antisymAdjEndo_coe_apply [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (f : antisymSubspace G) :
    ((antisymAdjEndo G f : antisymSubspace G) : SymLiftVert G → ℝ) =
      (symmetricLiftIntrinsic G).adjMatrix ℝ *ᵥ f.1 :=
  rfl

/-- **Theorem 11 (`Theorem 11`, `perfect_anew__18_.tex:L951-L956`, Rule-Based Matrix for the
Antisymmetric Subspace)**:
For a finite simple graph `G` with a fixed linear order on `V`, the rule-based signed overlap
matrix `(antisymSignedGraph G (EdgeOrientation.ofLinearOrder G)).adjMatrix ℝ` is the exact matrix
representation of the adjacency operator `antisymAdjEndo G` of `HL'₂(G)` restricted to
`antisymSubspace G` in the oriented-edge basis `antisymSubspaceBasis`. -/
theorem toMatrix_antisymAdjEndo_eq_adjMatrix [LinearOrder V] [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] [Fintype G.edgeSet] [DecidableEq G.edgeSet] :
    LinearMap.toMatrix
        (antisymSubspaceBasis G (EdgeOrientation.ofLinearOrder G))
        (antisymSubspaceBasis G (EdgeOrientation.ofLinearOrder G))
        (antisymAdjEndo G) =
      (antisymSignedGraph G (EdgeOrientation.ofLinearOrder G)).adjMatrix ℝ := by
  let ω := EdgeOrientation.ofLinearOrder G
  let b := antisymSubspaceBasis G ω
  ext f e
  change LinearMap.toMatrix b b (antisymAdjEndo G) f e = (antisymSignedGraph G ω).adjMatrix ℝ f e
  rw [LinearMap.toMatrix_apply]
  have hact : antisymAdjEndo G (b e) =
      ∑ g : G.edgeSet, ((antisymSignedGraph G ω).adjMatrix ℝ g e) • b g := by
    apply Subtype.ext
    rw [antisymAdjEndo_coe_apply, Submodule.coe_sum]
    simp only [b, antisymSubspaceBasis_coe_apply, SetLike.val_smul]
    exact adjMatrix_symmetricLiftIntrinsic_mulVec_antisymBasisVec G ω e
  have hsum_apply : ∀ (S : Finset G.edgeSet) (F : G.edgeSet → (G.edgeSet →₀ ℝ)),
      (∑ g ∈ S, F g) f = ∑ g ∈ S, F g f :=
    fun S F ↦ Finset.cons_induction (by simp) (fun _ _ ha _ ↦ by simp [ha]) S
  rw [hact, map_sum, hsum_apply, Finset.sum_eq_single f]
  · simp [b.repr_self]
  · intro g _ hgf
    simp [b.repr_self, hgf]
  · intro habs
    exact False.elim (habs (Finset.mem_univ f))

end AntisymmetricSubspaceAndTheorem11

end Papers.arxiv_2507_23231
