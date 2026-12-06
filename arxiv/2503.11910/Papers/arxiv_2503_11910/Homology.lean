module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eduard Tulchinskii, Daria Voronkova, Ilya
   Trofimov, Evgeny Burnaev, Serguei Barannikov, "RTD-Lite: Scalable Topological Analysis for
   Comparing Weighted Graphs in Learning Tasks", arXiv:2503.11910 (v1),
   https://arxiv.org/abs/2503.11910v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.LinearAlgebra.Finsupp.Defs
public import Papers.arxiv_2503_11910.Barcode

import Mathlib.LinearAlgebra.Dimension.Finrank
import TauCeti.Combinatorics.SimpleGraph.Connectivity.Connected
import TauCeti.Combinatorics.SimpleGraph.Finite

/-!
# Zeroth Homology Exact Sequence and Multi-Scale Kernel Dimension Formula

Formalizes Section 4, Appendix A, and Appendix H
of Tulchinskii et al. (arXiv:2503.11910v1):

- The zeroth homology vector space $H_0(G; k) = k^{\# G}$ (`zerothHomology`) of a simple graph $G$
  over an arbitrary field $k$, modeled as `G.ConnectedComponent →₀ k`, with `Module.finrank k`
  equal to `Nat.card G.ConnectedComponent` on finite vertex sets.
- The inclusion-induced linear map $r_{0, \alpha} : H_0(A^{\le \alpha}; k) \to
  H_0(C^{\le \alpha}; k)$ (`r0`), its surjectivity, and the kernel spanning characterization by
  differences of connected components of $A^{\le \alpha}$ merging in $C^{\le \alpha}$.
- The short exact sequence **Equation (1)**:
  $$0 \longrightarrow \ker(r_{0, \alpha}) \xrightarrow{\iota} H_0(A^{\le \alpha}; k)
  \xrightarrow{r_{0, \alpha}} H_0(C^{\le \alpha}; k) \longrightarrow 0,$$
  expressed both via `Function.Exact` and as a `CategoryTheory.ShortComplex.ShortExact` in
  `ModuleCat k`.
- **Rank–nullity identity**:
  $\dim_k \ker(r_{0, \alpha}) = \dim_k H_0(A^{\le \alpha}; k) - \dim_k H_0(C^{\le \alpha}; k)$.
- **MST sublevel connectivity invariance**: for any MST `T` of a connected weighted graph `G`,
  the sublevel graph `sublevelGraph G α` has the exact same connected components as the MST
  sub-forest of edges of `T` with weight `≤ α`, so
  `Nat.card (sublevelGraph G α).ConnectedComponent = |V| - #{e ∈ T | w_e ≤ α}`.
- **Appendix H, Lemma H.1 (repaired endpoint convention)**: for every real threshold $\alpha$,
  $$\dim_k \ker(r_{0, \alpha}) = \#\{e \in T_C \mid c_e \le \alpha < a_{t(e)}\},$$
  equivalently the number of half-open intervals $[c_e, a_{t(e)})$ in `rtdLiteIntervals` containing
  $\alpha$.

## Main declarations

- `Papers.arxiv_2503_11910.zerothHomology`, `Papers.arxiv_2503_11910.finrank_zerothHomology`.
- `Papers.arxiv_2503_11910.r0`, `Papers.arxiv_2503_11910.r0_surjective`,
  `Papers.arxiv_2503_11910.ker_r0_eq_span_diffs`.
- `Papers.arxiv_2503_11910.sublevelShortComplex`,
  `Papers.arxiv_2503_11910.sublevelShortComplex_shortExact`,
  `Papers.arxiv_2503_11910.exact_sequence_eq_one` (Equation (1) & Appendix A).
- `Papers.arxiv_2503_11910.finrank_ker_r0_add_finrank_target`,
  `Papers.arxiv_2503_11910.finrank_ker_r0_eq_sub` (Appendix H Equations (2)–(3)).
- `Papers.arxiv_2503_11910.mstSublevel_reachable_iff`,
  `Papers.arxiv_2503_11910.card_connectedComponent_sublevelGraph_eq`.
- `Papers.arxiv_2503_11910.finrank_ker_r0_eq_card_halfOpen`,
  `Papers.arxiv_2503_11910.finrank_ker_r0_eq_count_rtdLiteIntervals` (Appendix H, Lemma H.1).

## Source correspondence

- `main.tex` (arXiv:2503.11910v1):
  - Section 4, Eq. (1), and Appendix A:
    `zerothHomology`, `r0`, `ker_r0_eq_span_diffs`, `sublevelShortComplex`,
    `sublevelShortComplex_shortExact`, `exact_sequence_eq_one`.
  - Appendix H, Eqs., and Lemma H.1:
    `finrank_ker_r0_add_finrank_target`, `finrank_ker_r0_eq_sub`,
    `finrank_ker_r0_eq_card_halfOpen`, `finrank_ker_r0_eq_count_rtdLiteIntervals`.

## Formalization Notes

In `arXiv:2503.11910v1`, the intervals of RTD-Lite barcode are written closed `[c_e, a_{t(e)}]` in
Section 3 and open `(c_e, a_{t(e)})` in Appendix H (lines 962, 964). Neither closed nor open
intervals satisfy Lemma H.1 at the endpoints `α = c_e` or `α = a_{t(e)}`; the exact identity holds
universally for half-open intervals `[c_e, a_{t(e)})`. Compiling counterexamples for both closed and
open conventions are provided in `Papers.arxiv_2503_11910.Witnesses` and documented in
`README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2503_11910

open SimpleGraph PaperLib.SimpleGraph Finset CategoryTheory

/-! ### Zeroth Homology `H_0(G; k)` and Sublevel Short Exact Sequence -/

section ZerothHomology

variable {V : Type*} (k : Type*) [Field k]

/-- The zeroth homology vector space $H_0(G; k) = k^{\# G}$ of a simple graph $G$ over a field $k$,
represented as finitely supported functions `G.ConnectedComponent →₀ k`. -/
abbrev zerothHomology (G : SimpleGraph V) : Type _ :=
  G.ConnectedComponent →₀ k

/-- The $k$-dimension of `zerothHomology k G` equals the number of connected components of `G`
on any finite vertex set. -/
theorem finrank_zerothHomology [Finite V] (G : SimpleGraph V) :
    Module.finrank k (zerothHomology k G) = Nat.card G.ConnectedComponent := by
  have _ : Fintype G.ConnectedComponent := Fintype.ofFinite _
  rw [Module.finrank_finsupp_self, Nat.card_eq_fintype_card]

/-- The linear map $H_0(G_1; k) \to H_0(G_2; k)$ induced by a subgraph inclusion $G_1 \le G_2$,
sending each connected component of $G_1$ to its image connected component in $G_2$. -/
noncomputable def homologyZeroMap {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    zerothHomology k G₁ →ₗ[k] zerothHomology k G₂ :=
  Finsupp.lmapDomain k k (ConnectedComponent.map (Hom.ofLE h))

/-- Action of `homologyZeroMap` on a basis vector `Finsupp.single c a`. -/
@[simp]
theorem homologyZeroMap_single {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂)
    (c : G₁.ConnectedComponent) (a : k) :
    homologyZeroMap k h (Finsupp.single c a) =
      Finsupp.single (c.map (Hom.ofLE h)) a := by
  simp [homologyZeroMap, Finsupp.lmapDomain_apply, Finsupp.mapDomain_single]

/-- The component map `ConnectedComponent.map (Hom.ofLE h)` is surjective for every subgraph
inclusion `G₁ ≤ G₂` on the same vertex set `V`. -/
theorem connectedComponent_map_ofLE_surjective {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    Function.Surjective (ConnectedComponent.map (Hom.ofLE h)) := by
  intro d
  induction d using ConnectedComponent.ind with
  | h v =>
    refine ⟨G₁.connectedComponentMk v, ?_⟩
    rw [ConnectedComponent.map_mk]
    rfl

/-- `homologyZeroMap` is surjective for every subgraph inclusion `G₁ ≤ G₂`. -/
theorem homologyZeroMap_surjective {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) :
    Function.Surjective (homologyZeroMap k h) :=
  Finsupp.mapDomain_surjective (connectedComponent_map_ofLE_surjective h)

/-- Inclusion-induced linear map
$r_{0, \alpha} : H_0(A^{\le \alpha}; k) \to H_0(C^{\le \alpha}; k)$ between the zeroth homology
spaces of `sublevelGraph A α` and `sublevelGraph (auxGraph A B) α`. -/
noncomputable def r0 (A B : WeightedGraph V) (α : ℝ) :
    zerothHomology k (sublevelGraph A α) →ₗ[k]
      zerothHomology k (sublevelGraph (auxGraph A B) α) :=
  homologyZeroMap k (sublevelGraph_left_le_auxGraph A B α)

/-- `r0 k A B α` is surjective (epimorphism) for every threshold `α`. -/
theorem r0_surjective (A B : WeightedGraph V) (α : ℝ) :
    Function.Surjective (r0 k A B α) :=
  homologyZeroMap_surjective k (sublevelGraph_left_le_auxGraph A B α)

/-- Kernel spanning characterization for `r0`: $\ker(r_{0, \alpha})$ is linearly spanned over `k`
by differences `Finsupp.single c₁ 1 - Finsupp.single c₂ 1` of pairs of connected components
`c₁, c₂` of $A^{\le \alpha}$ that map to the same connected component in $C^{\le \alpha}$. -/
theorem ker_r0_eq_span_diffs (A B : WeightedGraph V) (α : ℝ) :
    LinearMap.ker (r0 k A B α) =
      Submodule.span k
        {x : zerothHomology k (sublevelGraph A α) |
          ∃ c₁ c₂ : (sublevelGraph A α).ConnectedComponent,
            c₁.map (Hom.ofLE (sublevelGraph_left_le_auxGraph A B α)) =
              c₂.map (Hom.ofLE (sublevelGraph_left_le_auxGraph A B α)) ∧
            x = Finsupp.single c₁ (1 : k) - Finsupp.single c₂ (1 : k)} := by
  classical
  set f : (sublevelGraph A α).ConnectedComponent →
      (sublevelGraph (auxGraph A B) α).ConnectedComponent :=
    ConnectedComponent.map (Hom.ofLE (sublevelGraph_left_le_auxGraph A B α))
  apply le_antisymm
  · intro x hx
    rw [LinearMap.mem_ker] at hx
    have hsurj : Function.Surjective f := connectedComponent_map_ofLE_surjective _
    let sec : (sublevelGraph (auxGraph A B) α).ConnectedComponent →
        (sublevelGraph A α).ConnectedComponent :=
      fun d ↦ (hsurj d).choose
    have hsec : ∀ d, f (sec d) = d := fun d ↦ (hsurj d).choose_spec
    have hdecomp : x = ∑ c ∈ x.support,
        x c • (Finsupp.single c (1 : k) - Finsupp.single (sec (f c)) (1 : k)) := by
      simp only [smul_sub, Finsupp.smul_single, smul_eq_mul, mul_one, Finset.sum_sub_distrib]
      have h1 : ∑ c ∈ x.support, Finsupp.single c (x c) = x := Finsupp.sum_single x
      have h2 : ∑ c ∈ x.support, Finsupp.single (sec (f c)) (x c) = 0 := by
        have hfx : Finsupp.mapDomain f x = 0 := hx
        have hmap : Finsupp.mapDomain (sec ∘ f) x =
            ∑ c ∈ x.support, Finsupp.single (sec (f c)) (x c) := by
          rw [Finsupp.mapDomain, Finsupp.sum]
          rfl
        rw [← hmap, Finsupp.mapDomain_comp, hfx, Finsupp.mapDomain_zero]
      rw [h1, h2, sub_zero]
    rw [hdecomp]
    refine Submodule.sum_mem _ fun c _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact ⟨c, sec (f c), (hsec (f c)).symm, rfl⟩
  · rw [Submodule.span_le]
    rintro x ⟨c₁, c₂, hfc, rfl⟩
    rw [SetLike.mem_coe, LinearMap.mem_ker, map_sub, r0, homologyZeroMap_single,
      homologyZeroMap_single]
    change Finsupp.single (f c₁) (1 : k) - Finsupp.single (f c₂) (1 : k) = 0
    rw [hfc, sub_self]

/-- The short complex in `ModuleCat k` associated with `r0 k A B α`:
$$0 \longrightarrow \ker(r_{0, \alpha}) \xrightarrow{\iota} H_0(A^{\le \alpha}; k)
\xrightarrow{r_{0, \alpha}} H_0(C^{\le \alpha}; k) \longrightarrow 0.$$ -/
noncomputable def sublevelShortComplex (A B : WeightedGraph V) (α : ℝ) :
    ShortComplex (ModuleCat k) :=
  ShortComplex.mk
    (ModuleCat.ofHom (LinearMap.ker (r0 k A B α)).subtype)
    (ModuleCat.ofHom (r0 k A B α))
    (by
      rw [← ModuleCat.ofHom_comp]
      have hcomp : (r0 k A B α).comp (LinearMap.ker (r0 k A B α)).subtype = 0 := by
        ext ⟨x, hx⟩; exact congrFun (congrArg DFunLike.coe hx) _
      rw [hcomp, ModuleCat.ofHom_zero])

/-- The short complex `sublevelShortComplex k A B α` is short exact in `ModuleCat k` for every
field `k`, weighted graphs `A, B`, and threshold `α : ℝ`. -/
theorem sublevelShortComplex_shortExact (A B : WeightedGraph V) (α : ℝ) :
    (sublevelShortComplex k A B α).ShortExact := by
  refine ModuleCat.shortComplex_shortExact _ ?_ ?_ ?_
  · intro (x : zerothHomology k (sublevelGraph A α))
    exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨⟨_, hy⟩, heq⟩ ↦ heq ▸ hy⟩
  · exact Subtype.val_injective
  · exact r0_surjective k A B α

/-- Elementary linear-algebra exactness of
$0 \to \ker(r_{0, \alpha}) \xrightarrow{\iota} H_0(A^{\le \alpha}; k)
\xrightarrow{r_{0, \alpha}} H_0(C^{\le \alpha}; k) \to 0$:
`ι = (ker r0).subtype` is injective, `Function.Exact ι (r0 k A B α)`, and `r0 k A B α` is
surjective. -/
theorem exact_sequence_eq_one (A B : WeightedGraph V) (α : ℝ) :
    Function.Injective (LinearMap.ker (r0 k A B α)).subtype ∧
      Function.Exact (LinearMap.ker (r0 k A B α)).subtype (r0 k A B α) ∧
      Function.Surjective (r0 k A B α) := by
  refine ⟨Subtype.val_injective, ?_, r0_surjective k A B α⟩
  intro x
  simp only [Submodule.coe_subtype]
  exact ⟨fun hx ↦ ⟨⟨x, hx⟩, rfl⟩, fun ⟨⟨_, hy⟩, heq⟩ ↦ heq ▸ hy⟩

/-- Rank–nullity dimension sum for the surjective linear map `r0 k A B α` on a finite vertex set:
$\dim_k \ker(r_{0, \alpha}) + \dim_k H_0(C^{\le \alpha}; k) = \dim_k H_0(A^{\le \alpha}; k)$. -/
theorem finrank_ker_r0_add_finrank_target [Finite V] (A B : WeightedGraph V) (α : ℝ) :
    Module.finrank k (LinearMap.ker (r0 k A B α)) +
        Module.finrank k (zerothHomology k (sublevelGraph (auxGraph A B) α)) =
      Module.finrank k (zerothHomology k (sublevelGraph A α)) := by
  have _ : Fintype (sublevelGraph A α).ConnectedComponent := Fintype.ofFinite _
  have hrange : LinearMap.range (r0 k A B α) = ⊤ :=
    LinearMap.range_eq_top.mpr (r0_surjective k A B α)
  have hrn := LinearMap.finrank_range_add_finrank_ker (r0 k A B α)
  rw [hrange, finrank_top, add_comm] at hrn
  exact hrn

/-- Dimension difference formula for $\ker(r_{0, \alpha})$ on a finite vertex set:
$\dim_k \ker(r_{0, \alpha}) = \dim_k H_0(A^{\le \alpha}; k) - \dim_k H_0(C^{\le \alpha}; k)$. -/
theorem finrank_ker_r0_eq_sub [Finite V] (A B : WeightedGraph V) (α : ℝ) :
    Module.finrank k (LinearMap.ker (r0 k A B α)) =
      Module.finrank k (zerothHomology k (sublevelGraph A α)) -
        Module.finrank k (zerothHomology k (sublevelGraph (auxGraph A B) α)) :=
  Nat.eq_sub_of_add_eq (finrank_ker_r0_add_finrank_target k A B α)

/-- Component-count form of `finrank_ker_r0_eq_sub`:
$\dim_k \ker(r_{0, \alpha}) = \#\pi_0(A^{\le \alpha}) - \#\pi_0(C^{\le \alpha})$. -/
theorem finrank_ker_r0_eq_card_sub [Finite V] (A B : WeightedGraph V) (α : ℝ) :
    Module.finrank k (LinearMap.ker (r0 k A B α)) =
      Nat.card (sublevelGraph A α).ConnectedComponent -
        Nat.card (sublevelGraph (auxGraph A B) α).ConnectedComponent := by
  rw [finrank_ker_r0_eq_sub, finrank_zerothHomology, finrank_zerothHomology]

/-- At every nonpositive threshold `α ≤ 0`, both sublevel graphs are edgeless, so
$\dim_k \ker(r_{0, \alpha}) = 0$. -/
theorem finrank_ker_r0_eq_zero_of_nonpos [Finite V] (A B : WeightedGraph V)
    {α : ℝ} (hα : α ≤ 0) :
    Module.finrank k (LinearMap.ker (r0 k A B α)) = 0 := by
  rw [finrank_ker_r0_eq_card_sub, sublevelGraph_eq_bot_of_nonpos A hα,
    sublevelGraph_eq_bot_of_nonpos (auxGraph A B) hα, Nat.sub_self]

end ZerothHomology

/-! ### MST Sublevel Component Invariance and Barcode Multiplicity Identity -/

section MSTSublevel

variable {V : Type*}

/-- The sub-forest of a finite MST `T` keeping only edges of weight at most `α`. -/
noncomputable def mstSublevelEdges (G : WeightedGraph V) (T : Finset (Sym2 V)) (α : ℝ) :
    Finset (Sym2 V) := by
  classical exact T.filter fun e ↦ edgeWeight G e ≤ α

/-- Membership characterization for `mstSublevelEdges`. -/
@[simp]
theorem mem_mstSublevelEdges {G : WeightedGraph V} {T : Finset (Sym2 V)} {α : ℝ} {e : Sym2 V} :
    e ∈ mstSublevelEdges G T α ↔ e ∈ T ∧ edgeWeight G e ≤ α := by
  classical simp [mstSublevelEdges]

/-- MST sublevel connectivity invariance: for any minimum spanning tree `T` of a finite weighted
graph `G` and any threshold `α : ℝ`, two vertices `u, v : V` are connected in `sublevelGraph G α`
if and only if they are connected in the MST sub-forest `fromEdgeSet (mstSublevelEdges G T α)`. -/
theorem mstSublevel_reachable_iff [Finite V] {G : WeightedGraph V} {T : Finset (Sym2 V)}
    (hT : IsMinSpanningTree G T) (α : ℝ) (u v : V) :
    (fromEdgeSet (mstSublevelEdges G T α : Set (Sym2 V))).Reachable u v ↔
      (sublevelGraph G α).Reachable u v := by
  constructor
  · intro h
    refine h.mono ((sublevelGraph G α).fromEdgeSet_le.mpr ?_)
    rintro e ⟨he, _⟩
    obtain ⟨heT, hw⟩ := mem_mstSublevelEdges.mp (Finset.mem_coe.mp he)
    exact (mem_sublevelGraph_edgeSet G α e).mpr ⟨hT.1.1 (Finset.mem_coe.mpr heT), hw⟩
  · rintro ⟨w⟩
    induction w with
    | nil => exact .rfl
    | @cons x y z hxy _ ih =>
      refine Reachable.trans ?_ ih
      obtain ⟨p, hp, -⟩ := hT.1.2.existsUnique_path x y
      refine ⟨p.transfer (fromEdgeSet (mstSublevelEdges G T α : Set (Sym2 V))) fun e he ↦ ?_⟩
      have heT : e ∈ T := Finset.mem_coe.mp
        (edgeSet_fromEdgeSet_of_subset hT.1.1 ▸ p.edges_subset_edgeSet he)
      have hle : edgeWeight G e ≤ edgeWeight G s(x, y) := hT.cycle_property hxy.1 p hp he
      rw [edgeSet_fromEdgeSet]
      refine ⟨Finset.mem_coe.mpr (mem_mstSublevelEdges.mpr ⟨heT, hle.trans hxy.2⟩), ?_⟩
      simpa using G.graph.not_isDiag_of_mem_edgeSet (hT.1.1 (Finset.mem_coe.mpr heT))

/-- For any MST `T` of a finite weighted graph `G` and any threshold `α : ℝ`, the number of
connected components of `sublevelGraph G α` equals
`Nat.card V - (mstSublevelEdges G T α).card`. -/
theorem card_connectedComponent_sublevelGraph_eq [Finite V] {G : WeightedGraph V}
    {T : Finset (Sym2 V)} (hT : IsMinSpanningTree G T) (α : ℝ) :
    Nat.card (sublevelGraph G α).ConnectedComponent =
      Nat.card V - (mstSublevelEdges G T α).card := by
  have hreach :
      (fromEdgeSet (mstSublevelEdges G T α : Set (Sym2 V))).Reachable =
        (sublevelGraph G α).Reachable := by
    ext u v; exact mstSublevel_reachable_iff hT α u v
  have hsub_G : (mstSublevelEdges G T α : Set (Sym2 V)) ⊆ G.graph.edgeSet := fun e he ↦
    hT.1.1 (Finset.mem_coe.mpr (mem_mstSublevelEdges.mp (Finset.mem_coe.mp he)).1)
  have hacyc : (fromEdgeSet (mstSublevelEdges G T α : Set (Sym2 V))).IsAcyclic :=
    hT.1.2.isAcyclic.anti (fromEdgeSet_mono fun e he ↦
      Finset.mem_coe.mpr (mem_mstSublevelEdges.mp (Finset.mem_coe.mp he)).1)
  have hsum := card_add_card_connectedComponent_of_subset_edgeSet hsub_G hacyc
  rw [Nat.card_congr ((fromEdgeSet _).connectedComponentEquivOfReachableEq hreach)] at hsum
  omega

end MSTSublevel

section AppendixHLemma

variable {V : Type*} [Fintype V]

/-- For any sorted MST `T` of `G`, the number of edges of `T` of weight at most `α` equals
`(Finset.univ.filter fun i ↦ edgeWeight G (T i) ≤ α).card`. -/
theorem card_mstSublevelEdges_sorted {G : WeightedGraph V}
    {T : Fin (Fintype.card V - 1) → Sym2 V} (hT : IsSortedMST G T) (α : ℝ) :
    (mstSublevelEdges G (mstEdgeFinset T) α).card =
      (Finset.univ.filter fun i ↦ edgeWeight G (T i) ≤ α).card := by
  classical
  have heq : mstSublevelEdges G (mstEdgeFinset T) α =
      (Finset.univ.filter fun i ↦ edgeWeight G (T i) ≤ α).image T := by
    ext e
    simp only [mem_mstSublevelEdges, mem_mstEdgeFinset, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    exact ⟨fun ⟨⟨i, hi⟩, hw⟩ ↦ ⟨i, hi ▸ hw, hi⟩, fun ⟨i, hw, hi⟩ ↦ ⟨⟨i, hi⟩, hi ▸ hw⟩⟩
  rw [heq, Finset.card_image_of_injective _ hT.injective]

/-- For every field `k`, weighted graphs `A, B` on a finite vertex set `V`, sorted minimum spanning
trees `T_C` of `auxGraph A B` and `T_A` of `A`, and every real threshold `α : ℝ`, the dimension of
$\ker(r_{0, \alpha})$ equals the number of indices `idx` whose half-open RTD-Lite barcode interval
`[(rtdLiteBarcode hT_C hT_A idx).1, (rtdLiteBarcode hT_C hT_A idx).2)` contains `α`:
$$\dim_k \ker(r_{0, \alpha}) = \#\{\mathrm{idx} \mid c_{T_C(\mathrm{idx})} \le \alpha <
  a_{t(T_C(\mathrm{idx}))}\}.$$ -/
theorem finrank_ker_r0_eq_card_halfOpen (k : Type*) [Field k] {A B : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST (auxGraph A B) T_C) (hT_A : IsSortedMST A T_A) (α : ℝ) :
    Module.finrank k (LinearMap.ker (r0 k A B α)) =
      (Finset.univ.filter fun idx ↦
        (rtdLiteBarcode hT_C hT_A idx).1 ≤ α ∧ α < (rtdLiteBarcode hT_C hT_A idx).2).card := by
  classical
  have hker := finrank_ker_r0_eq_card_sub k A B α
  have hcA := card_connectedComponent_sublevelGraph_eq hT_A.isMST α
  have hcC := card_connectedComponent_sublevelGraph_eq hT_C.isMST α
  rw [Nat.card_eq_fintype_card (α := V), card_mstSublevelEdges_sorted hT_A α] at hcA
  rw [Nat.card_eq_fintype_card (α := V), card_mstSublevelEdges_sorted hT_C α] at hcC
  set SC : Finset (Fin (Fintype.card V - 1)) :=
    Finset.univ.filter fun idx ↦ (rtdLiteBarcode hT_C hT_A idx).1 ≤ α
  set SA : Finset (Fin (Fintype.card V - 1)) :=
    Finset.univ.filter fun idx ↦ (rtdLiteBarcode hT_C hT_A idx).2 ≤ α
  have hSA_card : (Finset.univ.filter fun i ↦ edgeWeight A (T_A i) ≤ α).card = SA.card := by
    refine (Finset.card_nbij (closingIdx hT_C hT_A) ?_ ?_ ?_).symm
    · intro idx hidx
      have hmem : (rtdLiteBarcode hT_C hT_A idx).2 ≤ α :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hidx)).2
      have h' : edgeWeight A (T_A (closingIdx hT_C hT_A idx)) ≤ α := by
        simpa only [rtdLiteBarcode_apply, closingEdge_apply] using hmem
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h'⟩)
    · exact fun a _ b _ h ↦ closingIdx_injective hT_C hT_A h
    · intro i hi
      obtain ⟨idx, rfl⟩ := (closingIdx_bijective hT_C hT_A).2 i
      have h' : edgeWeight A (T_A (closingIdx hT_C hT_A idx)) ≤ α :=
        (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2
      refine ⟨idx, ?_, rfl⟩
      refine Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩)
      simpa only [rtdLiteBarcode_apply, closingEdge_apply] using h'
  have hsub : SA ⊆ SC := by
    intro idx hidx
    simp only [SA, SC, Finset.mem_filter, Finset.mem_univ, true_and] at hidx ⊢
    exact (rtdLite_interval_valid hT_C hT_A idx).trans hidx
  have hsdiff : SC \ SA = Finset.univ.filter fun idx ↦
      (rtdLiteBarcode hT_C hT_A idx).1 ≤ α ∧ α < (rtdLiteBarcode hT_C hT_A idx).2 := by
    ext idx
    simp only [Finset.mem_sdiff, SC, SA, Finset.mem_filter, Finset.mem_univ, true_and, not_le]
  have hSC_le : SC.card ≤ Fintype.card V :=
    (Finset.card_le_univ SC).trans (by rw [Fintype.card_fin]; exact Nat.sub_le _ _)
  have hSA_le : SA.card ≤ SC.card := Finset.card_le_card hsub
  rw [hker, hcA, hcC, hSA_card, ← hsdiff, Finset.card_sdiff_of_subset hsub]
  change (Fintype.card V - SA.card) - (Fintype.card V - SC.card) = SC.card - SA.card
  omega

/-- Count of half-open intervals in `rtdLiteIntervals hT_C hT_A` containing `α`. -/
noncomputable def countRtdLiteIntervalsContaining {A B : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST (auxGraph A B) T_C) (hT_A : IsSortedMST A T_A) (α : ℝ) : ℕ := by
  classical exact ((rtdLiteIntervals hT_C hT_A).filter fun I ↦ α ∈ I.toSet).card

/-- Multiset persistence-barcode form of `finrank_ker_r0_eq_card_halfOpen`: for every field `k`,
sorted minimum spanning trees `T_C` of `auxGraph A B` and `T_A` of `A`, and every threshold `α : ℝ`,
$\dim_k \ker(r_{0, \alpha})$ equals `countRtdLiteIntervalsContaining hT_C hT_A α` (the number of
positive-length half-open intervals in `rtdLiteIntervals hT_C hT_A` containing `α`). -/
theorem finrank_ker_r0_eq_count_rtdLiteIntervals (k : Type*) [Field k] {A B : WeightedGraph V}
    {T_C T_A : Fin (Fintype.card V - 1) → Sym2 V}
    (hT_C : IsSortedMST (auxGraph A B) T_C) (hT_A : IsSortedMST A T_A) (α : ℝ) :
    Module.finrank k (LinearMap.ker (r0 k A B α)) =
      countRtdLiteIntervalsContaining hT_C hT_A α := by
  classical
  rw [finrank_ker_r0_eq_card_halfOpen k hT_C hT_A α]
  unfold countRtdLiteIntervalsContaining
  exact (card_filter_toSet_rtdLiteIntervals hT_C hT_A α).symm

end AppendixHLemma

end Papers.arxiv_2503_11910
