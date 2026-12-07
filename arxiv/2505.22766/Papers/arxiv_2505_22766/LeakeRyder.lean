module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paula M. S. Fialho, Aldo Procacci, "On the
   independent set polynomial of graphs and claw-free graphs", arXiv:2505.22766 (v2),
   https://arxiv.org/abs/2505.22766. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.FernandezProcacci
public import PaperLib.Combinatorics.SimpleGraph.OddIndependence
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.LineGraph

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Leake–Ryder Bounds for Simplicial and Claw-Free Graphs

This module formalizes the Leake–Ryder zero-free bounds for the univariate independence polynomial
of simplicial and claw-free graphs as stated in Fialho–Procacci (`arXiv:2505.22766v2`):

* **Simplicial cliques and simplicial graphs**: `IsSimplicialClique`, `IsSimplicialGraph`, and a
  proof that every finite line graph is simplicial (`isSimplicialGraph_lineGraph`).
* **Algebraic expansion identities** for `SimpleGraph.mvIndepSum`: general subset partitioning
  (`mvIndepSum_eq_sum_indep_subset`), clique deletion (`mvIndepSum_clique_deletion`), and closed-
  neighborhood expansion in claw-free graphs (`mvIndepSum_clawFree_closedNbhd_expansion`).
* **Proposition 2.5** (Leake–Ryder Corollary 4.9): for any finite nonempty simplicial graph `G`
  with clique number `ω ≥ 2`, `G.smallestRealIndepRoot < -1 / (4 * (ω - 1))`
  (`simplicial_smallestRealIndepRoot_lt`, `simplicial_smallestRealIndepRoot_le`).
* **Proposition 2.4** (Leake–Ryder Proposition 5.3): for any finite connected claw-free graph `G`
  on at least two vertices with clique number `ω` and minimum degree `δ`,
  `G.smallestRealIndepRoot < -1 / (4 * max (ω - 1) δ)`
  (`clawFree_connected_smallestRealIndepRoot_lt`).

All proofs are self-contained and rely solely on standard Lean axioms.
-/

public section

namespace Papers.arxiv_2505_22766

open SimpleGraph

section SimplicialDefs

variable {V W : Type*}

/-- A nonempty finite clique `K` of `G` is a *simplicial clique* if for every `v ∈ K`, the
external neighborhood `G.neighborSet v \ K` is a clique in `G`. -/
def IsSimplicialClique (G : SimpleGraph V) (K : Finset V) : Prop :=
  K.Nonempty ∧ G.IsClique (K : Set V) ∧ ∀ v ∈ K, G.IsClique (G.neighborSet v \ (K : Set V))

theorem isSimplicialClique_def (G : SimpleGraph V) (K : Finset V) :
    IsSimplicialClique G K =
      (K.Nonempty ∧ G.IsClique (K : Set V) ∧
        ∀ v ∈ K, G.IsClique (G.neighborSet v \ (K : Set V))) := by rfl

@[simp]
theorem isSimplicialClique_iff (G : SimpleGraph V) (K : Finset V) :
    IsSimplicialClique G K ↔
      K.Nonempty ∧ G.IsClique (K : Set V) ∧
        ∀ v ∈ K, G.IsClique (G.neighborSet v \ (K : Set V)) := by rfl

/-- A graph `G` is *simplicial* (in the sense of Leake–Ryder) if it is claw-free and every
connected component of `G` contains a simplicial clique. -/
def IsSimplicialGraph (G : SimpleGraph V) : Prop :=
  G.IsClawFree ∧
    ∀ C : G.ConnectedComponent,
      ∃ K : Finset V, (∀ v ∈ K, G.connectedComponentMk v = C) ∧ IsSimplicialClique G K

theorem isSimplicialGraph_def (G : SimpleGraph V) :
    IsSimplicialGraph G =
      (G.IsClawFree ∧ ∀ C : G.ConnectedComponent,
        ∃ K : Finset V, (∀ v ∈ K, G.connectedComponentMk v = C) ∧ IsSimplicialClique G K) := by
  rfl

@[simp]
theorem isSimplicialGraph_iff (G : SimpleGraph V) :
    IsSimplicialGraph G ↔
      G.IsClawFree ∧ ∀ C : G.ConnectedComponent,
        ∃ K : Finset V, (∀ v ∈ K, G.connectedComponentMk v = C) ∧ IsSimplicialClique G K := by
  rfl

/-- A connected graph is simplicial if and only if it is claw-free and contains a simplicial
clique. -/
theorem isSimplicialGraph_iff_exists_isSimplicialClique {G : SimpleGraph V}
    (hconn : G.Connected) :
    IsSimplicialGraph G ↔ G.IsClawFree ∧ ∃ K : Finset V, IsSimplicialClique G K := by
  rw [isSimplicialGraph_iff]
  refine ⟨fun ⟨hcf, hcomp⟩ ↦ ?_, fun ⟨hcf, K, hK⟩ ↦ ⟨hcf, fun C ↦ ?_⟩⟩
  · obtain ⟨v₀⟩ := hconn.nonempty
    obtain ⟨K, _, hK⟩ := hcomp (G.connectedComponentMk v₀)
    exact ⟨hcf, K, hK⟩
  · obtain ⟨u, rfl⟩ := C.exists_rep
    exact ⟨K, fun v _ ↦ ConnectedComponent.eq.mpr (hconn v u), hK⟩

/-- Every finite line graph is a simplicial graph: for each connected component of `H.lineGraph`,
choosing a vertex `x` incident to an edge in that component yields the star of edges incident to
`x`, which is a simplicial clique in `H.lineGraph`. -/
theorem isSimplicialGraph_lineGraph [Finite W] (H : SimpleGraph W) :
    IsSimplicialGraph H.lineGraph := by
  classical
  rw [isSimplicialGraph_iff]
  refine ⟨?_, fun C ↦ ?_⟩
  · rw [SimpleGraph.isClawFree_iff]
    intro e t ht h3
    obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep e.1
    obtain ⟨f₁, f₂, f₃, h12, h13, h23, rfl⟩ := Finset.card_eq_three.mp h3.2
    have hmem : ∀ f ∈ ({f₁, f₂, f₃} : Finset H.edgeSet),
        x ∈ (f : Sym2 W) ∨ y ∈ (f : Sym2 W) := fun f hf ↦ by
      obtain ⟨_, u, hue, huf⟩ :=
        SimpleGraph.lineGraph_adj_iff_exists.mp (ht (Finset.mem_coe.mpr hf))
      rw [← hxy] at hue
      rcases Sym2.mem_iff.mp hue with rfl | rfl
      · exact Or.inl huf
      · exact Or.inr huf
    have hno : ∀ {a b : H.edgeSet}, a ∈ ({f₁, f₂, f₃} : Finset H.edgeSet) →
        b ∈ ({f₁, f₂, f₃} : Finset H.edgeSet) → a ≠ b →
        ∀ u, u ∈ (a : Sym2 W) → u ∈ (b : Sym2 W) → False :=
      fun ha hb hab u hua hub ↦ h3.1 (Finset.mem_coe.mpr ha) (Finset.mem_coe.mpr hb) hab
        (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hab, u, hua, hub⟩)
    rcases hmem f₁ (by simp) with h1 | h1 <;> rcases hmem f₂ (by simp) with h2 | h2
    · exact hno (by simp) (by simp) h12 x h1 h2
    · rcases hmem f₃ (by simp) with h3' | h3'
      · exact hno (by simp) (by simp) h13 x h1 h3'
      · exact hno (by simp) (by simp) h23 y h2 h3'
    · rcases hmem f₃ (by simp) with h3' | h3'
      · exact hno (by simp) (by simp) h23 x h2 h3'
      · exact hno (by simp) (by simp) h13 y h1 h3'
    · exact hno (by simp) (by simp) h12 y h1 h2
  · obtain ⟨e₀, rfl⟩ := C.exists_rep
    obtain ⟨⟨x, y⟩, hxy⟩ := Quot.exists_rep e₀.1
    have hx₀ : x ∈ (e₀ : Sym2 W) := by rw [← hxy]; exact Sym2.mem_mk_left x y
    let K : Finset H.edgeSet := ({e : H.edgeSet | x ∈ (e : Sym2 W)}).toFinite.toFinset
    have hmemK : ∀ e : H.edgeSet, e ∈ K ↔ x ∈ (e : Sym2 W) := fun e ↦ by simp [K]
    refine ⟨K, fun e he ↦ ?_, (isSimplicialClique_iff _ _).mpr ⟨⟨e₀, (hmemK e₀).mpr hx₀⟩, ?_, ?_⟩⟩
    · by_cases heq : e = e₀
      · rw [heq]; rfl
      · exact ConnectedComponent.eq.mpr (Adj.reachable
          (SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨heq, x, (hmemK e).mp he, hx₀⟩))
    · intro e₁ he₁ e₂ he₂ hne
      exact SimpleGraph.lineGraph_adj_iff_exists.mpr
        ⟨hne, x, (hmemK e₁).mp (Finset.mem_coe.mp he₁), (hmemK e₂).mp (Finset.mem_coe.mp he₂)⟩
    · intro e he
      obtain ⟨z, hez⟩ := Sym2.mem_iff_exists.mp ((hmemK e).mp he)
      have hz_mem : ∀ f ∈ H.lineGraph.neighborSet e \ (K : Set H.edgeSet), z ∈ (f : Sym2 W) := by
        rintro f ⟨hadj, hnotK⟩
        obtain ⟨_, u, hue, huf⟩ := SimpleGraph.lineGraph_adj_iff_exists.mp hadj
        rw [hez, Sym2.mem_iff] at hue
        rcases hue with rfl | rfl
        · exact False.elim (hnotK (Finset.mem_coe.mpr ((hmemK f).mpr huf)))
        · exact huf
      intro f₁ hf₁ f₂ hf₂ hne
      exact SimpleGraph.lineGraph_adj_iff_exists.mpr ⟨hne, z, hz_mem f₁ hf₁, hz_mem f₂ hf₂⟩

end SimplicialDefs

section SubsetSimpliciality

variable {V : Type*}

/-- Subset-level version of `IsSimplicialClique`: `K` is a nonempty clique contained in `W` such
that for every `v ∈ K`, the neighbors of `v` in `W \ K` form a clique. -/
def IsSimplicialCliqueOn (G : SimpleGraph V) (W K : Finset V) : Prop :=
  K.Nonempty ∧ K ⊆ W ∧ G.IsClique (K : Set V) ∧
    ∀ v ∈ K, G.IsClique {w : V | w ∈ W ∧ G.Adj v w ∧ w ∉ K}

theorem isSimplicialCliqueOn_def (G : SimpleGraph V) (W K : Finset V) :
    IsSimplicialCliqueOn G W K =
      (K.Nonempty ∧ K ⊆ W ∧ G.IsClique (K : Set V) ∧
        ∀ v ∈ K, G.IsClique {w : V | w ∈ W ∧ G.Adj v w ∧ w ∉ K}) := by rfl

@[simp]
theorem isSimplicialCliqueOn_iff (G : SimpleGraph V) (W K : Finset V) :
    IsSimplicialCliqueOn G W K ↔
      K.Nonempty ∧ K ⊆ W ∧ G.IsClique (K : Set V) ∧
        ∀ v ∈ K, G.IsClique {w : V | w ∈ W ∧ G.Adj v w ∧ w ∉ K} := by rfl

/-- Subset-level version of `IsSimplicialGraph`: every vertex in `W` can reach a simplicial clique
of `G[W]` inside the induced subgraph `G.induce (W : Set V)`. -/
def IsSimplicialOn (G : SimpleGraph V) (W : Finset V) : Prop :=
  ∀ (u : V) (hu : u ∈ W),
    ∃ K : Finset V, IsSimplicialCliqueOn G W K ∧
      ∃ (w : V) (hw : w ∈ W), w ∈ K ∧ (G.induce (W : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩

theorem isSimplicialOn_def (G : SimpleGraph V) (W : Finset V) :
    IsSimplicialOn G W =
      ∀ (u : V) (hu : u ∈ W), ∃ K : Finset V, IsSimplicialCliqueOn G W K ∧
        ∃ (w : V) (hw : w ∈ W), w ∈ K ∧ (G.induce (W : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
  rfl

@[simp]
theorem isSimplicialOn_iff (G : SimpleGraph V) (W : Finset V) :
    IsSimplicialOn G W ↔
      ∀ (u : V) (hu : u ∈ W), ∃ K : Finset V, IsSimplicialCliqueOn G W K ∧
        ∃ (w : V) (hw : w ∈ W), w ∈ K ∧ (G.induce (W : Set V)).Reachable ⟨u, hu⟩ ⟨w, hw⟩ := by
  rfl

/-- A finite simplicial graph satisfies `IsSimplicialOn G Finset.univ`. -/
theorem IsSimplicialGraph.isSimplicialOn_univ [Fintype V] {G : SimpleGraph V}
    (hS : IsSimplicialGraph G) : IsSimplicialOn G Finset.univ := by
  rw [isSimplicialOn_iff]
  intro u _
  obtain ⟨K, hKC, hK⟩ := ((isSimplicialGraph_iff G).mp hS).2 (G.connectedComponentMk u)
  obtain ⟨⟨w, hwK⟩, hKcl, hKext⟩ := (isSimplicialClique_iff G K).mp hK
  refine ⟨K, (isSimplicialCliqueOn_iff G Finset.univ K).mpr
    ⟨⟨w, hwK⟩, Finset.subset_univ K, hKcl, fun v hv ↦
      (hKext v hv).subset fun x hx ↦ by
        exact ⟨hx.2.1, fun hxK ↦ hx.2.2 (Finset.mem_coe.mp hxK)⟩⟩,
    w, Finset.mem_univ w, hwK, ?_⟩
  obtain ⟨p⟩ := ConnectedComponent.eq.mp (hKC w hwK).symm
  let f : G →g G.induce ((Finset.univ : Finset V) : Set V) :=
    ⟨fun x ↦ ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩, fun h ↦ h⟩
  exact ⟨p.map f⟩

private lemma not_claw_three {G : SimpleGraph V} (hG : G.IsClawFree) {a x y z : V}
    (hax : G.Adj a x) (hay : G.Adj a y) (haz : G.Adj a z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hnxy : ¬ G.Adj x y) (hnxz : ¬ G.Adj x z) (hnyz : ¬ G.Adj y z) : False := by
  classical
  refine (SimpleGraph.isClawFree_iff G).mp hG a {x, y, z} ?_ ⟨?_, ?_⟩
  · intro u hu
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu
    rcases hu with rfl | rfl | rfl <;> assumption
  · intro u hu v hv huv hadj
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff] at hu hv
    rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
      (first | exact huv rfl | exact hnxy hadj | exact hnxz hadj | exact hnyz hadj
             | exact hnxy hadj.symm | exact hnxz hadj.symm | exact hnyz hadj.symm)
  · rw [Finset.card_insert_of_notMem (by simp [hxy, hxz]),
      Finset.card_insert_of_notMem (by simp [hyz]), Finset.card_singleton]

/-- In a claw-free graph, if `v ∉ U` and the neighbors of `v` in `U` form a nonempty clique `C`,
then `C` is a simplicial clique of `G[U]`. -/
lemma isSimplicialCliqueOn_filter_adj {G : SimpleGraph V} [DecidableRel G.Adj]
    (hG : G.IsClawFree) {U : Finset V} {v : V} (hv : v ∉ U)
    (hC_clique : G.IsClique {w : V | w ∈ U ∧ G.Adj v w})
    (hC_ne : (U.filter fun w ↦ G.Adj v w).Nonempty) :
    IsSimplicialCliqueOn G U (U.filter fun w ↦ G.Adj v w) := by
  rw [isSimplicialCliqueOn_iff]
  refine ⟨hC_ne, Finset.filter_subset _ U,
    hC_clique.subset fun w hw ↦ by simpa [Finset.mem_coe, Finset.mem_filter] using hw, ?_⟩
  intro a ha x ⟨hxU, hax, hxC⟩ y ⟨hyU, hay, hyC⟩ hxy
  by_contra hnxy
  exact not_claw_three hG (Finset.mem_filter.mp ha).2.symm hax hay
    (fun h ↦ hv (h ▸ hxU)) (fun h ↦ hv (h ▸ hyU)) hxy
    (fun h ↦ hxC (Finset.mem_filter.mpr ⟨hxU, h⟩))
    (fun h ↦ hyC (Finset.mem_filter.mpr ⟨hyU, h⟩)) hnxy

/-- In a claw-free graph, for any edge `v ~ w`, the neighbors of `w` outside the closed
neighborhood of `v` form a clique. -/
lemma isClique_nonNeighbor_adj {G : SimpleGraph V} (hG : G.IsClawFree) {v w : V}
    (hvw : G.Adj v w) :
    G.IsClique {u : V | u ≠ v ∧ ¬ G.Adj v u ∧ G.Adj w u} := by
  intro x ⟨hxv, hnvx, hwx⟩ y ⟨hyv, hnvy, hwy⟩ hxy
  by_contra hnxy
  exact not_claw_three hG hvw.symm hwx hwy hxv.symm hyv.symm hxy hnvx hnvy hnxy

private lemma card_filter_adj_le_of_cliqueNum [Finite V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {U : Finset V} {v : V} {d : ℕ} (hv : v ∉ U) (hω : G.cliqueNum ≤ d + 1)
    (hC_cl : G.IsClique ((U.filter fun w ↦ G.Adj v w : Finset V) : Set V)) :
    (U.filter fun w ↦ G.Adj v w).card ≤ d := by
  classical
  let C := U.filter fun w ↦ G.Adj v w
  have hvC : v ∉ C := fun h ↦ hv (Finset.mem_filter.mp h).1
  have hins : G.IsClique ((insert v C : Finset V) : Set V) := by
    intro a ha b hb hab
    rw [Finset.mem_coe, Finset.mem_insert] at ha hb
    rcases ha with rfl | ha <;> rcases hb with rfl | hb
    · exact False.elim (hab rfl)
    · exact (Finset.mem_filter.mp hb).2
    · exact (Finset.mem_filter.mp ha).2.symm
    · exact hC_cl ha hb hab
  have hle := hins.card_le_cliqueNum
  rw [Finset.card_insert_of_notMem hvC] at hle
  change C.card ≤ d
  omega

/-- A walk in `G[W]` starting outside `K` either hits `K` (yielding a vertex `x ∈ W \ K`
adjacent to some `v ∈ K` and reachable from the start in `G[W \ K]`), or avoids `K` completely
(keeping the endpoint reachable in `G[W \ K]`). -/
private lemma walk_hit_or_avoid [DecidableEq V] {G : SimpleGraph V} {W K : Finset V}
    {a b : (W : Set V)} (p : (G.induce (W : Set V)).Walk a b) (ha : a.1 ∉ K) :
    (∃ v ∈ K, ∃ (x : V) (hx : x ∈ W \ K), G.Adj v x ∧
        (G.induce ((W \ K : Finset V) : Set V)).Reachable
          ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp a.2, ha⟩⟩ ⟨x, hx⟩) ∨
      (∃ hb : b.1 ∈ W \ K,
        (G.induce ((W \ K : Finset V) : Set V)).Reachable
          ⟨a.1, Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp a.2, ha⟩⟩ ⟨b.1, hb⟩) := by
  induction p with
  | @nil a => exact Or.inr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp a.2, ha⟩, Reachable.refl _⟩
  | @cons a c b hadj q ih =>
    have haS : a.1 ∈ W \ K := Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp a.2, ha⟩
    by_cases hc : c.1 ∈ K
    · exact Or.inl ⟨c.1, hc, a.1, haS, hadj.symm, Reachable.refl _⟩
    · have hcS : c.1 ∈ W \ K := Finset.mem_sdiff.mpr ⟨Finset.mem_coe.mp c.2, hc⟩
      have hstep :
          (G.induce ((W \ K : Finset V) : Set V)).Reachable ⟨a.1, haS⟩ ⟨c.1, hcS⟩ :=
        Adj.reachable hadj
      rcases ih hc with ⟨v, hvK, x, hxS, hvx, hrx⟩ | ⟨hbS, hrb⟩
      · exact Or.inl ⟨v, hvK, x, hxS, hvx, hstep.trans hrx⟩
      · exact Or.inr ⟨hbS, hstep.trans hrb⟩

/-- Deleting a simplicial clique `K` from a simplicial subset `W` of a claw-free graph preserves
`IsSimplicialOn`. -/
theorem IsSimplicialOn.sdiff_clique [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsClawFree) {W K : Finset V}
    (hW : IsSimplicialOn G W) (hK : IsSimplicialCliqueOn G W K) :
    IsSimplicialOn G (W \ K) := by
  classical
  obtain ⟨_, _, _, hKext⟩ := (isSimplicialCliqueOn_iff G W K).mp hK
  have hCv_simp : ∀ v ∈ K, ((W \ K).filter fun w ↦ G.Adj v w).Nonempty →
      IsSimplicialCliqueOn G (W \ K) ((W \ K).filter fun w ↦ G.Adj v w) := fun v hvK hne ↦
    isSimplicialCliqueOn_filter_adj hG (fun hvS ↦ (Finset.mem_sdiff.mp hvS).2 hvK)
      ((hKext v hvK).subset fun w ⟨hwS, hvw⟩ ↦ by
        exact ⟨(Finset.mem_sdiff.mp hwS).1, hvw, (Finset.mem_sdiff.mp hwS).2⟩) hne
  rw [isSimplicialOn_iff]
  intro u huS
  obtain ⟨huW, huK⟩ := Finset.mem_sdiff.mp huS
  obtain ⟨K₀, hK₀, w₀, hw₀W, hw₀K₀, ⟨p⟩⟩ := (isSimplicialOn_iff G W).mp hW u huW
  rcases walk_hit_or_avoid p huK with ⟨v, hvK, x, hxS, hvx, hrx⟩ | ⟨hw₀S, hrw₀⟩
  · have hxCv : x ∈ (W \ K).filter fun w ↦ G.Adj v w := Finset.mem_filter.mpr ⟨hxS, hvx⟩
    exact ⟨_, hCv_simp v hvK ⟨x, hxCv⟩, x, hxS, hxCv, hrx⟩
  · obtain ⟨hK₀ne, hK₀W, hK₀cl, hK₀ext⟩ := (isSimplicialCliqueOn_iff G W K₀).mp hK₀
    by_cases hdisj : Disjoint K₀ K
    · refine ⟨K₀, (isSimplicialCliqueOn_iff G (W \ K) K₀).mpr
        ⟨hK₀ne, Finset.subset_sdiff.mpr ⟨hK₀W, hdisj⟩, hK₀cl, fun v hv ↦
          (hK₀ext v hv).subset fun w hw ↦ by
            exact ⟨(Finset.mem_sdiff.mp hw.1).1, hw.2.1, hw.2.2⟩⟩,
        w₀, hw₀S, hw₀K₀, hrw₀⟩
    · obtain ⟨v, hvK₀, hvK⟩ := Finset.not_disjoint_iff.mp hdisj
      have hvw₀ : G.Adj v w₀ :=
        hK₀cl hvK₀ hw₀K₀ (fun h ↦ (Finset.mem_sdiff.mp hw₀S).2 (h ▸ hvK))
      have hw₀Cv : w₀ ∈ (W \ K).filter fun w ↦ G.Adj v w := Finset.mem_filter.mpr ⟨hw₀S, hvw₀⟩
      exact ⟨_, hCv_simp v hvK ⟨w₀, hw₀Cv⟩, w₀, hw₀S, hw₀Cv, hrw₀⟩

/-- In a finite connected claw-free graph, deleting the closed neighborhood of any vertex `v`
yields a simplicial vertex subset. -/
theorem isSimplicialOn_closedNbhd_compl [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsClawFree) (hconn : G.Connected) (v : V) :
    IsSimplicialOn G (Finset.univ.filter fun w ↦ w ≠ v ∧ ¬ G.Adj v w) := by
  let A : Finset V := insert v (Finset.univ.filter fun w ↦ G.Adj v w)
  have hHeq : (Finset.univ.filter fun w ↦ w ≠ v ∧ ¬ G.Adj v w) = Finset.univ \ A := by
    ext w; simp [A, not_or]
  rw [hHeq, isSimplicialOn_iff]
  intro u huS
  obtain ⟨p⟩ := hconn u v
  let f : G →g G.induce ((Finset.univ : Finset V) : Set V) :=
    ⟨fun x ↦ ⟨x, Finset.mem_coe.mpr (Finset.mem_univ x)⟩, fun h ↦ h⟩
  have hp : (G.induce ((Finset.univ : Finset V) : Set V)).Walk
      ⟨u, Finset.mem_coe.mpr (Finset.mem_univ u)⟩
      ⟨v, Finset.mem_coe.mpr (Finset.mem_univ v)⟩ := p.map f
  rcases walk_hit_or_avoid hp (Finset.mem_sdiff.mp huS).2 with
      ⟨w, hwA, x, hxS, hwx, hrx⟩ | ⟨hvS, _⟩
  · have hvw : G.Adj v w := by
      rcases Finset.mem_insert.mp hwA with rfl | hwN
      · exact False.elim ((Finset.mem_sdiff.mp hxS).2
          (Finset.mem_insert_of_mem (Finset.mem_filter.mpr ⟨Finset.mem_univ x, hwx⟩)))
      · exact (Finset.mem_filter.mp hwN).2
    have hxCw : x ∈ (Finset.univ \ A).filter fun y ↦ G.Adj w y := Finset.mem_filter.mpr ⟨hxS, hwx⟩
    refine ⟨_, isSimplicialCliqueOn_filter_adj hG (fun h ↦ (Finset.mem_sdiff.mp h).2 hwA)
      ((isClique_nonNeighbor_adj hG hvw).subset fun y ⟨hyS, hwy⟩ ↦ by
        have hyA := (Finset.mem_sdiff.mp hyS).2
        simp only [A, Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and,
          not_or] at hyA
        exact ⟨hyA.1, hyA.2, hwy⟩) ⟨x, hxCw⟩,
      x, hxS, hxCw, hrx⟩
  · exact False.elim ((Finset.mem_sdiff.mp hvS).2 (Finset.mem_insert_self v _))

end SubsetSimpliciality

section AlgebraicIdentities

variable {V R : Type*}

/-- General subset partition identity for `mvIndepSum`: for any `A ⊆ W`, partitioning independent
subsets `I ⊆ W` by their intersection `S = I ∩ A` expands `Z_W(z)` as a sum over independent
subsets `S ⊆ A`. -/
theorem mvIndepSum_eq_sum_indep_subset [DecidableEq V] [CommSemiring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] {W A : Finset V} (hAW : A ⊆ W) (z : V → R)
    [DecidablePred fun S : Finset V ↦ G.IsIndepSet (S : Set V)] :
    G.mvIndepSum W z =
      ∑ S ∈ A.powerset.filter (fun S : Finset V ↦ G.IsIndepSet (S : Set V)),
        (∏ u ∈ S, z u) *
          G.mvIndepSum ((W \ A).filter fun w ↦ ∀ u ∈ S, ¬ G.Adj u w) z := by
  let indA := A.powerset.filter (fun S : Finset V ↦ G.IsIndepSet (S : Set V))
  let rem (S : Finset V) := (W \ A).filter fun w ↦ ∀ u ∈ S, ¬ G.Adj u w
  let indRem (S : Finset V) :=
    (rem S).powerset.filter (fun J : Finset V ↦ G.IsIndepSet (J : Set V))
  have hrhs :
      (∑ S ∈ indA, (∏ u ∈ S, z u) * G.mvIndepSum (rem S) z) =
        ∑ p ∈ indA.sigma indRem, (∏ u ∈ p.1, z u) * ∏ x ∈ p.2, z x := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun S _ ↦ ?_
    rw [SimpleGraph.mvIndepSum_def, Finset.mul_sum]
  rw [SimpleGraph.mvIndepSum_def, hrhs]
  symm
  have hdisj_of : ∀ p ∈ indA.sigma indRem, Disjoint p.1 p.2 := fun p hp ↦ by
    simp only [Finset.mem_sigma, indA, indRem, rem, Finset.mem_filter, Finset.mem_powerset] at hp
    exact Finset.disjoint_left.mpr fun x hx₁ hx₂ ↦
      (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hp.2.1 hx₂)).1).2 (hp.1.1 hx₁)
  refine Finset.sum_nbij (fun p ↦ p.1 ∪ p.2) ?_ ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_sigma, indA, indRem, rem, Finset.mem_filter, Finset.mem_powerset] at hp
    obtain ⟨⟨hSA, hSind⟩, ⟨hJrem, hJind⟩⟩ := hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_powerset.mpr (Finset.union_subset (hSA.trans hAW)
      (hJrem.trans ((Finset.filter_subset _ _).trans Finset.sdiff_subset))), ?_⟩
    intro x hx y hy hxy hadj
    rcases Finset.mem_union.mp (Finset.mem_coe.mp hx) with hxS | hxJ <;>
      rcases Finset.mem_union.mp (Finset.mem_coe.mp hy) with hyS | hyJ
    · exact hSind hxS hyS hxy hadj
    · exact (Finset.mem_filter.mp (hJrem hyJ)).2 x hxS hadj
    · exact (Finset.mem_filter.mp (hJrem hxJ)).2 y hyS hadj.symm
    · exact hJind hxJ hyJ hxy hadj
  · intro p₁ hp₁ p₂ hp₂ heq
    have hsplit : ∀ p ∈ indA.sigma indRem, (p.1 ∪ p.2) ∩ A = p.1 ∧ (p.1 ∪ p.2) \ A = p.2 := by
      intro p hp
      simp only [Finset.mem_sigma, indA, indRem, rem, Finset.mem_filter,
        Finset.mem_powerset] at hp
      have hdisjA : ∀ x ∈ p.2, x ∉ A := fun x hx ↦
        (Finset.mem_sdiff.mp (Finset.mem_filter.mp (hp.2.1 hx)).1).2
      refine ⟨by ext x; simp only [Finset.mem_inter, Finset.mem_union]
                 exact ⟨fun ⟨h, hxA⟩ ↦ h.elim id fun hx2 ↦ (hdisjA x hx2 hxA).elim,
                        fun hx1 ↦ ⟨Or.inl hx1, hp.1.1 hx1⟩⟩,
              by ext x; simp only [Finset.mem_sdiff, Finset.mem_union]
                 exact ⟨fun ⟨h, hxA⟩ ↦ h.elim (fun hx1 ↦ (hxA (hp.1.1 hx1)).elim) id,
                        fun hx2 ↦ ⟨Or.inr hx2, hdisjA x hx2⟩⟩⟩
    obtain ⟨h1a, h1b⟩ := hsplit p₁ (Finset.mem_coe.mp hp₁)
    obtain ⟨h2a, h2b⟩ := hsplit p₂ (Finset.mem_coe.mp hp₂)
    dsimp only at heq
    exact Sigma.ext (by rw [← h1a, heq, h2a]) (heq_of_eq (by rw [← h1b, heq, h2b]))
  · intro I hI
    obtain ⟨hIW, hIind⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hI)
    replace hIW := Finset.mem_powerset.mp hIW
    refine ⟨⟨I ∩ A, I \ A⟩, ?_, by ext x; simp⟩
    simp only [Finset.mem_coe, Finset.mem_sigma, indA, indRem, rem, Finset.mem_filter,
      Finset.mem_powerset]
    refine ⟨⟨Finset.inter_subset_right,
        hIind.mono (Finset.coe_subset.mpr Finset.inter_subset_left)⟩,
      ⟨fun w hw ↦ ?_, hIind.mono (Finset.coe_subset.mpr Finset.sdiff_subset)⟩⟩
    obtain ⟨hwI, hwA⟩ := Finset.mem_sdiff.mp hw
    refine Finset.mem_filter.mpr ⟨Finset.mem_sdiff.mpr ⟨hIW hwI, hwA⟩, fun u hu hadj ↦ ?_⟩
    obtain ⟨huI, huA⟩ := Finset.mem_inter.mp hu
    exact hIind huI hwI (fun h ↦ hwA (h ▸ huA)) hadj
  · intro p hp
    rw [Finset.prod_union (hdisj_of p (Finset.mem_coe.mp hp))]

/-- Clique-deletion identity for `mvIndepSum`: for any clique `K ⊆ W`,
`Z_W(x) = Z_{W \ K}(x) + x * ∑ v ∈ K, Z_{(W \ K) \ N(v)}(x)`. -/
theorem mvIndepSum_clique_deletion [DecidableEq V] [CommSemiring R] (G : SimpleGraph V)
    [DecidableRel G.Adj] {W K : Finset V} (hKW : K ⊆ W) (hK : G.IsClique (K : Set V)) (x : R) :
    G.mvIndepSum W (fun _ ↦ x) =
      G.mvIndepSum (W \ K) (fun _ ↦ x) +
        x * ∑ v ∈ K, G.mvIndepSum ((W \ K).filter fun w ↦ ¬ G.Adj v w) (fun _ ↦ x) := by
  classical
  rw [mvIndepSum_eq_sum_indep_subset G hKW (fun _ ↦ x)]
  let indK := K.powerset.filter (fun S : Finset V ↦ G.IsIndepSet (S : Set V))
  have hmem0 : (∅ : Finset V) ∈ indK := by simp [indK, SimpleGraph.IsIndepSet]
  rw [← Finset.add_sum_erase _ _ hmem0]
  simp only [Finset.prod_empty, one_mul, Finset.notMem_empty, false_implies, implies_true,
    Finset.filter_true]
  congr 1
  rw [Finset.mul_sum]; symm
  refine Finset.sum_nbij (fun v ↦ ({v} : Finset V)) ?_
    (fun _ _ _ _ h ↦ Finset.singleton_injective h) ?_ (fun _ _ ↦ by simp)
  · intro v hv
    simp only [Finset.mem_erase, indK, Finset.mem_filter, Finset.mem_powerset]
    exact ⟨Finset.singleton_ne_empty v, Finset.singleton_subset_iff.mpr hv,
      by simp [SimpleGraph.IsIndepSet]⟩
  · intro S hS
    simp only [Finset.mem_coe, Finset.mem_erase, indK, Finset.mem_filter,
      Finset.mem_powerset] at hS
    obtain ⟨hSne, hSK, hSind⟩ := hS
    obtain ⟨v, hvS⟩ := Finset.nonempty_iff_ne_empty.mpr hSne
    refine ⟨v, hSK hvS, ?_⟩
    ext u; simp only [Finset.mem_singleton]
    refine ⟨fun h ↦ h ▸ hvS, fun huS ↦ ?_⟩
    by_contra huv; exact hSind huS hvS huv (hK (hSK huS) (hSK hvS) huv)

/-- Closed-neighborhood expansion in a claw-free graph: for `v ∈ W`, setting
`N := W.filter (G.Adj v ·)`, `H := W.filter (fun w ↦ w ≠ v ∧ ¬ G.Adj v w)`, and
`C w := H.filter (G.Adj w ·)`, any independent subset of `insert v N` has size at most `2`. -/
theorem mvIndepSum_clawFree_closedNbhd_expansion [DecidableEq V] [CommSemiring R]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hG : G.IsClawFree) {W : Finset V} {v : V}
    (hv : v ∈ W) (x : R) [DecidablePred fun P : Finset V ↦ G.IsIndepSet (P : Set V)] :
    G.mvIndepSum W (fun _ ↦ x) =
      (1 + x) * G.mvIndepSum (W.filter fun w ↦ w ≠ v ∧ ¬ G.Adj v w) (fun _ ↦ x) +
        x * ∑ w ∈ W.filter fun w ↦ G.Adj v w,
          G.mvIndepSum ((W.filter fun u ↦ u ≠ v ∧ ¬ G.Adj v u) \
            ((W.filter fun u ↦ u ≠ v ∧ ¬ G.Adj v u).filter fun u ↦ G.Adj w u)) (fun _ ↦ x) +
        x ^ 2 * ∑ P ∈ ((W.filter fun w ↦ G.Adj v w).powersetCard 2).filter
            (fun P : Finset V ↦ G.IsIndepSet (P : Set V)),
          G.mvIndepSum ((W.filter fun u ↦ u ≠ v ∧ ¬ G.Adj v u).filter
            fun u ↦ ∀ w ∈ P, ¬ G.Adj w u) (fun _ ↦ x) := by
  set N := W.filter fun w ↦ G.Adj v w
  set H := W.filter fun w ↦ w ≠ v ∧ ¬ G.Adj v w
  let A : Finset V := insert v N
  have hAW : A ⊆ W := Finset.insert_subset_iff.mpr ⟨hv, Finset.filter_subset _ W⟩
  have hH : W \ A = H := by ext w; simp only [Finset.mem_sdiff, A, N, H, Finset.mem_insert,
    Finset.mem_filter, not_or]; tauto
  rw [mvIndepSum_eq_sum_indep_subset G hAW (fun _ ↦ x), hH]
  let indA := A.powerset.filter (fun S : Finset V ↦ G.IsIndepSet (S : Set V))
  let F (S : Finset V) : R :=
    (∏ _u ∈ S, x) * G.mvIndepSum (H.filter fun u ↦ ∀ w ∈ S, ¬ G.Adj w u) (fun _ ↦ x)
  change ∑ S ∈ indA, F S = _
  have hv_mem : ({v} : Finset V) ∈ indA := by simp [indA, A, SimpleGraph.IsIndepSet]
  have h0_mem : (∅ : Finset V) ∈ indA.erase {v} := by simp [indA, SimpleGraph.IsIndepSet]
  rw [← Finset.add_sum_erase _ _ hv_mem, ← Finset.add_sum_erase _ _ h0_mem]
  have hF0 : F ∅ = G.mvIndepSum H (fun _ ↦ x) := by simp [F]
  have hFv : F {v} = x * G.mvIndepSum H (fun _ ↦ x) := by
    have hHv : (H.filter fun u ↦ ¬ G.Adj v u) = H := by
      ext u; simp only [Finset.mem_filter, H]; tauto
    simp [F, hHv]
  let rest := (indA.erase {v}).erase ∅
  have hsubN : ∀ S ∈ rest, S ⊆ N := by
    intro S hS
    simp only [rest, indA, Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset] at hS
    obtain ⟨_, hSnev, hSA, hSind⟩ := hS
    have hvnotS : v ∉ S := fun hvS ↦ hSnev (by
      ext u; simp only [Finset.mem_singleton]
      refine ⟨fun huS ↦ ?_, fun hu ↦ hu ▸ hvS⟩
      by_contra huv
      exact hSind hvS huS (Ne.symm huv)
        (Finset.mem_filter.mp ((Finset.mem_insert.mp (hSA huS)).resolve_left huv)).2)
    exact fun u huS ↦ (Finset.mem_insert.mp (hSA huS)).resolve_left (fun huv ↦ hvnotS (huv ▸ huS))
  have hcard_le_two : ∀ S ∈ rest, S.card = 1 ∨ S.card = 2 := by
    intro S hS
    have hSN := hsubN S hS
    simp only [rest, indA, Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset] at hS
    have hpos : 1 ≤ S.card := Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hS.1)
    have hle2 : S.card ≤ 2 := by
      by_contra hgt; push Not at hgt
      obtain ⟨t, htS, htcard⟩ := Finset.exists_subset_card_eq hgt
      exact (SimpleGraph.isClawFree_iff G).mp hG v t
        (fun u hu ↦ (Finset.mem_filter.mp (hSN (htS (Finset.mem_coe.mp hu)))).2)
        ⟨hS.2.2.2.mono (Finset.coe_subset.mpr htS), htcard⟩
    omega
  have hsplit : ∑ S ∈ rest, F S =
      (∑ S ∈ rest.filter (fun S ↦ S.card = 1), F S) +
        ∑ S ∈ rest.filter (fun S ↦ S.card = 2), F S := by
    rw [← Finset.sum_filter_add_sum_filter_not rest (fun S ↦ S.card = 1)]
    congr 1
    refine Finset.sum_congr (by
      ext S; simp only [Finset.mem_filter]
      exact ⟨fun ⟨hS, h1⟩ ↦ ⟨hS, (hcard_le_two S hS).resolve_left h1⟩,
        fun ⟨hS, h2⟩ ↦ ⟨hS, by omega⟩⟩) fun _ _ ↦ rfl
  have hsum1 : ∑ S ∈ rest.filter (fun S ↦ S.card = 1), F S =
      x * ∑ w ∈ N, G.mvIndepSum (H \ (H.filter fun u ↦ G.Adj w u)) (fun _ ↦ x) := by
    rw [Finset.mul_sum]; symm
    refine Finset.sum_nbij (fun w ↦ ({w} : Finset V)) ?_
      (fun _ _ _ _ h ↦ Finset.singleton_injective h) ?_ ?_
    · intro w hw
      have hwv : w ≠ v := (Finset.mem_filter.mp hw).2.ne'
      simp only [rest, indA, A, Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset]
      exact ⟨⟨Finset.singleton_ne_empty w, by simpa using hwv,
        Finset.singleton_subset_iff.mpr (Finset.mem_insert_of_mem hw),
        by simp [SimpleGraph.IsIndepSet]⟩, Finset.card_singleton w⟩
    · intro S hS
      obtain ⟨hSrest, hcard1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hS)
      obtain ⟨w, rfl⟩ := Finset.card_eq_one.mp hcard1
      exact ⟨w, hsubN {w} hSrest (Finset.mem_singleton_self w), rfl⟩
    · intro w _
      have hHC : (H.filter fun u ↦ ¬ G.Adj w u) = H \ (H.filter fun u ↦ G.Adj w u) := by
        ext u; simp only [Finset.mem_filter, Finset.mem_sdiff]; tauto
      simp [F, hHC]
  have hsum2 : ∑ S ∈ rest.filter (fun S ↦ S.card = 2), F S =
      x ^ 2 * ∑ P ∈ (N.powersetCard 2).filter (fun P : Finset V ↦ G.IsIndepSet (P : Set V)),
        G.mvIndepSum (H.filter fun u ↦ ∀ w ∈ P, ¬ G.Adj w u) (fun _ ↦ x) := by
    have hset : rest.filter (fun S ↦ S.card = 2) =
        (N.powersetCard 2).filter (fun P : Finset V ↦ G.IsIndepSet (P : Set V)) := by
      ext S
      simp only [Finset.mem_filter, Finset.mem_powersetCard]
      constructor
      · rintro ⟨hSrest, hcard2⟩
        have hSN := hsubN S hSrest
        simp only [rest, indA, Finset.mem_erase, Finset.mem_filter] at hSrest
        exact ⟨⟨hSN, hcard2⟩, hSrest.2.2.2⟩
      · rintro ⟨⟨hSN, hcard2⟩, hSind⟩
        simp only [rest, indA, Finset.mem_erase, Finset.mem_filter, Finset.mem_powerset]
        exact ⟨⟨fun h ↦ by simp [h] at hcard2, fun h ↦ by simp [h] at hcard2,
          hSN.trans (Finset.subset_insert v N), hSind⟩, hcard2⟩
    rw [hset, Finset.mul_sum]
    refine Finset.sum_congr rfl fun P hP ↦ ?_
    have h2 : P.card = 2 := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1).2
    simp [F, Finset.prod_const, h2]
  rw [hF0, hFv, hsplit, hsum1, hsum2]
  ring

end AlgebraicIdentities

section InductiveCore

variable {V : Type*}

private lemma IsSimplicialOn.sdiff_filter_adj [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hG : G.IsClawFree) {U : Finset V} {v : V} (hU : IsSimplicialOn G U)
    (hv : v ∉ U) (hC_cl : G.IsClique {w : V | w ∈ U ∧ G.Adj v w}) :
    IsSimplicialOn G (U \ (U.filter fun w ↦ G.Adj v w)) := by
  by_cases h : (U.filter fun w ↦ G.Adj v w) = ∅
  · simpa [h] using hU
  · exact hU.sdiff_clique hG
      (isSimplicialCliqueOn_filter_adj hG hv hC_cl (Finset.nonempty_iff_ne_empty.mpr h))

private lemma four_mul_le_one {d : ℕ} {r : ℝ} (hd : 1 ≤ d) (hr : r ≤ 1 / (4 * (d : ℝ))) :
    4 * (d : ℝ) * r ≤ 1 := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  have h := mul_le_mul_of_nonneg_left hr (show (0 : ℝ) ≤ 4 * (d : ℝ) by linarith)
  have h1 : 4 * (d : ℝ) * (1 / (4 * (d : ℝ))) = 1 := by field_simp
  linarith

/-- Core inductive positivity and ratio bound on simplicial subsets of a claw-free graph:
if `1 ≤ d`, `G.cliqueNum ≤ d + 1`, and `0 ≤ r ≤ 1 / (4 * d)`, then every simplicial subset `W`
satisfies `0 < Z_W(-r)` and `Z_{W \ C}(-r) < 2 * Z_W(-r)` for every simplicial clique `C` of
`G[W]` of size at most `d`. -/
theorem simplicialOn_mvIndepSum_pos_and_ratio [Finite V] [DecidableEq V] {G : SimpleGraph V}
    (hG : G.IsClawFree) {d : ℕ} (hd : 1 ≤ d) (hω : G.cliqueNum ≤ d + 1)
    {r : ℝ} (hr0 : 0 ≤ r) (hr : r ≤ 1 / (4 * (d : ℝ))) :
    ∀ W : Finset V, IsSimplicialOn G W →
      0 < G.mvIndepSum W (fun _ ↦ -r) ∧
      ∀ C : Finset V, IsSimplicialCliqueOn G W C → C.card ≤ d →
        G.mvIndepSum (W \ C) (fun _ ↦ -r) < 2 * G.mvIndepSum W (fun _ ↦ -r) := by
  classical
  rcases eq_or_lt_of_le hr0 with rfl | hrpos
  · intro W _
    have h0 : (fun _ : V ↦ -(0 : ℝ)) = (0 : V → ℝ) := by ext _; simp
    rw [h0, SimpleGraph.mvIndepSum_zero]
    exact ⟨by norm_num, fun C _ _ ↦ by rw [SimpleGraph.mvIndepSum_zero]; norm_num⟩
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr4d : 4 * (d : ℝ) * r ≤ 1 := four_mul_le_one hd hr
  intro W
  generalize hWcard : W.card = n
  induction n using Nat.strongRecOn generalizing W with
  | ind n ih =>
    intro hW
    by_cases hWemp : W = ∅
    · subst hWemp
      rw [SimpleGraph.mvIndepSum_empty]
      refine ⟨by norm_num, fun C hC _ ↦ ?_⟩
      obtain ⟨⟨v, hvC⟩, hCsub, _, _⟩ := (isSimplicialCliqueOn_iff G ∅ C).mp hC
      exact False.elim (Finset.notMem_empty v (hCsub hvC))
    · have hstep :
          ∀ K : Finset V, IsSimplicialCliqueOn G W K →
            0 < G.mvIndepSum (W \ K) (fun _ ↦ -r) ∧
              (1 - 2 * r * (K.card : ℝ)) * G.mvIndepSum (W \ K) (fun _ ↦ -r) <
                G.mvIndepSum W (fun _ ↦ -r) := by
        intro K hK
        obtain ⟨hKne, hKW, hKcl, hKext⟩ := (isSimplicialCliqueOn_iff G W K).mp hK
        have hcard_lt : (W \ K).card < n := by
          rw [← hWcard]
          refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
            ⟨Finset.sdiff_subset, fun heq ↦ ?_⟩)
          obtain ⟨v, hvK⟩ := hKne
          exact (Finset.mem_sdiff.mp (heq.symm ▸ hKW hvK)).2 hvK
        obtain ⟨hpos_sdiff, hratio_sdiff⟩ :=
          ih (W \ K).card hcard_lt (W \ K) rfl (hW.sdiff_clique hG hK)
        have hterm_lt :
            ∀ v ∈ K, G.mvIndepSum ((W \ K).filter fun w ↦ ¬ G.Adj v w) (fun _ ↦ -r) <
              2 * G.mvIndepSum (W \ K) (fun _ ↦ -r) := by
          intro v hvK
          let Cv := (W \ K).filter fun w ↦ G.Adj v w
          have hfilt_eq : ((W \ K).filter fun w ↦ ¬ G.Adj v w) = (W \ K) \ Cv := by
            ext w; simp only [Finset.mem_filter, Finset.mem_sdiff, Cv]; tauto
          rw [hfilt_eq]
          by_cases hCv_emp : Cv = ∅
          · rw [hCv_emp, Finset.sdiff_empty]; linarith
          · have hvS : v ∉ W \ K := fun h ↦ (Finset.mem_sdiff.mp h).2 hvK
            have hCv_simp : IsSimplicialCliqueOn G (W \ K) Cv :=
              isSimplicialCliqueOn_filter_adj hG hvS
                ((hKext v hvK).subset fun w ⟨hwS, hvw⟩ ↦ by
                  exact ⟨(Finset.mem_sdiff.mp hwS).1, hvw, (Finset.mem_sdiff.mp hwS).2⟩)
                (Finset.nonempty_iff_ne_empty.mpr hCv_emp)
            have hCv_card : Cv.card ≤ d := card_filter_adj_le_of_cliqueNum hvS hω
              ((isSimplicialCliqueOn_iff G (W \ K) Cv).mp hCv_simp).2.2.1
            exact hratio_sdiff Cv hCv_simp hCv_card
        have hsum_lt :
            (∑ v ∈ K, G.mvIndepSum ((W \ K).filter fun w ↦ ¬ G.Adj v w) (fun _ ↦ -r)) <
              (K.card : ℝ) * (2 * G.mvIndepSum (W \ K) (fun _ ↦ -r)) := by
          calc
            _ < ∑ _v ∈ K, (2 * G.mvIndepSum (W \ K) (fun _ ↦ -r)) :=
              Finset.sum_lt_sum_of_nonempty hKne hterm_lt
            _ = (K.card : ℝ) * (2 * G.mvIndepSum (W \ K) (fun _ ↦ -r)) := by
              simp [Finset.sum_const, nsmul_eq_mul]
        refine ⟨hpos_sdiff, ?_⟩
        rw [mvIndepSum_clique_deletion G hKW hKcl (-r)]
        have hmul := mul_lt_mul_of_pos_left hsum_lt hrpos
        linarith
      refine ⟨?_, ?_⟩
      · obtain ⟨u, huW⟩ := Finset.nonempty_iff_ne_empty.mpr hWemp
        obtain ⟨K, hK, _⟩ := (isSimplicialOn_iff G W).mp hW u huW
        obtain ⟨hpos_sdiff, hgt⟩ := hstep K hK
        have hKle : K.card ≤ d + 1 :=
          (((isSimplicialCliqueOn_iff G W K).mp hK).2.2.1.card_le_cliqueNum).trans hω
        have hKcast : (K.card : ℝ) ≤ (d : ℝ) + 1 := by exact_mod_cast hKle
        have hcoef : 0 ≤ 1 - 2 * r * (K.card : ℝ) := by nlinarith
        have hnonneg := mul_nonneg hcoef hpos_sdiff.le
        linarith
      · intro C hC hCcard
        obtain ⟨hpos_sdiff, hgt⟩ := hstep C hC
        have hCcast : (C.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hCcard
        have hcoef : (1 / 2 : ℝ) ≤ 1 - 2 * r * (C.card : ℝ) := by nlinarith
        have hhalf_le := mul_le_mul_of_nonneg_right hcoef hpos_sdiff.le
        linarith

end InductiveCore

section MainBounds

variable {V W : Type*}

private lemma smallestRealIndepRoot_lt_neg_of_pos_on_Icc [Fintype V] [Nonempty V]
    (G : SimpleGraph V) {R : ℝ}
    (hpos : ∀ r : ℝ, 0 ≤ r → r ≤ R → 0 < G.mvIndepSum Finset.univ (fun _ ↦ -r)) :
    G.smallestRealIndepRoot < -R := by
  by_contra hge
  push Not at hge
  have hneg : G.smallestRealIndepRoot < 0 := SimpleGraph.smallestRealIndepRoot_neg G
  have h0 := hpos (-G.smallestRealIndepRoot) (by linarith) (by linarith)
  rw [neg_neg, SimpleGraph.mvIndepSum_univ, SimpleGraph.mvIndependenceEval_const,
    SimpleGraph.aeval_smallestRealIndepRoot_eq_zero] at h0
  exact lt_irrefl 0 h0

/-- Strict Leake–Ryder bound for simplicial graphs: for any finite nonempty simplicial graph `G`
with clique number `ω ≥ 2`, the smallest (in modulus) real root of its independence polynomial
satisfies `λ₁(G) < -1 / (4 * (ω - 1))`. -/
theorem simplicial_smallestRealIndepRoot_lt [Finite V] [Nonempty V] (G : SimpleGraph V)
    (hS : IsSimplicialGraph G) (hω : 2 ≤ G.cliqueNum) :
    G.smallestRealIndepRoot < -(1 / (4 * ((G.cliqueNum : ℝ) - 1))) := by
  classical
  have : Fintype V := Fintype.ofFinite V
  let d : ℕ := G.cliqueNum - 1
  have hd : 1 ≤ d := by omega
  have hωle : G.cliqueNum ≤ d + 1 := by omega
  have hd_cast : (d : ℝ) = (G.cliqueNum : ℝ) - 1 := by
    simp [d, Nat.cast_sub (by omega : 1 ≤ G.cliqueNum)]
  rw [← hd_cast]
  exact smallestRealIndepRoot_lt_neg_of_pos_on_Icc G fun r hr0 hr ↦
    (simplicialOn_mvIndepSum_pos_and_ratio hS.1 hd hωle hr0 hr Finset.univ
      hS.isSimplicialOn_univ).1

/-- Non-strict Leake–Ryder bound for simplicial graphs: for any finite nonempty simplicial graph
`G` with clique number `ω ≥ 2`, `λ₁(G) ≤ -1 / (4 * (ω - 1))`. -/
theorem simplicial_smallestRealIndepRoot_le [Finite V] [Nonempty V] (G : SimpleGraph V)
    (hS : IsSimplicialGraph G) (hω : 2 ≤ G.cliqueNum) :
    G.smallestRealIndepRoot ≤ -(1 / (4 * ((G.cliqueNum : ℝ) - 1))) :=
  le_of_lt (simplicial_smallestRealIndepRoot_lt G hS hω)

/-- Leake–Ryder bound specialized to finite line graphs with clique number at least `2`. -/
theorem lineGraph_smallestRealIndepRoot_lt [Finite W] (H : SimpleGraph W)
    (hω : 2 ≤ H.lineGraph.cliqueNum) :
    H.lineGraph.smallestRealIndepRoot < -(1 / (4 * ((H.lineGraph.cliqueNum : ℝ) - 1))) := by
  have : Fintype H.edgeSet := Fintype.ofFinite H.edgeSet
  have hne : Nonempty H.edgeSet := by
    obtain ⟨t, ht⟩ := H.lineGraph.exists_isNClique_cliqueNum
    obtain ⟨e, _⟩ := Finset.card_pos.mp (by rw [ht.2]; omega)
    exact ⟨e⟩
  exact simplicial_smallestRealIndepRoot_lt H.lineGraph (isSimplicialGraph_lineGraph H) hω

/-- Strict Leake–Ryder bound for connected claw-free graphs: for any finite connected claw-free
graph `G` on at least two vertices with clique number `ω` and minimum degree `δ`,
`λ₁(G) < -1 / (4 * max (ω - 1) δ)`. -/
theorem clawFree_connected_smallestRealIndepRoot_lt [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsClawFree) (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    G.smallestRealIndepRoot < -(1 / (4 * (max (G.cliqueNum - 1) G.minDegree : ℝ))) := by
  classical
  have : Nonempty V := hconn.nonempty
  obtain ⟨v, hmin⟩ := G.exists_minimal_degree_vertex
  obtain ⟨u, huv⟩ := Fintype.exists_ne_of_one_lt_card (by omega : 1 < Fintype.card V) v
  obtain ⟨p⟩ := hconn v u
  have ⟨hdeg_pos, hω2⟩ : 1 ≤ G.minDegree ∧ 2 ≤ G.cliqueNum := by
    cases p with
    | nil => exact False.elim (huv rfl)
    | @cons _ w _ hvw _ =>
      refine ⟨by rw [hmin]; exact Finset.one_le_card.mpr ⟨w, (G.mem_neighborFinset v w).mpr hvw⟩,
        ?_⟩
      have hcl : G.IsClique (({v, w} : Finset V) : Set V) := by
        intro a ha b hb hab
        simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
          Set.mem_singleton_iff] at ha hb
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
          first | exact False.elim (hab rfl) | exact hvw | exact hvw.symm
      have hle := hcl.card_le_cliqueNum
      rwa [Finset.card_pair hvw.ne] at hle
  let d : ℕ := max (G.cliqueNum - 1) G.minDegree
  have hd : 1 ≤ d := le_trans hdeg_pos (le_max_right _ _)
  have hωle : G.cliqueNum ≤ d + 1 := by have : G.cliqueNum - 1 ≤ d := le_max_left _ _; omega
  have hδle : G.minDegree ≤ d := le_max_right _ _
  have hd_cast : (d : ℝ) = (max (G.cliqueNum - 1) G.minDegree : ℝ) := by
    simp [d, Nat.cast_max, Nat.cast_sub (by omega : 1 ≤ G.cliqueNum)]
  rw [← hd_cast]
  apply smallestRealIndepRoot_lt_neg_of_pos_on_Icc G
  intro r hr0 hr
  rcases eq_or_lt_of_le hr0 with rfl | _
  · have h0 : (fun _ : V ↦ -(0 : ℝ)) = (0 : V → ℝ) := by ext _; simp
    rw [h0, SimpleGraph.mvIndepSum_zero]; norm_num
  set N : Finset V := Finset.univ.filter fun w ↦ G.Adj v w
  set H : Finset V := Finset.univ.filter fun w ↦ w ≠ v ∧ ¬ G.Adj v w
  have hN_card : N.card ≤ d := by
    have hNeq : N = G.neighborFinset v := by ext w; simp [N, SimpleGraph.mem_neighborFinset]
    rw [hNeq, SimpleGraph.card_neighborFinset_eq_degree, ← hmin]
    exact hδle
  have hH_simp : IsSimplicialOn G H := isSimplicialOn_closedNbhd_compl hG hconn v
  obtain ⟨hHpos, hHratio⟩ := simplicialOn_mvIndepSum_pos_and_ratio hG hd hωle hr0 hr H hH_simp
  have hC_clique : ∀ w ∈ N, G.IsClique {y : V | y ∈ H ∧ G.Adj w y} := fun w hw ↦
    (isClique_nonNeighbor_adj hG (Finset.mem_filter.mp hw).2).subset fun y ⟨hyH, hwy⟩ ↦ by
      obtain ⟨_, hyv, hnvy⟩ := Finset.mem_filter.mp hyH
      exact ⟨hyv, hnvy, hwy⟩
  have hterm2 : ∀ w ∈ N,
      G.mvIndepSum (H \ (H.filter fun y ↦ G.Adj w y)) (fun _ ↦ -r) ≤
        2 * G.mvIndepSum H (fun _ ↦ -r) := by
    intro w hw
    have hw_not_H : w ∉ H := fun h ↦ (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp hw).2
    by_cases hCw : (H.filter fun y ↦ G.Adj w y) = ∅
    · rw [hCw, Finset.sdiff_empty]; linarith
    · have hCw_simp := isSimplicialCliqueOn_filter_adj hG hw_not_H (hC_clique w hw)
        (Finset.nonempty_iff_ne_empty.mpr hCw)
      have hCw_card := card_filter_adj_le_of_cliqueNum hw_not_H hωle
        ((isSimplicialCliqueOn_iff G H _).mp hCw_simp).2.2.1
      exact (hHratio _ hCw_simp hCw_card).le
  have hsum2 :
      ∑ w ∈ N, G.mvIndepSum (H \ (H.filter fun y ↦ G.Adj w y)) (fun _ ↦ -r) ≤
        2 * (d : ℝ) * G.mvIndepSum H (fun _ ↦ -r) := by
    calc
      _ ≤ ∑ _w ∈ N, (2 * G.mvIndepSum H (fun _ ↦ -r)) := Finset.sum_le_sum hterm2
      _ = (N.card : ℝ) * (2 * G.mvIndepSum H (fun _ ↦ -r)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ 2 * (d : ℝ) * G.mvIndepSum H (fun _ ↦ -r) := by
          have hNcast : (N.card : ℝ) ≤ (d : ℝ) := by exact_mod_cast hN_card
          nlinarith
  let indN2 := (N.powersetCard 2).filter (fun P : Finset V ↦ G.IsIndepSet (P : Set V))
  have hsum3 :
      0 ≤ ∑ P ∈ indN2, G.mvIndepSum (H.filter fun y ↦ ∀ w ∈ P, ¬ G.Adj w y) (fun _ ↦ -r) := by
    refine Finset.sum_nonneg fun P hP ↦ ?_
    obtain ⟨hPN, hPcard⟩ := Finset.mem_powersetCard.mp (Finset.mem_filter.mp hP).1
    obtain ⟨w₁, w₂, _, rfl⟩ := Finset.card_eq_two.mp hPcard
    have hw₁N : w₁ ∈ N := hPN (Finset.mem_insert_self w₁ {w₂})
    have hw₂N : w₂ ∈ N := hPN (Finset.mem_insert_of_mem (Finset.mem_singleton_self w₂))
    have hw₁H : w₁ ∉ H := fun h ↦ (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp hw₁N).2
    have hw₂H : w₂ ∉ H := fun h ↦ (Finset.mem_filter.mp h).2.2 (Finset.mem_filter.mp hw₂N).2
    let H₁ := H \ (H.filter fun y ↦ G.Adj w₁ y)
    have hH₁_simp : IsSimplicialOn G H₁ := hH_simp.sdiff_filter_adj hG hw₁H (hC_clique w₁ hw₁N)
    have hH₂_simp : IsSimplicialOn G (H₁ \ (H₁.filter fun y ↦ G.Adj w₂ y)) :=
      hH₁_simp.sdiff_filter_adj hG (fun h ↦ hw₂H (Finset.mem_sdiff.mp h).1)
        ((hC_clique w₂ hw₂N).subset fun y ⟨hy1, hwy⟩ ↦ by
          exact ⟨(Finset.mem_sdiff.mp hy1).1, hwy⟩)
    have hfilt_eq : (H.filter fun y ↦ ∀ w ∈ ({w₁, w₂} : Finset V), ¬ G.Adj w y) =
        H₁ \ (H₁.filter fun y ↦ G.Adj w₂ y) := by
      ext y
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton, forall_eq_or_imp,
        forall_eq, Finset.mem_sdiff, H₁]
      tauto
    rw [hfilt_eq]
    exact (simplicialOn_mvIndepSum_pos_and_ratio hG hd hωle hr0 hr _ hH₂_simp).1.le
  have hexp :
      G.mvIndepSum Finset.univ (fun _ ↦ -r) =
        (1 + -r) * G.mvIndepSum H (fun _ ↦ -r) +
          -r * ∑ w ∈ N, G.mvIndepSum (H \ (H.filter fun y ↦ G.Adj w y)) (fun _ ↦ -r) +
          (-r) ^ 2 * ∑ P ∈ indN2,
            G.mvIndepSum (H.filter fun y ↦ ∀ w ∈ P, ¬ G.Adj w y) (fun _ ↦ -r) := by
    convert mvIndepSum_clawFree_closedNbhd_expansion hG (Finset.mem_univ v) (-r) using 2
    congr 1
    refine Finset.sum_congr (by ext P; simp [indN2, N]) fun P _ ↦ ?_
    congr 1; ext y; simp [H]
  rw [hexp]
  have hsq : 0 ≤ (-r) ^ 2 *
      ∑ P ∈ indN2, G.mvIndepSum (H.filter fun y ↦ ∀ w ∈ P, ¬ G.Adj w y) (fun _ ↦ -r) :=
    mul_nonneg (sq_nonneg (-r)) hsum3
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hr4d : 4 * (d : ℝ) * r ≤ 1 := four_mul_le_one hd hr
  have hcoef : 0 < 1 - (2 * (d : ℝ) + 1) * r := by nlinarith
  have hmul := mul_le_mul_of_nonneg_left hsum2 hr0
  have hpos_low := mul_pos hcoef hHpos
  linarith

/-- Non-strict Leake–Ryder bound for finite connected claw-free graphs on at least two vertices. -/
theorem clawFree_connected_smallestRealIndepRoot_le [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : G.IsClawFree) (hconn : G.Connected)
    (hcard : 2 ≤ Fintype.card V) :
    G.smallestRealIndepRoot ≤ -(1 / (4 * (max (G.cliqueNum - 1) G.minDegree : ℝ))) :=
  le_of_lt (clawFree_connected_smallestRealIndepRoot_lt G hG hconn hcard)

end MainBounds

end Papers.arxiv_2505_22766
