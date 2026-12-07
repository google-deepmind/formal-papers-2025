module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wayne Goddard, Sonwabile Mafunda, "A Note
   on Distance-Fall Colorings", arXiv:2508.21232v1, https://arxiv.org/abs/2508.21232v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.DistanceDomination
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Sum

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FinCases

/-!
# Distance-Fall Colorings and Partial Colorings: Foundations

Core definitions, characterizations, and introductory properties from Sections 1–2 of
Goddard and Mafunda, *A Note on Distance-Fall Colorings* (`arXiv:2508.21232`):

1. **Distance-good vertices, fall colorings, and distance-$k$ fall colorings**:
   `IsDistGood`, `IsFallColoring`, `IsDistFallColoring`, `DistFallColorable`, their `_def`/`_iff`
   APIs, equivalence with partitions into independent distance-$k$ dominating sets, and pigeonhole
   upper bounds on the independent distance-$k$ domination number `indepDistDomNum`.
2. **Partial colorings and distance-$k$ fall partial colorings**:
   `IsPartialColoring`, `IsDistGoodPartial`, `IsDistFallPartialColoring`, single-vertex update
   lemmas, the induced-subgraph bridge, and pigeonhole independent distance-$k$ domination bounds.
3. **Introductory observations and isolating-set relations**:
   diameter-$\le 2$ graphs, connected nontrivial bipartite graphs, the isolating-set distance-$2$
   characterization, $5$-cycle non-existence results, and small-order positive/negative witnesses.

## Main declarations

All declarations live in `namespace Papers.arxiv_2508_21232`:

- `Papers.arxiv_2508_21232.IsDistGood`, `Papers.arxiv_2508_21232.IsFallColoring`,
  `Papers.arxiv_2508_21232.IsDistFallColoring`, `Papers.arxiv_2508_21232.DistFallColorable`
- `Papers.arxiv_2508_21232.isDistFallColoring_one_iff_isFallColoring`,
  `Papers.arxiv_2508_21232.isDistFallColoring_iff_forall_isIndepDistDominatingSet`,
  `Papers.arxiv_2508_21232.isProperColoring_and_isDistFall_iff_forall_isIndepDistDominatingSet`,
  `Papers.arxiv_2508_21232.DistFallColorable.mul_indepDistDomNum_le_card`
- `Papers.arxiv_2508_21232.IsPartialColoring`, `Papers.arxiv_2508_21232.IsDistGoodPartial`,
  `Papers.arxiv_2508_21232.IsDistFallPartialColoring`,
  `Papers.arxiv_2508_21232.isPartialColoring_iff_nonempty_induce`,
  `Papers.arxiv_2508_21232.IsDistFallPartialColoring.exists_isIndepDistDominatingSet_card_mul_le`,
  `Papers.arxiv_2508_21232.IsDistFallPartialColoring.mul_indepDistDomNum_le_card`
- `Papers.arxiv_2508_21232.IsDistFallColoring.of_ediam_le_of_surjective`,
  `Papers.arxiv_2508_21232.isDistGood_two_of_ediam_le_two_realized`,
  `Papers.arxiv_2508_21232.isFallColoring_of_connected_of_nontrivial`,
  `Papers.arxiv_2508_21232.distFallColorable_one_two_of_isBipartite`,
  `Papers.arxiv_2508_21232.isIsolatingSet_iff_isDistDominatingSet_two_and_forall_adj_edistToSet`,
  `Papers.arxiv_2508_21232.not_isFallColoring_cycleGraph_five`,
  `Papers.arxiv_2508_21232.not_exists_isFallColoring_cycleGraph_five`,
  `Papers.arxiv_2508_21232.not_exists_partition_three_isIndepIsolatingSet_cycleGraph_five`
- `Papers.arxiv_2508_21232.distFallColorable_two_three_cycleGraph_five`,
  `Papers.arxiv_2508_21232.not_distFallColorable_two_three_top_fin_two`,
  `Papers.arxiv_2508_21232.not_distFallColorable_two_three_bot_sum_top`

## Source correspondence

Corresponds to Section 1 and the introductory paragraphs of Section 2 of
`A_Note_on_Distance-Fall_Colorings.tex` (`arXiv:2508.21232v1`).
-/

public section

namespace Papers.arxiv_2508_21232

open SimpleGraph

/-! ### 1. Distance-Good Vertices, Fall Colorings, and Distance-Fall Colorings -/

section DistFallColoring

variable {V W α β : Type*}

/-- Under a coloring `c : V → α`, vertex `v` is **`d`-good** in `G` if every color `a : α`
appears at some vertex within extended graph distance `d` of `v`. -/
def IsDistGood (G : SimpleGraph V) (d : ℕ) (c : V → α) (v : V) : Prop :=
  ∀ a : α, ∃ u : V, c u = a ∧ G.edist v u ≤ d

/-- Definitional expansion of `IsDistGood`. -/
lemma isDistGood_def (G : SimpleGraph V) (d : ℕ) (c : V → α) (v : V) :
    IsDistGood G d c v = ∀ a : α, ∃ u : V, c u = a ∧ G.edist v u ≤ d := propext Iff.rfl

/-- Logical characterization of `IsDistGood`. -/
@[grind =]
lemma isDistGood_iff {G : SimpleGraph V} {d : ℕ} {c : V → α} {v : V} :
    IsDistGood G d c v ↔ ∀ a : α, ∃ u : V, c u = a ∧ G.edist v u ≤ d := Iff.rfl

/-- Upward monotonicity of `IsDistGood` in the distance bound `d`. -/
lemma IsDistGood.mono_dist {G : SimpleGraph V} {d₁ d₂ : ℕ} {c : V → α} {v : V}
    (hv : IsDistGood G d₁ c v) (hd : d₁ ≤ d₂) : IsDistGood G d₂ c v := fun a ↦
  let ⟨u, hcu, hle⟩ := hv a
  ⟨u, hcu, hle.trans (Nat.cast_le.mpr hd)⟩

/-- A vertex `v` is `1`-good under `c` iff every color appears in its closed neighborhood. -/
lemma isDistGood_one_iff {G : SimpleGraph V} {c : V → α} {v : V} :
    IsDistGood G 1 c v ↔ ∀ a : α, ∃ u ∈ G.closedNeighborSet v, c u = a := by
  simp only [isDistGood_iff, Nat.cast_one, edist_le_one_iff_adj_or_eq, mem_closedNeighborSet]
  refine forall_congr' fun a ↦ ⟨fun ⟨u, hcu, h⟩ ↦ ⟨u, h.elim Or.inr fun heq ↦ Or.inl heq.symm,
    hcu⟩, fun ⟨u, hu, hcu⟩ ↦ ⟨u, hcu, hu.elim (fun heq ↦ Or.inr heq.symm) Or.inl⟩⟩

/-- A vertex `v` is `0`-good under `c` iff every color equals `c v`. -/
lemma isDistGood_zero_iff {G : SimpleGraph V} {c : V → α} {v : V} :
    IsDistGood G 0 c v ↔ ∀ a : α, c v = a := by
  simp only [isDistGood_iff, Nat.cast_zero, nonpos_iff_eq_zero, edist_eq_zero_iff]
  exact forall_congr' fun a ↦ ⟨fun ⟨u, hcu, hvu⟩ ↦ hvu ▸ hcu, fun h ↦ ⟨v, h, rfl⟩⟩

/-- Graph isomorphisms preserve and reflect `IsDistGood`. -/
lemma iso_isDistGood_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H) {d : ℕ}
    {c : W → α} {v : V} : IsDistGood H d c (e v) ↔ IsDistGood G d (c ∘ e) v := by
  refine ⟨fun h a ↦ ?_, fun h a ↦ ?_⟩
  · obtain ⟨w, hcw, hle⟩ := h a
    refine ⟨e.symm w, by simpa using hcw, ?_⟩
    have hed := e.edist_eq v (e.symm w)
    rw [e.apply_symm_apply] at hed
    exact hed ▸ hle
  · obtain ⟨u, hcu, hle⟩ := h a
    exact ⟨e u, hcu, by simpa [e.edist_eq] using hle⟩

/-- A proper coloring `c : G.Coloring α` is a **fall coloring** of `G` if the closed neighborhood
of every vertex contains every color `a : α`. -/
def IsFallColoring (G : SimpleGraph V) (c : G.Coloring α) : Prop :=
  ∀ v : V, ∀ a : α, ∃ u ∈ G.closedNeighborSet v, c u = a

/-- Definitional expansion of `IsFallColoring`. -/
lemma isFallColoring_def (G : SimpleGraph V) (c : G.Coloring α) :
    IsFallColoring G c = ∀ v : V, ∀ a : α, ∃ u ∈ G.closedNeighborSet v, c u = a :=
  propext Iff.rfl

/-- Logical characterization of `IsFallColoring`. -/
@[grind =]
lemma isFallColoring_iff {G : SimpleGraph V} {c : G.Coloring α} :
    IsFallColoring G c ↔ ∀ v : V, ∀ a : α, ∃ u ∈ G.closedNeighborSet v, c u = a := Iff.rfl

/-- A proper coloring is a fall coloring iff every color class is a dominating set. -/
theorem isFallColoring_iff_forall_isDominatingSet (G : SimpleGraph V) (c : G.Coloring α) :
    IsFallColoring G c ↔ ∀ a : α, G.IsDominatingSet (c ⁻¹' {a}) := by
  rw [isFallColoring_iff]
  refine ⟨fun h a v hv ↦ ?_, fun h v a ↦ ?_⟩
  · obtain ⟨u, hu, hcu⟩ := h v a
    rcases (mem_closedNeighborSet G v u).mp hu with rfl | hadj
    · exact absurd hcu hv
    · exact ⟨u, hcu, hadj⟩
  · by_cases hv : c v = a
    · exact ⟨v, G.self_mem_closedNeighborSet v, hv⟩
    · obtain ⟨u, hcu, hadj⟩ := h a v hv
      exact ⟨u, (mem_closedNeighborSet G v u).mpr (Or.inr hadj), hcu⟩

/-- Graph isomorphisms preserve and reflect fall colorings. -/
theorem iso_isFallColoring_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (c : H.Coloring α) : IsFallColoring H c ↔ IsFallColoring G (c.comp e.toHom) := by
  simp only [isFallColoring_iff]
  refine ⟨fun h v a ↦ ?_, fun h w a ↦ ?_⟩
  · obtain ⟨w, hw, hcw⟩ := h (e v) a
    refine ⟨e.symm w, ?_, by simpa using hcw⟩
    rcases (mem_closedNeighborSet H (e v) w).mp hw with heq | hadj
    · exact (mem_closedNeighborSet G v (e.symm w)).mpr (Or.inl (e.symm_apply_eq.mpr heq))
    · exact (mem_closedNeighborSet G v (e.symm w)).mpr
        (Or.inr (e.map_adj_iff.mp (by simpa using hadj)))
  · obtain ⟨u, hu, hcu⟩ := h (e.symm w) a
    refine ⟨e u, ?_, hcu⟩
    rcases (mem_closedNeighborSet G (e.symm w) u).mp hu with heq | hadj
    · exact (mem_closedNeighborSet H w (e u)).mpr
        (Or.inl (by simpa using congrArg e heq))
    · exact (mem_closedNeighborSet H w (e u)).mpr
        (Or.inr (by simpa using e.map_adj_iff.mpr hadj))

/-- A proper coloring `c : G.Coloring α` is **distance-`k` fall** if every vertex is within
distance `k` of at least one vertex of every color `a : α`. -/
def IsDistFallColoring (G : SimpleGraph V) (k : ℕ) (c : G.Coloring α) : Prop :=
  ∀ v : V, IsDistGood G k c v

/-- Definitional expansion of `IsDistFallColoring`. -/
lemma isDistFallColoring_def (G : SimpleGraph V) (k : ℕ) (c : G.Coloring α) :
    IsDistFallColoring G k c = ∀ v : V, IsDistGood G k c v := propext Iff.rfl

/-- Logical characterization of `IsDistFallColoring`. -/
@[grind =]
lemma isDistFallColoring_iff {G : SimpleGraph V} {k : ℕ} {c : G.Coloring α} :
    IsDistFallColoring G k c ↔ ∀ v : V, ∀ a : α, ∃ u : V, c u = a ∧ G.edist v u ≤ k := Iff.rfl

/-- Upward monotonicity of `IsDistFallColoring` in the distance threshold `k`. -/
theorem IsDistFallColoring.mono_dist {G : SimpleGraph V} {k₁ k₂ : ℕ} {c : G.Coloring α}
    (hc : IsDistFallColoring G k₁ c) (hk : k₁ ≤ k₂) : IsDistFallColoring G k₂ c :=
  fun v ↦ (hc v).mono_dist hk

/-- Distance-`1` fall colorings coincide with fall colorings. -/
@[simp]
theorem isDistFallColoring_one_iff_isFallColoring (G : SimpleGraph V) (c : G.Coloring α) :
    IsDistFallColoring G 1 c ↔ IsFallColoring G c := by
  simp only [isDistFallColoring_def, isDistGood_one_iff, isFallColoring_iff]

/-- A proper coloring is distance-`k` fall iff every color class is `k`-dominating. -/
theorem isDistFallColoring_iff_forall_isDistDominatingSet (G : SimpleGraph V) (k : ℕ)
    (c : G.Coloring α) :
    IsDistFallColoring G k c ↔ ∀ a : α, G.IsDistDominatingSet k (c ⁻¹' {a}) :=
  ⟨fun h a v ↦ h v a, fun h v a ↦ h a v⟩

/-- A proper coloring is distance-`k` fall iff every color class is independent `k`-dominating. -/
theorem isDistFallColoring_iff_forall_isIndepDistDominatingSet (G : SimpleGraph V) (k : ℕ)
    (c : G.Coloring α) :
    IsDistFallColoring G k c ↔ ∀ a : α, G.IsIndepDistDominatingSet k (c ⁻¹' {a}) := by
  rw [isDistFallColoring_iff_forall_isDistDominatingSet]
  refine forall_congr' fun a ↦ ⟨fun h ↦ ⟨?_, h⟩, fun h ↦ h.isDistDominatingSet⟩
  exact c.isIndepSet_colorClass a

/-- Unbundled partition equivalence: an assignment `c : V → α` is a proper distance-`k` fall
coloring iff its color classes partition `V` into independent `k`-dominating sets. -/
theorem isProperColoring_and_isDistFall_iff_forall_isIndepDistDominatingSet (G : SimpleGraph V)
    (k : ℕ) (c : V → α) :
    ((∀ ⦃u v : V⦄, G.Adj u v → c u ≠ c v) ∧ ∀ v : V, IsDistGood G k c v) ↔
      ∀ a : α, G.IsIndepDistDominatingSet k (c ⁻¹' {a}) := by
  refine ⟨fun ⟨hprop, hgood⟩ a ↦ ⟨fun u hu v hv _ hadj ↦ ?_, fun v ↦ hgood v a⟩, fun h ↦ ?_⟩
  · exact hprop hadj (hu.trans hv.symm)
  · exact ⟨fun u v hadj heq ↦ (h (c u)).isIndepSet rfl heq.symm hadj.ne hadj, fun v a ↦ (h a).2 v⟩

/-- Reindexing colors along an equivalence preserves distance-`k` fall colorings. -/
theorem recolorOfEquiv_isDistFallColoring_iff {G : SimpleGraph V} {k : ℕ} (e : α ≃ β)
    (c : G.Coloring α) :
    IsDistFallColoring G k (G.recolorOfEquiv e c) ↔ IsDistFallColoring G k c := by
  simp only [isDistFallColoring_iff]
  refine ⟨fun h v a ↦ ?_, fun h v b ↦ ?_⟩
  · obtain ⟨u, hcu, hle⟩ := h v (e a)
    exact ⟨u, e.injective hcu, hle⟩
  · obtain ⟨u, hcu, hle⟩ := h v (e.symm b)
    exact ⟨u, by simp [hcu], hle⟩

/-- Graph isomorphisms preserve and reflect distance-`k` fall colorings. -/
theorem iso_isDistFallColoring_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k : ℕ) (c : H.Coloring α) :
    IsDistFallColoring H k c ↔ IsDistFallColoring G k (c.comp e.toHom) := by
  refine ⟨fun h v ↦ (iso_isDistGood_iff e).mp (h (e v)), fun h w ↦ ?_⟩
  simpa using (iso_isDistGood_iff e).mpr (h (e.symm w))

/-- A finite graph admitting a distance-`k` fall `r`-coloring satisfies
`r * G.indepDistDomNum k ≤ Fintype.card V`. -/
theorem IsDistFallColoring.mul_indepDistDomNum_le_card [Fintype V] {G : SimpleGraph V}
    {r k : ℕ} {c : G.Coloring (Fin r)} (hc : IsDistFallColoring G k c) :
    r * G.indepDistDomNum k ≤ Fintype.card V :=
  mul_indepDistDomNum_le_card_of_partition c
    ((isDistFallColoring_iff_forall_isIndepDistDominatingSet G k c).mp hc)

/-- A finite graph admitting a distance-`k` fall `r`-coloring (`r ≥ 1`) has an independent
`k`-dominating vertex finset `S` with `r * S.card ≤ Fintype.card V`. -/
theorem IsDistFallColoring.exists_isIndepDistDominatingSet_card_mul_le [Fintype V]
    {G : SimpleGraph V} {r k : ℕ} (hr : 0 < r) {c : G.Coloring (Fin r)}
    (hc : IsDistFallColoring G k c) :
    ∃ S : Finset V, G.IsIndepDistDominatingSet k (S : Set V) ∧ r * S.card ≤ Fintype.card V :=
  exists_isIndepDistDominatingSet_card_mul_le_of_partition hr c
    ((isDistFallColoring_iff_forall_isIndepDistDominatingSet G k c).mp hc)

/-- A graph `G` is **distance-`k` fall `r`-colorable** if it admits a proper `r`-coloring that is
distance-`k` fall. -/
def DistFallColorable (G : SimpleGraph V) (k r : ℕ) : Prop :=
  ∃ c : G.Coloring (Fin r), IsDistFallColoring G k c

/-- Definitional expansion of `DistFallColorable`. -/
lemma distFallColorable_def (G : SimpleGraph V) (k r : ℕ) :
    DistFallColorable G k r = ∃ c : G.Coloring (Fin r), IsDistFallColoring G k c :=
  propext Iff.rfl

/-- Logical characterization of `DistFallColorable`. -/
lemma distFallColorable_iff {G : SimpleGraph V} {k r : ℕ} :
    DistFallColorable G k r ↔ ∃ c : G.Coloring (Fin r), IsDistFallColoring G k c := Iff.rfl

/-- Every distance-`k` fall `r`-colorable graph is `r`-colorable. -/
theorem DistFallColorable.colorable {G : SimpleGraph V} {k r : ℕ}
    (h : DistFallColorable G k r) : G.Colorable r :=
  ⟨h.choose⟩

/-- Upward monotonicity of `DistFallColorable` in the distance threshold `k`. -/
theorem DistFallColorable.mono_dist {G : SimpleGraph V} {k₁ k₂ r : ℕ}
    (h : DistFallColorable G k₁ r) (hk : k₁ ≤ k₂) : DistFallColorable G k₂ r :=
  let ⟨c, hc⟩ := h
  ⟨c, hc.mono_dist hk⟩

/-- Graph isomorphisms preserve and reflect `DistFallColorable`. -/
theorem iso_distFallColorable_iff {G : SimpleGraph V} {H : SimpleGraph W} (e : G ≃g H)
    (k r : ℕ) : DistFallColorable G k r ↔ DistFallColorable H k r := by
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c.comp e.symm.toHom, ?_⟩, fun ⟨c, hc⟩ ↦ ⟨c.comp e.toHom, ?_⟩⟩
  · exact (iso_isDistFallColoring_iff e.symm k c).mp hc
  · exact (iso_isDistFallColoring_iff e k c).mp hc

/-- Distance-`k` fall `r`-colorability implies `r * G.indepDistDomNum k ≤ Fintype.card V`. -/
theorem DistFallColorable.mul_indepDistDomNum_le_card [Fintype V] {G : SimpleGraph V}
    {k r : ℕ} (h : DistFallColorable G k r) : r * G.indepDistDomNum k ≤ Fintype.card V :=
  let ⟨_, hc⟩ := h
  hc.mul_indepDistDomNum_le_card

/-- Distance-`k` fall `r`-colorability (`r ≥ 1`) yields an independent `k`-dominating finset `S`
with `r * S.card ≤ Fintype.card V`. -/
theorem DistFallColorable.exists_isIndepDistDominatingSet_card_mul_le [Fintype V]
    {G : SimpleGraph V} {k r : ℕ} (hr : 0 < r) (h : DistFallColorable G k r) :
    ∃ S : Finset V, G.IsIndepDistDominatingSet k (S : Set V) ∧ r * S.card ≤ Fintype.card V :=
  let ⟨_, hc⟩ := h
  hc.exists_isIndepDistDominatingSet_card_mul_le hr

end DistFallColoring

/-! ### 2. Partial Colorings and Distance-Fall Partial Colorings -/

section PartialColoring

variable {V α : Type*}

/-- A **partial coloring** of `G` with palette `α` is an assignment `c : V → Option α` such that
no edge of `G` has both endpoints colored with the same color. -/
def IsPartialColoring (G : SimpleGraph V) (c : V → Option α) : Prop :=
  ∀ ⦃u v : V⦄ ⦃a b : α⦄, G.Adj u v → c u = some a → c v = some b → a ≠ b

/-- Definitional expansion of `IsPartialColoring`. -/
lemma isPartialColoring_def (G : SimpleGraph V) (c : V → Option α) :
    IsPartialColoring G c =
      ∀ ⦃u v : V⦄ ⦃a b : α⦄, G.Adj u v → c u = some a → c v = some b → a ≠ b :=
  propext Iff.rfl

/-- Logical characterization of `IsPartialColoring`. -/
@[grind =]
lemma isPartialColoring_iff {G : SimpleGraph V} {c : V → Option α} :
    IsPartialColoring G c ↔
      ∀ ⦃u v : V⦄ ⦃a b : α⦄, G.Adj u v → c u = some a → c v = some b → a ≠ b := Iff.rfl

/-- Every total proper coloring defines a partial coloring via `some ∘ c`. -/
@[simp]
lemma isPartialColoring_some {G : SimpleGraph V} (c : G.Coloring α) :
    IsPartialColoring G (fun v ↦ some (c v)) := by
  intro u v a b hadj ha hb
  simp only [Option.some.injEq] at ha hb
  subst ha hb
  exact c.valid hadj

/-- A map `c : V → Option α` is a partial coloring of `G` iff it induces a proper coloring of the
subgraph induced on colored vertices `{v | (c v).isSome}`. -/
theorem isPartialColoring_iff_nonempty_induce (G : SimpleGraph V) (c : V → Option α) :
    IsPartialColoring G c ↔
      ∃ col : (G.induce {v : V | (c v).isSome}).Coloring α,
        ∀ v (hv : (c v).isSome), c v = some (col ⟨v, hv⟩) := by
  refine ⟨fun hc ↦ ?_, fun ⟨col, hcol⟩ u v a b hadj ha hb ↦ ?_⟩
  · refine ⟨Coloring.mk (fun v ↦ Option.get (c v.1) v.2) fun {u v} huv ↦ ?_,
      fun v hv ↦ (Option.some_get hv).symm⟩
    intro heq
    exact hc (induce_adj.mp huv) (Option.some_get u.2).symm (Option.some_get v.2).symm heq
  · have hu : (c u).isSome := by simp [ha]
    have hv : (c v).isSome := by simp [hb]
    have ha' : a = col ⟨u, hu⟩ := Option.some.inj (ha.symm.trans (hcol u hu))
    have hb' : b = col ⟨v, hv⟩ := Option.some.inj (hb.symm.trans (hcol v hv))
    rw [ha', hb']
    exact col.valid (induce_adj.mpr hadj)

/-- Updating a vertex `v` in a partial coloring to `some a` preserves `IsPartialColoring`
whenever no neighbor of `v` already has color `a`. -/
theorem isPartialColoring_update_of_forall_adj_ne [DecidableEq V] {G : SimpleGraph V}
    {c : V → Option α} (hc : IsPartialColoring G c) {v : V} {a : α}
    (hadj : ∀ w : V, G.Adj v w → c w ≠ some a) :
    IsPartialColoring G (Function.update c v (some a)) := by
  intro x y cx cy hxy hx hy
  by_cases hxv : x = v
  · subst hxv
    have hyx : y ≠ x := hxy.ne.symm
    simp only [Function.update_self, Option.some.injEq] at hx
    rw [Function.update_of_ne hyx] at hy
    subst hx
    exact fun hEq ↦ hadj y hxy (hEq ▸ hy)
  · by_cases hyv : y = v
    · subst hyv
      simp only [Function.update_self, Option.some.injEq] at hy
      rw [Function.update_of_ne hxv] at hx
      subst hy
      exact fun hEq ↦ hadj x hxy.symm (hEq ▸ hx)
    · rw [Function.update_of_ne hxv] at hx
      rw [Function.update_of_ne hyv] at hy
      exact hc hxy hx hy

/-- Under a partial coloring `c : V → Option α`, vertex `v` is **`d`-good** in `G` if every color
`a : α` appears at some colored vertex within extended distance `d` of `v`. -/
def IsDistGoodPartial (G : SimpleGraph V) (d : ℕ) (c : V → Option α) (v : V) : Prop :=
  ∀ a : α, ∃ u : V, c u = some a ∧ G.edist v u ≤ d

/-- Definitional expansion of `IsDistGoodPartial`. -/
lemma isDistGoodPartial_def (G : SimpleGraph V) (d : ℕ) (c : V → Option α) (v : V) :
    IsDistGoodPartial G d c v = ∀ a : α, ∃ u : V, c u = some a ∧ G.edist v u ≤ d :=
  propext Iff.rfl

/-- Logical characterization of `IsDistGoodPartial`. -/
@[grind =]
lemma isDistGoodPartial_iff {G : SimpleGraph V} {d : ℕ} {c : V → Option α} {v : V} :
    IsDistGoodPartial G d c v ↔ ∀ a : α, ∃ u : V, c u = some a ∧ G.edist v u ≤ d := Iff.rfl

/-- Upward monotonicity of `IsDistGoodPartial` in the distance bound `d`. -/
lemma IsDistGoodPartial.mono_dist {G : SimpleGraph V} {d₁ d₂ : ℕ} {c : V → Option α} {v : V}
    (hv : IsDistGoodPartial G d₁ c v) (hd : d₁ ≤ d₂) : IsDistGoodPartial G d₂ c v := fun a ↦
  let ⟨u, hcu, hle⟩ := hv a
  ⟨u, hcu, hle.trans (Nat.cast_le.mpr hd)⟩

/-- For total colorings, `IsDistGoodPartial` reduces to `IsDistGood`. -/
@[simp]
lemma isDistGoodPartial_comp_some_iff {G : SimpleGraph V} {d : ℕ} {c : V → α} {v : V} :
    IsDistGoodPartial G d (fun u ↦ some (c u)) v ↔ IsDistGood G d c v := by
  simp [isDistGoodPartial_iff, isDistGood_iff]

/-- A partial coloring `c : V → Option α` is **distance-`k` fall** if it is a partial proper
coloring and every vertex of `G` is within distance `k` of a vertex of every color `a : α`. -/
def IsDistFallPartialColoring (G : SimpleGraph V) (k : ℕ) (c : V → Option α) : Prop :=
  IsPartialColoring G c ∧ ∀ v : V, IsDistGoodPartial G k c v

/-- Definitional expansion of `IsDistFallPartialColoring`. -/
lemma isDistFallPartialColoring_def (G : SimpleGraph V) (k : ℕ) (c : V → Option α) :
    IsDistFallPartialColoring G k c =
      (IsPartialColoring G c ∧ ∀ v : V, IsDistGoodPartial G k c v) :=
  propext Iff.rfl

/-- Logical characterization of `IsDistFallPartialColoring`. -/
@[grind =]
lemma isDistFallPartialColoring_iff {G : SimpleGraph V} {k : ℕ} {c : V → Option α} :
    IsDistFallPartialColoring G k c ↔
      IsPartialColoring G c ∧ ∀ v : V, IsDistGoodPartial G k c v := Iff.rfl

/-- Upward monotonicity of `IsDistFallPartialColoring` in the distance bound `k`. -/
theorem IsDistFallPartialColoring.mono_dist {G : SimpleGraph V} {k₁ k₂ : ℕ}
    {c : V → Option α} (hc : IsDistFallPartialColoring G k₁ c) (hk : k₁ ≤ k₂) :
    IsDistFallPartialColoring G k₂ c :=
  ⟨hc.1, fun v ↦ (hc.2 v).mono_dist hk⟩

/-- For a total coloring `c : G.Coloring α`, distance-`k` fall partial coloring coincides with
`IsDistFallColoring`. -/
@[simp]
theorem isDistFallPartialColoring_comp_some_iff {G : SimpleGraph V} {k : ℕ} (c : G.Coloring α) :
    IsDistFallPartialColoring G k (fun v ↦ some (c v)) ↔ IsDistFallColoring G k c := by
  refine ⟨fun ⟨_, h⟩ v a ↦ ?_, fun h ↦ ⟨isPartialColoring_some c, fun v a ↦ ?_⟩⟩
  · simpa using h v a
  · simpa using h v a

/-- A finite graph admitting a partial distance-`k` fall `r`-coloring (`r ≥ 1`) has an independent
`k`-dominating vertex finset `S` with `r * S.card ≤ Fintype.card V`. -/
theorem IsDistFallPartialColoring.exists_isIndepDistDominatingSet_card_mul_le [Fintype V]
    {G : SimpleGraph V} {k r : ℕ} (hr : 0 < r) {c : V → Option (Fin r)}
    (hc : IsDistFallPartialColoring G k c) :
    ∃ S : Finset V, G.IsIndepDistDominatingSet k (S : Set V) ∧ r * S.card ≤ Fintype.card V := by
  classical
  let P : Fin r → Finset V := fun i ↦ Finset.univ.filter fun v ↦ c v = some i
  have hdisj : Pairwise fun i j ↦ Disjoint (P i) (P j) := fun i j hij ↦
    Finset.disjoint_left.mpr fun v hvi hvj ↦
      hij (Option.some.inj ((Finset.mem_filter.mp hvi).2.symm.trans (Finset.mem_filter.mp hvj).2))
  have hdom : ∀ i : Fin r, G.IsIndepDistDominatingSet k (P i : Set V) := by
    intro i
    refine ⟨fun u hu v hv _ hadj ↦ ?_, fun v ↦ ?_⟩
    · simp only [Finset.mem_coe, P, Finset.mem_filter, Finset.mem_univ, true_and] at hu hv
      exact hc.1 hadj hu hv rfl
    · obtain ⟨u, hcu, hle⟩ := hc.2 v i
      exact ⟨u, by simp [P, hcu], hle⟩
  obtain ⟨i, hPi, hcard⟩ :=
    exists_isIndepDistDominatingSet_card_mul_le_of_pairwise_disjoint hr P hdisj hdom
  exact ⟨P i, hPi, hcard⟩

/-- A finite graph admitting a partial distance-`k` fall `r`-coloring satisfies
`r * G.indepDistDomNum k ≤ Fintype.card V`. -/
theorem IsDistFallPartialColoring.mul_indepDistDomNum_le_card [Fintype V]
    {G : SimpleGraph V} {k r : ℕ} {c : V → Option (Fin r)}
    (hc : IsDistFallPartialColoring G k c) :
    r * G.indepDistDomNum k ≤ Fintype.card V := by
  rcases Nat.eq_zero_or_pos r with rfl | hr
  · simp
  · obtain ⟨S, hS, hcard⟩ := hc.exists_isIndepDistDominatingSet_card_mul_le hr
    exact (Nat.mul_le_mul_left r (indepDistDomNum_le_of_isIndepDistDominatingSet hS)).trans hcard

end PartialColoring

/-! ### 3. Introductory Results, Isolating Sets, and $5$-Cycle Obstructions -/

section Introductory

variable {V α : Type*}

/-- In any graph of extended diameter at most `d`, every surjective proper coloring is
distance-`d` fall. In particular, on a graph of diameter at most `2`, every surjective proper
coloring is distance-`2` fall. -/
theorem IsDistFallColoring.of_ediam_le_of_surjective {G : SimpleGraph V} {d : ℕ}
    (hdiam : G.ediam ≤ d) {c : G.Coloring α} (hsurj : Function.Surjective c) :
    IsDistFallColoring G d c := fun v a ↦ by
  obtain ⟨u, rfl⟩ := hsurj a
  exact ⟨u, rfl, edist_le_ediam.trans hdiam⟩

/-- In any graph of extended diameter at most `2`, every vertex lies within distance `2` of every
color realized by a proper coloring `c`. -/
theorem isDistGood_two_of_ediam_le_two_realized {G : SimpleGraph V} (hdiam : G.ediam ≤ 2)
    (c : G.Coloring α) (v : V) {a : α} (ha : a ∈ Set.range c) :
    ∃ u : V, c u = a ∧ G.edist v u ≤ 2 := by
  obtain ⟨u, rfl⟩ := ha
  exact ⟨u, rfl, edist_le_ediam.trans hdiam⟩

/-- Every `2`-coloring of a connected nontrivial graph is a fall coloring. -/
theorem isFallColoring_of_connected_of_nontrivial {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] (c : G.Coloring (Fin 2)) :
    IsFallColoring G c := by
  intro v a
  by_cases hva : c v = a
  · exact ⟨v, G.self_mem_closedNeighborSet v, hva⟩
  · obtain ⟨w, hvw⟩ := exists_ne v
    obtain ⟨p⟩ := hconn v w
    have hne : ¬ p.Nil := Walk.not_nil_of_ne hvw.symm
    refine ⟨p.snd, (mem_closedNeighborSet G v p.snd).mpr (Or.inr (p.adj_snd hne)), ?_⟩
    have hvalid := c.valid (p.adj_snd hne)
    fin_cases a <;> revert hva hvalid <;> generalize c v = cv <;> generalize c p.snd = cs <;>
      fin_cases cv <;> fin_cases cs <;> decide

/-- Any connected nontrivial bipartite graph is fall `2`-colorable (distance-`1` fall
`2`-colorable). -/
theorem distFallColorable_one_two_of_isBipartite {G : SimpleGraph V}
    (hconn : G.Connected) [Nontrivial V] (hbip : G.IsBipartite) :
    DistFallColorable G 1 2 := by
  obtain ⟨c⟩ := hbip
  exact ⟨c, (isDistFallColoring_one_iff_isFallColoring G c).mpr
    (isFallColoring_of_connected_of_nontrivial hconn c)⟩

/-- In a graph with no isolated vertices, a vertex subset `S` is isolating iff `S` is
`2`-dominating and every vertex at distance `2` from `S` has all its neighbors at distance `1`
from `S`. -/
theorem isIsolatingSet_iff_isDistDominatingSet_two_and_forall_adj_edistToSet
    {G : SimpleGraph V} {S : Set V} (hno : ∀ v : V, (G.neighborSet v).Nonempty) :
    G.IsIsolatingSet S ↔
      G.IsDistDominatingSet 2 S ∧
        ∀ v : V, G.edistToSet v S = 2 → ∀ w : V, G.Adj v w → G.edistToSet w S = 1 := by
  rw [isIsolatingSet_iff_isDistDominatingSet_two_and_isIndepSet_compl hno]
  refine and_congr_right fun hdom ↦ ⟨fun hind v hv w hvw ↦ ?_, fun h u hu v hv _ huv ↦ ?_⟩
  · have hu_not : v ∉ G.setClosedNeighborSet S := by
      intro hmem
      rcases (mem_setClosedNeighborSet G S v).mp hmem with hvs | ⟨z, hzS, hzv⟩
      · have hle : G.edistToSet v S ≤ 0 :=
          (edistToSet_le_of_mem hvs).trans_eq edist_self
        rw [hv] at hle
        exact absurd hle (by decide)
      · have hle : G.edistToSet v S ≤ 1 :=
          (edistToSet_le_of_mem hzS).trans_eq (edist_eq_one_iff_adj.mpr hzv.symm)
        rw [hv] at hle
        exact absurd hle (by decide)
    have hw_notS : w ∉ S := by
      intro hws
      have hle : G.edistToSet v S ≤ 1 :=
        (edistToSet_le_of_mem hws).trans_eq (edist_eq_one_iff_adj.mpr hvw)
      rw [hv] at hle
      exact absurd hle (by decide)
    have hw_mem : w ∈ G.setClosedNeighborSet S := by
      by_contra hwnot
      exact hind hu_not hwnot hvw.ne hvw
    refine le_antisymm ?_ ?_
    · rcases (mem_setClosedNeighborSet G S w).mp hw_mem with hws | ⟨z, hzS, hzw⟩
      · exact absurd hws hw_notS
      · exact (edistToSet_le_of_mem hzS).trans_eq (edist_eq_one_iff_adj.mpr hzw.symm)
    · refine le_edistToSet_iff.mpr fun z hzS ↦ ?_
      have hne : G.edist w z ≠ 0 := mt edist_eq_zero_iff.mp (fun heq ↦ hw_notS (heq ▸ hzS))
      exact Order.one_le_iff_pos.mpr (pos_iff_ne_zero.mpr hne)
  · have hu2 : G.edistToSet u S = 2 := by
      refine le_antisymm ((isDistDominatingSet_iff_forall_edistToSet_le G 2 S).mp hdom u) ?_
      refine le_edistToSet_iff.mpr fun z hzS ↦ ?_
      by_contra hlt
      have hlt' : G.edist u z < (1 + 1 : ℕ∞) := lt_of_not_ge hlt
      have hle1 : G.edist u z ≤ 1 := Order.le_of_lt_add_one hlt'
      rcases edist_le_one_iff_adj_or_eq.mp hle1 with hadj | rfl
      · exact hu ((mem_setClosedNeighborSet G S u).mpr (Or.inr ⟨z, hzS, hadj.symm⟩))
      · exact hu ((mem_setClosedNeighborSet G S u).mpr (Or.inl hzS))
    have hv1 : G.edistToSet v S ≤ 1 := (h u hu2 v huv).le
    have hex : ∃ z ∈ S, G.edist v z ≤ 1 := by
      by_contra hno1
      push Not at hno1
      have hge2 : (2 : ℕ∞) ≤ G.edistToSet v S :=
        le_edistToSet_iff.mpr fun z hz ↦ Order.add_one_le_of_lt (hno1 z hz)
      exact not_lt_of_ge hv1 (lt_of_lt_of_le (by decide : (1 : ℕ∞) < 2) hge2)
    obtain ⟨z, hzS, hle1⟩ := hex
    rcases edist_le_one_iff_adj_or_eq.mp hle1 with hadj | rfl
    · exact hv ((mem_setClosedNeighborSet G S v).mpr (Or.inr ⟨z, hzS, hadj.symm⟩))
    · exact hv ((mem_setClosedNeighborSet G S v).mpr (Or.inl hzS))

/-- No singleton in `C_5` is an isolating set. -/
theorem not_isIsolatingSet_singleton_cycleGraph_five (u : Fin 5) :
    ¬ (cycleGraph 5).IsIsolatingSet ({u} : Set (Fin 5)) := by
  intro hiso
  have hadj : (cycleGraph 5).Adj (u + 2) (u + 3) := by fin_cases u <;> decide
  rcases hiso hadj with h | h <;>
    · rcases (mem_setClosedNeighborSet _ _ _).mp h with hself | ⟨w, hw, hwu⟩
      · rw [Set.mem_singleton_iff] at hself
        fin_cases u <;> simp at hself
      · rw [Set.mem_singleton_iff] at hw
        rw [hw] at hwu
        fin_cases u <;> revert hwu <;> decide

/-- Every isolating set in `C_5` has cardinality at least `2`. -/
theorem two_le_card_of_isIsolatingSet_cycleGraph_five {S : Finset (Fin 5)}
    (hS : (cycleGraph 5).IsIsolatingSet (S : Set (Fin 5))) : 2 ≤ S.card := by
  by_contra hlt
  push Not at hlt
  have h1 : S.card = 0 ∨ S.card = 1 := by omega
  rcases h1 with h0 | h1
  · rw [Finset.card_eq_zero] at h0
    subst h0
    rw [Finset.coe_empty, isIsolatingSet_empty_iff] at hS
    have hadj : (cycleGraph 5).Adj 0 1 := by decide
    rw [hS] at hadj
    exact hadj
  · obtain ⟨u, hu⟩ := Finset.card_eq_one.mp h1
    subst hu
    rw [Finset.coe_singleton] at hS
    exact not_isIsolatingSet_singleton_cycleGraph_five u hS

/-- The $5$-cycle `C_5` cannot be partitioned into three (nor even admit three pairwise disjoint)
independent isolating sets. -/
theorem not_exists_partition_three_isIndepIsolatingSet_cycleGraph_five :
    ¬ ∃ P : Fin 3 → Set (Fin 5),
      (Pairwise fun i j ↦ Disjoint (P i) (P j)) ∧
        (∀ i : Fin 3, (cycleGraph 5).IsIndepIsolatingSet (P i)) := by
  classical
  rintro ⟨P, hdisj, hP⟩
  let Q : Fin 3 → Finset (Fin 5) := fun i ↦ (P i).toFinset
  have hQdisj : Pairwise fun i j ↦ Disjoint (Q i) (Q j) := fun i j hij ↦
    Finset.disjoint_coe.mp (by simpa [Q] using hdisj hij)
  have hsum : (∑ i : Fin 3, (Q i).card) ≤ Fintype.card (Fin 5) := by
    rw [← Finset.card_biUnion (fun a _ b _ hab ↦ hQdisj hab)]
    exact Finset.card_le_univ _
  have h2 : ∀ i : Fin 3, 2 ≤ (Q i).card := fun i ↦
    two_le_card_of_isIsolatingSet_cycleGraph_five (by simpa [Q] using (hP i).isIsolatingSet)
  have h6 : 6 ≤ ∑ i : Fin 3, (Q i).card := by
    calc 6 = ∑ _i : Fin 3, 2 := by simp
      _ ≤ ∑ i : Fin 3, (Q i).card := Finset.sum_le_sum fun i _ ↦ h2 i
  rw [Fintype.card_fin] at hsum
  omega

/-- The $5$-cycle `C_5` admits no fall coloring over any color type `α`. -/
theorem not_isFallColoring_cycleGraph_five {α : Type*} (c : (cycleGraph 5).Coloring α) :
    ¬ IsFallColoring (cycleGraph 5) c := by
  intro hfall
  have : Finite α := Finite.of_surjective c fun a ↦
    let ⟨u, _, hcu⟩ := hfall 0 a; ⟨u, hcu⟩
  classical
  let _ : Fintype α := Fintype.ofFinite α
  let r : ℕ := Fintype.card α
  let e : α ≃ Fin r := Fintype.equivFin α
  let c' : (cycleGraph 5).Coloring (Fin r) := (cycleGraph 5).recolorOfEquiv e c
  have hdom : ∀ i : Fin r, (cycleGraph 5).IsDominatingSet (c' ⁻¹' {i}) :=
    (isFallColoring_iff_forall_isDominatingSet _ c').mp <|
      (isDistFallColoring_one_iff_isFallColoring _ _).mp <|
        (recolorOfEquiv_isDistFallColoring_iff e c).mpr <|
          (isDistFallColoring_one_iff_isFallColoring _ _).mpr hfall
  have hr_ge3 : 3 ≤ r := by
    by_contra hlt
    have hchi : (cycleGraph 5).chromaticNumber ≤ 2 :=
      (Colorable.mono (by omega : r ≤ 2) ⟨c'⟩).chromaticNumber_le
    rw [chromaticNumber_cycleGraph_of_odd 5 (by decide) (by decide)] at hchi
    exact absurd hchi (by decide)
  have hge2 : ∀ i : Fin r, 2 ≤ (Finset.univ.filter fun v : Fin 5 ↦ c' v = i).card := fun i ↦
    two_le_card_of_isIsolatingSet_cycleGraph_five <| IsIsolatingSet.of_isDominatingSet <| by
      convert hdom i using 1; ext v; simp
  have hsum : ∑ i : Fin r, (Finset.univ.filter fun v : Fin 5 ↦ c' v = i).card = 5 := by
    simpa [Fintype.card_fin] using (Finset.card_eq_sum_card_fiberwise (f := c')
      (s := (Finset.univ : Finset (Fin 5))) (t := (Finset.univ : Finset (Fin r)))
      (fun _ _ ↦ Finset.mem_univ _)).symm
  have h2r : 2 * r ≤ ∑ i : Fin r, (Finset.univ.filter fun v : Fin 5 ↦ c' v = i).card :=
    calc 2 * r = ∑ _i : Fin r, 2 := by simp [Nat.mul_comm]
      _ ≤ ∑ i : Fin r, (Finset.univ.filter fun v : Fin 5 ↦ c' v = i).card :=
        Finset.sum_le_sum fun i _ ↦ hge2 i
  omega

/-- The $5$-cycle `C_5` admits no fall `r`-coloring for any `r : ℕ`. -/
theorem not_exists_isFallColoring_cycleGraph_five {r : ℕ} (c : (cycleGraph 5).Coloring (Fin r)) :
    ¬ IsFallColoring (cycleGraph 5) c :=
  not_isFallColoring_cycleGraph_five c

/-- Positive witness: `C_5` is distance-`2` fall `3`-colorable (with coloring `(0, 1, 2, 0, 1)`). -/
theorem distFallColorable_two_three_cycleGraph_five :
    DistFallColorable (cycleGraph 5) 2 3 := by
  let col : Fin 5 → Fin 3 := ![0, 1, 2, 0, 1]
  have hprop : ∀ {u v : Fin 5}, (cycleGraph 5).Adj u v → col u ≠ col v := by
    intro u v huv; fin_cases u <;> fin_cases v <;> revert huv <;> decide
  refine ⟨Coloring.mk col hprop, fun v a ↦ ?_⟩
  have hadj_add : ∀ x : Fin 5, (cycleGraph 5).Adj x (x + 1) := by intro x; fin_cases x <;> decide
  have hadj_sub : ∀ x : Fin 5, (cycleGraph 5).Adj x (x - 1) := by intro x; fin_cases x <;> decide
  have hed : ∀ x y : Fin 5, (cycleGraph 5).edist x y ≤ 2 := by
    intro x y
    rw [(add_sub_cancel x y).symm]
    generalize y - x = d
    fin_cases d <;> dsimp only
    · simp
    · exact (edist_eq_one_iff_adj.mpr (hadj_add x)).le.trans (by norm_num)
    · rw [(by decide : ∀ z : Fin 5, z + ⟨2, by decide⟩ = (z + 1) + 1) x]
      exact (Walk.cons (hadj_add x) (Walk.cons (hadj_add (x + 1)) Walk.nil)).edist_le
    · rw [(by decide : ∀ z : Fin 5, z + ⟨3, by decide⟩ = (z - 1) - 1) x]
      exact (Walk.cons (hadj_sub x) (Walk.cons (hadj_sub (x - 1)) Walk.nil)).edist_le
    · rw [(by decide : ∀ z : Fin 5, z + ⟨4, by decide⟩ = z - 1) x]
      exact (edist_eq_one_iff_adj.mpr (hadj_sub x)).le.trans (by norm_num)
  fin_cases a
  · exact ⟨0, rfl, hed v 0⟩
  · exact ⟨1, rfl, hed v 1⟩
  · exact ⟨2, rfl, hed v 2⟩

/-- Sharpness witness for order `≥ 3`: `K_2` is connected and `3`-colorable, yet has no
distance-`2` fall `3`-coloring. -/
theorem not_distFallColorable_two_three_top_fin_two :
    ¬ DistFallColorable (⊤ : SimpleGraph (Fin 2)) 2 3 := by
  rintro ⟨c, hc⟩
  have hsub : (Finset.univ : Finset (Fin 3)) ⊆ Finset.univ.image c := by
    intro a _
    obtain ⟨u, rfl, _⟩ := hc 0 a
    exact Finset.mem_image_of_mem c (Finset.mem_univ u)
  have hle := Finset.card_le_card hsub |>.trans Finset.card_image_le
  simp at hle

/-- Sharpness witness for connectedness: `K_1 ⊔ K_2` has order `3` and is `3`-colorable, yet
has no distance-`2` fall `3`-coloring. -/
theorem not_distFallColorable_two_three_bot_sum_top :
    ¬ DistFallColorable ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))) 2 3 := by
  rintro ⟨c, hc⟩
  let G := (⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))
  have hnot : ∀ y : Fin 1 ⊕ Fin 2, G.edist (Sum.inl 0) y ≤ 2 → y = Sum.inl 0 := by
    intro y hy
    have hne : G.edist (Sum.inl 0) y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top 2) hy
    obtain ⟨p, _⟩ := exists_walk_of_edist_ne_top hne
    rcases y with y | y
    · simp [Fin.eq_zero y]
    · exfalso
      obtain ⟨d, _, hl, hr⟩ :=
        p.exists_boundary_dart {w : Fin 1 ⊕ Fin 2 | Sum.isLeft w} rfl (by simp)
      cases hx : d.fst with
      | inl a =>
        cases hy' : d.snd with
        | inl b => simp [hy'] at hr
        | inr b =>
          have hadj := d.adj
          rw [hx, hy'] at hadj
          simp [G] at hadj
      | inr a => simp [hx] at hl
  have h1 : ∀ a : Fin 3, c (Sum.inl 0) = a := by
    intro a
    obtain ⟨u, rfl, hle⟩ := hc (Sum.inl 0) a
    rw [hnot u hle]
  have hne : (0 : Fin 3) ≠ 1 := by decide
  exact hne ((h1 0).symm.trans (h1 1))

end Introductory

end Papers.arxiv_2508_21232
