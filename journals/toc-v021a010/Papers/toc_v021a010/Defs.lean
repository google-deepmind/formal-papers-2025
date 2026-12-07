module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Subhash Khot, Dor Minzer, Muli Safra, "On
   Independent Sets, 2-to-2 Games and Grassmann Graphs", toc-v021a010, DOI:
   https://doi.org/10.4086/toc.2025.v021a010. Original paper copyright (c) the author(s),
   licensed under CC BY 3.0 (https://creativecommons.org/licenses/by/3.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/3.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import CslibFrontier.Computability.Complexity.Classes.Promise.Reduction
public import CslibFrontier.Computability.Complexity.Problems.IndependentSet
public import CslibFrontier.Computability.Complexity.Problems.VertexCover
public import CslibFrontier.Computability.PCP.Approximation.Hastad.Hardness
public import CslibFrontier.Computability.PCP.Approximation.LabelCover
public import CslibFrontier.Computability.PCP.Encoded.Basic
public import CslibFrontier.Computability.PCP.Encoded.Encoding
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.Order.Filter.AtTopBot.Defs
public import Mathlib.Topology.Order.Basic

import Mathlib.Combinatorics.SimpleGraph.Maps
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
import Mathlib.LinearAlgebra.FiniteDimensional.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Core Definitions for "On Independent Sets, 2-to-2 Games and Grassmann Graphs"

Core definitions for the formalization of Khot, Minzer, and Safra,
*On Independent Sets, 2-to-2 Games and Grassmann Graphs*, Theory of Computing 21(10), 2025
(`doi:10.4086/toc.2025.v021a010`):

- Section 1.1: `GapIS` ($\mathrm{GapIS}(\alpha, \beta)$ on `Cslib.Complexity.Graph`).
- Section 1.2: `IsDToDRel` (Def 1.1), `IsDToDGame`, `DToDConjecture` (Conj 1.3),
  `IsTransitiveTwoToTwo` (Def 1.4), `HasJDColoring` (Def 1.5), `GapTransitiveTwoToTwo`, and
  `TransitiveTwoToTwoConjecture` (Conj 1.6), alongside `Cslib.Complexity.UniqueGamesConjecture`
  (Conj 1.2).
- Section 1.3 & Section 3: `IsRegularThreeLin` and `GapRegularThreeLin` on `Cslib.Logic.PL.CSP`.
- Section 2: `GrassmannVertex`, `grassmannGraph`, `density` (Def 2.3), `zoomSet` (§2.2.2),
  `IsGrassmannJDAssignment` (Def 2.4), `MainHypothesis` (Hyp 2.5), `ConnectedComponentConjecture`
  (Hyp 2.7), `graphNeighborhood` (Def 2.8), `IsSmallSetVertexExpander` (Def 2.9),
  `SmallSetExpanderConjecture` (Hyp 2.10), `SideCondition` / `RespectsSideCondition` /
  `IsGrassmannJDAssignmentWithSide` (Def 2.11), and `SideConditionConjecture` (Hyp 2.12).
-/

public section

namespace Papers.toc_v021a010

open Finset Filter
open Cslib.Complexity Cslib.Logic.PL Cslib.PCP Cslib.PCP.Encoded
open scoped Topology

/-! ### Section 1.1: Gap Independent Set -/

/-- The promise gap problem `GapIS α β` (§1.1): given a nonempty graph `G` on `n` distinct declared
vertices, distinguish whether `G` has an independent set of size at least `α * n` (`yes`) or every
independent set has size at most `β * n` (`no`, when `β < α`). -/
@[expose] noncomputable def GapIS (α β : ℝ) : PromiseProblem Cslib.Complexity.Graph where
  yes := {G | 0 < G.vertices.toFinset.card ∧ α * G.vertices.toFinset.card ≤ G.indepNum}
  no := {G | β < α ∧ 0 < G.vertices.toFinset.card ∧ (G.indepNum : ℝ) ≤ β * G.vertices.toFinset.card}
  disjoint := Set.disjoint_left.2 fun G hyes hno => by
    have hpos : (0 : ℝ) < G.vertices.toFinset.card := by exact_mod_cast hyes.1
    nlinarith [hyes.2, hno.1, hno.2.2]

/-- Membership in the yes-instances of `GapIS α β`. -/
theorem mem_yes_GapIS {α β : ℝ} {G : Cslib.Complexity.Graph} :
    G ∈ (GapIS α β).yes ↔
      0 < G.vertices.toFinset.card ∧ α * G.vertices.toFinset.card ≤ G.indepNum :=
  Iff.rfl

/-- Membership in the no-instances of `GapIS α β`. -/
theorem mem_no_GapIS {α β : ℝ} {G : Cslib.Complexity.Graph} :
    G ∈ (GapIS α β).no ↔
      β < α ∧ 0 < G.vertices.toFinset.card ∧ (G.indepNum : ℝ) ≤ β * G.vertices.toFinset.card :=
  Iff.rfl

/-! ### Section 1.2: `d`-to-`d` Games, Transitive 2-to-2 Games, and `(j, δ)`-Colorings -/

/-- A binary constraint `Φ : Σ → Σ → Bool` is a **`d`-to-`d` constraint** (Definition 1.1) if
`1 ≤ d` and there exist partitions of `Σ` into `r` blocks of size `d` (encoded as maps
`π₁, π₂ : Σ → Fin r` with every fiber of cardinality `d`) such that
`Φ a b = true ↔ π₁ a = π₂ b`. -/
@[expose] def IsDToDRel {α : Type*} [Fintype α] (d : ℕ) (Φ : α → α → Bool) : Prop :=
  1 ≤ d ∧ ∃ (r : ℕ) (π₁ π₂ : α → Fin r),
    (∀ i, (Finset.univ.filter fun a => π₁ a = i).card = d) ∧
    (∀ i, (Finset.univ.filter fun b => π₂ b = i).card = d) ∧
    ∀ a b, Φ a b = true ↔ π₁ a = π₂ b

/-- Counting true pairs of a `d`-to-`d` relation: there are exactly `d * Fintype.card α` accepted
pairs. -/
theorem card_filter_eq_of_isDToDRel {α : Type*} [Fintype α] {d : ℕ} {Φ : α → α → Bool}
    (h : IsDToDRel d Φ) :
    (Finset.univ.filter fun p : α × α => Φ p.1 p.2 = true).card = d * Fintype.card α := by
  classical
  obtain ⟨_, r, π₁, π₂, h₁, h₂, hΦ⟩ := h
  have hsum :
      (Finset.univ.filter fun p : α × α => Φ p.1 p.2 = true).card =
        ∑ a : α, (Finset.univ.filter fun b : α => π₂ b = π₁ a).card := by
    rw [Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.card_filter]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [hΦ a b, eq_comm]
  rw [hsum]
  simp [h₂, Finset.sum_const, smul_eq_mul, mul_comm]

/-- A `1`-to-`1` relation and a `2`-to-`2` relation are mutually exclusive on any nonempty
alphabet. -/
theorem not_isDToDRel_one_and_two {α : Type*} [Fintype α] [Nonempty α] {Φ : α → α → Bool}
    (h₁ : IsDToDRel 1 Φ) (h₂ : IsDToDRel 2 Φ) : False := by
  have hc₁ := card_filter_eq_of_isDToDRel h₁
  have hc₂ := card_filter_eq_of_isDToDRel h₂
  have hpos : 0 < Fintype.card α := Fintype.card_pos
  omega

/-- A constraint is `1`-to-`1` if and only if it is the graph of a bijection `e : α ≃ α`. -/
theorem isDToDRel_one_iff {α : Type*} [Fintype α] {Φ : α → α → Bool} :
    IsDToDRel 1 Φ ↔ ∃ e : α ≃ α, ∀ a b, Φ a b = true ↔ e a = b := by
  classical
  constructor
  · rintro ⟨_, r, π₁, π₂, h₁, h₂, hΦ⟩
    have hbij₁ : Function.Bijective π₁ := by
      constructor
      · intro a₁ a₂ heq
        have hcard := h₁ (π₁ a₁)
        rw [Finset.card_eq_one] at hcard
        obtain ⟨x, hx⟩ := hcard
        have ha₁ : a₁ ∈ Finset.univ.filter (fun a => π₁ a = π₁ a₁) := by simp
        have ha₂ : a₂ ∈ Finset.univ.filter (fun a => π₁ a = π₁ a₁) := by simp [heq]
        rw [hx, Finset.mem_singleton] at ha₁ ha₂
        exact ha₁.trans ha₂.symm
      · intro i
        have hcard := h₁ i
        have hne : (Finset.univ.filter fun a => π₁ a = i).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨a, ha⟩ := hne
        exact ⟨a, (Finset.mem_filter.mp ha).2⟩
    have hbij₂ : Function.Bijective π₂ := by
      constructor
      · intro b₁ b₂ heq
        have hcard := h₂ (π₂ b₁)
        rw [Finset.card_eq_one] at hcard
        obtain ⟨x, hx⟩ := hcard
        have hb₁ : b₁ ∈ Finset.univ.filter (fun b => π₂ b = π₂ b₁) := by simp
        have hb₂ : b₂ ∈ Finset.univ.filter (fun b => π₂ b = π₂ b₁) := by simp [heq]
        rw [hx, Finset.mem_singleton] at hb₁ hb₂
        exact hb₁.trans hb₂.symm
      · intro i
        have hcard := h₂ i
        have hne : (Finset.univ.filter fun b => π₂ b = i).Nonempty :=
          Finset.card_pos.mp (by omega)
        obtain ⟨b, hb⟩ := hne
        exact ⟨b, (Finset.mem_filter.mp hb).2⟩
    let e₁ : α ≃ Fin r := Equiv.ofBijective π₁ hbij₁
    let e₂ : α ≃ Fin r := Equiv.ofBijective π₂ hbij₂
    refine ⟨e₁.trans e₂.symm, fun a b => ?_⟩
    rw [hΦ a b, Equiv.trans_apply]
    constructor
    · intro h
      exact (e₂.symm_apply_eq).2 h
    · intro h
      exact (e₂.symm_apply_eq).1 h
  · rintro ⟨e, he⟩
    let eFin : α ≃ Fin (Fintype.card α) := Fintype.equivFin α
    refine ⟨le_rfl, Fintype.card α, eFin ∘ e, eFin, ?_, ?_, fun a b => ?_⟩
    · intro i
      have : (Finset.univ.filter fun a : α => (eFin ∘ e) a = i) = {e.symm (eFin.symm i)} := by
        ext a
        simp [Function.comp_apply, ← Equiv.eq_symm_apply]
      rw [this, Finset.card_singleton]
    · intro i
      have : (Finset.univ.filter fun b : α => eFin b = i) = {eFin.symm i} := by
        ext b
        simp [← Equiv.eq_symm_apply]
      rw [this, Finset.card_singleton]
    · simp [he, Function.comp_apply]

/-- The transpose of a `d`-to-`d` relation is `d`-to-`d`. -/
theorem IsDToDRel.symm {α : Type*} [Fintype α] {d : ℕ} {Φ : α → α → Bool}
    (h : IsDToDRel d Φ) : IsDToDRel d (fun a b => Φ b a) := by
  obtain ⟨hd, r, π₁, π₂, h₁, h₂, hΦ⟩ := h
  exact ⟨hd, r, π₂, π₁, h₂, h₁, fun a b => by rw [hΦ b a, eq_comm]⟩

/-- A `d`-to-`d` game (Definition 1.1): every edge constraint is `d`-to-`d`. -/
@[expose] def IsDToDGame {L : ℕ} (d : ℕ) (g : Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool)) :
    Prop :=
  g.WellFormed ∧ ∀ e ∈ g.edges, IsDToDRel d e.constraint

/-- Gap `d`-to-`d` game problem with perfect completeness and soundness `δ` (Conjecture 1.3). -/
@[expose] noncomputable def GapDToDGame (L d : ℕ) (δ : ℝ) :
    PromiseProblem (Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool)) :=
  (PromiseProblem.gapMax (fun g => 1 - (g.toGraph id).unsatVal) (fun _ => 1)
    (fun _ => δ)).restrict {g | IsDToDGame d g}

/-- The **`d`-to-`d` Conjecture** (Conjecture 1.3): for every integer `d ≥ 2` and every `δ > 0`,
for sufficiently large alphabet size `L`, distinguishing satisfiable `d`-to-`d` games from those
where no coloring satisfies more than a `δ` fraction of constraints is NP-hard. -/
@[expose] def DToDConjecture : Prop :=
  ∀ d : ℕ, 2 ≤ d → ∀ δ : ℝ, 0 < δ → δ < 1 →
    ∃ L₀ : ℕ, ∀ L ≥ L₀, d ∣ L →
      PromiseProblem.NPHard (Cslib.PCP.Encoded.Graph.encoding encConstraintTable)
        (GapDToDGame L d δ)

/-- The **Unique Games Conjecture** (Conjecture 1.2), directly referencing
`Cslib.Complexity.UniqueGamesConjecture`. -/
abbrev UniqueGamesConjecturePaper : Prop :=
  Cslib.Complexity.UniqueGamesConjecture

/-- A **Transitive 2-to-2 Game** (Definition 1.4): a well-formed constraint graph where each
directed pair has a unique constraint (either `1`-to-`1` or `2`-to-`2`), edges are symmetric with
transposed constraints, and composing a `1`-to-`1` constraint `(u, v)` with any constraint `(v, w)`
yields a constraint `(u, w)` of the same type (`1`-to-`1` or `2`-to-`2`) containing their relational
composition. -/
structure IsTransitiveTwoToTwo {L : ℕ}
    (g : Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool)) : Prop where
  /-- All edge endpoints are strictly below `g.vertices`. -/
  wellFormed : g.WellFormed
  /-- Each directed pair `(u, v)` carries at most one constraint relation. -/
  unique_constraint :
    ∀ e₁ ∈ g.edges, ∀ e₂ ∈ g.edges, e₁.src = e₂.src → e₁.dst = e₂.dst →
      e₁.constraint = e₂.constraint
  /-- Every edge constraint is `1`-to-`1` or `2`-to-`2`. -/
  one_or_two : ∀ e ∈ g.edges, IsDToDRel 1 e.constraint ∨ IsDToDRel 2 e.constraint
  /-- Every edge has a converse edge with transposed constraint. -/
  symm_edges : ∀ e ∈ g.edges, ∃ e' ∈ g.edges,
    e'.src = e.dst ∧ e'.dst = e.src ∧ ∀ a b, e'.constraint a b = e.constraint b a
  /-- Transitivity of `1`-to-`1` constraints with arbitrary constraints. -/
  trans_edges : ∀ e₁ ∈ g.edges, ∀ e₂ ∈ g.edges,
    e₁.dst = e₂.src → IsDToDRel 1 e₁.constraint →
    ∃ e₃ ∈ g.edges, e₃.src = e₁.src ∧ e₃.dst = e₂.dst ∧
      (IsDToDRel 1 e₃.constraint ↔ IsDToDRel 1 e₂.constraint) ∧
      (IsDToDRel 2 e₃.constraint ↔ IsDToDRel 2 e₂.constraint) ∧
      ∀ a b c, e₁.constraint a b = true → e₂.constraint b c = true →
        e₃.constraint a c = true

/-- A **`(j, δ)`-coloring** of a Transitive 2-to-2 Game `g` (Definition 1.5): a vertex subset
`X ⊆ Fin g.vertices` of size `≥ δ * g.vertices` and an assignment
`A : Fin g.vertices → Finset (Fin L)` of `j`-element color lists to vertices in `X` satisfying every
`2`-to-`2` constraint inside `X` by at least one consistent pair and preserving every `1`-to-`1`
constraint inside `X` exactly. -/
@[expose] def HasJDColoring {L : ℕ} (g : Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool))
    (j : ℕ) (δ : ℝ) : Prop :=
  ∃ (X : Finset (Fin g.vertices)) (A : Fin g.vertices → Finset (Fin L)),
    δ * (g.vertices : ℝ) ≤ (X.card : ℝ) ∧
    (∀ u ∈ X, (A u).card = j) ∧
    ∀ e ∈ g.edges, ∀ (hu : e.src < g.vertices) (hv : e.dst < g.vertices),
      (⟨e.src, hu⟩ : Fin g.vertices) ∈ X → (⟨e.dst, hv⟩ : Fin g.vertices) ∈ X →
      (IsDToDRel 2 e.constraint →
        ∃ a ∈ A ⟨e.src, hu⟩, ∃ b ∈ A ⟨e.dst, hv⟩, e.constraint a b = true) ∧
      (IsDToDRel 1 e.constraint →
        ∀ a b, e.constraint a b = true →
          (a ∈ A ⟨e.src, hu⟩ ↔ b ∈ A ⟨e.dst, hv⟩))

/-- Extending a `(1, δ₁)`-coloring of a Transitive 2-to-2 Game to a `(j, δ₂)`-coloring whenever
`δ₂ ≤ δ₁` and `1 ≤ j ≤ L` (padding each `1`-to-`1` equivalence class consistently). -/
theorem HasJDColoring.of_one_coloring {L j : ℕ} {δ₁ δ₂ : ℝ}
    {g : Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool)}
    (hg : IsTransitiveTwoToTwo g) (hj1 : 1 ≤ j) (hjL : j ≤ L) (hδ : δ₂ ≤ δ₁)
    (hcol : HasJDColoring g 1 δ₁) : HasJDColoring g j δ₂ := by
  classical
  obtain ⟨X, A, hXcard, hAcard, hAsat⟩ := hcol
  -- Equivalence relation on `Fin g.vertices`: equal or linked by a 1-to-1 edge.
  let rel : Fin g.vertices → Fin g.vertices → Prop := fun u v =>
    u = v ∨ ∃ e ∈ g.edges, e.src = u.1 ∧ e.dst = v.1 ∧ IsDToDRel 1 e.constraint
  have hrefl : ∀ u, rel u u := fun u => Or.inl rfl
  have hsymm : ∀ u v, rel u v → rel v u := by
    rintro u v (rfl | ⟨e, he, hsrc, hdst, h1⟩)
    · exact Or.inl rfl
    · obtain ⟨e', he', hsrc', hdst', hcon⟩ := hg.symm_edges e he
      refine Or.inr ⟨e', he', by omega, by omega, ?_⟩
      have hfun : e'.constraint = fun a b => e.constraint b a := funext fun a => funext (hcon a)
      rw [hfun]
      exact h1.symm
  have htrans : ∀ u v w, rel u v → rel v w → rel u w := by
    rintro u v w (rfl | ⟨e₁, he₁, hs₁, hd₁, h1₁⟩) hvw
    · exact hvw
    · rcases hvw with rfl | ⟨e₂, he₂, hs₂, hd₂, h1₂⟩
      · exact Or.inr ⟨e₁, he₁, hs₁, hd₁, h1₁⟩
      · obtain ⟨e₃, he₃, hs₃, hd₃, hiff₁, _, _⟩ :=
          hg.trans_edges e₁ he₁ e₂ he₂ (by omega) h1₁
        exact Or.inr ⟨e₃, he₃, by omega, by omega, hiff₁.mpr h1₂⟩
  -- For each vertex `u`, choose a canonical representative `rep u` in its `rel`-class,
  -- preferring an element of `X` if one exists.
  let cls (u : Fin g.vertices) : Finset (Fin g.vertices) :=
    Finset.univ.filter fun v => rel u v
  have hmem_cls (u : Fin g.vertices) : u ∈ cls u :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hrefl u⟩
  have hcls_eq {u v : Fin g.vertices} (huv : rel u v) : cls u = cls v := by
    ext w
    simp only [cls, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun huw => htrans v u w (hsymm u v huv) huw, fun hvw => htrans u v w huv hvw⟩
  let rep (u : Fin g.vertices) : Fin g.vertices :=
    (cls u).min' ⟨u, hmem_cls u⟩
  have hrep_eq {u v : Fin g.vertices} (huv : rel u v) : rep u = rep v := by
    simp only [rep, hcls_eq huv]
  have hrel_rep (u : Fin g.vertices) : rel (rep u) u := by
    have hmem : rep u ∈ cls u := Finset.min'_mem _ _
    exact hsymm u (rep u) (Finset.mem_filter.mp hmem).2
  -- Bijection associated to any `rel u v`.
  have hex_bij : ∀ u v, rel u v →
      ∃ e : Fin L ≃ Fin L,
        (∀ ed ∈ g.edges, ed.src = u.1 → ed.dst = v.1 → IsDToDRel 1 ed.constraint →
          ∀ a b, ed.constraint a b = true ↔ e a = b) ∧
        (u ∈ X → v ∈ X → ∀ a, a ∈ A u ↔ e a ∈ A v) := by
    intro u v huv
    by_cases h1edge : ∃ ed ∈ g.edges, ed.src = u.1 ∧ ed.dst = v.1 ∧ IsDToDRel 1 ed.constraint
    · obtain ⟨ed, hed, hs, hd, h1⟩ := h1edge
      obtain ⟨e, he⟩ := isDToDRel_one_iff.mp h1
      refine ⟨e, ?_, ?_⟩
      · intro ed' hed' hs' hd' _ a b
        rw [hg.unique_constraint ed' hed' ed hed (hs'.trans hs.symm) (hd'.trans hd.symm)]
        exact he a b
      · intro hu hv a
        have hsat := (hAsat ed hed (hs ▸ u.2) (hd ▸ v.2) (by simpa [Fin.ext_iff, hs] using hu)
          (by simpa [Fin.ext_iff, hd] using hv)).2 h1 a (e a) ((he a (e a)).mpr rfl)
        simpa [Fin.ext_iff, hs, hd] using hsat
    · rcases huv with rfl | h'
      · refine ⟨Equiv.refl (Fin L), ?_, fun _ _ _ => Iff.rfl⟩
        intro ed hed hs hd h1
        exact absurd ⟨ed, hed, hs, hd, h1⟩ h1edge
      · exact absurd h' h1edge
  -- For each class representative `r`, pick a `j`-element superset of `A r` (if `r ∈ X`, else any).
  have hpad : ∀ r : Fin g.vertices,
      ∃ S : Finset (Fin L), S.card = j ∧ (r ∈ X → A r ⊆ S) := by
    intro r
    by_cases hr : r ∈ X
    · have hle : (A r).card ≤ j := by rw [hAcard r hr]; exact hj1
      have hjdiff : j - (A r).card ≤ ((Finset.univ : Finset (Fin L)) \ A r).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin]
        omega
      obtain ⟨T, hTsub, hTcard⟩ := Finset.exists_subset_card_eq hjdiff
      have hdisj : Disjoint (A r) T :=
        Finset.disjoint_sdiff.mono_right hTsub
      refine ⟨A r ∪ T, ?_, fun _ => Finset.subset_union_left⟩
      rw [Finset.card_union_of_disjoint hdisj, hTcard]
      omega
    · obtain ⟨S, _, hScard⟩ := Finset.exists_subset_card_eq (s := (Finset.univ : Finset (Fin L)))
        (by simpa using hjL)
      exact ⟨S, hScard, fun h => absurd h hr⟩
  let baseSet (r : Fin g.vertices) : Finset (Fin L) := (hpad r).choose
  have hbaseCard (r : Fin g.vertices) : (baseSet r).card = j := (hpad r).choose_spec.1
  have hbaseSub (r : Fin g.vertices) (hr : r ∈ X) : A r ⊆ baseSet r := (hpad r).choose_spec.2 hr
  -- Note: if `u ∈ X` and `rep u ∉ X`, we instead anchor `baseSet` at an arbitrary `x ∈ cls u ∩ X`.
  let xRep (u : Fin g.vertices) : Fin g.vertices :=
    if h : (cls u ∩ X).Nonempty then (cls u ∩ X).min' h else rep u
  have hxRep_eq {u v : Fin g.vertices} (huv : rel u v) : xRep u = xRep v := by
    simp only [xRep, hcls_eq huv, hrep_eq huv]
  have hxRep_rel (u : Fin g.vertices) : rel (xRep u) u := by
    by_cases h : (cls u ∩ X).Nonempty
    · simp only [xRep, h, ↓reduceDIte]
      have hm := Finset.min'_mem (cls u ∩ X) h
      exact hsymm u _ (Finset.mem_filter.mp (Finset.mem_inter.mp hm).1).2
    · simp only [xRep, h, ↓reduceDIte]
      exact hrel_rep u
  have hxRep_mem_X {u : Fin g.vertices} (hu : u ∈ X) : xRep u ∈ X := by
    have hne : (cls u ∩ X).Nonempty := ⟨u, Finset.mem_inter.mpr ⟨hmem_cls u, hu⟩⟩
    simp only [xRep, hne, ↓reduceDIte]
    exact (Finset.mem_inter.mp (Finset.min'_mem _ hne)).2
  let bij (u : Fin g.vertices) : Fin L ≃ Fin L := (hex_bij (xRep u) u (hxRep_rel u)).choose
  have hbij_spec (u : Fin g.vertices) := (hex_bij (xRep u) u (hxRep_rel u)).choose_spec
  let B (u : Fin g.vertices) : Finset (Fin L) := (baseSet (xRep u)).image (bij u)
  refine ⟨X, B, ?_, ?_, ?_⟩
  · have hnn : (0 : ℝ) ≤ g.vertices := Nat.cast_nonneg _
    exact (mul_le_mul_of_nonneg_right hδ hnn).trans hXcard
  · intro u _
    rw [Finset.card_image_of_injective _ (bij u).injective, hbaseCard]
  · intro e he hu hv huX hvX
    let u : Fin g.vertices := ⟨e.src, hu⟩
    let v : Fin g.vertices := ⟨e.dst, hv⟩
    have hAu_sub : A u ⊆ B u := by
      intro a ha
      have hruX : xRep u ∈ X := hxRep_mem_X huX
      have hpre : (bij u).symm a ∈ A (xRep u) := by
        have := (hbij_spec u).2 hruX huX ((bij u).symm a)
        exact this.mpr (by simpa [bij] using ha)
      exact Finset.mem_image.mpr ⟨(bij u).symm a, hbaseSub (xRep u) hruX hpre, by simp⟩
    have hAv_sub : A v ⊆ B v := by
      intro b hb
      have hrvX : xRep v ∈ X := hxRep_mem_X hvX
      have hpre : (bij v).symm b ∈ A (xRep v) := by
        have := (hbij_spec v).2 hrvX hvX ((bij v).symm b)
        exact this.mpr (by simpa [bij] using hb)
      exact Finset.mem_image.mpr ⟨(bij v).symm b, hbaseSub (xRep v) hrvX hpre, by simp⟩
    constructor
    · intro h2
      obtain ⟨a, ha, b, hb, hab⟩ := (hAsat e he hu hv huX hvX).1 h2
      exact ⟨a, hAu_sub ha, b, hAv_sub hb, hab⟩
    · intro h1 a b hab
      have huv : rel u v := Or.inr ⟨e, he, rfl, rfl, h1⟩
      have hreq : xRep u = xRep v := hxRep_eq huv
      -- Show `bij v ((bij u).symm a) = b` via transitivity on `(xRep u, u, v)`.
      have hcomp : ∀ x : Fin L, e.constraint (bij u x) (bij v x) = true := by
        intro x
        by_cases hru_eq : xRep u = u
        · -- `xRep u = u`, so `bij u` is either `id` or a self-loop 1-to-1 bijection.
          by_cases hloop : ∃ ed ∈ g.edges, ed.src = u.1 ∧ ed.dst = u.1 ∧ IsDToDRel 1 ed.constraint
          · obtain ⟨ed, hed, hs, hd, h1ed⟩ := hloop
            have htr' : e.constraint x (bij v x) = true := by
              have h1v := (hbij_spec v).1 e he (by rw [← hreq, hru_eq]) rfl h1 x (bij v x)
              exact h1v.mpr rfl
            obtain ⟨e', he', hs', hd', hcon'⟩ := hg.symm_edges e he
            have h1e' : IsDToDRel 1 e'.constraint := by
              have hfun : e'.constraint = fun p q => e.constraint q p :=
                funext fun p => funext (hcon' p)
              rw [hfun]; exact h1.symm
            obtain ⟨e₀, he₀, hs₀, hd₀, _, _, htr₀⟩ :=
              hg.trans_edges e he e' he' hs'.symm h1
            have he₀_eq := hg.unique_constraint e₀ he₀ ed hed (hs₀.trans hs.symm)
              ((hd₀.trans hd').trans hd.symm)
            obtain ⟨e_bij, he_bij⟩ := isDToDRel_one_iff.mp h1
            have hloop_id : ∀ z, ed.constraint z z = true := fun z => by
              have h1z : e.constraint z (e_bij z) = true := (he_bij z (e_bij z)).mpr rfl
              have h2z : e'.constraint (e_bij z) z = true := by rw [hcon']; exact h1z
              rw [← he₀_eq]; exact htr₀ z (e_bij z) z h1z h2z
            have hbij_u_eq : bij u x = x := by
              have := (hbij_spec u).1 ed hed (by rw [hru_eq, hs]) hd h1ed x x
              exact this.mp (hloop_id x)
            rw [hbij_u_eq]
            exact htr'
          · obtain ⟨e', he', hs', hd', hcon'⟩ := hg.symm_edges e he
            have h1e' : IsDToDRel 1 e'.constraint := by
              have hfun : e'.constraint = fun p q => e.constraint q p :=
                funext fun p => funext (hcon' p)
              rw [hfun]; exact h1.symm
            obtain ⟨e₀, he₀, hs₀, hd₀, h1₀, _, _⟩ :=
              hg.trans_edges e he e' he' hs'.symm h1
            exact absurd ⟨e₀, he₀, hs₀, hd₀.trans hd', h1₀.mpr h1e'⟩ hloop
        · -- `xRep u ≠ u`, so `rel (xRep u) u` gives a 1-to-1 edge `e₁` from `xRep u` to `u`.
          rcases hxRep_rel u with hEq | ⟨e₁, he₁, hs₁, hd₁, h1₁⟩
          · exact absurd hEq hru_eq
          · have he₁x : e₁.constraint x (bij u x) = true :=
              ((hbij_spec u).1 e₁ he₁ hs₁ hd₁ h1₁ x (bij u x)).mpr rfl
            obtain ⟨e₃, he₃, hs₃, hd₃, h1₃, _, htr₃⟩ :=
              hg.trans_edges e₁ he₁ e he hd₁ h1₁
            have he₃_1 : IsDToDRel 1 e₃.constraint := h1₃.mpr h1
            have he₃x : e₃.constraint x (bij v x) = true :=
              ((hbij_spec v).1 e₃ he₃ (by rw [← hreq, hs₃, hs₁]) hd₃ he₃_1 x (bij v x)).mpr rfl
            obtain ⟨e_bij, he_bij⟩ := isDToDRel_one_iff.mp h1
            have htr_eb : e₃.constraint x (e_bij (bij u x)) = true :=
              htr₃ x (bij u x) (e_bij (bij u x)) he₁x ((he_bij _ _).mpr rfl)
            obtain ⟨e₃_bij, he₃_bij⟩ := isDToDRel_one_iff.mp he₃_1
            have hbv : bij v x = e_bij (bij u x) := by
              rw [← (he₃_bij x (bij v x)).mp he₃x, (he₃_bij x _).mp htr_eb]
            rw [hbv]
            exact (he_bij _ _).mpr rfl
      obtain ⟨e_bij, he_bij⟩ := isDToDRel_one_iff.mp h1
      have hba : e_bij a = b := (he_bij a b).mp hab
      have hbij_eq : ∀ x, e_bij (bij u x) = bij v x := fun x => (he_bij _ _).mp (hcomp x)
      simp only [B, Finset.mem_image]
      constructor
      · rintro ⟨x, hx, hxa⟩
        refine ⟨x, hreq ▸ hx, ?_⟩
        rw [← hba, ← hxa, hbij_eq]
      · rintro ⟨x, hx, hxb⟩
        refine ⟨x, hreq.symm ▸ hx, ?_⟩
        apply e_bij.injective
        rw [hbij_eq, hxb, hba]

/-- The promise gap problem `GapTransitiveTwoToTwo L j δ` (Conjecture 1.6): distinguish Transitive
2-to-2 Games over alphabet `Fin L` having a `(1, 1 - δ)`-coloring (`yes`) from those having no
`(j, δ)`-coloring (`no`, for `1 ≤ j ≤ L` and `0 < δ ≤ 1/2`). -/
@[expose] def GapTransitiveTwoToTwo (L j : ℕ) (δ : ℝ) :
    PromiseProblem (Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool)) where
  yes := {g | IsTransitiveTwoToTwo g ∧ 0 < g.vertices ∧ HasJDColoring g 1 (1 - δ)}
  no := {g | IsTransitiveTwoToTwo g ∧ 0 < g.vertices ∧ 1 ≤ j ∧ j ≤ L ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
    ¬ HasJDColoring g j δ}
  disjoint := Set.disjoint_left.2 fun g hyes hno =>
    hno.2.2.2.2.2.2 (hyes.2.2.of_one_coloring hyes.1 hno.2.2.1 hno.2.2.2.1
      (by linarith [hno.2.2.2.2.2.1]))

/-- Membership in the yes-instances of `GapTransitiveTwoToTwo L j δ`. -/
theorem mem_yes_GapTransitiveTwoToTwo {L j : ℕ} {δ : ℝ}
    {g : Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool)} :
    g ∈ (GapTransitiveTwoToTwo L j δ).yes ↔
      IsTransitiveTwoToTwo g ∧ 0 < g.vertices ∧ HasJDColoring g 1 (1 - δ) :=
  Iff.rfl

/-- Membership in the no-instances of `GapTransitiveTwoToTwo L j δ`. -/
theorem mem_no_GapTransitiveTwoToTwo {L j : ℕ} {δ : ℝ}
    {g : Cslib.PCP.Encoded.Graph (Fin L → Fin L → Bool)} :
    g ∈ (GapTransitiveTwoToTwo L j δ).no ↔
      IsTransitiveTwoToTwo g ∧ 0 < g.vertices ∧ 1 ≤ j ∧ j ≤ L ∧ 0 < δ ∧ δ ≤ 1 / 2 ∧
        ¬ HasJDColoring g j δ :=
  Iff.rfl

/-- **Conjecture 1.6** (Transitive 2-to-2 Games Conjecture with non-standard soundness): for every
`δ ∈ (0, 1/2]` and positive integer `j ≥ 1`, for arbitrarily large alphabet sizes `L`,
`GapTransitiveTwoToTwo L j δ` is NP-hard. -/
@[expose] def TransitiveTwoToTwoConjecture : Prop :=
  ∀ δ : ℝ, 0 < δ → δ ≤ 1 / 2 → ∀ j : ℕ, 1 ≤ j →
    ∀ L₀ : ℕ, ∃ L ≥ L₀,
      PromiseProblem.NPHard (Cslib.PCP.Encoded.Graph.encoding encConstraintTable)
        (GapTransitiveTwoToTwo L j δ)

/-! ### Section 1.3 & Section 3: Regular 3-Lin -/

/-- A 3-Lin instance `F : CSP Bool ℕ` (under `CSP.paritySem`) is **`d`-regular** (§1.3, §3;
default `d = 5`) if:
1. every equation contains exactly 3 distinct variables;
2. every variable appearing in `F` occurs in exactly `d` equations of `F`;
3. any two distinct equations in `F` (at distinct list indices) share at most one variable. -/
@[expose] def IsRegularThreeLin (d : ℕ) (F : CSP Bool ℕ) : Prop :=
  (∀ e ∈ F, e.scope.length = 3 ∧ e.scope.Nodup) ∧
  (∀ v ∈ F.vars, F.vars.count v = d) ∧
  (∀ i j : Fin F.length, i ≠ j →
    ((F.get i).scope.toFinset ∩ (F.get j).scope.toFinset).card ≤ 1)

/-- The promise gap problem `GapRegularThreeLin d c s` on `d`-regular 3-Lin instances
(`CSP Bool ℕ` under `CSP.paritySem`): `GapExactThreeLin c s` restricted to `IsRegularThreeLin d`
(and nonempty systems). -/
@[expose] noncomputable def GapRegularThreeLin (d : ℕ) (c s : ℝ) : PromiseProblem (CSP Bool ℕ) :=
  (GapExactThreeLin c s).restrict {F | F ≠ [] ∧ IsRegularThreeLin d F}

/-- Yes-instances of `GapRegularThreeLin d c s`. -/
theorem mem_yes_GapRegularThreeLin {d : ℕ} {c s : ℝ} {F : CSP Bool ℕ} :
    F ∈ (GapRegularThreeLin d c s).yes ↔
      F ≠ [] ∧ IsRegularThreeLin d F ∧ c ≤ 1 - F.unsatVal CSP.paritySem := by
  simp only [GapRegularThreeLin, PromiseProblem.yes_restrict, Set.mem_inter_iff,
    mem_yes_GapExactThreeLin, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨_, hval⟩, hne, hreg⟩ => ⟨hne, hreg, hval⟩,
    fun ⟨hne, hreg, hval⟩ => ⟨⟨hreg.1, hval⟩, hne, hreg⟩⟩

/-- No-instances of `GapRegularThreeLin d c s` for `s < c`. -/
theorem mem_no_GapRegularThreeLin {d : ℕ} {c s : ℝ} (hsc : s < c) {F : CSP Bool ℕ} :
    F ∈ (GapRegularThreeLin d c s).no ↔
      F ≠ [] ∧ IsRegularThreeLin d F ∧ 1 - F.unsatVal CSP.paritySem ≤ s := by
  simp only [GapRegularThreeLin, PromiseProblem.no_restrict, Set.mem_inter_iff,
    mem_no_GapExactThreeLin hsc, Set.mem_ofPred_eq]
  exact ⟨fun ⟨⟨_, hval⟩, hne, hreg⟩ => ⟨hne, hreg, hval⟩,
    fun ⟨hne, hreg, hval⟩ => ⟨⟨hreg.1, hval⟩, hne, hreg⟩⟩

/-! ### Section 2: Grassmann Graphs and Combinatorial Hypotheses -/

/-- The vertex type of the Grassmann graph `G(V, ℓ)_F`: all `ℓ`-dimensional `F`-subspaces of `V`. -/
abbrev GrassmannVertex (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V]
    (ℓ : ℕ) : Type _ :=
  {W : Submodule F V // Module.finrank F W = ℓ}

/-- The **Grassmann graph** `G(V, ℓ)_F` (§2.1): vertices are `ℓ`-dimensional `F`-subspaces of `V`,
and two `ℓ`-subspaces `L₁, L₂` are adjacent iff `dim(L₁ ∩ L₂) = ℓ - 1` (written
`dim(L₁ ∩ L₂) + 1 = ℓ` so it is automatically loopless even at `ℓ = 0`). -/
@[expose] def grassmannGraph (F V : Type*) [DivisionRing F] [AddCommGroup V] [Module F V]
    (ℓ : ℕ) : SimpleGraph (GrassmannVertex F V ℓ) where
  Adj L₁ L₂ := Module.finrank F ↥(L₁.1 ⊓ L₂.1) + 1 = ℓ
  symm := ⟨fun _ _ h => by rwa [inf_comm]⟩
  loopless := ⟨fun L h => by rw [inf_idem, L.2] at h; omega⟩

/-- Adjacency characterization in `grassmannGraph`. -/
@[simp]
theorem grassmannGraph_adj {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] {ℓ : ℕ}
    (L₁ L₂ : GrassmannVertex F V ℓ) :
    (grassmannGraph F V ℓ).Adj L₁ L₂ ↔ Module.finrank F ↥(L₁.1 ⊓ L₂.1) + 1 = ℓ :=
  Iff.rfl

/-- The fractional density `|S| / |α|` of a finite subset `S ⊆ α` (Definition 2.3). -/
@[expose] noncomputable def density {α : Type*} (S : Finset α) : ℝ :=
  (S.card : ℝ) / (Nat.card α : ℝ)

/-- Density formula in terms of `Fintype.card`. -/
theorem density_eq_card_div {α : Type*} [Fintype α] (S : Finset α) :
    density S = (S.card : ℝ) / (Fintype.card α : ℝ) := by
  simp [density, Nat.card_eq_fintype_card]

/-- Fractional density `S.ncard / Nat.card α` of a subset `S : Set α`. -/
@[expose] noncomputable def setDensity {α : Type*} (S : Set α) : ℝ :=
  (S.ncard : ℝ) / (Nat.card α : ℝ)

/-- Bridge between `setDensity` on a predicate set and `density` on `Finset.univ.filter`. -/
theorem setDensity_eq_density_filter {α : Type*} [Fintype α] (P : α → Prop) [DecidablePred P] :
    setDensity {x : α | P x} = density (Finset.univ.filter P) := by
  simp only [setDensity, density]
  congr 1
  have hcoe : (↑(Finset.univ.filter P) : Set α) = {x : α | P x} := by
    ext x; simp
  rw [← hcoe, Set.ncard_coe_finset]

/-- Density is always nonnegative. -/
theorem density_nonneg {α : Type*} (S : Finset α) : 0 ≤ density S := by
  unfold density; positivity

/-- Density is at most `1`. -/
theorem density_le_one {α : Type*} [Finite α] (S : Finset α) : density S ≤ 1 := by
  let _ := Fintype.ofFinite α
  rw [density_eq_card_div]
  rcases Nat.eq_zero_or_pos (Fintype.card α) with h0 | hpos
  · simp [h0]
  · rw [div_le_one (by exact_mod_cast hpos)]
    exact_mod_cast Finset.card_le_univ S

/-- The zoom-in vertex subset `Zoom_Q = {L ∈ G(V, ℓ) | Q ⊆ L}` (§2.2.2, Fact 2.2). -/
@[expose] def zoomSet {F V : Type*} [DivisionRing F] [AddCommGroup V] [Module F V] {ℓ : ℕ}
    (Q : Submodule F V) : Set (GrassmannVertex F V ℓ) :=
  {L | Q ≤ L.1}

/-- Abbreviation for the `n`-dimensional vector space `𝔽₂ⁿ = Fin n → ZMod 2`. -/
abbrev F2Vec (n : ℕ) : Type := Fin n → ZMod 2

/-- Cardinality of `𝔽₂ⁿ = F2Vec n`. -/
theorem card_f2Vec (n : ℕ) : Fintype.card (F2Vec n) = 2 ^ n := by
  simp [F2Vec]

/-- A **`(j, δ)`-assignment** to the Grassmann graph `G(𝔽₂ⁿ, ℓ)` (Definition 2.4): a vertex subset
`S` of density at least `δ` and a map `F` assigning to each `L ∈ S` a set `F L` of `j` linear
functionals `L →ₗ[ZMod 2] ZMod 2` such that adjacent `L₁, L₂ ∈ S` admit `a₁ ∈ F L₁`, `a₂ ∈ F L₂`
agreeing on `L₁ ∩ L₂`. -/
@[expose] def IsGrassmannJDAssignment (n ℓ j : ℕ) (δ : ℝ)
    (S : Finset (GrassmannVertex (ZMod 2) (F2Vec n) ℓ))
    (F : ∀ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ, Finset (L.1 →ₗ[ZMod 2] ZMod 2)) : Prop :=
  δ ≤ density S ∧
  (∀ L ∈ S, (F L).card = j) ∧
  ∀ L₁ ∈ S, ∀ L₂ ∈ S, (grassmannGraph (ZMod 2) (F2Vec n) ℓ).Adj L₁ L₂ →
    ∃ a₁ ∈ F L₁, ∃ a₂ ∈ F L₂,
      ∀ x : F2Vec n, (hx₁ : x ∈ L₁.1) → (hx₂ : x ∈ L₂.1) →
        a₁ ⟨x, hx₁⟩ = a₂ ⟨x, hx₂⟩

/-- Conditional agreement fraction of a global linear functional `g : 𝔽₂ⁿ →ₗ 𝔽₂` with a partial list
assignment `(S, F)` zoomed into a subspace `Q ⊆ 𝔽₂ⁿ`:
`Pr_{L ∈ G(𝔽₂ⁿ, ℓ)}[L ∈ S ∧ g|_L ∈ F[L] | Q ⊆ L]`. -/
@[expose] noncomputable def zoomAgreement {n ℓ : ℕ} (Q : Submodule (ZMod 2) (F2Vec n))
    (S : Finset (GrassmannVertex (ZMod 2) (F2Vec n) ℓ))
    (F : ∀ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ, Finset (L.1 →ₗ[ZMod 2] ZMod 2))
    (g : F2Vec n →ₗ[ZMod 2] ZMod 2) : ℝ :=
  ({L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ |
      Q ≤ L.1 ∧ L ∈ S ∧ g.domRestrict L.1 ∈ F L}.ncard : ℝ) /
    ({L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ | Q ≤ L.1}.ncard : ℝ)

/-- Filter-cardinality formula for `zoomAgreement`. -/
theorem zoomAgreement_eq_card_div {n ℓ : ℕ} (Q : Submodule (ZMod 2) (F2Vec n))
    (S : Finset (GrassmannVertex (ZMod 2) (F2Vec n) ℓ))
    (F : ∀ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ, Finset (L.1 →ₗ[ZMod 2] ZMod 2))
    (g : F2Vec n →ₗ[ZMod 2] ZMod 2)
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec n) ℓ)]
    [DecidablePred fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
      Q ≤ L.1 ∧ L ∈ S ∧ g.domRestrict L.1 ∈ F L]
    [DecidablePred fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => Q ≤ L.1] :
    zoomAgreement Q S F g =
      ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
          Q ≤ L.1 ∧ L ∈ S ∧ g.domRestrict L.1 ∈ F L).card : ℝ) /
        ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
            Q ≤ L.1).card : ℝ) := by
  unfold zoomAgreement
  have h1 : (↑(Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
      Q ≤ L.1 ∧ L ∈ S ∧ g.domRestrict L.1 ∈ F L) : Set _) =
      {L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ |
        Q ≤ L.1 ∧ L ∈ S ∧ g.domRestrict L.1 ∈ F L} := by ext L; simp
  have h2 : (↑(Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
      Q ≤ L.1) : Set _) =
      {L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ | Q ≤ L.1} := by ext L; simp
  rw [← h1, ← h2, Set.ncard_coe_finset, Set.ncard_coe_finset]

/-- **Hypothesis 2.5** (the main combinatorial open conjecture on Grassmann graphs): for every
`j ≥ 1` and `δ > 0`, there exist `q ≥ 0`, `C ∈ (0, 1)`, and `α : ℕ → (0, 1]` such that for all
sufficiently large `ℓ` and all sufficiently large `n` (depending on `ℓ`), every `(j, δ)`-assignment
to `G(𝔽₂ⁿ, ℓ)` has at least an `α ℓ` fraction of `q`-subspaces `Q` admitting a global linear
functional `g_Q` with conditional agreement `≥ C` on `Zoom_Q`. -/
@[expose] def MainHypothesis : Prop :=
  ∀ (j : ℕ), 1 ≤ j → ∀ (δ : ℝ), 0 < δ →
    ∃ (q : ℕ) (C : ℝ) (α : ℕ → ℝ),
      0 < C ∧ C < 1 ∧ (∀ ℓ, 0 < α ℓ ∧ α ℓ ≤ 1) ∧
      ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (S : Finset (GrassmannVertex (ZMod 2) (F2Vec n) ℓ))
          (F : ∀ L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ, Finset (L.1 →ₗ[ZMod 2] ZMod 2)),
          IsGrassmannJDAssignment n ℓ j δ S F →
          α ℓ ≤ setDensity {Q : GrassmannVertex (ZMod 2) (F2Vec n) q |
            ∃ g : F2Vec n →ₗ[ZMod 2] ZMod 2, C ≤ zoomAgreement Q.1 S F g}

/-- **Hypothesis 2.7** (open conjecture on large connected components in dense subsets of the
Grassmann graph): for every `δ > 0`, there exists `ε > 0` such that for all sufficiently large `ℓ`
and all sufficiently large `n`, any vertex subset `S ⊆ G(𝔽₂ⁿ, ℓ)` of density at least `δ` has a
connected component in the induced subgraph of density at least `ε` (as a subset of `G(𝔽₂ⁿ, ℓ)`). -/
@[expose] def ConnectedComponentConjecture : Prop :=
  ∀ δ : ℝ, 0 < δ →
    ∃ ε : ℝ, 0 < ε ∧
      ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ S : Finset (GrassmannVertex (ZMod 2) (F2Vec n) ℓ),
          δ ≤ density S →
          ∃ C : Finset (GrassmannVertex (ZMod 2) (F2Vec n) ℓ),
            ∃ (hCS : C ⊆ S), ε ≤ density C ∧
              ∀ (u : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) (hu : u ∈ C)
                (v : GrassmannVertex (ZMod 2) (F2Vec n) ℓ) (hv : v ∈ C),
                ((grassmannGraph (ZMod 2) (F2Vec n) ℓ).induce (S : Set _)).Reachable
                  ⟨u, hCS hu⟩ ⟨v, hCS hv⟩

/-- Vertex neighbourhood `Γ(S) = {v ∈ V | ∃ u ∈ S, G.Adj u v}` (Definition 2.8). -/
@[expose] def graphNeighborhood {V : Type*} (G : SimpleGraph V) (S : Set V) : Set V :=
  {v | ∃ u ∈ S, G.Adj u v}

/-- **Small-set vertex expander** (Definition 2.9): a two-parameter family of finite graphs
`G_{n, ℓ}` (on valid parameter pairs `Valid n ℓ`) is a small-set vertex expander if there exists
`λ : (0, 1) → [0, ∞)` with `Tendsto λ (𝓝[>] 0) atTop` such that for all `ε ∈ (0, 1)`, for all
sufficiently large `n, ℓ` satisfying `Valid n ℓ` and all subsets `S` of density at most `ε`,
`|Γ(S)| ≥ λ(ε) |S|`. -/
@[expose] def IsSmallSetVertexExpander (V : ℕ → ℕ → Type*)
    (G : ∀ n ℓ, SimpleGraph (V n ℓ))
    (Valid : ℕ → ℕ → Prop := fun _ _ => True) : Prop :=
  (∀ n ℓ, Finite (V n ℓ)) ∧
  ∃ lam : ℝ → ℝ, (∀ ε, 0 < ε → ε < 1 → 0 ≤ lam ε) ∧ Tendsto lam (𝓝[>] 0) atTop ∧
    ∀ ε : ℝ, 0 < ε → ε < 1 → ∃ N L : ℕ, ∀ n ≥ N, ∀ ℓ ≥ L, Valid n ℓ →
      ∀ S : Finset (V n ℓ), (S.card : ℝ) ≤ ε * (Nat.card (V n ℓ) : ℝ) →
        lam ε * (S.card : ℝ) ≤
          ((graphNeighborhood (G n ℓ) (S : Set (V n ℓ))).ncard : ℝ)

/-- **Hypothesis 2.10** (open conjecture): the family of Grassmann graphs `G(𝔽₂ⁿ, ℓ)` (in the
standing §2.1 / Fact 2.1 regime `1 ≤ ℓ ≤ n / 2`) is a small-set vertex expander. -/
@[expose] def SmallSetExpanderConjecture : Prop :=
  IsSmallSetVertexExpander
    (fun n ℓ => GrassmannVertex (ZMod 2) (F2Vec n) ℓ)
    (fun n ℓ => grassmannGraph (ZMod 2) (F2Vec n) ℓ)
    (fun n ℓ => 1 ≤ ℓ ∧ 2 * ℓ ≤ n)

/-- A **side condition** `({h₁, ..., h_r}, (b₁, ..., b_r))` on `𝔽₂ⁿ` (Definition 2.11): `r` linearly
independent vectors `h_i ∈ 𝔽₂ⁿ` together with target values `b_i ∈ 𝔽₂`. -/
@[ext]
structure SideCondition (n r : ℕ) where
  /-- The linearly independent constraint vectors `h₁, ..., h_r ∈ 𝔽₂ⁿ`. -/
  vecs : Fin r → F2Vec n
  /-- Linear independence of `h₁, ..., h_r`. -/
  linearIndependent : LinearIndependent (ZMod 2) vecs
  /-- Target values `b₁, ..., b_r ∈ 𝔽₂`. -/
  vals : Fin r → ZMod 2

/-- The `r`-dimensional span `H = Span{h₁, ..., h_r}` of a side condition. -/
@[expose] def SideCondition.subspace {n r : ℕ} (sc : SideCondition n r) :
    Submodule (ZMod 2) (F2Vec n) :=
  Submodule.span (ZMod 2) (Set.range sc.vecs)

/-- The subspace of a rank-`r` side condition has dimension `r`. -/
theorem SideCondition.finrank_subspace {n r : ℕ} (sc : SideCondition n r) :
    Module.finrank (ZMod 2) sc.subspace = r := by
  rw [SideCondition.subspace, finrank_span_eq_card sc.linearIndependent, Fintype.card_fin]

/-- A linear functional `g : W →ₗ[ZMod 2] ZMod 2` on a subspace `W ≥ H` **respects the side
condition** `sc` if `g(h_i) = b_i` for every `i : Fin r` (Definition 2.11). -/
@[expose] def RespectsSideCondition {n r : ℕ} (sc : SideCondition n r)
    {W : Submodule (ZMod 2) (F2Vec n)} (hHW : sc.subspace ≤ W)
    (g : W →ₗ[ZMod 2] ZMod 2) : Prop :=
  ∀ i : Fin r, g ⟨sc.vecs i, hHW (Submodule.subset_span ⟨i, rfl⟩)⟩ = sc.vals i

/-- A global linear functional `g : 𝔽₂ⁿ →ₗ[ZMod 2] ZMod 2` respects the side condition `sc` if
`g(h_i) = b_i` for every `i : Fin r`. -/
@[expose] def GlobalRespectsSideCondition {n r : ℕ} (sc : SideCondition n r)
    (g : F2Vec n →ₗ[ZMod 2] ZMod 2) : Prop :=
  ∀ i : Fin r, g (sc.vecs i) = sc.vals i

/-- Vertices of the Grassmann graph with side condition `H` (Definition 2.11): subspaces `W` of
dimension `ℓ + r` containing `H` (identifying `L ⊕ H` and `L' ⊕ H` whenever they coincide). -/
abbrev SideGrassmannVertex (n r ℓ : ℕ) (sc : SideCondition n r) : Type :=
  {W : Submodule (ZMod 2) (F2Vec n) // sc.subspace ≤ W ∧ Module.finrank (ZMod 2) W = ℓ + r}

/-- Adjacency in the Grassmann graph with side condition `H`: `dim(W₁ ∩ W₂) = ℓ + r - 1`. -/
@[expose] def sideGrassmannGraph (n r ℓ : ℕ) (sc : SideCondition n r) :
    SimpleGraph (SideGrassmannVertex n r ℓ sc) where
  Adj W₁ W₂ := Module.finrank (ZMod 2) ↥(W₁.1 ⊓ W₂.1) + 1 = ℓ + r
  symm := ⟨fun _ _ h => by rwa [inf_comm]⟩
  loopless := ⟨fun W h => by rw [inf_idem, W.2.2] at h; omega⟩

/-- A **`(j, δ)`-assignment respecting a side condition `sc`** (Definition 2.11). -/
@[expose] def IsGrassmannJDAssignmentWithSide {n r : ℕ} (sc : SideCondition n r) (ℓ j : ℕ) (δ : ℝ)
    (S : Finset (SideGrassmannVertex n r ℓ sc))
    (F : ∀ W : SideGrassmannVertex n r ℓ sc, Finset (W.1 →ₗ[ZMod 2] ZMod 2)) : Prop :=
  δ ≤ density S ∧
  (∀ W ∈ S, (F W).card = j ∧ ∀ a ∈ F W, RespectsSideCondition sc W.2.1 a) ∧
  ∀ W₁ ∈ S, ∀ W₂ ∈ S, (sideGrassmannGraph n r ℓ sc).Adj W₁ W₂ →
    ∃ a₁ ∈ F W₁, ∃ a₂ ∈ F W₂,
      ∀ x : F2Vec n, (hx₁ : x ∈ W₁.1) → (hx₂ : x ∈ W₂.1) →
        a₁ ⟨x, hx₁⟩ = a₂ ⟨x, hx₂⟩

/-- Conditional agreement of a global linear functional `g` with a side-condition assignment
`(S, F)` zoomed into `Q ⊆ 𝔽₂ⁿ`:
`Pr_{L ∈ G(𝔽₂ⁿ, ℓ)}[L ∩ H = {0} ∧ L ⊕ H ∈ S ∧ g|_{L ⊕ H} ∈ F[L ⊕ H] | Q ⊆ L]`
(Equation (2.2) in Hypothesis 2.12). -/
@[expose] noncomputable def sideZoomAgreement {n r ℓ : ℕ} (sc : SideCondition n r)
    (Q : Submodule (ZMod 2) (F2Vec n))
    (S : Finset (SideGrassmannVertex n r ℓ sc))
    (F : ∀ W : SideGrassmannVertex n r ℓ sc, Finset (W.1 →ₗ[ZMod 2] ZMod 2))
    (g : F2Vec n →ₗ[ZMod 2] ZMod 2) : ℝ :=
  ({L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ |
      Q ≤ L.1 ∧ ∃ (W : SideGrassmannVertex n r ℓ sc),
        W.1 = L.1 ⊔ sc.subspace ∧ W ∈ S ∧ g.domRestrict W.1 ∈ F W}.ncard : ℝ) /
    ({L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ | Q ≤ L.1}.ncard : ℝ)

/-- Filter-cardinality formula for `sideZoomAgreement`. -/
theorem sideZoomAgreement_eq_card_div {n r ℓ : ℕ} (sc : SideCondition n r)
    (Q : Submodule (ZMod 2) (F2Vec n))
    (S : Finset (SideGrassmannVertex n r ℓ sc))
    (F : ∀ W : SideGrassmannVertex n r ℓ sc, Finset (W.1 →ₗ[ZMod 2] ZMod 2))
    (g : F2Vec n →ₗ[ZMod 2] ZMod 2)
    [Fintype (GrassmannVertex (ZMod 2) (F2Vec n) ℓ)]
    [DecidablePred fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
      Q ≤ L.1 ∧ ∃ (W : SideGrassmannVertex n r ℓ sc),
        W.1 = L.1 ⊔ sc.subspace ∧ W ∈ S ∧ g.domRestrict W.1 ∈ F W]
    [DecidablePred fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ => Q ≤ L.1] :
    sideZoomAgreement sc Q S F g =
      ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
          Q ≤ L.1 ∧ ∃ (W : SideGrassmannVertex n r ℓ sc),
            W.1 = L.1 ⊔ sc.subspace ∧ W ∈ S ∧ g.domRestrict W.1 ∈ F W).card : ℝ) /
        ((Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
            Q ≤ L.1).card : ℝ) := by
  unfold sideZoomAgreement
  have h1 : (↑(Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
      Q ≤ L.1 ∧ ∃ (W : SideGrassmannVertex n r ℓ sc),
        W.1 = L.1 ⊔ sc.subspace ∧ W ∈ S ∧ g.domRestrict W.1 ∈ F W) : Set _) =
      {L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ |
        Q ≤ L.1 ∧ ∃ (W : SideGrassmannVertex n r ℓ sc),
          W.1 = L.1 ⊔ sc.subspace ∧ W ∈ S ∧ g.domRestrict W.1 ∈ F W} := by ext L; simp
  have h2 : (↑(Finset.univ.filter fun L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ =>
      Q ≤ L.1) : Set _) =
      {L : GrassmannVertex (ZMod 2) (F2Vec n) ℓ | Q ≤ L.1} := by ext L; simp
  rw [← h1, ← h2, Set.ncard_coe_finset, Set.ncard_coe_finset]

/-- **Hypothesis 2.12** (side-condition open conjecture variant of Hypothesis 2.5): for every
`j ≥ 1` and `δ > 0`, there exist `q ≥ 0`, `C ∈ (0, 1)`, and `α : ℕ → (0, 1)` such that for all
sufficiently large `ℓ` and `n`, for every side condition of rank `r` with `3 * r ≤ n` and every
`(j, δ)`-assignment respecting `sc`, at least an `α ℓ` fraction of `q`-subspaces `Q` admit a global
linear functional `g_Q` respecting `sc` with conditional agreement `≥ C` on `Zoom_Q`. -/
@[expose] def SideConditionConjecture : Prop :=
  ∀ (j : ℕ), 1 ≤ j → ∀ (δ : ℝ), 0 < δ →
    ∃ (q : ℕ) (C : ℝ) (α : ℕ → ℝ),
      0 < C ∧ C < 1 ∧ (∀ ℓ, 0 < α ℓ ∧ α ℓ < 1) ∧
      ∃ ℓ₀ : ℕ, ∀ ℓ ≥ ℓ₀, ∃ n₀ : ℕ, ∀ n ≥ n₀,
        ∀ (r : ℕ), 3 * r ≤ n → ∀ (sc : SideCondition n r)
          (S : Finset (SideGrassmannVertex n r ℓ sc))
          (F : ∀ W : SideGrassmannVertex n r ℓ sc, Finset (W.1 →ₗ[ZMod 2] ZMod 2)),
          IsGrassmannJDAssignmentWithSide sc ℓ j δ S F →
          α ℓ ≤ setDensity {Q : GrassmannVertex (ZMod 2) (F2Vec n) q |
            ∃ g : F2Vec n →ₗ[ZMod 2] ZMod 2,
              GlobalRespectsSideCondition sc g ∧ C ≤ sideZoomAgreement sc Q.1 S F g}

end Papers.toc_v021a010
