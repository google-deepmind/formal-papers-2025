module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuga Kanaya, Kenjiro Takazawa, "On the
   Equivalence of the Graph-Structural and Optimization-Based Characterizations of Popular
   Matchings", arXiv:2508.00349 (v1), https://arxiv.org/abs/2508.00349. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_00349.Defs

/-!
# Stable Matching with Incomplete Lists (SMI) Instances and Edge Labels

Formalizes Section 2.4 (`main.tex:611–733`) of Yuga Kanaya and Kenjiro Takazawa, *On the
Equivalence of the Graph-Structural and Optimization-Based Characterizations of Popular Matchings*
(`arXiv:2508.00349v2`), under standard Lean axioms:

- `EdgeSign` and `StableMatchingIncomplete`: two-sided strict-preference bipartite instance
  without last resorts.
- `alphaLabel`, `betaLabel`, `IsPlusPlusEdge`, `IsPlusPlusSym2`, `reducedGraph` (`G_M^+`),
  `liftMatching`, and `GraphChar`.
- `phiLabel`, `psiLabel`, `weightZ`, `weight`, `voteDiff`, `IsPopular`, and `OptChar`.

## Source correspondence

- Section 2.4 (`main.tex:611–733`): `Papers.arxiv_2508_00349.StableMatchingIncomplete`

## Formalization Notes

None.
-/

public section

open SimpleGraph Optimization

namespace Papers.arxiv_2508_00349

/-- Three-valued edge orientation sign `{+, 0, -}` used in the SMI labels `(α_M, β_M)`. -/
inductive EdgeSign : Type
  | pos : EdgeSign
  | zero : EdgeSign
  | neg : EdgeSign
  deriving DecidableEq

/-- An instance of the Stable Matching problem with Incomplete lists (SMI) on agent sets `U` and
`V`, with non-isolated bipartite graph `G = (U, V; E)` and strict total preferences `(Γ(x), ≻_x)`
for every agent `x ∈ U ⊕ V` (with `∅` strictly least preferred). -/
@[ext]
structure StableMatchingIncomplete (U V : Type*) where
  /-- Underlying bipartite acceptability graph `G = (U, V; E)`. -/
  G : SimpleGraph (U ⊕ V)
  /-- Every edge of `G` connects an agent in `U` and an agent in `V`. -/
  isBipartite : G.IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr)
  /-- No agent in `U ⊕ V` is isolated in `G`. -/
  exists_adj : ∀ x : U ⊕ V, ∃ y : U ⊕ V, G.Adj x y
  /-- Strict preference `y₁ ≻_x y₂` of agent `x` over neighbors in `Γ(x)`. -/
  prefers : (U ⊕ V) → (U ⊕ V) → (U ⊕ V) → Prop
  /-- Irreflexivity of `≻_x` on `Γ(x)`. -/
  prefers_irrefl : ∀ (x : U ⊕ V) {y : U ⊕ V}, G.Adj x y → ¬ prefers x y y
  /-- Transitivity of `≻_x` on `Γ(x)`. -/
  prefers_trans : ∀ (x : U ⊕ V) {y₁ y₂ y₃ : U ⊕ V},
    G.Adj x y₁ → G.Adj x y₂ → G.Adj x y₃ →
    prefers x y₁ y₂ → prefers x y₂ y₃ → prefers x y₁ y₃
  /-- Totality of `≻_x` on distinct neighbors in `Γ(x)`. -/
  prefers_total : ∀ (x : U ⊕ V) {y₁ y₂ : U ⊕ V},
    G.Adj x y₁ → G.Adj x y₂ → y₁ ≠ y₂ → prefers x y₁ y₂ ∨ prefers x y₂ y₁

namespace StableMatchingIncomplete

section General
variable {U V : Type*} (I : StableMatchingIncomplete U V)

lemma prefers_asymm {x y₁ y₂ : U ⊕ V} (h₁ : I.G.Adj x y₁) (h₂ : I.G.Adj x y₂)
    (hp : I.prefers x y₁ y₂) : ¬ I.prefers x y₂ y₁ :=
  fun hp' ↦ I.prefers_irrefl x h₁ (I.prefers_trans x h₁ h₂ h₁ hp hp')

/-- Strict preference on `Γ(x) ∪ {∅}` (`Option (U ⊕ V)`), where `none` (`∅`) is strictly less
preferred than every acceptable neighbor `y ∈ Γ(x)`. -/
def prefersOpt (x : U ⊕ V) : Option (U ⊕ V) → Option (U ⊕ V) → Prop
  | some y₁, some y₂ => I.prefers x y₁ y₂
  | some y₁, none => I.G.Adj x y₁
  | none, _ => False

@[simp] lemma prefersOpt_some_some (x y₁ y₂ : U ⊕ V) :
    I.prefersOpt x (some y₁) (some y₂) ↔ I.prefers x y₁ y₂ := by rw [prefersOpt]

@[simp] lemma prefersOpt_some_none (x y₁ : U ⊕ V) :
    I.prefersOpt x (some y₁) none ↔ I.G.Adj x y₁ := by rw [prefersOpt]

@[simp] lemma prefersOpt_none (x : U ⊕ V) (o : Option (U ⊕ V)) :
    ¬ I.prefersOpt x none o := by rw [prefersOpt]; simp

/-- Left-endpoint label `α_M(e) ∈ {+, 0, -}` for `e = (u, v) ∈ E` (`\eqref{EQalpha}`). -/
noncomputable def alphaLabel (M : I.G.Subgraph) (e : BipartiteEdge I.G) : EdgeSign := by
  classical
  exact if M.Adj (.inl e.1.1) (.inr e.1.2) then .zero
    else match M.matchPartner (.inl e.1.1) with
      | none => .pos
      | some w => if I.prefers (.inl e.1.1) (.inr e.1.2) w then .pos else .neg

/-- Right-endpoint label `β_M(e) ∈ {+, 0, -}` for `e = (u, v) ∈ E` (`\eqref{EQdelta}`). -/
noncomputable def betaLabel (M : I.G.Subgraph) (e : BipartiteEdge I.G) : EdgeSign := by
  classical
  exact if M.Adj (.inl e.1.1) (.inr e.1.2) then .zero
    else match M.matchPartner (.inr e.1.2) with
      | none => .pos
      | some w => if I.prefers (.inr e.1.2) (.inl e.1.1) w then .pos else .neg

lemma alphaLabel_of_adj {M : I.G.Subgraph} {e : BipartiteEdge I.G}
    (hm : M.Adj (.inl e.1.1) (.inr e.1.2)) : I.alphaLabel M e = .zero := by
  rw [alphaLabel]; simp [hm]

lemma betaLabel_of_adj {M : I.G.Subgraph} {e : BipartiteEdge I.G}
    (hm : M.Adj (.inl e.1.1) (.inr e.1.2)) : I.betaLabel M e = .zero := by
  rw [betaLabel]; simp [hm]

lemma alphaLabel_of_unmatched {M : I.G.Subgraph} (hM : M.IsMatching) {e : BipartiteEdge I.G}
    (hu : Sum.inl e.1.1 ∉ M.verts) : I.alphaLabel M e = .pos := by
  classical
  have hnm : ¬ M.Adj (.inl e.1.1) (.inr e.1.2) := fun hm ↦ hu (M.edge_vert hm)
  rw [alphaLabel, ite_eq_right_iff.mpr fun h ↦ absurd h hnm,
    hM.matchPartner_eq_none_iff.mpr hu]

lemma betaLabel_of_unmatched {M : I.G.Subgraph} (hM : M.IsMatching) {e : BipartiteEdge I.G}
    (hv : Sum.inr e.1.2 ∉ M.verts) : I.betaLabel M e = .pos := by
  classical
  have hnm : ¬ M.Adj (.inl e.1.1) (.inr e.1.2) := fun hm ↦ hv (M.edge_vert hm.symm)
  rw [betaLabel, ite_eq_right_iff.mpr fun h ↦ absurd h hnm,
    hM.matchPartner_eq_none_iff.mpr hv]

lemma alphaLabel_of_matched_prefers {M : I.G.Subgraph} (hM : M.IsMatching)
    {e : BipartiteEdge I.G} {w : U ⊕ V} (hw : M.Adj (.inl e.1.1) w)
    (hp : I.prefers (.inl e.1.1) (.inr e.1.2) w) : I.alphaLabel M e = .pos := by
  classical
  have hnm : ¬ M.Adj (.inl e.1.1) (.inr e.1.2) := fun hm ↦ by
    have heq := hM.eq_of_adj_left hm hw
    exact I.prefers_irrefl (.inl e.1.1) e.2 (heq ▸ hp)
  rw [alphaLabel, ite_eq_right_iff.mpr fun h ↦ absurd h hnm,
    hM.matchPartner_eq_some_iff.mpr hw]
  simp [hp]

lemma alphaLabel_of_matched_prefers_partner {M : I.G.Subgraph} (hM : M.IsMatching)
    {e : BipartiteEdge I.G} {w : U ⊕ V} (hw : M.Adj (.inl e.1.1) w)
    (hp : I.prefers (.inl e.1.1) w (.inr e.1.2)) : I.alphaLabel M e = .neg := by
  classical
  have hnm : ¬ M.Adj (.inl e.1.1) (.inr e.1.2) := fun hm ↦ by
    have heq := hM.eq_of_adj_left hw hm
    exact I.prefers_irrefl (.inl e.1.1) e.2 (heq ▸ hp)
  have hnp := I.prefers_asymm (M.adj_sub hw) e.2 hp
  rw [alphaLabel, ite_eq_right_iff.mpr fun h ↦ absurd h hnm,
    hM.matchPartner_eq_some_iff.mpr hw]
  simp [hnp]

lemma betaLabel_of_matched_prefers {M : I.G.Subgraph} (hM : M.IsMatching)
    {e : BipartiteEdge I.G} {w : U ⊕ V} (hw : M.Adj (.inr e.1.2) w)
    (hp : I.prefers (.inr e.1.2) (.inl e.1.1) w) : I.betaLabel M e = .pos := by
  classical
  have hnm : ¬ M.Adj (.inl e.1.1) (.inr e.1.2) := fun hm ↦ by
    have heq := hM.eq_of_adj_left hm.symm hw
    exact I.prefers_irrefl (.inr e.1.2) e.2.symm (heq ▸ hp)
  rw [betaLabel, ite_eq_right_iff.mpr fun h ↦ absurd h hnm,
    hM.matchPartner_eq_some_iff.mpr hw]
  simp [hp]

lemma betaLabel_of_matched_prefers_partner {M : I.G.Subgraph} (hM : M.IsMatching)
    {e : BipartiteEdge I.G} {w : U ⊕ V} (hw : M.Adj (.inr e.1.2) w)
    (hp : I.prefers (.inr e.1.2) w (.inl e.1.1)) : I.betaLabel M e = .neg := by
  classical
  have hnm : ¬ M.Adj (.inl e.1.1) (.inr e.1.2) := fun hm ↦ by
    have heq := hM.eq_of_adj_left hw hm.symm
    exact I.prefers_irrefl (.inr e.1.2) e.2.symm (heq ▸ hp)
  have hnp := I.prefers_asymm (M.adj_sub hw) e.2.symm hp
  rw [betaLabel, ite_eq_right_iff.mpr fun h ↦ absurd h hnm,
    hM.matchPartner_eq_some_iff.mpr hw]
  simp [hnp]

lemma alphaLabel_eq_zero_iff {M : I.G.Subgraph} {e : BipartiteEdge I.G} :
    I.alphaLabel M e = .zero ↔ M.Adj (.inl e.1.1) (.inr e.1.2) := by
  rw [alphaLabel]
  split_ifs with hm
  · simp [hm]
  · cases M.matchPartner (.inl e.1.1) with
    | none => simp [hm]
    | some w => dsimp only; split_ifs <;> simp [hm]

lemma betaLabel_eq_zero_iff {M : I.G.Subgraph} {e : BipartiteEdge I.G} :
    I.betaLabel M e = .zero ↔ M.Adj (.inl e.1.1) (.inr e.1.2) := by
  rw [betaLabel]
  split_ifs with hm
  · simp [hm]
  · cases M.matchPartner (.inr e.1.2) with
    | none => simp [hm]
    | some w => dsimp only; split_ifs <;> simp [hm]

/-- An edge `e = (u, v)` has label `(+, +)` relative to `M`. -/
def IsPlusPlusEdge (M : I.G.Subgraph) (e : BipartiteEdge I.G) : Prop :=
  I.alphaLabel M e = .pos ∧ I.betaLabel M e = .pos

@[simp, grind =] lemma isPlusPlusEdge_iff {M : I.G.Subgraph} {e : BipartiteEdge I.G} :
    I.IsPlusPlusEdge M e ↔ I.alphaLabel M e = .pos ∧ I.betaLabel M e = .pos := by
  rw [IsPlusPlusEdge]

/-- Symmetric predicate on unordered edges `s(x, y)` identifying `(+, +)` edges of `G`. -/
def IsPlusPlusSym2 (M : I.G.Subgraph) (s : Sym2 (U ⊕ V)) : Prop :=
  ∃ e : BipartiteEdge I.G, s = s(.inl e.1.1, .inr e.1.2) ∧ I.IsPlusPlusEdge M e

@[simp, grind =] lemma isPlusPlusSym2_iff {M : I.G.Subgraph} {s : Sym2 (U ⊕ V)} :
    I.IsPlusPlusSym2 M s ↔
      ∃ e : BipartiteEdge I.G, s = s(.inl e.1.1, .inr e.1.2) ∧ I.IsPlusPlusEdge M e := by
  rw [IsPlusPlusSym2]

/-- Reduced graph `G_M^+` obtained from `G` by deleting every edge with `(α_M, β_M) = (-, -)`. -/
def reducedGraph (M : I.G.Subgraph) : SimpleGraph (U ⊕ V) where
  Adj x y := match x, y with
    | .inl u, .inr v | .inr v, .inl u =>
      ∃ h : I.G.Adj (.inl u) (.inr v),
        ¬ (I.alphaLabel M ⟨(u, v), h⟩ = .neg ∧ I.betaLabel M ⟨(u, v), h⟩ = .neg)
    | _, _ => False
  symm := ⟨by rintro (u | v) (u' | v') hr <;> exact hr⟩
  loopless := ⟨by rintro (u | v) hr <;> exact hr⟩

@[simp, grind =] lemma reducedGraph_adj_inl_inr_iff {M : I.G.Subgraph} {u : U} {v : V} :
    (I.reducedGraph M).Adj (.inl u) (.inr v) ↔
      ∃ h : I.G.Adj (.inl u) (.inr v),
        ¬ (I.alphaLabel M ⟨(u, v), h⟩ = .neg ∧ I.betaLabel M ⟨(u, v), h⟩ = .neg) := by
  rw [reducedGraph]

@[simp, grind =] lemma reducedGraph_adj_inr_inl_iff {M : I.G.Subgraph} {v : V} {u : U} :
    (I.reducedGraph M).Adj (.inr v) (.inl u) ↔
      ∃ h : I.G.Adj (.inl u) (.inr v),
        ¬ (I.alphaLabel M ⟨(u, v), h⟩ = .neg ∧ I.betaLabel M ⟨(u, v), h⟩ = .neg) := by
  rw [reducedGraph]

@[simp] lemma reducedGraph_not_adj_inl_inl (M : I.G.Subgraph) (u u' : U) :
    ¬ (I.reducedGraph M).Adj (.inl u) (.inl u') := by rw [reducedGraph]; simp

@[simp] lemma reducedGraph_not_adj_inr_inr (M : I.G.Subgraph) (v v' : V) :
    ¬ (I.reducedGraph M).Adj (.inr v) (.inr v') := by rw [reducedGraph]; simp

lemma reducedGraph_le (M : I.G.Subgraph) : I.reducedGraph M ≤ I.G := by
  rintro (u | v) (u' | v') hr
  · exact absurd hr (I.reducedGraph_not_adj_inl_inl M u u')
  · exact (I.reducedGraph_adj_inl_inr_iff.mp hr).1
  · exact (I.reducedGraph_adj_inr_inl_iff.mp hr).1.symm
  · exact absurd hr (I.reducedGraph_not_adj_inr_inr M v v')

lemma reducedGraph_isBipartiteWith (M : I.G.Subgraph) :
    (I.reducedGraph M).IsBipartiteWith (Set.range Sum.inl) (Set.range Sum.inr) :=
  ⟨I.isBipartite.disjoint, fun _ _ hab ↦ I.isBipartite.mem_of_adj (I.reducedGraph_le M hab)⟩

/-- Every matching `M` of `I.G` lifts to a matching subgraph of `I.reducedGraph M` (`G_M^+`),
because every edge of `M` has label `(0, 0) ≠ (-, -)`. -/
def liftMatching (M : I.G.Subgraph) : (I.reducedGraph M).Subgraph where
  verts := M.verts
  Adj := M.Adj
  adj_sub := by
    intro x y hxy
    have hadj := M.adj_sub hxy
    rcases I.isBipartite.mem_of_adj hadj with ⟨⟨u, rfl⟩, ⟨v, rfl⟩⟩ | ⟨⟨v, rfl⟩, ⟨u, rfl⟩⟩
    · refine I.reducedGraph_adj_inl_inr_iff.mpr ⟨hadj, fun ⟨hα, _⟩ ↦ ?_⟩
      rw [I.alphaLabel_of_adj (e := ⟨(u, v), hadj⟩) hxy] at hα; cases hα
    · refine I.reducedGraph_adj_inr_inl_iff.mpr ⟨hadj.symm, fun ⟨hα, _⟩ ↦ ?_⟩
      rw [I.alphaLabel_of_adj (e := ⟨(u, v), hadj.symm⟩) hxy.symm] at hα; cases hα
  edge_vert := M.edge_vert
  symm := M.symm

@[simp] lemma liftMatching_verts (M : I.G.Subgraph) : (I.liftMatching M).verts = M.verts := by
  rw [liftMatching]

@[simp] lemma liftMatching_adj_iff {M : I.G.Subgraph} {x y : U ⊕ V} :
    (I.liftMatching M).Adj x y ↔ M.Adj x y := by rw [liftMatching]

lemma liftMatching_isMatching {M : I.G.Subgraph} (hM : M.IsMatching) :
    (I.liftMatching M).IsMatching := by
  intro x hx; rw [liftMatching_verts] at hx
  obtain ⟨y, hy, huniq⟩ := hM hx
  exact ⟨y, I.liftMatching_adj_iff.mpr hy, fun z hz ↦ huniq z (I.liftMatching_adj_iff.mp hz)⟩

/-- Graph-structural characterization of popular matchings in SMI. -/
def GraphChar (M : I.G.Subgraph) : Prop :=
  M.IsMatching ∧
  (∀ (x : U ⊕ V) (c : (I.reducedGraph M).Walk x x),
    IsAlternatingCycle (I.liftMatching M) c →
      ∀ s ∈ c.edgeSet, ¬ I.IsPlusPlusSym2 M s) ∧
  (∀ (x y : U ⊕ V) (p : (I.reducedGraph M).Walk x y),
    p.IsPath → (I.liftMatching M).IsAlternatingWalk p → (x ∉ M.verts ∨ y ∉ M.verts) →
      ∀ s ∈ p.edgeSet, ¬ I.IsPlusPlusSym2 M s) ∧
  (∀ (x y : U ⊕ V) (p : (I.reducedGraph M).Walk x y),
    p.IsPath → (I.liftMatching M).IsAlternatingWalk p →
      ∀ s₁ ∈ p.edgeSet, ∀ s₂ ∈ p.edgeSet,
        I.IsPlusPlusSym2 M s₁ → I.IsPlusPlusSym2 M s₂ → s₁ = s₂)

@[simp, grind =] lemma graphChar_iff {M : I.G.Subgraph} :
    I.GraphChar M ↔
      M.IsMatching ∧
      (∀ (x : U ⊕ V) (c : (I.reducedGraph M).Walk x x),
        IsAlternatingCycle (I.liftMatching M) c →
          ∀ s ∈ c.edgeSet, ¬ I.IsPlusPlusSym2 M s) ∧
      (∀ (x y : U ⊕ V) (p : (I.reducedGraph M).Walk x y),
        p.IsPath → (I.liftMatching M).IsAlternatingWalk p → (x ∉ M.verts ∨ y ∉ M.verts) →
          ∀ s ∈ p.edgeSet, ¬ I.IsPlusPlusSym2 M s) ∧
      (∀ (x y : U ⊕ V) (p : (I.reducedGraph M).Walk x y),
        p.IsPath → (I.liftMatching M).IsAlternatingWalk p →
          ∀ s₁ ∈ p.edgeSet, ∀ s₂ ∈ p.edgeSet,
            I.IsPlusPlusSym2 M s₁ → I.IsPlusPlusSym2 M s₂ → s₁ = s₂) := by
  rw [GraphChar]

/-- Left weight component `φ_M(e) ∈ {0, 1, 2}` for `e = (u, v) ∈ E` (`\eqref{EQweightSMI1}`). -/
noncomputable def phiLabel (M : I.G.Subgraph) (e : BipartiteEdge I.G) : ℤ := by
  classical
  exact if M.Adj (.inl e.1.1) (.inr e.1.2) then 1
    else match M.matchPartner (.inl e.1.1) with
      | none => 1
      | some w => if I.prefers (.inl e.1.1) (.inr e.1.2) w then 2 else 0

/-- Right weight component `ψ_M(e) ∈ {0, 1, 2}` for `e = (u, v) ∈ E` (`\eqref{EQweightSMI2}`). -/
noncomputable def psiLabel (M : I.G.Subgraph) (e : BipartiteEdge I.G) : ℤ := by
  classical
  exact if M.Adj (.inl e.1.1) (.inr e.1.2) then 1
    else match M.matchPartner (.inr e.1.2) with
      | none => 1
      | some w => if I.prefers (.inr e.1.2) (.inl e.1.1) w then 2 else 0

lemma phiLabel_of_adj {M : I.G.Subgraph} {e : BipartiteEdge I.G}
    (hm : M.Adj (.inl e.1.1) (.inr e.1.2)) : I.phiLabel M e = 1 := by rw [phiLabel]; simp [hm]

lemma psiLabel_of_adj {M : I.G.Subgraph} {e : BipartiteEdge I.G}
    (hm : M.Adj (.inl e.1.1) (.inr e.1.2)) : I.psiLabel M e = 1 := by rw [psiLabel]; simp [hm]

lemma phiLabel_of_unmatched {M : I.G.Subgraph} (hM : M.IsMatching) {e : BipartiteEdge I.G}
    (hu : Sum.inl e.1.1 ∉ M.verts) : I.phiLabel M e = 1 := by
  classical
  have hnm : ¬ M.Adj (.inl e.1.1) (.inr e.1.2) := fun hm ↦ hu (M.edge_vert hm)
  rw [phiLabel, ite_eq_right_iff.mpr fun h ↦ absurd h hnm,
    hM.matchPartner_eq_none_iff.mpr hu]

lemma psiLabel_of_unmatched {M : I.G.Subgraph} (hM : M.IsMatching) {e : BipartiteEdge I.G}
    (hv : Sum.inr e.1.2 ∉ M.verts) : I.psiLabel M e = 1 := by
  classical
  have hnm : ¬ M.Adj (.inl e.1.1) (.inr e.1.2) := fun hm ↦ hv (M.edge_vert hm.symm)
  rw [psiLabel, ite_eq_right_iff.mpr fun h ↦ absurd h hnm,
    hM.matchPartner_eq_none_iff.mpr hv]

lemma phiLabel_of_matched_prefers {M : I.G.Subgraph} (hM : M.IsMatching)
    {e : BipartiteEdge I.G} {w : U ⊕ V} (hw : M.Adj (.inl e.1.1) w)
    (hp : I.prefers (.inl e.1.1) (.inr e.1.2) w) : I.phiLabel M e = 2 := by
  classical
  have hnm : ¬ M.Adj (.inl e.1.1) (.inr e.1.2) := fun hm ↦ by
    have heq := hM.eq_of_adj_left hm hw
    exact I.prefers_irrefl (.inl e.1.1) e.2 (heq ▸ hp)
  rw [phiLabel, ite_eq_right_iff.mpr fun h ↦ absurd h hnm,
    hM.matchPartner_eq_some_iff.mpr hw]
  simp [hp]

lemma phiLabel_of_matched_prefers_partner {M : I.G.Subgraph} (hM : M.IsMatching)
    {e : BipartiteEdge I.G} {w : U ⊕ V} (hw : M.Adj (.inl e.1.1) w)
    (hp : I.prefers (.inl e.1.1) w (.inr e.1.2)) : I.phiLabel M e = 0 := by
  classical
  have hnm : ¬ M.Adj (.inl e.1.1) (.inr e.1.2) := fun hm ↦ by
    have heq := hM.eq_of_adj_left hw hm
    exact I.prefers_irrefl (.inl e.1.1) e.2 (heq ▸ hp)
  have hnp := I.prefers_asymm (M.adj_sub hw) e.2 hp
  rw [phiLabel, ite_eq_right_iff.mpr fun h ↦ absurd h hnm,
    hM.matchPartner_eq_some_iff.mpr hw]
  simp [hnp]

lemma psiLabel_of_matched_prefers {M : I.G.Subgraph} (hM : M.IsMatching)
    {e : BipartiteEdge I.G} {w : U ⊕ V} (hw : M.Adj (.inr e.1.2) w)
    (hp : I.prefers (.inr e.1.2) (.inl e.1.1) w) : I.psiLabel M e = 2 := by
  classical
  have hnm : ¬ M.Adj (.inl e.1.1) (.inr e.1.2) := fun hm ↦ by
    have heq := hM.eq_of_adj_left hm.symm hw
    exact I.prefers_irrefl (.inr e.1.2) e.2.symm (heq ▸ hp)
  rw [psiLabel, ite_eq_right_iff.mpr fun h ↦ absurd h hnm,
    hM.matchPartner_eq_some_iff.mpr hw]
  simp [hp]

lemma psiLabel_of_matched_prefers_partner {M : I.G.Subgraph} (hM : M.IsMatching)
    {e : BipartiteEdge I.G} {w : U ⊕ V} (hw : M.Adj (.inr e.1.2) w)
    (hp : I.prefers (.inr e.1.2) w (.inl e.1.1)) : I.psiLabel M e = 0 := by
  classical
  have hnm : ¬ M.Adj (.inl e.1.1) (.inr e.1.2) := fun hm ↦ by
    have heq := hM.eq_of_adj_left hw hm.symm
    exact I.prefers_irrefl (.inr e.1.2) e.2.symm (heq ▸ hp)
  have hnp := I.prefers_asymm (M.adj_sub hw) e.2.symm hp
  rw [psiLabel, ite_eq_right_iff.mpr fun h ↦ absurd h hnm,
    hM.matchPartner_eq_some_iff.mpr hw]
  simp [hnp]

lemma phiLabel_cases (M : I.G.Subgraph) (e : BipartiteEdge I.G) :
    I.phiLabel M e = 0 ∨ I.phiLabel M e = 1 ∨ I.phiLabel M e = 2 := by
  rw [phiLabel]; split_ifs
  · exact Or.inr (Or.inl rfl)
  · cases M.matchPartner (.inl e.1.1) with
    | none => simp
    | some w => dsimp only; split_ifs <;> simp

lemma psiLabel_cases (M : I.G.Subgraph) (e : BipartiteEdge I.G) :
    I.psiLabel M e = 0 ∨ I.psiLabel M e = 1 ∨ I.psiLabel M e = 2 := by
  rw [psiLabel]; split_ifs
  · exact Or.inr (Or.inl rfl)
  · cases M.matchPartner (.inr e.1.2) with
    | none => simp
    | some w => dsimp only; split_ifs <;> simp

lemma alphaLabel_eq_neg_iff_phiLabel_eq_zero {M : I.G.Subgraph} {e : BipartiteEdge I.G} :
    I.alphaLabel M e = .neg ↔ I.phiLabel M e = 0 := by
  rw [alphaLabel, phiLabel]
  split_ifs
  · simp
  · cases M.matchPartner (.inl e.1.1) with
    | none => simp
    | some w => dsimp only; split_ifs <;> simp

lemma betaLabel_eq_neg_iff_psiLabel_eq_zero {M : I.G.Subgraph} {e : BipartiteEdge I.G} :
    I.betaLabel M e = .neg ↔ I.psiLabel M e = 0 := by
  rw [betaLabel, psiLabel]
  split_ifs
  · simp
  · cases M.matchPartner (.inr e.1.2) with
    | none => simp
    | some w => dsimp only; split_ifs <;> simp

lemma alphaLabel_eq_pos_iff_phiLabel {M : I.G.Subgraph} {e : BipartiteEdge I.G} :
    I.alphaLabel M e = .pos ↔ ¬ M.Adj (.inl e.1.1) (.inr e.1.2) ∧ I.phiLabel M e ≠ 0 := by
  rw [alphaLabel, phiLabel]
  split_ifs with hm
  · simp [hm]
  · cases M.matchPartner (.inl e.1.1) with
    | none => simp [hm]
    | some w => dsimp only; split_ifs <;> simp [hm]

lemma betaLabel_eq_pos_iff_psiLabel {M : I.G.Subgraph} {e : BipartiteEdge I.G} :
    I.betaLabel M e = .pos ↔ ¬ M.Adj (.inl e.1.1) (.inr e.1.2) ∧ I.psiLabel M e ≠ 0 := by
  rw [betaLabel, psiLabel]
  split_ifs with hm
  · simp [hm]
  · cases M.matchPartner (.inr e.1.2) with
    | none => simp [hm]
    | some w => dsimp only; split_ifs <;> simp [hm]

lemma phiLabel_eq_two_iff {M : I.G.Subgraph} {e : BipartiteEdge I.G} :
    I.phiLabel M e = 2 ↔ ¬ M.Adj (.inl e.1.1) (.inr e.1.2) ∧
      ∃ w, M.matchPartner (.inl e.1.1) = some w ∧ I.prefers (.inl e.1.1) (.inr e.1.2) w := by
  rw [phiLabel]
  split_ifs with hm
  · simp [hm]
  · cases M.matchPartner (.inl e.1.1) with
    | none => simp [hm]
    | some w => dsimp only; split_ifs with hp <;> simp [hm, hp]

lemma psiLabel_eq_two_iff {M : I.G.Subgraph} {e : BipartiteEdge I.G} :
    I.psiLabel M e = 2 ↔ ¬ M.Adj (.inl e.1.1) (.inr e.1.2) ∧
      ∃ w, M.matchPartner (.inr e.1.2) = some w ∧ I.prefers (.inr e.1.2) (.inl e.1.1) w := by
  rw [psiLabel]
  split_ifs with hm
  · simp [hm]
  · cases M.matchPartner (.inr e.1.2) with
    | none => simp [hm]
    | some w => dsimp only; split_ifs with hp <;> simp [hm, hp]

/-- Integer edge weight `w_M(e) = φ_M(e) + ψ_M(e) ∈ {0, 1, 2, 3, 4}` (`\eqref{EQweightSMI3}`). -/
noncomputable def weightZ (M : I.G.Subgraph) (e : BipartiteEdge I.G) : ℤ :=
  I.phiLabel M e + I.psiLabel M e

lemma weightZ_eq_add (M : I.G.Subgraph) (e : BipartiteEdge I.G) :
    I.weightZ M e = I.phiLabel M e + I.psiLabel M e := by rw [weightZ]

/-- Real edge weight `w_M : BipartiteEdge I.G → ℝ` for SMI (`\eqref{EQweightSMI3}`). -/
noncomputable def weight (M : I.G.Subgraph) (e : BipartiteEdge I.G) : ℝ :=
  (I.weightZ M e : ℝ)

lemma weight_eq_coe_weightZ (M : I.G.Subgraph) (e : BipartiteEdge I.G) :
    I.weight M e = (I.weightZ M e : ℝ) := by rw [weight]

lemma weight_eq_add (M : I.G.Subgraph) (e : BipartiteEdge I.G) :
    I.weight M e = (I.phiLabel M e : ℝ) + (I.psiLabel M e : ℝ) := by
  rw [weight_eq_coe_weightZ, weightZ_eq_add]; push_cast; rfl

/-- Majority margin `Δ(M, N)` over all agents `x ∈ U ⊕ V` in the SMI problem. -/
noncomputable def voteDiff [Fintype U] [Fintype V] (M N : I.G.Subgraph) : ℤ :=
  let _ := Classical.propDecidable
  ((Finset.univ.filter fun x : U ⊕ V ↦
      I.prefersOpt x (M.matchPartner x) (N.matchPartner x)).card : ℤ) -
    ((Finset.univ.filter fun x : U ⊕ V ↦
      I.prefersOpt x (N.matchPartner x) (M.matchPartner x)).card : ℤ)

lemma voteDiff_eq [Fintype U] [Fintype V] (M N : I.G.Subgraph)
    [DecidablePred fun x : U ⊕ V ↦ I.prefersOpt x (M.matchPartner x) (N.matchPartner x)]
    [DecidablePred fun x : U ⊕ V ↦ I.prefersOpt x (N.matchPartner x) (M.matchPartner x)] :
    I.voteDiff M N =
      ((Finset.univ.filter fun x : U ⊕ V ↦
          I.prefersOpt x (M.matchPartner x) (N.matchPartner x)).card : ℤ) -
        ((Finset.univ.filter fun x : U ⊕ V ↦
          I.prefersOpt x (N.matchPartner x) (M.matchPartner x)).card : ℤ) := by
  dsimp [voteDiff]; congr

/-- Popularity of a matching `M` in the SMI problem (`Δ(M, N) - Δ(N, M) ≥ 0` for all matchings
`N`). -/
def IsPopular [Fintype U] [Fintype V] (M : I.G.Subgraph) : Prop :=
  M.IsMatching ∧ ∀ N : I.G.Subgraph, N.IsMatching → 0 ≤ I.voteDiff M N - I.voteDiff N M

@[simp, grind =] lemma isPopular_iff [Fintype U] [Fintype V] {M : I.G.Subgraph} :
    I.IsPopular M ↔
      M.IsMatching ∧ ∀ N : I.G.Subgraph, N.IsMatching →
        0 ≤ I.voteDiff M N - I.voteDiff N M := by
  rw [IsPopular]

/-- Optimization-based characterization of popular matchings in SMI. -/
def OptChar [Fintype U] [Fintype V] (M : I.G.Subgraph) : Prop :=
  IsMaxWeightMatching I.G (I.weight M) M

@[simp, grind =] lemma optChar_iff [Fintype U] [Fintype V] {M : I.G.Subgraph} :
    I.OptChar M ↔ IsMaxWeightMatching I.G (I.weight M) M := by
  rw [OptChar]

end General
end StableMatchingIncomplete

end Papers.arxiv_2508_00349
