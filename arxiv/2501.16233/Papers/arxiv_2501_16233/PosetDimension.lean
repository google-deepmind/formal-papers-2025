module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: L. Sunil Chandran, Jinia Ghosh,
   "Boxicity and Cubicity of Divisor Graphs and Power Graphs", arXiv:2501.16233 (v2),
   https://arxiv.org/abs/2501.16233. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.PowerGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Papers.arxiv_2501_16233.ProductGraphs

import Mathlib.Data.Fintype.Order
import Mathlib.Order.Extension.Linear
import Mathlib.Order.WellFoundedSet

/-!
# Poset Dimension, Power-Graph Comparability, and Comparability Chromatic Number

Formalization of the partial-order and poset-dimension foundations from Section 1.2, the
transitive-orientation comparability realization of power graphs from Section 1.3, and Mirsky's
chain-height coloring of comparability graphs from Section 1.6 of L. Sunil Chandran and
Jinia Ghosh, *"Boxicity and Cubicity of Divisor Graphs and Power Graphs"*
([arXiv:2501.16233v2](https://arxiv.org/abs/2501.16233)):

1. Every group power graph `Group.powerGraph G` is the comparability graph of a partial order on
   `G` refining cyclic-subgroup inclusion (`exists_partialOrder_comparabilityGraph_eq_powerGraph`);
2. Bundled linear extensions `PosetLinearExtension P`, set realizers `IsPosetRealizer`, indexed
   realizers `HasIndexedRealizer`, and Dushnik–Miller poset dimension `posetDimension P`, together
   with Szpilrajn existence on finite posets, order-isomorphism invariance
   (`posetDimension_congr`), and the chain characterization
   `posetDimension P = 1 ↔ IsChain (· ≤ ·) Set.univ` (`posetDimension_eq_one_iff_isChain`);
3. Chain-height vertex coloring (`posetChainHeight`) of `comparabilityGraph P`, proving that
   chromatic number equals clique number (`chromaticNumber_comparabilityGraph_eq_cliqueNum`).

## Main declarations

- **Power graph comparability**:
  `Papers.arxiv_2501_16233.exists_partialOrder_comparabilityGraph_eq_powerGraph`.
- **Linear extensions, realizers, and poset dimension**:
  `Papers.arxiv_2501_16233.PosetLinearExtension`,
  `Papers.arxiv_2501_16233.PosetLinearExtension.lt`,
  `Papers.arxiv_2501_16233.PosetLinearExtension.ofInjective`,
  `Papers.arxiv_2501_16233.IsPosetRealizer`,
  `Papers.arxiv_2501_16233.isPosetRealizer_iff_incomparable`,
  `Papers.arxiv_2501_16233.HasIndexedRealizer`,
  `Papers.arxiv_2501_16233.posetDimension`,
  `Papers.arxiv_2501_16233.posetDimension_pos`,
  `Papers.arxiv_2501_16233.posetDimension_le_iff_hasIndexedRealizer`,
  `Papers.arxiv_2501_16233.posetDimension_congr`,
  `Papers.arxiv_2501_16233.posetDimension_eq_one_iff_isChain`.
- **Comparability chromatic and clique numbers**:
  `Papers.arxiv_2501_16233.isClique_comparabilityGraph_iff_isChain`,
  `Papers.arxiv_2501_16233.posetChainHeight`,
  `Papers.arxiv_2501_16233.posetChainHeight_spec`,
  `Papers.arxiv_2501_16233.chromaticNumber_comparabilityGraph_eq_cliqueNum`,
  `Papers.arxiv_2501_16233.toNat_chromaticNumber_comparabilityGraph`.

## Source correspondence

Anchored to `main.tex`:
- Section 1.2 definitions (lines 229–238): `PosetLinearExtension`, `IsPosetRealizer`,
  `isPosetRealizer_iff_incomparable`, `posetDimension`.
- Section 1.3 comparability of power graphs (line 261):
  `exists_partialOrder_comparabilityGraph_eq_powerGraph`.
- Section 1.6 comparability chromatic number equals clique number (line 388):
  `isClique_comparabilityGraph_iff_isChain`, `chromaticNumber_comparabilityGraph_eq_cliqueNum`,
  `toNat_chromaticNumber_comparabilityGraph`.
-/

@[expose] public section

namespace Papers.arxiv_2501_16233

/-! ### Transitive orientation of power graphs -/

/-- Every group `G` admits a partial order whose comparability graph equals `Group.powerGraph G`,
orienting edges strictly across cyclic subgroups and breaking ties within generator classes via a
well-ordering. -/
theorem exists_partialOrder_comparabilityGraph_eq_powerGraph (G : Type*) [Group G] :
    ∃ inst : PartialOrder G, @comparabilityGraph G inst.toLE = Group.powerGraph G := by
  let r : G → G → Prop := WellOrderingRel
  have hirr : ∀ x : G, ¬ r x x := fun x ↦ irrefl_of r x
  have htr : ∀ {x y z : G}, r x y → r y z → r x z := fun h₁ h₂ ↦ trans_of r h₁ h₂
  have htri : ∀ x y : G, r x y ∨ x = y ∨ r y x := fun x y ↦ trichotomous_of r x y
  let leG : G → G → Prop := fun x y ↦
    x = y ∨ Subgroup.zpowers x < Subgroup.zpowers y ∨
      (Subgroup.zpowers x = Subgroup.zpowers y ∧ r x y)
  let inst : PartialOrder G :=
    { le := leG
      le_refl := fun x ↦ Or.inl rfl
      le_trans := fun x y z hxy hyz ↦ by
        rcases hxy with rfl | hlt₁ | ⟨heq₁, hr₁⟩
        · exact hyz
        · rcases hyz with rfl | hlt₂ | ⟨heq₂, _⟩
          · exact Or.inr (Or.inl hlt₁)
          · exact Or.inr (Or.inl (hlt₁.trans hlt₂))
          · exact Or.inr (Or.inl (hlt₁.trans_eq heq₂))
        · rcases hyz with rfl | hlt₂ | ⟨heq₂, hr₂⟩
          · exact Or.inr (Or.inr ⟨heq₁, hr₁⟩)
          · exact Or.inr (Or.inl (heq₁.trans_lt hlt₂))
          · exact Or.inr (Or.inr ⟨heq₁.trans heq₂, htr hr₁ hr₂⟩)
      le_antisymm := fun x y hxy hyx ↦ by
        rcases hxy with rfl | hlt₁ | ⟨heq₁, hr₁⟩
        · rfl
        · rcases hyx with rfl | hlt₂ | ⟨heq₂, _⟩
          · rfl
          · exact (lt_asymm hlt₁ hlt₂).elim
          · exact (ne_of_lt hlt₁ heq₂.symm).elim
        · rcases hyx with rfl | hlt₂ | ⟨_, hr₂⟩
          · rfl
          · exact (ne_of_lt hlt₂ heq₁.symm).elim
          · exact (hirr x (htr hr₁ hr₂)).elim }
  refine ⟨inst, ?_⟩
  ext x y
  change (x ≠ y ∧ (leG x y ∨ leG y x)) ↔ (Group.powerGraph G).Adj x y
  rw [Group.powerGraph_adj, ← Subgroup.zpowers_le, ← Subgroup.zpowers_le]
  refine and_congr_right fun hne ↦ ⟨?_, ?_⟩
  · rintro ((rfl | hlt | ⟨heq, _⟩) | (rfl | hlt | ⟨heq, _⟩))
    · exact (hne rfl).elim
    · exact Or.inl hlt.le
    · exact Or.inl heq.le
    · exact (hne rfl).elim
    · exact Or.inr hlt.le
    · exact Or.inr heq.le
  · rintro (hle | hle)
    · rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inl (Or.inr (Or.inl hlt))
      · rcases htri x y with hxy | rfl | hyx
        · exact Or.inl (Or.inr (Or.inr ⟨heq, hxy⟩))
        · exact (hne rfl).elim
        · exact Or.inr (Or.inr (Or.inr ⟨heq.symm, hyx⟩))
    · rcases lt_or_eq_of_le hle with hlt | heq
      · exact Or.inr (Or.inr (Or.inl hlt))
      · rcases htri x y with hxy | rfl | hyx
        · exact Or.inl (Or.inr (Or.inr ⟨heq.symm, hxy⟩))
        · exact (hne rfl).elim
        · exact Or.inr (Or.inr (Or.inr ⟨heq, hyx⟩))

/-! ### Linear extensions, realizers, and Dushnik–Miller poset dimension -/

/-- A linear extension of a partial order `P` is a linear order relation `le` on `P` extending the
partial order of `P`. -/
@[ext]
structure PosetLinearExtension (P : Type*) [PartialOrder P] where
  /-- Underlying total order relation of the linear extension. -/
  le : P → P → Prop
  /-- Proof that `le` is a linear order on `P`. -/
  isLinearOrder : IsLinearOrder P le
  /-- Compatibility with the ambient partial order on `P`. -/
  le_of_le : ∀ ⦃x y : P⦄, x ≤ y → le x y

/-- Strict order relation `L.lt x y` associated to a linear extension `L`. -/
def PosetLinearExtension.lt {P : Type*} [PartialOrder P] (L : PosetLinearExtension P)
    (x y : P) : Prop :=
  L.le x y ∧ x ≠ y

/-- Definitional unfolding of `PosetLinearExtension.lt`. -/
theorem PosetLinearExtension.lt_def {P : Type*} [PartialOrder P] (L : PosetLinearExtension P)
    (x y : P) : L.lt x y = (L.le x y ∧ x ≠ y) := rfl

@[simp, grind =]
theorem PosetLinearExtension.lt_iff {P : Type*} [PartialOrder P] {L : PosetLinearExtension P}
    {x y : P} : L.lt x y ↔ L.le x y ∧ x ≠ y := Iff.rfl

/-- Reflexivity of `L.le`. -/
theorem PosetLinearExtension.refl {P : Type*} [PartialOrder P] (L : PosetLinearExtension P)
    (x : P) : L.le x x := by
  have _ := L.isLinearOrder
  exact refl_of L.le x

/-- Transitivity of `L.le`. -/
theorem PosetLinearExtension.trans {P : Type*} [PartialOrder P] (L : PosetLinearExtension P)
    {x y z : P} (hxy : L.le x y) (hyz : L.le y z) : L.le x z := by
  have _ := L.isLinearOrder
  exact trans_of L.le hxy hyz

/-- Antisymmetry of `L.le`. -/
theorem PosetLinearExtension.antisymm {P : Type*} [PartialOrder P] (L : PosetLinearExtension P)
    {x y : P} (hxy : L.le x y) (hyx : L.le y x) : x = y := by
  have _ := L.isLinearOrder
  exact _root_.antisymm hxy hyx

/-- Totality of `L.le`. -/
theorem PosetLinearExtension.total {P : Type*} [PartialOrder P] (L : PosetLinearExtension P)
    (x y : P) : L.le x y ∨ L.le y x := by
  have _ := L.isLinearOrder
  exact total_of L.le x y

/-- Strict order compatibility: `x < y` in `P` implies `L.lt x y`. -/
theorem PosetLinearExtension.lt_of_lt {P : Type*} [PartialOrder P] (L : PosetLinearExtension P)
    {x y : P} (hxy : x < y) : L.lt x y :=
  ⟨L.le_of_le hxy.le, hxy.ne⟩

/-- Irreflexivity of `L.lt`. -/
theorem PosetLinearExtension.lt_irrefl {P : Type*} [PartialOrder P] (L : PosetLinearExtension P)
    (x : P) : ¬ L.lt x x := fun h ↦ h.2 rfl

/-- Asymmetry of `L.lt`. -/
theorem PosetLinearExtension.lt_asymm {P : Type*} [PartialOrder P] (L : PosetLinearExtension P)
    {x y : P} (hxy : L.lt x y) : ¬ L.lt y x :=
  fun hyx ↦ hxy.2 (L.antisymm hxy.1 hyx.1)

/-- Transitivity of `L.lt` with `L.le` on the right. -/
theorem PosetLinearExtension.lt_of_lt_of_le {P : Type*} [PartialOrder P]
    (L : PosetLinearExtension P) {x y z : P} (hxy : L.lt x y) (hyz : L.le y z) : L.lt x z :=
  ⟨L.trans hxy.1 hyz, fun hxz ↦ hxy.2 (L.antisymm hxy.1 (hxz ▸ hyz))⟩

/-- Transitivity of `L.le` with `L.lt` on the right. -/
theorem PosetLinearExtension.lt_of_le_of_lt {P : Type*} [PartialOrder P]
    (L : PosetLinearExtension P) {x y z : P} (hxy : L.le x y) (hyz : L.lt y z) : L.lt x z :=
  ⟨L.trans hxy hyz.1, fun hxz ↦ hyz.2 (L.antisymm hyz.1 (hxz ▸ hxy))⟩

/-- Negation of `L.lt x y` for distinct `x ≠ y` flips to `L.lt y x`. -/
theorem PosetLinearExtension.lt_of_not_lt {P : Type*} [PartialOrder P]
    (L : PosetLinearExtension P) {x y : P} (hne : x ≠ y) (h : ¬ L.lt x y) : L.lt y x := by
  rcases L.total x y with hxy | hyx
  · exact (h ⟨hxy, hne⟩).elim
  · exact ⟨hyx, hne.symm⟩

/-- Pulling back a `LinearOrder α` along an injective monotone map `f : P → α` yields a linear
extension of `P`. -/
def PosetLinearExtension.ofInjective {P α : Type*} [PartialOrder P] [LinearOrder α]
    (f : P → α) (hf_inj : Function.Injective f) (hf_mono : Monotone f) :
    PosetLinearExtension P where
  le x y := f x ≤ f y
  isLinearOrder :=
    { refl := fun _ ↦ le_rfl
      trans := fun _ _ _ ↦ le_trans
      antisymm := fun _ _ h₁ h₂ ↦ hf_inj (le_antisymm h₁ h₂)
      total := fun x y ↦ le_total (f x) (f y) }
  le_of_le _ _ hxy := hf_mono hxy

@[simp, grind =]
theorem PosetLinearExtension.ofInjective_le {P α : Type*} [PartialOrder P] [LinearOrder α]
    (f : P → α) (hf_inj : Function.Injective f) (hf_mono : Monotone f) {x y : P} :
    (PosetLinearExtension.ofInjective f hf_inj hf_mono).le x y ↔ f x ≤ f y := Iff.rfl

/-- Extending an auxiliary partial order relation `r` refining `(· ≤ ·)` on `P` to a
`PosetLinearExtension P` via Szpilrajn's theorem. -/
theorem exists_posetLinearExtension_extending {P : Type*} [PartialOrder P]
    (r : P → P → Prop) [IsPartialOrder P r] (hr : ∀ ⦃x y : P⦄, x ≤ y → r x y) :
    ∃ L : PosetLinearExtension P, ∀ ⦃x y : P⦄, r x y → L.le x y := by
  obtain ⟨s, hs_lin, hrs⟩ := extend_partialOrder r
  exact ⟨⟨s, hs_lin, fun x y hxy ↦ hrs x y (hr hxy)⟩, fun x y hxy ↦ hrs x y hxy⟩

/-- Every partial order admits at least one linear extension (Szpilrajn's extension theorem). -/
instance instNonemptyPosetLinearExtension (P : Type*) [PartialOrder P] :
    Nonempty (PosetLinearExtension P) := by
  obtain ⟨L, _⟩ := exists_posetLinearExtension_extending (P := P) (· ≤ ·) fun _ _ h ↦ h
  exact ⟨L⟩

/-- On a finite poset `P`, the type of linear extensions `PosetLinearExtension P` is finite. -/
instance instFinitePosetLinearExtension (P : Type*) [PartialOrder P] [Finite P] :
    Finite (PosetLinearExtension P) :=
  Finite.of_injective PosetLinearExtension.le fun _ _ h ↦ PosetLinearExtension.ext h

/-- A subset `R : Set (PosetLinearExtension P)` is a realizer of `P` if for all distinct `x, y : P`,
`x < y` in `P` iff `L.lt x y` for every `L ∈ R`. -/
def IsPosetRealizer {P : Type*} [PartialOrder P] (R : Set (PosetLinearExtension P)) : Prop :=
  ∀ ⦃x y : P⦄, x ≠ y → (x < y ↔ ∀ L ∈ R, L.lt x y)

/-- Definitional unfolding of `IsPosetRealizer`. -/
theorem isPosetRealizer_def {P : Type*} [PartialOrder P] (R : Set (PosetLinearExtension P)) :
    IsPosetRealizer R = ∀ ⦃x y : P⦄, x ≠ y → (x < y ↔ ∀ L ∈ R, L.lt x y) := rfl

@[simp, grind =]
theorem isPosetRealizer_iff {P : Type*} [PartialOrder P] {R : Set (PosetLinearExtension P)} :
    IsPosetRealizer R ↔ ∀ ⦃x y : P⦄, x ≠ y → (x < y ↔ ∀ L ∈ R, L.lt x y) := Iff.rfl

/-- Characterization of a nonempty realizer `R` via reversal of incomparable pairs: `R` is a
realizer iff for every incomparable pair `x, y`, there exist `L₁, L₂ ∈ R` with `L₁.lt x y` and
`L₂.lt y x`. -/
theorem isPosetRealizer_iff_incomparable {P : Type*} [PartialOrder P]
    {R : Set (PosetLinearExtension P)} (hne : R.Nonempty) :
    IsPosetRealizer R ↔
      ∀ ⦃x y : P⦄, ¬ x ≤ y → ¬ y ≤ x → (∃ L₁ ∈ R, L₁.lt x y) ∧ (∃ L₂ ∈ R, L₂.lt y x) := by
  obtain ⟨L₀, hL₀⟩ := hne
  constructor
  · intro hR x y hnxy hnyx
    have hxy_ne : x ≠ y := fun h ↦ hnxy h.le
    have h1 : ¬ ∀ L ∈ R, L.lt x y := fun hall ↦ hnxy ((hR hxy_ne).mpr hall).le
    have h2 : ¬ ∀ L ∈ R, L.lt y x := fun hall ↦ hnyx ((hR hxy_ne.symm).mpr hall).le
    push Not at h1 h2
    obtain ⟨L₂, hL₂, hn₂⟩ := h1
    obtain ⟨L₁, hL₁, hn₁⟩ := h2
    exact ⟨⟨L₁, hL₁, L₁.lt_of_not_lt hxy_ne.symm hn₁⟩, ⟨L₂, hL₂, L₂.lt_of_not_lt hxy_ne hn₂⟩⟩
  · intro hinc x y hxy_ne
    refine ⟨fun hlt L _ ↦ L.lt_of_lt hlt, fun hall ↦ ?_⟩
    by_cases hxy : x ≤ y
    · exact lt_of_le_of_ne hxy hxy_ne
    · by_cases hyx : y ≤ x
      · exact (L₀.lt_asymm (hall L₀ hL₀) (L₀.lt_of_lt (lt_of_le_of_ne hyx hxy_ne.symm))).elim
      · obtain ⟨_, L₂, hL₂, hlt₂⟩ := hinc hxy hyx
        exact (L₂.lt_asymm (hall L₂ hL₂) hlt₂).elim

/-- `HasIndexedRealizer P k` holds when `0 < k` and there exists a family of `k` linear extensions
realizing `P`. -/
def HasIndexedRealizer (P : Type*) [PartialOrder P] (k : ℕ) : Prop :=
  0 < k ∧ ∃ L : Fin k → PosetLinearExtension P,
    ∀ ⦃x y : P⦄, x ≠ y → (x < y ↔ ∀ i, (L i).lt x y)

/-- Definitional unfolding of `HasIndexedRealizer`. -/
theorem hasIndexedRealizer_def (P : Type*) [PartialOrder P] (k : ℕ) :
    HasIndexedRealizer P k =
      (0 < k ∧ ∃ L : Fin k → PosetLinearExtension P,
        ∀ ⦃x y : P⦄, x ≠ y → (x < y ↔ ∀ i, (L i).lt x y)) := rfl

/-- The Dushnik–Miller poset dimension `posetDimension P` of a partial order `P`, defined as the
smallest positive integer `k` for which `P` admits a finite realizer `R` of cardinality `k`. -/
noncomputable def posetDimension (P : Type*) [PartialOrder P] : ℕ :=
  sInf {k : ℕ | 0 < k ∧ ∃ R : Finset (PosetLinearExtension P),
    R.card = k ∧ IsPosetRealizer (R : Set (PosetLinearExtension P))}

/-- Definitional unfolding of `posetDimension`. -/
theorem posetDimension_def (P : Type*) [PartialOrder P] :
    posetDimension P =
      sInf {k : ℕ | 0 < k ∧ ∃ R : Finset (PosetLinearExtension P),
        R.card = k ∧ IsPosetRealizer (R : Set (PosetLinearExtension P))} := rfl

private theorem exists_posetLinearExtension_lt_of_not_le {P : Type*} [PartialOrder P]
    {a b : P} (hnot : ¬ b ≤ a) : ∃ L : PosetLinearExtension P, L.lt a b := by
  let r : P → P → Prop := fun x y ↦ x ≤ y ∨ (x ≤ a ∧ b ≤ y)
  have hr_po : IsPartialOrder P r :=
    { refl := fun x ↦ Or.inl le_rfl
      trans := fun x y z hxy hyz ↦ by
        rcases hxy with h₁ | ⟨hxa, hby⟩ <;> rcases hyz with h₂ | ⟨hy, hbz⟩
        · exact Or.inl (h₁.trans h₂)
        · exact Or.inr ⟨h₁.trans hy, hbz⟩
        · exact Or.inr ⟨hxa, hby.trans h₂⟩
        · exact (hnot (hby.trans hy)).elim
      antisymm := fun x y hxy hyx ↦ by
        rcases hxy with h₁ | ⟨hxa, hby⟩ <;> rcases hyx with h₂ | ⟨hya, hbx⟩
        · exact le_antisymm h₁ h₂
        · exact (hnot (hbx.trans (h₁.trans hya))).elim
        · exact (hnot (hby.trans (h₂.trans hxa))).elim
        · exact (hnot (hbx.trans hxa)).elim }
  obtain ⟨L, hL⟩ := exists_posetLinearExtension_extending r (fun _ _ h ↦ Or.inl h)
  exact ⟨L, hL (Or.inr ⟨le_rfl, le_rfl⟩), fun hab ↦ hnot (hab ▸ le_rfl)⟩

/-- Every finite partial order admits a finite realizer of positive cardinality. -/
theorem exists_finset_realizer_of_finite (P : Type*) [PartialOrder P] [Finite P] :
    ∃ k : ℕ, 0 < k ∧ ∃ R : Finset (PosetLinearExtension P),
      R.card = k ∧ IsPosetRealizer (R : Set (PosetLinearExtension P)) := by
  classical
  let _ : Fintype (PosetLinearExtension P) := Fintype.ofFinite (PosetLinearExtension P)
  let R : Finset (PosetLinearExtension P) := Finset.univ
  obtain ⟨L₀⟩ := instNonemptyPosetLinearExtension P
  have hpos : 0 < R.card := Finset.card_pos.mpr ⟨L₀, Finset.mem_univ L₀⟩
  refine ⟨R.card, hpos, R, rfl, fun x y hne ↦ ⟨fun hlt L _ ↦ L.lt_of_lt hlt, fun hall ↦ ?_⟩⟩
  by_contra hnot_lt
  have hnot_le : ¬ x ≤ y := fun hle ↦ hnot_lt (lt_of_le_of_ne hle hne)
  obtain ⟨L, hL⟩ := exists_posetLinearExtension_lt_of_not_le hnot_le
  exact L.lt_asymm (hall L (Finset.mem_univ L)) hL

/-- For every finite partial order `P`, `0 < posetDimension P`. -/
theorem posetDimension_pos (P : Type*) [PartialOrder P] [Finite P] : 0 < posetDimension P := by
  have hne : {k : ℕ | 0 < k ∧ ∃ R : Finset (PosetLinearExtension P),
      R.card = k ∧ IsPosetRealizer (R : Set (PosetLinearExtension P))}.Nonempty :=
    exists_finset_realizer_of_finite P
  have hmem := Nat.sInf_mem hne
  exact hmem.1

/-- Any indexed realizer `L : Fin k → PosetLinearExtension P` with `0 < k` bounds
`posetDimension P ≤ k`. -/
theorem posetDimension_le_of_hasIndexedRealizer {P : Type*} [PartialOrder P] {k : ℕ}
    (hk : HasIndexedRealizer P k) : posetDimension P ≤ k := by
  classical
  obtain ⟨hk_pos, L, hL⟩ := hk
  let R : Finset (PosetLinearExtension P) := Finset.univ.image L
  have hR_pos : 0 < R.card :=
    Finset.card_pos.mpr ⟨L ⟨0, hk_pos⟩, Finset.mem_image_of_mem L (Finset.mem_univ _)⟩
  have hR_le : R.card ≤ k := Finset.card_image_le.trans_eq (Fintype.card_fin k)
  have hR_real : IsPosetRealizer (R : Set (PosetLinearExtension P)) := by
    intro x y hne
    rw [hL hne]
    exact ⟨fun h M hM ↦ by obtain ⟨i, -, rfl⟩ := Finset.mem_image.mp hM; exact h i,
      fun h i ↦ h (L i) (Finset.mem_image_of_mem L (Finset.mem_univ i))⟩
  have hmem : R.card ∈ {m : ℕ | 0 < m ∧ ∃ S : Finset (PosetLinearExtension P),
      S.card = m ∧ IsPosetRealizer (S : Set (PosetLinearExtension P))} :=
    ⟨hR_pos, R, rfl, hR_real⟩
  exact (Nat.sInf_le hmem).trans hR_le

/-- On a finite poset `P`, `posetDimension P` itself admits an indexed realizer. -/
theorem hasIndexedRealizer_posetDimension (P : Type*) [PartialOrder P] [Finite P] :
    HasIndexedRealizer P (posetDimension P) := by
  have hne : {k : ℕ | 0 < k ∧ ∃ R : Finset (PosetLinearExtension P),
      R.card = k ∧ IsPosetRealizer (R : Set (PosetLinearExtension P))}.Nonempty :=
    exists_finset_realizer_of_finite P
  obtain ⟨hpos, R, hcard, hR⟩ := Nat.sInf_mem hne
  let e : Fin (posetDimension P) ≃ R :=
    (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hcard]; rfl)).symm
  refine ⟨hpos, fun i ↦ (e i).1, fun x y hne ↦ ?_⟩
  rw [hR hne]
  exact ⟨fun h i ↦ h (e i).1 (e i).2, fun h L hL ↦ by
    simpa using h (e.symm ⟨L, hL⟩)⟩

/-- On a finite poset `P`, `posetDimension P ≤ k` iff `HasIndexedRealizer P k`. -/
theorem posetDimension_le_iff_hasIndexedRealizer {P : Type*} [PartialOrder P] [Finite P] {k : ℕ} :
    posetDimension P ≤ k ↔ HasIndexedRealizer P k := by
  refine ⟨fun hle ↦ ?_, posetDimension_le_of_hasIndexedRealizer⟩
  obtain ⟨hd_pos, L, hL⟩ := hasIndexedRealizer_posetDimension P
  have hk_pos : 0 < k := lt_of_lt_of_le hd_pos hle
  refine ⟨hk_pos, fun j ↦ if hj : j.1 < posetDimension P then L ⟨j.1, hj⟩ else L ⟨0, hd_pos⟩,
    fun x y hne ↦ ?_⟩
  rw [hL hne]
  refine ⟨fun h j ↦ ?_, fun h i ↦ ?_⟩
  · dsimp only; split_ifs with hj <;> exact h _
  · have hj := h ⟨i.1, lt_of_lt_of_le i.2 hle⟩
    simpa [i.2] using hj

/-- Transport of linear extensions along an order isomorphism `e : P ≃o Q`. -/
def posetLinearExtensionEquiv {P Q : Type*} [PartialOrder P] [PartialOrder Q] (e : P ≃o Q) :
    PosetLinearExtension P ≃ PosetLinearExtension Q where
  toFun L :=
    { le := fun a b ↦ L.le (e.symm a) (e.symm b)
      isLinearOrder :=
        { refl := fun a ↦ L.refl (e.symm a)
          trans := fun _ _ _ ↦ L.trans
          antisymm := fun _ _ h₁ h₂ ↦ e.symm.injective (L.antisymm h₁ h₂)
          total := fun a b ↦ L.total (e.symm a) (e.symm b) }
      le_of_le := fun _ _ hab ↦ L.le_of_le (e.symm.monotone hab) }
  invFun M :=
    { le := fun x y ↦ M.le (e x) (e y)
      isLinearOrder :=
        { refl := fun x ↦ M.refl (e x)
          trans := fun _ _ _ ↦ M.trans
          antisymm := fun _ _ h₁ h₂ ↦ e.injective (M.antisymm h₁ h₂)
          total := fun x y ↦ M.total (e x) (e y) }
      le_of_le := fun _ _ hxy ↦ M.le_of_le (e.monotone hxy) }
  left_inv L := by ext x y; simp
  right_inv M := by ext a b; simp

private theorem posetDimension_le_of_orderIso {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] (f : P ≃o Q) : posetDimension Q ≤ posetDimension P := by
  obtain ⟨hd, L, hL⟩ := hasIndexedRealizer_posetDimension P
  refine posetDimension_le_of_hasIndexedRealizer ⟨hd, fun i ↦ posetLinearExtensionEquiv f (L i),
    fun a b hne ↦ ?_⟩
  have hne' : f.symm a ≠ f.symm b := f.symm.injective.ne hne
  have hlt_iff : a < b ↔ f.symm a < f.symm b := f.symm.lt_iff_lt.symm
  rw [hlt_iff, hL hne']
  exact forall_congr' fun i ↦ and_congr Iff.rfl (not_congr f.symm.injective.eq_iff)

/-- Poset dimension is invariant under order isomorphism on finite posets. -/
theorem posetDimension_congr {P Q : Type*} [PartialOrder P] [PartialOrder Q]
    [Finite P] [Finite Q] (e : P ≃o Q) : posetDimension P = posetDimension Q :=
  le_antisymm (posetDimension_le_of_orderIso e.symm) (posetDimension_le_of_orderIso e)

/-- A finite poset has poset dimension `1` if and only if it is a chain. -/
theorem posetDimension_eq_one_iff_isChain {P : Type*} [PartialOrder P] [Finite P] :
    posetDimension P = 1 ↔ IsChain (· ≤ ·) (Set.univ : Set P) := by
  have hpos := posetDimension_pos P
  have h1 : posetDimension P = 1 ↔ posetDimension P ≤ 1 := ⟨fun h ↦ h.le, fun h ↦ by omega⟩
  rw [h1, posetDimension_le_iff_hasIndexedRealizer]
  constructor
  · rintro ⟨_, L, hL⟩ x _ y _ hne
    rcases (L 0).total x y with hxy | hyx
    · exact Or.inl (((hL hne).mpr fun i ↦ by rw [Fin.eq_zero i]; exact ⟨hxy, hne⟩).le)
    · exact Or.inr (((hL hne.symm).mpr fun i ↦ by rw [Fin.eq_zero i]; exact ⟨hyx, hne.symm⟩).le)
  · intro hchain
    let L : PosetLinearExtension P :=
      { le := (· ≤ ·)
        isLinearOrder :=
          { refl := le_refl
            trans := fun _ _ _ ↦ le_trans
            antisymm := fun _ _ ↦ le_antisymm
            total := fun x y ↦ by
              by_cases h : x = y
              · exact Or.inl h.le
              · exact hchain trivial trivial h }
        le_of_le := fun _ _ h ↦ h }
    exact ⟨Nat.one_pos, fun _ ↦ L, fun x y hne ↦
      ⟨fun hlt _ ↦ ⟨hlt.le, hne⟩, fun hall ↦ lt_of_le_of_ne (hall 0).1 hne⟩⟩

/-! ### Chains, height coloring, and chromatic number of comparability graphs -/

/-- A subset `s : Set P` of a partial order `P` is a clique in `comparabilityGraph P` if and only
if `s` is a chain in `P`. -/
theorem isClique_comparabilityGraph_iff_isChain {P : Type*} [PartialOrder P] {s : Set P} :
    (comparabilityGraph P).IsClique s ↔ IsChain (· ≤ ·) s := by
  simp only [SimpleGraph.IsClique, Set.Pairwise, comparabilityGraph_adj]
  exact forall₅_congr fun _ _ _ _ hne ↦ ⟨fun h ↦ h.2, fun h ↦ ⟨hne, h⟩⟩

/-- Maximum cardinality of a chain in `P` bounded above by `x` (Mirsky's chain height). -/
noncomputable def posetChainHeight {P : Type*} [PartialOrder P] [Finite P] (x : P) : ℕ := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  exact (Finset.univ.powerset.filter fun C : Finset P ↦
    IsChain (· ≤ ·) (C : Set P) ∧ ∀ z ∈ C, z ≤ x).sup Finset.card

/-- Mirsky's height bounds and strict monotonicity: `1 ≤ posetChainHeight x ≤ cliqueNum`, and
`x < y` implies `posetChainHeight x < posetChainHeight y`. -/
theorem posetChainHeight_spec {P : Type*} [PartialOrder P] [Finite P] :
    (∀ x : P, 1 ≤ posetChainHeight x ∧ posetChainHeight x ≤ (comparabilityGraph P).cliqueNum) ∧
    ∀ ⦃x y : P⦄, x < y → posetChainHeight x < posetChainHeight y := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  let fam : P → Finset (Finset P) := fun x ↦
    Finset.univ.powerset.filter fun C : Finset P ↦
      IsChain (· ≤ ·) (C : Set P) ∧ ∀ z ∈ C, z ≤ x
  have h_eq : ∀ x : P, posetChainHeight x = (fam x).sup Finset.card := fun _ ↦ by
    simp [posetChainHeight, fam]
  have hsing : ∀ x : P, ({x} : Finset P) ∈ fam x := fun x ↦ by
    simp [fam]
  refine ⟨fun x ↦ ⟨?_, ?_⟩, fun x y hxy ↦ ?_⟩
  · rw [h_eq x]
    exact (show 1 = ({x} : Finset P).card by simp).trans_le (Finset.le_sup (hsing x))
  · rw [h_eq x]
    refine Finset.sup_le fun C hC ↦ ?_
    have hchain : IsChain (· ≤ ·) (C : Set P) := (Finset.mem_filter.mp hC).2.1
    exact (isClique_comparabilityGraph_iff_isChain.mpr hchain).card_le_cliqueNum
  · rw [h_eq x, h_eq y]
    obtain ⟨C, hC, hcard⟩ := Finset.exists_mem_eq_sup (fam x) ⟨{x}, hsing x⟩ Finset.card
    obtain ⟨hchain, hle_x⟩ := (Finset.mem_filter.mp hC).2
    have hy_not : y ∉ C := fun hyC ↦ lt_irrefl x (hxy.trans_le (hle_x y hyC))
    have hins : insert y C ∈ fam y := by
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_powerset.mpr (Finset.subset_univ _), ?_, fun z hz ↦ ?_⟩
      · rw [Finset.coe_insert]
        exact hchain.insert fun z hz _ ↦ Or.inr ((hle_x z hz).trans hxy.le)
      · rcases Finset.mem_insert.mp hz with rfl | hzC
        · exact le_rfl
        · exact (hle_x z hzC).trans hxy.le
    calc (fam x).sup Finset.card
        = C.card := hcard
      _ < (insert y C).card := by rw [Finset.card_insert_of_notMem hy_not]; omega
      _ ≤ (fam y).sup Finset.card := Finset.le_sup hins

/-- In the comparability graph of any finite partial order `P`, the chromatic number equals the
clique number (Mirsky's height coloring). -/
theorem chromaticNumber_comparabilityGraph_eq_cliqueNum (P : Type*) [PartialOrder P] [Finite P] :
    (comparabilityGraph P).chromaticNumber = ((comparabilityGraph P).cliqueNum : ℕ∞) := by
  classical
  let _ : Fintype P := Fintype.ofFinite P
  obtain ⟨hbounds, hstrict⟩ := posetChainHeight_spec (P := P)
  have hcol : (comparabilityGraph P).Colorable (comparabilityGraph P).cliqueNum :=
    ⟨SimpleGraph.Coloring.mk
      (fun x ↦ ⟨posetChainHeight x - 1, by have := hbounds x; omega⟩)
      fun {x y} hadj heq ↦ by
        have hval : posetChainHeight x - 1 = posetChainHeight y - 1 := congrArg Fin.val heq
        have hx := (hbounds x).1
        have hy := (hbounds y).1
        rcases comparabilityGraph_adj_iff_lt.mp hadj with hlt | hlt
        · have := hstrict hlt; omega
        · have := hstrict hlt; omega⟩
  exact le_antisymm hcol.chromaticNumber_le (comparabilityGraph P).cliqueNum_le_chromaticNumber

/-- Natural-number projection of `chromaticNumber_comparabilityGraph_eq_cliqueNum`. -/
@[simp]
theorem toNat_chromaticNumber_comparabilityGraph (P : Type*) [PartialOrder P] [Finite P] :
    (comparabilityGraph P).chromaticNumber.toNat = (comparabilityGraph P).cliqueNum := by
  rw [chromaticNumber_comparabilityGraph_eq_cliqueNum, ENat.toNat_natCast]

end Papers.arxiv_2501_16233

end
