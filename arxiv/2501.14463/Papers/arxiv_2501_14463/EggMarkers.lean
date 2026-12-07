module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sebastián Barbieri, Nicanor
   Carrasco-Vargas, Paola Rivera-Burgos, "The automorphism group of a strongly irreducible
   subshift on a group", arXiv:2501.14463, https://arxiv.org/abs/2501.14463. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_14463.Markers
public import Papers.arxiv_2501_14463.Automorphisms

import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Group

/-!
# Egg Markers, Egg Models, and Egg Automorphisms

This module formalizes Section 4 (lines 1055–1254) of Barbieri,
Carrasco-Vargas, and Rivera-Burgos, *"The automorphism group of a strongly irreducible subshift
on a group"* (`arXiv:2501.14463v2`), under standard Lean axioms.

## Source correspondence

* `main.tex` (`arXiv:2501.14463v2`,
  lines 1055–1254):
  * Egg markers: `IsEggMarker`,
    `IsEggMarkerRealizes`.
  * Egg models (lines 1133–1143): `EggSymbol`, `eggModelMap`, `eggModelSubshift`, `eggModelProj`.
  * Egg exchanges (Lemma 4.2, lines 1144–1161): `eggPositions`,
    `eggExchange`, `eggExchange_well_defined`, `eggExchange_mem`,
    `eggExchange_apply_eq_of_isFaithful`, `eggExchange_mem_of_isFaithful`,
    `not_lem_egg_exchanges_well_defined_without_faithful`.
  * Egg automorphisms: `eggAutSubgroup`, `EggAut`, `eggAutPsi`,
    `lem_master_replacement`, `eggPermAutHom`, `cor_automorfismo_reemplazos_bien_definido`.
  * Complete egg markers (Definition 4.6, lines 1251–1253):
    `AdmitsCompleteEggMarkers`, `exists_eggMarker_fullShift_int`.

## Formalization Notes

* Lemma 4.2 (`main.tex:1144-1161`) asserts `x_θ ∈ X` and
  well-definedness of `x_θ` for every `θ : Δ_x → E` without assuming `IsFaithful X` or
  `Fix(X)`-invariance of `θ`; `not_lem_egg_exchanges_well_defined_without_faithful` gives a
  counterexample on `Multiplicative (ℤ × ZMod 2)`, while `eggExchange_well_defined` and
  `eggExchange_mem` prove the sharp repaired result under `Fix(X)`-invariance of `θ` (which holds
  automatically in Lemma 4.4 `lem_master_replacement` and Corollary 4.5
  `cor_automorfismo_reemplazos_bien_definido`).
-/

public section

namespace Papers.arxiv_2501_14463

open Function Set SymbolicDynamics.FullShift
open scoped Pointwise

/-! ### 1. Egg markers and realization -/

section EggMarkers

variable {A G : Type*} [TopologicalSpace A] [Group G]

/-- A set `E : Set (W → A)` is a **`(Y, W)`-egg marker** for `X` if `Y ⊂ W`, `E ⊆ lang X W`,
every `q ∈ E` extends a common `(Y, W)`-marker `d : finsetSdiff W Y → A`, and patterns in `E`
are pairwise exchangeable inside `X` via `splicePat W`. -/
@[nolint defsWithUnderscore]
def IsEggMarker (X : MulSubshift A G) (Y W : Finset G) (E : Set (W → A)) : Prop :=
  Y ⊂ W ∧ E ⊆ lang X W ∧
    (∃ d : finsetSdiff W Y → A, IsMarker X Y W d ∧
      ∀ q ∈ E, patSub (finsetSdiff_subset W Y) q = d) ∧
    (∀ x ∈ X, ∀ q ∈ E, ∀ q' ∈ E, splicePat W x q ∈ X ↔ splicePat W x q' ∈ X)

/-- Definitional expansion of `IsEggMarker`. -/
theorem isEggMarker_def (X : MulSubshift A G) (Y W : Finset G) (E : Set (W → A)) :
    IsEggMarker X Y W E = (Y ⊂ W ∧ E ⊆ lang X W ∧
      (∃ d : finsetSdiff W Y → A, IsMarker X Y W d ∧
        ∀ q ∈ E, patSub (finsetSdiff_subset W Y) q = d) ∧
      (∀ x ∈ X, ∀ q ∈ E, ∀ q' ∈ E, splicePat W x q ∈ X ↔ splicePat W x q' ∈ X)) := (rfl)

/-- Logical characterization of `IsEggMarker`. -/
@[simp]
theorem isEggMarker_iff {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)} :
    IsEggMarker X Y W E ↔ Y ⊂ W ∧ E ⊆ lang X W ∧
      (∃ d : finsetSdiff W Y → A, IsMarker X Y W d ∧
        ∀ q ∈ E, patSub (finsetSdiff_subset W Y) q = d) ∧
      (∀ x ∈ X, ∀ q ∈ E, ∀ q' ∈ E, splicePat W x q ∈ X ↔ splicePat W x q' ∈ X) := Iff.rfl

/-- Strict inclusion `Y ⊂ W` from `IsEggMarker`. -/
theorem IsEggMarker.ssubset {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) : Y ⊂ W := hE.1

/-- Language inclusion `E ⊆ lang X W` from `IsEggMarker`. -/
theorem IsEggMarker.subset_lang {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) : E ⊆ lang X W := hE.2.1

/-- Every pattern in an egg marker `E` belongs to `lang X W`. -/
theorem IsEggMarker.mem_lang_of_mem {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) {q : W → A} (hq : q ∈ E) : q ∈ lang X W := hE.2.1 hq

/-- Existence of a common `(Y, W)`-marker `d` shared on `W \ Y` by all patterns in `E`. -/
theorem IsEggMarker.marker_exists {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) :
    ∃ d : finsetSdiff W Y → A, IsMarker X Y W d ∧
      ∀ q ∈ E, patSub (finsetSdiff_subset W Y) q = d := hE.2.2.1

/-- Any two patterns in an egg marker `E` agree on the common egg white `finsetSdiff W Y`. -/
theorem IsEggMarker.patSub_eq_of_mem {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) {q q' : W → A} (hq : q ∈ E) (hq' : q' ∈ E) :
    patSub (finsetSdiff_subset W Y) q = patSub (finsetSdiff_subset W Y) q' := by
  obtain ⟨d, _, hd⟩ := hE.marker_exists
  exact (hd q hq).trans (hd q' hq').symm

/-- Pairwise exchangeability for `IsEggMarker`. -/
theorem IsEggMarker.splicePat_mem_iff {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) {x : G → A} (hx : x ∈ X) {q q' : W → A}
    (hq : q ∈ E) (hq' : q' ∈ E) : splicePat W x q ∈ X ↔ splicePat W x q' ∈ X :=
  hE.2.2.2 x hx q hq q' hq'

end EggMarkers

section EggMarkerRealizes

/-- An egg marker `E : Set (W → A)` **realizes** `L : Set (F → A)` along `hFW : F ⊆ W` when
`L = patSub hFW '' E`. -/
@[nolint defsWithUnderscore]
def IsEggMarkerRealizes {A G : Type*} {F W : Finset G} (hFW : F ⊆ W) (E : Set (W → A))
    (L : Set (F → A)) : Prop := L = patSub hFW '' E

/-- Definitional expansion of `IsEggMarkerRealizes`. -/
theorem isEggMarkerRealizes_def {A G : Type*} {F W : Finset G} (hFW : F ⊆ W)
    (E : Set (W → A)) (L : Set (F → A)) :
    IsEggMarkerRealizes hFW E L = (L = patSub hFW '' E) := (rfl)

/-- Logical characterization of `IsEggMarkerRealizes`. -/
@[simp]
theorem isEggMarkerRealizes_iff {A G : Type*} {F W : Finset G} {hFW : F ⊆ W}
    {E : Set (W → A)} {L : Set (F → A)} :
    IsEggMarkerRealizes hFW E L ↔ L = patSub hFW '' E := Iff.rfl

end EggMarkerRealizes

/-! ### 2. Egg alphabet and egg-model subshift -/

section EggModels

/-- Alphabet `A_E = E ∪ {⋆}` associated to a collection of patterns `E : Set (W → A)`. -/
inductive EggSymbol {A G : Type*} {W : Finset G} (E : Set (W → A)) where
  /-- Placeholder symbol outside marker occurrences. -/
  | star
  /-- Marker pattern symbol in `E`. -/
  | egg (val : E)

@[nolint defsWithUnderscore]
instance instInhabitedEggSymbol {A G : Type*} {W : Finset G} (E : Set (W → A)) :
    Inhabited (EggSymbol E) := ⟨.star⟩

@[nolint defsWithUnderscore]
instance instTopologicalSpaceEggSymbol {A G : Type*} {W : Finset G} (E : Set (W → A)) :
    TopologicalSpace (EggSymbol E) := ⊥

instance instDiscreteTopologyEggSymbol {A G : Type*} {W : Finset G} (E : Set (W → A)) :
    DiscreteTopology (EggSymbol E) := ⟨rfl⟩

instance instFiniteEggSymbol {A G : Type*} [Finite A] {W : Finset G} (E : Set (W → A)) :
    Finite (EggSymbol E) :=
  Finite.of_equiv (Option E)
    { toFun := fun o ↦ match o with | none => .star | some v => .egg v
      invFun := fun s ↦ match s with | .star => none | .egg v => some v
      left_inv := fun o ↦ by cases o <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }

/-- Factor map `η_E : A^G → (A_E)^G` recording `E`-occurrences and `⋆` elsewhere. -/
@[nolint defsWithUnderscore]
noncomputable def eggModelMap {A G : Type*} [Group G] {W : Finset G} (E : Set (W → A))
    (x : G → A) (g : G) : EggSymbol E := by
  classical
  exact if h : res W (leftShift g⁻¹ x) ∈ E then .egg ⟨_, h⟩ else .star

/-- Definitional expansion of `eggModelMap`. -/
theorem eggModelMap_def {A G : Type*} [Group G] {W : Finset G} (E : Set (W → A))
    (x : G → A) (g : G) :
    eggModelMap E x g =
      @dite _ (res W (leftShift g⁻¹ x) ∈ E) (Classical.propDecidable _)
        (fun h ↦ .egg ⟨_, h⟩) (fun _ ↦ .star) := (rfl)

/-- Evaluation of `eggModelMap E x g` when `res W (leftShift g⁻¹ x) ∈ E`. -/
@[simp]
theorem eggModelMap_apply_of_mem {A G : Type*} [Group G] {W : Finset G} {E : Set (W → A)}
    {x : G → A} {g : G} (h : res W (leftShift g⁻¹ x) ∈ E) :
    eggModelMap E x g = .egg ⟨res W (leftShift g⁻¹ x), h⟩ := by simp [eggModelMap_def, h]

/-- Evaluation of `eggModelMap E x g` when `res W (leftShift g⁻¹ x) ∉ E`. -/
@[simp]
theorem eggModelMap_apply_of_notMem {A G : Type*} [Group G] {W : Finset G} {E : Set (W → A)}
    {x : G → A} {g : G} (h : res W (leftShift g⁻¹ x) ∉ E) :
    eggModelMap E x g = .star := by simp [eggModelMap_def, h]

/-- Characterization of `eggModelMap E x g = .star`. -/
theorem eggModelMap_eq_star_iff {A G : Type*} [Group G] {W : Finset G} {E : Set (W → A)}
    {x : G → A} {g : G} : eggModelMap E x g = .star ↔ res W (leftShift g⁻¹ x) ∉ E := by
  by_cases h : res W (leftShift g⁻¹ x) ∈ E <;> simp [h]

/-- `eggModelMap E` commutes with `leftShift t`. -/
theorem eggModelMap_leftShift {A G : Type*} [Group G] {W : Finset G} (E : Set (W → A))
    (t : G) (x : G → A) :
    eggModelMap E (leftShift t x) = leftShift t (eggModelMap E x) := by
  funext g; simp only [leftShift_apply]
  have hsh : leftShift g⁻¹ (leftShift t x) = leftShift (t⁻¹ * g)⁻¹ x := by
    rw [← leftShift_mul, mul_inv_rev, inv_inv]
  by_cases h : res W (leftShift (t⁻¹ * g)⁻¹ x) ∈ E
  · have h' : res W (leftShift g⁻¹ (leftShift t x)) ∈ E := hsh ▸ h
    rw [eggModelMap_apply_of_mem h', eggModelMap_apply_of_mem h]
    exact congrArg EggSymbol.egg (Subtype.ext (congrArg (res W) hsh))
  · have h' : res W (leftShift g⁻¹ (leftShift t x)) ∉ E := hsh ▸ h
    rw [eggModelMap_apply_of_notMem h', eggModelMap_apply_of_notMem h]

/-- Continuity of `eggModelMap E` when `A` has discrete topology. -/
@[fun_prop]
theorem continuous_eggModelMap {A G : Type*} [TopologicalSpace A] [DiscreteTopology A] [Group G]
    {W : Finset G} (E : Set (W → A)) : Continuous (eggModelMap (A := A) E) := by
  classical
  refine continuous_pi fun g ↦ ?_
  let f : (W → A) → EggSymbol E := fun p ↦ if h : p ∈ E then .egg ⟨p, h⟩ else .star
  have hmap : (fun x : G → A ↦ eggModelMap E x g) =
      f ∘ fun x : G → A ↦ fun w : W ↦ x (g * w.1) := funext fun x ↦ by
    have hres : res W (leftShift g⁻¹ x) = fun w : W ↦ x (g * w.1) := funext fun _ ↦ by simp
    by_cases h : res W (leftShift g⁻¹ x) ∈ E
    · rw [eggModelMap_apply_of_mem h]
      dsimp only [Function.comp_def, f]
      split_ifs with h'
      · exact congrArg EggSymbol.egg (Subtype.ext hres)
      · exact absurd (hres ▸ h) h'
    · rw [eggModelMap_apply_of_notMem h]
      dsimp only [Function.comp_def, f]
      split_ifs with h'
      · exact absurd (hres ▸ h') h
      · rfl
  rw [hmap]
  exact continuous_of_discreteTopology.comp (continuous_pi fun w ↦ continuous_apply (g * w.1))

/-- Invariance of `eggModelMap E x` along cosets of `fixSubgroup X`. -/
theorem eggModelMap_eq_of_mem_fixSubgroup {A G : Type*} [TopologicalSpace A] [Group G]
    {X : MulSubshift A G} {W : Finset G} (E : Set (W → A)) {x : G → A} (hx : x ∈ X)
    {h₁ h₂ : G} (hfix : h₂⁻¹ * h₁ ∈ fixSubgroup X) :
    eggModelMap E x h₁ = eggModelMap E x h₂ := by
  have hsh : leftShift h₁⁻¹ x = leftShift h₂⁻¹ x := by
    have h := mem_fixSubgroup_iff.mp hfix (leftShift h₁⁻¹ x) (mem_mulSubshift_leftShift_iff.mpr hx)
    simpa [← leftShift_mul] using h.symm
  by_cases hm : res W (leftShift h₁⁻¹ x) ∈ E
  · have hm' : res W (leftShift h₂⁻¹ x) ∈ E := hsh ▸ hm
    rw [eggModelMap_apply_of_mem hm, eggModelMap_apply_of_mem hm']
    exact congrArg EggSymbol.egg (Subtype.ext (congrArg (res W) hsh))
  · have hm' : res W (leftShift h₂⁻¹ x) ∉ E := hsh ▸ hm
    rw [eggModelMap_apply_of_notMem hm, eggModelMap_apply_of_notMem hm']

section EggModelSubshift

variable {A G : Type*} [TopologicalSpace A] [CompactSpace A] [DiscreteTopology A] [Group G]

/-- The egg-model subshift `η_E(X) ⊆ (A_E)^G`. -/
@[nolint defsWithUnderscore]
noncomputable def eggModelSubshift (X : MulSubshift A G) {W : Finset G} (E : Set (W → A)) :
    MulSubshift (EggSymbol E) G where
  carrier := eggModelMap E '' (X : Set (G → A))
  isClosed := (X.isClosed.isCompact.image (continuous_eggModelMap E)).isClosed
  mapsTo g := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨mulShift g x, X.mapsTo g hx, ?_⟩
    have hm : mulShift g x = leftShift g⁻¹ x := by rw [leftShift_def, inv_inv]
    have hm' : mulShift g (eggModelMap E x) = leftShift g⁻¹ (eggModelMap E x) := by
      rw [leftShift_def, inv_inv]
    rw [hm, hm', eggModelMap_leftShift]

/-- Definitional expansion of `eggModelSubshift`. -/
theorem eggModelSubshift_def (X : MulSubshift A G) {W : Finset G} (E : Set (W → A)) :
    (eggModelSubshift X E : Set (G → EggSymbol E)) = eggModelMap E '' (X : Set (G → A)) := (rfl)

/-- Membership characterization for `eggModelSubshift X E`. -/
@[simp]
theorem mem_eggModelSubshift_iff {X : MulSubshift A G} {W : Finset G} {E : Set (W → A)}
    {y : G → EggSymbol E} : y ∈ eggModelSubshift X E ↔ ∃ x ∈ X, eggModelMap E x = y := Iff.rfl

/-- Canonical surjective factor map `X → eggModelSubshift X E`. -/
@[nolint defsWithUnderscore]
noncomputable def eggModelProj (X : MulSubshift A G) {W : Finset G} (E : Set (W → A))
    (x : X) : eggModelSubshift X E :=
  ⟨eggModelMap E x.1, mem_eggModelSubshift_iff.mpr ⟨x.1, x.2, rfl⟩⟩

/-- Coercion of `eggModelProj X E x` to `G → EggSymbol E`. -/
@[simp]
theorem coe_eggModelProj (X : MulSubshift A G) {W : Finset G} (E : Set (W → A)) (x : X) :
    ((eggModelProj X E x : eggModelSubshift X E) : G → EggSymbol E) = eggModelMap E x.1 := (rfl)

/-- Continuity of `eggModelProj X E`. -/
@[fun_prop]
theorem continuous_eggModelProj (X : MulSubshift A G) {W : Finset G} (E : Set (W → A)) :
    Continuous (eggModelProj X E) :=
  ((continuous_eggModelMap E).comp continuous_subtype_val).subtype_mk _

/-- Surjectivity of `eggModelProj X E`. -/
theorem eggModelProj_surjective (X : MulSubshift A G) {W : Finset G} (E : Set (W → A)) :
    Function.Surjective (eggModelProj X E) := by
  rintro ⟨y, x, hx, rfl⟩; exact ⟨⟨x, hx⟩, rfl⟩

/-- Equivariance of `eggModelProj X E` with respect to `restrictLeftShift`. -/
@[simp]
theorem eggModelProj_restrictLeftShift (X : MulSubshift A G) {W : Finset G} (E : Set (W → A))
    (t : G) (x : X) :
    eggModelProj X E (restrictLeftShift X t x) =
      restrictLeftShift (eggModelSubshift X E) t (eggModelProj X E x) := by
  apply Subtype.ext
  rw [coe_eggModelProj, coe_restrictLeftShift, coe_restrictLeftShift, coe_eggModelProj,
    eggModelMap_leftShift]

end EggModelSubshift

end EggModels

/-! ### 3. Egg positions and egg exchanges -/

section EggExchangesPure

variable {A G : Type*} [Group G]

/-- Set `Δ_x = {g ∈ G | (g⁻¹ x)|_W ∈ E}` of positions where patterns from `E` occur in `x`. -/
@[nolint defsWithUnderscore]
def eggPositions {W : Finset G} (E : Set (W → A)) (x : G → A) : Set G :=
  {g | res W (leftShift g⁻¹ x) ∈ E}

/-- Definitional expansion of `eggPositions`. -/
theorem eggPositions_def {W : Finset G} (E : Set (W → A)) (x : G → A) :
    eggPositions E x = {g | res W (leftShift g⁻¹ x) ∈ E} := (rfl)

/-- Membership characterization for `eggPositions`. -/
@[simp]
theorem mem_eggPositions_iff {W : Finset G} {E : Set (W → A)} {x : G → A} {g : G} :
    g ∈ eggPositions E x ↔ res W (leftShift g⁻¹ x) ∈ E := Iff.rfl

/-- Behavior of `eggPositions` under `leftShift t`. -/
theorem eggPositions_leftShift {W : Finset G} {E : Set (W → A)} {x : G → A} {t h : G} :
    h ∈ eggPositions E (leftShift t x) ↔ t⁻¹ * h ∈ eggPositions E x := by
  simp only [mem_eggPositions_iff, ← leftShift_mul, mul_inv_rev, inv_inv]

/-- Non-star positions of `eggModelMap E x` coincide with `eggPositions E x`. -/
theorem eggModelMap_ne_star_iff_mem_eggPositions {W : Finset G} {E : Set (W → A)}
    {x : G → A} {g : G} : eggModelMap E x g ≠ .star ↔ g ∈ eggPositions E x := by
  rw [ne_eq, eggModelMap_eq_star_iff, not_not, mem_eggPositions_iff]

/-- Configuration `x_θ` obtained by replacing each `E`-occurrence `h ∈ Δ_x` with `θ h`. -/
@[nolint defsWithUnderscore]
noncomputable def eggExchange {W : Finset G} (E : Set (W → A)) (x : G → A)
    (θ : eggPositions E x → E) (g : G) : A := by
  classical
  exact if hex : ∃ h ∈ eggPositions E x, ∃ w : W, h * w.1 = g
    then (θ ⟨hex.choose, hex.choose_spec.1⟩).1 hex.choose_spec.2.choose
    else x g

/-- Evaluation of `eggExchange E x θ` outside `eggPositions E x * W`. -/
theorem eggExchange_apply_of_not_exists {W : Finset G} {E : Set (W → A)} {x : G → A}
    (θ : eggPositions E x → E) {g : G}
    (hno : ¬ ∃ h ∈ eggPositions E x, ∃ w : W, h * w.1 = g) :
    eggExchange E x θ g = x g := by
  classical
  dsimp [eggExchange]
  exact dite_eq_right hno

end EggExchangesPure

section EggExchanges

variable {A G : Type*} [TopologicalSpace A] [Group G]

private theorem marker_overlap_of_mem_eggPositions {X : MulSubshift A G} {Y W : Finset G}
    {E : Set (W → A)} (hE : IsEggMarker X Y W E) {x : G → A}
    {h₁ h₂ : G} (hh₁ : h₁ ∈ eggPositions E x) (hh₂ : h₂ ∈ eggPositions E x)
    {w₁ w₂ : G} (hw₁ : w₁ ∈ W) (hw₂ : w₂ ∈ Y) (heq : h₁ * w₁ = h₂ * w₂) :
    h₁⁻¹ * h₂ ∈ fixSubgroup X := by
  obtain ⟨d, hdM, hdq⟩ := hE.marker_exists
  by_contra hnot
  have hmul : w₁ * w₂⁻¹ = h₁⁻¹ * h₂ := by
    calc w₁ * w₂⁻¹ = h₁⁻¹ * (h₁ * w₁) * w₂⁻¹ := by group
      _ = h₁⁻¹ * (h₂ * w₂) * w₂⁻¹ := by rw [heq]
      _ = h₁⁻¹ * h₂ := by group
  refine (isMarker_iff.mp hdM).2.2 (h₁⁻¹ * h₂) ⟨w₁, hw₁, w₂, hw₂, hmul⟩ hnot
    (isGOverlapping_iff.mpr fun k hk hinvk ↦ ?_)
  have h1 : d ⟨k, hk⟩ = x (h₁ * k) := by
    simpa [patSub_apply, res_apply] using (congrFun (hdq _ hh₁) ⟨k, hk⟩).symm
  have h2 : d ⟨(h₁⁻¹ * h₂)⁻¹ * k, hinvk⟩ = x (h₂ * ((h₁⁻¹ * h₂)⁻¹ * k)) := by
    simpa [patSub_apply, res_apply] using (congrFun (hdq _ hh₂) ⟨(h₁⁻¹ * h₂)⁻¹ * k, hinvk⟩).symm
  rw [h1, h2, show h₂ * ((h₁⁻¹ * h₂)⁻¹ * k) = h₁ * k by group]

/-- Well-definedness of `eggExchange`: any two representations `h₁ * w₁ = h₂ * w₂` yield the
same symbol when `θ` is `fixSubgroup X`-invariant. -/
theorem eggExchange_well_defined {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) {x : G → A} (θ : eggPositions E x → E)
    (hθ : ∀ (a b : eggPositions E x), b.1⁻¹ * a.1 ∈ fixSubgroup X → θ a = θ b)
    {h₁ h₂ : G} (hh₁ : h₁ ∈ eggPositions E x) (hh₂ : h₂ ∈ eggPositions E x)
    {w₁ w₂ : W} (heq : h₁ * w₁.1 = h₂ * w₂.1) :
    (θ ⟨h₁, hh₁⟩).1 w₁ = (θ ⟨h₂, hh₂⟩).1 w₂ := by
  by_cases hY : w₁.1 ∈ Y ∨ w₂.1 ∈ Y
  · have hfix : h₂⁻¹ * h₁ ∈ fixSubgroup X := by
      rcases hY with hw₁ | hw₂
      · exact marker_overlap_of_mem_eggPositions hE hh₂ hh₁ w₂.2 hw₁ heq.symm
      · have h' := marker_overlap_of_mem_eggPositions hE hh₁ hh₂ w₁.2 hw₂ heq
        simpa [mul_inv_rev] using (fixSubgroup X).inv_mem h'
    rw [hθ ⟨h₁, hh₁⟩ ⟨h₂, hh₂⟩ hfix]
    obtain ⟨z, hzX, hzq⟩ := mem_lang_iff.mp (hE.mem_lang_of_mem (θ ⟨h₂, hh₂⟩).2)
    have hzfix := congrFun (mem_fixSubgroup_iff.mp hfix z hzX) w₂.1
    have hcoord : (h₂⁻¹ * h₁)⁻¹ * w₂.1 = w₁.1 := by
      rw [mul_inv_rev, inv_inv, mul_assoc, ← heq, inv_mul_cancel_left]
    simp only [leftShift_apply, hcoord] at hzfix
    have hv₁ := (res_apply W z w₁).symm.trans (congrFun hzq w₁)
    have hv₂ := (res_apply W z w₂).symm.trans (congrFun hzq w₂)
    exact hv₁.symm.trans (hzfix.trans hv₂)
  · rw [not_or] at hY
    obtain ⟨d, _, hdq⟩ := hE.marker_exists
    have hw₁S : w₁.1 ∈ finsetSdiff W Y := mem_finsetSdiff.mpr ⟨w₁.2, hY.1⟩
    have hw₂S : w₂.1 ∈ finsetSdiff W Y := mem_finsetSdiff.mpr ⟨w₂.2, hY.2⟩
    have h1 : (θ ⟨h₁, hh₁⟩).1 w₁ = x (h₁ * w₁.1) := by
      simpa [patSub_apply, res_apply] using (congrFun (hdq _ (θ ⟨h₁, hh₁⟩).2) ⟨w₁.1, hw₁S⟩).trans
        (congrFun (hdq _ hh₁) ⟨w₁.1, hw₁S⟩).symm
    have h2 : (θ ⟨h₂, hh₂⟩).1 w₂ = x (h₂ * w₂.1) := by
      simpa [patSub_apply, res_apply] using (congrFun (hdq _ (θ ⟨h₂, hh₂⟩).2) ⟨w₂.1, hw₂S⟩).trans
        (congrFun (hdq _ hh₂) ⟨w₂.1, hw₂S⟩).symm
    rw [h1, h2, heq]

/-- Evaluation of `eggExchange E x θ` at `g = h * w.1` for `h ∈ eggPositions E x` and `w : W`. -/
theorem eggExchange_apply_eq {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) {x : G → A} (θ : eggPositions E x → E)
    (hθ : ∀ (a b : eggPositions E x), b.1⁻¹ * a.1 ∈ fixSubgroup X → θ a = θ b)
    {h g : G} (hh : h ∈ eggPositions E x) (w : W) (hg : h * w.1 = g) :
    eggExchange E x θ g = (θ ⟨h, hh⟩).1 w := by
  classical
  dsimp [eggExchange]
  split_ifs with hex
  · exact eggExchange_well_defined hE θ hθ hex.choose_spec.1 hh
      (hex.choose_spec.2.choose_spec.trans hg.symm)
  · exact absurd ⟨h, hh, w, hg⟩ hex

private theorem eggExchange_finite_realize {X : MulSubshift A G} {Y W : Finset G}
    {E : Set (W → A)} (hE : IsEggMarker X Y W E) {x : G → A} (hx : x ∈ X)
    (θ : eggPositions E x → E)
    (hθ : ∀ (a b : eggPositions E x), b.1⁻¹ * a.1 ∈ fixSubgroup X → θ a = θ b)
    (T : Finset G) (hT : ∀ h ∈ T, h ∈ eggPositions E x) :
    ∃ z ∈ X, (∀ (h : G) (hh : h ∈ T) (w : W), z (h * w.1) = (θ ⟨h, hT h hh⟩).1 w) ∧
      (∀ g : G, (∀ h ∈ T, ∀ y ∈ Y, h * y ≠ g) → z g = x g) := by
  classical
  induction T using Finset.induction with
  | empty => exact ⟨x, hx, fun _ h _ ↦ absurd h (Finset.notMem_empty _), fun _ _ ↦ rfl⟩
  | @insert h₀ T _ ih =>
    have hh₀_pos : h₀ ∈ eggPositions E x := hT h₀ (Finset.mem_insert_self h₀ T)
    have hT' : ∀ h ∈ T, h ∈ eggPositions E x := fun h hh ↦ hT h (Finset.mem_insert_of_mem hh)
    obtain ⟨z, hzX, hz₁, hz₂⟩ := ih hT'
    by_cases hcos : ∃ h' ∈ T, h'⁻¹ * h₀ ∈ fixSubgroup X
    · obtain ⟨h', hh'T, hfix⟩ := hcos
      refine ⟨z, hzX, fun h hh w ↦ ?_, fun g hg ↦ ?_⟩
      · rcases Finset.mem_insert.mp hh with heqh | hhT
        · subst heqh
          have hk : h * h'⁻¹ ∈ fixSubgroup X := by
            simpa [mul_assoc] using (fixSubgroup_normal X).conj_mem (h'⁻¹ * h) hfix h'
          have hzfix := congrFun (mem_fixSubgroup_iff.mp hk z hzX) (h * w.1)
          have hcoord : (h * h'⁻¹)⁻¹ * (h * w.1) = h' * w.1 := by group
          simp only [leftShift_apply, hcoord] at hzfix
          have hteq : θ ⟨h', hT' h' hh'T⟩ = θ ⟨h, hT h hh⟩ :=
            hθ _ _ (by simpa [mul_inv_rev] using (fixSubgroup X).inv_mem hfix)
          rw [← hzfix, hz₁ h' hh'T w, hteq]
        · exact hz₁ h hhT w
      · exact hz₂ g fun h hh y hy ↦ hg h (Finset.mem_insert_of_mem hh) y hy
    · push Not at hcos
      have hz_res : res W (leftShift h₀⁻¹ z) = res W (leftShift h₀⁻¹ x) := by
        funext w; simp only [res_apply, leftShift_apply, inv_inv]
        refine hz₂ (h₀ * w.1) fun h hhT y hy heq ↦ hcos h hhT (by
          simpa [mul_inv_rev] using (fixSubgroup X).inv_mem
            (marker_overlap_of_mem_eggPositions hE hh₀_pos (hT' h hhT) w.2 hy heq.symm))
      have hz_memE : res W (leftShift h₀⁻¹ z) ∈ E := by rw [hz_res]; exact hh₀_pos
      let q₀ := res W (leftShift h₀⁻¹ z); let q₁ := (θ ⟨h₀, hh₀_pos⟩).1; let u := leftShift h₀⁻¹ z
      have huX : u ∈ X := mem_mulSubshift_leftShift_iff.mpr hzX
      have hsp₀ : splicePat W u q₀ ∈ X := by
        change splicePat W u (res W u) ∈ X; rwa [splicePat_res_self]
      let z' := leftShift h₀ (splicePat W u q₁)
      have hz'X : z' ∈ X := mem_mulSubshift_leftShift_iff.mpr
        ((hE.splicePat_mem_iff huX hz_memE (θ ⟨h₀, hh₀_pos⟩).2).mp hsp₀)
      have hz'_eq_z : ∀ g : G, (∀ y ∈ Y, h₀ * y ≠ g) → z' g = z g := fun g hno ↦ by
        dsimp [z', u]; rw [leftShift_apply]
        by_cases hgW : h₀⁻¹ * g ∈ W
        · have hgY : h₀⁻¹ * g ∉ Y := fun hy ↦ hno (h₀⁻¹ * g) hy (mul_inv_cancel_left h₀ g)
          rw [splicePat_apply_of_mem _ _ hgW]
          obtain ⟨d, _, hdq⟩ := hE.marker_exists
          have hS : h₀⁻¹ * g ∈ finsetSdiff W Y := mem_finsetSdiff.mpr ⟨hgW, hgY⟩
          simpa [q₀, leftShift_apply, patSub_apply] using
            (congrFun (hdq q₁ (θ ⟨h₀, hh₀_pos⟩).2) ⟨h₀⁻¹ * g, hS⟩).trans
              (congrFun (hdq q₀ hz_memE) ⟨h₀⁻¹ * g, hS⟩).symm
        · rw [splicePat_apply_of_notMem _ _ hgW, leftShift_apply, inv_inv, mul_inv_cancel_left]
      refine ⟨z', hz'X, fun h hh w ↦ ?_, fun g hg ↦ ?_⟩
      · rcases Finset.mem_insert.mp hh with heqh | hhT
        · subst heqh
          simp only [z', leftShift_apply, inv_mul_cancel_left, splicePat_apply_of_mem _ _ w.2]; rfl
        · rw [hz'_eq_z (h * w.1) fun y hy heq ↦ hcos h hhT
              (marker_overlap_of_mem_eggPositions hE (hT' h hhT) hh₀_pos w.2 hy heq.symm)]
          exact hz₁ h hhT w
      · rw [hz'_eq_z g (hg h₀ (Finset.mem_insert_self h₀ T))]
        exact hz₂ g fun h hhT y hy ↦ hg h (Finset.mem_insert_of_mem hhT) y hy

/-- Membership `eggExchange E x θ ∈ X` whenever `θ` is `fixSubgroup X`-invariant. -/
theorem eggExchange_mem {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) {x : G → A} (hx : x ∈ X) (θ : eggPositions E x → E)
    (hθ : ∀ (a b : eggPositions E x), b.1⁻¹ * a.1 ∈ fixSubgroup X → θ a = θ b) :
    eggExchange E x θ ∈ X := by
  classical
  have hcl : eggExchange E x θ ∈ closure (X : Set (G → A)) := by
    rw [mem_closure_iff]
    intro U hU hxU
    obtain ⟨F, u, hu, hpi⟩ := isOpen_pi_iff.mp hU (eggExchange E x θ) hxU
    let T : Finset G := (F * W⁻¹).filter fun h ↦ h ∈ eggPositions E x
    have hT : ∀ h ∈ T, h ∈ eggPositions E x := fun h hh ↦ (Finset.mem_filter.mp hh).2
    obtain ⟨z, hzX, hz₁, hz₂⟩ := eggExchange_finite_realize hE hx θ hθ T hT
    refine ⟨z, hpi fun f hf ↦ ?_, hzX⟩
    have hzeq : z f = eggExchange E x θ f := by
      by_cases hex : ∃ h ∈ eggPositions E x, ∃ w : W, h * w.1 = f
      · obtain ⟨h, hh, w, hhw⟩ := hex
        have hhT : h ∈ T := Finset.mem_filter.mpr
          ⟨Finset.mem_mul.mpr ⟨f, Finset.mem_coe.mp hf, w.1⁻¹,
            Finset.mem_inv.mpr (by simp), by rw [← hhw, mul_inv_cancel_right]⟩, hh⟩
        rw [eggExchange_apply_eq hE θ hθ hh w hhw, ← hhw, hz₁ h hhT w]
      · rw [eggExchange_apply_of_not_exists θ hex]
        exact hz₂ f fun h hhT y hy hhy ↦ hex ⟨h, hT h hhT, ⟨y, hE.ssubset.subset hy⟩, hhy⟩
    rw [hzeq]; exact (hu f hf).2
  have hclX : closure (X : Set (G → A)) = (X : Set (G → A)) := X.isClosed.closure_eq
  exact SetLike.mem_coe.mp (hclX ▸ hcl)

/-- Restriction of `leftShift g⁻¹ (eggExchange E x θ)` to `W` recovers `(θ ⟨g, hg⟩).1` when
`g ∈ eggPositions E x`. -/
theorem res_leftShift_eggExchange {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) {x : G → A} (θ : eggPositions E x → E)
    (hθ : ∀ (a b : eggPositions E x), b.1⁻¹ * a.1 ∈ fixSubgroup X → θ a = θ b)
    {g : G} (hg : g ∈ eggPositions E x) :
    res W (leftShift g⁻¹ (eggExchange E x θ)) = (θ ⟨g, hg⟩).1 := by
  funext w; simp only [res_apply, leftShift_apply, inv_inv]
  exact eggExchange_apply_eq hE θ hθ hg w rfl

/-- Pointwise formula for `eggModelMap E (eggExchange E x θ)` when `x ∈ X` and `θ` is
`fixSubgroup X`-invariant. -/
theorem eggModelMap_eggExchange {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) {x : G → A} (hx : x ∈ X) (θ : eggPositions E x → E)
    (hθ : ∀ (a b : eggPositions E x), b.1⁻¹ * a.1 ∈ fixSubgroup X → θ a = θ b) (g : G) :
    eggModelMap E (eggExchange E x θ) g =
      @dite _ (g ∈ eggPositions E x) (Classical.propDecidable _)
        (fun hg ↦ .egg (θ ⟨g, hg⟩)) (fun _ ↦ .star) := by
  classical
  by_cases hg : g ∈ eggPositions E x
  · have hres := res_leftShift_eggExchange hE θ hθ hg
    have hmem : res W (leftShift g⁻¹ (eggExchange E x θ)) ∈ E := hres ▸ (θ ⟨g, hg⟩).2
    rw [eggModelMap_apply_of_mem hmem, dite_eq_left hg]
    exact congrArg EggSymbol.egg (Subtype.ext hres)
  · rw [dite_eq_right hg, eggModelMap_eq_star_iff]
    intro hmem; apply hg
    obtain ⟨d, _, hdq⟩ := hE.marker_exists
    have hfalse : ∀ {h : G} (hh : h ∈ eggPositions E x),
        (∃ a ∈ W, ∃ b ∈ Y, a * b⁻¹ = g⁻¹ * h) ∨ (∃ a ∈ W, ∃ b ∈ Y, a * b⁻¹ = h⁻¹ * g) →
        False := fun {h} hh hcases ↦ by
      have hhe : h ∈ eggPositions E (eggExchange E x θ) := by
        rw [mem_eggPositions_iff, res_leftShift_eggExchange hE θ hθ hh]; exact (θ ⟨h, hh⟩).2
      have hghfix : g⁻¹ * h ∈ fixSubgroup X := by
        rcases hcases with ⟨a, ha, b, hb, hab⟩ | ⟨a, ha, b, hb, hab⟩
        · exact marker_overlap_of_mem_eggPositions hE hmem hhe ha hb
            (by rw [eq_mul_of_mul_inv_eq hab]; group)
        · have h' := marker_overlap_of_mem_eggPositions hE hhe hmem ha hb
            (by rw [eq_mul_of_mul_inv_eq hab]; group)
          simpa [mul_inv_rev] using (fixSubgroup X).inv_mem h'
      have hsh : leftShift g⁻¹ x = leftShift h⁻¹ x := by
        have hf := mem_fixSubgroup_iff.mp hghfix (leftShift h⁻¹ x)
          (mem_mulSubshift_leftShift_iff.mpr hx)
        simpa [← leftShift_mul] using hf
      exact hg (by rw [mem_eggPositions_iff, hsh]; exact hh)
    have hres_eq : res W (leftShift g⁻¹ (eggExchange E x θ)) = res W (leftShift g⁻¹ x) := by
      funext w₀; simp only [res_apply, leftShift_apply, inv_inv]
      by_cases hex : ∃ h ∈ eggPositions E x, ∃ w : W, h * w.1 = g * w₀.1
      · obtain ⟨h, hh, w, hhw⟩ := hex
        rw [eggExchange_apply_eq hE θ hθ hh w hhw]
        by_cases hw₀ : w₀.1 ∈ Y
        · exact False.elim (hfalse hh (Or.inr ⟨w.1, w.2, w₀.1, hw₀,
            by rw [eq_inv_mul_of_mul_eq hhw]; group⟩))
        · by_cases hw : w.1 ∈ Y
          · exact False.elim (hfalse hh (Or.inl ⟨w₀.1, w₀.2, w.1, hw,
              by rw [eq_inv_mul_of_mul_eq hhw.symm]; group⟩))
          · have hwS : w.1 ∈ finsetSdiff W Y := mem_finsetSdiff.mpr ⟨w.2, hw⟩
            have heq : (θ ⟨h, hh⟩).1 w = x (h * w.1) := by
              simpa [patSub_apply, res_apply] using
                (congrFun (hdq _ (θ ⟨h, hh⟩).2) ⟨w.1, hwS⟩).trans
                  (congrFun (hdq _ hh) ⟨w.1, hwS⟩).symm
            rw [heq, hhw]
      · exact eggExchange_apply_of_not_exists θ hex
    rw [mem_eggPositions_iff, ← hres_eq]; exact hmem

/-- Under faithfulness (`IsFaithful X`), `eggExchange_apply_eq` holds for any `θ`. -/
theorem eggExchange_apply_eq_of_isFaithful {X : MulSubshift A G} {Y W : Finset G}
    {E : Set (W → A)} (hE : IsEggMarker X Y W E) (hfaith : IsFaithful X) {x : G → A}
    (θ : eggPositions E x → E) {h g : G} (hh : h ∈ eggPositions E x) (w : W)
    (hg : h * w.1 = g) : eggExchange E x θ g = (θ ⟨h, hh⟩).1 w := by
  refine eggExchange_apply_eq hE θ (fun a b hab ↦ ?_) hh w hg
  have h1 : b.1⁻¹ * a.1 = 1 := isFaithful_iff.mp hfaith _ (mem_fixSubgroup_iff.mp hab)
  exact congrArg θ (Subtype.ext (by simpa [mul_assoc] using congrArg (b.1 * ·) h1))

/-- Under faithfulness (`IsFaithful X`), `eggExchange E x θ ∈ X` holds for any `θ`. -/
theorem eggExchange_mem_of_isFaithful {X : MulSubshift A G} {Y W : Finset G}
    {E : Set (W → A)} (hE : IsEggMarker X Y W E) (hfaith : IsFaithful X) {x : G → A}
    (hx : x ∈ X) (θ : eggPositions E x → E) : eggExchange E x θ ∈ X := by
  refine eggExchange_mem hE hx θ fun a b hab ↦ ?_
  have h1 : b.1⁻¹ * a.1 = 1 := isFaithful_iff.mp hfaith _ (mem_fixSubgroup_iff.mp hab)
  exact congrArg θ (Subtype.ext (by simpa [mul_assoc] using congrArg (b.1 * ·) h1))

/-- Counterexample on `Multiplicative (ℤ × ZMod 2)` showing well-definedness of `eggExchange`
requires faithfulness of `X` or `Fix(X)`-invariance of `θ`. -/
theorem not_lem_egg_exchanges_well_defined_without_faithful :
    ∃ (X : MulSubshift Bool (Multiplicative (ℤ × ZMod 2)))
      (Y W : Finset (Multiplicative (ℤ × ZMod 2))) (E : Set (W → Bool))
      (x : Multiplicative (ℤ × ZMod 2) → Bool) (θ : eggPositions E x → E)
      (h h' : Multiplicative (ℤ × ZMod 2))
      (hh : h ∈ eggPositions E x) (hh' : h' ∈ eggPositions E x) (w w' : W),
      IsEggMarker X Y W E ∧ x ∈ X ∧ h * w.1 = h' * w'.1 ∧
        (θ ⟨h, hh⟩).1 w ≠ (θ ⟨h', hh'⟩).1 w' := by
  classical
  let G := Multiplicative (ℤ × ZMod 2)
  let mk : ℤ → ZMod 2 → G := fun n b ↦ Multiplicative.ofAdd (n, b)
  have hmk : ∀ t : G, mk (Multiplicative.toAdd t).1 (Multiplicative.toAdd t).2 = t :=
    fun _ ↦ Multiplicative.toAdd.injective rfl
  let emb : (ℤ × ZMod 2) ↪ G := ⟨Multiplicative.ofAdd, Multiplicative.ofAdd.injective⟩
  let Y : Finset G := (({0} : Finset ℤ) ×ˢ (Finset.univ : Finset (ZMod 2))).map emb
  let W : Finset G := (({-1, 0, 1, 2} : Finset ℤ) ×ˢ (Finset.univ : Finset (ZMod 2))).map emb
  have hmemY : ∀ n b, mk n b ∈ Y ↔ n = 0 := fun n b ↦ by simp [Y, emb, mk, eq_comm]
  have hmemW : ∀ n b, mk n b ∈ W ↔ n ∈ ({-1, 0, 1, 2} : Finset ℤ) :=
    fun n b ↦ by simp [W, emb, mk, Finset.mem_product]
  let X : MulSubshift Bool G :=
    { carrier := {x | ∀ (n : ℤ) (b : ZMod 2), x (mk n b) = x (mk n 0)}
      isClosed := by
        rw [show {x : G → Bool | ∀ n b, x (mk n b) = x (mk n 0)} =
            ⋂ (n : ℤ) (b : ZMod 2), {x | x (mk n b) = x (mk n 0)} by ext; simp]
        exact isClosed_iInter fun _ ↦ isClosed_iInter fun _ ↦
          isClosed_eq (continuous_apply _) (continuous_apply _)
      mapsTo := fun g x hx n b ↦ by
        simp only [Set.mem_ofPred_eq, mulShift_apply] at hx ⊢
        rw [← hmk g]
        exact (hx ((Multiplicative.toAdd g).1 + n) ((Multiplicative.toAdd g).2 + b)).trans
          (hx ((Multiplicative.toAdd g).1 + n) ((Multiplicative.toAdd g).2 + 0)).symm }
  let d₀ : ℤ → Bool := fun n ↦ decide (n = 1)
  let x₀ : G → Bool := fun t ↦ if (Multiplicative.toAdd t).1 = 0 then false
    else d₀ (Multiplicative.toAdd t).1
  let x₁ : G → Bool := fun t ↦ if (Multiplicative.toAdd t).1 = 0 then true
    else d₀ (Multiplicative.toAdd t).1
  let d : finsetSdiff W Y → Bool := res (finsetSdiff W Y) x₀
  let E : Set (W → Bool) := {res W x₀, res W x₁}
  have hx₀X : x₀ ∈ X := fun _ _ ↦ rfl
  have hssub : Y ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ by
    rw [← hmk y] at hy ⊢; exact (hmemW _ _).mpr (by simp [(hmemY _ _).mp hy]), fun heq ↦ by
    have hy : mk 1 0 ∈ Y := heq.symm ▸ (hmemW 1 0).mpr (by simp)
    simp [hmemY] at hy⟩
  have hdM : IsMarker X Y W d := by
    refine isMarker_iff.mpr ⟨hssub, res_mem_lang hx₀X _, fun g ⟨w, hw, y, hy, hgw⟩ hgfix hover ↦ ?_⟩
    have hgn : (Multiplicative.toAdd g).1 ≠ 0 := fun h0 ↦ hgfix (mem_fixSubgroup_iff.mpr
      fun x hx ↦ funext fun t ↦ by
        rw [leftShift_apply]
        have hf : (Multiplicative.toAdd (g⁻¹ * t)).1 = (Multiplicative.toAdd t).1 := by
          change -(Multiplicative.toAdd g).1 + (Multiplicative.toAdd t).1 = _; simp [h0]
        rw [← hmk (g⁻¹ * t), hf]; conv_rhs => rw [← hmk t]
        exact (hx _ _).trans (hx _ _).symm)
    rw [← hmk w] at hw; rw [← hmk y] at hy
    have hw1 : (Multiplicative.toAdd w).1 ∈ ({-1, 0, 1, 2} : Finset ℤ) := (hmemW _ _).mp hw
    have hg1 : (Multiplicative.toAdd g).1 = (Multiplicative.toAdd w).1 := by
      rw [← hgw]; change (Multiplicative.toAdd w).1 + (-(Multiplicative.toAdd y).1) = _
      rw [(hmemY _ _).mp hy]; simp
    have hcase : ∀ u : G, ((Multiplicative.toAdd u).1 = 1 ∨ (Multiplicative.toAdd u).1 = 2) →
        ¬ IsGOverlapping u d := fun u hu huov ↦ by
      rw [isGOverlapping_iff] at huov
      rcases hu with h1 | h2
      · let a := mk 2 (Multiplicative.toAdd u).2
        have hua : u⁻¹ * a = mk 1 0 := Multiplicative.toAdd.injective (Prod.ext
          (by change -(Multiplicative.toAdd u).1 + 2 = 1; omega)
          (by change -(Multiplicative.toAdd u).2 + (Multiplicative.toAdd u).2 = 0; ring))
        have hev := huov a (mem_finsetSdiff.mpr ⟨(hmemW _ _).mpr (by simp), by simp [a, hmemY]⟩)
          (hua ▸ mem_finsetSdiff.mpr ⟨(hmemW _ _).mpr (by simp), by simp [hmemY]⟩)
        simp [d, res_apply, x₀, d₀, a, hua, mk] at hev
      · let a := mk 1 (Multiplicative.toAdd u).2
        have hua : u⁻¹ * a = mk (-1) 0 := Multiplicative.toAdd.injective (Prod.ext
          (by change -(Multiplicative.toAdd u).1 + 1 = -1; omega)
          (by change -(Multiplicative.toAdd u).2 + (Multiplicative.toAdd u).2 = 0; ring))
        have hev := huov a (mem_finsetSdiff.mpr ⟨(hmemW _ _).mpr (by simp), by simp [a, hmemY]⟩)
          (hua ▸ mem_finsetSdiff.mpr ⟨(hmemW _ _).mpr (by simp), by simp [hmemY]⟩)
        simp [d, res_apply, x₀, d₀, a, hua, mk] at hev
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw1
    rcases hw1 with hm1 | h0 | h1 | h2
    · exact hcase g⁻¹ (Or.inl (by change -(Multiplicative.toAdd g).1 = 1; omega))
        (isGOverlapping_inv_iff.mpr hover)
    · exact hgn (hg1.trans h0)
    · exact hcase g (Or.inl (hg1.trans h1)) hover
    · exact hcase g (Or.inr (hg1.trans h2)) hover
  have hE : IsEggMarker X Y W E := by
    refine ⟨hssub, fun q hq ↦ ?_, ⟨d, hdM, fun q hq ↦ ?_⟩, fun x hx q hq q' hq' ↦ ?_⟩
    · rcases hq with rfl | rfl <;> exact res_mem_lang (fun _ _ ↦ rfl) W
    · rcases hq with rfl | rfl
      · exact patSub_res (finsetSdiff_subset W Y) x₀
      · funext s
        have hs0 : (Multiplicative.toAdd s.1).1 ≠ 0 := fun h0 ↦
          (mem_finsetSdiff.mp s.2).2 (hmk s.1 ▸ (hmemY _ _).mpr h0)
        simp [d, res_apply, patSub_apply, x₀, x₁, hs0]
    · have hsp : ∀ z ∈ X, ∀ r ∈ E, splicePat W z r ∈ X := fun z hz r hr n b ↦ by
        have hb : mk n b ∈ W ↔ mk n 0 ∈ W := by simp [hmemW]
        by_cases hn : mk n 0 ∈ W
        · rw [splicePat_apply_of_mem _ _ (hb.mpr hn), splicePat_apply_of_mem _ _ hn]
          rcases hr with rfl | rfl <;> simp [x₀, x₁, d₀, mk]
        · rw [splicePat_apply_of_notMem _ _ (mt hb.mp hn), splicePat_apply_of_notMem _ _ hn]
          exact hz n b
      exact ⟨fun _ ↦ hsp x hx q' hq', fun _ ↦ hsp x hx q hq⟩
  let h : G := 1; let h' : G := mk 0 1
  have hh : h ∈ eggPositions E x₀ := by
    rw [mem_eggPositions_iff, inv_one, leftShift_one]; exact Or.inl rfl
  have hh' : h' ∈ eggPositions E x₀ := by
    rw [mem_eggPositions_iff, show leftShift h'⁻¹ x₀ = x₀ from funext fun t ↦ by
      simp only [leftShift_apply, inv_inv, x₀]
      have hf : (Multiplicative.toAdd (h' * t)).1 = (Multiplicative.toAdd t).1 := by
        change (0 : ℤ) + (Multiplicative.toAdd t).1 = _; ring
      simp [hf]]
    exact Or.inl rfl
  have h1W : h ∈ W := (hmemW 0 0).mpr (by simp)
  have hh'W : h' ∈ W := (hmemW 0 1).mpr (by simp)
  let θ : eggPositions E x₀ → E := fun k ↦
    if k.1 = h then ⟨res W x₀, Or.inl rfl⟩ else ⟨res W x₁, Or.inr rfl⟩
  have hne : h' ≠ h := fun heq ↦ one_ne_zero (congrArg (fun u : G ↦ (Multiplicative.toAdd u).2) heq)
  refine ⟨X, Y, W, E, x₀, θ, h, h', hh, hh', ⟨h, h1W⟩, ⟨h', hh'W⟩, hE, hx₀X,
    Multiplicative.toAdd.injective (Prod.ext (by simp [h, h', mk])
      (by dsimp [h, h', mk]; decide)),
    ?_⟩
  have hlhs : (θ ⟨h, hh⟩).1 ⟨h, h1W⟩ = false := by simp [θ, x₀, h]
  have hrhs : (θ ⟨h', hh'⟩).1 ⟨h', hh'W⟩ = true := by
    have hfst : (Multiplicative.toAdd h').1 = 0 := rfl
    simp [θ, ite_eq_right_iff.mpr fun ha ↦ absurd ha hne, res_apply, x₁, hfst]
  rw [hlhs, hrhs]; decide

end EggExchanges

/-! ### 4. Egg automorphisms, Master Lemma, and permutation embeddings -/

section EggAut

variable {A G : Type*} [TopologicalSpace A] [CompactSpace A] [DiscreteTopology A] [Group G]

/-- Subgroup `Aut_E(η_E(X)) ≤ Aut(η_E(X))` of automorphisms preserving `⋆`-positions. -/
@[nolint defsWithUnderscore]
def eggAutSubgroup (X : MulSubshift A G) {W : Finset G} (E : Set (W → A)) :
    Subgroup (AutSubshift (eggModelSubshift X E)) where
  carrier := {φ | ∀ (y : eggModelSubshift X E) (g : G), (φ.1 y).1 g = .star ↔ y.1 g = .star}
  one_mem' _ _ := Iff.rfl
  mul_mem' {φ₁ φ₂} h₁ h₂ y g := (h₁ (φ₂.1 y) g).trans (h₂ y g)
  inv_mem' {φ} h y g := by
    have h' := h (φ.1.symm y) g
    rw [φ.1.apply_symm_apply] at h'
    rw [AutSubshift.inv_apply]; exact h'.symm

/-- Type of egg automorphisms `Aut_E(η_E(X))`. -/
@[nolint defsWithUnderscore]
abbrev EggAut (X : MulSubshift A G) {W : Finset G} (E : Set (W → A)) : Type _ :=
  ↥(eggAutSubgroup X E)

/-- Membership characterization for `eggAutSubgroup X E`. -/
@[simp]
theorem mem_eggAutSubgroup_iff {X : MulSubshift A G} {W : Finset G} {E : Set (W → A)}
    {φ : AutSubshift (eggModelSubshift X E)} :
    φ ∈ eggAutSubgroup X E ↔
      ∀ (y : eggModelSubshift X E) (g : G), (φ.1 y).1 g = .star ↔ y.1 g = .star := Iff.rfl

/-- Membership in `eggAutSubgroup X E` checked on images of `eggModelProj X E`. -/
theorem mem_eggAutSubgroup_iff_eggModelProj {X : MulSubshift A G} {W : Finset G}
    {E : Set (W → A)} {φ : AutSubshift (eggModelSubshift X E)} :
    φ ∈ eggAutSubgroup X E ↔
      ∀ (x : X) (g : G),
        (φ.1 (eggModelProj X E x)).1 g = .star ↔ (eggModelProj X E x).1 g = .star := by
  refine ⟨fun h x g ↦ h (eggModelProj X E x) g, fun h y g ↦ ?_⟩
  obtain ⟨x, rfl⟩ := eggModelProj_surjective X E y; exact h x g

/-- Extensionality for `EggAut X E`. -/
@[ext]
theorem EggAut.ext {X : MulSubshift A G} {W : Finset G} {E : Set (W → A)}
    {φ₁ φ₂ : EggAut X E} (h : ∀ y : eggModelSubshift X E, φ₁.1.1 y = φ₂.1.1 y) : φ₁ = φ₂ :=
  Subtype.ext (AutSubshift.ext h)

private noncomputable def eggAutTheta {X : MulSubshift A G} {W : Finset G} {E : Set (W → A)}
    (φ : EggAut X E) (x : X) (h : eggPositions E x.1) : E :=
  match hm : (φ.1.1 (eggModelProj X E x)).1 h.1 with
  | .egg q => q
  | .star => False.elim <| by
    have hs := (φ.2 (eggModelProj X E x) h.1).mp hm
    rw [coe_eggModelProj, eggModelMap_eq_star_iff] at hs; exact hs h.2

private theorem egg_eggAutTheta {X : MulSubshift A G} {W : Finset G} {E : Set (W → A)}
    (φ : EggAut X E) (x : X) (h : eggPositions E x.1) :
    EggSymbol.egg (eggAutTheta φ x h) = (φ.1.1 (eggModelProj X E x)).1 h.1 := by
  dsimp [eggAutTheta]; split
  · next q hm => exact hm.symm
  · next hm =>
    have hs := (φ.2 (eggModelProj X E x) h.1).mp hm
    rw [coe_eggModelProj, eggModelMap_eq_star_iff] at hs; exact False.elim (hs h.2)

private theorem eggAutTheta_fix_invariant {X : MulSubshift A G} {W : Finset G} {E : Set (W → A)}
    (φ : EggAut X E) (x : X) (a b : eggPositions E x.1)
    (hfix : b.1⁻¹ * a.1 ∈ fixSubgroup X) :
    eggAutTheta φ x a = eggAutTheta φ x b := by
  obtain ⟨z, hzX, hzy⟩ := mem_eggModelSubshift_iff.mp (φ.1.1 (eggModelProj X E x)).2
  have heq := eggModelMap_eq_of_mem_fixSubgroup E hzX hfix
  rw [hzy, ← egg_eggAutTheta φ x a, ← egg_eggAutTheta φ x b] at heq
  exact EggSymbol.egg.inj heq

private noncomputable def eggAutPsiFun {X : MulSubshift A G} {W : Finset G} {E : Set (W → A)}
    (φ : EggAut X E) (x : X) : G → A :=
  eggExchange E x.1 (eggAutTheta φ x)

private theorem eggAutPsiFun_mem {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) (φ : EggAut X E) (x : X) : eggAutPsiFun φ x ∈ X :=
  eggExchange_mem hE x.2 (eggAutTheta φ x) (eggAutTheta_fix_invariant φ x)

private theorem eggModelMap_eggAutPsiFun {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) (φ : EggAut X E) (x : X) :
    eggModelMap E (eggAutPsiFun φ x) = (φ.1.1 (eggModelProj X E x)).1 := by
  funext g
  rw [eggAutPsiFun, eggModelMap_eggExchange hE x.2 _ (eggAutTheta_fix_invariant φ x) g]
  by_cases hg : g ∈ eggPositions E x.1
  · rw [dite_eq_left hg, egg_eggAutTheta]
  · rw [dite_eq_right hg]
    exact ((φ.2 (eggModelProj X E x) g).mpr
      (by rw [coe_eggModelProj, eggModelMap_eq_star_iff]; exact hg)).symm

private theorem continuous_eggAutPsiFun {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) (φ : EggAut X E) :
    Continuous (eggAutPsiFun (X := X) (E := E) φ) := by
  classical
  rw [continuous_iff_continuousAt]; intro x₀; refine continuousAt_pi.mpr fun g ↦ ?_
  by_cases hex : ∃ h ∈ eggPositions E x₀.1, ∃ w : W, h * w.1 = g
  · obtain ⟨h, hh, w, hhw⟩ := hex
    let U₁ : Set X := {x : X | (eggModelMap E x.1) h ≠ .star}
    let U₂ : Set X := {x : X | (φ.1.1 (eggModelProj X E x)).1 h =
      (φ.1.1 (eggModelProj X E x₀)).1 h}
    have hU₁ : IsOpen U₁ := (isOpen_discrete {EggSymbol.star}ᶜ).preimage
      ((continuous_apply h).comp ((continuous_eggModelMap E).comp continuous_subtype_val))
    have hU₂ : IsOpen U₂ := (isOpen_discrete {(φ.1.1 (eggModelProj X E x₀)).1 h}).preimage
      ((continuous_apply h).comp (continuous_subtype_val.comp
        (φ.1.1.continuous.comp (continuous_eggModelProj X E))))
    refine (continuousAt_const (y := eggAutPsiFun φ x₀ g)).congr ?_
    filter_upwards [(hU₁.inter hU₂).mem_nhds
      ⟨eggModelMap_ne_star_iff_mem_eggPositions.mpr hh, rfl⟩] with x hx
    have hhx : h ∈ eggPositions E x.1 := eggModelMap_ne_star_iff_mem_eggPositions.mp hx.1
    have hθeq : eggAutTheta φ x ⟨h, hhx⟩ = eggAutTheta φ x₀ ⟨h, hh⟩ :=
      EggSymbol.egg.inj (by rw [egg_eggAutTheta, egg_eggAutTheta]; exact hx.2)
    rw [eggAutPsiFun, eggExchange_apply_eq hE _ (eggAutTheta_fix_invariant φ x₀) hh w hhw,
      eggAutPsiFun, eggExchange_apply_eq hE _ (eggAutTheta_fix_invariant φ x) hhx w hhw, ← hθeq]
  · let U : Set X := ⋂ w : W, {x : X | (eggModelMap E x.1) (g * w.1⁻¹) = .star}
    have hU : IsOpen U := isOpen_iInter_of_finite fun w ↦
      (isOpen_discrete {EggSymbol.star}).preimage
        ((continuous_apply (g * w.1⁻¹)).comp
          ((continuous_eggModelMap E).comp continuous_subtype_val))
    have hx₀U : x₀ ∈ U := Set.mem_iInter.mpr fun w ↦ by
      rw [Set.mem_ofPred_eq, eggModelMap_eq_star_iff, ← mem_eggPositions_iff]
      exact fun hmem ↦ hex ⟨g * w.1⁻¹, hmem, w, inv_mul_cancel_right g w.1⟩
    refine ((continuous_apply g).comp continuous_subtype_val).continuousAt.congr ?_
    filter_upwards [hU.mem_nhds hx₀U] with x hx
    rw [Function.comp_apply, eggAutPsiFun]
    refine (eggExchange_apply_of_not_exists _ ?_).symm
    rintro ⟨h, hh, w, hhw⟩
    have hmem : (eggModelMap E x.1) (g * w.1⁻¹) = .star := Set.mem_iInter.mp hx w
    rw [eggModelMap_eq_star_iff, ← mem_eggPositions_iff] at hmem
    exact hmem ((by rw [← hhw, mul_inv_cancel_right] : h = g * w.1⁻¹) ▸ hh)

private theorem eggAutPsiFun_restrictLeftShift {X : MulSubshift A G} {Y W : Finset G}
    {E : Set (W → A)} (hE : IsEggMarker X Y W E) (φ : EggAut X E) (t : G) (x : X) :
    eggAutPsiFun φ (restrictLeftShift X t x) = leftShift t (eggAutPsiFun φ x) := by
  funext g; rw [leftShift_apply]
  by_cases hex : ∃ h ∈ eggPositions E (restrictLeftShift X t x).1, ∃ w : W, h * w.1 = g
  · obtain ⟨h, hh, w, hhw⟩ := hex
    have ht : t⁻¹ * h ∈ eggPositions E x.1 := by
      rw [coe_restrictLeftShift, eggPositions_leftShift] at hh; exact hh
    have hθeq : eggAutTheta φ (restrictLeftShift X t x) ⟨h, hh⟩ =
        eggAutTheta φ x ⟨t⁻¹ * h, ht⟩ := EggSymbol.egg.inj (by
      rw [egg_eggAutTheta, egg_eggAutTheta, eggModelProj_restrictLeftShift,
        φ.1.map_restrictLeftShift, coe_restrictLeftShift, leftShift_apply])
    rw [eggAutPsiFun, eggExchange_apply_eq hE _ (eggAutTheta_fix_invariant φ _) hh w hhw,
      eggAutPsiFun, eggExchange_apply_eq hE _ (eggAutTheta_fix_invariant φ x) ht w
        (by rw [mul_assoc, hhw]), hθeq]
  · have hex' : ¬ ∃ h' ∈ eggPositions E x.1, ∃ w : W, h' * w.1 = t⁻¹ * g := by
      rintro ⟨h', hh', w, hhw'⟩
      have hh : t * h' ∈ eggPositions E (restrictLeftShift X t x).1 := by
        rw [coe_restrictLeftShift, eggPositions_leftShift]; simpa using hh'
      exact hex ⟨t * h', hh, w, by rw [mul_assoc, hhw', mul_inv_cancel_left]⟩
    rw [eggAutPsiFun, eggExchange_apply_of_not_exists _ hex, eggAutPsiFun,
      eggExchange_apply_of_not_exists _ hex', coe_restrictLeftShift, leftShift_apply]

private theorem eggAutPsiFun_one {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) (x : X) : eggAutPsiFun (1 : EggAut X E) x = x.1 := by
  funext g
  by_cases hex : ∃ h ∈ eggPositions E x.1, ∃ w : W, h * w.1 = g
  · obtain ⟨h, hh, w, hhw⟩ := hex
    rw [eggAutPsiFun, eggExchange_apply_eq hE _ (eggAutTheta_fix_invariant _ x) hh w hhw]
    have hθ1 : (eggAutTheta (1 : EggAut X E) x ⟨h, hh⟩).1 = res W (leftShift h⁻¹ x.1) := by
      have h1 := egg_eggAutTheta (1 : EggAut X E) x ⟨h, hh⟩
      rw [Subgroup.coe_one, AutSubshift.one_apply, coe_eggModelProj,
        eggModelMap_apply_of_mem hh] at h1
      exact congrArg Subtype.val (EggSymbol.egg.inj h1)
    rw [hθ1, res_apply, leftShift_apply, inv_inv, hhw]
  · exact eggExchange_apply_of_not_exists _ hex

private theorem eggAutPsiFun_mul {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) (φ₁ φ₂ : EggAut X E) (x : X) :
    eggAutPsiFun (φ₁ * φ₂) x = eggAutPsiFun φ₁ ⟨eggAutPsiFun φ₂ x, eggAutPsiFun_mem hE φ₂ x⟩ := by
  let x₂ : X := ⟨eggAutPsiFun φ₂ x, eggAutPsiFun_mem hE φ₂ x⟩
  have hproj : eggModelProj X E x₂ = φ₂.1.1 (eggModelProj X E x) :=
    Subtype.ext (eggModelMap_eggAutPsiFun hE φ₂ x)
  have hpos_iff : ∀ h : G, h ∈ eggPositions E x₂.1 ↔ h ∈ eggPositions E x.1 := fun h ↦ by
    rw [← eggModelMap_ne_star_iff_mem_eggPositions, ← eggModelMap_ne_star_iff_mem_eggPositions]
    change (eggModelProj X E x₂).1 h ≠ .star ↔ (eggModelProj X E x).1 h ≠ .star
    rw [hproj, ne_eq, ne_eq, φ₂.2 (eggModelProj X E x) h]
  funext g
  by_cases hex : ∃ h ∈ eggPositions E x.1, ∃ w : W, h * w.1 = g
  · obtain ⟨h, hh, w, hhw⟩ := hex
    have hh₂ : h ∈ eggPositions E x₂.1 := (hpos_iff h).mpr hh
    have hθeq : eggAutTheta (φ₁ * φ₂) x ⟨h, hh⟩ = eggAutTheta φ₁ x₂ ⟨h, hh₂⟩ :=
      EggSymbol.egg.inj (by rw [egg_eggAutTheta, egg_eggAutTheta, hproj]; rfl)
    rw [eggAutPsiFun, eggExchange_apply_eq hE _ (eggAutTheta_fix_invariant _ x) hh w hhw,
      eggAutPsiFun, eggExchange_apply_eq hE _ (eggAutTheta_fix_invariant _ x₂) hh₂ w hhw, hθeq]
  · have hex₂ : ¬ ∃ h ∈ eggPositions E x₂.1, ∃ w : W, h * w.1 = g := by
      rintro ⟨h, hh, w, hhw⟩; exact hex ⟨h, (hpos_iff h).mp hh, w, hhw⟩
    rw [eggAutPsiFun, eggExchange_apply_of_not_exists _ hex,
      eggAutPsiFun, eggExchange_apply_of_not_exists _ hex₂]
    exact (eggExchange_apply_of_not_exists _ hex).symm

/-- Master replacement homomorphism `Ψ_E : Aut_E(η_E(X)) →* Aut(X)` associated to a `(Y, W)`-egg
marker `E`. -/
@[nolint defsWithUnderscore]
noncomputable def eggAutPsi {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) : EggAut X E →* AutSubshift X where
  toFun φ := AutSubshift.mkOfHomeomorph
    { toFun := fun x ↦ ⟨eggAutPsiFun φ x, eggAutPsiFun_mem hE φ x⟩
      invFun := fun x ↦ ⟨eggAutPsiFun φ⁻¹ x, eggAutPsiFun_mem hE φ⁻¹ x⟩
      left_inv := fun x ↦ Subtype.ext (by
        dsimp; rw [← eggAutPsiFun_mul hE φ⁻¹ φ x, inv_mul_cancel, eggAutPsiFun_one hE x])
      right_inv := fun x ↦ Subtype.ext (by
        dsimp; rw [← eggAutPsiFun_mul hE φ φ⁻¹ x, mul_inv_cancel, eggAutPsiFun_one hE x])
      continuous_toFun := (continuous_eggAutPsiFun hE φ).subtype_mk _
      continuous_invFun := (continuous_eggAutPsiFun hE φ⁻¹).subtype_mk _ }
    (fun t x ↦ Subtype.ext (by
      dsimp; rw [coe_restrictLeftShift]; exact eggAutPsiFun_restrictLeftShift hE φ t x))
  map_one' := AutSubshift.ext fun x ↦ Subtype.ext (by
    rw [AutSubshift.coe_mkOfHomeomorph, AutSubshift.one_apply]; exact eggAutPsiFun_one hE x)
  map_mul' φ₁ φ₂ := AutSubshift.ext fun x ↦ Subtype.ext (by
    rw [AutSubshift.coe_mkOfHomeomorph, AutSubshift.mul_apply,
      AutSubshift.coe_mkOfHomeomorph, AutSubshift.coe_mkOfHomeomorph]
    exact eggAutPsiFun_mul hE φ₁ φ₂ x)

private theorem coe_eggAutPsi {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) (φ : EggAut X E) (x : X) :
    ((eggAutPsi hE φ).1 x : G → A) = eggAutPsiFun φ x := by simp [eggAutPsi]

/-- Pointwise evaluation of `eggAutPsi hE φ` at `g = h * w.1` for `h ∈ eggPositions E x.1`. -/
theorem eggAutPsi_apply_eq {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) (φ : EggAut X E) (x : X) {h g : G}
    (hh : h ∈ eggPositions E x.1) (w : W) (hg : h * w.1 = g) :
    ∃ q : E, (φ.1.1 (eggModelProj X E x)).1 h = .egg q ∧ ((eggAutPsi hE φ).1 x).1 g = q.1 w := by
  refine ⟨eggAutTheta φ x ⟨h, hh⟩, (egg_eggAutTheta φ x ⟨h, hh⟩).symm, ?_⟩
  rw [coe_eggAutPsi, eggAutPsiFun]
  exact eggExchange_apply_eq hE _ (eggAutTheta_fix_invariant φ x) hh w hg

/-- Pointwise evaluation of `eggAutPsi hE φ` outside `eggPositions E x.1 * W`. -/
theorem eggAutPsi_apply_of_not_exists {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) (φ : EggAut X E) (x : X) {g : G}
    (hno : ¬ ∃ h ∈ eggPositions E x.1, ∃ w : W, h * w.1 = g) :
    ((eggAutPsi hE φ).1 x).1 g = x.1 g := by
  rw [coe_eggAutPsi, eggAutPsiFun]; exact eggExchange_apply_of_not_exists _ hno

/-- Factor compatibility `η_E(Ψ_E(φ)(x)) = φ(η_E(x))`. -/
theorem eggAutPsi_apply_eggModelProj {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) (φ : EggAut X E) (x : X) :
    eggModelProj X E ((eggAutPsi hE φ).1 x) = φ.1.1 (eggModelProj X E x) := by
  apply Subtype.ext; rw [coe_eggModelProj, coe_eggAutPsi, eggModelMap_eggAutPsiFun hE φ x]

/-- Master replacement lemma: `eggAutPsi hE` is an injective group homomorphism intertwining
`eggModelMap E`. -/
theorem lem_master_replacement {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) :
    Function.Injective (eggAutPsi hE) ∧
      ∀ (φ : EggAut X E) (x : X),
        eggModelMap E ((eggAutPsi hE φ).1 x).1 = (φ.1.1 (eggModelProj X E x)).1 := by
  refine ⟨fun φ₁ φ₂ heq ↦ EggAut.ext fun y ↦ ?_, fun φ x ↦ ?_⟩
  · obtain ⟨x, rfl⟩ := eggModelProj_surjective X E y
    rw [← eggAutPsi_apply_eggModelProj hE φ₁ x, ← eggAutPsi_apply_eggModelProj hE φ₂ x, heq]
  · exact congrArg Subtype.val (eggAutPsi_apply_eggModelProj hE φ x)

private def eggSymbolPerm {W : Finset G} {E : Set (W → A)} (σ : Equiv.Perm E) :
    EggSymbol E → EggSymbol E
  | .star => .star
  | .egg q => .egg (σ q)

private theorem eggSymbolPerm_mem_eggModelSubshift {X : MulSubshift A G} {Y W : Finset G}
    {E : Set (W → A)} (hE : IsEggMarker X Y W E) (σ : Equiv.Perm E) (y : eggModelSubshift X E) :
    (fun g ↦ eggSymbolPerm σ (y.1 g)) ∈ eggModelSubshift X E := by
  obtain ⟨x, hx, hxy⟩ := mem_eggModelSubshift_iff.mp y.2
  let θ : eggPositions E x → E := fun h ↦ σ ⟨res W (leftShift h.1⁻¹ x), h.2⟩
  have hθ : ∀ a b : eggPositions E x, b.1⁻¹ * a.1 ∈ fixSubgroup X → θ a = θ b := by
    intro a b hab
    have hsh : leftShift a.1⁻¹ x = leftShift b.1⁻¹ x := by
      have hf := mem_fixSubgroup_iff.mp hab (leftShift a.1⁻¹ x)
        (mem_mulSubshift_leftShift_iff.mpr hx)
      simpa [← leftShift_mul] using hf.symm
    exact congrArg σ (Subtype.ext (congrArg (res W) hsh))
  refine mem_eggModelSubshift_iff.mpr ⟨eggExchange E x θ, eggExchange_mem hE hx θ hθ, ?_⟩
  funext g; rw [eggModelMap_eggExchange hE hx θ hθ g, ← hxy]
  by_cases hg : g ∈ eggPositions E x
  · rw [dite_eq_left hg, eggModelMap_apply_of_mem hg]; rfl
  · rw [dite_eq_right hg, eggModelMap_apply_of_notMem hg]; rfl

/-- Egg automorphism `μ_σ ∈ Aut_E(η_E(X))` induced by a permutation `σ : Equiv.Perm E`. -/
@[nolint defsWithUnderscore]
noncomputable def eggPermEggAut {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) (σ : Equiv.Perm E) : EggAut X E :=
  let toM : Equiv.Perm E → eggModelSubshift X E → eggModelSubshift X E := fun τ y ↦
    ⟨fun g ↦ eggSymbolPerm τ (y.1 g), eggSymbolPerm_mem_eggModelSubshift hE τ y⟩
  have hcont : ∀ τ : Equiv.Perm E, Continuous (toM τ) := fun τ ↦
    (continuous_pi fun g ↦ (continuous_of_discreteTopology (f := eggSymbolPerm τ)).comp
      ((continuous_apply g).comp continuous_subtype_val)).subtype_mk _
  ⟨AutSubshift.mkOfHomeomorph
    { toFun := toM σ, invFun := toM σ⁻¹
      left_inv := fun y ↦ Subtype.ext (funext fun g ↦ by
        cases hval : y.1 g <;> simp [toM, eggSymbolPerm, hval])
      right_inv := fun y ↦ Subtype.ext (funext fun g ↦ by
        cases hval : y.1 g <;> simp [toM, eggSymbolPerm, hval])
      continuous_toFun := hcont σ, continuous_invFun := hcont σ⁻¹ }
    (fun t y ↦ Subtype.ext (funext fun g ↦ by simp [toM, coe_restrictLeftShift, leftShift_apply])),
   fun y g ↦ by
    rw [AutSubshift.coe_mkOfHomeomorph]
    change eggSymbolPerm σ (y.1 g) = .star ↔ y.1 g = .star
    cases hval : y.1 g <;> simp [eggSymbolPerm]⟩

private theorem eggPermEggAut_apply {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) (σ : Equiv.Perm E) (y : eggModelSubshift X E) (g : G) :
    ((eggPermEggAut hE σ).1.1 y).1 g = eggSymbolPerm σ (y.1 g) := by simp [eggPermEggAut]

/-- Group homomorphism `Equiv.Perm E →* EggAut X E`. -/
@[nolint defsWithUnderscore]
noncomputable def eggPermEggAutHom {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) : Equiv.Perm E →* EggAut X E where
  toFun := eggPermEggAut hE
  map_one' := EggAut.ext fun y ↦ Subtype.ext (funext fun g ↦ by
    rw [eggPermEggAut_apply, Subgroup.coe_one, AutSubshift.one_apply]; cases y.1 g <;> rfl)
  map_mul' σ₁ σ₂ := EggAut.ext fun y ↦ Subtype.ext (funext fun g ↦ by
    rw [eggPermEggAut_apply, Subgroup.coe_mul, AutSubshift.mul_apply,
      eggPermEggAut_apply, eggPermEggAut_apply]
    cases y.1 g <;> rfl)

/-- Automorphism `φ_σ ∈ Aut(X)` induced by a permutation `σ : Equiv.Perm E`. -/
@[nolint defsWithUnderscore]
noncomputable def eggPermAut {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) (σ : Equiv.Perm E) : AutSubshift X :=
  eggAutPsi hE (eggPermEggAut hE σ)

/-- Group homomorphism `Equiv.Perm E →* AutSubshift X` induced by a `(Y, W)`-egg marker `E`. -/
@[nolint defsWithUnderscore]
noncomputable def eggPermAutHom {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) : Equiv.Perm E →* AutSubshift X :=
  (eggAutPsi hE).comp (eggPermEggAutHom hE)

/-- Explicit evaluation of `eggPermAut hE σ` at `g = h * w.1` for `h ∈ eggPositions E x.1` and
`w : W`. -/
theorem eggPermAut_apply_eq {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) (σ : Equiv.Perm E) (x : X) {h g : G}
    (hh : h ∈ eggPositions E x.1) (w : W) (hg : h * w.1 = g) :
    ((eggPermAut hE σ).1 x).1 g =
      (σ ⟨res W (leftShift h⁻¹ x.1), mem_eggPositions_iff.mp hh⟩).1 w := by
  rw [eggPermAut, coe_eggAutPsi, eggAutPsiFun,
    eggExchange_apply_eq hE _ (eggAutTheta_fix_invariant _ x) hh w hg]
  have hθ : eggAutTheta (eggPermEggAut hE σ) x ⟨h, hh⟩ =
      σ ⟨res W (leftShift h⁻¹ x.1), mem_eggPositions_iff.mp hh⟩ := EggSymbol.egg.inj (by
    rw [egg_eggAutTheta, eggPermEggAut_apply, coe_eggModelProj, eggModelMap_apply_of_mem hh]; rfl)
  rw [hθ]

/-- Explicit evaluation of `eggPermAut hE σ` outside `eggPositions E x.1 * W`. -/
theorem eggPermAut_apply_of_not_exists {X : MulSubshift A G} {Y W : Finset G} {E : Set (W → A)}
    (hE : IsEggMarker X Y W E) (σ : Equiv.Perm E) (x : X) {g : G}
    (hno : ¬ ∃ h ∈ eggPositions E x.1, ∃ w : W, h * w.1 = g) :
    ((eggPermAut hE σ).1 x).1 g = x.1 g := by
  rw [eggPermAut, coe_eggAutPsi, eggAutPsiFun]; exact eggExchange_apply_of_not_exists _ hno

/-- Permutation replacement corollary: `eggPermAutHom hE : Equiv.Perm E →* AutSubshift X` is an
injective group homomorphism permuting `E`-occurrences via `σ` and fixing remaining coordinates. -/
theorem cor_automorfismo_reemplazos_bien_definido {X : MulSubshift A G} {Y W : Finset G}
    {E : Set (W → A)} (hE : IsEggMarker X Y W E) :
    Function.Injective (eggPermAutHom hE) ∧
      ∀ (σ : Equiv.Perm E) (x : X) (g : G),
        (∀ (h : G) (hh : h ∈ eggPositions E x.1) (w : W), h * w.1 = g →
          ((eggPermAutHom hE σ).1 x).1 g =
            (σ ⟨res W (leftShift h⁻¹ x.1), mem_eggPositions_iff.mp hh⟩).1 w) ∧
        ((¬ ∃ h ∈ eggPositions E x.1, ∃ w : W, h * w.1 = g) →
          ((eggPermAutHom hE σ).1 x).1 g = x.1 g) := by
  refine ⟨fun σ₁ σ₂ heq ↦ ?_, fun σ x g ↦
    ⟨fun h hh w hg ↦ eggPermAut_apply_eq hE σ x hh w hg,
     fun hno ↦ eggPermAut_apply_of_not_exists hE σ x hno⟩⟩
  have hpeq : eggPermEggAut hE σ₁ = eggPermEggAut hE σ₂ := (lem_master_replacement hE).1 heq
  ext q
  obtain ⟨x, hx, hres⟩ := mem_lang_iff.mp (hE.mem_lang_of_mem q.2)
  have h1 := congrArg (fun φ : EggAut X E ↦ (φ.1.1 (eggModelProj X E ⟨x, hx⟩)).1 1) hpeq
  have hres1 : res W (leftShift (1 : G)⁻¹ x) = q.1 := by rw [inv_one, leftShift_one, hres]
  have hmem : res W (leftShift (1 : G)⁻¹ x) ∈ E := hres1 ▸ q.2
  rw [eggPermEggAut_apply, eggPermEggAut_apply, coe_eggModelProj,
    eggModelMap_apply_of_mem hmem] at h1
  have h2 := EggSymbol.egg.inj h1
  have hsub : (⟨res W (leftShift (1 : G)⁻¹ x), hmem⟩ : E) = q := Subtype.ext hres1
  rw [hsub] at h2
  exact congrFun (congrArg Subtype.val h2) _

end EggAut

/-! ### 5. Complete egg markers and full-shift witness -/

section CompleteEggMarkers

/-- A subshift `X` **admits complete egg markers** if for every `F : Finset G` there exist
`Y W : Finset G` with `F ⊆ Y`, `hFW : F ⊆ W`, and a `(Y, W)`-egg marker `E` realizing
`lang X F`. -/
@[nolint defsWithUnderscore]
def AdmitsCompleteEggMarkers {A G : Type*} [TopologicalSpace A] [Group G]
    (X : MulSubshift A G) : Prop :=
  ∀ F : Finset G, ∃ (Y W : Finset G) (hFW : F ⊆ W) (E : Set (W → A)),
    F ⊆ Y ∧ IsEggMarker X Y W E ∧ IsEggMarkerRealizes hFW E (lang X F)

/-- Definitional expansion of `AdmitsCompleteEggMarkers`. -/
theorem admitsCompleteEggMarkers_def {A G : Type*} [TopologicalSpace A] [Group G]
    (X : MulSubshift A G) :
    AdmitsCompleteEggMarkers X = ∀ F : Finset G, ∃ (Y W : Finset G) (hFW : F ⊆ W)
      (E : Set (W → A)), F ⊆ Y ∧ IsEggMarker X Y W E ∧ IsEggMarkerRealizes hFW E (lang X F) :=
  (rfl)

/-- Logical characterization of `AdmitsCompleteEggMarkers`. -/
@[simp]
theorem admitsCompleteEggMarkers_iff {A G : Type*} [TopologicalSpace A] [Group G]
    {X : MulSubshift A G} :
    AdmitsCompleteEggMarkers X ↔ ∀ F : Finset G, ∃ (Y W : Finset G) (hFW : F ⊆ W)
      (E : Set (W → A)), F ⊆ Y ∧ IsEggMarker X Y W E ∧ IsEggMarkerRealizes hFW E (lang X F) :=
  Iff.rfl

/-- Non-vacuity check: on `⊤ : MulSubshift Bool (Multiplicative ℤ)`, `{1}` admits a
`(Y, W)`-egg marker `E` realizing `lang ⊤ {1}` with `Nontrivial (Equiv.Perm E)`. -/
theorem exists_eggMarker_fullShift_int :
    ∃ (Y W : Finset (Multiplicative ℤ)) (hFW : ({1} : Finset (Multiplicative ℤ)) ⊆ W)
      (E : Set (W → Bool)), ({1} : Finset (Multiplicative ℤ)) ⊆ Y ∧
      IsEggMarker (⊤ : MulSubshift Bool (Multiplicative ℤ)) Y W E ∧
      IsEggMarkerRealizes hFW E (lang (⊤ : MulSubshift Bool (Multiplicative ℤ)) {1}) ∧
      Nontrivial (Equiv.Perm E) := by
  classical
  let Y : Finset (Multiplicative ℤ) := {1}
  let W : Finset (Multiplicative ℤ) := ({-1, 0, 1, 2} : Finset ℤ).map
    ⟨Multiplicative.ofAdd, Multiplicative.ofAdd.injective⟩
  have hmemW : ∀ n : ℤ, Multiplicative.ofAdd n ∈ W ↔ n ∈ ({-1, 0, 1, 2} : Finset ℤ) :=
    fun n ↦ by rw [Finset.mem_map]; simp
  have hFW : ({1} : Finset (Multiplicative ℤ)) ⊆ W := fun g hg ↦ by
    rw [Finset.mem_singleton.mp hg]; exact (hmemW 0).mpr (by simp)
  have hssub : Y ⊂ W := Finset.ssubset_iff_subset_ne.mpr ⟨hFW, fun heq ↦ by
    have hy : Multiplicative.ofAdd (1 : ℤ) ∈ Y := heq.symm ▸ (hmemW 1).mpr (by simp)
    exact absurd (Multiplicative.ofAdd.injective (Finset.mem_singleton.mp hy)) one_ne_zero⟩
  let x₀ : Multiplicative ℤ → Bool := fun t ↦ decide (Multiplicative.toAdd t = 1)
  let x₁ : Multiplicative ℤ → Bool := fun t ↦
    if Multiplicative.toAdd t = 0 then true else decide (Multiplicative.toAdd t = 1)
  let d : finsetSdiff W Y → Bool := res (finsetSdiff W Y) x₀
  let E : Set (W → Bool) := {q | patSub (finsetSdiff_subset W Y) q = d}
  have hdM : IsMarker (⊤ : MulSubshift Bool (Multiplicative ℤ)) Y W d := by
    refine isMarker_iff.mpr
      ⟨hssub, res_mem_lang (MulSubshift.mem_top x₀) _, fun g ⟨w, hw, y, hy, hgw⟩ hgfix hover ↦ ?_⟩
    rw [Finset.mem_singleton.mp hy, inv_one, mul_one] at hgw
    have hgn : g ≠ 1 := fun h1 ↦ hgfix (h1 ▸ Subgroup.one_mem _)
    have hw_mem : Multiplicative.toAdd g ∈ ({-1, 0, 1, 2} : Finset ℤ) :=
      (hmemW _).mp (by simpa [hgw] using hw)
    have hcase : ∀ u : Multiplicative ℤ, (Multiplicative.toAdd u = 1 ∨ Multiplicative.toAdd u = 2) →
        ¬ IsGOverlapping u d := fun u hu huov ↦ by
      rw [isGOverlapping_iff] at huov
      rcases hu with h1 | h2
      · let a : Multiplicative ℤ := Multiplicative.ofAdd (2 : ℤ)
        have hua : u⁻¹ * a = Multiplicative.ofAdd (1 : ℤ) :=
          Multiplicative.toAdd.injective (by change -Multiplicative.toAdd u + 2 = 1; omega)
        have hev := huov a (mem_finsetSdiff.mpr ⟨(hmemW 2).mpr (by simp), by simp [Y, a]⟩)
          (mem_finsetSdiff.mpr ⟨hua ▸ (hmemW 1).mpr (by simp), by simp [Y, hua]⟩)
        simp [d, res_apply, x₀, a, hua] at hev
      · let a : Multiplicative ℤ := Multiplicative.ofAdd (1 : ℤ)
        have hua : u⁻¹ * a = Multiplicative.ofAdd (-1 : ℤ) :=
          Multiplicative.toAdd.injective (by change -Multiplicative.toAdd u + 1 = -1; omega)
        have hev := huov a (mem_finsetSdiff.mpr ⟨(hmemW 1).mpr (by simp), by simp [Y, a]⟩)
          (mem_finsetSdiff.mpr ⟨hua ▸ (hmemW (-1)).mpr (by simp), by simp [Y, hua]⟩)
        simp [d, res_apply, x₀, a, hua] at hev
    simp only [Finset.mem_insert, Finset.mem_singleton] at hw_mem
    rcases hw_mem with hm1 | h0 | h1 | h2
    · exact hcase g⁻¹ (Or.inl (by change -Multiplicative.toAdd g = 1; omega))
        (isGOverlapping_inv_iff.mpr hover)
    · exact hgn (Multiplicative.toAdd.injective h0)
    · exact hcase g (Or.inl h1) hover
    · exact hcase g (Or.inr h2) hover
  have hE : IsEggMarker (⊤ : MulSubshift Bool (Multiplicative ℤ)) Y W E :=
    ⟨hssub, fun q _ ↦ by
        rw [← res_splicePat_self W x₀ q]; exact res_mem_lang (MulSubshift.mem_top _) W,
      ⟨d, hdM, fun _ hq ↦ hq⟩, fun _ _ _ _ _ _ ↦ Iff.rfl⟩
  have hreal : IsEggMarkerRealizes hFW E (lang (⊤ : MulSubshift Bool (Multiplicative ℤ)) {1}) := by
    rw [isEggMarkerRealizes_iff]; ext p; constructor
    · intro _
      let q : W → Bool := fun w ↦ if hw : w.1 = 1 then p ⟨1, Finset.mem_singleton_self 1⟩
        else d ⟨w.1, mem_finsetSdiff.mpr ⟨w.2, fun hy ↦ hw (Finset.mem_singleton.mp hy)⟩⟩
      have hqE : q ∈ E := funext fun s ↦ by
        have hs1 : s.1 ≠ 1 := fun h1 ↦ (mem_finsetSdiff.mp s.2).2 (h1 ▸ Finset.mem_singleton_self 1)
        simp [q, patSub_apply, hs1]
      refine ⟨q, hqE, funext fun t ↦ ?_⟩
      obtain rfl : t = ⟨1, Finset.mem_singleton_self 1⟩ := Subtype.ext (Finset.mem_singleton.mp t.2)
      simp [q, patSub_apply]
    · rintro ⟨q, _, rfl⟩
      rw [← res_splicePat_self W x₀ q]
      exact patSub_mem_lang hFW (res_mem_lang (MulSubshift.mem_top _) W)
  have hq₀ : res W x₀ ∈ E := patSub_res (finsetSdiff_subset W Y) x₀
  have hq₁ : res W x₁ ∈ E := funext fun s ↦ by
    have hs1 : s.1 ≠ 1 := fun h1 ↦ (mem_finsetSdiff.mp s.2).2 (h1 ▸ Finset.mem_singleton_self 1)
    have hs0 : Multiplicative.toAdd s.1 ≠ 0 := fun h0 ↦ hs1 (Multiplicative.toAdd.injective h0)
    rw [patSub_apply]; dsimp [d]; rw [res_apply, res_apply]
    dsimp [x₀, x₁]; rw [ite_eq_right_iff.mpr fun h ↦ absurd h hs0]
  have hne : (⟨res W x₀, hq₀⟩ : E) ≠ ⟨res W x₁, hq₁⟩ := fun h ↦ by
    have hv := congrFun (congrArg Subtype.val h) ⟨1, hFW (Finset.mem_singleton_self 1)⟩
    simp [x₀, x₁] at hv
  exact ⟨Y, W, hFW, E, Subset.rfl, hE, hreal,
    ⟨⟨Equiv.swap ⟨res W x₀, hq₀⟩ ⟨res W x₁, hq₁⟩, 1, fun h ↦ hne (by
      have hv := congrArg (fun σ : Equiv.Perm E ↦ σ ⟨res W x₀, hq₀⟩) h
      simpa using hv.symm)⟩⟩⟩

end CompleteEggMarkers

end Papers.arxiv_2501_14463
