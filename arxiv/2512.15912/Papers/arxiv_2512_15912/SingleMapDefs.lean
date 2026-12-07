module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marek Balcerzak, Ľubica Holá, Olena
   Karlova, Piotr Szuca, "Borel 1 type mappings and the respective equi-families",
   arXiv:2512.15912, https://arxiv.org/abs/2512.15912. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.SetTheory.Descriptive.BaireOne
public import PaperLib.Topology.Baire.BaireClassOne
public import PaperLib.Topology.Baire.SigmaDiscreteFamily
public import PaperLib.Topology.Baire.SigmaProduct
public import Mathlib.Topology.MetricSpace.Bounded

import Mathlib.Topology.Baire.Lemmas

/-!
# Function Classes Related to Borel Class 1 and Hereditarily Baire Spaces

This module defines the single-function classes from Section 2.1 of Balcerzak, Holá, Karlova,
and Szuca, *"Borel 1 type mappings and the respective equi-families"* (`arXiv:2512.15912v3`),
using the canonical `TopologicalSpace.IsHereditarilyBaireSpace` from
`PaperLib.Topology.Baire.SigmaProduct`:

- Function classes (`\label{OneF}`, Definition 2.1 and Definition 2.3):
  - `Papers.arxiv_2512_15912.IsWeaklySeparated` (`(WS)`),
  - `Papers.arxiv_2512_15912.IsFragmentable` (`(Frag)`),
  - `Papers.arxiv_2512_15912.IsCliquish` (`(Cliq)`),
  - `Papers.arxiv_2512_15912.HasLP` (`(LP)`, Lebesgue property),
  - `Papers.arxiv_2512_15912.HasGLP` (`(GLP)`, generalized Lebesgue property),
  - `Papers.arxiv_2512_15912.HasPCP` (`(PCP)`, point of continuity property),
  - `Papers.arxiv_2512_15912.HasPWD` (`(PWD)`, pointwise discontinuous),
  - `Papers.arxiv_2512_15912.HasLTZ` (`(LTZ)`, Lee–Tang–Zhao property).

## Source correspondence

- `Equi_properties.tex` (`arXiv:2512.15912v3`, Section 2.1):
  - Definition 2.1: `IsWeaklySeparated`, `IsFragmentable`, `IsCliquish`, `HasLP`,
    `HasGLP`, `HasPCP`, `HasPWD` (and `Descriptive.IsBaireOne` for `(Borel 1)`).
  - Definition 2.3 (LTZ): `HasLTZ`.
  - Hereditarily Baire spaces: `TopologicalSpace.IsHereditarilyBaireSpace`
    and `isHereditarilyBaireSpace_isOpen_subtype`.

## Formalization Notes

None.
-/

public section

open Filter Function Metric Set TopologicalSpace Topology
open scoped ENNReal

namespace Papers.arxiv_2512_15912

/-! ### Open-subspace inheritance for `TopologicalSpace.IsHereditarilyBaireSpace` -/

section HereditarilyBaire

/-- Every open subspace of a hereditarily Baire space is hereditarily Baire. -/
theorem isHereditarilyBaireSpace_isOpen_subtype {X : Type*} [TopologicalSpace X]
    (hX : TopologicalSpace.IsHereditarilyBaireSpace X) {U : Set X} (hU : IsOpen U) :
    TopologicalSpace.IsHereditarilyBaireSpace U := by
  refine ⟨fun K hKc ↦ ?_⟩
  have hKc_eq : (Subtype.val : U → X) '' K = closure ((Subtype.val : U → X) '' K) ∩ U := by
    refine Subset.antisymm ?_ ?_
    · rintro x ⟨y, hy, rfl⟩
      exact ⟨subset_closure ⟨y, hy, rfl⟩, y.2⟩
    · rintro x ⟨hxcl, hxU⟩
      have hmem : (⟨x, hxU⟩ : U) ∈ closure K := by
        rw [IsEmbedding.subtypeVal.closure_eq_preimage_closure_image]
        exact hxcl
      rw [hKc.closure_eq] at hmem
      exact ⟨⟨x, hxU⟩, hmem, rfl⟩
  let C := closure ((Subtype.val : U → X) '' K)
  have _ : BaireSpace C := hX.baireSpace_of_isClosed C isClosed_closure
  let V : Set C := (Subtype.val : C → X) ⁻¹' U
  have hVo : IsOpen V := hU.preimage continuous_subtype_val
  let e : K ≃ₜ V :=
    { toFun := fun x ↦ ⟨⟨x.1.1, subset_closure ⟨x.1, x.2, rfl⟩⟩, x.1.2⟩
      invFun := fun y ↦ ⟨⟨y.1.1, y.2⟩, by
        obtain ⟨⟨z, hzU⟩, hzK, hzeq⟩ :=
          (hKc_eq ▸ ⟨y.1.2, y.2⟩ : y.1.1 ∈ (Subtype.val : U → X) '' K)
        exact (Subtype.ext hzeq : (⟨z, hzU⟩ : U) = ⟨y.1.1, y.2⟩) ▸ hzK⟩
      left_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      right_inv := fun ⟨⟨_, _⟩, _⟩ ↦ rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact (hVo.isOpenEmbedding_subtypeVal.comp e.isOpenEmbedding).baireSpace

end HereditarilyBaire

/-! ### Section 2.1 function classes (`\label{OneF}`, Definition 2.3) -/

section FunctionClasses

variable {X Y : Type*} [TopologicalSpace X] [PseudoMetricSpace Y]

/-- A map `f : X → Y` is **weakly separated** (`IsWeaklySeparated f`, `(WS)`) if for every
`ε > 0` there exists an open neighborhood assignment `V : X → Set X` (`x ∈ V x`) such that
`(x, y) ∈ V y × V x` implies `dist (f x) (f y) < ε`. -/
@[expose]
def IsWeaklySeparated (f : X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ V : X → Set X,
    (∀ x : X, IsOpen (V x) ∧ x ∈ V x) ∧ ∀ x y : X, x ∈ V y → y ∈ V x → dist (f x) (f y) < ε

lemma isWeaklySeparated_def (f : X → Y) : IsWeaklySeparated f = (∀ ε : ℝ, 0 < ε →
    ∃ V : X → Set X, (∀ x : X, IsOpen (V x) ∧ x ∈ V x) ∧
      ∀ x y : X, x ∈ V y → y ∈ V x → dist (f x) (f y) < ε) := rfl

@[simp, grind =]
lemma isWeaklySeparated_iff {f : X → Y} : IsWeaklySeparated f ↔ ∀ ε : ℝ, 0 < ε →
    ∃ V : X → Set X, (∀ x : X, IsOpen (V x) ∧ x ∈ V x) ∧
      ∀ x y : X, x ∈ V y → y ∈ V x → dist (f x) (f y) < ε := Iff.rfl

/-- A map `f : X → Y` is **fragmentable** (`IsFragmentable f`, `(Frag)`) if for every `ε > 0`
and every nonempty closed subset `F ⊆ X`, there exists an open set `U ⊆ X` such that `U ∩ F` is
nonempty and `Metric.ediam (f '' (U ∩ F)) < ENNReal.ofReal ε`. -/
@[expose]
def IsFragmentable (f : X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ F : Set X, IsClosed F → F.Nonempty →
    ∃ U : Set X, IsOpen U ∧ (U ∩ F).Nonempty ∧ Metric.ediam (f '' (U ∩ F)) < ENNReal.ofReal ε

lemma isFragmentable_def (f : X → Y) : IsFragmentable f = (∀ ε : ℝ, 0 < ε →
    ∀ F : Set X, IsClosed F → F.Nonempty →
      ∃ U : Set X, IsOpen U ∧ (U ∩ F).Nonempty ∧
        Metric.ediam (f '' (U ∩ F)) < ENNReal.ofReal ε) := rfl

@[simp, grind =]
lemma isFragmentable_iff {f : X → Y} : IsFragmentable f ↔ ∀ ε : ℝ, 0 < ε →
    ∀ F : Set X, IsClosed F → F.Nonempty →
      ∃ U : Set X, IsOpen U ∧ (U ∩ F).Nonempty ∧
        Metric.ediam (f '' (U ∩ F)) < ENNReal.ofReal ε := Iff.rfl

/-- A map `f : X → Y` is **cliquish** (`IsCliquish f`, `(Cliq)`) if for every `ε > 0` and every
nonempty open subset `U ⊆ X`, there exists a nonempty open subset `O ⊆ U` such that
`Metric.ediam (f '' O) < ENNReal.ofReal ε`. -/
@[expose]
def IsCliquish (f : X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∀ U : Set X, IsOpen U → U.Nonempty →
    ∃ O ⊆ U, IsOpen O ∧ O.Nonempty ∧ Metric.ediam (f '' O) < ENNReal.ofReal ε

lemma isCliquish_def (f : X → Y) : IsCliquish f = (∀ ε : ℝ, 0 < ε →
    ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ O ⊆ U, IsOpen O ∧ O.Nonempty ∧ Metric.ediam (f '' O) < ENNReal.ofReal ε) := rfl

@[simp, grind =]
lemma isCliquish_iff {f : X → Y} : IsCliquish f ↔ ∀ ε : ℝ, 0 < ε →
    ∀ U : Set X, IsOpen U → U.Nonempty →
      ∃ O ⊆ U, IsOpen O ∧ O.Nonempty ∧ Metric.ediam (f '' O) < ENNReal.ofReal ε := Iff.rfl

/-- A map `f : X → Y` has the **Lebesgue property** (`HasLP f`, `(LP)`) if for every `ε > 0`
there is a countable closed cover `(X_n)_{n ∈ ℕ}` of `X` with
`Metric.ediam (f '' X_n) ≤ ENNReal.ofReal ε` for all `n`. -/
@[expose]
def HasLP (f : X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ C : ℕ → Set X,
    (∀ n : ℕ, IsClosed (C n)) ∧ (⋃ n : ℕ, C n) = Set.univ ∧
    ∀ n : ℕ, Metric.ediam (f '' C n) ≤ ENNReal.ofReal ε

lemma hasLP_def (f : X → Y) : HasLP f = (∀ ε : ℝ, 0 < ε → ∃ C : ℕ → Set X,
    (∀ n : ℕ, IsClosed (C n)) ∧ (⋃ n : ℕ, C n) = Set.univ ∧
    ∀ n : ℕ, Metric.ediam (f '' C n) ≤ ENNReal.ofReal ε) := rfl

@[simp, grind =]
lemma hasLP_iff {f : X → Y} : HasLP f ↔ ∀ ε : ℝ, 0 < ε → ∃ C : ℕ → Set X,
    (∀ n : ℕ, IsClosed (C n)) ∧ (⋃ n : ℕ, C n) = Set.univ ∧
    ∀ n : ℕ, Metric.ediam (f '' C n) ≤ ENNReal.ofReal ε := Iff.rfl

/-- A map `f : X → Y` has the **generalized Lebesgue property** (`HasGLP f`, `(GLP)`) if for
every `ε > 0` there is a $\sigma$-discrete family `𝒜` of closed subsets of `X` covering `X` with
`Metric.ediam (f '' A) ≤ ENNReal.ofReal ε` for all `A ∈ 𝒜`. -/
@[expose]
def HasGLP (f : X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ 𝒜 : Set (Set X),
    IsSigmaDiscreteSetFamily 𝒜 ∧ (∀ A ∈ 𝒜, IsClosed A) ∧ ⋃₀ 𝒜 = Set.univ ∧
    ∀ A ∈ 𝒜, Metric.ediam (f '' A) ≤ ENNReal.ofReal ε

lemma hasGLP_def (f : X → Y) : HasGLP f = (∀ ε : ℝ, 0 < ε → ∃ 𝒜 : Set (Set X),
    IsSigmaDiscreteSetFamily 𝒜 ∧ (∀ A ∈ 𝒜, IsClosed A) ∧ ⋃₀ 𝒜 = Set.univ ∧
    ∀ A ∈ 𝒜, Metric.ediam (f '' A) ≤ ENNReal.ofReal ε) := rfl

@[simp, grind =]
lemma hasGLP_iff {f : X → Y} : HasGLP f ↔ ∀ ε : ℝ, 0 < ε → ∃ 𝒜 : Set (Set X),
    IsSigmaDiscreteSetFamily 𝒜 ∧ (∀ A ∈ 𝒜, IsClosed A) ∧ ⋃₀ 𝒜 = Set.univ ∧
    ∀ A ∈ 𝒜, Metric.ediam (f '' A) ≤ ENNReal.ofReal ε := Iff.rfl

/-- A map `f : X → Y` has the **point of continuity property** (`HasPCP f`, `(PCP)`) if for
every nonempty closed subset `F ⊆ X`, the restriction `F.domRestrict f` has a point of continuity
(equivalently, `∃ x ∈ F, ContinuousWithinAt f F x`). -/
@[expose]
def HasPCP (f : X → Y) : Prop :=
  ∀ F : Set X, IsClosed F → F.Nonempty → ∃ x : F, ContinuousAt (F.domRestrict f) x

lemma hasPCP_def (f : X → Y) :
    HasPCP f = ∀ F : Set X, IsClosed F → F.Nonempty → ∃ x : F, ContinuousAt (F.domRestrict f) x :=
  rfl

@[simp, grind =]
lemma hasPCP_iff {f : X → Y} :
    HasPCP f ↔ ∀ F : Set X, IsClosed F → F.Nonempty → ∃ x : F, ContinuousAt (F.domRestrict f) x :=
  Iff.rfl

/-- Characterization of `HasPCP` in terms of `ContinuousWithinAt`. -/
lemma hasPCP_iff_continuousWithinAt {f : X → Y} :
    HasPCP f ↔ ∀ F : Set X, IsClosed F → F.Nonempty → ∃ x ∈ F, ContinuousWithinAt f F x := by
  constructor
  · intro h F hFc hFne
    obtain ⟨⟨x, hx⟩, hxcont⟩ := h F hFc hFne
    exact ⟨x, hx, (continuousWithinAt_iff_continuousAt_domRestrict f hx).mpr hxcont⟩
  · intro h F hFc hFne
    obtain ⟨x, hx, hxcont⟩ := h F hFc hFne
    exact ⟨⟨x, hx⟩, (continuousWithinAt_iff_continuousAt_domRestrict f hx).mp hxcont⟩

/-- A map `f : X → Y` is **pointwise discontinuous** (`HasPWD f`, `(PWD)`) if for every nonempty
open subset `U ⊆ X`, the restriction `U.domRestrict f` has a point of continuity (equivalently,
the set of continuity points of `f` is dense in `X`). -/
@[expose]
def HasPWD (f : X → Y) : Prop :=
  ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x : U, ContinuousAt (U.domRestrict f) x

lemma hasPWD_def (f : X → Y) :
    HasPWD f = ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x : U, ContinuousAt (U.domRestrict f) x :=
  rfl

@[simp, grind =]
lemma hasPWD_iff {f : X → Y} :
    HasPWD f ↔ ∀ U : Set X, IsOpen U → U.Nonempty → ∃ x : U, ContinuousAt (U.domRestrict f) x :=
  Iff.rfl

/-- Characterization of `HasPWD` in terms of density of `{x : X | ContinuousAt f x}`. -/
theorem hasPWD_iff_dense_continuousAt {f : X → Y} :
    HasPWD f ↔ Dense {x : X | ContinuousAt f x} := by
  rw [hasPWD_iff, dense_iff_inter_open]
  constructor
  · intro h U hUo hUne
    obtain ⟨⟨x, hxU⟩, hxcont⟩ := h U hUo hUne
    exact ⟨x, hxU, ((continuousWithinAt_iff_continuousAt_domRestrict f hxU).symm.trans
      (continuousWithinAt_iff_continuousAt (hUo.mem_nhds hxU))).mp hxcont⟩
  · intro h U hUo hUne
    obtain ⟨x, hxU, hxcont⟩ := h U hUo hUne
    exact ⟨⟨x, hxU⟩, ((continuousWithinAt_iff_continuousAt_domRestrict f hxU).symm.trans
      (continuousWithinAt_iff_continuousAt (hUo.mem_nhds hxU))).mpr hxcont⟩

/-- A map `f : X → Y` between metric spaces has the **Lee–Tang–Zhao property** (`HasLTZ f`,
`(LTZ)`) if for every `ε > 0` there is `δ : X → ℝ` with `∀ x, 0 < δ x` such that
`dist x y < min (δ x) (δ y)` implies `dist (f x) (f y) < ε`. -/
@[expose]
def HasLTZ {X : Type*} [PseudoMetricSpace X] (f : X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : X → ℝ,
    (∀ x : X, 0 < δ x) ∧ ∀ x y : X, dist x y < min (δ x) (δ y) → dist (f x) (f y) < ε

lemma hasLTZ_def {X : Type*} [PseudoMetricSpace X] (f : X → Y) :
    HasLTZ f =
      (∀ ε : ℝ, 0 < ε → ∃ δ : X → ℝ,
        (∀ x : X, 0 < δ x) ∧ ∀ x y : X, dist x y < min (δ x) (δ y) → dist (f x) (f y) < ε) :=
  rfl

@[simp, grind =]
lemma hasLTZ_iff {X : Type*} [PseudoMetricSpace X] {f : X → Y} :
    HasLTZ f ↔
      ∀ ε : ℝ, 0 < ε → ∃ δ : X → ℝ,
        (∀ x : X, 0 < δ x) ∧ ∀ x y : X, dist x y < min (δ x) (δ y) → dist (f x) (f y) < ε :=
  Iff.rfl

end FunctionClasses

/-! ### Helper lemmas for diameters, discrete families, and restrictions -/

section Helpers

/-- Strict extended diameter bound from a uniform strict distance bound `< ε / 2`. -/
lemma ediam_lt_of_forall_dist_lt {Y : Type*} [PseudoMetricSpace Y] {S : Set Y}
    {ε : ℝ} (hε : 0 < ε) (h : ∀ y₁ ∈ S, ∀ y₂ ∈ S, dist y₁ y₂ < ε / 2) :
    Metric.ediam S < ENNReal.ofReal ε := by
  refine (Metric.ediam_le_of_forall_dist_le fun y₁ hy₁ y₂ hy₂ ↦ (h y₁ hy₁ y₂ hy₂).le).trans_lt ?_
  exact (ENNReal.ofReal_lt_ofReal_iff hε).mpr (half_lt_self hε)

/-- Intersecting a discrete family of sets on the right with a fixed set preserves discreteness. -/
lemma isDiscreteSetFamily_inter_right {X : Type*} [TopologicalSpace X]
    {ℱ : Set (Set X)} (hℱ : IsDiscreteSetFamily ℱ) (S : Set X) :
    IsDiscreteSetFamily ((fun U : Set X ↦ U ∩ S) '' ℱ) := by
  rw [isDiscreteSetFamily_iff] at hℱ ⊢
  intro x
  obtain ⟨V, hVo, hxV, hsub⟩ := hℱ x
  refine ⟨V, hVo, hxV, ?_⟩
  rintro _ ⟨⟨U₁, hU₁, rfl⟩, y₁, hy₁V, hy₁U, -⟩ _ ⟨⟨U₂, hU₂, rfl⟩, y₂, hy₂V, hy₂U, -⟩
  rw [hsub ⟨hU₁, y₁, hy₁V, hy₁U⟩ ⟨hU₂, y₂, hy₂V, hy₂U⟩]

/-- Intersecting a $\sigma$-discrete family of sets on the right preserves $\sigma$-discreteness. -/
lemma isSigmaDiscreteSetFamily_inter_right {X : Type*} [TopologicalSpace X]
    {ℱ : Set (Set X)} (hℱ : IsSigmaDiscreteSetFamily ℱ) (S : Set X) :
    IsSigmaDiscreteSetFamily ((fun U : Set X ↦ U ∩ S) '' ℱ) := by
  obtain ⟨B, rfl, hB⟩ := isSigmaDiscreteSetFamily_iff.mp hℱ
  exact isSigmaDiscreteSetFamily_iff.mpr
    ⟨fun n ↦ (fun U : Set X ↦ U ∩ S) '' B n, image_iUnion,
      fun n ↦ isDiscreteSetFamily_inter_right (hB n) S⟩

/-- Fragmentability is equivalent to cliquishness of the restriction to every nonempty closed
subset. -/
lemma isFragmentable_iff_restrict_isCliquish {X Y : Type*}
    [TopologicalSpace X] [PseudoMetricSpace Y] {f : X → Y} :
    IsFragmentable f ↔ ∀ F : Set X, IsClosed F → F.Nonempty → IsCliquish (F.domRestrict f) := by
  refine ⟨fun hf F hFc _ ε hε W hWo hWne ↦ ?_, fun h ε hε F hFc hFne ↦ ?_⟩
  · obtain ⟨G, hGo, rfl⟩ := isOpen_induced_iff.mp hWo
    have hGF_ne : (G ∩ F).Nonempty := by
      obtain ⟨⟨x, hxF⟩, hxG⟩ := hWne
      exact ⟨x, hxG, hxF⟩
    obtain ⟨U, hUo, hUne, hdiam⟩ := hf ε hε (closure (G ∩ F)) isClosed_closure
      (hGF_ne.mono subset_closure)
    have hUGF : (U ∩ (G ∩ F)).Nonempty := by
      obtain ⟨x, hxU, hxcl⟩ := hUne
      exact mem_closure_iff.mp hxcl U hUo hxU
    refine ⟨(Subtype.val : F → X) ⁻¹' (U ∩ G), fun ⟨x, _⟩ ⟨_, hxG⟩ ↦ hxG,
      (hUo.inter hGo).preimage continuous_subtype_val, ?_, ?_⟩
    · obtain ⟨x, hxU, hxG, hxF⟩ := hUGF
      exact ⟨⟨x, hxF⟩, hxU, hxG⟩
    · refine (Metric.ediam_mono ?_).trans_lt hdiam
      rintro _ ⟨⟨x, hxF⟩, ⟨hxU, hxG⟩, rfl⟩
      exact ⟨x, ⟨hxU, subset_closure ⟨hxG, hxF⟩⟩, rfl⟩
  · obtain ⟨O, -, hOo, hOne, hdiam⟩ :=
      h F hFc hFne ε hε Set.univ isOpen_univ ⟨⟨hFne.some, hFne.some_mem⟩, trivial⟩
    obtain ⟨U₀, hU₀o, hU₀eq⟩ := isOpen_induced_iff.mp hOo
    refine ⟨U₀, hU₀o, ?_, ?_⟩
    · obtain ⟨⟨x, hxF⟩, hxO⟩ := hOne
      rw [← hU₀eq] at hxO
      exact ⟨x, hxO, hxF⟩
    · have himg : f '' (U₀ ∩ F) = (F.domRestrict f) '' O := by
        ext y
        simp only [mem_image, mem_inter_iff, Subtype.exists, domRestrict_apply]
        rw [← hU₀eq]
        exact ⟨fun ⟨x, ⟨hxU, hxF⟩, hfx⟩ ↦ ⟨x, hxF, hxU, hfx⟩,
          fun ⟨x, hxF, hxU, hfx⟩ ↦ ⟨x, ⟨hxU, hxF⟩, hfx⟩⟩
      rw [himg]
      exact hdiam

end Helpers

end Papers.arxiv_2512_15912
