module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: K. L. Kozlov, A. G. Leiderman, "On two
   methods of constructing compactifications of topological groups", arXiv:2507.10353,
   https://arxiv.org/abs/2507.10353v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.Group.InverseSemigroup
public import PaperLib.Topology.Algebra.RightTopologicalSemigroup
public import PaperLib.Topology.Compactification.Basic
public import PaperLib.Topology.Compactification.Poset
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Algebra.Monoid.Defs
public import Mathlib.Topology.Algebra.Star

/-!
# Definitions and Compactification Posets for Topological Groups

This module formalizes the core definitions and partially ordered sets of compactifications of a
topological group $G$ from K. L. Kozlov and A. G. Leiderman, *"On two methods of constructing
compactifications of topological groups"* (`arXiv:2507.10353v2`), under standard Lean axioms.

All compactifications of $G$ are represented on canonical
`TopologicalSpace.HausdorffCompactification` and `TopologicalSpace.CompactificationClass` carriers.

## Main declarations

- `Papers.arxiv_2507_10353.IsSelfInverse`,
  `Papers.arxiv_2507_10353.CommutesWithSelfInverse`,
  `Papers.arxiv_2507_10353.leftAction`,
  `Papers.arxiv_2507_10353.rightInvAction`,
  `Papers.arxiv_2507_10353.invAction`,
  `Papers.arxiv_2507_10353.IsSemigroupInvolution`: self-inverse maps, equivariance with respect
  to self-inverse maps, group left and inverse actions, conjugate inverse actions, and semigroup
  anti-involutions.
- `Papers.arxiv_2507_10353.IsGCompactification`,
  `Papers.arxiv_2507_10353.IsGBiCompactification`,
  `Papers.arxiv_2507_10353.IsGStarCompactification`,
  `Papers.arxiv_2507_10353.IsLTSCompactification`,
  `Papers.arxiv_2507_10353.IsEllisCompactification`,
  `Papers.arxiv_2507_10353.IsSMCompactification`,
  `Papers.arxiv_2507_10353.IsLTSWithSelfInverse`,
  `Papers.arxiv_2507_10353.IsEllisWithSelfInverse`,
  `Papers.arxiv_2507_10353.IsSMStarCompactification`,
  `Papers.arxiv_2507_10353.IsSIMCompactification`: compactification classes on bundled
  `HausdorffCompactification G` representatives, together with uniqueness of extended actions,
  self-inverse maps, and monoid structures and invariance under `HausdorffCompactification.Equiv`.
- `Papers.arxiv_2507_10353.GCompactificationPoset`,
  `Papers.arxiv_2507_10353.GBiCompactificationPoset`,
  `Papers.arxiv_2507_10353.GStarCompactificationPoset`,
  `Papers.arxiv_2507_10353.EllisCompactificationPoset`,
  `Papers.arxiv_2507_10353.LTSCompactificationPoset`,
  `Papers.arxiv_2507_10353.SMCompactificationPoset`,
  `Papers.arxiv_2507_10353.SMStarCompactificationPoset`,
  `Papers.arxiv_2507_10353.SIMCompactificationPoset`: equivalence-class posets
  $\mathbb{G}(G)$, $\mathbb{G}^{\leftrightarrow}(G)$, $\mathbb{G}^*(G)$, $\mathbb{E}(G)$, and the
  semigroup/monoid/inverse-monoid compactification posets as subtypes of `CompactificationClass G`.

## Source correspondence

- `versionArchivKozLiedII.tex` (`arXiv:2507.10353v2`):
  - Preliminaries: `IsSelfInverse`,
    `CommutesWithSelfInverse`, `leftAction`, `rightInvAction`, `invAction`.
  - Section `\label{class}`: `IsSemigroupInvolution`, `IsGCompactification`,
    `IsGBiCompactification`, `IsGStarCompactification`, `IsLTSCompactification`,
    `IsEllisCompactification`, `IsSMCompactification`, `IsLTSWithSelfInverse`,
    `IsEllisWithSelfInverse`, `IsSMStarCompactification`, `IsSIMCompactification`, and the posets
    `GCompactificationPoset`, `GBiCompactificationPoset`, `GStarCompactificationPoset`,
    `EllisCompactificationPoset`, `LTSCompactificationPoset`, `SMCompactificationPoset`,
    `SMStarCompactificationPoset`, `SIMCompactificationPoset`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2507_10353

open TopologicalSpace

universe u

/-! ### 1. Self-inverse maps, group self-actions, and semigroup involutions -/

section SelfInverseAndActions

/-- A map $s : X \to X$ is *self-inverse* if $s(s(x)) = x$ for all $x \in X$
($s \circ s = \mathrm{id}$). -/
def IsSelfInverse {X : Type*} (s : X → X) : Prop := Function.Involutive s
theorem isSelfInverse_def {X : Type*} (s : X → X) :
    IsSelfInverse s = Function.Involutive s := by rfl
@[simp, grind =] theorem isSelfInverse_iff {X : Type*} {s : X → X} :
    IsSelfInverse s ↔ ∀ x : X, s (s x) = x := by rfl

/-- Characterization of `IsSelfInverse s` via $s \circ s = \mathrm{id}$. -/
theorem isSelfInverse_iff_comp_self {X : Type*} {s : X → X} : IsSelfInverse s ↔ s ∘ s = id := by
  exact ⟨fun hs ↦ funext hs, fun h x ↦ congrFun h x⟩

/-- Composition of a self-inverse map with itself is the identity map. -/
theorem IsSelfInverse.comp_self {X : Type*} {s : X → X} (hs : IsSelfInverse s) : s ∘ s = id := by
  exact funext hs

/-- Pointwise cancellation $s(s(x)) = x$ for a self-inverse map $s$. -/
theorem IsSelfInverse.apply_apply {X : Type*} {s : X → X} (hs : IsSelfInverse s) (x : X) :
    s (s x) = x := by exact hs x

/-- Every self-inverse map is injective. -/
theorem IsSelfInverse.injective {X : Type*} {s : X → X} (hs : IsSelfInverse s) :
    Function.Injective s := by exact Function.Involutive.injective hs

/-- Every self-inverse map is surjective. -/
theorem IsSelfInverse.surjective {X : Type*} {s : X → X} (hs : IsSelfInverse s) :
    Function.Surjective s := by exact Function.Involutive.surjective hs

/-- Every self-inverse map is bijective. -/
theorem IsSelfInverse.bijective {X : Type*} {s : X → X} (hs : IsSelfInverse s) :
    Function.Bijective s := by exact Function.Involutive.bijective hs

/-- A continuous self-inverse map $s : X \to X$ defines a self-inverse homeomorphism
$X \simeq_t X$. -/
def IsSelfInverse.homeomorphOfContinuous {X : Type*} [TopologicalSpace X] {s : X → X}
    (hs : IsSelfInverse s) (hc : Continuous s) : X ≃ₜ X :=
  { toFun := s, invFun := s, left_inv := fun x ↦ hs.apply_apply x,
    right_inv := fun x ↦ hs.apply_apply x, continuous_toFun := hc, continuous_invFun := hc }

@[simp, grind =] theorem IsSelfInverse.homeomorphOfContinuous_apply {X : Type*}
    [TopologicalSpace X] {s : X → X} (hs : IsSelfInverse s) (hc : Continuous s) (x : X) :
    hs.homeomorphOfContinuous hc x = s x := by rfl
@[simp, grind =] theorem IsSelfInverse.homeomorphOfContinuous_symm {X : Type*}
    [TopologicalSpace X] {s : X → X} (hs : IsSelfInverse s) (hc : Continuous s) :
    (hs.homeomorphOfContinuous hc).symm = hs.homeomorphOfContinuous hc := by rfl

/-- Group inversion $g \mapsto g^{-1}$ is a self-inverse map. -/
theorem isSelfInverse_inv (G : Type*) [InvolutiveInv G] : IsSelfInverse (Inv.inv : G → G) := by
  exact inv_involutive

/-- A map $f : X \to Y$ *commutes with self-inverse maps* $s_X : X \to X$ and $s_Y : Y \to Y$ if
$f \circ s_X = s_Y \circ f$. -/
def CommutesWithSelfInverse {X Y : Type*} (sX : X → X) (sY : Y → Y) (f : X → Y) : Prop :=
  f ∘ sX = sY ∘ f
theorem commutesWithSelfInverse_def {X Y : Type*} (sX : X → X) (sY : Y → Y) (f : X → Y) :
    CommutesWithSelfInverse sX sY f = (f ∘ sX = sY ∘ f) := by rfl
@[simp, grind =] theorem commutesWithSelfInverse_iff {X Y : Type*} {sX : X → X} {sY : Y → Y}
    {f : X → Y} : CommutesWithSelfInverse sX sY f ↔ ∀ x : X, f (sX x) = sY (f x) := by
  exact funext_iff

/-- Functional composition identity $f \circ s_X = s_Y \circ f$. -/
theorem CommutesWithSelfInverse.comp_eq {X Y : Type*} {sX : X → X} {sY : Y → Y} {f : X → Y}
    (hf : CommutesWithSelfInverse sX sY f) : f ∘ sX = sY ∘ f := by exact hf

/-- Pointwise commutation $f(s_X(x)) = s_Y(f(x))$. -/
theorem CommutesWithSelfInverse.apply {X Y : Type*} {sX : X → X} {sY : Y → Y} {f : X → Y}
    (hf : CommutesWithSelfInverse sX sY f) (x : X) : f (sX x) = sY (f x) := by
  exact congrFun hf x

/-- Left multiplication action $\alpha(g, h) = g h$ of a magma/group $G$ on itself. -/
def leftAction (G : Type*) [Mul G] (g h : G) : G := g * h
theorem leftAction_def (G : Type*) [Mul G] : leftAction G = fun g h ↦ g * h := by rfl
@[simp, grind =] theorem leftAction_apply {G : Type*} [Mul G] (g h : G) :
    leftAction G g h = g * h := by rfl

/-- Right-inverse left action $\alpha^*(g, h) = h g^{-1}$ of a group $G$ on itself. -/
def rightInvAction (G : Type*) [Group G] (g h : G) : G := h * g⁻¹
theorem rightInvAction_def (G : Type*) [Group G] : rightInvAction G = fun g h ↦ h * g⁻¹ := by rfl
@[simp, grind =] theorem rightInvAction_apply {G : Type*} [Group G] (g h : G) :
    rightInvAction G g h = h * g⁻¹ := by rfl

/-- The *inverse action* $\theta^*(g, x) = s(\theta(g, s(x)))$ associated with an action map
$\theta : G \to X \to X$ and a map $s : X \to X$. -/
def invAction {G X : Type*} (s : X → X) (θ : G → X → X) (g : G) (x : X) : X := s (θ g (s x))
theorem invAction_def {G X : Type*} (s : X → X) (θ : G → X → X) :
    invAction s θ = fun g x ↦ s (θ g (s x)) := by rfl
@[simp, grind =] theorem invAction_apply {G X : Type*} (s : X → X) (θ : G → X → X) (g : G)
    (x : X) : invAction s θ g x = s (θ g (s x)) := by rfl

/-- On a group $G$, the inverse action of `leftAction G` with respect to group inversion agrees
with `rightInvAction G`. -/
@[simp] theorem invAction_inv_leftAction (G : Type*) [Group G] :
    invAction (Inv.inv : G → G) (leftAction G) = rightInvAction G := by ext g h; simp

/-- A *semigroup involution* on a magma/semigroup $S$ is a self-inverse map $s : S \to S$ satisfying
the anti-multiplicative law $s(x y) = s(y) s(x)$ for all $x, y \in S$. -/
def IsSemigroupInvolution {S : Type*} [Mul S] (s : S → S) : Prop :=
  IsSelfInverse s ∧ ∀ x y : S, s (x * y) = s y * s x
theorem isSemigroupInvolution_def {S : Type*} [Mul S] (s : S → S) :
    IsSemigroupInvolution s = (IsSelfInverse s ∧ ∀ x y : S, s (x * y) = s y * s x) := by rfl
@[simp, grind =] theorem isSemigroupInvolution_iff {S : Type*} [Mul S] {s : S → S} :
    IsSemigroupInvolution s ↔ IsSelfInverse s ∧ ∀ x y : S, s (x * y) = s y * s x := by rfl

/-- Every semigroup involution is a self-inverse map. -/
theorem IsSemigroupInvolution.isSelfInverse {S : Type*} [Mul S] {s : S → S}
    (hs : IsSemigroupInvolution s) : IsSelfInverse s := by exact hs.1

/-- Anti-multiplicative identity $s(x y) = s(y) s(x)$ of a semigroup involution. -/
theorem IsSemigroupInvolution.map_mul {S : Type*} [Mul S] {s : S → S}
    (hs : IsSemigroupInvolution s) (x y : S) : s (x * y) = s y * s x := by exact hs.2 x y

/-- Group inversion $g \mapsto g^{-1}$ is a semigroup involution on any group $G$. -/
theorem isSemigroupInvolution_inv (G : Type*) [Group G] :
    IsSemigroupInvolution (Inv.inv : G → G) := by exact ⟨inv_involutive, mul_inv_rev⟩

/-- The `star` operation on any `[StarMul S]` is a semigroup involution. -/
theorem isSemigroupInvolution_star (S : Type*) [Mul S] [StarMul S] :
    IsSemigroupInvolution (star : S → S) := by exact ⟨star_involutive, star_mul⟩

end SelfInverseAndActions

/-! ### 2. Compactification predicates on `HausdorffCompactification G` -/

section CompactificationPredicates

/-- Any two families of continuous maps $C \to C$ agreeing on the dense image of `C.emb`
coincide. -/
theorem eq_extAction_of_continuous {G : Type u} [TopologicalSpace G]
    {C : HausdorffCompactification G} {α : G → G → G}
    {θ₁ θ₂ : G → C → C} (hθ₁ : ∀ g : G, Continuous (θ₁ g)) (hθ₂ : ∀ g : G, Continuous (θ₂ g))
    (hext₁ : ∀ g h : G, θ₁ g (C.emb h) = C.emb (α g h))
    (hext₂ : ∀ g h : G, θ₂ g (C.emb h) = C.emb (α g h)) : θ₁ = θ₂ := by
  funext g
  exact (hθ₁ g).ext_on C.denseRange_emb (hθ₂ g) fun _ ⟨h, hh⟩ ↦
    hh ▸ (hext₁ g h).trans (hext₂ g h).symm

variable {G : Type u} [Group G] [TopologicalSpace G]

/-- A bundled Hausdorff compactification `C` of $G$ is a *$G$-compactification* if the left
multiplication action $(g, h) \mapsto g h$ extends to a jointly continuous left $G$-action. -/
def IsGCompactification (C : HausdorffCompactification G) : Prop :=
  ∃ θ : G → C → C, Continuous (Function.uncurry θ) ∧ (∀ x : C, θ 1 x = x) ∧
    (∀ g h : G, ∀ x : C, θ (g * h) x = θ g (θ h x)) ∧ ∀ g h : G, θ g (C.emb h) = C.emb (g * h)
theorem isGCompactification_def (C : HausdorffCompactification G) :
    IsGCompactification C = (∃ θ : G → C → C, Continuous (Function.uncurry θ) ∧
      (∀ x : C, θ 1 x = x) ∧ (∀ g h : G, ∀ x : C, θ (g * h) x = θ g (θ h x)) ∧
      ∀ g h : G, θ g (C.emb h) = C.emb (g * h)) := by rfl
@[simp, grind =] theorem isGCompactification_iff {C : HausdorffCompactification G} :
    IsGCompactification C ↔ ∃ θ : G → C → C, Continuous (Function.uncurry θ) ∧
      (∀ x : C, θ 1 x = x) ∧ (∀ g h : G, ∀ x : C, θ (g * h) x = θ g (θ h x)) ∧
      ∀ g h : G, θ g (C.emb h) = C.emb (g * h) := by rfl

/-- Uniqueness of the continuous action extending left multiplication on `C`. -/
theorem eq_of_isGCompactification {C : HausdorffCompactification G} {θ₁ θ₂ : G → C → C}
    (hθ₁ : Continuous (Function.uncurry θ₁)) (hθ₂ : Continuous (Function.uncurry θ₂))
    (hext₁ : ∀ g h : G, θ₁ g (C.emb h) = C.emb (g * h))
    (hext₂ : ∀ g h : G, θ₂ g (C.emb h) = C.emb (g * h)) : θ₁ = θ₂ := by
  exact eq_extAction_of_continuous (fun _ ↦ hθ₁.comp (continuous_const.prodMk continuous_id))
    (fun _ ↦ hθ₂.comp (continuous_const.prodMk continuous_id)) hext₁ hext₂

/-- A jointly continuous map $\theta : G \times C \to C$ extending left multiplication on `C.emb`
automatically satisfies the left-action axioms and witnesses `IsGCompactification C`. -/
theorem IsGCompactification.of_continuous_ext {C : HausdorffCompactification G} {θ : G → C → C}
    (hcont : Continuous (Function.uncurry θ))
    (hext : ∀ g h : G, θ g (C.emb h) = C.emb (g * h)) : IsGCompactification C := by
  have hslice : ∀ g : G, Continuous (θ g) :=
    fun _ ↦ hcont.comp (continuous_const.prodMk continuous_id)
  refine ⟨θ, hcont, fun x ↦ ?_, fun g k x ↦ ?_, hext⟩
  · exact congrFun (Continuous.ext_on C.denseRange_emb (hslice 1) continuous_id
      fun _ ⟨h, hh⟩ ↦ hh ▸ (hext 1 h).trans (congrArg C.emb (one_mul h))) x
  · exact congrFun (Continuous.ext_on C.denseRange_emb (hslice (g * k)) ((hslice g).comp (hslice k))
      fun _ ⟨h, hh⟩ ↦ by rw [← hh, Function.comp_apply, hext, hext, hext, mul_assoc]) x

/-- Unique existence of the extended continuous left action on a $G$-compactification. -/
theorem IsGCompactification.existsUnique {C : HausdorffCompactification G}
    (hC : IsGCompactification C) :
    ∃! θ : G → C → C, Continuous (Function.uncurry θ) ∧ (∀ x : C, θ 1 x = x) ∧
      (∀ g h : G, ∀ x : C, θ (g * h) x = θ g (θ h x)) ∧
      ∀ g h : G, θ g (C.emb h) = C.emb (g * h) := by
  rcases hC with ⟨θ, hcont, hone, hmul, hext⟩
  exact ⟨θ, ⟨hcont, hone, hmul, hext⟩,
    fun θ' ⟨hcont', _, _, hext'⟩ ↦ eq_of_isGCompactification hcont' hcont hext' hext⟩

/-- The unique continuous left $G$-action $\tilde\alpha : G \to C \to C$ on `C`. -/
noncomputable def IsGCompactification.action {C : HausdorffCompactification G}
    (hC : IsGCompactification C) : G → C → C := hC.choose

/-- Joint continuity of `hC.action` on $G \times C$. -/
theorem IsGCompactification.continuous_uncurry_action {C : HausdorffCompactification G}
    (hC : IsGCompactification C) : Continuous (Function.uncurry hC.action) := by
  exact hC.choose_spec.1

/-- Continuity of `hC.action g : C → C` for each $g \in G$. -/
theorem IsGCompactification.continuous_action {C : HausdorffCompactification G}
    (hC : IsGCompactification C) (g : G) : Continuous (hC.action g) := by
  exact hC.continuous_uncurry_action.comp (continuous_const.prodMk continuous_id)

@[simp, grind =] theorem IsGCompactification.action_one {C : HausdorffCompactification G}
    (hC : IsGCompactification C) (x : C) : hC.action 1 x = x := by exact hC.choose_spec.2.1 x
@[simp, grind =] theorem IsGCompactification.action_mul {C : HausdorffCompactification G}
    (hC : IsGCompactification C) (g h : G) (x : C) :
    hC.action (g * h) x = hC.action g (hC.action h x) := by exact hC.choose_spec.2.2.1 g h x
@[simp, grind =] theorem IsGCompactification.action_emb {C : HausdorffCompactification G}
    (hC : IsGCompactification C) (g h : G) :
    hC.action g (C.emb h) = C.emb (g * h) := by exact hC.choose_spec.2.2.2 g h

/-- Any slicewise continuous family agreeing with left multiplication on `C.emb` equals
`hC.action`. -/
theorem IsGCompactification.eq_action_of_continuous {C : HausdorffCompactification G}
    (hC : IsGCompactification C) {θ : G → C → C} (hθ : ∀ g : G, Continuous (θ g))
    (hext : ∀ g h : G, θ g (C.emb h) = C.emb (g * h)) : θ = hC.action := by
  exact eq_extAction_of_continuous hθ hC.continuous_action hext hC.action_emb

/-- A bundled Hausdorff compactification `C` of $G$ is a *$G^{\leftrightarrow}$-compactification*
if both $(g, h) \mapsto g h$ and $(g, h) \mapsto h g^{-1}$ extend to jointly continuous left
$G$-actions on `C`. -/
def IsGBiCompactification (C : HausdorffCompactification G) : Prop :=
  IsGCompactification C ∧ ∃ θ' : G → C → C, Continuous (Function.uncurry θ') ∧
    (∀ x : C, θ' 1 x = x) ∧ (∀ g h : G, ∀ x : C, θ' (g * h) x = θ' g (θ' h x)) ∧
    ∀ g h : G, θ' g (C.emb h) = C.emb (h * g⁻¹)
theorem isGBiCompactification_def (C : HausdorffCompactification G) :
    IsGBiCompactification C = (IsGCompactification C ∧ ∃ θ' : G → C → C,
      Continuous (Function.uncurry θ') ∧ (∀ x : C, θ' 1 x = x) ∧
      (∀ g h : G, ∀ x : C, θ' (g * h) x = θ' g (θ' h x)) ∧
      ∀ g h : G, θ' g (C.emb h) = C.emb (h * g⁻¹)) := by rfl
@[simp, grind =] theorem isGBiCompactification_iff {C : HausdorffCompactification G} :
    IsGBiCompactification C ↔ IsGCompactification C ∧ ∃ θ' : G → C → C,
      Continuous (Function.uncurry θ') ∧ (∀ x : C, θ' 1 x = x) ∧
      (∀ g h : G, ∀ x : C, θ' (g * h) x = θ' g (θ' h x)) ∧
      ∀ g h : G, θ' g (C.emb h) = C.emb (h * g⁻¹) := by rfl

/-- Every $G^{\leftrightarrow}$-compactification is a $G$-compactification. -/
theorem IsGBiCompactification.isGCompactification {C : HausdorffCompactification G}
    (hC : IsGBiCompactification C) : IsGCompactification C := by exact hC.1

/-- Uniqueness of the continuous action extending $(g, h) \mapsto h g^{-1}$ on `C`. -/
theorem eq_of_isGBiCompactification {C : HausdorffCompactification G} {θ₁ θ₂ : G → C → C}
    (hθ₁ : Continuous (Function.uncurry θ₁)) (hθ₂ : Continuous (Function.uncurry θ₂))
    (hext₁ : ∀ g h : G, θ₁ g (C.emb h) = C.emb (h * g⁻¹))
    (hext₂ : ∀ g h : G, θ₂ g (C.emb h) = C.emb (h * g⁻¹)) : θ₁ = θ₂ := by
  exact eq_extAction_of_continuous (fun _ ↦ hθ₁.comp (continuous_const.prodMk continuous_id))
    (fun _ ↦ hθ₂.comp (continuous_const.prodMk continuous_id)) hext₁ hext₂

/-- A jointly continuous map $\theta' : G \times C \to C$ extending $(g, h) \mapsto h g^{-1}$ on a
$G$-compactification `C` automatically satisfies the left-action axioms and witnesses
`IsGBiCompactification C`. -/
theorem IsGBiCompactification.of_continuous_ext {C : HausdorffCompactification G}
    (hG : IsGCompactification C) {θ' : G → C → C} (hcont : Continuous (Function.uncurry θ'))
    (hext : ∀ g h : G, θ' g (C.emb h) = C.emb (h * g⁻¹)) : IsGBiCompactification C := by
  have hslice : ∀ g : G, Continuous (θ' g) :=
    fun _ ↦ hcont.comp (continuous_const.prodMk continuous_id)
  refine ⟨hG, θ', hcont, fun x ↦ ?_, fun g k x ↦ ?_, hext⟩
  · exact congrFun (Continuous.ext_on C.denseRange_emb (hslice 1) continuous_id
      fun _ ⟨h, hh⟩ ↦ hh ▸ (hext 1 h).trans (by simp)) x
  · exact congrFun (Continuous.ext_on C.denseRange_emb (hslice (g * k)) ((hslice g).comp (hslice k))
      fun _ ⟨h, hh⟩ ↦ by
        rw [← hh, Function.comp_apply, hext, hext, hext, mul_inv_rev, mul_assoc]) x

/-- Unique existence of the extended inverse action on a $G^{\leftrightarrow}$-compactification. -/
theorem IsGBiCompactification.existsUnique {C : HausdorffCompactification G}
    (hC : IsGBiCompactification C) :
    ∃! θ' : G → C → C, Continuous (Function.uncurry θ') ∧ (∀ x : C, θ' 1 x = x) ∧
      (∀ g h : G, ∀ x : C, θ' (g * h) x = θ' g (θ' h x)) ∧
      ∀ g h : G, θ' g (C.emb h) = C.emb (h * g⁻¹) := by
  rcases hC.2 with ⟨θ', hcont, hone, hmul, hext⟩
  exact ⟨θ', ⟨hcont, hone, hmul, hext⟩,
    fun θ'' ⟨hcont'', _, _, hext''⟩ ↦ eq_of_isGBiCompactification hcont'' hcont hext'' hext⟩

/-- The unique continuous action $\widetilde{\alpha^*} : G \to C \to C$ extending
$(g, h) \mapsto h g^{-1}$ on a $G^{\leftrightarrow}$-compactification. -/
noncomputable def IsGBiCompactification.biAction {C : HausdorffCompactification G}
    (hC : IsGBiCompactification C) : G → C → C := hC.2.choose

/-- Joint continuity of `hC.biAction` on $G \times C$. -/
theorem IsGBiCompactification.continuous_uncurry_biAction {C : HausdorffCompactification G}
    (hC : IsGBiCompactification C) : Continuous (Function.uncurry hC.biAction) := by
  exact hC.2.choose_spec.1

/-- Continuity of `hC.biAction g : C → C` for each $g \in G$. -/
theorem IsGBiCompactification.continuous_biAction {C : HausdorffCompactification G}
    (hC : IsGBiCompactification C) (g : G) : Continuous (hC.biAction g) := by
  exact hC.continuous_uncurry_biAction.comp (continuous_const.prodMk continuous_id)

@[simp, grind =] theorem IsGBiCompactification.biAction_one {C : HausdorffCompactification G}
    (hC : IsGBiCompactification C) (x : C) : hC.biAction 1 x = x := by exact hC.2.choose_spec.2.1 x
@[simp, grind =] theorem IsGBiCompactification.biAction_mul {C : HausdorffCompactification G}
    (hC : IsGBiCompactification C) (g h : G) (x : C) :
    hC.biAction (g * h) x = hC.biAction g (hC.biAction h x) := by
  exact hC.2.choose_spec.2.2.1 g h x
@[simp, grind =] theorem IsGBiCompactification.biAction_emb {C : HausdorffCompactification G}
    (hC : IsGBiCompactification C) (g h : G) :
    hC.biAction g (C.emb h) = C.emb (h * g⁻¹) := by exact hC.2.choose_spec.2.2.2 g h

/-- A bundled Hausdorff compactification `C` of $G$ is a *$G^*$-compactification* if it is a
$G$-compactification admitting a continuous self-inverse map $s : C \to C$ extending
$g \mapsto g^{-1}$. -/
def IsGStarCompactification (C : HausdorffCompactification G) : Prop :=
  IsGCompactification C ∧
    ∃ s : C → C, Continuous s ∧ IsSelfInverse s ∧ ∀ g : G, s (C.emb g) = C.emb g⁻¹
theorem isGStarCompactification_def (C : HausdorffCompactification G) :
    IsGStarCompactification C = (IsGCompactification C ∧
      ∃ s : C → C, Continuous s ∧ IsSelfInverse s ∧ ∀ g : G, s (C.emb g) = C.emb g⁻¹) := by rfl
@[simp, grind =] theorem isGStarCompactification_iff {C : HausdorffCompactification G} :
    IsGStarCompactification C ↔ IsGCompactification C ∧
      ∃ s : C → C, Continuous s ∧ IsSelfInverse s ∧ ∀ g : G, s (C.emb g) = C.emb g⁻¹ := by rfl

/-- Every $G^*$-compactification is a $G$-compactification. -/
theorem IsGStarCompactification.isGCompactification {C : HausdorffCompactification G}
    (hC : IsGStarCompactification C) : IsGCompactification C := by exact hC.1

/-- Uniqueness of a continuous map $s : C \to C$ extending group inversion on `C.emb`. -/
theorem eq_of_isGStarCompactification {C : HausdorffCompactification G} {s₁ s₂ : C → C}
    (hs₁ : Continuous s₁) (hs₂ : Continuous s₂)
    (hext₁ : ∀ g : G, s₁ (C.emb g) = C.emb g⁻¹) (hext₂ : ∀ g : G, s₂ (C.emb g) = C.emb g⁻¹) :
    s₁ = s₂ := by
  exact hs₁.ext_on C.denseRange_emb hs₂ fun _ ⟨g, hg⟩ ↦ hg ▸ (hext₁ g).trans (hext₂ g).symm

/-- Any continuous map $s : C \to C$ extending group inversion on `C.emb` is automatically
self-inverse and witnesses `IsGStarCompactification C` on any $G$-compactification `C`. -/
theorem IsGStarCompactification.of_continuous_ext {C : HausdorffCompactification G}
    (hG : IsGCompactification C) {s : C → C} (hs : Continuous s)
    (hext : ∀ g : G, s (C.emb g) = C.emb g⁻¹) : IsGStarCompactification C := by
  refine ⟨hG, s, hs, fun x ↦ ?_, hext⟩
  exact congrFun (Continuous.ext_on C.denseRange_emb (hs.comp hs) continuous_id
    fun _ ⟨g, hg⟩ ↦ by rw [← hg, Function.comp_apply, hext, hext, inv_inv, id_eq]) x

/-- Unique existence of the continuous self-inverse map on a $G^*$-compactification. -/
theorem IsGStarCompactification.existsUnique {C : HausdorffCompactification G}
    (hC : IsGStarCompactification C) :
    ∃! s : C → C, Continuous s ∧ IsSelfInverse s ∧ ∀ g : G, s (C.emb g) = C.emb g⁻¹ := by
  rcases hC.2 with ⟨s, hs, hinv, hext⟩
  exact ⟨s, ⟨hs, hinv, hext⟩,
    fun s' ⟨hs', _, hext'⟩ ↦ eq_of_isGStarCompactification hs' hs hext' hext⟩

/-- The unique continuous self-inverse map $s : C \to C$ extending inversion on a
$G^*$-compactification. -/
noncomputable def IsGStarCompactification.selfInverse {C : HausdorffCompactification G}
    (hC : IsGStarCompactification C) : C → C := hC.2.choose

/-- Continuity of `hC.selfInverse`. -/
theorem IsGStarCompactification.continuous_selfInverse {C : HausdorffCompactification G}
    (hC : IsGStarCompactification C) : Continuous hC.selfInverse := by exact hC.2.choose_spec.1

/-- `hC.selfInverse` is a self-inverse map. -/
theorem IsGStarCompactification.isSelfInverse_selfInverse {C : HausdorffCompactification G}
    (hC : IsGStarCompactification C) : IsSelfInverse hC.selfInverse := by
  exact hC.2.choose_spec.2.1

@[simp, grind =] theorem IsGStarCompactification.selfInverse_selfInverse
    {C : HausdorffCompactification G} (hC : IsGStarCompactification C) (x : C) :
    hC.selfInverse (hC.selfInverse x) = x := by exact hC.isSelfInverse_selfInverse.apply_apply x
@[simp, grind =] theorem IsGStarCompactification.selfInverse_emb
    {C : HausdorffCompactification G} (hC : IsGStarCompactification C) (g : G) :
    hC.selfInverse (C.emb g) = C.emb g⁻¹ := by exact hC.2.choose_spec.2.2 g

/-- A *left topological semigroup compactification* (*lts-compactification*) of $G$ is a
$G$-compactification `C` admitting a semigroup structure in which left translations $x \mapsto y x$
are continuous and `C.emb` is a multiplicative homomorphism. -/
def IsLTSCompactification (C : HausdorffCompactification G) : Prop :=
  IsGCompactification C ∧ ∃ m : Semigroup C,
    (∀ y : C, Continuous fun x : C ↦ @HMul.hMul C C C (@instHMul C m.toMul) y x) ∧
    ∀ g h : G, @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) (C.emb h) = C.emb (g * h)
theorem isLTSCompactification_def (C : HausdorffCompactification G) :
    IsLTSCompactification C = (IsGCompactification C ∧ ∃ m : Semigroup C,
      (∀ y : C, Continuous fun x : C ↦ @HMul.hMul C C C (@instHMul C m.toMul) y x) ∧
      ∀ g h : G,
        @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) (C.emb h) = C.emb (g * h)) := by rfl
@[simp, grind =] theorem isLTSCompactification_iff {C : HausdorffCompactification G} :
    IsLTSCompactification C ↔ IsGCompactification C ∧ ∃ m : Semigroup C,
      (∀ y : C, Continuous fun x : C ↦ @HMul.hMul C C C (@instHMul C m.toMul) y x) ∧
      ∀ g h : G,
        @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) (C.emb h) = C.emb (g * h) := by rfl

/-- Every lts-compactification is a $G$-compactification. -/
theorem IsLTSCompactification.isGCompactification {C : HausdorffCompactification G}
    (hC : IsLTSCompactification C) : IsGCompactification C := by exact hC.1

/-- An *Ellis compactification* of $G$ is a $G$-compactification `C` admitting a right topological
monoid structure whose multiplication restricts on $G \times C$ to the extended left action. -/
def IsEllisCompactification (C : HausdorffCompactification G) : Prop :=
  IsGCompactification C ∧ ∃ (m : Monoid C) (θ : G → C → C),
    Continuous (Function.uncurry θ) ∧ (∀ x : C, θ 1 x = x) ∧
    (∀ g h : G, ∀ x : C, θ (g * h) x = θ g (θ h x)) ∧
    (∀ g h : G, θ g (C.emb h) = C.emb (g * h)) ∧
    (∀ y : C, Continuous fun x : C ↦ @HMul.hMul C C C (@instHMul C m.toMul) x y) ∧
    ∀ (g : G) (x : C), @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) x = θ g x
theorem isEllisCompactification_def (C : HausdorffCompactification G) :
    IsEllisCompactification C = (IsGCompactification C ∧ ∃ (m : Monoid C) (θ : G → C → C),
      Continuous (Function.uncurry θ) ∧ (∀ x : C, θ 1 x = x) ∧
      (∀ g h : G, ∀ x : C, θ (g * h) x = θ g (θ h x)) ∧
      (∀ g h : G, θ g (C.emb h) = C.emb (g * h)) ∧
      (∀ y : C, Continuous fun x : C ↦ @HMul.hMul C C C (@instHMul C m.toMul) x y) ∧
      ∀ (g : G) (x : C), @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) x = θ g x) := by rfl
@[simp, grind =] theorem isEllisCompactification_iff {C : HausdorffCompactification G} :
    IsEllisCompactification C ↔ IsGCompactification C ∧ ∃ (m : Monoid C) (θ : G → C → C),
      Continuous (Function.uncurry θ) ∧ (∀ x : C, θ 1 x = x) ∧
      (∀ g h : G, ∀ x : C, θ (g * h) x = θ g (θ h x)) ∧
      (∀ g h : G, θ g (C.emb h) = C.emb (g * h)) ∧
      (∀ y : C, Continuous fun x : C ↦ @HMul.hMul C C C (@instHMul C m.toMul) x y) ∧
      ∀ (g : G) (x : C), @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) x = θ g x := by rfl

/-- Every Ellis compactification is a $G$-compactification. -/
theorem IsEllisCompactification.isGCompactification {C : HausdorffCompactification G}
    (hC : IsEllisCompactification C) : IsGCompactification C := by exact hC.1

/-- Uniqueness of multiplication and unit in an Ellis compactification monoid structure on `C`. -/
theorem eq_monoid_of_isEllisCompactification {C : HausdorffCompactification G}
    {m₁ m₂ : Monoid C} {θ₁ θ₂ : G → C → C}
    (hθ₁ : Continuous (Function.uncurry θ₁)) (hθ₂ : Continuous (Function.uncurry θ₂))
    (hext₁ : ∀ g h : G, θ₁ g (C.emb h) = C.emb (g * h))
    (hext₂ : ∀ g h : G, θ₂ g (C.emb h) = C.emb (g * h))
    (hright₁ : ∀ y : C, Continuous fun x : C ↦ @HMul.hMul C C C (@instHMul C m₁.toMul) x y)
    (hright₂ : ∀ y : C, Continuous fun x : C ↦ @HMul.hMul C C C (@instHMul C m₂.toMul) x y)
    (hmul₁ : ∀ (g : G) (x : C), @HMul.hMul C C C (@instHMul C m₁.toMul) (C.emb g) x = θ₁ g x)
    (hmul₂ : ∀ (g : G) (x : C), @HMul.hMul C C C (@instHMul C m₂.toMul) (C.emb g) x = θ₂ g x) :
    m₁.mul = m₂.mul ∧ m₁.one = m₂.one := by
  have hθ : θ₁ = θ₂ := eq_of_isGCompactification hθ₁ hθ₂ hext₁ hext₂
  have hmul : m₁.mul = m₂.mul := by
    funext x y
    exact congrFun (Continuous.ext_on C.denseRange_emb (hright₁ y) (hright₂ y)
      fun _ ⟨g, hg⟩ ↦ hg ▸ (hmul₁ g y).trans (hθ ▸ (hmul₂ g y).symm)) x
  exact ⟨hmul, (m₂.mul_one m₁.one).symm.trans
    ((congrFun (congrFun hmul m₁.one) m₂.one).symm.trans (m₁.one_mul m₂.one))⟩

/-- A *semitopological monoid compactification* (*sm-compactification*) of $G$ is a
$G$-compactification `C` admitting a monoid structure with separately continuous multiplication
such that `C.emb` is a multiplicative homomorphism. -/
def IsSMCompactification (C : HausdorffCompactification G) : Prop :=
  IsGCompactification C ∧ ∃ m : Monoid C, @SeparatelyContinuousMul C _ m.toMul ∧
    ∀ g h : G, @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) (C.emb h) = C.emb (g * h)
theorem isSMCompactification_def (C : HausdorffCompactification G) :
    IsSMCompactification C = (IsGCompactification C ∧ ∃ m : Monoid C,
      @SeparatelyContinuousMul C _ m.toMul ∧
      ∀ g h : G,
        @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) (C.emb h) = C.emb (g * h)) := by rfl
@[simp, grind =] theorem isSMCompactification_iff {C : HausdorffCompactification G} :
    IsSMCompactification C ↔ IsGCompactification C ∧ ∃ m : Monoid C,
      @SeparatelyContinuousMul C _ m.toMul ∧
      ∀ g h : G,
        @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) (C.emb h) = C.emb (g * h) := by rfl

/-- Every sm-compactification is a $G$-compactification. -/
theorem IsSMCompactification.isGCompactification {C : HausdorffCompactification G}
    (hC : IsSMCompactification C) : IsGCompactification C := by exact hC.1

/-- Uniqueness of multiplication and unit in an sm-compactification monoid structure on `C`. -/
theorem eq_monoid_of_isSMCompactification {C : HausdorffCompactification G}
    {m₁ m₂ : Monoid C} (hs₁ : @SeparatelyContinuousMul C _ m₁.toMul)
    (hs₂ : @SeparatelyContinuousMul C _ m₂.toMul)
    (hext₁ : ∀ g h : G, @HMul.hMul C C C (@instHMul C m₁.toMul) (C.emb g) (C.emb h) = C.emb (g * h))
    (hext₂ : ∀ g h : G,
      @HMul.hMul C C C (@instHMul C m₂.toMul) (C.emb g) (C.emb h) = C.emb (g * h)) :
    m₁.mul = m₂.mul ∧ m₁.one = m₂.one := by
  have hleft : ∀ (g : G) (y : C), m₁.mul (C.emb g) y = m₂.mul (C.emb g) y := fun g y ↦
    congrFun (Continuous.ext_on C.denseRange_emb
      (@continuous_const_mul C _ m₁.toMul hs₁ (C.emb g))
      (@continuous_const_mul C _ m₂.toMul hs₂ (C.emb g))
      fun _ ⟨h, hh⟩ ↦ hh ▸ (hext₁ g h).trans (hext₂ g h).symm) y
  have hmul : m₁.mul = m₂.mul := by
    funext x y
    exact congrFun (Continuous.ext_on C.denseRange_emb
      (@continuous_mul_const C _ m₁.toMul hs₁ y) (@continuous_mul_const C _ m₂.toMul hs₂ y)
      fun _ ⟨g, hg⟩ ↦ hg ▸ hleft g y) x
  exact ⟨hmul, (m₂.mul_one m₁.one).symm.trans
    ((congrFun (congrFun hmul m₁.one) m₂.one).symm.trans (m₁.one_mul m₂.one))⟩

/-- An *lts-compactification with self-inverse map* is an lts-compactification of $G$ equipped with
a continuous self-inverse map extending group inversion. -/
def IsLTSWithSelfInverse (C : HausdorffCompactification G) : Prop :=
  IsLTSCompactification C ∧
    ∃ s : C → C, Continuous s ∧ IsSelfInverse s ∧ ∀ g : G, s (C.emb g) = C.emb g⁻¹
theorem isLTSWithSelfInverse_def (C : HausdorffCompactification G) :
    IsLTSWithSelfInverse C = (IsLTSCompactification C ∧
      ∃ s : C → C, Continuous s ∧ IsSelfInverse s ∧ ∀ g : G, s (C.emb g) = C.emb g⁻¹) := by rfl
@[simp, grind =] theorem isLTSWithSelfInverse_iff {C : HausdorffCompactification G} :
    IsLTSWithSelfInverse C ↔ IsLTSCompactification C ∧
      ∃ s : C → C, Continuous s ∧ IsSelfInverse s ∧ ∀ g : G, s (C.emb g) = C.emb g⁻¹ := by rfl

/-- `IsLTSWithSelfInverse C` holds iff `C` is both an lts-compactification and a
$G^*$-compactification. -/
theorem isLTSWithSelfInverse_iff_isLTS_and_isGStar {C : HausdorffCompactification G} :
    IsLTSWithSelfInverse C ↔ IsLTSCompactification C ∧ IsGStarCompactification C := by
  exact ⟨fun ⟨hlts, hs⟩ ↦ ⟨hlts, hlts.isGCompactification, hs⟩, fun ⟨hlts, _, hs⟩ ↦ ⟨hlts, hs⟩⟩

/-- An *Ellis compactification with self-inverse map* is an Ellis compactification of $G$ equipped
with a continuous self-inverse map extending group inversion. -/
def IsEllisWithSelfInverse (C : HausdorffCompactification G) : Prop :=
  IsEllisCompactification C ∧
    ∃ s : C → C, Continuous s ∧ IsSelfInverse s ∧ ∀ g : G, s (C.emb g) = C.emb g⁻¹
theorem isEllisWithSelfInverse_def (C : HausdorffCompactification G) :
    IsEllisWithSelfInverse C = (IsEllisCompactification C ∧
      ∃ s : C → C, Continuous s ∧ IsSelfInverse s ∧ ∀ g : G, s (C.emb g) = C.emb g⁻¹) := by rfl
@[simp, grind =] theorem isEllisWithSelfInverse_iff {C : HausdorffCompactification G} :
    IsEllisWithSelfInverse C ↔ IsEllisCompactification C ∧
      ∃ s : C → C, Continuous s ∧ IsSelfInverse s ∧ ∀ g : G, s (C.emb g) = C.emb g⁻¹ := by rfl

/-- `IsEllisWithSelfInverse C` holds iff `C` is both an Ellis compactification and a
$G^*$-compactification. -/
theorem isEllisWithSelfInverse_iff_isEllis_and_isGStar {C : HausdorffCompactification G} :
    IsEllisWithSelfInverse C ↔ IsEllisCompactification C ∧ IsGStarCompactification C := by
  exact ⟨fun ⟨he, hs⟩ ↦ ⟨he, he.isGCompactification, hs⟩, fun ⟨he, _, hs⟩ ↦ ⟨he, hs⟩⟩

/-- A *semitopological monoid compactification with involution* (*sm$^*$-compactification*) of $G$
is a $G$-compactification `C` admitting a semitopological monoid structure and a continuous
semigroup involution $s : C \to C$ such that `C.emb` preserves both multiplication and inversion. -/
def IsSMStarCompactification (C : HausdorffCompactification G) : Prop :=
  IsGCompactification C ∧ ∃ (m : Monoid C) (s : C → C),
    @SeparatelyContinuousMul C _ m.toMul ∧
    (∀ g h : G, @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) (C.emb h) = C.emb (g * h)) ∧
    Continuous s ∧ @IsSemigroupInvolution C m.toMul s ∧ ∀ g : G, s (C.emb g) = C.emb g⁻¹
theorem isSMStarCompactification_def (C : HausdorffCompactification G) :
    IsSMStarCompactification C = (IsGCompactification C ∧ ∃ (m : Monoid C) (s : C → C),
      @SeparatelyContinuousMul C _ m.toMul ∧
      (∀ g h : G, @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) (C.emb h) = C.emb (g * h)) ∧
      Continuous s ∧ @IsSemigroupInvolution C m.toMul s ∧
      ∀ g : G, s (C.emb g) = C.emb g⁻¹) := by rfl
@[simp, grind =] theorem isSMStarCompactification_iff {C : HausdorffCompactification G} :
    IsSMStarCompactification C ↔ IsGCompactification C ∧ ∃ (m : Monoid C) (s : C → C),
      @SeparatelyContinuousMul C _ m.toMul ∧
      (∀ g h : G, @HMul.hMul C C C (@instHMul C m.toMul) (C.emb g) (C.emb h) = C.emb (g * h)) ∧
      Continuous s ∧ @IsSemigroupInvolution C m.toMul s ∧
      ∀ g : G, s (C.emb g) = C.emb g⁻¹ := by rfl

/-- Every sm$^*$-compactification is an sm-compactification. -/
theorem IsSMStarCompactification.isSMCompactification {C : HausdorffCompactification G}
    (hC : IsSMStarCompactification C) : IsSMCompactification C := by
  rcases hC with ⟨hG, m, _, hsep, hmul, _, _, _⟩; exact ⟨hG, m, hsep, hmul⟩

/-- Every sm$^*$-compactification is a $G^*$-compactification. -/
theorem IsSMStarCompactification.isGStarCompactification {C : HausdorffCompactification G}
    (hC : IsSMStarCompactification C) : IsGStarCompactification C := by
  rcases hC with ⟨hG, _, s, _, _, hs, hinv, hext⟩; exact ⟨hG, s, hs, hinv.1, hext⟩

/-- A *semitopological inverse monoid compactification* (*sim-compactification*) of $G$ is a
$G$-compactification `C` admitting an inverse monoid structure with separately continuous
multiplication and continuous inverse `star` such that `C.emb` preserves multiplication. -/
def IsSIMCompactification (C : HausdorffCompactification G) : Prop :=
  IsGCompactification C ∧ ∃ (inv : InverseSemigroup C) (one : One C),
    (∀ x : C, @HMul.hMul C C C (@instHMul C inv.toMul) one.1 x = x) ∧
    (∀ x : C, @HMul.hMul C C C (@instHMul C inv.toMul) x one.1 = x) ∧
    @SeparatelyContinuousMul C _ inv.toMul ∧ @ContinuousStar C _ inv.toStar ∧
    ∀ g h : G, @HMul.hMul C C C (@instHMul C inv.toMul) (C.emb g) (C.emb h) = C.emb (g * h)
theorem isSIMCompactification_def (C : HausdorffCompactification G) :
    IsSIMCompactification C = (IsGCompactification C ∧ ∃ (inv : InverseSemigroup C) (one : One C),
      (∀ x : C, @HMul.hMul C C C (@instHMul C inv.toMul) one.1 x = x) ∧
      (∀ x : C, @HMul.hMul C C C (@instHMul C inv.toMul) x one.1 = x) ∧
      @SeparatelyContinuousMul C _ inv.toMul ∧ @ContinuousStar C _ inv.toStar ∧
      ∀ g h : G,
        @HMul.hMul C C C (@instHMul C inv.toMul) (C.emb g) (C.emb h) = C.emb (g * h)) := by rfl
@[simp, grind =] theorem isSIMCompactification_iff {C : HausdorffCompactification G} :
    IsSIMCompactification C ↔ IsGCompactification C ∧ ∃ (inv : InverseSemigroup C) (one : One C),
      (∀ x : C, @HMul.hMul C C C (@instHMul C inv.toMul) one.1 x = x) ∧
      (∀ x : C, @HMul.hMul C C C (@instHMul C inv.toMul) x one.1 = x) ∧
      @SeparatelyContinuousMul C _ inv.toMul ∧ @ContinuousStar C _ inv.toStar ∧
      ∀ g h : G,
        @HMul.hMul C C C (@instHMul C inv.toMul) (C.emb g) (C.emb h) = C.emb (g * h) := by rfl

/-- Every sim-compactification is a $G$-compactification. -/
theorem IsSIMCompactification.isGCompactification {C : HausdorffCompactification G}
    (hC : IsSIMCompactification C) : IsGCompactification C := by exact hC.1

/-- In any inverse-semigroup structure on `C` for which `C.emb` preserves multiplication, the
semigroup inverse `star (C.emb g)` coincides with `C.emb g⁻¹` for every $g \in G$. -/
theorem star_emb_eq_of_inverseSemigroup {C : HausdorffCompactification G}
    (inv : InverseSemigroup C)
    (hmul : ∀ g h : G, @HMul.hMul C C C (@instHMul C inv.toMul) (C.emb g) (C.emb h) = C.emb (g * h))
    (g : G) : @Star.star C inv.toStar (C.emb g) = C.emb g⁻¹ := by
  let _ : InverseSemigroup C := inv
  have h1 : C.emb g * C.emb g⁻¹ * C.emb g = C.emb g := by rw [hmul, hmul, mul_inv_cancel, one_mul]
  have h2 : C.emb g⁻¹ * C.emb g * C.emb g⁻¹ = C.emb g⁻¹ := by
    rw [hmul, hmul, inv_mul_cancel, one_mul]
  exact ((InverseSemigroup.isSemigroupInverse_iff_eq_star (C.emb g) (C.emb g⁻¹)).mp ⟨h1, h2⟩).symm

/-- Every sim-compactification is an sm$^*$-compactification. -/
theorem IsSIMCompactification.isSMStarCompactification {C : HausdorffCompactification G}
    (hC : IsSIMCompactification C) : IsSMStarCompactification C := by
  rcases hC with ⟨hG, inv, one, hone_mul, hmul_one, hsep, hstar, hmul⟩
  let m : Monoid C :=
    { toSemigroup := inv.toSemigroup, one := one.1, one_mul := hone_mul, mul_one := hmul_one }
  exact ⟨hG, m, @Star.star C inv.toStar, hsep, hmul, hstar.continuous_star,
    ⟨inv.star_involutive, inv.star_mul⟩, star_emb_eq_of_inverseSemigroup inv hmul⟩

end CompactificationPredicates

/-! ### 3. Invariance under `HausdorffCompactification.Equiv` and `CompactificationClass` lift -/

section EquivInvariance

private def transportAction {G X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (θ : G → X → X) (g : G) (y : Y) : Y :=
  e (θ g (e.symm y))

private theorem continuous_uncurry_transportAction {G X Y : Type*} [TopologicalSpace G]
    [TopologicalSpace X] [TopologicalSpace Y] (e : X ≃ₜ Y) {θ : G → X → X}
    (hθ : Continuous (Function.uncurry θ)) :
    Continuous (Function.uncurry (transportAction e θ)) :=
  e.continuous.comp (hθ.comp (continuous_fst.prodMk (e.continuous_symm.comp continuous_snd)))

private def transportSelfInverse {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (s : X → X) (y : Y) : Y :=
  e (s (e.symm y))

@[instance_reducible]
private def transportSemigroup {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (m : Semigroup X) : Semigroup Y where
  mul a b := e (@HMul.hMul X X X (@instHMul X m.toMul) (e.symm a) (e.symm b))
  mul_assoc a b c := by
    change e (m.mul (e.symm (e (m.mul (e.symm a) (e.symm b)))) (e.symm c)) =
      e (m.mul (e.symm a) (e.symm (e (m.mul (e.symm b) (e.symm c)))))
    rw [e.symm_apply_apply, e.symm_apply_apply]
    exact congrArg e (m.mul_assoc (e.symm a) (e.symm b) (e.symm c))

@[instance_reducible]
private def transportMonoid {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₜ Y) (m : Monoid X) : Monoid Y where
  toSemigroup := transportSemigroup e m.toSemigroup
  one := e m.one
  one_mul a := by
    change e (m.mul (e.symm (e m.one)) (e.symm a)) = a
    rw [e.symm_apply_apply]
    exact (congrArg e (m.one_mul (e.symm a))).trans (e.apply_symm_apply a)
  mul_one a := by
    change e (m.mul (e.symm a) (e.symm (e m.one))) = a
    rw [e.symm_apply_apply]
    exact (congrArg e (m.mul_one (e.symm a))).trans (e.apply_symm_apply a)

private theorem separatelyContinuousMul_transportSemigroup {X Y : Type*} [TopologicalSpace X]
    [TopologicalSpace Y] (e : X ≃ₜ Y) (m : Semigroup X)
    (hsep : @SeparatelyContinuousMul X _ m.toMul) :
    @SeparatelyContinuousMul Y _ (transportSemigroup e m).toMul := by
  let _ : Mul Y := (transportSemigroup e m).toMul
  exact
    { continuous_const_mul {a} :=
        e.continuous.comp
          ((@continuous_const_mul X _ m.toMul hsep (e.symm a)).comp e.continuous_symm)
      continuous_mul_const {b} :=
        e.continuous.comp
          ((@continuous_mul_const X _ m.toMul hsep (e.symm b)).comp e.continuous_symm) }

variable {G : Type u} [Group G] [TopologicalSpace G]

private theorem transportAction_eq_of_equiv {C₁ C₂ : HausdorffCompactification G}
    (e : C₁.Equiv C₂) {α : G → G → G} {θ : G → C₁ → C₁}
    (hone : ∀ x : C₁, θ 1 x = x) (hmul : ∀ g h : G, ∀ x : C₁, θ (g * h) x = θ g (θ h x))
    (hext : ∀ g h : G, θ g (C₁.emb h) = C₁.emb (α g h)) :
    (∀ y : C₂, transportAction e.toHomeomorph θ 1 y = y) ∧
      (∀ g h : G, ∀ y : C₂,
        transportAction e.toHomeomorph θ (g * h) y =
          transportAction e.toHomeomorph θ g (transportAction e.toHomeomorph θ h y)) ∧
      ∀ g h : G, transportAction e.toHomeomorph θ g (C₂.emb h) = C₂.emb (α g h) := by
  refine ⟨fun y ↦ ?_, fun g h y ↦ ?_, fun g h ↦ ?_⟩
  · dsimp only [transportAction]; rw [hone, e.toHomeomorph.apply_symm_apply]
  · dsimp only [transportAction]; rw [e.toHomeomorph.symm_apply_apply, hmul]
  · change e (θ g (e.symm (C₂.emb h))) = C₂.emb (α g h)
    rw [e.symm_apply_emb, hext, e.apply_emb]

private theorem transportSelfInverse_props {C₁ C₂ : HausdorffCompactification G}
    (e : C₁.Equiv C₂) {s : C₁ → C₁} (hc : Continuous s) (hs : IsSelfInverse s)
    (hext : ∀ g : G, s (C₁.emb g) = C₁.emb g⁻¹) :
    Continuous (transportSelfInverse e.toHomeomorph s) ∧
      IsSelfInverse (transportSelfInverse e.toHomeomorph s) ∧
      ∀ g : G, transportSelfInverse e.toHomeomorph s (C₂.emb g) = C₂.emb g⁻¹ := by
  refine ⟨e.toHomeomorph.continuous.comp (hc.comp e.toHomeomorph.continuous_symm),
    fun y ↦ ?_, fun g ↦ ?_⟩
  · dsimp only [transportSelfInverse]
    rw [e.toHomeomorph.symm_apply_apply, hs.apply_apply, e.toHomeomorph.apply_symm_apply]
  · change e (s (e.symm (C₂.emb g))) = C₂.emb g⁻¹
    rw [e.symm_apply_emb, hext, e.apply_emb]

/-- Transport `IsGCompactification` along an equivalence of Hausdorff compactifications. -/
theorem IsGCompactification.of_equiv {C₁ C₂ : HausdorffCompactification G} (e : C₁.Equiv C₂)
    (h : IsGCompactification C₁) : IsGCompactification C₂ := by
  rcases h with ⟨θ, hcont, hone, hmul, hext⟩
  obtain ⟨hone', hmul', hext'⟩ := transportAction_eq_of_equiv e hone hmul hext
  exact ⟨transportAction e.toHomeomorph θ,
    continuous_uncurry_transportAction e.toHomeomorph hcont, hone', hmul', hext'⟩

/-- `IsGCompactification` is invariant under `HausdorffCompactification.Equiv`. -/
theorem isGCompactification_equiv_iff {C₁ C₂ : HausdorffCompactification G} (e : C₁.Equiv C₂) :
    IsGCompactification C₁ ↔ IsGCompactification C₂ := by
  exact ⟨IsGCompactification.of_equiv e, IsGCompactification.of_equiv e.symm⟩

/-- Transport `IsGBiCompactification` along an equivalence of Hausdorff compactifications. -/
theorem IsGBiCompactification.of_equiv {C₁ C₂ : HausdorffCompactification G} (e : C₁.Equiv C₂)
    (h : IsGBiCompactification C₁) : IsGBiCompactification C₂ := by
  rcases h with ⟨hG, θ', hcont, hone, hmul, hext⟩
  obtain ⟨hone', hmul', hext'⟩ := transportAction_eq_of_equiv e hone hmul hext
  exact ⟨hG.of_equiv e, transportAction e.toHomeomorph θ',
    continuous_uncurry_transportAction e.toHomeomorph hcont, hone', hmul', hext'⟩

/-- `IsGBiCompactification` is invariant under `HausdorffCompactification.Equiv`. -/
theorem isGBiCompactification_equiv_iff {C₁ C₂ : HausdorffCompactification G} (e : C₁.Equiv C₂) :
    IsGBiCompactification C₁ ↔ IsGBiCompactification C₂ := by
  exact ⟨IsGBiCompactification.of_equiv e, IsGBiCompactification.of_equiv e.symm⟩

/-- Transport `IsGStarCompactification` along an equivalence of Hausdorff compactifications. -/
theorem IsGStarCompactification.of_equiv {C₁ C₂ : HausdorffCompactification G} (e : C₁.Equiv C₂)
    (h : IsGStarCompactification C₁) : IsGStarCompactification C₂ := by
  rcases h with ⟨hG, s, hc, hs, hext⟩
  exact ⟨hG.of_equiv e, transportSelfInverse e.toHomeomorph s,
    transportSelfInverse_props e hc hs hext⟩

/-- `IsGStarCompactification` is invariant under `HausdorffCompactification.Equiv`. -/
theorem isGStarCompactification_equiv_iff {C₁ C₂ : HausdorffCompactification G} (e : C₁.Equiv C₂) :
    IsGStarCompactification C₁ ↔ IsGStarCompactification C₂ := by
  exact ⟨IsGStarCompactification.of_equiv e, IsGStarCompactification.of_equiv e.symm⟩

/-- Transport `IsLTSCompactification` along an equivalence of Hausdorff compactifications. -/
theorem IsLTSCompactification.of_equiv {C₁ C₂ : HausdorffCompactification G} (e : C₁.Equiv C₂)
    (h : IsLTSCompactification C₁) : IsLTSCompactification C₂ := by
  rcases h with ⟨hG, m, hleft, hmul⟩
  refine ⟨hG.of_equiv e, transportSemigroup e.toHomeomorph m,
    fun y ↦ e.toHomeomorph.continuous.comp
      ((hleft (e.toHomeomorph.symm y)).comp e.toHomeomorph.continuous_symm), fun g k ↦ ?_⟩
  change e (m.mul (e.symm (C₂.emb g)) (e.symm (C₂.emb k))) = C₂.emb (g * k)
  rw [e.symm_apply_emb, e.symm_apply_emb]
  exact (congrArg e (hmul g k)).trans (e.apply_emb (g * k))

/-- `IsLTSCompactification` is invariant under `HausdorffCompactification.Equiv`. -/
theorem isLTSCompactification_equiv_iff {C₁ C₂ : HausdorffCompactification G} (e : C₁.Equiv C₂) :
    IsLTSCompactification C₁ ↔ IsLTSCompactification C₂ := by
  exact ⟨IsLTSCompactification.of_equiv e, IsLTSCompactification.of_equiv e.symm⟩

/-- Transport `IsEllisCompactification` along an equivalence of Hausdorff compactifications. -/
theorem IsEllisCompactification.of_equiv {C₁ C₂ : HausdorffCompactification G} (e : C₁.Equiv C₂)
    (h : IsEllisCompactification C₁) : IsEllisCompactification C₂ := by
  rcases h with ⟨hG, m, θ, hcont, hone, hact_mul, hext, hright, hmul_act⟩
  obtain ⟨hone', hact_mul', hext'⟩ := transportAction_eq_of_equiv e hone hact_mul hext
  refine ⟨hG.of_equiv e, transportMonoid e.toHomeomorph m, transportAction e.toHomeomorph θ,
    continuous_uncurry_transportAction e.toHomeomorph hcont, hone', hact_mul', hext',
    fun y ↦ e.toHomeomorph.continuous.comp
      ((hright (e.toHomeomorph.symm y)).comp e.toHomeomorph.continuous_symm), fun g y ↦ ?_⟩
  change e (m.mul (e.symm (C₂.emb g)) (e.symm y)) = e (θ g (e.symm y))
  rw [e.symm_apply_emb]
  exact congrArg e (hmul_act g (e.symm y))

/-- `IsEllisCompactification` is invariant under `HausdorffCompactification.Equiv`. -/
theorem isEllisCompactification_equiv_iff {C₁ C₂ : HausdorffCompactification G} (e : C₁.Equiv C₂) :
    IsEllisCompactification C₁ ↔ IsEllisCompactification C₂ := by
  exact ⟨IsEllisCompactification.of_equiv e, IsEllisCompactification.of_equiv e.symm⟩

/-- Transport `IsSMCompactification` along an equivalence of Hausdorff compactifications. -/
theorem IsSMCompactification.of_equiv {C₁ C₂ : HausdorffCompactification G} (e : C₁.Equiv C₂)
    (h : IsSMCompactification C₁) : IsSMCompactification C₂ := by
  rcases h with ⟨hG, m, hsep, hmul⟩
  refine ⟨hG.of_equiv e, transportMonoid e.toHomeomorph m,
    separatelyContinuousMul_transportSemigroup e.toHomeomorph m.toSemigroup hsep, fun g k ↦ ?_⟩
  change e (m.mul (e.symm (C₂.emb g)) (e.symm (C₂.emb k))) = C₂.emb (g * k)
  rw [e.symm_apply_emb, e.symm_apply_emb]
  exact (congrArg e (hmul g k)).trans (e.apply_emb (g * k))

/-- `IsSMCompactification` is invariant under `HausdorffCompactification.Equiv`. -/
theorem isSMCompactification_equiv_iff {C₁ C₂ : HausdorffCompactification G} (e : C₁.Equiv C₂) :
    IsSMCompactification C₁ ↔ IsSMCompactification C₂ := by
  exact ⟨IsSMCompactification.of_equiv e, IsSMCompactification.of_equiv e.symm⟩

/-- Transport `IsLTSWithSelfInverse` along an equivalence of Hausdorff compactifications. -/
theorem IsLTSWithSelfInverse.of_equiv {C₁ C₂ : HausdorffCompactification G} (e : C₁.Equiv C₂)
    (h : IsLTSWithSelfInverse C₁) : IsLTSWithSelfInverse C₂ := by
  rw [isLTSWithSelfInverse_iff_isLTS_and_isGStar] at h ⊢; exact ⟨h.1.of_equiv e, h.2.of_equiv e⟩

/-- `IsLTSWithSelfInverse` is invariant under `HausdorffCompactification.Equiv`. -/
theorem isLTSWithSelfInverse_equiv_iff {C₁ C₂ : HausdorffCompactification G} (e : C₁.Equiv C₂) :
    IsLTSWithSelfInverse C₁ ↔ IsLTSWithSelfInverse C₂ := by
  exact ⟨IsLTSWithSelfInverse.of_equiv e, IsLTSWithSelfInverse.of_equiv e.symm⟩

/-- Transport `IsEllisWithSelfInverse` along an equivalence of Hausdorff compactifications. -/
theorem IsEllisWithSelfInverse.of_equiv {C₁ C₂ : HausdorffCompactification G} (e : C₁.Equiv C₂)
    (h : IsEllisWithSelfInverse C₁) : IsEllisWithSelfInverse C₂ := by
  rw [isEllisWithSelfInverse_iff_isEllis_and_isGStar] at h ⊢; exact ⟨h.1.of_equiv e, h.2.of_equiv e⟩

/-- `IsEllisWithSelfInverse` is invariant under `HausdorffCompactification.Equiv`. -/
theorem isEllisWithSelfInverse_equiv_iff {C₁ C₂ : HausdorffCompactification G} (e : C₁.Equiv C₂) :
    IsEllisWithSelfInverse C₁ ↔ IsEllisWithSelfInverse C₂ := by
  exact ⟨IsEllisWithSelfInverse.of_equiv e, IsEllisWithSelfInverse.of_equiv e.symm⟩

/-- Transport `IsSMStarCompactification` along an equivalence of Hausdorff compactifications. -/
theorem IsSMStarCompactification.of_equiv {C₁ C₂ : HausdorffCompactification G} (e : C₁.Equiv C₂)
    (h : IsSMStarCompactification C₁) : IsSMStarCompactification C₂ := by
  rcases h with ⟨hG, m, s, hsep, hmul, hc, hs, hext⟩
  obtain ⟨hc', hs_inv', hext'⟩ := transportSelfInverse_props e hc hs.isSelfInverse hext
  refine ⟨hG.of_equiv e, transportMonoid e.toHomeomorph m, transportSelfInverse e.toHomeomorph s,
    separatelyContinuousMul_transportSemigroup e.toHomeomorph m.toSemigroup hsep,
    fun g k ↦ ?_, hc', ?_, hext'⟩
  · change e (m.mul (e.symm (C₂.emb g)) (e.symm (C₂.emb k))) = C₂.emb (g * k)
    rw [e.symm_apply_emb, e.symm_apply_emb]
    exact (congrArg e (hmul g k)).trans (e.apply_emb (g * k))
  · let _ : Mul C₂ := (transportMonoid e.toHomeomorph m).toMul
    refine isSemigroupInvolution_iff.mpr ⟨hs_inv', fun a b ↦ ?_⟩
    change e (s (e.symm (e (m.mul (e.symm a) (e.symm b))))) =
      e (m.mul (e.symm (e (s (e.symm b)))) (e.symm (e (s (e.symm a)))))
    simp only [e.symm_apply_apply]; exact congrArg e (hs.map_mul (e.symm a) (e.symm b))

/-- `IsSMStarCompactification` is invariant under `HausdorffCompactification.Equiv`. -/
theorem isSMStarCompactification_equiv_iff {C₁ C₂ : HausdorffCompactification G}
    (e : C₁.Equiv C₂) : IsSMStarCompactification C₁ ↔ IsSMStarCompactification C₂ := by
  exact ⟨IsSMStarCompactification.of_equiv e, IsSMStarCompactification.of_equiv e.symm⟩

/-- Transport `IsSIMCompactification` along an equivalence of Hausdorff compactifications. -/
theorem IsSIMCompactification.of_equiv {C₁ C₂ : HausdorffCompactification G} (e : C₁.Equiv C₂)
    (h : IsSIMCompactification C₁) : IsSIMCompactification C₂ := by
  rcases h with ⟨hG, inv, one, hone_mul, hmul_one, hsep, hstar, hmul⟩
  let inv₂ : InverseSemigroup C₂ :=
    { toSemigroup := transportSemigroup e.toHomeomorph inv.toSemigroup
      star := transportSelfInverse e.toHomeomorph (@Star.star C₁ inv.toStar)
      star_involutive := fun a ↦ by
        dsimp only [transportSelfInverse]
        rw [e.toHomeomorph.symm_apply_apply, inv.star_involutive, e.toHomeomorph.apply_symm_apply]
      star_mul := fun a b ↦ by
        change e (@Star.star C₁ inv.toStar (e.symm (e (inv.mul (e.symm a) (e.symm b))))) =
          e (inv.mul (e.symm (e (@Star.star C₁ inv.toStar (e.symm b))))
            (e.symm (e (@Star.star C₁ inv.toStar (e.symm a)))))
        simp only [e.symm_apply_apply]; exact congrArg e (inv.star_mul (e.symm a) (e.symm b))
      mul_star_mul_self := fun a ↦ by
        change e (inv.mul (e.symm (e (inv.mul (e.symm a)
          (e.symm (e (@Star.star C₁ inv.toStar (e.symm a))))))) (e.symm a)) = a
        simp only [e.symm_apply_apply]
        exact (congrArg e (inv.mul_star_mul_self (e.symm a))).trans (e.apply_symm_apply a)
      comm_of_idempotent := fun {a b} ha hb ↦ by
        have ha' : inv.mul (e.symm a) (e.symm a) = e.symm a := by
          have h := congrArg e.symm ha
          change e.symm (e (inv.mul (e.symm a) (e.symm a))) = e.symm a at h
          rwa [e.symm_apply_apply] at h
        have hb' : inv.mul (e.symm b) (e.symm b) = e.symm b := by
          have h := congrArg e.symm hb
          change e.symm (e (inv.mul (e.symm b) (e.symm b))) = e.symm b at h
          rwa [e.symm_apply_apply] at h
        exact congrArg e (inv.comm_of_idempotent ha' hb') }
  let _ : Star C₂ := inv₂.toStar
  refine ⟨hG.of_equiv e, inv₂, ⟨e one.1⟩, fun a ↦ ?_, fun a ↦ ?_,
    separatelyContinuousMul_transportSemigroup e.toHomeomorph inv.toSemigroup hsep,
    ⟨e.toHomeomorph.continuous.comp (hstar.continuous_star.comp e.toHomeomorph.continuous_symm)⟩,
    fun g k ↦ ?_⟩
  · change e (inv.mul (e.symm (e one.1)) (e.symm a)) = a
    simp only [e.symm_apply_apply]
    exact (congrArg e (hone_mul (e.symm a))).trans (e.apply_symm_apply a)
  · change e (inv.mul (e.symm a) (e.symm (e one.1))) = a
    simp only [e.symm_apply_apply]
    exact (congrArg e (hmul_one (e.symm a))).trans (e.apply_symm_apply a)
  · change e (inv.mul (e.symm (C₂.emb g)) (e.symm (C₂.emb k))) = C₂.emb (g * k)
    rw [e.symm_apply_emb, e.symm_apply_emb]
    exact (congrArg e (hmul g k)).trans (e.apply_emb (g * k))

/-- `IsSIMCompactification` is invariant under `HausdorffCompactification.Equiv`. -/
theorem isSIMCompactification_equiv_iff {C₁ C₂ : HausdorffCompactification G} (e : C₁.Equiv C₂) :
    IsSIMCompactification C₁ ↔ IsSIMCompactification C₂ := by
  exact ⟨IsSIMCompactification.of_equiv e, IsSIMCompactification.of_equiv e.symm⟩

/-- Equivalence-class predicate for $G$-compactifications on `CompactificationClass G`. -/
def IsGCompactificationClass (c : CompactificationClass G) : Prop := IsGCompactification c.out
theorem isGCompactificationClass_def (c : CompactificationClass G) :
    IsGCompactificationClass c = IsGCompactification c.out := by rfl
@[simp, grind =] theorem isGCompactificationClass_mk {C : HausdorffCompactification G} :
    IsGCompactificationClass (.mk C) ↔ IsGCompactification C := by
  exact isGCompactification_equiv_iff (CompactificationClass.nonempty_equiv_out C).some

/-- Equivalence-class predicate for $G^{\leftrightarrow}$-compactifications on
`CompactificationClass G`. -/
def IsGBiCompactificationClass (c : CompactificationClass G) : Prop := IsGBiCompactification c.out
theorem isGBiCompactificationClass_def (c : CompactificationClass G) :
    IsGBiCompactificationClass c = IsGBiCompactification c.out := by rfl
@[simp, grind =] theorem isGBiCompactificationClass_mk {C : HausdorffCompactification G} :
    IsGBiCompactificationClass (.mk C) ↔ IsGBiCompactification C := by
  exact isGBiCompactification_equiv_iff (CompactificationClass.nonempty_equiv_out C).some

/-- Equivalence-class predicate for $G^*$-compactifications on `CompactificationClass G`. -/
def IsGStarCompactificationClass (c : CompactificationClass G) : Prop :=
  IsGStarCompactification c.out
theorem isGStarCompactificationClass_def (c : CompactificationClass G) :
    IsGStarCompactificationClass c = IsGStarCompactification c.out := by rfl
@[simp, grind =] theorem isGStarCompactificationClass_mk {C : HausdorffCompactification G} :
    IsGStarCompactificationClass (.mk C) ↔ IsGStarCompactification C := by
  exact isGStarCompactification_equiv_iff (CompactificationClass.nonempty_equiv_out C).some

/-- Equivalence-class predicate for lts-compactifications on `CompactificationClass G`. -/
def IsLTSCompactificationClass (c : CompactificationClass G) : Prop := IsLTSCompactification c.out
theorem isLTSCompactificationClass_def (c : CompactificationClass G) :
    IsLTSCompactificationClass c = IsLTSCompactification c.out := by rfl
@[simp, grind =] theorem isLTSCompactificationClass_mk {C : HausdorffCompactification G} :
    IsLTSCompactificationClass (.mk C) ↔ IsLTSCompactification C := by
  exact isLTSCompactification_equiv_iff (CompactificationClass.nonempty_equiv_out C).some

/-- Equivalence-class predicate for Ellis compactifications on `CompactificationClass G`. -/
def IsEllisCompactificationClass (c : CompactificationClass G) : Prop :=
  IsEllisCompactification c.out
theorem isEllisCompactificationClass_def (c : CompactificationClass G) :
    IsEllisCompactificationClass c = IsEllisCompactification c.out := by rfl
@[simp, grind =] theorem isEllisCompactificationClass_mk {C : HausdorffCompactification G} :
    IsEllisCompactificationClass (.mk C) ↔ IsEllisCompactification C := by
  exact isEllisCompactification_equiv_iff (CompactificationClass.nonempty_equiv_out C).some

/-- Equivalence-class predicate for sm-compactifications on `CompactificationClass G`. -/
def IsSMCompactificationClass (c : CompactificationClass G) : Prop := IsSMCompactification c.out
theorem isSMCompactificationClass_def (c : CompactificationClass G) :
    IsSMCompactificationClass c = IsSMCompactification c.out := by rfl
@[simp, grind =] theorem isSMCompactificationClass_mk {C : HausdorffCompactification G} :
    IsSMCompactificationClass (.mk C) ↔ IsSMCompactification C := by
  exact isSMCompactification_equiv_iff (CompactificationClass.nonempty_equiv_out C).some

/-- Equivalence-class predicate for lts-compactifications with self-inverse map on
`CompactificationClass G`. -/
def IsLTSWithSelfInverseClass (c : CompactificationClass G) : Prop := IsLTSWithSelfInverse c.out
theorem isLTSWithSelfInverseClass_def (c : CompactificationClass G) :
    IsLTSWithSelfInverseClass c = IsLTSWithSelfInverse c.out := by rfl
@[simp, grind =] theorem isLTSWithSelfInverseClass_mk {C : HausdorffCompactification G} :
    IsLTSWithSelfInverseClass (.mk C) ↔ IsLTSWithSelfInverse C := by
  exact isLTSWithSelfInverse_equiv_iff (CompactificationClass.nonempty_equiv_out C).some

/-- Equivalence-class predicate for Ellis compactifications with self-inverse map on
`CompactificationClass G`. -/
def IsEllisWithSelfInverseClass (c : CompactificationClass G) : Prop := IsEllisWithSelfInverse c.out
theorem isEllisWithSelfInverseClass_def (c : CompactificationClass G) :
    IsEllisWithSelfInverseClass c = IsEllisWithSelfInverse c.out := by rfl
@[simp, grind =] theorem isEllisWithSelfInverseClass_mk {C : HausdorffCompactification G} :
    IsEllisWithSelfInverseClass (.mk C) ↔ IsEllisWithSelfInverse C := by
  exact isEllisWithSelfInverse_equiv_iff (CompactificationClass.nonempty_equiv_out C).some

/-- Equivalence-class predicate for sm$^*$-compactifications on `CompactificationClass G`. -/
def IsSMStarCompactificationClass (c : CompactificationClass G) : Prop :=
  IsSMStarCompactification c.out
theorem isSMStarCompactificationClass_def (c : CompactificationClass G) :
    IsSMStarCompactificationClass c = IsSMStarCompactification c.out := by rfl
@[simp, grind =] theorem isSMStarCompactificationClass_mk {C : HausdorffCompactification G} :
    IsSMStarCompactificationClass (.mk C) ↔ IsSMStarCompactification C := by
  exact isSMStarCompactification_equiv_iff (CompactificationClass.nonempty_equiv_out C).some

/-- Equivalence-class predicate for sim-compactifications on `CompactificationClass G`. -/
def IsSIMCompactificationClass (c : CompactificationClass G) : Prop := IsSIMCompactification c.out
theorem isSIMCompactificationClass_def (c : CompactificationClass G) :
    IsSIMCompactificationClass c = IsSIMCompactification c.out := by rfl
@[simp, grind =] theorem isSIMCompactificationClass_mk {C : HausdorffCompactification G} :
    IsSIMCompactificationClass (.mk C) ↔ IsSIMCompactification C := by
  exact isSIMCompactification_equiv_iff (CompactificationClass.nonempty_equiv_out C).some

end EquivInvariance

/-! ### 4. Posets of compactifications of a topological group -/

section Posets

/-- The poset $\mathbb{G}(G)$ of $G$-compactifications of $G$. -/
abbrev GCompactificationPoset (G : Type u) [Group G] [TopologicalSpace G] : Type (u + 1) :=
  { c : CompactificationClass G // IsGCompactificationClass c }

namespace GCompactificationPoset
variable {G : Type u} [Group G] [TopologicalSpace G]
/-- Construct an element of `GCompactificationPoset G` from a bundled representative `C`. -/
def mk (C : HausdorffCompactification G) (hC : IsGCompactification C) : GCompactificationPoset G :=
  ⟨.mk C, isGCompactificationClass_mk.mpr hC⟩
/-- Lift a qualifying class in `CompactificationClass G` to `GCompactificationPoset G`. -/
def ofClass (c : CompactificationClass G) (hc : IsGCompactificationClass c) :
    GCompactificationPoset G := ⟨c, hc⟩
/-- Chosen bundled representative of an element of `GCompactificationPoset G`. -/
noncomputable def out (x : GCompactificationPoset G) : HausdorffCompactification G :=
  (x : CompactificationClass G).out
/-- The chosen representative `x.out` is a $G$-compactification. -/
theorem isGCompactification_out (x : GCompactificationPoset G) : IsGCompactification x.out := by
  exact x.2
@[simp, grind =] theorem coe_mk (C : HausdorffCompactification G) (hC : IsGCompactification C) :
    ((mk C hC : GCompactificationPoset G) : CompactificationClass G) = .mk C := by rfl
@[simp, grind =] theorem coe_ofClass (c : CompactificationClass G)
    (hc : IsGCompactificationClass c) :
    ((ofClass c hc : GCompactificationPoset G) : CompactificationClass G) = c := by rfl
/-- Extensionality for `GCompactificationPoset G` via coercion to `CompactificationClass G`. -/
theorem ext {x y : GCompactificationPoset G}
    (h : (x : CompactificationClass G) = (y : CompactificationClass G)) : x = y := by
  exact Subtype.ext h
@[simp, grind =] theorem mk_out (x : GCompactificationPoset G) :
    mk x.out x.isGCompactification_out = x := by
  exact Subtype.ext (CompactificationClass.mk_out (x : CompactificationClass G))
/-- Order characterization on `GCompactificationPoset G` via `CompactificationClass G`. -/
theorem le_iff {x y : GCompactificationPoset G} :
    x ≤ y ↔ (x : CompactificationClass G) ≤ (y : CompactificationClass G) := by rfl
/-- Strict order characterization on `GCompactificationPoset G` via `CompactificationClass G`. -/
theorem lt_iff {x y : GCompactificationPoset G} :
    x < y ↔ (x : CompactificationClass G) < (y : CompactificationClass G) := by rfl
@[simp, grind =] theorem mk_le_mk_iff {C₁ C₂ : HausdorffCompactification G}
    {h₁ : IsGCompactification C₁} {h₂ : IsGCompactification C₂} :
    mk C₂ h₂ ≤ mk C₁ h₁ ↔ Nonempty (C₁.Hom C₂) := by rfl
@[simp, grind =] theorem mk_eq_mk_iff {C₁ C₂ : HausdorffCompactification G}
    {h₁ : IsGCompactification C₁} {h₂ : IsGCompactification C₂} :
    mk C₁ h₁ = mk C₂ h₂ ↔ Nonempty (C₁.Equiv C₂) := by
  exact Subtype.ext_iff.trans CompactificationClass.mk_eq_mk_iff
end GCompactificationPoset

/-- The poset $\mathbb{G}^{\leftrightarrow}(G)$ of $G^{\leftrightarrow}$-compactifications
of $G$. -/
abbrev GBiCompactificationPoset (G : Type u) [Group G] [TopologicalSpace G] : Type (u + 1) :=
  { c : CompactificationClass G // IsGBiCompactificationClass c }

namespace GBiCompactificationPoset
variable {G : Type u} [Group G] [TopologicalSpace G]
/-- Construct an element of `GBiCompactificationPoset G` from a bundled representative `C`. -/
def mk (C : HausdorffCompactification G) (hC : IsGBiCompactification C) :
    GBiCompactificationPoset G := ⟨.mk C, isGBiCompactificationClass_mk.mpr hC⟩
/-- Lift a qualifying class in `CompactificationClass G` to `GBiCompactificationPoset G`. -/
def ofClass (c : CompactificationClass G) (hc : IsGBiCompactificationClass c) :
    GBiCompactificationPoset G := ⟨c, hc⟩
/-- Chosen bundled representative of an element of `GBiCompactificationPoset G`. -/
noncomputable def out (x : GBiCompactificationPoset G) : HausdorffCompactification G :=
  (x : CompactificationClass G).out
/-- The chosen representative `x.out` is a $G^{\leftrightarrow}$-compactification. -/
theorem isGBiCompactification_out (x : GBiCompactificationPoset G) :
    IsGBiCompactification x.out := by exact x.2
@[simp, grind =] theorem coe_mk (C : HausdorffCompactification G) (hC : IsGBiCompactification C) :
    ((mk C hC : GBiCompactificationPoset G) : CompactificationClass G) = .mk C := by rfl
@[simp, grind =] theorem coe_ofClass (c : CompactificationClass G)
    (hc : IsGBiCompactificationClass c) :
    ((ofClass c hc : GBiCompactificationPoset G) : CompactificationClass G) = c := by rfl
/-- Extensionality for `GBiCompactificationPoset G` via coercion to `CompactificationClass G`. -/
theorem ext {x y : GBiCompactificationPoset G}
    (h : (x : CompactificationClass G) = (y : CompactificationClass G)) : x = y := by
  exact Subtype.ext h
@[simp, grind =] theorem mk_out (x : GBiCompactificationPoset G) :
    mk x.out x.isGBiCompactification_out = x := by
  exact Subtype.ext (CompactificationClass.mk_out (x : CompactificationClass G))
/-- Order characterization on `GBiCompactificationPoset G` via `CompactificationClass G`. -/
theorem le_iff {x y : GBiCompactificationPoset G} :
    x ≤ y ↔ (x : CompactificationClass G) ≤ (y : CompactificationClass G) := by rfl
/-- Strict order characterization on `GBiCompactificationPoset G` via `CompactificationClass G`. -/
theorem lt_iff {x y : GBiCompactificationPoset G} :
    x < y ↔ (x : CompactificationClass G) < (y : CompactificationClass G) := by rfl
@[simp, grind =] theorem mk_le_mk_iff {C₁ C₂ : HausdorffCompactification G}
    {h₁ : IsGBiCompactification C₁} {h₂ : IsGBiCompactification C₂} :
    mk C₂ h₂ ≤ mk C₁ h₁ ↔ Nonempty (C₁.Hom C₂) := by rfl
@[simp, grind =] theorem mk_eq_mk_iff {C₁ C₂ : HausdorffCompactification G}
    {h₁ : IsGBiCompactification C₁} {h₂ : IsGBiCompactification C₂} :
    mk C₁ h₁ = mk C₂ h₂ ↔ Nonempty (C₁.Equiv C₂) := by
  exact Subtype.ext_iff.trans CompactificationClass.mk_eq_mk_iff
end GBiCompactificationPoset

/-- The poset $\mathbb{G}^*(G)$ of $G^*$-compactifications of $G$. -/
abbrev GStarCompactificationPoset (G : Type u) [Group G] [TopologicalSpace G] : Type (u + 1) :=
  { c : CompactificationClass G // IsGStarCompactificationClass c }

namespace GStarCompactificationPoset
variable {G : Type u} [Group G] [TopologicalSpace G]
/-- Construct an element of `GStarCompactificationPoset G` from a bundled representative `C`. -/
def mk (C : HausdorffCompactification G) (hC : IsGStarCompactification C) :
    GStarCompactificationPoset G := ⟨.mk C, isGStarCompactificationClass_mk.mpr hC⟩
/-- Lift a qualifying class in `CompactificationClass G` to `GStarCompactificationPoset G`. -/
def ofClass (c : CompactificationClass G) (hc : IsGStarCompactificationClass c) :
    GStarCompactificationPoset G := ⟨c, hc⟩
/-- Chosen bundled representative of an element of `GStarCompactificationPoset G`. -/
noncomputable def out (x : GStarCompactificationPoset G) : HausdorffCompactification G :=
  (x : CompactificationClass G).out
/-- The chosen representative `x.out` is a $G^*$-compactification. -/
theorem isGStarCompactification_out (x : GStarCompactificationPoset G) :
    IsGStarCompactification x.out := by exact x.2
@[simp, grind =] theorem coe_mk (C : HausdorffCompactification G)
    (hC : IsGStarCompactification C) :
    ((mk C hC : GStarCompactificationPoset G) : CompactificationClass G) = .mk C := by rfl
@[simp, grind =] theorem coe_ofClass (c : CompactificationClass G)
    (hc : IsGStarCompactificationClass c) :
    ((ofClass c hc : GStarCompactificationPoset G) : CompactificationClass G) = c := by rfl
/-- Extensionality for `GStarCompactificationPoset G` via coercion to `CompactificationClass G`. -/
theorem ext {x y : GStarCompactificationPoset G}
    (h : (x : CompactificationClass G) = (y : CompactificationClass G)) : x = y := by
  exact Subtype.ext h
@[simp, grind =] theorem mk_out (x : GStarCompactificationPoset G) :
    mk x.out x.isGStarCompactification_out = x := by
  exact Subtype.ext (CompactificationClass.mk_out (x : CompactificationClass G))
/-- Order characterization on `GStarCompactificationPoset G` via `CompactificationClass G`. -/
theorem le_iff {x y : GStarCompactificationPoset G} :
    x ≤ y ↔ (x : CompactificationClass G) ≤ (y : CompactificationClass G) := by rfl
/-- Strict order characterization on `GStarCompactificationPoset G` via
`CompactificationClass G`. -/
theorem lt_iff {x y : GStarCompactificationPoset G} :
    x < y ↔ (x : CompactificationClass G) < (y : CompactificationClass G) := by rfl
@[simp, grind =] theorem mk_le_mk_iff {C₁ C₂ : HausdorffCompactification G}
    {h₁ : IsGStarCompactification C₁} {h₂ : IsGStarCompactification C₂} :
    mk C₂ h₂ ≤ mk C₁ h₁ ↔ Nonempty (C₁.Hom C₂) := by rfl
@[simp, grind =] theorem mk_eq_mk_iff {C₁ C₂ : HausdorffCompactification G}
    {h₁ : IsGStarCompactification C₁} {h₂ : IsGStarCompactification C₂} :
    mk C₁ h₁ = mk C₂ h₂ ↔ Nonempty (C₁.Equiv C₂) := by
  exact Subtype.ext_iff.trans CompactificationClass.mk_eq_mk_iff
end GStarCompactificationPoset

/-- The poset $\mathbb{E}(G)$ of Ellis compactifications of $G$. -/
abbrev EllisCompactificationPoset (G : Type u) [Group G] [TopologicalSpace G] : Type (u + 1) :=
  { c : CompactificationClass G // IsEllisCompactificationClass c }

namespace EllisCompactificationPoset
variable {G : Type u} [Group G] [TopologicalSpace G]
/-- Construct an element of `EllisCompactificationPoset G` from a bundled representative `C`. -/
def mk (C : HausdorffCompactification G) (hC : IsEllisCompactification C) :
    EllisCompactificationPoset G := ⟨.mk C, isEllisCompactificationClass_mk.mpr hC⟩
/-- Lift a qualifying class in `CompactificationClass G` to `EllisCompactificationPoset G`. -/
def ofClass (c : CompactificationClass G) (hc : IsEllisCompactificationClass c) :
    EllisCompactificationPoset G := ⟨c, hc⟩
/-- Chosen bundled representative of an element of `EllisCompactificationPoset G`. -/
noncomputable def out (x : EllisCompactificationPoset G) : HausdorffCompactification G :=
  (x : CompactificationClass G).out
/-- The chosen representative `x.out` is an Ellis compactification. -/
theorem isEllisCompactification_out (x : EllisCompactificationPoset G) :
    IsEllisCompactification x.out := by exact x.2
@[simp, grind =] theorem coe_mk (C : HausdorffCompactification G)
    (hC : IsEllisCompactification C) :
    ((mk C hC : EllisCompactificationPoset G) : CompactificationClass G) = .mk C := by rfl
@[simp, grind =] theorem coe_ofClass (c : CompactificationClass G)
    (hc : IsEllisCompactificationClass c) :
    ((ofClass c hc : EllisCompactificationPoset G) : CompactificationClass G) = c := by rfl
/-- Extensionality for `EllisCompactificationPoset G` via coercion to `CompactificationClass G`. -/
theorem ext {x y : EllisCompactificationPoset G}
    (h : (x : CompactificationClass G) = (y : CompactificationClass G)) : x = y := by
  exact Subtype.ext h
@[simp, grind =] theorem mk_out (x : EllisCompactificationPoset G) :
    mk x.out x.isEllisCompactification_out = x := by
  exact Subtype.ext (CompactificationClass.mk_out (x : CompactificationClass G))
/-- Order characterization on `EllisCompactificationPoset G` via `CompactificationClass G`. -/
theorem le_iff {x y : EllisCompactificationPoset G} :
    x ≤ y ↔ (x : CompactificationClass G) ≤ (y : CompactificationClass G) := by rfl
/-- Strict order characterization on `EllisCompactificationPoset G` via
`CompactificationClass G`. -/
theorem lt_iff {x y : EllisCompactificationPoset G} :
    x < y ↔ (x : CompactificationClass G) < (y : CompactificationClass G) := by rfl
@[simp, grind =] theorem mk_le_mk_iff {C₁ C₂ : HausdorffCompactification G}
    {h₁ : IsEllisCompactification C₁} {h₂ : IsEllisCompactification C₂} :
    mk C₂ h₂ ≤ mk C₁ h₁ ↔ Nonempty (C₁.Hom C₂) := by rfl
@[simp, grind =] theorem mk_eq_mk_iff {C₁ C₂ : HausdorffCompactification G}
    {h₁ : IsEllisCompactification C₁} {h₂ : IsEllisCompactification C₂} :
    mk C₁ h₁ = mk C₂ h₂ ↔ Nonempty (C₁.Equiv C₂) := by
  exact Subtype.ext_iff.trans CompactificationClass.mk_eq_mk_iff
end EllisCompactificationPoset

/-- The poset of left topological semigroup compactifications (lts-compactifications) of $G$. -/
abbrev LTSCompactificationPoset (G : Type u) [Group G] [TopologicalSpace G] : Type (u + 1) :=
  { c : CompactificationClass G // IsLTSCompactificationClass c }

namespace LTSCompactificationPoset
variable {G : Type u} [Group G] [TopologicalSpace G]
/-- Construct an element of `LTSCompactificationPoset G` from a bundled representative `C`. -/
def mk (C : HausdorffCompactification G) (hC : IsLTSCompactification C) :
    LTSCompactificationPoset G := ⟨.mk C, isLTSCompactificationClass_mk.mpr hC⟩
/-- Lift a qualifying class in `CompactificationClass G` to `LTSCompactificationPoset G`. -/
def ofClass (c : CompactificationClass G) (hc : IsLTSCompactificationClass c) :
    LTSCompactificationPoset G := ⟨c, hc⟩
/-- Chosen bundled representative of an element of `LTSCompactificationPoset G`. -/
noncomputable def out (x : LTSCompactificationPoset G) : HausdorffCompactification G :=
  (x : CompactificationClass G).out
/-- The chosen representative `x.out` is an lts-compactification. -/
theorem isLTSCompactification_out (x : LTSCompactificationPoset G) :
    IsLTSCompactification x.out := by exact x.2
@[simp, grind =] theorem coe_mk (C : HausdorffCompactification G) (hC : IsLTSCompactification C) :
    ((mk C hC : LTSCompactificationPoset G) : CompactificationClass G) = .mk C := by rfl
@[simp, grind =] theorem coe_ofClass (c : CompactificationClass G)
    (hc : IsLTSCompactificationClass c) :
    ((ofClass c hc : LTSCompactificationPoset G) : CompactificationClass G) = c := by rfl
/-- Extensionality for `LTSCompactificationPoset G` via coercion to `CompactificationClass G`. -/
theorem ext {x y : LTSCompactificationPoset G}
    (h : (x : CompactificationClass G) = (y : CompactificationClass G)) : x = y := by
  exact Subtype.ext h
@[simp, grind =] theorem mk_out (x : LTSCompactificationPoset G) :
    mk x.out x.isLTSCompactification_out = x := by
  exact Subtype.ext (CompactificationClass.mk_out (x : CompactificationClass G))
/-- Order characterization on `LTSCompactificationPoset G` via `CompactificationClass G`. -/
theorem le_iff {x y : LTSCompactificationPoset G} :
    x ≤ y ↔ (x : CompactificationClass G) ≤ (y : CompactificationClass G) := by rfl
/-- Strict order characterization on `LTSCompactificationPoset G` via `CompactificationClass G`. -/
theorem lt_iff {x y : LTSCompactificationPoset G} :
    x < y ↔ (x : CompactificationClass G) < (y : CompactificationClass G) := by rfl
@[simp, grind =] theorem mk_le_mk_iff {C₁ C₂ : HausdorffCompactification G}
    {h₁ : IsLTSCompactification C₁} {h₂ : IsLTSCompactification C₂} :
    mk C₂ h₂ ≤ mk C₁ h₁ ↔ Nonempty (C₁.Hom C₂) := by rfl
@[simp, grind =] theorem mk_eq_mk_iff {C₁ C₂ : HausdorffCompactification G}
    {h₁ : IsLTSCompactification C₁} {h₂ : IsLTSCompactification C₂} :
    mk C₁ h₁ = mk C₂ h₂ ↔ Nonempty (C₁.Equiv C₂) := by
  exact Subtype.ext_iff.trans CompactificationClass.mk_eq_mk_iff
end LTSCompactificationPoset

/-- The poset of semitopological monoid compactifications (sm-compactifications) of $G$. -/
abbrev SMCompactificationPoset (G : Type u) [Group G] [TopologicalSpace G] : Type (u + 1) :=
  { c : CompactificationClass G // IsSMCompactificationClass c }

namespace SMCompactificationPoset
variable {G : Type u} [Group G] [TopologicalSpace G]
/-- Construct an element of `SMCompactificationPoset G` from a bundled representative `C`. -/
def mk (C : HausdorffCompactification G) (hC : IsSMCompactification C) :
    SMCompactificationPoset G := ⟨.mk C, isSMCompactificationClass_mk.mpr hC⟩
/-- Lift a qualifying class in `CompactificationClass G` to `SMCompactificationPoset G`. -/
def ofClass (c : CompactificationClass G) (hc : IsSMCompactificationClass c) :
    SMCompactificationPoset G := ⟨c, hc⟩
/-- Chosen bundled representative of an element of `SMCompactificationPoset G`. -/
noncomputable def out (x : SMCompactificationPoset G) : HausdorffCompactification G :=
  (x : CompactificationClass G).out
/-- The chosen representative `x.out` is an sm-compactification. -/
theorem isSMCompactification_out (x : SMCompactificationPoset G) :
    IsSMCompactification x.out := by exact x.2
@[simp, grind =] theorem coe_mk (C : HausdorffCompactification G) (hC : IsSMCompactification C) :
    ((mk C hC : SMCompactificationPoset G) : CompactificationClass G) = .mk C := by rfl
@[simp, grind =] theorem coe_ofClass (c : CompactificationClass G)
    (hc : IsSMCompactificationClass c) :
    ((ofClass c hc : SMCompactificationPoset G) : CompactificationClass G) = c := by rfl
/-- Extensionality for `SMCompactificationPoset G` via coercion to `CompactificationClass G`. -/
theorem ext {x y : SMCompactificationPoset G}
    (h : (x : CompactificationClass G) = (y : CompactificationClass G)) : x = y := by
  exact Subtype.ext h
@[simp, grind =] theorem mk_out (x : SMCompactificationPoset G) :
    mk x.out x.isSMCompactification_out = x := by
  exact Subtype.ext (CompactificationClass.mk_out (x : CompactificationClass G))
/-- Order characterization on `SMCompactificationPoset G` via `CompactificationClass G`. -/
theorem le_iff {x y : SMCompactificationPoset G} :
    x ≤ y ↔ (x : CompactificationClass G) ≤ (y : CompactificationClass G) := by rfl
/-- Strict order characterization on `SMCompactificationPoset G` via `CompactificationClass G`. -/
theorem lt_iff {x y : SMCompactificationPoset G} :
    x < y ↔ (x : CompactificationClass G) < (y : CompactificationClass G) := by rfl
@[simp, grind =] theorem mk_le_mk_iff {C₁ C₂ : HausdorffCompactification G}
    {h₁ : IsSMCompactification C₁} {h₂ : IsSMCompactification C₂} :
    mk C₂ h₂ ≤ mk C₁ h₁ ↔ Nonempty (C₁.Hom C₂) := by rfl
@[simp, grind =] theorem mk_eq_mk_iff {C₁ C₂ : HausdorffCompactification G}
    {h₁ : IsSMCompactification C₁} {h₂ : IsSMCompactification C₂} :
    mk C₁ h₁ = mk C₂ h₂ ↔ Nonempty (C₁.Equiv C₂) := by
  exact Subtype.ext_iff.trans CompactificationClass.mk_eq_mk_iff
end SMCompactificationPoset

/-- The poset of semitopological monoid compactifications with involution
(sm$^*$-compactifications) of $G$. -/
abbrev SMStarCompactificationPoset (G : Type u) [Group G] [TopologicalSpace G] : Type (u + 1) :=
  { c : CompactificationClass G // IsSMStarCompactificationClass c }

namespace SMStarCompactificationPoset
variable {G : Type u} [Group G] [TopologicalSpace G]
/-- Construct an element of `SMStarCompactificationPoset G` from a bundled representative `C`. -/
def mk (C : HausdorffCompactification G) (hC : IsSMStarCompactification C) :
    SMStarCompactificationPoset G := ⟨.mk C, isSMStarCompactificationClass_mk.mpr hC⟩
/-- Lift a qualifying class in `CompactificationClass G` to `SMStarCompactificationPoset G`. -/
def ofClass (c : CompactificationClass G) (hc : IsSMStarCompactificationClass c) :
    SMStarCompactificationPoset G := ⟨c, hc⟩
/-- Chosen bundled representative of an element of `SMStarCompactificationPoset G`. -/
noncomputable def out (x : SMStarCompactificationPoset G) : HausdorffCompactification G :=
  (x : CompactificationClass G).out
/-- The chosen representative `x.out` is an sm$^*$-compactification. -/
theorem isSMStarCompactification_out (x : SMStarCompactificationPoset G) :
    IsSMStarCompactification x.out := by exact x.2
@[simp, grind =] theorem coe_mk (C : HausdorffCompactification G)
    (hC : IsSMStarCompactification C) :
    ((mk C hC : SMStarCompactificationPoset G) : CompactificationClass G) = .mk C := by rfl
@[simp, grind =] theorem coe_ofClass (c : CompactificationClass G)
    (hc : IsSMStarCompactificationClass c) :
    ((ofClass c hc : SMStarCompactificationPoset G) : CompactificationClass G) = c := by rfl
/-- Extensionality for `SMStarCompactificationPoset G` via coercion to `CompactificationClass G`. -/
theorem ext {x y : SMStarCompactificationPoset G}
    (h : (x : CompactificationClass G) = (y : CompactificationClass G)) : x = y := by
  exact Subtype.ext h
@[simp, grind =] theorem mk_out (x : SMStarCompactificationPoset G) :
    mk x.out x.isSMStarCompactification_out = x := by
  exact Subtype.ext (CompactificationClass.mk_out (x : CompactificationClass G))
/-- Order characterization on `SMStarCompactificationPoset G` via `CompactificationClass G`. -/
theorem le_iff {x y : SMStarCompactificationPoset G} :
    x ≤ y ↔ (x : CompactificationClass G) ≤ (y : CompactificationClass G) := by rfl
/-- Strict order characterization on `SMStarCompactificationPoset G` via
`CompactificationClass G`. -/
theorem lt_iff {x y : SMStarCompactificationPoset G} :
    x < y ↔ (x : CompactificationClass G) < (y : CompactificationClass G) := by rfl
@[simp, grind =] theorem mk_le_mk_iff {C₁ C₂ : HausdorffCompactification G}
    {h₁ : IsSMStarCompactification C₁} {h₂ : IsSMStarCompactification C₂} :
    mk C₂ h₂ ≤ mk C₁ h₁ ↔ Nonempty (C₁.Hom C₂) := by rfl
@[simp, grind =] theorem mk_eq_mk_iff {C₁ C₂ : HausdorffCompactification G}
    {h₁ : IsSMStarCompactification C₁} {h₂ : IsSMStarCompactification C₂} :
    mk C₁ h₁ = mk C₂ h₂ ↔ Nonempty (C₁.Equiv C₂) := by
  exact Subtype.ext_iff.trans CompactificationClass.mk_eq_mk_iff
end SMStarCompactificationPoset

/-- The poset of semitopological inverse monoid compactifications (sim-compactifications) of $G$. -/
abbrev SIMCompactificationPoset (G : Type u) [Group G] [TopologicalSpace G] : Type (u + 1) :=
  { c : CompactificationClass G // IsSIMCompactificationClass c }

namespace SIMCompactificationPoset
variable {G : Type u} [Group G] [TopologicalSpace G]
/-- Construct an element of `SIMCompactificationPoset G` from a bundled representative `C`. -/
def mk (C : HausdorffCompactification G) (hC : IsSIMCompactification C) :
    SIMCompactificationPoset G := ⟨.mk C, isSIMCompactificationClass_mk.mpr hC⟩
/-- Lift a qualifying class in `CompactificationClass G` to `SIMCompactificationPoset G`. -/
def ofClass (c : CompactificationClass G) (hc : IsSIMCompactificationClass c) :
    SIMCompactificationPoset G := ⟨c, hc⟩
/-- Chosen bundled representative of an element of `SIMCompactificationPoset G`. -/
noncomputable def out (x : SIMCompactificationPoset G) : HausdorffCompactification G :=
  (x : CompactificationClass G).out
/-- The chosen representative `x.out` is a sim-compactification. -/
theorem isSIMCompactification_out (x : SIMCompactificationPoset G) :
    IsSIMCompactification x.out := by exact x.2
@[simp, grind =] theorem coe_mk (C : HausdorffCompactification G) (hC : IsSIMCompactification C) :
    ((mk C hC : SIMCompactificationPoset G) : CompactificationClass G) = .mk C := by rfl
@[simp, grind =] theorem coe_ofClass (c : CompactificationClass G)
    (hc : IsSIMCompactificationClass c) :
    ((ofClass c hc : SIMCompactificationPoset G) : CompactificationClass G) = c := by rfl
/-- Extensionality for `SIMCompactificationPoset G` via coercion to `CompactificationClass G`. -/
theorem ext {x y : SIMCompactificationPoset G}
    (h : (x : CompactificationClass G) = (y : CompactificationClass G)) : x = y := by
  exact Subtype.ext h
@[simp, grind =] theorem mk_out (x : SIMCompactificationPoset G) :
    mk x.out x.isSIMCompactification_out = x := by
  exact Subtype.ext (CompactificationClass.mk_out (x : CompactificationClass G))
/-- Order characterization on `SIMCompactificationPoset G` via `CompactificationClass G`. -/
theorem le_iff {x y : SIMCompactificationPoset G} :
    x ≤ y ↔ (x : CompactificationClass G) ≤ (y : CompactificationClass G) := by rfl
/-- Strict order characterization on `SIMCompactificationPoset G` via `CompactificationClass G`. -/
theorem lt_iff {x y : SIMCompactificationPoset G} :
    x < y ↔ (x : CompactificationClass G) < (y : CompactificationClass G) := by rfl
@[simp, grind =] theorem mk_le_mk_iff {C₁ C₂ : HausdorffCompactification G}
    {h₁ : IsSIMCompactification C₁} {h₂ : IsSIMCompactification C₂} :
    mk C₂ h₂ ≤ mk C₁ h₁ ↔ Nonempty (C₁.Hom C₂) := by rfl
@[simp, grind =] theorem mk_eq_mk_iff {C₁ C₂ : HausdorffCompactification G}
    {h₁ : IsSIMCompactification C₁} {h₂ : IsSIMCompactification C₂} :
    mk C₁ h₁ = mk C₂ h₂ ↔ Nonempty (C₁.Equiv C₂) := by
  exact Subtype.ext_iff.trans CompactificationClass.mk_eq_mk_iff
end SIMCompactificationPoset

end Posets

end Papers.arxiv_2507_10353
