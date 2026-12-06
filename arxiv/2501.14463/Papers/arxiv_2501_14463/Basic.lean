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

public import Mathlib.Dynamics.SymbolicDynamics.Basic
public import PaperLib.Dynamics.SymbolicDynamics.Subshift
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Algebra.Group.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Data.Set.Card
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Algebra.Group.Action.Defs
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Group

/-!
# Preliminaries on Shift Spaces, Faithfulness, and the Strong TMP

This module formalizes Sections 2.1–2.2 (`subsec:shifts` and the strong topological Markov
property) of Barbieri, Carrasco-Vargas, and Rivera-Burgos, *"The automorphism group of a strongly
irreducible subshift on a group"* (`arXiv:2501.14463`), under standard Lean axioms.

## Main declarations

* Left shift action `leftShift`, subshift restriction `restrictLeftShift`, finite-support
  patterns `res`, `cyl`, `lang`, `patOccursAt`, `shiftPat`, `patSub`, `patJoin`, `spliceSet`,
  `splice`, and `splicePat`.
* Subshift kernels and faithfulness: `IsNonTrivialSubshift`, `fixSubgroup` (with normality
  `fixSubgroup_normal`), and `IsFaithful`.
* Strong topological Markov property: `HasStrongTMPWith`, `HasStrongTMP`, and
  `IsOfFiniteType.hasStrongTMP`.

## Source correspondence

* `main.tex` (`arXiv:2501.14463v1`):
  * `subsec:shifts` (lines 299–322): `leftShift`, `restrictLeftShift`, `res`, `cyl`, `lang`,
    `eq_iff_lang_eq`, `IsNonTrivialSubshift`, `fixSubgroup`, `IsFaithful`.
  * Strong TMP (lines 323–341): `HasStrongTMPWith`, `HasStrongTMP`, `IsOfFiniteType.hasStrongTMP`.

## Formalization Notes

None in Sections 2.1–2.2.
-/

public section

namespace Papers.arxiv_2501_14463

open Set SymbolicDynamics.FullShift
open scoped Pointwise

/-! ### 1. Left shift action, restricted shift, and finite-support patterns -/

section LeftShift

variable {A G : Type*} [Group G]

/-- Left group shift action `(g x)(h) = x (g⁻¹ * h)` on configurations `G → A`. -/
@[nolint defsWithUnderscore]
def leftShift (g : G) (x : G → A) : G → A := mulShift g⁻¹ x

/-- Definitional expansion of `leftShift`. -/
theorem leftShift_def (g : G) (x : G → A) : leftShift g x = mulShift g⁻¹ x := (rfl)

/-- Pointwise evaluation of `leftShift g x`. -/
@[simp]
theorem leftShift_apply (g : G) (x : G → A) (h : G) : leftShift g x h = x (g⁻¹ * h) := (rfl)

/-- Shifting by `1 : G` acts as the identity. -/
@[simp]
theorem leftShift_one (x : G → A) : leftShift (1 : G) x = x := by
  funext h; simp

/-- `leftShift` is a left group action: `(g₁ * g₂) x = g₁ (g₂ x)`. -/
theorem leftShift_mul (g₁ g₂ : G) (x : G → A) :
    leftShift (g₁ * g₂) x = leftShift g₁ (leftShift g₂ x) := by
  funext h; simp [mul_assoc]

/-- `leftShift g⁻¹` cancels `leftShift g`. -/
@[simp]
theorem leftShift_inv_leftShift (g : G) (x : G → A) :
    leftShift g⁻¹ (leftShift g x) = x := by
  rw [← leftShift_mul, inv_mul_cancel, leftShift_one]

/-- `leftShift g` cancels `leftShift g⁻¹`. -/
@[simp]
theorem leftShift_leftShift_inv (g : G) (x : G → A) :
    leftShift g (leftShift g⁻¹ x) = x := by
  rw [← leftShift_mul, mul_inv_cancel, leftShift_one]

/-- `leftShift g` is injective on `G → A`. -/
theorem leftShift_injective (g : G) : Function.Injective (leftShift (A := A) g) :=
  fun _ _ h ↦ by simpa using congrArg (leftShift g⁻¹) h

/-- `leftShift g` is continuous on `G → A`. -/
@[fun_prop]
theorem continuous_leftShift [TopologicalSpace A] (g : G) : Continuous (leftShift (A := A) g) :=
  continuous_mulShift g⁻¹

/-- A subshift `X` is invariant under `leftShift g` in both directions. -/
@[simp]
theorem mem_mulSubshift_leftShift_iff [TopologicalSpace A] {X : MulSubshift A G}
    {g : G} {x : G → A} : leftShift g x ∈ X ↔ x ∈ X := by
  constructor
  · intro hx
    have h := X.mapsTo g hx
    have heq : mulShift g (leftShift g x) = x := by
      funext t; simp [mulShift]
    rwa [heq] at h
  · exact fun hx ↦ X.mapsTo g⁻¹ hx

/-- Restriction of the left shift `leftShift g` to a subshift `X`. -/
@[nolint defsWithUnderscore]
def restrictLeftShift [TopologicalSpace A] (X : MulSubshift A G) (g : G) (x : X) : X :=
  X.restrictShift g⁻¹ x

/-- Definitional expansion of `restrictLeftShift`. -/
theorem restrictLeftShift_def [TopologicalSpace A] (X : MulSubshift A G) (g : G) (x : X) :
    restrictLeftShift X g x = X.restrictShift g⁻¹ x := (rfl)

/-- Coercion of `restrictLeftShift X g x` to `G → A`. -/
@[simp]
theorem coe_restrictLeftShift [TopologicalSpace A] (X : MulSubshift A G) (g : G) (x : X) :
    ((restrictLeftShift X g x : X) : G → A) = leftShift g x.1 := (rfl)

/-- `restrictLeftShift X 1` is the identity on `X`. -/
@[simp]
theorem restrictLeftShift_one [TopologicalSpace A] (X : MulSubshift A G) (x : X) :
    restrictLeftShift X 1 x = x :=
  Subtype.ext (leftShift_one x.1)

/-- `restrictLeftShift` defines a left action of `G` on `X`. -/
theorem restrictLeftShift_mul [TopologicalSpace A] (X : MulSubshift A G)
    (g₁ g₂ : G) (x : X) :
    restrictLeftShift X (g₁ * g₂) x = restrictLeftShift X g₁ (restrictLeftShift X g₂ x) :=
  Subtype.ext (leftShift_mul g₁ g₂ x.1)

/-- `restrictLeftShift X g` is continuous. -/
@[fun_prop]
theorem continuous_restrictLeftShift [TopologicalSpace A] (X : MulSubshift A G) (g : G) :
    Continuous (restrictLeftShift X g) :=
  X.continuous_restrictShift g⁻¹

/-- `restrictLeftShift X g⁻¹` cancels `restrictLeftShift X g`. -/
@[simp]
theorem restrictLeftShift_inv_cancel [TopologicalSpace A] (X : MulSubshift A G)
    (g : G) (x : X) : restrictLeftShift X g⁻¹ (restrictLeftShift X g x) = x :=
  Subtype.ext (leftShift_inv_leftShift g x.1)

/-- `restrictLeftShift X g` cancels `restrictLeftShift X g⁻¹`. -/
@[simp]
theorem restrictLeftShift_cancel_inv [TopologicalSpace A] (X : MulSubshift A G)
    (g : G) (x : X) : restrictLeftShift X g (restrictLeftShift X g⁻¹ x) = x :=
  Subtype.ext (leftShift_leftShift_inv g x.1)

/-- Commuting with `restrictShift` is equivalent to commuting with `restrictLeftShift`. -/
theorem forall_restrictShift_iff_forall_restrictLeftShift {B : Type*}
    [TopologicalSpace A] [TopologicalSpace B]
    {X : MulSubshift A G} {Y : MulSubshift B G} (φ : X → Y) :
    (∀ (g : G) (x : X), φ (X.restrictShift g x) = Y.restrictShift g (φ x)) ↔
      (∀ (g : G) (x : X), φ (restrictLeftShift X g x) = restrictLeftShift Y g (φ x)) :=
  ⟨fun h g x ↦ h g⁻¹ x, fun h g x ↦ by simpa [restrictLeftShift_def] using h g⁻¹ x⟩

end LeftShift

section Patterns

variable {A G : Type*}

/-- Restriction of a configuration `x : G → A` to a finite support `F : Finset G`. -/
@[nolint defsWithUnderscore]
def res (F : Finset G) (x : G → A) : F → A := fun f ↦ x f.1

/-- Definitional expansion of `res`. -/
theorem res_def (F : Finset G) (x : G → A) : res F x = fun f ↦ x f.1 := (rfl)

/-- Pointwise evaluation of `res F x`. -/
@[simp]
theorem res_apply (F : Finset G) (x : G → A) (f : F) : res F x f = x f.1 := (rfl)

/-- Cylinder set `{x : G → A | res F x = p}` determined by a pattern `p : F → A`. -/
@[nolint defsWithUnderscore]
def cyl (F : Finset G) (p : F → A) : Set (G → A) := {x : G → A | res F x = p}

/-- Definitional expansion of `cyl`. -/
theorem cyl_def (F : Finset G) (p : F → A) : cyl F p = {x : G → A | res F x = p} := (rfl)

/-- Membership in `cyl F p`. -/
@[simp]
theorem mem_cyl_iff {F : Finset G} {p : F → A} {x : G → A} : x ∈ cyl F p ↔ res F x = p := Iff.rfl

/-- Cylinders `cyl F p` are open when `A` has discrete topology. -/
theorem isOpen_cyl [TopologicalSpace A] [DiscreteTopology A] (F : Finset G) (p : F → A) :
    IsOpen (cyl F p) :=
  (isOpen_discrete {p}).preimage (continuous_pi fun f ↦ continuous_apply f.1)

/-- Cylinders `cyl F p` are closed when `A` is `T2`. -/
theorem isClosed_cyl [TopologicalSpace A] [T2Space A] (F : Finset G) (p : F → A) :
    IsClosed (cyl F p) := by
  have heq : cyl F p = ⋂ f : F, {x : G → A | x f.1 = p f} := by
    ext x; simp [funext_iff]
  rw [heq]
  exact isClosed_iInter fun f ↦ isClosed_eq (continuous_apply f.1) continuous_const

/-- Language `L_F(X)` of patterns of shape `F` appearing in configurations of `X`. -/
@[nolint defsWithUnderscore]
def lang [TopologicalSpace A] [Monoid G] (X : MulSubshift A G) (F : Finset G) : Set (F → A) :=
  {p | ∃ x ∈ X, res F x = p}

/-- Definitional expansion of `lang`. -/
theorem lang_def [TopologicalSpace A] [Monoid G] (X : MulSubshift A G) (F : Finset G) :
    lang X F = {p | ∃ x ∈ X, res F x = p} := (rfl)

/-- Membership in `lang X F`. -/
@[simp]
theorem mem_lang_iff [TopologicalSpace A] [Monoid G] {X : MulSubshift A G} {F : Finset G}
    {p : F → A} : p ∈ lang X F ↔ ∃ x ∈ X, res F x = p := Iff.rfl

/-- For every `x ∈ X`, the restriction `res F x` belongs to `lang X F`. -/
theorem res_mem_lang [TopologicalSpace A] [Monoid G] {X : MulSubshift A G} {x : G → A}
    (hx : x ∈ X) (F : Finset G) : res F x ∈ lang X F :=
  mem_lang_iff.mpr ⟨x, hx, rfl⟩

/-- Over a finite alphabet `A`, `lang X F` is finite for every `F : Finset G`. -/
theorem finite_lang [TopologicalSpace A] [Finite A] [Monoid G]
    (X : MulSubshift A G) (F : Finset G) : (lang X F).Finite :=
  Set.toFinite _

/-- `lang X F` is nonempty if and only if `X` is nonempty. -/
@[simp]
theorem lang_nonempty_iff [TopologicalSpace A] [Monoid G]
    {X : MulSubshift A G} {F : Finset G} :
    (lang X F).Nonempty ↔ (X : Set (G → A)).Nonempty :=
  ⟨fun ⟨_, x, hx, _⟩ ↦ ⟨x, hx⟩, fun ⟨x, hx⟩ ↦ ⟨res F x, x, hx, rfl⟩⟩

/-- Two subshifts coincide if and only if their languages coincide. -/
theorem eq_iff_lang_eq [TopologicalSpace A] [Monoid G]
    {X Y : MulSubshift A G} : X = Y ↔ ∀ F : Finset G, lang X F = lang Y F := by
  refine ⟨fun h F ↦ h ▸ rfl, fun h ↦ ?_⟩
  have hsub : ∀ (U V : MulSubshift A G),
      (∀ F : Finset G, lang U F ⊆ lang V F) → (U : Set (G → A)) ⊆ V := by
    intro U V hUV x hxU
    have hcl : x ∈ closure (V : Set (G → A)) := by
      rw [mem_closure_iff]
      intro W hW hxW
      obtain ⟨F, u, hu, hpi⟩ := isOpen_pi_iff.mp hW x hxW
      obtain ⟨y, hyV, hy_eq⟩ := hUV F (mem_lang_iff.mpr ⟨x, hxU, rfl⟩)
      refine ⟨y, hpi fun f hf ↦ ?_, hyV⟩
      have hf' : f ∈ F := Finset.mem_coe.mp hf
      have hval : y f = x f := congrFun hy_eq ⟨f, hf'⟩
      rw [hval]
      exact (hu f hf').2
    have hclV : closure (V : Set (G → A)) = V := V.isClosed.closure_eq
    rwa [hclV] at hcl
  exact SetLike.coe_injective
    (Subset.antisymm (hsub X Y fun F ↦ (h F).subset) (hsub Y X fun F ↦ (h F).symm.subset))

/-- Occurrence of `p : F → A` in `x : G → A` at position `g : G`: `res F (leftShift g⁻¹ x) = p`. -/
@[nolint defsWithUnderscore]
def patOccursAt [Group G] (F : Finset G) (p : F → A) (x : G → A) (g : G) : Prop :=
  res F (leftShift g⁻¹ x) = p

/-- Definitional expansion of `patOccursAt`. -/
theorem patOccursAt_def [Group G] (F : Finset G) (p : F → A) (x : G → A) (g : G) :
    patOccursAt F p x g = (res F (leftShift g⁻¹ x) = p) := (rfl)

/-- Coordinatewise characterization of `patOccursAt` (untagged so `patOccursAt_one_iff` stays
`simpNF`-clean). -/
theorem patOccursAt_iff [Group G] {F : Finset G} {p : F → A} {x : G → A} {g : G} :
    patOccursAt F p x g ↔ ∀ f : F, x (g * f.1) = p f := by
  rw [patOccursAt_def, funext_iff]
  simp

/-- Pattern occurrence at the identity reduces to restriction equality. -/
@[simp]
theorem patOccursAt_one_iff [Group G] {F : Finset G} {p : F → A} {x : G → A} :
    patOccursAt F p x 1 ↔ res F x = p := by
  simp [patOccursAt_def]

/-- Pattern occurrence under left shifting `x` by `h`. -/
@[simp]
theorem patOccursAt_leftShift [Group G] {F : Finset G} {p : F → A} {x : G → A} {h g : G} :
    patOccursAt F p (leftShift h x) g ↔ patOccursAt F p x (h⁻¹ * g) := by
  simp [patOccursAt_def, ← leftShift_mul, mul_inv_rev]

/-- Left-translate `g • p : (g • F) → A` of a pattern `p : F → A`. -/
@[nolint defsWithUnderscore]
def shiftPat [Group G] [DecidableEq G] (g : G) {F : Finset G} (p : F → A) :
    ((g • F : Finset G) → A) :=
  fun t ↦ p ⟨g⁻¹ * t.1, by
    rcases Finset.mem_smul_finset.mp t.2 with ⟨f, hf, hgf⟩
    rw [smul_eq_mul] at hgf
    simpa [← hgf] using hf⟩

/-- Definitional expansion of `shiftPat`. -/
theorem shiftPat_def [Group G] [DecidableEq G] (g : G) {F : Finset G} (p : F → A) :
    shiftPat g p = fun t : (g • F : Finset G) ↦ p ⟨g⁻¹ * t.1, by
      rcases Finset.mem_smul_finset.mp t.2 with ⟨f, hf, hgf⟩
      rw [smul_eq_mul] at hgf
      simpa [← hgf] using hf⟩ := (rfl)

/-- Pointwise evaluation of `shiftPat g p`. -/
@[simp]
theorem shiftPat_apply [Group G] [DecidableEq G] (g : G) {F : Finset G} (p : F → A)
    (t : (g • F : Finset G)) (ht : g⁻¹ * t.1 ∈ F) :
    shiftPat g p t = p ⟨g⁻¹ * t.1, ht⟩ := (rfl)

/-- Evaluation of `shiftPat g p` at `g * f.1`. -/
theorem shiftPat_apply_mul [Group G] [DecidableEq G] (g : G) {F : Finset G} (p : F → A)
    (f : F) (hf : g * f.1 ∈ (g • F : Finset G)) :
    shiftPat g p ⟨g * f.1, hf⟩ = p f := by
  simp

/-- Shifting a configuration commutes with restriction via `shiftPat`. -/
@[simp]
theorem res_leftShift [Group G] [DecidableEq G] (g : G) (F : Finset G) (x : G → A) :
    res (g • F) (leftShift g x) = shiftPat g (res F x) := by
  funext t
  rcases Finset.mem_smul_finset.mp t.2 with ⟨f, hf, hgf⟩
  rw [smul_eq_mul] at hgf
  have ht : g⁻¹ * t.1 ∈ F := by simpa [← hgf] using hf
  simp [ht]

/-- `shiftPat g p` lies in `lang X (g • F)` if and only if `p` lies in `lang X F`. -/
theorem shiftPat_mem_lang_iff [TopologicalSpace A] [Group G] [DecidableEq G]
    {X : MulSubshift A G} {g : G} {F : Finset G} {p : F → A} :
    shiftPat g p ∈ lang X (g • F) ↔ p ∈ lang X F := by
  constructor
  · rintro ⟨x, hx, hres⟩
    refine ⟨leftShift g⁻¹ x, mem_mulSubshift_leftShift_iff.mpr hx, funext fun f ↦ ?_⟩
    simpa using congrFun hres ⟨g * f.1, Finset.smul_mem_smul_finset f.2⟩
  · rintro ⟨x, hx, hres⟩
    exact ⟨leftShift g x, mem_mulSubshift_leftShift_iff.mpr hx, by rw [res_leftShift, hres]⟩

/-- Left-translating a support preserves the cardinality of `lang X F`. -/
@[simp]
theorem ncard_lang_smul [TopologicalSpace A] [Group G] [DecidableEq G]
    (X : MulSubshift A G) (g : G) (F : Finset G) :
    (lang X (g • F)).ncard = (lang X F).ncard := by
  classical
  symm
  refine Set.ncard_congr (fun p _ ↦ shiftPat g p)
    (fun _ hp ↦ shiftPat_mem_lang_iff.mpr hp) ?_ ?_
  · intro p₁ p₂ _ _ h
    funext f
    have hmem : g * f.1 ∈ g • F := Finset.smul_mem_smul_finset (a := g) f.2
    simpa using congrFun h ⟨g * f.1, hmem⟩
  · intro q hq
    have hmem : ∀ f : F, g * f.1 ∈ g • F := fun f ↦ Finset.smul_mem_smul_finset (a := g) f.2
    let p : F → A := fun f ↦ q ⟨g * f.1, hmem f⟩
    refine ⟨p, ?_, ?_⟩
    · obtain ⟨x, hx, hres⟩ := mem_lang_iff.mp hq
      exact mem_lang_iff.mpr ⟨leftShift g⁻¹ x, mem_mulSubshift_leftShift_iff.mpr hx,
        funext fun f ↦ by simpa [p] using congrFun hres ⟨g * f.1, hmem f⟩⟩
    · funext t
      rcases Finset.mem_smul_finset.mp t.2 with ⟨f, hf, hgf⟩
      rw [smul_eq_mul] at hgf
      have ht : g⁻¹ * t.1 ∈ F := by simpa [← hgf] using hf
      rw [shiftPat_apply _ _ t ht]
      exact congrArg q (Subtype.ext (mul_inv_cancel_left g t.1))

/-- Pattern `p` occurs at `g` in `x` iff `res (g • F) x = shiftPat g p`. -/
theorem patOccursAt_iff_res_smul [Group G] [DecidableEq G] {F : Finset G} {p : F → A}
    {x : G → A} {g : G} :
    patOccursAt F p x g ↔ res (g • F) x = shiftPat g p := by
  constructor
  · intro h
    funext t
    rcases Finset.mem_smul_finset.mp t.2 with ⟨f, hf, hgf⟩
    rw [smul_eq_mul] at hgf
    have ht : g⁻¹ * t.1 ∈ F := by simpa [← hgf] using hf
    have hval := patOccursAt_iff.mp h ⟨g⁻¹ * t.1, ht⟩
    rw [mul_inv_cancel_left] at hval
    rw [res_apply, shiftPat_apply _ _ t ht, hval]
  · intro h
    rw [patOccursAt_iff]
    intro f
    have hmem : g * f.1 ∈ g • F := Finset.smul_mem_smul_finset (a := g) f.2
    simpa using congrFun h ⟨g * f.1, hmem⟩

/-- Restriction of a pattern `q : N → A` to a sub-support `M ⊆ N`. -/
@[nolint defsWithUnderscore]
def patSub {M N : Finset G} (h : M ⊆ N) (q : N → A) : M → A := fun m ↦ q ⟨m.1, h m.2⟩

/-- Definitional expansion of `patSub`. -/
theorem patSub_def {M N : Finset G} (h : M ⊆ N) (q : N → A) :
    patSub h q = fun m ↦ q ⟨m.1, h m.2⟩ := (rfl)

/-- Pointwise evaluation of `patSub`. -/
@[simp]
theorem patSub_apply {M N : Finset G} (h : M ⊆ N) (q : N → A) (m : M) :
    patSub h q m = q ⟨m.1, h m.2⟩ := (rfl)

/-- Restricting `res N x` to `M ⊆ N` yields `res M x`. -/
@[simp]
theorem patSub_res {M N : Finset G} (h : M ⊆ N) (x : G → A) :
    patSub h (res N x) = res M x := (rfl)

/-- Sub-patterns of admissible patterns are admissible. -/
theorem patSub_mem_lang [TopologicalSpace A] [Monoid G] {X : MulSubshift A G}
    {M N : Finset G} (h : M ⊆ N) {q : N → A} (hq : q ∈ lang X N) :
    patSub h q ∈ lang X M := by
  obtain ⟨x, hx, rfl⟩ := hq
  exact ⟨x, hx, patSub_res h x⟩

/-- Join of `p : M → A` and `q : N → A` on `M ∪ N`, taking `p` on `M` and `q` on `N \ M`. -/
@[nolint defsWithUnderscore]
def patJoin [DecidableEq G] {M N : Finset G} (p : M → A) (q : N → A) :
    (M ∪ N : Finset G) → A :=
  fun x ↦ if hx : x.1 ∈ M then p ⟨x.1, hx⟩
    else q ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩

/-- Definitional expansion of `patJoin`. -/
theorem patJoin_def [DecidableEq G] {M N : Finset G} (p : M → A) (q : N → A) :
    patJoin p q = fun x : (M ∪ N : Finset G) ↦
      if hx : x.1 ∈ M then p ⟨x.1, hx⟩
      else q ⟨x.1, (Finset.mem_union.mp x.2).resolve_left hx⟩ := (rfl)

/-- Pointwise evaluation of `patJoin p q` on `M`. -/
@[simp]
theorem patJoin_apply_left [DecidableEq G] {M N : Finset G} (p : M → A) (q : N → A)
    (x : (M ∪ N : Finset G)) (hx : x.1 ∈ M) : patJoin p q x = p ⟨x.1, hx⟩ := by
  simp [patJoin_def, hx]

/-- Pointwise evaluation of `patJoin p q` on `N \ M`. -/
@[simp]
theorem patJoin_apply_right_of_notMem [DecidableEq G] {M N : Finset G}
    (p : M → A) (q : N → A) (x : (M ∪ N : Finset G)) (hx : x.1 ∉ M) (hxN : x.1 ∈ N) :
    patJoin p q x = q ⟨x.1, hxN⟩ := by
  simp [patJoin_def, hx]

/-- Restricting `patJoin p q` to `M` recovers `p`. -/
@[simp]
theorem patSub_union_left_patJoin [DecidableEq G] {M N : Finset G}
    (p : M → A) (q : N → A) : patSub Finset.subset_union_left (patJoin p q) = p := by
  funext m; simp [m.2]

/-- Restricting `patJoin p q` to `N` recovers `q` when `p` and `q` agree on `M ∩ N`. -/
theorem patSub_union_right_patJoin [DecidableEq G] {M N : Finset G}
    (p : M → A) (q : N → A)
    (hagree : ∀ g (hm : g ∈ M) (hn : g ∈ N), p ⟨g, hm⟩ = q ⟨g, hn⟩) :
    patSub Finset.subset_union_right (patJoin p q) = q := by
  funext n
  rw [patSub_apply]
  by_cases hn : n.1 ∈ M
  · rw [patJoin_apply_left _ _ _ hn]; exact hagree n.1 hn n.2
  · rw [patJoin_apply_right_of_notMem _ _ _ hn n.2]

/-- Splicing two configurations `x, y : G → A` along `S : Set G`: `x` on `S`, `y` outside. -/
@[nolint defsWithUnderscore]
noncomputable def spliceSet (S : Set G) (x y : G → A) : G → A :=
  fun g ↦ @ite _ (g ∈ S) (Classical.propDecidable _) (x g) (y g)

/-- Evaluation of `spliceSet S x y` on `g ∈ S`. -/
@[simp]
theorem spliceSet_apply_of_mem {S : Set G} (x y : G → A) {g : G} (hg : g ∈ S) :
    spliceSet S x y g = x g := by
  simp [spliceSet, hg]

/-- Evaluation of `spliceSet S x y` on `g ∉ S`. -/
@[simp]
theorem spliceSet_apply_of_notMem {S : Set G} (x y : G → A) {g : G} (hg : g ∉ S) :
    spliceSet S x y g = y g := by
  simp [spliceSet, hg]

/-- Splicing two configurations `x, y : G → A` along `F : Finset G`: `x` on `F`, `y` outside. -/
@[nolint defsWithUnderscore]
noncomputable def splice (F : Finset G) (x y : G → A) : G → A :=
  spliceSet (F : Set G) x y

/-- Definitional expansion of `splice`. -/
theorem splice_def (F : Finset G) (x y : G → A) :
    splice F x y = spliceSet (F : Set G) x y := (rfl)

/-- Evaluation of `splice F x y` on `g ∈ F`. -/
@[simp]
theorem splice_apply_of_mem {F : Finset G} (x y : G → A) {g : G} (hg : g ∈ F) :
    splice F x y g = x g :=
  spliceSet_apply_of_mem x y hg

/-- Evaluation of `splice F x y` on `g ∉ F`. -/
@[simp]
theorem splice_apply_of_notMem {F : Finset G} (x y : G → A) {g : G} (hg : g ∉ F) :
    splice F x y g = y g :=
  spliceSet_apply_of_notMem x y (by simpa using hg)

/-- Restricting `splice F x y` to `F` recovers `res F x`. -/
@[simp]
theorem res_splice_self (F : Finset G) (x y : G → A) :
    res F (splice F x y) = res F x := by
  funext f; simp [f.2]

/-- Splicing a pattern `q : W → A` into `x : G → A` (`x|_{G \ W} ∨ q`): `q` on `W`, `x` outside. -/
@[nolint defsWithUnderscore]
noncomputable def splicePat (W : Finset G) (x : G → A) (q : W → A) : G → A :=
  fun g ↦ @dite _ (g ∈ W) (Classical.propDecidable _) (fun hg ↦ q ⟨g, hg⟩) (fun _ ↦ x g)

/-- Evaluation of `splicePat W x q` on `g ∈ W`. -/
@[simp]
theorem splicePat_apply_of_mem {W : Finset G} (x : G → A) (q : W → A) {g : G} (hg : g ∈ W) :
    splicePat W x q g = q ⟨g, hg⟩ := by
  simp [splicePat, hg]

/-- Evaluation of `splicePat W x q` on `g ∉ W`. -/
@[simp]
theorem splicePat_apply_of_notMem {W : Finset G} (x : G → A) (q : W → A) {g : G} (hg : g ∉ W) :
    splicePat W x q g = x g := by
  simp [splicePat, hg]

/-- Restricting `splicePat W x q` to `W` recovers `q`. -/
@[simp]
theorem res_splicePat_self (W : Finset G) (x : G → A) (q : W → A) :
    res W (splicePat W x q) = q := by
  funext w; simp [w.2]

/-- Splicing `res W x` back into `x` yields `x`. -/
@[simp]
theorem splicePat_res_self (W : Finset G) (x : G → A) :
    splicePat W x (res W x) = x := by
  funext g
  by_cases hg : g ∈ W
  · simp [hg]
  · simp [hg]

end Patterns

/-! ### 2. Non-triviality, shift kernel `Fix(X)`, and faithfulness -/

section FixAndFaithful

variable {A G : Type*} [TopologicalSpace A] [Group G]

/-- A subshift `X` is **non-trivial** if it is neither empty nor a singleton (`|X| > 1`). -/
@[nolint defsWithUnderscore]
def IsNonTrivialSubshift (X : MulSubshift A G) : Prop :=
  (X : Set (G → A)).Nontrivial

/-- Definitional expansion of `IsNonTrivialSubshift`. -/
theorem isNonTrivialSubshift_def (X : MulSubshift A G) :
    IsNonTrivialSubshift X = (X : Set (G → A)).Nontrivial := (rfl)

/-- Logical characterization of `IsNonTrivialSubshift`. -/
@[simp]
theorem isNonTrivialSubshift_iff {X : MulSubshift A G} :
    IsNonTrivialSubshift X ↔ ∃ x ∈ X, ∃ y ∈ X, x ≠ y := Iff.rfl

/-- Every non-trivial subshift is nonempty. -/
theorem IsNonTrivialSubshift.nonempty {X : MulSubshift A G} (hX : IsNonTrivialSubshift X) :
    (X : Set (G → A)).Nonempty :=
  Set.Nontrivial.nonempty hX

/-- In a non-trivial subshift, at least two distinct symbols occur at the identity `1 : G`. -/
theorem exists_ne_mem_lang_singleton_of_isNonTrivialSubshift {X : MulSubshift A G}
    (hX : IsNonTrivialSubshift X) :
    ∃ p₁ ∈ lang X {1}, ∃ p₂ ∈ lang X {1}, p₁ ⟨1, Finset.mem_singleton_self 1⟩ ≠
      p₂ ⟨1, Finset.mem_singleton_self 1⟩ := by
  obtain ⟨x, hx, y, hy, hxy⟩ := hX
  have hne : ∃ g : G, x g ≠ y g := Function.ne_iff.mp hxy
  obtain ⟨g, hg⟩ := hne
  refine ⟨res {1} (leftShift g⁻¹ x), ⟨leftShift g⁻¹ x, mem_mulSubshift_leftShift_iff.mpr hx, rfl⟩,
    res {1} (leftShift g⁻¹ y), ⟨leftShift g⁻¹ y, mem_mulSubshift_leftShift_iff.mpr hy, rfl⟩, ?_⟩
  simpa using hg

/-- Over a finite alphabet, a non-trivial subshift has `2 ≤ (lang X {1}).ncard`. -/
theorem two_le_ncard_lang_singleton [Finite A] {X : MulSubshift A G}
    (hX : IsNonTrivialSubshift X) : 2 ≤ (lang X ({1} : Finset G)).ncard := by
  classical
  obtain ⟨p₁, hp₁, p₂, hp₂, hne⟩ := exists_ne_mem_lang_singleton_of_isNonTrivialSubshift hX
  have hpne : p₁ ≠ p₂ := fun h ↦ hne (congrFun h _)
  let s := (finite_lang X ({1} : Finset G)).toFinset
  have hlt : 1 < s.card := Finset.one_lt_card.mpr ⟨p₁, (Set.Finite.mem_toFinset _).mpr hp₁,
    p₂, (Set.Finite.mem_toFinset _).mpr hp₂, hpne⟩
  rw [Set.ncard_eq_toFinset_card (lang X ({1} : Finset G)) (finite_lang X {1})]
  exact hlt

/-- The shift-action kernel `Fix(X) = {g ∈ G | ∀ x ∈ X, g x = x}` of a `G`-subshift `X`. -/
@[nolint defsWithUnderscore]
def fixSubgroup (X : MulSubshift A G) : Subgroup G where
  carrier := {g : G | ∀ x ∈ X, leftShift g x = x}
  mul_mem' {g₁ g₂} h₁ h₂ x hx := by rw [leftShift_mul, h₂ x hx, h₁ x hx]
  one_mem' x _ := leftShift_one x
  inv_mem' {g} hg x hx := by
    have h := congrArg (leftShift g⁻¹) (hg x hx)
    simpa using h.symm

/-- Membership in `fixSubgroup X`. -/
@[simp]
theorem mem_fixSubgroup_iff {X : MulSubshift A G} {g : G} :
    g ∈ fixSubgroup X ↔ ∀ x ∈ X, leftShift g x = x := Iff.rfl

/-- `fixSubgroup X` is a normal subgroup of `G`. -/
instance fixSubgroup_normal (X : MulSubshift A G) : (fixSubgroup X).Normal where
  conj_mem g hg t := by
    rw [mem_fixSubgroup_iff]
    intro x hx
    have hx' : leftShift t⁻¹ x ∈ X := mem_mulSubshift_leftShift_iff.mpr hx
    rw [leftShift_mul, leftShift_mul, hg _ hx', leftShift_leftShift_inv]

/-- The left shift action on `X` is **faithful** if `Fix(X) = {1}`. -/
@[nolint defsWithUnderscore]
def IsFaithful (X : MulSubshift A G) : Prop :=
  fixSubgroup X = ⊥

/-- Definitional expansion of `IsFaithful`. -/
theorem isFaithful_def (X : MulSubshift A G) : IsFaithful X = (fixSubgroup X = ⊥) := (rfl)

/-- Logical characterization of `IsFaithful`. -/
@[simp]
theorem isFaithful_iff {X : MulSubshift A G} :
    IsFaithful X ↔ ∀ g : G, (∀ x ∈ X, leftShift g x = x) → g = 1 := by
  simp [IsFaithful, Subgroup.eq_bot_iff_forall]

/-- On a nontrivial group (in particular any infinite group), every faithful subshift is
non-trivial. -/
theorem isNonTrivialSubshift_of_isFaithful [Nontrivial G] {X : MulSubshift A G}
    (hfaith : IsFaithful X) : IsNonTrivialSubshift X := by
  obtain ⟨g, hg⟩ := exists_ne (1 : G)
  have hnotfix : ¬ ∀ x ∈ X, leftShift g x = x := fun h ↦ hg (isFaithful_iff.mp hfaith g h)
  push Not at hnotfix
  obtain ⟨x, hx, hgx⟩ := hnotfix
  exact ⟨leftShift g x, mem_mulSubshift_leftShift_iff.mpr hx, x, hx, hgx⟩

end FixAndFaithful

/-! ### 3. The strong topological Markov property (strong TMP) -/

section StrongTMP

variable {A G : Type*} [TopologicalSpace A] [Group G]

/-- A subshift `X` satisfies the **strong topological Markov property** with memory constant
`M : Finset G` if splicing `x, y ∈ X` along `F : Finset G` stays in `X` whenever `x` and `y`
agree on `(F * M) \ F`. -/
@[nolint defsWithUnderscore]
def HasStrongTMPWith (X : MulSubshift A G) (M : Finset G) : Prop :=
  ∀ (F : Finset G) {x y : G → A}, x ∈ X → y ∈ X →
    (∀ g : G, (∃ f ∈ F, ∃ m ∈ M, f * m = g) → g ∉ F → x g = y g) →
    splice F x y ∈ X

/-- Definitional expansion of `HasStrongTMPWith`. -/
theorem hasStrongTMPWith_def (X : MulSubshift A G) (M : Finset G) :
    HasStrongTMPWith X M = ∀ (F : Finset G) {x y : G → A}, x ∈ X → y ∈ X →
      (∀ g : G, (∃ f ∈ F, ∃ m ∈ M, f * m = g) → g ∉ F → x g = y g) →
      splice F x y ∈ X := (rfl)

/-- Characterization of `HasStrongTMPWith` via restriction to `(F * M) \ F`. -/
theorem hasStrongTMPWith_iff_res [DecidableEq G] {X : MulSubshift A G} {M : Finset G} :
    HasStrongTMPWith X M ↔ ∀ (F : Finset G) {x y : G → A}, x ∈ X → y ∈ X →
      res ((F * M) \ F) x = res ((F * M) \ F) y → splice F x y ∈ X := by
  refine ⟨fun h F x y hx hy hres ↦ h F hx hy fun g hgF hgnot ↦ ?_,
    fun h F x y hx hy hpt ↦ h F hx hy (funext fun t ↦ ?_)⟩
  · rcases hgF with ⟨f, hf, m, hm, rfl⟩
    exact congrFun hres ⟨f * m, Finset.mem_sdiff.mpr ⟨Finset.mul_mem_mul hf hm, hgnot⟩⟩
  · obtain ⟨htFM, htnot⟩ := Finset.mem_sdiff.mp t.2
    rcases Finset.mem_mul.mp htFM with ⟨f, hf, m, hm, hfm⟩
    exact hpt t.1 ⟨f, hf, m, hm, hfm⟩ htnot

/-- Monotonicity of `HasStrongTMPWith` in the memory constant `M`. -/
theorem HasStrongTMPWith.mono {X : MulSubshift A G} {M₁ M₂ : Finset G}
    (h : HasStrongTMPWith X M₁) (hsub : M₁ ⊆ M₂) : HasStrongTMPWith X M₂ :=
  fun F _ _ hx hy hpt ↦ h F hx hy fun g ⟨f, hf, m, hm, hfm⟩ hgF ↦
    hpt g ⟨f, hf, m, hsub hm, hfm⟩ hgF

/-- A subshift `X` satisfies the **strong topological Markov property** if it admits a finite
memory constant `M : Finset G`. -/
@[nolint defsWithUnderscore]
def HasStrongTMP (X : MulSubshift A G) : Prop :=
  ∃ M : Finset G, HasStrongTMPWith X M

/-- Definitional expansion of `HasStrongTMP`. -/
theorem hasStrongTMP_def (X : MulSubshift A G) :
    HasStrongTMP X = ∃ M : Finset G, HasStrongTMPWith X M := (rfl)

/-- Logical characterization of `HasStrongTMP`. -/
@[simp]
theorem hasStrongTMP_iff {X : MulSubshift A G} :
    HasStrongTMP X ↔ ∃ M : Finset G, HasStrongTMPWith X M := Iff.rfl

/-- Every subshift of finite type satisfies the strong topological Markov property. -/
theorem IsOfFiniteType.hasStrongTMP [DiscreteTopology A] [Inhabited A] {X : MulSubshift A G}
    (hX : X.IsOfFiniteType) : HasStrongTMP X := by
  classical
  obtain ⟨W, F₀, hFW, rfl⟩ := hX.exists_hasWindow
  refine ⟨W⁻¹ * W, fun F x y hx hy hpt ↦ MulSubshift.mem_ofForbidden_iff.mpr fun p hp g hoc ↦ ?_⟩
  by_cases hhit : ∃ w₁ ∈ p.support, g * w₁ ∈ F
  · obtain ⟨w₁, hw₁, hgw₁⟩ := hhit
    refine MulSubshift.mem_ofForbidden_iff.mp hx p hp g
      (Pattern.mulOccursInAt_iff.mpr fun w hw ↦ ?_)
    have hgw := Pattern.mulOccursInAt_iff.mp hoc w hw
    by_cases hmem : g * w ∈ F
    · rwa [splice_apply_of_mem x y hmem] at hgw
    · rw [splice_apply_of_notMem x y hmem] at hgw
      have hw₁_inv : w₁⁻¹ ∈ W⁻¹ := Finset.mem_inv.mpr (by simpa using hFW p hp hw₁)
      have hm : w₁⁻¹ * w ∈ W⁻¹ * W := Finset.mul_mem_mul hw₁_inv (hFW p hp hw)
      have heq := hpt (g * w) ⟨g * w₁, hgw₁, w₁⁻¹ * w, hm, by group⟩ hmem
      exact heq.trans hgw
  · push Not at hhit
    refine MulSubshift.mem_ofForbidden_iff.mp hy p hp g
      (Pattern.mulOccursInAt_iff.mpr fun w hw ↦ ?_)
    have hgw := Pattern.mulOccursInAt_iff.mp hoc w hw
    rwa [splice_apply_of_notMem x y (hhit w hw)] at hgw

end StrongTMP

end Papers.arxiv_2501_14463

