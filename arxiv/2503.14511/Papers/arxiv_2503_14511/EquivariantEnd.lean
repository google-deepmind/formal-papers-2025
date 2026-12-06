module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón H. Ruiz-Medina, Victor M. Lara-Gómez,
   "Green relations over finite monoids of $G$-equivariant functions", arXiv:2503.14511v1,
   https://arxiv.org/abs/2503.14511v1. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Fintype.OfMap
public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Fintype.Sets
public import Mathlib.GroupTheory.GroupAction.Basic
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.GroupTheory.GroupAction.Hom
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.Order.Setoid.Basic
public import TauCeti.GroupTheory.GroupAction.Hom
public import PaperLib.GroupTheory.Semigroup.GreenRelations

import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Sum
import Mathlib.Logic.Equiv.Set
import Mathlib.Logic.Equiv.Sum

/-!
# Green's Relations and Equivariant Endomorphisms: Preliminaries

This module formalizes the foundational definitions and preliminary results on the monoid
$\mathrm{End}_G(X)$ of $G$-equivariant self-maps of a $G$-set $X$ under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_14511.EquivariantEnd`: the monoid $\mathrm{End}_G(X)$ of $G$-equivariant
  endomorphisms of `X`, with `FunLike`, `MulActionHomClass`, `Monoid`, `Fintype`, `DecidableEq`,
  `EquivariantEnd.equivSubtype`, `EquivariantEnd.isUnit_iff_bijective`,
  `EquivariantEnd.constOfMemFixedPoints`, and Green's relation bridges
  `EquivariantEnd.greenL_iff`, `EquivariantEnd.greenR_iff`, `EquivariantEnd.greenH_iff`, and
  `EquivariantEnd.greenD_iff`.
- `Papers.arxiv_2503_14511.conjSubgroup`, `Papers.arxiv_2503_14511.conjSubgroup_one`,
  `Papers.arxiv_2503_14511.conjSubgroup_mul`, `Papers.arxiv_2503_14511.stabilizer_smul_eq`,
  `Papers.arxiv_2503_14511.nConjugacyClass`, `Papers.arxiv_2503_14511.conjClass`,
  `Papers.arxiv_2503_14511.stabilizerStratum`, `Papers.arxiv_2503_14511.conjClassStratum`, and
  `Papers.arxiv_2503_14511.mapKernel`: subgroup conjugation $g^{-1} K g$, $N$-conjugacy classes
  $[K]_N$, conjugacy classes $[H]$, stabilizer strata $\mathcal{B}_H$ and $\mathcal{B}_{[H]}$, and
  map kernel pairs.
- `Papers.arxiv_2503_14511.exists_equivariantEnd_apply_eq_iff`,
  `Papers.arxiv_2503_14511.exists_bijective_equivariantEnd_apply_eq_iff`, and
  `Papers.arxiv_2503_14511.exists_unit_equivariantEnd_apply_eq_iff`: existence of (bijective)
  $G$-equivariant endomorphisms mapping `x` to `y` via stabilizer inclusion and equality.
- `Papers.arxiv_2503_14511.const_equivariant_iff_stabilizer_eq_top`: characterization of
  $G$-equivariant constant maps via fixed points.
- `Papers.arxiv_2503_14511.stabilizer_apply_eq_of_greenL`,
  `Papers.arxiv_2503_14511.greenL_of_const`, and
  `Papers.arxiv_2503_14511.eq_of_greenR_of_const`: stabilizer invariance under
  $\mathcal{L}$-equivalence and Green classes of constant maps.
- `Papers.arxiv_2503_14511.rangeSubMulAction`,
  `Papers.arxiv_2503_14511.stabilizer_eq_of_injective_subMulAction`, and
  `Papers.arxiv_2503_14511.exists_bijective_extension_of_subMulAction`: bijective extension of
  injective $G$-equivariant maps from invariant subsets of a finite $G$-set.
- `Papers.arxiv_2503_14511.greenL_iff_ker_eq`,
  `Papers.arxiv_2503_14511.greenL_iff_mapKernel_eq`,
  `Papers.arxiv_2503_14511.range_eq_of_greenR`,
  `Papers.arxiv_2503_14511.exists_range_eq_and_not_greenR`,
  `Papers.arxiv_2503_14511.smul_mem_mapKernel_of_apply_eq`, and
  `Papers.arxiv_2503_14511.smul_mem_mapKernel_of_inv_mul_mem_stabilizer`: kernel and image
  properties of Green's $\mathcal{L}$- and $\mathcal{R}$-relations in $\mathrm{End}_G(X)$.

## Source correspondence

- `main.tex` (`arXiv:2503.14511v1`), Sections 1 and 2:
  - Section 1: definitions of $\mathrm{End}_G(X)$, $\mathrm{Aut}_G(X)$, $[H]$, $\mathcal{B}_H$,
    $\mathcal{B}_{[H]}$, $\ker(f)$, Green's relations, Lemma 1
    (`exists_equivariantEnd_apply_eq_iff`, `exists_bijective_equivariantEnd_apply_eq_iff`),
    Proposition 2 (`const_equivariant_iff_stabilizer_eq_top`), and Proposition 4
    (`stabilizer_apply_eq_of_greenL`).
  - Section 2: Lemma 5 (`greenL_of_const`), Lemma 6 (`eq_of_greenR_of_const`), Lemma 7
    (`exists_bijective_extension_of_subMulAction`, making explicit the paper's standing
    finiteness assumption on `X`), Theorem 8 (`greenL_iff_ker_eq`, `greenL_iff_mapKernel_eq`),
    Lemma 9 (`range_eq_of_greenR`), Remark 10 and Example 11 (`exists_range_eq_and_not_greenR`), and
    Lemma 12 (`smul_mem_mapKernel_of_apply_eq`, `smul_mem_mapKernel_of_inv_mul_mem_stabilizer`).
-/

@[expose] public section

namespace Papers.arxiv_2503_14511

/-- The monoid of `G`-equivariant endomorphisms of a `G`-set `X` under composition. -/
def EquivariantEnd (G : Type*) (X : Type*) [SMul G X] : Type _ :=
  X →[G] X

namespace EquivariantEnd

section Basic

variable {G X : Type*} [SMul G X]

/-- `FunLike` instance viewing `EquivariantEnd G X` as functions `X → X`. -/
instance : FunLike (EquivariantEnd G X) X X where
  coe f := MulActionHom.toFun f
  coe_injective f g h := by
    cases f
    cases g
    congr

/-- `MulActionHomClass` instance witnessing `G`-equivariance of `EquivariantEnd G X`. -/
instance : MulActionHomClass (EquivariantEnd G X) G X X where
  map_smulₛₗ f g x := MulActionHom.map_smul' f g x

/-- Extensionality for `G`-equivariant endomorphisms. -/
@[ext]
theorem ext {f g : EquivariantEnd G X} (h : ∀ x, f x = g x) : f = g :=
  DFunLike.ext f g h

/-- Monoid structure on `EquivariantEnd G X` given by function composition and identity. -/
instance : Monoid (EquivariantEnd G X) where
  mul f g := MulActionHom.comp f g
  mul_assoc _ _ _ := rfl
  one := MulActionHom.id G
  one_mul _ := rfl
  mul_one _ := rfl

/-- `Inhabited` instance for `EquivariantEnd G X` given by the identity endomorphism. -/
instance : Inhabited (EquivariantEnd G X) :=
  ⟨1⟩

/-- Construct a `G`-equivariant endomorphism from a map commuting with the `G`-action. -/
def mk (f : X → X) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) : EquivariantEnd G X :=
  ⟨f, hf⟩

/-- Evaluation of `EquivariantEnd.mk` at a point. -/
@[simp]
theorem mk_apply (f : X → X) (hf : ∀ (g : G) (x : X), f (g • x) = g • f x) (x : X) :
    EquivariantEnd.mk f hf x = f x :=
  rfl

/-- Evaluation of the identity endomorphism at a point. -/
@[simp]
theorem one_apply (x : X) : (1 : EquivariantEnd G X) x = x :=
  rfl

/-- Evaluation of a product (composition) of endomorphisms at a point. -/
@[simp]
theorem mul_apply (f g : EquivariantEnd G X) (x : X) : (f * g) x = f (g x) :=
  rfl

/-- Equivariance of an element of `EquivariantEnd G X`. -/
protected theorem map_smul (f : EquivariantEnd G X) (g : G) (x : X) : f (g • x) = g • f x :=
  _root_.map_smul f g x

/-- Equivalence between `EquivariantEnd G X` and the subtype of `G`-equivariant self-maps. -/
def equivSubtype :
    EquivariantEnd G X ≃ {f : X → X // ∀ (g : G) (x : X), f (g • x) = g • f x} where
  toFun f := ⟨f, f.map_smul⟩
  invFun f := EquivariantEnd.mk f.1 f.2
  left_inv _ := ext fun _ ↦ rfl
  right_inv _ := Subtype.ext rfl

/-- `Fintype` instance on `EquivariantEnd G X` when `G` and `X` are finite with decidable
equality on `X`. -/
instance [Fintype G] [Fintype X] [DecidableEq X] : Fintype (EquivariantEnd G X) :=
  Fintype.ofEquiv _ equivSubtype.symm

/-- `DecidableEq` instance on `EquivariantEnd G X` when `X` is finite with decidable equality. -/
instance [Fintype X] [DecidableEq X] : DecidableEq (EquivariantEnd G X) :=
  fun f g ↦ decidable_of_iff (∀ x, f x = g x) DFunLike.ext_iff.symm

/-- An element of `EquivariantEnd G X` is a unit if and only if its underlying map is bijective. -/
theorem isUnit_iff_bijective {f : EquivariantEnd G X} : IsUnit f ↔ Function.Bijective f := by
  refine ⟨fun ⟨u, hu⟩ ↦ ?_, fun hf ↦ ?_⟩
  · subst hu
    refine Function.bijective_iff_has_inverse.mpr ⟨(↑u⁻¹ : EquivariantEnd G X), ?_, ?_⟩
    · intro x
      rw [← mul_apply, u.inv_mul, one_apply]
    · intro x
      rw [← mul_apply, u.mul_inv, one_apply]
  · classical
    let e := Equiv.ofBijective f hf
    have he_smul : ∀ (g : G) (y : X), e.symm (g • y) = g • e.symm y := by
      intro g y
      apply hf.injective
      rw [f.map_smul]
      exact (e.apply_symm_apply (g • y)).trans
        (congrArg (g • ·) (e.apply_symm_apply y).symm)
    let finv : EquivariantEnd G X := EquivariantEnd.mk e.symm he_smul
    refine ⟨⟨f, finv, ?_, ?_⟩, rfl⟩
    · ext x
      exact e.apply_symm_apply x
    · ext x
      exact e.symm_apply_apply x

end Basic

section FixedPointAndGreen

/-- The constant `G`-equivariant endomorphism taking every point of `X` to a fixed point `c`. -/
def constOfMemFixedPoints {G X : Type*} [Monoid G] [MulAction G X] {c : X}
    (hc : c ∈ MulAction.fixedPoints G X) : EquivariantEnd G X :=
  MulActionHom.constOfMemFixedPoints hc

/-- Evaluation of `EquivariantEnd.constOfMemFixedPoints` at any point returns `c`. -/
@[simp]
theorem constOfMemFixedPoints_apply {G X : Type*} [Monoid G] [MulAction G X] {c : X}
    (hc : c ∈ MulAction.fixedPoints G X) (x : X) :
    constOfMemFixedPoints hc x = c :=
  MulActionHom.constOfMemFixedPoints_apply hc x

variable {G X : Type*} [SMul G X]

/-- Characterization of `Semigroup.GreenL` on `EquivariantEnd G X` via left multiples. -/
theorem greenL_iff {f g : EquivariantEnd G X} :
    Semigroup.GreenL f g ↔
      (∃ u : EquivariantEnd G X, u * g = f) ∧ ∃ v : EquivariantEnd G X, v * f = g :=
  Semigroup.greenL_monoid_iff

/-- Characterization of `Semigroup.GreenR` on `EquivariantEnd G X` via right multiples. -/
theorem greenR_iff {f g : EquivariantEnd G X} :
    Semigroup.GreenR f g ↔
      (∃ u : EquivariantEnd G X, g * u = f) ∧ ∃ v : EquivariantEnd G X, f * v = g :=
  Semigroup.greenR_monoid_iff

/-- Characterization of `Semigroup.GreenH` on `EquivariantEnd G X` as `GreenL ∧ GreenR`. -/
theorem greenH_iff {f g : EquivariantEnd G X} :
    Semigroup.GreenH f g ↔ Semigroup.GreenL f g ∧ Semigroup.GreenR f g :=
  Semigroup.greenH_iff

/-- Characterization of `Semigroup.GreenD` on `EquivariantEnd G X` via relational composition. -/
theorem greenD_iff {f g : EquivariantEnd G X} :
    Semigroup.GreenD f g ↔
      ∃ h : EquivariantEnd G X, Semigroup.GreenL f h ∧ Semigroup.GreenR h g :=
  Semigroup.greenD_iff

end FixedPointAndGreen

end EquivariantEnd

section ConjugacyAndKernels

/-- The conjugate subgroup `g⁻¹ K g` of `K ≤ G` by `g : G`. -/
def conjSubgroup {G : Type*} [Group G] (g : G) (K : Subgroup G) : Subgroup G :=
  Subgroup.map (MulAut.conj g⁻¹).toMonoidHom K

/-- Membership characterization for `conjSubgroup`. -/
@[simp]
theorem mem_conjSubgroup_iff {G : Type*} [Group G] (g : G) (K : Subgroup G) (x : G) :
    x ∈ conjSubgroup g K ↔ g * x * g⁻¹ ∈ K := by
  rw [conjSubgroup, Subgroup.mem_map_equiv]
  simp

/-- Conjugation by `1 : G` leaves a subgroup unchanged. -/
@[simp]
theorem conjSubgroup_one {G : Type*} [Group G] (K : Subgroup G) :
    conjSubgroup (1 : G) K = K := by
  ext x
  simp

/-- Conjugation by a product `g * h` satisfies `(g * h)⁻¹ K (g * h) = h⁻¹ (g⁻¹ K g) h`. -/
@[simp]
theorem conjSubgroup_mul {G : Type*} [Group G] (g h : G) (K : Subgroup G) :
    conjSubgroup (g * h) K = conjSubgroup h (conjSubgroup g K) := by
  ext x
  simp [mul_assoc]

/-- The stabilizer of `g • x` is `g (stabilizer G x) g⁻¹ = conjSubgroup g⁻¹ (stabilizer G x)`. -/
theorem stabilizer_smul_eq {G X : Type*} [Group G] [MulAction G X] (g : G) (x : X) :
    MulAction.stabilizer G (g • x) = conjSubgroup g⁻¹ (MulAction.stabilizer G x) := by
  ext h
  simp only [MulAction.mem_stabilizer_iff, mem_conjSubgroup_iff, inv_inv]
  rw [mul_smul, mul_smul, inv_smul_eq_iff]

/-- The `N`-conjugacy class `{n⁻¹ K n | n ∈ N}` of a subgroup `K ≤ G` with respect to `N ⊆ G`. -/
def nConjugacyClass {G : Type*} [Group G] (N : Set G) (K : Subgroup G) : Set (Subgroup G) :=
  {L | ∃ n ∈ N, L = conjSubgroup n K}

/-- Membership characterization for `nConjugacyClass`. -/
@[simp]
theorem mem_nConjugacyClass_iff {G : Type*} [Group G] (N : Set G) (K L : Subgroup G) :
    L ∈ nConjugacyClass N K ↔ ∃ n ∈ N, L = conjSubgroup n K :=
  Iff.rfl

/-- Equality of `N`-conjugacy classes when `N` is a subgroup of `G`. -/
theorem nConjugacyClass_eq_iff {G : Type*} [Group G] (N : Subgroup G) {H K : Subgroup G} :
    nConjugacyClass (N : Set G) H = nConjugacyClass (N : Set G) K ↔
      H ∈ nConjugacyClass (N : Set G) K := by
  constructor
  · intro h
    rw [← h]
    exact ⟨1, N.one_mem, (conjSubgroup_one H).symm⟩
  · rintro ⟨n, hn, rfl⟩
    ext L
    simp only [mem_nConjugacyClass_iff, SetLike.mem_coe]
    refine ⟨fun ⟨m, hm, hL⟩ ↦ ⟨n * m, N.mul_mem hn hm, ?_⟩,
      fun ⟨m, hm, hL⟩ ↦ ⟨n⁻¹ * m, N.mul_mem (N.inv_mem hn) hm, ?_⟩⟩
    · rw [hL, conjSubgroup_mul]
    · rw [hL, ← conjSubgroup_mul, mul_inv_cancel_left]

/-- The conjugacy class `{g⁻¹ H g | g ∈ G}` of a subgroup `H ≤ G`. -/
def conjClass {G : Type*} [Group G] (H : Subgroup G) : Set (Subgroup G) :=
  nConjugacyClass Set.univ H

/-- Membership characterization for `conjClass`. -/
@[simp]
theorem mem_conjClass_iff {G : Type*} [Group G] (H K : Subgroup G) :
    K ∈ conjClass H ↔ ∃ g : G, K = conjSubgroup g H := by
  simp [conjClass]

/-- Equality of conjugacy classes of subgroups in `G`. -/
theorem conjClass_eq_iff {G : Type*} [Group G] {H K : Subgroup G} :
    conjClass H = conjClass K ↔ ∃ g : G, H = conjSubgroup g K := by
  simpa [conjClass] using nConjugacyClass_eq_iff (⊤ : Subgroup G) (H := H) (K := K)

/-- The stabilizer stratum `{x ∈ X | G_x = H}` for a subgroup `H ≤ G`. -/
def stabilizerStratum (G X : Type*) [Group G] [MulAction G X] (H : Subgroup G) : Set X :=
  {x | MulAction.stabilizer G x = H}

/-- Membership characterization for `stabilizerStratum`. -/
@[simp]
theorem mem_stabilizerStratum_iff {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (x : X) :
    x ∈ stabilizerStratum G X H ↔ MulAction.stabilizer G x = H :=
  Iff.rfl

/-- The conjugacy-class stabilizer stratum `{x ∈ X | [G_x] = [H]}` for a subgroup `H ≤ G`. -/
def conjClassStratum (G X : Type*) [Group G] [MulAction G X] (H : Subgroup G) : Set X :=
  {x | conjClass (MulAction.stabilizer G x) = conjClass H}

/-- Membership characterization for `conjClassStratum`. -/
@[simp]
theorem mem_conjClassStratum_iff {G X : Type*} [Group G] [MulAction G X]
    (H : Subgroup G) (x : X) :
    x ∈ conjClassStratum G X H ↔ conjClass (MulAction.stabilizer G x) = conjClass H :=
  Iff.rfl

/-- The kernel pair `{(x, y) ∈ X × X | f x = f y}` of a function `f : X → Y`. -/
def mapKernel {X Y : Type*} (f : X → Y) : Set (X × X) :=
  {p | f p.1 = f p.2}

/-- Membership characterization for `mapKernel`. -/
@[simp, grind =]
theorem mem_mapKernel_iff {X Y : Type*} (f : X → Y) (p : X × X) :
    p ∈ mapKernel f ↔ f p.1 = f p.2 :=
  Iff.rfl

/-- Equality of `mapKernel` sets is equivalent to equality of `Setoid.ker` relations. -/
theorem mapKernel_eq_iff_ker_eq {X Y Z : Type*} (f : X → Y) (g : X → Z) :
    mapKernel f = mapKernel g ↔ Setoid.ker f = Setoid.ker g := by
  simp only [Set.ext_iff, Prod.forall, mem_mapKernel_iff, Setoid.ext_iff, Setoid.ker_def]

end ConjugacyAndKernels

section SectionOneAndTwo

private lemma smul_eq_smul_of_stabilizer_le {G X : Type*} [Group G] [MulAction G X]
    {x y : X} (h : MulAction.stabilizer G x ≤ MulAction.stabilizer G y)
    {g k : G} (hgk : k • x = g • x) : k • y = g • y := by
  have hmem : g⁻¹ * k ∈ MulAction.stabilizer G x := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, hgk, inv_smul_smul]
  have hy := MulAction.mem_stabilizer_iff.mp (h hmem)
  rwa [mul_smul, inv_smul_eq_iff] at hy

private lemma smul_mem_orbit_iff {G X : Type*} [Group G] [MulAction G X]
    (g : G) (x y : X) : g • y ∈ MulAction.orbit G x ↔ y ∈ MulAction.orbit G x := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨g⁻¹ * k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨g * k, ?_⟩⟩
  · dsimp only at hk ⊢
    rw [mul_smul, hk, inv_smul_smul]
  · dsimp only at hk ⊢
    rw [mul_smul, hk]

private lemma mk_orbitRel_smul {G X : Type*} [Group G] [MulAction G X] (g : G) (x : X) :
    Quotient.mk (MulAction.orbitRel G X) (g • x) =
      Quotient.mk (MulAction.orbitRel G X) x :=
  Quotient.sound (MulAction.orbitRel_apply.mpr (MulAction.mem_orbit x g))

/-- Existence of a `G`-equivariant endomorphism carrying `x` to `y` is equivalent to
`stabilizer G x ≤ stabilizer G y`. -/
theorem exists_equivariantEnd_apply_eq_iff {G X : Type*} [Group G] [MulAction G X] {x y : X} :
    (∃ τ : EquivariantEnd G X, τ x = y) ↔ MulAction.stabilizer G x ≤ MulAction.stabilizer G y := by
  refine ⟨fun ⟨τ, hτ⟩ g hg ↦ ?_, fun h ↦ ?_⟩
  · rw [MulAction.mem_stabilizer_iff, ← hτ, ← τ.map_smul, MulAction.mem_stabilizer_iff.mp hg]
  · classical
    let τFun : X → X := fun z ↦
      if hz : z ∈ MulAction.orbit G x then Classical.choose hz • y else z
    have h_orbit : ∀ g : G, τFun (g • x) = g • y := by
      intro g
      have hg : g • x ∈ MulAction.orbit G x := ⟨g, rfl⟩
      dsimp only [τFun]
      rw [dite_eq_left hg]
      exact smul_eq_smul_of_stabilizer_le h (Classical.choose_spec hg)
    have h_smul : ∀ (g : G) (z : X), τFun (g • z) = g • τFun z := by
      intro g z
      by_cases hz : z ∈ MulAction.orbit G x
      · obtain ⟨k, rfl⟩ := hz
        dsimp only
        rw [← mul_smul, h_orbit (g * k), h_orbit k, mul_smul]
      · have hgz : g • z ∉ MulAction.orbit G x := by
          rwa [smul_mem_orbit_iff]
        dsimp only [τFun]
        rw [dite_eq_right hgz, dite_eq_right hz]
    refine ⟨EquivariantEnd.mk τFun h_smul, ?_⟩
    change τFun x = y
    simpa only [one_smul] using h_orbit 1

/-- Existence of a bijective `G`-equivariant endomorphism carrying `x` to `y` is equivalent to
`stabilizer G x = stabilizer G y`. -/
theorem exists_bijective_equivariantEnd_apply_eq_iff {G X : Type*} [Group G] [MulAction G X]
    {x y : X} :
    (∃ σ : EquivariantEnd G X, Function.Bijective σ ∧ σ x = y) ↔
      MulAction.stabilizer G x = MulAction.stabilizer G y := by
  refine ⟨fun ⟨σ, hbij, hσ⟩ ↦ le_antisymm ?_ ?_, fun hstab ↦ ?_⟩
  · exact exists_equivariantEnd_apply_eq_iff.mp ⟨σ, hσ⟩
  · obtain ⟨τ, hτ⟩ := (EquivariantEnd.isUnit_iff_bijective.mpr hbij).exists_left_inv
    refine exists_equivariantEnd_apply_eq_iff.mp ⟨τ, ?_⟩
    rw [← hσ, ← EquivariantEnd.mul_apply, hτ, EquivariantEnd.one_apply]
  · classical
    let σFun : X → X := fun z ↦
      if hz : z ∈ MulAction.orbit G x then Classical.choose hz • y
      else if hz' : z ∈ MulAction.orbit G y then Classical.choose hz' • x
      else z
    let τFun : X → X := fun w ↦
      if hw : w ∈ MulAction.orbit G y then Classical.choose hw • x
      else if hw' : w ∈ MulAction.orbit G x then Classical.choose hw' • y
      else w
    have hσ_x : ∀ g : G, σFun (g • x) = g • y := by
      intro g
      have hg : g • x ∈ MulAction.orbit G x := ⟨g, rfl⟩
      dsimp only [σFun]
      rw [dite_eq_left hg]
      exact smul_eq_smul_of_stabilizer_le hstab.le (Classical.choose_spec hg)
    have hσ_y : ∀ g : G, g • y ∉ MulAction.orbit G x → σFun (g • y) = g • x := by
      intro g hnot
      have hg : g • y ∈ MulAction.orbit G y := ⟨g, rfl⟩
      dsimp only [σFun]
      rw [dite_eq_right hnot, dite_eq_left hg]
      exact smul_eq_smul_of_stabilizer_le hstab.symm.le (Classical.choose_spec hg)
    have hτ_y : ∀ g : G, τFun (g • y) = g • x := by
      intro g
      have hg : g • y ∈ MulAction.orbit G y := ⟨g, rfl⟩
      dsimp only [τFun]
      rw [dite_eq_left hg]
      exact smul_eq_smul_of_stabilizer_le hstab.symm.le (Classical.choose_spec hg)
    have hτ_x : ∀ g : G, g • x ∉ MulAction.orbit G y → τFun (g • x) = g • y := by
      intro g hnot
      have hg : g • x ∈ MulAction.orbit G x := ⟨g, rfl⟩
      dsimp only [τFun]
      rw [dite_eq_right hnot, dite_eq_left hg]
      exact smul_eq_smul_of_stabilizer_le hstab.le (Classical.choose_spec hg)
    have h_smul : ∀ (g : G) (z : X), σFun (g • z) = g • σFun z := by
      intro g z
      by_cases hzx : z ∈ MulAction.orbit G x
      · obtain ⟨k, rfl⟩ := hzx
        dsimp only
        rw [← mul_smul, hσ_x (g * k), hσ_x k, mul_smul]
      · by_cases hzy : z ∈ MulAction.orbit G y
        · obtain ⟨k, rfl⟩ := hzy
          dsimp only
          have hnot : (g * k) • y ∉ MulAction.orbit G x := by
            rw [mul_smul, smul_mem_orbit_iff]
            exact hzx
          rw [← mul_smul, hσ_y (g * k) hnot, hσ_y k hzx, mul_smul]
        · have hgx : g • z ∉ MulAction.orbit G x := by rwa [smul_mem_orbit_iff]
          have hgy : g • z ∉ MulAction.orbit G y := by rwa [smul_mem_orbit_iff]
          dsimp only [σFun]
          rw [dite_eq_right hgx, dite_eq_right hgy, dite_eq_right hzx, dite_eq_right hzy]
    have h_left : Function.LeftInverse τFun σFun := by
      intro z
      by_cases hzx : z ∈ MulAction.orbit G x
      · obtain ⟨g, rfl⟩ := hzx
        dsimp only
        rw [hσ_x g, hτ_y g]
      · by_cases hzy : z ∈ MulAction.orbit G y
        · obtain ⟨g, rfl⟩ := hzy
          dsimp only
          have hnot : g • x ∉ MulAction.orbit G y := by
            intro hmem
            have heq := (MulAction.orbit_eq_iff.mpr hmem).symm.trans
              (MulAction.orbit_smul g x)
            exact hzx (heq ▸ ⟨g, rfl⟩)
          rw [hσ_y g hzx, hτ_x g hnot]
        · dsimp only [σFun, τFun]
          rw [dite_eq_right hzx, dite_eq_right hzy, dite_eq_right hzy, dite_eq_right hzx]
    have h_right : Function.RightInverse τFun σFun := by
      intro w
      by_cases hwy : w ∈ MulAction.orbit G y
      · obtain ⟨g, rfl⟩ := hwy
        dsimp only
        rw [hτ_y g, hσ_x g]
      · by_cases hwx : w ∈ MulAction.orbit G x
        · obtain ⟨g, rfl⟩ := hwx
          dsimp only
          have hnot : g • y ∉ MulAction.orbit G x := by
            intro hmem
            have heq := (MulAction.orbit_eq_iff.mpr hmem).symm.trans
              (MulAction.orbit_smul g y)
            exact hwy (heq ▸ ⟨g, rfl⟩)
          rw [hτ_x g hwy, hσ_y g hnot]
        · dsimp only [τFun, σFun]
          rw [dite_eq_right hwy, dite_eq_right hwx, dite_eq_right hwx, dite_eq_right hwy]
    refine ⟨EquivariantEnd.mk σFun h_smul,
      Function.bijective_iff_has_inverse.mpr ⟨τFun, h_left, h_right⟩, ?_⟩
    change σFun x = y
    simpa only [one_smul] using hσ_x 1

/-- Existence of a unit in `EquivariantEnd G X` carrying `x` to `y` is equivalent to
`stabilizer G x = stabilizer G y`. -/
theorem exists_unit_equivariantEnd_apply_eq_iff {G X : Type*} [Group G] [MulAction G X]
    {x y : X} :
    (∃ σ : (EquivariantEnd G X)ˣ, (σ : EquivariantEnd G X) x = y) ↔
      MulAction.stabilizer G x = MulAction.stabilizer G y := by
  rw [← exists_bijective_equivariantEnd_apply_eq_iff]
  refine ⟨fun ⟨σ, hσ⟩ ↦ ⟨σ, EquivariantEnd.isUnit_iff_bijective.mp ⟨σ, rfl⟩, hσ⟩,
    fun ⟨σ, hbij, hσ⟩ ↦ ?_⟩
  obtain ⟨u, rfl⟩ := EquivariantEnd.isUnit_iff_bijective.mpr hbij
  exact ⟨u, hσ⟩

/-- A constant function `t ↦ c` is `G`-equivariant if and only if `stabilizer G c = ⊤`. -/
theorem const_equivariant_iff_stabilizer_eq_top {G X : Type*} [Group G] [MulAction G X] {c : X} :
    (∀ (g : G) (t : X), (fun _ : X ↦ c) (g • t) = g • (fun _ : X ↦ c) t) ↔
      MulAction.stabilizer G c = ⊤ := by
  simp only [Subgroup.eq_top_iff', MulAction.mem_stabilizer_iff]
  exact ⟨fun h g ↦ (h g c).symm, fun h g _ ↦ (h g).symm⟩

/-- If `τ` and `η` are `GreenL`-related in `EquivariantEnd G X`, then `τ x` and `η x` have the
same stabilizer for every `x : X`. -/
theorem stabilizer_apply_eq_of_greenL {G X : Type*} [Group G] [MulAction G X]
    {τ η : EquivariantEnd G X} (h : Semigroup.GreenL τ η) (x : X) :
    MulAction.stabilizer G (τ x) = MulAction.stabilizer G (η x) := by
  obtain ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩ := EquivariantEnd.greenL_iff.mp h
  refine le_antisymm ?_ ?_
  · exact exists_equivariantEnd_apply_eq_iff.mp ⟨m₂, by rw [← EquivariantEnd.mul_apply, hm₂]⟩
  · exact exists_equivariantEnd_apply_eq_iff.mp ⟨m₁, by rw [← EquivariantEnd.mul_apply, hm₁]⟩

/-- Any two constant `G`-equivariant endomorphisms are `GreenL`-related. -/
theorem greenL_of_const {G X : Type*} [Group G] [MulAction G X] {f g : EquivariantEnd G X}
    (hf : ∀ x y : X, f x = f y) (hg : ∀ x y : X, g x = g y) : Semigroup.GreenL f g := by
  rcases isEmpty_or_nonempty X with hEmpty | hx
  · have hfg : f = g := EquivariantEnd.ext fun x ↦ hEmpty.elim x
    subst hfg
    exact Semigroup.GreenL.refl f
  · obtain ⟨x₀⟩ := hx
    have hfc : f x₀ ∈ MulAction.fixedPoints G X := by
      intro k
      rw [← f.map_smul, hf (k • x₀) x₀]
    have hgc : g x₀ ∈ MulAction.fixedPoints G X := by
      intro k
      rw [← g.map_smul, hg (k • x₀) x₀]
    refine EquivariantEnd.greenL_iff.mpr ⟨⟨EquivariantEnd.constOfMemFixedPoints hfc, ?_⟩,
      ⟨EquivariantEnd.constOfMemFixedPoints hgc, ?_⟩⟩
    · ext x
      simp [hf x₀ x]
    · ext x
      simp [hg x₀ x]

/-- The `GreenR`-class of a constant `G`-equivariant endomorphism is a singleton. -/
theorem eq_of_greenR_of_const {G X : Type*} [SMul G X] {f g : EquivariantEnd G X}
    (hf : ∀ x y : X, f x = f y) (h : Semigroup.GreenR f g) : f = g := by
  obtain ⟨_, ⟨m, hm⟩⟩ := EquivariantEnd.greenR_iff.mp h
  ext t
  rw [← hm, EquivariantEnd.mul_apply, hf t (m t)]

/-- The range of a `G`-equivariant endomorphism as a `SubMulAction G X`. -/
def rangeSubMulAction {G X : Type*} [SMul G X] (f : EquivariantEnd G X) : SubMulAction G X where
  carrier := Set.range f
  smul_mem' := by
    rintro g _ ⟨x, rfl⟩
    exact ⟨g • x, f.map_smul g x⟩

/-- Membership characterization for `rangeSubMulAction`. -/
@[simp]
theorem mem_rangeSubMulAction_iff {G X : Type*} [SMul G X] (f : EquivariantEnd G X) (y : X) :
    y ∈ rangeSubMulAction f ↔ y ∈ Set.range f :=
  Iff.rfl

/-- Coercion of `rangeSubMulAction f` to `Set X` is `Set.range f`. -/
@[simp]
theorem coe_rangeSubMulAction {G X : Type*} [SMul G X] (f : EquivariantEnd G X) :
    (rangeSubMulAction f : Set X) = Set.range f :=
  rfl

/-- An injective `G`-equivariant map from a `SubMulAction G X` to `X` preserves stabilizers. -/
theorem stabilizer_eq_of_injective_subMulAction {G X : Type*} [Group G] [MulAction G X]
    {Y : SubMulAction G X} {f : Y →[G] X} (hf : Function.Injective f) (y : Y) :
    MulAction.stabilizer G (f y) = MulAction.stabilizer G (y : X) := by
  ext g
  rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff, ← SubMulAction.val_smul,
    ← Subtype.ext_iff, ← hf.eq_iff, map_smul]

private lemma extendSubtypeEquiv {α : Type*} [Finite α]
    (s : Set α) (f : s → α) (hf : Function.Injective f) :
    ∃ e : α ≃ α, ∀ x : s, e x = f x := by
  classical
  have hfin : Fintype α := Fintype.ofFinite α
  let e₁ : s ≃ Set.range f := Equiv.ofInjective f hf
  have hcard : Fintype.card (sᶜ : Set α) = Fintype.card ((Set.range f)ᶜ : Set α) := by
    have h1 := Fintype.card_congr (Equiv.Set.sumCompl s)
    have h2 := Fintype.card_congr (Equiv.Set.sumCompl (Set.range f))
    have h3 := Fintype.card_congr e₁
    simp only [Fintype.card_sum] at h1 h2
    omega
  let e₂ : (sᶜ : Set α) ≃ ((Set.range f)ᶜ : Set α) := Fintype.equivOfCardEq hcard
  let e : α ≃ α :=
    (Equiv.Set.sumCompl s).symm.trans
      ((Equiv.sumCongr e₁ e₂).trans (Equiv.Set.sumCompl (Set.range f)))
  refine ⟨e, fun x ↦ ?_⟩
  simp [e, e₁]

private lemma extendFiberSubtypeEquiv {α β : Type*} [Finite α]
    (p : α → β) (s : Set α) (f : s → α) (hf : Function.Injective f)
    (hp : ∀ x : s, p (f x) = p x) :
    ∃ e : α ≃ α, (∀ x : s, e x = f x) ∧ ∀ x : α, p (e x) = p x := by
  classical
  have hfin : Fintype α := Fintype.ofFinite α
  have hfiber : ∀ b : β, ∃ eb : {x : α // p x = b} ≃ {x : α // p x = b},
      ∀ (x : {x : α // p x = b}) (hx : x.1 ∈ s),
        eb x = ⟨f ⟨x.1, hx⟩, (hp ⟨x.1, hx⟩).trans x.2⟩ := by
    intro b
    let sb : Set {x : α // p x = b} := {x | x.1 ∈ s}
    let fb : sb → {x : α // p x = b} := fun x ↦ ⟨f ⟨x.1.1, x.2⟩, (hp ⟨x.1.1, x.2⟩).trans x.1.2⟩
    have hfb : Function.Injective fb := by
      intro x y hxy
      have h1 : f ⟨x.1.1, x.2⟩ = f ⟨y.1.1, y.2⟩ := congrArg Subtype.val hxy
      have h2 := Subtype.ext_iff.mp (hf h1)
      exact Subtype.ext (Subtype.ext h2)
    obtain ⟨eb, heb⟩ := extendSubtypeEquiv sb fb hfb
    exact ⟨eb, fun x hx ↦ heb ⟨x, hx⟩⟩
  choose eb heb using hfiber
  let e : α ≃ α :=
    (Equiv.sigmaFiberEquiv p).symm.trans
      ((Equiv.sigmaCongrRight eb).trans (Equiv.sigmaFiberEquiv p))
  refine ⟨e, fun x ↦ ?_, fun x ↦ ?_⟩
  · have h := heb (p x.1) ⟨x.1, rfl⟩ x.2
    exact congrArg Subtype.val h
  · exact (eb (p x) ⟨x, rfl⟩).2

/-- Every injective `G`-equivariant map from a `SubMulAction G X` into a finite `G`-set `X`
extends to a bijective `G`-equivariant endomorphism of `X`. -/
theorem exists_bijective_extension_of_subMulAction {G X : Type*} [Group G] [MulAction G X]
    [Finite X] :
    ∀ (Y : SubMulAction G X) (f : Y →[G] X), Function.Injective f →
      ∃ F : EquivariantEnd G X, Function.Bijective F ∧ ∀ y : Y, F y = f y := by
  intro Y f hf
  classical
  have hfinX : Fintype X := Fintype.ofFinite X
  let Ω := MulAction.orbitRel.Quotient G X
  have hfinΩ : Fintype Ω := Fintype.ofFinite Ω
  let C : Ω → Set (Subgroup G) := fun q ↦ conjClass (MulAction.stabilizer G q.out)
  let S : Set Ω := {q | q.out ∈ Y}
  let φ : S → Ω := fun q ↦ Quotient.mk (MulAction.orbitRel G X) (f ⟨q.1.out, q.2⟩)
  have hφ_inj : Function.Injective φ := by
    rintro ⟨q₁, hq₁⟩ ⟨q₂, hq₂⟩ hq
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.eq''.mp hq)
    dsimp only at hg
    have hfg : f ⟨q₁.out, hq₁⟩ = f (g • ⟨q₂.out, hq₂⟩) := by
      rw [map_smul]
      exact hg.symm
    have hval := congrArg Subtype.val (hf hfg)
    have hmk : Quotient.mk (MulAction.orbitRel G X) q₁.out =
        Quotient.mk (MulAction.orbitRel G X) q₂.out :=
      Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, hval.symm⟩)
    rw [Quotient.out_eq, Quotient.out_eq] at hmk
    exact Subtype.ext hmk
  have hφ_C : ∀ q : S, C (φ q) = C q.1 := by
    rintro ⟨q, hq⟩
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.eq''.mp (Quotient.out_eq (φ ⟨q, hq⟩)))
    dsimp only at hg
    have hst1 : MulAction.stabilizer G (φ ⟨q, hq⟩).out =
        conjSubgroup g⁻¹ (MulAction.stabilizer G (f ⟨q.out, hq⟩)) := by
      rw [← hg, stabilizer_smul_eq]
    have hst2 := stabilizer_eq_of_injective_subMulAction hf ⟨q.out, hq⟩
    dsimp only [C]
    rw [hst1, hst2, conjClass_eq_iff]
    exact ⟨g⁻¹, rfl⟩
  obtain ⟨π, hπ_ext, hπ_C⟩ := extendFiberSubtypeEquiv C S φ hφ_inj hφ_C
  have hv_out : ∀ q : Ω, q ∉ S → ∃ w : X,
      Quotient.mk (MulAction.orbitRel G X) w = π q ∧
      MulAction.stabilizer G w = MulAction.stabilizer G q.out := by
    intro q _
    obtain ⟨g, hg⟩ := conjClass_eq_iff.mp (hπ_C q).symm
    refine ⟨g⁻¹ • (π q).out, ?_, ?_⟩
    · rw [mk_orbitRel_smul, Quotient.out_eq]
    · rw [stabilizer_smul_eq, inv_inv, ← hg]
  let v : Ω → X := fun q ↦
    if hq : q ∈ S then f ⟨q.out, hq⟩ else Classical.choose (hv_out q hq)
  have hv_mk : ∀ q : Ω, Quotient.mk (MulAction.orbitRel G X) (v q) = π q := by
    intro q
    by_cases hq : q ∈ S
    · dsimp only [v]
      rw [dite_eq_left hq]
      exact (hπ_ext ⟨q, hq⟩).symm
    · dsimp only [v]
      rw [dite_eq_right hq]
      exact (Classical.choose_spec (hv_out q hq)).1
  have hv_stab : ∀ q : Ω, MulAction.stabilizer G (v q) = MulAction.stabilizer G q.out := by
    intro q
    by_cases hq : q ∈ S
    · dsimp only [v]
      rw [dite_eq_left hq]
      exact stabilizer_eq_of_injective_subMulAction hf ⟨q.out, hq⟩
    · dsimp only [v]
      rw [dite_eq_right hq]
      exact (Classical.choose_spec (hv_out q hq)).2
  have hc_exists : ∀ z : X, ∃ g : G, g • (Quotient.mk (MulAction.orbitRel G X) z).out = z := by
    intro z
    obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp
      (Quotient.eq''.mp (Quotient.out_eq (Quotient.mk (MulAction.orbitRel G X) z)))
    dsimp only at hg
    exact ⟨g⁻¹, inv_smul_eq_iff.mpr hg.symm⟩
  choose c hc using hc_exists
  let FFun : X → X := fun z ↦ c z • v (Quotient.mk (MulAction.orbitRel G X) z)
  have hF_key : ∀ (z : X) (q : Ω) (g : G), z = g • q.out → FFun z = g • v q := by
    rintro z q g rfl
    have hq : Quotient.mk (MulAction.orbitRel G X) (g • q.out) = q := by
      rw [mk_orbitRel_smul, Quotient.out_eq]
    dsimp only [FFun]
    rw [hq]
    have hcz : c (g • q.out) • q.out = g • q.out := by
      have h := hc (g • q.out)
      rwa [hq] at h
    exact smul_eq_smul_of_stabilizer_le (hv_stab q).symm.le hcz
  have hF_smul : ∀ (g : G) (z : X), FFun (g • z) = g • FFun z := by
    intro g z
    let q := Quotient.mk (MulAction.orbitRel G X) z
    have hz : z = (c z) • q.out := (hc z).symm
    have hgz : g • z = (g * c z) • q.out := by rw [mul_smul, ← hz]
    rw [hF_key (g • z) q (g * c z) hgz, hF_key z q (c z) hz, mul_smul]
  have hF_inj : Function.Injective FFun := by
    intro z₁ z₂ hz
    let q₁ := Quotient.mk (MulAction.orbitRel G X) z₁
    let q₂ := Quotient.mk (MulAction.orbitRel G X) z₂
    have hmk : Quotient.mk (MulAction.orbitRel G X) (FFun z₁) =
        Quotient.mk (MulAction.orbitRel G X) (FFun z₂) := congrArg _ hz
    dsimp only [FFun] at hmk
    rw [mk_orbitRel_smul, mk_orbitRel_smul, hv_mk q₁, hv_mk q₂] at hmk
    have hq : q₁ = q₂ := π.injective hmk
    have hv : c z₁ • v q₁ = c z₂ • v q₁ := by
      change c z₁ • v q₁ = c z₂ • v q₂ at hz
      rw [← hq] at hz
      exact hz
    have hu : c z₁ • q₁.out = c z₂ • q₁.out :=
      smul_eq_smul_of_stabilizer_le (hv_stab q₁).le hv
    calc
      z₁ = c z₁ • q₁.out := (hc z₁).symm
      _ = c z₂ • q₁.out := hu
      _ = c z₂ • q₂.out := by rw [hq]
      _ = z₂ := hc z₂
  refine ⟨EquivariantEnd.mk FFun hF_smul, Finite.injective_iff_bijective.mp hF_inj, fun y ↦ ?_⟩
  let q := Quotient.mk (MulAction.orbitRel G X) (y : X)
  have hqS : q ∈ S := by
    change q.out ∈ Y
    have hq_eq : q.out = (c (y : X))⁻¹ • (y : X) := eq_inv_smul_iff.mpr (hc (y : X))
    rw [hq_eq]
    exact Y.smul_mem _ y.2
  have hvq : v q = f ⟨q.out, hqS⟩ := dite_eq_left hqS
  have hy_eq : (y : X) = c (y : X) • q.out := (hc (y : X)).symm
  have hy_sub : y = c (y : X) • ⟨q.out, hqS⟩ := Subtype.ext hy_eq
  calc
    EquivariantEnd.mk FFun hF_smul y = FFun (y : X) := rfl
    _ = c (y : X) • v q := hF_key (y : X) q (c (y : X)) hy_eq
    _ = c (y : X) • f ⟨q.out, hqS⟩ := by rw [hvq]
    _ = f (c (y : X) • ⟨q.out, hqS⟩) := (map_smul f _ _).symm
    _ = f y := by rw [← hy_sub]

/-- Two `G`-equivariant endomorphisms are `GreenL`-related if and only if they have the same
`Setoid.ker`. -/
theorem greenL_iff_ker_eq {G X : Type*} [Group G] [MulAction G X] {f g : EquivariantEnd G X} :
    Semigroup.GreenL f g ↔ Setoid.ker f = Setoid.ker g := by
  have h_left : ∀ a b : EquivariantEnd G X, Setoid.ker a = Setoid.ker b →
      ∃ u : EquivariantEnd G X, u * a = b := by
    intro a b hab
    classical
    let uFun : X → X := fun z ↦
      if hz : z ∈ Set.range a then b (Classical.choose hz) else z
    have hu_smul : ∀ (k : G) (z : X), uFun (k • z) = k • uFun z := by
      intro k z
      by_cases hz : z ∈ Set.range a
      · obtain ⟨x, rfl⟩ := hz
        have hx : a x ∈ Set.range a := ⟨x, rfl⟩
        have hkz : k • a x ∈ Set.range a := ⟨k • x, a.map_smul k x⟩
        dsimp only [uFun]
        rw [dite_eq_left hkz, dite_eq_left hx, ← b.map_smul]
        have hker : Setoid.ker a (Classical.choose hkz) (k • Classical.choose hx) := by
          change a (Classical.choose hkz) = a (k • Classical.choose hx)
          rw [Classical.choose_spec hkz, a.map_smul, Classical.choose_spec hx]
        exact (Setoid.ext_iff.mp hab _ _).mp hker
      · have hkz : k • z ∉ Set.range a := by
          rintro ⟨x, hx⟩
          exact hz ⟨k⁻¹ • x, by rw [a.map_smul, hx, inv_smul_smul]⟩
        dsimp only [uFun]
        rw [dite_eq_right hkz, dite_eq_right hz]
    refine ⟨EquivariantEnd.mk uFun hu_smul, EquivariantEnd.ext fun x ↦ ?_⟩
    have hx : a x ∈ Set.range a := ⟨x, rfl⟩
    change uFun (a x) = b x
    dsimp only [uFun]
    rw [dite_eq_left hx]
    have hker : Setoid.ker a (Classical.choose hx) x := Classical.choose_spec hx
    exact (Setoid.ext_iff.mp hab _ _).mp hker
  rw [EquivariantEnd.greenL_iff]
  refine ⟨fun ⟨⟨u, hu⟩, ⟨v, hv⟩⟩ ↦ Setoid.ext fun x y ↦ ⟨fun hxy ↦ ?_, fun hxy ↦ ?_⟩,
    fun hker ↦ ⟨h_left g f hker.symm, h_left f g hker⟩⟩
  · change f x = f y at hxy
    change g x = g y
    rw [← hv]
    simp only [EquivariantEnd.mul_apply]
    exact congrArg v hxy
  · change g x = g y at hxy
    change f x = f y
    rw [← hu]
    simp only [EquivariantEnd.mul_apply]
    exact congrArg u hxy

/-- Two `G`-equivariant endomorphisms are `GreenL`-related if and only if they have the same
`mapKernel`. -/
theorem greenL_iff_mapKernel_eq {G X : Type*} [Group G] [MulAction G X]
    {f g : EquivariantEnd G X} :
    Semigroup.GreenL f g ↔ mapKernel f = mapKernel g :=
  greenL_iff_ker_eq.trans (mapKernel_eq_iff_ker_eq f g).symm

/-- If two `G`-equivariant endomorphisms are `GreenR`-related, then they have the same range. -/
theorem range_eq_of_greenR {G X : Type*} [SMul G X] {f g : EquivariantEnd G X}
    (h : Semigroup.GreenR f g) : Set.range f = Set.range g := by
  obtain ⟨⟨m₁, hm₁⟩, ⟨m₂, hm₂⟩⟩ := EquivariantEnd.greenR_iff.mp h
  refine Set.Subset.antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    exact ⟨m₁ x, by rw [← EquivariantEnd.mul_apply, hm₁]⟩
  · rintro _ ⟨x, rfl⟩
    exact ⟨m₂ x, by rw [← EquivariantEnd.mul_apply, hm₂]⟩

/-- Equal ranges do not imply `GreenR`-equivalence in `EquivariantEnd G X`. -/
theorem exists_range_eq_and_not_greenR :
    ∃ (G : Type) (X : Type) (_ : Group G) (_ : MulAction G X)
      (_ : Finite G) (_ : Finite X) (f g : EquivariantEnd G X),
      Set.range f = Set.range g ∧ ¬ Semigroup.GreenR f g := by
  let φ : Equiv.Perm (Fin 2) →* Equiv.Perm (Fin 4) :=
    { toFun := fun σ ↦ if σ 0 = 0 then 1 else Equiv.swap 2 3
      map_one' := by simp
      map_mul' := fun σ τ ↦ by
        rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with hσ | hσ <;>
          rcases (by omega : τ 0 = 0 ∨ τ 0 = 1) with hτ | hτ
        · have hst : (σ * τ) 0 = 0 := by simp [Equiv.Perm.mul_apply, hτ, hσ]
          simp [hσ, hτ, hst]
        · have hσ1 : σ 1 = 1 := by
            have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
            omega
          have hst : (σ * τ) 0 = 1 := by simp [Equiv.Perm.mul_apply, hτ, hσ1]
          simp [hσ, hτ, hst]
        · have hst : (σ * τ) 0 = 1 := by simp [Equiv.Perm.mul_apply, hτ, hσ]
          simp [hσ, hτ, hst]
        · have hσ1 : σ 1 = 0 := by
            have hne : σ 1 ≠ σ 0 := σ.injective.ne (by decide)
            omega
          have hst : (σ * τ) 0 = 0 := by simp [Equiv.Perm.mul_apply, hτ, hσ1]
          simp [hσ, hτ, hst, Equiv.swap_mul_self] }
  have hfinG : Finite (Equiv.Perm (Fin 2)) := by
    refine Finite.of_injective (fun σ : Equiv.Perm (Fin 2) ↦ decide (σ 0 = 0)) fun σ τ h ↦ ?_
    ext i
    rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with hσ | hσ <;>
      rcases (by omega : τ 0 = 0 ∨ τ 0 = 1) with hτ | hτ
    · have hσ1 : σ 1 = 1 := by have := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0); omega
      have hτ1 : τ 1 = 1 := by have := τ.injective.ne (by decide : (1 : Fin 2) ≠ 0); omega
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> omega
    · simp [hσ, hτ] at h
    · simp [hσ, hτ] at h
    · have hσ1 : σ 1 = 0 := by have := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0); omega
      have hτ1 : τ 1 = 0 := by have := τ.injective.ne (by decide : (1 : Fin 2) ≠ 0); omega
      rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl <;> omega
  let instAct : MulAction (Equiv.Perm (Fin 2)) (Fin 4) := MulAction.compHom (Fin 4) φ
  let fFun : Fin 4 → Fin 4 := fun x ↦ if x = 1 then 1 else 0
  let gFun : Fin 4 → Fin 4 := fun x ↦ if x.val < 2 then 0 else 1
  have hf_smul : ∀ (σ : Equiv.Perm (Fin 2)) (x : Fin 4),
      @HSMul.hSMul _ _ _ (@instHSMul _ _ instAct.toSMul) σ (fFun x) =
        fFun (@HSMul.hSMul _ _ _ (@instHSMul _ _ instAct.toSMul) σ x) := by
    intro σ x
    change φ σ (fFun x) = fFun (φ σ x)
    rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with hσ | hσ
    · have hφ : φ σ = 1 := ite_eq_left hσ
      rw [hφ]
      rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;> decide
    · have hφ : φ σ = Equiv.swap 2 3 := ite_eq_right (by omega : σ 0 ≠ 0)
      rw [hφ]
      rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;> decide
  have hg_smul : ∀ (σ : Equiv.Perm (Fin 2)) (x : Fin 4),
      @HSMul.hSMul _ _ _ (@instHSMul _ _ instAct.toSMul) σ (gFun x) =
        gFun (@HSMul.hSMul _ _ _ (@instHSMul _ _ instAct.toSMul) σ x) := by
    intro σ x
    change φ σ (gFun x) = gFun (φ σ x)
    rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with hσ | hσ
    · have hφ : φ σ = 1 := ite_eq_left hσ
      rw [hφ]
      rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;> decide
    · have hφ : φ σ = Equiv.swap 2 3 := ite_eq_right (by omega : σ 0 ≠ 0)
      rw [hφ]
      rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl <;> decide
  let f : @EquivariantEnd (Equiv.Perm (Fin 2)) (Fin 4) instAct.toSMul :=
    @EquivariantEnd.mk (Equiv.Perm (Fin 2)) (Fin 4) instAct.toSMul fFun
      (fun σ x ↦ (hf_smul σ x).symm)
  let g : @EquivariantEnd (Equiv.Perm (Fin 2)) (Fin 4) instAct.toSMul :=
    @EquivariantEnd.mk (Equiv.Perm (Fin 2)) (Fin 4) instAct.toSMul gFun
      (fun σ x ↦ (hg_smul σ x).symm)
  refine ⟨Equiv.Perm (Fin 2), Fin 4, inferInstance, instAct, hfinG, inferInstance, f, g, ?_, ?_⟩
  · ext y
    simp only [Set.mem_range]
    constructor
    · rintro ⟨x, rfl⟩
      rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨2, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨0, rfl⟩
    · rintro ⟨x, rfl⟩
      rcases (by omega : x = 0 ∨ x = 1 ∨ x = 2 ∨ x = 3) with rfl | rfl | rfl | rfl
      · exact ⟨0, rfl⟩
      · exact ⟨0, rfl⟩
      · exact ⟨1, rfl⟩
      · exact ⟨1, rfl⟩
  · intro hR
    obtain ⟨⟨m, hm⟩, _⟩ := (@EquivariantEnd.greenR_iff _ _ instAct.toSMul f g).mp hR
    have hgm : g (m 1) = 1 := by
      rw [← @EquivariantEnd.mul_apply _ _ instAct.toSMul g m, hm]
      rfl
    let σ : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hσ0 : σ 0 ≠ 0 := by decide
    have hσ1 : φ σ 1 = 1 := by
      change (if σ 0 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 2 3) 1 = 1
      rw [ite_eq_right hσ0]
      decide
    have hm1 : φ σ (m 1) = m 1 := by
      have hmap := @EquivariantEnd.map_smul _ _ instAct.toSMul m σ 1
      change m (φ σ 1) = φ σ (m 1) at hmap
      rw [hσ1] at hmap
      exact hmap.symm
    rcases (by omega : m 1 = 0 ∨ m 1 = 1 ∨ m 1 = 2 ∨ m 1 = 3) with h | h | h | h
    · rw [h] at hgm
      cases hgm
    · rw [h] at hgm
      cases hgm
    · rw [h] at hm1
      simp [φ, σ] at hm1
    · rw [h] at hm1
      simp [φ, σ] at hm1

/-- If `τ x = τ y`, then `(g • x, g • y) ∈ mapKernel τ` for every `g : G`. -/
theorem smul_mem_mapKernel_of_apply_eq {G X : Type*} [SMul G X] {τ : EquivariantEnd G X}
    {x y : X} (h : τ x = τ y) (g : G) : (g • x, g • y) ∈ mapKernel τ := by
  simp [τ.map_smul, h]

/-- If `h⁻¹ * g ∈ stabilizer G (τ x)`, then `(g • x, h • x) ∈ mapKernel τ`. -/
theorem smul_mem_mapKernel_of_inv_mul_mem_stabilizer {G X : Type*} [Group G] [MulAction G X]
    {τ : EquivariantEnd G X} {x : X} {g h : G}
    (hgh : h⁻¹ * g ∈ MulAction.stabilizer G (τ x)) : (g • x, h • x) ∈ mapKernel τ := by
  rw [mem_mapKernel_iff, τ.map_smul, τ.map_smul]
  rw [MulAction.mem_stabilizer_iff, mul_smul, inv_smul_eq_iff] at hgh
  exact hgh

end SectionOneAndTwo

end Papers.arxiv_2503_14511
