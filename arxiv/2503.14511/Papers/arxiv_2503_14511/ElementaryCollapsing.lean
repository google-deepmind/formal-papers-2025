module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ramón H. Ruiz-Medina, Victor M. Lara-Gómez,
   "Green relations over finite monoids of $G$-equivariant functions", arXiv:2503.14511v2,
   https://arxiv.org/abs/2503.14511v2. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Algebra.Group.Subgroup.Basic
public import Mathlib.Dynamics.FixedPoints.Basic
public import Mathlib.GroupTheory.Index
public import Papers.arxiv_2503_14511.EquivariantEnd

import Mathlib.Data.ZMod.Basic

/-!
# Elementary Collapsings in Equivariant Endomorphism Monoids

This module formalizes elementary collapsings, their kernel and image characterizations, bijective
supports, constant elementary collapsings, and fixing elementary transformations `[x ↦ y]` in the
monoid $\mathrm{End}_G(X)$ of $G$-equivariant endomorphisms under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_14511.collapsingKernel` and
  `Papers.arxiv_2503_14511.mem_collapsingKernel_iff`: the kernel relation of an elementary
  collapsing pairing the orbits of `x` and `y`.
- `Papers.arxiv_2503_14511.IsElementaryCollapsingWitness`,
  `Papers.arxiv_2503_14511.IsElementaryCollapsing`, and
  `Papers.arxiv_2503_14511.IsSomeElementaryCollapsing`: elementary collapsings of type
  $(H, [K]_{N_H})$, together with structural lemmas `apply_eq`, `injOn_compl`,
  `stabilizer_apply_eq`, `stabilizer_le`, and `range_eq_compl`.
- `Papers.arxiv_2503_14511.exists_witness_isElementaryCollapsing_iff` and
  `Papers.arxiv_2503_14511.isSomeElementaryCollapsing_iff`: characterization of elementary
  collapsings on finite $G$-sets via complement injectivity and complement-orbit range.
- `Papers.arxiv_2503_14511.bijectiveSupport` and
  `Papers.arxiv_2503_14511.exists_bijectiveSupport`: existence of a bijective support
  $\widehat{\tau} \in \mathrm{Aut}_G(X)$ for an elementary collapsing $\tau$.
- `Papers.arxiv_2503_14511.const_isSomeElementaryCollapsing_iff` and
  `Papers.arxiv_2503_14511.const_isSomeElementaryCollapsing_iff_card_eq_two`: a constant
  $G$-equivariant endomorphism is an elementary collapsing if and only if $X / G$ has two orbits.
- `Papers.arxiv_2503_14511.IsFixingElementaryCollapsing`,
  `Papers.arxiv_2503_14511.elemTrans`,
  `Papers.arxiv_2503_14511.isElementaryCollapsingWitness_elemTrans`,
  `Papers.arxiv_2503_14511.isFixingElementaryCollapsing_elemTrans`,
  `Papers.arxiv_2503_14511.exists_eq_elemTrans_of_isFixingElementaryCollapsing`,
  `Papers.arxiv_2503_14511.elemTrans_smul_smul`, and composition laws
  `elemTrans_mul_elemTrans`, `elemTrans_mul_symm`, `elemTrans_mul_symm_of_orbit_eq`,
  `mul_elemTrans_eq_of_apply_eq`, and `mul_elemTrans_eq_of_witness`.

## Source correspondence

- `main.tex` (`arXiv:2503.14511v2`), Section 3:
  - Definition 13: elementary collapsing of type $(H, [K]_{N_H})$ (`collapsingKernel`,
    `IsElementaryCollapsingWitness`, `IsElementaryCollapsing`, `IsSomeElementaryCollapsing`).
  - Proposition 15: `exists_witness_isElementaryCollapsing_iff` and
    `isSomeElementaryCollapsing_iff` (making explicit the paper's standing finiteness assumption
    `[Finite X]`).
  - Bijective support $\widehat{\tau}$: `bijectiveSupport` and `exists_bijectiveSupport`.
  - Proposition 16 (constant elementary collapsing characterization):
    `const_isSomeElementaryCollapsing_iff` and
    `const_isSomeElementaryCollapsing_iff_card_eq_two`.
  - Lemmas 17–18 and Propositions 19–22 (fixing elementary collapsings and elementary
    transformations `[x ↦ y]`): `IsFixingElementaryCollapsing`, `elemTrans`,
    `isFixingElementaryCollapsing_elemTrans`,
    `exists_eq_elemTrans_of_isFixingElementaryCollapsing`, `elemTrans_smul_smul`, and the
    repaired composition laws.

## Formalization notes

- In Section 3 of `main.tex` (`arXiv:2503.14511v2`), Propositions 20 and 21 for
  `[x ↦ y'] * [x ↦ y] = [x ↦ y]` and `[x ↦ y] * [y ↦ x] = [x ↦ y]`
  assume only that the transformations exist (`G_x ≤ G_y`), omitting the hypothesis `Gx ≠ Gy`
  used in their proofs. When `Gx = Gy`, `[x ↦ y][y ↦ x] = 1` (`elemTrans_mul_symm_of_orbit_eq`),
  and both identities fail on finite regular `ZMod 3` and `ZMod 2` actions
  (`exists_elemTrans_mul_elemTrans_ne_of_orbit_eq`, `exists_elemTrans_mul_symm_ne_of_orbit_eq`).
- Proposition 22 claims `η = η * [x ↦ y]` whenever `η` is an elementary
  collapsing of type `(G_x, [G_y]_{N_{G_x}})`. Because the type only specifies `G_x` and the
  normalizer-conjugacy class of `G_y`, `η` need not satisfy `η x = η y` (counterexample on `Fin 3`
  with trivial group action in `exists_mul_elemTrans_ne_of_isElementaryCollapsing`); the identity
  holds when `(x, y)` is a collapsing pair for `η` (`mul_elemTrans_eq_of_witness`,
  `mul_elemTrans_eq_of_apply_eq`).
-/

@[expose] public section

namespace Papers.arxiv_2503_14511

section PrivateHelpers

private lemma smul_eq_smul_of_stab_le {G X : Type*} [Group G] [MulAction G X]
    {x y : X} (h : MulAction.stabilizer G x ≤ MulAction.stabilizer G y)
    {g k : G} (hgk : k • x = g • x) : k • y = g • y := by
  have hmem : g⁻¹ * k ∈ MulAction.stabilizer G x := by
    rw [MulAction.mem_stabilizer_iff, mul_smul, hgk, inv_smul_smul]
  have hy := MulAction.mem_stabilizer_iff.mp (h hmem)
  rwa [mul_smul, inv_smul_eq_iff] at hy

private lemma smul_mem_orbit_iff_mem {G X : Type*} [Group G] [MulAction G X]
    (g : G) (x y : X) : g • y ∈ MulAction.orbit G x ↔ y ∈ MulAction.orbit G x := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨g⁻¹ * k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨g * k, ?_⟩⟩
  · dsimp only at hk ⊢
    rw [mul_smul, hk, inv_smul_smul]
  · dsimp only at hk ⊢
    rw [mul_smul, hk]

private lemma not_mem_orbit_of_orbit_ne {G X : Type*} [Group G] [MulAction G X]
    {x y : X} (horb : MulAction.orbit G x ≠ MulAction.orbit G y) :
    y ∉ MulAction.orbit G x := by
  intro hy
  exact horb (MulAction.orbit_eq_iff.mpr hy).symm

private lemma index_conjSubgroup {G : Type*} [Group G] (n : G) (K : Subgroup G) :
    (conjSubgroup n K).index = K.index := by
  have heq : conjSubgroup n K = K.comap (MulAut.conj n : G →* G) := by
    ext x
    simp [mem_conjSubgroup_iff, Subgroup.mem_comap]
  rw [heq, Subgroup.index_comap_of_surjective K (MulAut.conj n).surjective]

end PrivateHelpers

section DefinitionAndStructural

/-- The kernel pair of an elementary collapsing sending `x` and `y` to the same image. -/
def collapsingKernel {G X : Type*} [Group G] [MulAction G X] (x y : X) : Set (X × X) :=
  {p | p.1 = p.2} ∪ {p | ∃ g : G, p = (g • x, g • y) ∨ p = (g • y, g • x)} ∪
    {p | ∃ g h : G, h⁻¹ * g ∈ MulAction.stabilizer G y ∧
      (p = (g • x, h • x) ∨ p = (h • x, g • x))}

/-- Membership characterization for `collapsingKernel`. -/
@[simp]
theorem mem_collapsingKernel_iff {G X : Type*} [Group G] [MulAction G X] (x y : X)
    (p : X × X) :
    p ∈ collapsingKernel (G := G) x y ↔
      (p.1 = p.2 ∨ ∃ g : G, p = (g • x, g • y) ∨ p = (g • y, g • x)) ∨
        ∃ g h : G, h⁻¹ * g ∈ MulAction.stabilizer G y ∧
          (p = (g • x, h • x) ∨ p = (h • x, g • x)) :=
  Iff.rfl

/-- Witness data showing that `τ` is an elementary collapsing of type `(H, [K]_{N_H})` via the
pair `(x, y)`. -/
structure IsElementaryCollapsingWitness {G X : Type*} [Group G] [MulAction G X]
    (τ : EquivariantEnd G X) (H K : Subgroup G) (x y : X) : Prop where
  orbit_ne : MulAction.orbit G x ≠ MulAction.orbit G y
  stabilizer_eq : MulAction.stabilizer G x = H
  nConj_target :
    nConjugacyClass (Subgroup.normalizer (H : Set G) : Set G) (MulAction.stabilizer G y) =
      nConjugacyClass (Subgroup.normalizer (H : Set G) : Set G) (MulAction.stabilizer G (τ x))
  nConj_type :
    nConjugacyClass (Subgroup.normalizer (H : Set G) : Set G) (MulAction.stabilizer G (τ x)) =
      nConjugacyClass (Subgroup.normalizer (H : Set G) : Set G) K
  ker_eq : mapKernel τ = collapsingKernel (G := G) x y

/-- `τ` is an elementary collapsing of type `(H, [K]_{N_H})`. -/
def IsElementaryCollapsing {G X : Type*} [Group G] [MulAction G X]
    (τ : EquivariantEnd G X) (H K : Subgroup G) : Prop :=
  ∃ x y : X, IsElementaryCollapsingWitness τ H K x y

/-- `τ` is an elementary collapsing of some type `(H, [K]_{N_H})`. -/
def IsSomeElementaryCollapsing {G X : Type*} [Group G] [MulAction G X]
    (τ : EquivariantEnd G X) : Prop :=
  ∃ H K : Subgroup G, IsElementaryCollapsing τ H K

/-- An elementary collapsing with witness pair `(x, y)` satisfies `τ x = τ y`. -/
theorem IsElementaryCollapsingWitness.apply_eq {G X : Type*} [Group G] [MulAction G X]
    {τ : EquivariantEnd G X} {H K : Subgroup G} {x y : X}
    (hτ : IsElementaryCollapsingWitness τ H K x y) : τ x = τ y := by
  have hmem : (x, y) ∈ collapsingKernel (G := G) x y := by
    rw [mem_collapsingKernel_iff]
    exact Or.inl (Or.inr ⟨1, Or.inl (by simp)⟩)
  rw [← hτ.ker_eq, mem_mapKernel_iff] at hmem
  exact hmem

/-- An elementary collapsing with witness pair `(x, y)` is injective on `(MulAction.orbit G x)ᶜ`. -/
theorem IsElementaryCollapsingWitness.injOn_compl {G X : Type*} [Group G] [MulAction G X]
    {τ : EquivariantEnd G X} {H K : Subgroup G} {x y : X}
    (hτ : IsElementaryCollapsingWitness τ H K x y) :
    Set.InjOn τ (MulAction.orbit G x)ᶜ := by
  intro a ha b hb hab
  have hmem : (a, b) ∈ collapsingKernel (G := G) x y := by
    rw [← hτ.ker_eq, mem_mapKernel_iff]
    exact hab
  rw [mem_collapsingKernel_iff] at hmem
  rcases hmem with (h | ⟨g, h | h⟩) | ⟨g, h, _, hgh | hgh⟩
  · exact h
  · obtain ⟨rfl, _⟩ := Prod.mk.inj h
    exact False.elim (ha ⟨g, rfl⟩)
  · obtain ⟨_, rfl⟩ := Prod.mk.inj h
    exact False.elim (hb ⟨g, rfl⟩)
  · obtain ⟨rfl, _⟩ := Prod.mk.inj hgh
    exact False.elim (ha ⟨g, rfl⟩)
  · obtain ⟨rfl, _⟩ := Prod.mk.inj hgh
    exact False.elim (ha ⟨h, rfl⟩)

/-- On a finite `G`-set, an elementary collapsing witness `(x, y)` satisfies
`MulAction.stabilizer G (τ x) = MulAction.stabilizer G y`. -/
theorem IsElementaryCollapsingWitness.stabilizer_apply_eq {G X : Type*} [Group G] [MulAction G X]
    [Finite X] {τ : EquivariantEnd G X} {H K : Subgroup G} {x y : X}
    (hτ : IsElementaryCollapsingWitness τ H K x y) :
    MulAction.stabilizer G (τ x) = MulAction.stabilizer G y := by
  have h_le : MulAction.stabilizer G y ≤ MulAction.stabilizer G (τ x) :=
    exists_equivariantEnd_apply_eq_iff.mp ⟨τ, hτ.apply_eq.symm⟩
  obtain ⟨n, _, hn⟩ := (mem_nConjugacyClass_iff _ _ _).mp
    ((nConjugacyClass_eq_iff (Subgroup.normalizer (H : Set G))).mp hτ.nConj_target)
  have h_idx : (MulAction.stabilizer G y).index = (MulAction.stabilizer G (τ x)).index := by
    rw [hn, index_conjSubgroup]
  have hfin_orb : Finite (MulAction.orbit G (τ x)) := Subtype.finite
  have hfin_quot : Finite (G ⧸ MulAction.stabilizer G (τ x)) :=
    Finite.of_equiv (MulAction.orbit G (τ x)) (MulAction.orbitEquivQuotientStabilizer G (τ x))
  have hfin_idx : (MulAction.stabilizer G (τ x)).FiniteIndex :=
    Subgroup.finiteIndex_of_finite_quotient
  exact (Subgroup.eq_of_index_dvd_index h_le (dvd_of_eq h_idx)).symm

/-- On a finite `G`-set, an elementary collapsing witness `(x, y)` satisfies
`MulAction.stabilizer G x ≤ MulAction.stabilizer G y`. -/
theorem IsElementaryCollapsingWitness.stabilizer_le {G X : Type*} [Group G] [MulAction G X]
    [Finite X] {τ : EquivariantEnd G X} {H K : Subgroup G} {x y : X}
    (hτ : IsElementaryCollapsingWitness τ H K x y) :
    MulAction.stabilizer G x ≤ MulAction.stabilizer G y := by
  rw [← hτ.stabilizer_apply_eq]
  exact exists_equivariantEnd_apply_eq_iff.mp ⟨τ, rfl⟩

/-- On a finite `G`-set, the image of an elementary collapsing `τ` is the complement of a single
orbit `MulAction.orbit G z` with `MulAction.stabilizer G x = MulAction.stabilizer G z`. -/
theorem IsElementaryCollapsingWitness.range_eq_compl {G X : Type*} [Group G] [MulAction G X]
    [Finite X] {τ : EquivariantEnd G X} {H K : Subgroup G} {x y : X}
    (hτ : IsElementaryCollapsingWitness τ H K x y) :
    ∃ z : X, Set.range τ = (MulAction.orbit G z)ᶜ ∧
      MulAction.stabilizer G x = MulAction.stabilizer G z := by
  have hy_not : y ∉ MulAction.orbit G x := not_mem_orbit_of_orbit_ne hτ.orbit_ne
  let Y : SubMulAction G X :=
    { carrier := (MulAction.orbit G x)ᶜ
      smul_mem' := fun g w hw ↦ (smul_mem_orbit_iff_mem g x w).not.mpr hw }
  let f : Y →[G] X :=
    { toFun := fun w ↦ τ w.1
      map_smul' := fun g w ↦ τ.map_smul g w.1 }
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (hτ.injOn_compl a.2 b.2 hab)
  obtain ⟨F, hF_bij, hF_ext⟩ := exists_bijective_extension_of_subMulAction Y f hf_inj
  refine ⟨F x, ?_, ?_⟩
  · ext v
    simp only [Set.mem_range, Set.mem_compl_iff]
    constructor
    · rintro ⟨u, rfl⟩ ⟨g, hg⟩
      by_cases hu : u ∈ MulAction.orbit G x
      · obtain ⟨k, rfl⟩ := hu
        have h1 : F (k • y) = τ (k • y) :=
          hF_ext ⟨k • y, (smul_mem_orbit_iff_mem k x y).not.mpr hy_not⟩
        have h2 : τ (k • y) = τ (k • x) := by
          rw [τ.map_smul, τ.map_smul, hτ.apply_eq]
        have h3 : F (k • y) = F (g • x) := by
          rw [h1, h2, ← hg, F.map_smul]
        have hky : k • y = g • x := hF_bij.injective h3
        exact hy_not ⟨k⁻¹ * g, by dsimp only; rw [mul_smul, ← hky, inv_smul_smul]⟩
      · have h1 : F u = τ u := hF_ext ⟨u, hu⟩
        have h2 : F u = F (g • x) := by rw [h1, ← hg, F.map_smul]
        exact hu ⟨g, (hF_bij.injective h2).symm⟩
    · intro hv
      obtain ⟨u, rfl⟩ := hF_bij.surjective v
      have hu : u ∉ MulAction.orbit G x := by
        rintro ⟨g, rfl⟩
        exact hv ⟨g, (F.map_smul g x).symm⟩
      exact ⟨u, (hF_ext ⟨u, hu⟩).symm⟩
  · exact exists_bijective_equivariantEnd_apply_eq_iff.mp ⟨F, hF_bij, rfl⟩

end DefinitionAndStructural

section CharacterizationAndSupport

private lemma mapKernel_subset_collapsingKernel {G X : Type*} [Group G] [MulAction G X]
    {τ : EquivariantEnd G X} {x y : X}
    (hxy : τ x = τ y) (hy : y ∉ MulAction.orbit G x)
    (hinj : Set.InjOn τ (MulAction.orbit G x)ᶜ) :
    mapKernel τ ⊆ collapsingKernel (G := G) x y := by
  rintro ⟨a, b⟩ hab
  rw [mem_mapKernel_iff] at hab
  rw [mem_collapsingKernel_iff]
  by_cases ha : a ∈ MulAction.orbit G x <;> by_cases hb : b ∈ MulAction.orbit G x
  · obtain ⟨g, rfl⟩ := ha
    obtain ⟨h, rfl⟩ := hb
    have hgy : g • y ∉ MulAction.orbit G x := (smul_mem_orbit_iff_mem g x y).not.mpr hy
    have hhy : h • y ∉ MulAction.orbit G x := (smul_mem_orbit_iff_mem h x y).not.mpr hy
    have hτgy : τ (g • y) = τ (h • y) := by
      rw [τ.map_smul, τ.map_smul, ← hxy, ← τ.map_smul, ← τ.map_smul]
      exact hab
    have heq : g • y = h • y := hinj hgy hhy hτgy
    refine Or.inr ⟨g, h, ?_, Or.inl rfl⟩
    rw [MulAction.mem_stabilizer_iff, mul_smul, heq, inv_smul_smul]
  · obtain ⟨g, rfl⟩ := ha
    have hgy : g • y ∉ MulAction.orbit G x := (smul_mem_orbit_iff_mem g x y).not.mpr hy
    have hτgy : τ (g • y) = τ b := by
      rw [τ.map_smul, ← hxy, ← τ.map_smul]
      exact hab
    have heq : g • y = b := hinj hgy hb hτgy
    exact Or.inl (Or.inr ⟨g, Or.inl (by rw [heq])⟩)
  · obtain ⟨g, rfl⟩ := hb
    have hgy : g • y ∉ MulAction.orbit G x := (smul_mem_orbit_iff_mem g x y).not.mpr hy
    have hτgy : τ (g • y) = τ a := by
      rw [τ.map_smul, ← hxy, ← τ.map_smul]
      exact hab.symm
    have heq : g • y = a := hinj hgy ha hτgy
    exact Or.inl (Or.inr ⟨g, Or.inr (by rw [heq])⟩)
  · exact Or.inl (Or.inl (hinj ha hb hab))

private lemma collapsingKernel_subset_mapKernel {G X : Type*} [Group G] [MulAction G X]
    {τ : EquivariantEnd G X} {x y : X}
    (hxy : τ x = τ y) (hstab : MulAction.stabilizer G y ≤ MulAction.stabilizer G (τ x)) :
    collapsingKernel (G := G) x y ⊆ mapKernel τ := by
  rintro ⟨a, b⟩ hab
  rw [mem_collapsingKernel_iff] at hab
  rcases hab with (h | ⟨g, h | h⟩) | ⟨g, h, hgh, hpair | hpair⟩
  · rw [mem_mapKernel_iff, h]
  · rw [h]
    exact smul_mem_mapKernel_of_apply_eq hxy g
  · rw [h, mem_mapKernel_iff, τ.map_smul, τ.map_smul, hxy]
  · rw [hpair]
    exact smul_mem_mapKernel_of_inv_mul_mem_stabilizer (hstab hgh)
  · rw [hpair, mem_mapKernel_iff]
    exact ((mem_mapKernel_iff τ (g • x, h • x)).mp
      (smul_mem_mapKernel_of_inv_mul_mem_stabilizer (hstab hgh))).symm

/-- Characterization of elementary collapsing witnesses at `x` on a finite `G`-set via
complement injectivity and complement-orbit range. -/
theorem exists_witness_isElementaryCollapsing_iff {G X : Type*} [Group G] [MulAction G X]
    [Finite X] (τ : EquivariantEnd G X) (x : X) :
    (∃ y : X, IsElementaryCollapsingWitness τ
      (MulAction.stabilizer G x) (MulAction.stabilizer G y) x y) ↔
      Set.InjOn τ (MulAction.orbit G x)ᶜ ∧
        ∃ z : X, Set.range τ = (MulAction.orbit G z)ᶜ ∧
          MulAction.stabilizer G x = MulAction.stabilizer G z := by
  refine ⟨fun ⟨y, hτ⟩ ↦ ⟨hτ.injOn_compl, hτ.range_eq_compl⟩, ?_⟩
  rintro ⟨hinj, z, hrange, hstab⟩
  obtain ⟨σ, hσ_bij, hσ_eq⟩ := exists_bijective_equivariantEnd_apply_eq_iff.mpr hstab
  have hσ_orb : ∀ w : X, w ∈ MulAction.orbit G x ↔ σ w ∈ MulAction.orbit G z := by
    intro w
    refine ⟨fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩, fun ⟨g, hg⟩ ↦ ⟨g, ?_⟩⟩
    · dsimp only at hg ⊢
      rw [← hg, σ.map_smul, hσ_eq]
    · dsimp only at hg ⊢
      rw [← hσ_eq, ← σ.map_smul] at hg
      exact hσ_bij.injective hg
  let Sx : Set X := (MulAction.orbit G x)ᶜ
  let Sz : Set X := (MulAction.orbit G z)ᶜ
  let e : Sx ≃ Sz :=
    { toFun := fun w ↦ ⟨σ w.1, (hσ_orb w.1).not.mp w.2⟩
      invFun := fun w ↦ ⟨(Equiv.ofBijective σ hσ_bij).symm w.1, by
        intro hw
        have h1 := (hσ_orb ((Equiv.ofBijective σ hσ_bij).symm w.1)).mp hw
        have h2 : σ ((Equiv.ofBijective σ hσ_bij).symm w.1) = w.1 :=
          Equiv.apply_symm_apply (Equiv.ofBijective σ hσ_bij) w.1
        rw [h2] at h1
        exact w.2 h1⟩
      left_inv := fun w ↦ Subtype.ext
        (Equiv.symm_apply_apply (Equiv.ofBijective σ hσ_bij) w.1)
      right_inv := fun w ↦ Subtype.ext
        (Equiv.apply_symm_apply (Equiv.ofBijective σ hσ_bij) w.1) }
  let f : Sx → Sz :=
    fun w ↦ ⟨τ w.1, by
      have hmem : τ w.1 ∈ Set.range τ := ⟨w.1, rfl⟩
      rwa [hrange] at hmem⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    exact Subtype.ext (hinj a.2 b.2 (congrArg Subtype.val hab))
  have hfe_bij : Function.Bijective (f ∘ e.symm) :=
    Finite.injective_iff_bijective.mp (hf_inj.comp e.symm.injective)
  have hτx_mem : τ x ∈ Sz := by
    change τ x ∈ (MulAction.orbit G z)ᶜ
    rw [← hrange]
    exact ⟨x, rfl⟩
  obtain ⟨w, hw⟩ := hfe_bij.surjective ⟨τ x, hτx_mem⟩
  let y : X := (e.symm w).1
  have hy_not : y ∉ MulAction.orbit G x := (e.symm w).2
  have hτy : τ y = τ x := congrArg Subtype.val hw
  have horb_ne : MulAction.orbit G x ≠ MulAction.orbit G y := by
    intro heq
    apply hy_not
    rw [heq]
    exact MulAction.mem_orbit_self y
  have hstab_eq : MulAction.stabilizer G y = MulAction.stabilizer G (τ x) := by
    refine le_antisymm (exists_equivariantEnd_apply_eq_iff.mp ⟨τ, hτy⟩) fun g hg ↦ ?_
    rw [MulAction.mem_stabilizer_iff] at hg ⊢
    have hgy : g • y ∉ MulAction.orbit G x := (smul_mem_orbit_iff_mem g x y).not.mpr hy_not
    have hτgy : τ (g • y) = τ y := by
      rw [τ.map_smul, hτy, hg]
    exact hinj hgy hy_not hτgy
  refine ⟨y, ⟨horb_ne, rfl, ?_, ?_, ?_⟩⟩
  · rw [hstab_eq]
  · rw [hstab_eq]
  · refine Set.Subset.antisymm
      (mapKernel_subset_collapsingKernel hτy.symm hy_not hinj)
      (collapsingKernel_subset_mapKernel hτy.symm hstab_eq.le)

/-- Characterization of elementary collapsings on a finite `G`-set via complement injectivity
and complement-orbit range. -/
theorem isSomeElementaryCollapsing_iff {G X : Type*} [Group G] [MulAction G X] [Finite X]
    (τ : EquivariantEnd G X) :
    IsSomeElementaryCollapsing τ ↔
      ∃ x z : X, Set.InjOn τ (MulAction.orbit G x)ᶜ ∧
        Set.range τ = (MulAction.orbit G z)ᶜ ∧
        MulAction.stabilizer G x = MulAction.stabilizer G z := by
  refine ⟨fun ⟨_, _, x, _, hτ⟩ ↦ ?_, ?_⟩
  · obtain ⟨z, hrange, hstab⟩ := hτ.range_eq_compl
    exact ⟨x, z, hτ.injOn_compl, hrange, hstab⟩
  · rintro ⟨x, z, hinj, hrange, hstab⟩
    obtain ⟨y, hy⟩ := (exists_witness_isElementaryCollapsing_iff τ x).mpr ⟨hinj, z, hrange, hstab⟩
    exact ⟨MulAction.stabilizer G x, MulAction.stabilizer G y, x, y, hy⟩

/-- The bijective support `τ̂` of an elementary collapsing `τ` sending `g • x` to `g • z` and
agreeing with `τ` outside `MulAction.orbit G x`. -/
noncomputable def bijectiveSupport {G X : Type*} [Group G] [MulAction G X]
    (τ : EquivariantEnd G X) {x z : X}
    (hstab : MulAction.stabilizer G x = MulAction.stabilizer G z) : EquivariantEnd G X := by
  classical
  refine EquivariantEnd.mk
    (fun t ↦ if ht : t ∈ MulAction.orbit G x then
      Classical.choose (MulAction.mem_orbit_iff.mp ht) • z else τ t) ?_
  intro g t
  by_cases ht : t ∈ MulAction.orbit G x
  · obtain ⟨k, rfl⟩ := ht
    have hgk : g • (k • x) ∈ MulAction.orbit G x := ⟨g * k, mul_smul g k x⟩
    have hk : k • x ∈ MulAction.orbit G x := ⟨k, rfl⟩
    rw [dite_eq_left hgk, dite_eq_left hk]
    have h1 : Classical.choose (MulAction.mem_orbit_iff.mp hgk) • z = (g * k) • z := by
      have hmem : (g * k)⁻¹ * Classical.choose (MulAction.mem_orbit_iff.mp hgk) ∈
          MulAction.stabilizer G x := by
        rw [MulAction.mem_stabilizer_iff, mul_smul,
          Classical.choose_spec (MulAction.mem_orbit_iff.mp hgk), ← mul_smul g k x, inv_smul_smul]
      have hz := MulAction.mem_stabilizer_iff.mp (hstab.le hmem)
      rwa [mul_smul, inv_smul_eq_iff] at hz
    have h2 : Classical.choose (MulAction.mem_orbit_iff.mp hk) • z = k • z := by
      have hmem : k⁻¹ * Classical.choose (MulAction.mem_orbit_iff.mp hk) ∈
          MulAction.stabilizer G x := by
        rw [MulAction.mem_stabilizer_iff, mul_smul,
          Classical.choose_spec (MulAction.mem_orbit_iff.mp hk), inv_smul_smul]
      have hz := MulAction.mem_stabilizer_iff.mp (hstab.le hmem)
      rwa [mul_smul, inv_smul_eq_iff] at hz
    rw [h1, h2, mul_smul]
  · have hgt : g • t ∉ MulAction.orbit G x := by
      rintro ⟨k, hk⟩
      change k • x = g • t at hk
      exact ht ⟨g⁻¹ * k, by change (g⁻¹ * k) • x = t; rw [mul_smul, hk, inv_smul_smul]⟩
    rw [dite_eq_right hgt, dite_eq_right ht, τ.map_smul]

/-- Evaluation of `bijectiveSupport` on `g • x`. -/
theorem bijectiveSupport_apply_smul {G X : Type*} [Group G] [MulAction G X]
    (τ : EquivariantEnd G X) {x z : X}
    (hstab : MulAction.stabilizer G x = MulAction.stabilizer G z) (g : G) :
    bijectiveSupport τ hstab (g • x) = g • z := by
  classical
  have hg : g • x ∈ MulAction.orbit G x := ⟨g, rfl⟩
  dsimp only [bijectiveSupport]
  rw [EquivariantEnd.mk_apply, dite_eq_left hg]
  exact smul_eq_smul_of_stab_le hstab.le (Classical.choose_spec (MulAction.mem_orbit_iff.mp hg))

/-- Evaluation of `bijectiveSupport` at `x`. -/
@[simp]
theorem bijectiveSupport_apply_self {G X : Type*} [Group G] [MulAction G X]
    (τ : EquivariantEnd G X) {x z : X}
    (hstab : MulAction.stabilizer G x = MulAction.stabilizer G z) :
    bijectiveSupport τ hstab x = z := by
  simpa only [one_smul] using bijectiveSupport_apply_smul τ hstab 1

/-- Evaluation of `bijectiveSupport` outside `MulAction.orbit G x`. -/
@[simp]
theorem bijectiveSupport_apply_of_not_mem {G X : Type*} [Group G] [MulAction G X]
    (τ : EquivariantEnd G X) {x z : X}
    (hstab : MulAction.stabilizer G x = MulAction.stabilizer G z)
    {t : X} (ht : t ∉ MulAction.orbit G x) :
    bijectiveSupport τ hstab t = τ t := by
  classical
  dsimp only [bijectiveSupport]
  rw [EquivariantEnd.mk_apply, dite_eq_right ht]

/-- Existence and properties of the bijective support `σ` of an elementary collapsing `τ`. -/
theorem exists_bijectiveSupport {G X : Type*} [Group G] [MulAction G X] [Finite X]
    {τ : EquivariantEnd G X} {H K : Subgroup G} {x y z : X}
    (hτ : IsElementaryCollapsingWitness τ H K x y)
    (hrange : Set.range τ = (MulAction.orbit G z)ᶜ)
    (hstab : MulAction.stabilizer G x = MulAction.stabilizer G z) :
    ∃ σ : EquivariantEnd G X, Function.Bijective σ ∧ (∀ g : G, σ (g • x) = g • z) ∧
      ∀ t : X, t ∉ MulAction.orbit G x → σ t = τ t := by
  refine ⟨bijectiveSupport τ hstab, Finite.injective_iff_bijective.mp ?_,
    bijectiveSupport_apply_smul τ hstab, fun t ht ↦ bijectiveSupport_apply_of_not_mem τ hstab ht⟩
  intro a b hab
  by_cases ha : a ∈ MulAction.orbit G x <;> by_cases hb : b ∈ MulAction.orbit G x
  · obtain ⟨g, rfl⟩ := ha
    obtain ⟨h, rfl⟩ := hb
    rw [bijectiveSupport_apply_smul, bijectiveSupport_apply_smul] at hab
    exact smul_eq_smul_of_stab_le hstab.symm.le hab
  · obtain ⟨g, rfl⟩ := ha
    rw [bijectiveSupport_apply_smul, bijectiveSupport_apply_of_not_mem τ hstab hb] at hab
    have hmem : τ b ∈ (MulAction.orbit G z)ᶜ := by
      rw [← hrange]
      exact ⟨b, rfl⟩
    exact False.elim (hmem ⟨g, hab⟩)
  · obtain ⟨g, rfl⟩ := hb
    rw [bijectiveSupport_apply_of_not_mem τ hstab ha, bijectiveSupport_apply_smul] at hab
    have hmem : τ a ∈ (MulAction.orbit G z)ᶜ := by
      rw [← hrange]
      exact ⟨a, rfl⟩
    exact False.elim (hmem ⟨g, hab.symm⟩)
  · rw [bijectiveSupport_apply_of_not_mem τ hstab ha,
      bijectiveSupport_apply_of_not_mem τ hstab hb] at hab
    exact hτ.injOn_compl ha hb hab

end CharacterizationAndSupport

section ConstantCollapsing

/-- A constant `G`-equivariant endomorphism is an elementary collapsing of some type if and only if
the action of `G` on `X` has exactly two orbits. -/
theorem const_isSomeElementaryCollapsing_iff {G X : Type*} [Group G] [MulAction G X]
    {c : X} (hc : c ∈ MulAction.fixedPoints G X) :
    IsSomeElementaryCollapsing (EquivariantEnd.constOfMemFixedPoints hc) ↔
      Nat.card (MulAction.orbitRel.Quotient G X) = 2 := by
  have hfix : ∀ g : G, g • c = c := MulAction.mem_fixedPoints.mp hc
  have hstab_c : MulAction.stabilizer G c = ⊤ := by
    rw [Subgroup.eq_top_iff']
    intro g
    exact MulAction.mem_stabilizer_iff.mpr (hfix g)
  refine ⟨fun ⟨H, K, x, y, hf⟩ ↦ Nat.card_eq_two_iff.mpr ?_, fun hcard ↦ ?_⟩
  · refine ⟨Quotient.mk (MulAction.orbitRel G X) x,
      Quotient.mk (MulAction.orbitRel G X) y, ?_, ?_⟩
    · intro hq
      exact hf.orbit_ne (MulAction.orbit_eq_iff.mpr (Quotient.eq''.mp hq))
    · ext q
      simp only [Set.mem_univ, iff_true, Set.mem_insert_iff, Set.mem_singleton_iff]
      induction q using Quotient.inductionOn with
      | h z =>
        have hker : (x, z) ∈ collapsingKernel (G := G) x y := by
          rw [← hf.ker_eq, mem_mapKernel_iff,
            EquivariantEnd.constOfMemFixedPoints_apply,
            EquivariantEnd.constOfMemFixedPoints_apply]
        rw [mem_collapsingKernel_iff] at hker
        rcases hker with (h | ⟨g, h | h⟩) | ⟨g, h, _, hgh | hgh⟩
        · dsimp only at h
          subst h
          exact Or.inl rfl
        · obtain ⟨_, rfl⟩ := Prod.mk.inj h
          exact Or.inr (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩))
        · obtain ⟨_, rfl⟩ := Prod.mk.inj h
          exact Or.inl (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩))
        · obtain ⟨_, rfl⟩ := Prod.mk.inj hgh
          exact Or.inl (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨h, rfl⟩))
        · obtain ⟨_, rfl⟩ := Prod.mk.inj hgh
          exact Or.inl (Quotient.sound (MulAction.orbitRel_apply.mpr ⟨g, rfl⟩))
  · obtain ⟨q₁, q₂, hqne, hquniv⟩ := Nat.card_eq_two_iff.mp hcard
    let q₀ := Quotient.mk (MulAction.orbitRel G X) c
    have hq₀ : q₀ = q₁ ∨ q₀ = q₂ := by
      have hmem : q₀ ∈ ({q₁, q₂} : Set (MulAction.orbitRel.Quotient G X)) := by
        rw [hquniv]
        trivial
      exact hmem
    have hex : ∃ qx : MulAction.orbitRel.Quotient G X,
        qx ≠ q₀ ∧ ∀ q : MulAction.orbitRel.Quotient G X, q = q₀ ∨ q = qx := by
      rcases hq₀ with rfl | rfl
      · refine ⟨q₂, hqne.symm, fun q ↦ ?_⟩
        have hmem : q ∈ ({q₀, q₂} : Set (MulAction.orbitRel.Quotient G X)) := by
          rw [hquniv]
          trivial
        exact hmem
      · refine ⟨q₁, hqne, fun q ↦ ?_⟩
        have hmem : q ∈ ({q₁, q₀} : Set (MulAction.orbitRel.Quotient G X)) := by
          rw [hquniv]
          trivial
        exact hmem.symm
    obtain ⟨qx, hqx_ne, hqx_all⟩ := hex
    let x := qx.out
    have hmk_x : Quotient.mk (MulAction.orbitRel G X) x = qx := Quotient.out_eq qx
    have horb_ne : MulAction.orbit G x ≠ MulAction.orbit G c := by
      intro heq
      apply hqx_ne
      rw [← hmk_x]
      exact Quotient.sound (MulAction.orbitRel_apply.mpr (heq ▸ MulAction.mem_orbit_self x))
    refine ⟨MulAction.stabilizer G x, ⊤, x, c, ⟨horb_ne, rfl, ?_, ?_, ?_⟩⟩
    · simp [hstab_c]
    · simp [hstab_c]
    · ext ⟨a, b⟩
      simp only [mem_mapKernel_iff, EquivariantEnd.constOfMemFixedPoints_apply,
        mem_collapsingKernel_iff, true_iff]
      have horb_alt : ∀ u : X, u = c ∨ u ∈ MulAction.orbit G x := by
        intro u
        rcases hqx_all (Quotient.mk (MulAction.orbitRel G X) u) with hu | hu
        · obtain ⟨g, hg⟩ := MulAction.orbitRel_apply.mp (Quotient.eq''.mp hu)
          dsimp only at hg
          rw [hfix g] at hg
          exact Or.inl hg.symm
        · rw [← hmk_x] at hu
          exact Or.inr (MulAction.orbitRel_apply.mp (Quotient.eq''.mp hu))
      rcases horb_alt a with rfl | ⟨g, rfl⟩ <;> rcases horb_alt b with rfl | ⟨h, rfl⟩
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨h, Or.inr (by simp [hfix h])⟩)
      · exact Or.inl (Or.inr ⟨g, Or.inl (by simp [hfix g])⟩)
      · exact Or.inr ⟨g, h, by simp [hstab_c], Or.inl rfl⟩

/-- Fintype version of `const_isSomeElementaryCollapsing_iff`. -/
theorem const_isSomeElementaryCollapsing_iff_card_eq_two {G X : Type*} [Group G] [MulAction G X]
    [Fintype (MulAction.orbitRel.Quotient G X)] {c : X} (hc : c ∈ MulAction.fixedPoints G X) :
    IsSomeElementaryCollapsing (EquivariantEnd.constOfMemFixedPoints hc) ↔
      Fintype.card (MulAction.orbitRel.Quotient G X) = 2 := by
  rw [const_isSomeElementaryCollapsing_iff hc, Nat.card_eq_fintype_card]

end ConstantCollapsing

section FixingAndElemTrans

/-- A `G`-equivariant endomorphism `τ` is a fixing elementary collapsing if it is an elementary
collapsing via some pair `(x, y)` and fixes every point outside `MulAction.orbit G x`. -/
def IsFixingElementaryCollapsing {G X : Type*} [Group G] [MulAction G X]
    (τ : EquivariantEnd G X) : Prop :=
  ∃ (H K : Subgroup G) (x y : X),
    IsElementaryCollapsingWitness τ H K x y ∧ Function.fixedPoints τ = (MulAction.orbit G x)ᶜ

/-- The elementary transformation `[x ↦ y]` mapping `g • x` to `g • y` and fixing every point
outside `MulAction.orbit G x`. -/
noncomputable def elemTrans {G X : Type*} [Group G] [MulAction G X] {x y : X}
    (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y) : EquivariantEnd G X := by
  classical
  refine EquivariantEnd.mk
    (fun z ↦ if hz : z ∈ MulAction.orbit G x then
      Classical.choose (MulAction.mem_orbit_iff.mp hz) • y else z) ?_
  intro g z
  by_cases hz : z ∈ MulAction.orbit G x
  · obtain ⟨k, rfl⟩ := hz
    have hgk : g • (k • x) ∈ MulAction.orbit G x := ⟨g * k, mul_smul g k x⟩
    have hk : k • x ∈ MulAction.orbit G x := ⟨k, rfl⟩
    rw [dite_eq_left hgk, dite_eq_left hk]
    have h1 : Classical.choose (MulAction.mem_orbit_iff.mp hgk) • y = (g * k) • y := by
      have hmem : (g * k)⁻¹ * Classical.choose (MulAction.mem_orbit_iff.mp hgk) ∈
          MulAction.stabilizer G x := by
        rw [MulAction.mem_stabilizer_iff, mul_smul,
          Classical.choose_spec (MulAction.mem_orbit_iff.mp hgk), ← mul_smul g k x, inv_smul_smul]
      have hy := MulAction.mem_stabilizer_iff.mp (hxy hmem)
      rwa [mul_smul, inv_smul_eq_iff] at hy
    have h2 : Classical.choose (MulAction.mem_orbit_iff.mp hk) • y = k • y := by
      have hmem : k⁻¹ * Classical.choose (MulAction.mem_orbit_iff.mp hk) ∈
          MulAction.stabilizer G x := by
        rw [MulAction.mem_stabilizer_iff, mul_smul,
          Classical.choose_spec (MulAction.mem_orbit_iff.mp hk), inv_smul_smul]
      have hy := MulAction.mem_stabilizer_iff.mp (hxy hmem)
      rwa [mul_smul, inv_smul_eq_iff] at hy
    rw [h1, h2, mul_smul]
  · have hgz : g • z ∉ MulAction.orbit G x := by
      rintro ⟨k, hk⟩
      change k • x = g • z at hk
      exact hz ⟨g⁻¹ * k, by change (g⁻¹ * k) • x = z; rw [mul_smul, hk, inv_smul_smul]⟩
    rw [dite_eq_right hgz, dite_eq_right hz]

/-- Evaluation of `elemTrans hxy` on `g • x`. -/
theorem elemTrans_apply_smul {G X : Type*} [Group G] [MulAction G X] {x y : X}
    (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y) (g : G) :
    elemTrans hxy (g • x) = g • y := by
  classical
  have hg : g • x ∈ MulAction.orbit G x := ⟨g, rfl⟩
  dsimp only [elemTrans]
  rw [EquivariantEnd.mk_apply, dite_eq_left hg]
  exact smul_eq_smul_of_stab_le hxy (Classical.choose_spec (MulAction.mem_orbit_iff.mp hg))

/-- Evaluation of `elemTrans hxy` at `x`. -/
@[simp]
theorem elemTrans_apply_self {G X : Type*} [Group G] [MulAction G X] {x y : X}
    (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y) :
    elemTrans hxy x = y := by
  simpa only [one_smul] using elemTrans_apply_smul hxy 1

/-- Evaluation of `elemTrans hxy` outside `MulAction.orbit G x`. -/
@[simp]
theorem elemTrans_apply_of_not_mem {G X : Type*} [Group G] [MulAction G X] {x y : X}
    (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y)
    {z : X} (hz : z ∉ MulAction.orbit G x) :
    elemTrans hxy z = z := by
  classical
  dsimp only [elemTrans]
  rw [EquivariantEnd.mk_apply, dite_eq_right hz]

/-- The range of `elemTrans hxy` is `(MulAction.orbit G x)ᶜ ∪ MulAction.orbit G y`. -/
theorem range_elemTrans {G X : Type*} [Group G] [MulAction G X] {x y : X}
    (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y) :
    Set.range (elemTrans hxy) = (MulAction.orbit G x)ᶜ ∪ MulAction.orbit G y := by
  ext w
  simp only [Set.mem_range, Set.mem_union, Set.mem_compl_iff]
  constructor
  · rintro ⟨z, rfl⟩
    by_cases hz : z ∈ MulAction.orbit G x
    · obtain ⟨g, rfl⟩ := hz
      exact Or.inr ⟨g, (elemTrans_apply_smul hxy g).symm⟩
    · rw [elemTrans_apply_of_not_mem hxy hz]
      exact Or.inl hz
  · rintro (hw | ⟨g, rfl⟩)
    · exact ⟨w, elemTrans_apply_of_not_mem hxy hw⟩
    · exact ⟨g • x, elemTrans_apply_smul hxy g⟩

/-- When `MulAction.orbit G x ≠ MulAction.orbit G y`, the range of `elemTrans hxy` is
`(MulAction.orbit G x)ᶜ`. -/
theorem range_elemTrans_of_orbit_ne {G X : Type*} [Group G] [MulAction G X] {x y : X}
    (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y)
    (horb : MulAction.orbit G x ≠ MulAction.orbit G y) :
    Set.range (elemTrans hxy) = (MulAction.orbit G x)ᶜ := by
  rw [range_elemTrans hxy, Set.union_eq_left]
  rintro _ ⟨g, rfl⟩
  exact (smul_mem_orbit_iff_mem g x y).not.mpr (not_mem_orbit_of_orbit_ne horb)

/-- When `x ≠ y`, the fixed points of `elemTrans hxy` form `(MulAction.orbit G x)ᶜ`. -/
theorem fixedPoints_elemTrans {G X : Type*} [Group G] [MulAction G X] {x y : X}
    (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y) (hne : x ≠ y) :
    Function.fixedPoints (elemTrans hxy) = (MulAction.orbit G x)ᶜ := by
  ext z
  simp only [Function.mem_fixedPoints_iff, Set.mem_compl_iff]
  refine ⟨fun hfix hz ↦ ?_, fun hz ↦ elemTrans_apply_of_not_mem hxy hz⟩
  obtain ⟨g, rfl⟩ := hz
  rw [elemTrans_apply_smul] at hfix
  exact hne (smul_left_cancel g hfix).symm

/-- When `MulAction.orbit G x ≠ MulAction.orbit G y`, the fixed points of `elemTrans hxy` form
`(MulAction.orbit G x)ᶜ`. -/
theorem fixedPoints_elemTrans_of_orbit_ne {G X : Type*} [Group G] [MulAction G X] {x y : X}
    (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y)
    (horb : MulAction.orbit G x ≠ MulAction.orbit G y) :
    Function.fixedPoints (elemTrans hxy) = (MulAction.orbit G x)ᶜ :=
  fixedPoints_elemTrans hxy fun h ↦ horb (by rw [h])

/-- When `MulAction.orbit G x ≠ MulAction.orbit G y`, `elemTrans hxy` is an elementary collapsing
witness of type `(MulAction.stabilizer G x, [MulAction.stabilizer G y]_{N_{G_x}})` via `(x, y)`. -/
theorem isElementaryCollapsingWitness_elemTrans {G X : Type*} [Group G] [MulAction G X] {x y : X}
    (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y)
    (horb : MulAction.orbit G x ≠ MulAction.orbit G y) :
    IsElementaryCollapsingWitness (elemTrans hxy)
      (MulAction.stabilizer G x) (MulAction.stabilizer G y) x y := by
  have hy_not : y ∉ MulAction.orbit G x := not_mem_orbit_of_orbit_ne horb
  have happly : elemTrans hxy x = elemTrans hxy y := by
    rw [elemTrans_apply_self, elemTrans_apply_of_not_mem hxy hy_not]
  have hinj : Set.InjOn (elemTrans hxy) (MulAction.orbit G x)ᶜ := by
    intro a ha b hb hab
    rwa [elemTrans_apply_of_not_mem hxy ha, elemTrans_apply_of_not_mem hxy hb] at hab
  refine ⟨horb, rfl, ?_, ?_, ?_⟩
  · rw [elemTrans_apply_self]
  · rw [elemTrans_apply_self]
  · refine Set.Subset.antisymm
      (mapKernel_subset_collapsingKernel happly hy_not hinj)
      (collapsingKernel_subset_mapKernel happly (by rw [elemTrans_apply_self]))

/-- When `MulAction.orbit G x ≠ MulAction.orbit G y`, `elemTrans hxy` is a fixing elementary
collapsing. -/
theorem isFixingElementaryCollapsing_elemTrans {G X : Type*} [Group G] [MulAction G X] {x y : X}
    (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y)
    (horb : MulAction.orbit G x ≠ MulAction.orbit G y) :
    IsFixingElementaryCollapsing (elemTrans hxy) :=
  ⟨MulAction.stabilizer G x, MulAction.stabilizer G y, x, y,
    isElementaryCollapsingWitness_elemTrans hxy horb,
    fixedPoints_elemTrans_of_orbit_ne hxy horb⟩

/-- Every fixing elementary collapsing equals `elemTrans hxy` for some `x, y : X` with
`MulAction.orbit G x ≠ MulAction.orbit G y`. -/
theorem exists_eq_elemTrans_of_isFixingElementaryCollapsing {G X : Type*} [Group G] [MulAction G X]
    {τ : EquivariantEnd G X} (hτ : IsFixingElementaryCollapsing τ) :
    ∃ (x y : X) (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y),
      MulAction.orbit G x ≠ MulAction.orbit G y ∧ τ = elemTrans hxy := by
  obtain ⟨H, K, x, y, hw, hfix⟩ := hτ
  have hy_not : y ∉ MulAction.orbit G x := not_mem_orbit_of_orbit_ne hw.orbit_ne
  have hy_fix : τ y = y := by
    have hmem : y ∈ Function.fixedPoints τ := by
      rw [hfix]
      exact hy_not
    exact Function.mem_fixedPoints_iff.mp hmem
  have hτx : τ x = y := hw.apply_eq.trans hy_fix
  have hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y :=
    exists_equivariantEnd_apply_eq_iff.mp ⟨τ, hτx⟩
  refine ⟨x, y, hxy, hw.orbit_ne, ?_⟩
  ext t
  by_cases ht : t ∈ MulAction.orbit G x
  · obtain ⟨g, rfl⟩ := ht
    rw [τ.map_smul, hτx, elemTrans_apply_smul]
  · have ht_fix : τ t = t := by
      have hmem : t ∈ Function.fixedPoints τ := by
        rw [hfix]
        exact ht
      exact Function.mem_fixedPoints_iff.mp hmem
    rw [ht_fix, elemTrans_apply_of_not_mem hxy ht]

/-- If `MulAction.stabilizer G x ≤ MulAction.stabilizer G y`, then
`MulAction.stabilizer G (g • x) ≤ MulAction.stabilizer G (g • y)` for any `g : G`. -/
theorem stabilizer_smul_le_stabilizer_smul {G X : Type*} [Group G] [MulAction G X]
    {x y : X} (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y) (g : G) :
    MulAction.stabilizer G (g • x) ≤ MulAction.stabilizer G (g • y) := by
  intro k hk
  rw [stabilizer_smul_eq, mem_conjSubgroup_iff] at hk ⊢
  exact hxy hk

/-- Orbit-representative invariance `[g • x ↦ g • y] = [x ↦ y]` for elementary
transformations. -/
theorem elemTrans_smul_smul {G X : Type*} [Group G] [MulAction G X]
    {x y : X} (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y) (g : G) :
    elemTrans (stabilizer_smul_le_stabilizer_smul hxy g) = elemTrans hxy := by
  ext t
  by_cases ht : t ∈ MulAction.orbit G x
  · obtain ⟨k, rfl⟩ := ht
    calc
      elemTrans (stabilizer_smul_le_stabilizer_smul hxy g) (k • x)
        = elemTrans (stabilizer_smul_le_stabilizer_smul hxy g) ((k * g⁻¹) • (g • x)) := by
          rw [mul_smul, inv_smul_smul]
      _ = (k * g⁻¹) • (g • y) := elemTrans_apply_smul _ (k * g⁻¹)
      _ = k • y := by rw [mul_smul, inv_smul_smul]
      _ = elemTrans hxy (k • x) := (elemTrans_apply_smul hxy k).symm
  · have htg : t ∉ MulAction.orbit G (g • x) := by
      rwa [MulAction.orbit_smul]
    rw [elemTrans_apply_of_not_mem _ htg, elemTrans_apply_of_not_mem _ ht]

/-- Composition law `[x ↦ y'] * [x ↦ y] = [x ↦ y]` when
`MulAction.orbit G x ≠ MulAction.orbit G y`. -/
theorem elemTrans_mul_elemTrans {G X : Type*} [Group G] [MulAction G X] {x y y' : X}
    (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y)
    (hxy' : MulAction.stabilizer G x ≤ MulAction.stabilizer G y')
    (horb : MulAction.orbit G x ≠ MulAction.orbit G y) :
    elemTrans hxy' * elemTrans hxy = elemTrans hxy := by
  have hy_not : y ∉ MulAction.orbit G x := not_mem_orbit_of_orbit_ne horb
  ext t
  rw [EquivariantEnd.mul_apply]
  by_cases ht : t ∈ MulAction.orbit G x
  · obtain ⟨g, rfl⟩ := ht
    rw [elemTrans_apply_smul]
    exact elemTrans_apply_of_not_mem hxy' ((smul_mem_orbit_iff_mem g x y).not.mpr hy_not)
  · rw [elemTrans_apply_of_not_mem hxy ht, elemTrans_apply_of_not_mem hxy' ht]

/-- Composition law `[x ↦ y] * [y ↦ x] = [x ↦ y]` when
`MulAction.orbit G x ≠ MulAction.orbit G y`. -/
theorem elemTrans_mul_symm {G X : Type*} [Group G] [MulAction G X] {x y : X}
    (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y)
    (hyx : MulAction.stabilizer G y ≤ MulAction.stabilizer G x)
    (horb : MulAction.orbit G x ≠ MulAction.orbit G y) :
    elemTrans hxy * elemTrans hyx = elemTrans hxy := by
  have hy_not : y ∉ MulAction.orbit G x := not_mem_orbit_of_orbit_ne horb
  have hx_not : x ∉ MulAction.orbit G y := not_mem_orbit_of_orbit_ne horb.symm
  ext t
  rw [EquivariantEnd.mul_apply]
  by_cases htx : t ∈ MulAction.orbit G x
  · obtain ⟨g, rfl⟩ := htx
    have hgx : g • x ∉ MulAction.orbit G y := (smul_mem_orbit_iff_mem g y x).not.mpr hx_not
    rw [elemTrans_apply_of_not_mem hyx hgx]
  · by_cases hty : t ∈ MulAction.orbit G y
    · obtain ⟨g, rfl⟩ := hty
      have hgy : g • y ∉ MulAction.orbit G x := (smul_mem_orbit_iff_mem g x y).not.mpr hy_not
      rw [elemTrans_apply_smul, elemTrans_apply_smul, elemTrans_apply_of_not_mem hxy hgy]
    · rw [elemTrans_apply_of_not_mem hyx hty, elemTrans_apply_of_not_mem hxy htx]

/-- When `MulAction.orbit G x = MulAction.orbit G y`, the composition `[x ↦ y] * [y ↦ x]` is the
identity endomorphism `1`. -/
theorem elemTrans_mul_symm_of_orbit_eq {G X : Type*} [Group G] [MulAction G X] {x y : X}
    (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y)
    (hyx : MulAction.stabilizer G y ≤ MulAction.stabilizer G x)
    (horb : MulAction.orbit G x = MulAction.orbit G y) :
    elemTrans hxy * elemTrans hyx = 1 := by
  have hy_mem : y ∈ MulAction.orbit G x := by
    rw [horb]
    exact MulAction.mem_orbit_self y
  obtain ⟨k, hk⟩ := hy_mem
  dsimp only at hk
  ext t
  rw [EquivariantEnd.mul_apply, EquivariantEnd.one_apply]
  by_cases htx : t ∈ MulAction.orbit G x
  · obtain ⟨g, rfl⟩ := htx
    have hgx : g • x = (g * k⁻¹) • y := by
      rw [← hk, mul_smul, inv_smul_smul]
    calc
      elemTrans hxy (elemTrans hyx (g • x))
        = elemTrans hxy (elemTrans hyx ((g * k⁻¹) • y)) := by rw [hgx]
      _ = elemTrans hxy ((g * k⁻¹) • x) := by rw [elemTrans_apply_smul]
      _ = (g * k⁻¹) • y := elemTrans_apply_smul hxy (g * k⁻¹)
      _ = g • x := hgx.symm
  · have hty : t ∉ MulAction.orbit G y := by
      rwa [← horb]
    rw [elemTrans_apply_of_not_mem hyx hty, elemTrans_apply_of_not_mem hxy htx]

/-- Right absorption law `η * [x ↦ y] = η` whenever `η x = η y`. -/
theorem mul_elemTrans_eq_of_apply_eq {G X : Type*} [Group G] [MulAction G X]
    {η : EquivariantEnd G X} {x y : X}
    (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y) (hη : η x = η y) :
    η * elemTrans hxy = η := by
  ext t
  rw [EquivariantEnd.mul_apply]
  by_cases ht : t ∈ MulAction.orbit G x
  · obtain ⟨g, rfl⟩ := ht
    rw [elemTrans_apply_smul, η.map_smul, η.map_smul, hη]
  · rw [elemTrans_apply_of_not_mem hxy ht]

/-- Right absorption law `η * [x ↦ y] = η` when `η` is an elementary collapsing with witness
pair `(x, y)`. -/
theorem mul_elemTrans_eq_of_witness {G X : Type*} [Group G] [MulAction G X]
    {η : EquivariantEnd G X} {H K : Subgroup G} {x y : X}
    (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y)
    (hη : IsElementaryCollapsingWitness η H K x y) :
    η * elemTrans hxy = η :=
  mul_elemTrans_eq_of_apply_eq hxy hη.apply_eq

end FixingAndElemTrans

section NonVacuityAndErrata

private structure Z2Fin4 where
  val : Fin 4
  deriving DecidableEq

private instance : Finite Z2Fin4 :=
  Finite.of_injective Z2Fin4.val fun ⟨_⟩ ⟨_⟩ h ↦ congrArg Z2Fin4.mk h

private def z2PermHom : Equiv.Perm (Fin 2) →* Equiv.Perm (Fin 4) where
  toFun := fun σ ↦ if σ 0 = 0 then 1 else Equiv.swap 1 2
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
      simp [hσ, hτ, hst, Equiv.swap_mul_self]

private instance : MulAction (Equiv.Perm (Fin 2)) Z2Fin4 where
  smul σ x := ⟨z2PermHom σ x.val⟩
  one_smul x := by
    change (⟨z2PermHom 1 x.val⟩ : Z2Fin4) = x
    rw [map_one]
    rfl
  mul_smul σ τ x := by
    change (⟨z2PermHom (σ * τ) x.val⟩ : Z2Fin4) = ⟨z2PermHom σ (z2PermHom τ x.val)⟩
    rw [map_mul]
    rfl

private structure RegZ3 where
  val : ZMod 3
  deriving DecidableEq

private instance : Finite RegZ3 :=
  Finite.of_injective RegZ3.val fun ⟨_⟩ ⟨_⟩ h ↦ congrArg RegZ3.mk h

private instance : MulAction (Multiplicative (ZMod 3)) RegZ3 where
  smul g x := ⟨Multiplicative.toAdd g + x.val⟩
  one_smul x := by
    change (⟨Multiplicative.toAdd (1 : Multiplicative (ZMod 3)) + x.val⟩ : RegZ3) = x
    rw [toAdd_one, zero_add]
  mul_smul g h x := by
    change (⟨Multiplicative.toAdd (g * h) + x.val⟩ : RegZ3) =
      ⟨Multiplicative.toAdd g + (Multiplicative.toAdd h + x.val)⟩
    rw [toAdd_mul, add_assoc]

private structure RegZ2 where
  val : ZMod 2
  deriving DecidableEq

private instance : Finite RegZ2 :=
  Finite.of_injective RegZ2.val fun ⟨_⟩ ⟨_⟩ h ↦ congrArg RegZ2.mk h

private instance : MulAction (Multiplicative (ZMod 2)) RegZ2 where
  smul g x := ⟨Multiplicative.toAdd g + x.val⟩
  one_smul x := by
    change (⟨Multiplicative.toAdd (1 : Multiplicative (ZMod 2)) + x.val⟩ : RegZ2) = x
    rw [toAdd_one, zero_add]
  mul_smul g h x := by
    change (⟨Multiplicative.toAdd (g * h) + x.val⟩ : RegZ2) =
      ⟨Multiplicative.toAdd g + (Multiplicative.toAdd h + x.val)⟩
    rw [toAdd_mul, add_assoc]

private structure TrivFin3 where
  val : Fin 3
  deriving DecidableEq

private instance : Finite TrivFin3 :=
  Finite.of_injective TrivFin3.val fun ⟨_⟩ ⟨_⟩ h ↦ congrArg TrivFin3.mk h

private instance : MulAction Unit TrivFin3 where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private lemma finite_perm_fin2 : Finite (Equiv.Perm (Fin 2)) :=
  Finite.of_injective (fun σ : Equiv.Perm (Fin 2) ↦ decide (σ 0 = 0)) fun σ τ h ↦ by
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

/-- Non-vacuity witness: there exists a finite nontrivial `G`-set admitting a non-fixing elementary
collapsing. -/
theorem exists_nonfixing_isElementaryCollapsing :
    ∃ (G : Type) (X : Type) (_ : Group G) (_ : MulAction G X)
      (_ : Finite G) (_ : Finite X) (τ : EquivariantEnd G X),
      IsSomeElementaryCollapsing τ ∧ ¬ IsFixingElementaryCollapsing τ := by
  let x0 : Z2Fin4 := ⟨0⟩
  let x1 : Z2Fin4 := ⟨1⟩
  let x2 : Z2Fin4 := ⟨2⟩
  let x3 : Z2Fin4 := ⟨3⟩
  let τFun : Z2Fin4 → Z2Fin4 := fun x ↦ if x.val = 0 then x3 else x0
  have hτ_smul : ∀ (σ : Equiv.Perm (Fin 2)) (x : Z2Fin4),
      τFun (σ • x) = σ • τFun x := by
    intro σ x
    rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with hσ | hσ
    · change τFun ⟨(if σ 0 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 1 2) x.val⟩ =
        ⟨(if σ 0 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 1 2) (τFun x).val⟩
      rw [ite_eq_left hσ]
      rfl
    · change τFun ⟨(if σ 0 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 1 2) x.val⟩ =
        ⟨(if σ 0 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 1 2) (τFun x).val⟩
      rw [ite_eq_right (by omega : σ 0 ≠ 0)]
      rcases x with ⟨v⟩
      rcases (by omega : v = 0 ∨ v = 1 ∨ v = 2 ∨ v = 3) with rfl | rfl | rfl | rfl <;> decide
  let τ : EquivariantEnd (Equiv.Perm (Fin 2)) Z2Fin4 := EquivariantEnd.mk τFun hτ_smul
  refine ⟨Equiv.Perm (Fin 2), Z2Fin4, inferInstance, inferInstance,
    finite_perm_fin2, inferInstance, τ, ?_, ?_⟩
  · have horb : MulAction.orbit (Equiv.Perm (Fin 2)) x1 ≠
        MulAction.orbit (Equiv.Perm (Fin 2)) x3 := by
      intro heq
      have h3 : x3 ∈ MulAction.orbit (Equiv.Perm (Fin 2)) x1 := by
        rw [heq]
        exact MulAction.mem_orbit_self x3
      obtain ⟨σ, hσ⟩ := h3
      have hval : (if σ 0 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 1 2) 1 = 3 :=
        congrArg Z2Fin4.val hσ
      rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with h0' | h0'
      · rw [ite_eq_left h0'] at hval
        cases hval
      · rw [ite_eq_right (by omega : σ 0 ≠ 0)] at hval
        cases hval
    have hτ1 : τ x1 = x0 := by
      dsimp only [τ]
      rw [EquivariantEnd.mk_apply]
      decide
    have hτ3 : τ x3 = x0 := by
      dsimp only [τ]
      rw [EquivariantEnd.mk_apply]
      decide
    have hτ_eq : τ x1 = τ x3 := hτ1.trans hτ3.symm
    have hstab_eq : MulAction.stabilizer (Equiv.Perm (Fin 2)) (τ x1) =
        MulAction.stabilizer (Equiv.Perm (Fin 2)) x3 := by
      rw [hτ1]
      ext σ
      rw [MulAction.mem_stabilizer_iff, MulAction.mem_stabilizer_iff]
      rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with hσ | hσ
      · constructor <;> intro _
        · exact congrArg Z2Fin4.mk (by
            change (if σ 0 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 1 2) 3 = 3
            rw [ite_eq_left hσ]
            decide)
        · exact congrArg Z2Fin4.mk (by
            change (if σ 0 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 1 2) 0 = 0
            rw [ite_eq_left hσ]
            decide)
      · constructor <;> intro _
        · exact congrArg Z2Fin4.mk (by
            change (if σ 0 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 1 2) 3 = 3
            rw [ite_eq_right (by omega : σ 0 ≠ 0)]
            decide)
        · exact congrArg Z2Fin4.mk (by
            change (if σ 0 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 1 2) 0 = 0
            rw [ite_eq_right (by omega : σ 0 ≠ 0)]
            decide)
    have hker : mapKernel τ = collapsingKernel (G := Equiv.Perm (Fin 2)) x1 x3 := by
      refine Set.Subset.antisymm ?_
        (collapsingKernel_subset_mapKernel hτ_eq (le_of_eq hstab_eq.symm))
      rintro ⟨a, b⟩ hab
      rw [mem_mapKernel_iff] at hab
      dsimp only [τ] at hab
      rw [EquivariantEnd.mk_apply, EquivariantEnd.mk_apply] at hab
      rw [mem_collapsingKernel_iff]
      let swap01 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
      have hswap1 : swap01 • x1 = x2 := by
        have hne : swap01 0 ≠ 0 := by decide
        have hval : (if swap01 0 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 1 2) 1 = 2 := by
          rw [ite_eq_right hne]
          decide
        exact congrArg Z2Fin4.mk hval
      have hswap3 : swap01 • x3 = x3 := by
        have hne : swap01 0 ≠ 0 := by decide
        have hval : (if swap01 0 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 1 2) 3 = 3 := by
          rw [ite_eq_right hne]
          decide
        exact congrArg Z2Fin4.mk hval
      have h11 : (1 : Equiv.Perm (Fin 2)) • x1 = x1 := one_smul _ _
      have h13 : (1 : Equiv.Perm (Fin 2)) • x3 = x3 := one_smul _ _
      rcases a with ⟨va⟩
      rcases b with ⟨vb⟩
      rcases (by omega : va = 0 ∨ va = 1 ∨ va = 2 ∨ va = 3) with rfl | rfl | rfl | rfl <;>
        rcases (by omega : vb = 0 ∨ vb = 1 ∨ vb = 2 ∨ vb = 3) with rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact absurd (congrArg Z2Fin4.val hab) (by decide)
      · exact absurd (congrArg Z2Fin4.val hab) (by decide)
      · exact absurd (congrArg Z2Fin4.val hab) (by decide)
      · exact absurd (congrArg Z2Fin4.val hab) (by decide)
      · exact Or.inl (Or.inl rfl)
      · refine Or.inr ⟨1, swap01, ?_, Or.inl (by rw [h11, hswap1])⟩
        rw [MulAction.mem_stabilizer_iff, mul_one, inv_smul_eq_iff, hswap3]
      · exact Or.inl (Or.inr ⟨1, Or.inl (by rw [h11, h13])⟩)
      · exact absurd (congrArg Z2Fin4.val hab) (by decide)
      · refine Or.inr ⟨swap01, 1, ?_, Or.inl (by rw [hswap1, h11])⟩
        rw [MulAction.mem_stabilizer_iff, inv_one, one_mul, hswap3]
      · exact Or.inl (Or.inl rfl)
      · exact Or.inl (Or.inr ⟨swap01, Or.inl (by rw [hswap1, hswap3])⟩)
      · exact absurd (congrArg Z2Fin4.val hab) (by decide)
      · exact Or.inl (Or.inr ⟨1, Or.inr (by rw [h11, h13])⟩)
      · exact Or.inl (Or.inr ⟨swap01, Or.inr (by rw [hswap1, hswap3])⟩)
      · exact Or.inl (Or.inl rfl)
    exact ⟨_, _, x1, x3, ⟨horb, rfl, by rw [hstab_eq], rfl, hker⟩⟩
  · rintro ⟨H, K, x, y, _, hfix⟩
    have hτ1 : τ x1 = x0 := by
      dsimp only [τ]
      rw [EquivariantEnd.mk_apply]
      decide
    have hτ0 : τ x0 = x3 := by
      dsimp only [τ]
      rw [EquivariantEnd.mk_apply]
      decide
    have hx0_not_fix : x0 ∉ Function.fixedPoints τ := by
      rw [Function.mem_fixedPoints_iff, hτ0]
      intro h
      have hval := congrArg Z2Fin4.val h
      cases hval
    have hx0_orb : x0 ∈ MulAction.orbit (Equiv.Perm (Fin 2)) x := by
      by_contra hnot
      exact hx0_not_fix (hfix ▸ hnot)
    obtain ⟨σ, hσ⟩ := hx0_orb
    have hval : (if σ 0 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 1 2) x.val = 0 :=
      congrArg Z2Fin4.val hσ
    rcases x with ⟨vx⟩
    have hvx : vx = 0 := by
      rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with hσ0 | hσ0
      · rw [ite_eq_left hσ0] at hval
        exact hval
      · rw [ite_eq_right (by omega : σ 0 ≠ 0)] at hval
        rcases (by omega : vx = 0 ∨ vx = 1 ∨ vx = 2 ∨ vx = 3) with rfl | rfl | rfl | rfl <;>
          cases hval; rfl
    subst hvx
    have hx1_not_orb : x1 ∉ MulAction.orbit (Equiv.Perm (Fin 2)) (⟨0⟩ : Z2Fin4) := by
      rintro ⟨ρ, hρ⟩
      have hval1 : (if ρ 0 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 1 2) 0 = 1 :=
        congrArg Z2Fin4.val hρ
      rcases (by omega : ρ 0 = 0 ∨ ρ 0 = 1) with hρ0 | hρ0
      · rw [ite_eq_left hρ0] at hval1
        cases hval1
      · rw [ite_eq_right (by omega : ρ 0 ≠ 0)] at hval1
        cases hval1
    have hx1_fix : x1 ∈ Function.fixedPoints τ := by
      rw [hfix]
      exact hx1_not_orb
    rw [Function.mem_fixedPoints_iff, hτ1] at hx1_fix
    have hval01 := congrArg Z2Fin4.val hx1_fix
    cases hval01

/-- Counterexample showing `[x ↦ y] * [x ↦ y] = [x ↦ y]` can fail on a finite `G`-set when
`MulAction.orbit G x = MulAction.orbit G y`. -/
theorem exists_elemTrans_mul_elemTrans_ne_of_orbit_eq :
    ∃ (G : Type) (X : Type) (_ : Group G) (_ : MulAction G X)
      (_ : Finite G) (_ : Finite X) (x y : X)
      (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y),
      elemTrans hxy * elemTrans hxy ≠ elemTrans hxy := by
  let x0 : RegZ3 := ⟨0⟩
  let x1 : RegZ3 := ⟨1⟩
  have hstab : MulAction.stabilizer (Multiplicative (ZMod 3)) x0 ≤
      MulAction.stabilizer (Multiplicative (ZMod 3)) x1 := by
    intro g hg
    rw [MulAction.mem_stabilizer_iff] at hg ⊢
    have h0 := congrArg RegZ3.val hg
    change Multiplicative.toAdd g + 0 = 0 at h0
    rw [add_zero] at h0
    exact congrArg RegZ3.mk (by change Multiplicative.toAdd g + 1 = 1; rw [h0, zero_add])
  have hfinG : Finite (Multiplicative (ZMod 3)) :=
    Finite.of_equiv (ZMod 3) Multiplicative.toAdd.symm
  refine ⟨Multiplicative (ZMod 3), RegZ3, inferInstance, inferInstance,
    hfinG, inferInstance, x0, x1, hstab, ?_⟩
  intro heq
  have h0 := DFunLike.congr_fun heq x0
  rw [EquivariantEnd.mul_apply, elemTrans_apply_self] at h0
  let g1 : Multiplicative (ZMod 3) := Multiplicative.ofAdd (1 : ZMod 3)
  have hx1 : x1 = g1 • x0 := congrArg RegZ3.mk (by decide)
  have h0' : elemTrans hstab (g1 • x0) = x1 := by
    simpa only [← hx1] using h0
  rw [elemTrans_apply_smul] at h0'
  have hval := congrArg RegZ3.val h0'
  cases hval

/-- Counterexample showing `[x ↦ y] * [y ↦ x] = [x ↦ y]` can fail on a finite `G`-set when
`MulAction.orbit G x = MulAction.orbit G y`. -/
theorem exists_elemTrans_mul_symm_ne_of_orbit_eq :
    ∃ (G : Type) (X : Type) (_ : Group G) (_ : MulAction G X)
      (_ : Finite G) (_ : Finite X) (x y : X)
      (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y)
      (hyx : MulAction.stabilizer G y ≤ MulAction.stabilizer G x),
      elemTrans hxy * elemTrans hyx ≠ elemTrans hxy := by
  let x0 : RegZ2 := ⟨0⟩
  let x1 : RegZ2 := ⟨1⟩
  have hstab : ∀ a b : RegZ2,
      MulAction.stabilizer (Multiplicative (ZMod 2)) a ≤
        MulAction.stabilizer (Multiplicative (ZMod 2)) b := by
    intro a b g hg
    rw [MulAction.mem_stabilizer_iff] at hg ⊢
    have ha := congrArg RegZ2.val hg
    change Multiplicative.toAdd g + a.val = a.val at ha
    have hg0 : Multiplicative.toAdd g = 0 := add_right_cancel (ha.trans (zero_add a.val).symm)
    exact congrArg RegZ2.mk (by rw [hg0, zero_add])
  have hfinG : Finite (Multiplicative (ZMod 2)) :=
    Finite.of_equiv (ZMod 2) Multiplicative.toAdd.symm
  refine ⟨Multiplicative (ZMod 2), RegZ2, inferInstance, inferInstance,
    hfinG, inferInstance, x0, x1, hstab x0 x1, hstab x1 x0, ?_⟩
  intro heq
  have h0 := DFunLike.congr_fun heq x0
  have horb : MulAction.orbit (Multiplicative (ZMod 2)) x0 =
      MulAction.orbit (Multiplicative (ZMod 2)) x1 := by
    refine MulAction.orbit_eq_iff.mpr ⟨Multiplicative.ofAdd (1 : ZMod 2), ?_⟩
    exact congrArg RegZ2.mk (by decide)
  rw [elemTrans_mul_symm_of_orbit_eq (hstab x0 x1) (hstab x1 x0) horb,
    EquivariantEnd.one_apply, elemTrans_apply_self] at h0
  have hval := congrArg RegZ2.val h0
  cases hval

/-- Counterexample showing `η * [x ↦ y] = η` can fail when `η` is merely an elementary collapsing
of type `(G_x, [G_y]_{N_{G_x}})` rather than having `(x, y)` as a collapsing pair. -/
theorem exists_mul_elemTrans_ne_of_isElementaryCollapsing :
    ∃ (G : Type) (X : Type) (_ : Group G) (_ : MulAction G X)
      (_ : Finite G) (_ : Finite X) (η : EquivariantEnd G X) (x y : X)
      (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y),
      IsElementaryCollapsing η (MulAction.stabilizer G x) (MulAction.stabilizer G y) ∧
        η * elemTrans hxy ≠ η := by
  let x0 : TrivFin3 := ⟨0⟩
  let x1 : TrivFin3 := ⟨1⟩
  let x2 : TrivFin3 := ⟨2⟩
  have hstab_eq : ∀ a b : TrivFin3,
      MulAction.stabilizer Unit a = MulAction.stabilizer Unit b := fun a b ↦ by
    ext ⟨⟩
    simp [MulAction.mem_stabilizer_iff]
  have horb02 : MulAction.orbit Unit x0 ≠ MulAction.orbit Unit x2 := by
    intro heq
    have hmem : x0 ∈ MulAction.orbit Unit x2 := by
      rw [← heq]
      exact MulAction.mem_orbit_self x0
    obtain ⟨_, h⟩ := hmem
    have hval := congrArg TrivFin3.val h
    cases hval
  let η : EquivariantEnd Unit TrivFin3 := elemTrans (hstab_eq x0 x2).le
  refine ⟨Unit, TrivFin3, inferInstance, inferInstance, inferInstance, inferInstance,
    η, x0, x1, (hstab_eq x0 x1).le, ?_, ?_⟩
  · refine ⟨x0, x2, ?_⟩
    have hw := isElementaryCollapsingWitness_elemTrans (hstab_eq x0 x2).le horb02
    exact ⟨hw.orbit_ne, hw.stabilizer_eq, hw.nConj_target,
      hw.nConj_type.trans (by rw [hstab_eq x2 x1]), hw.ker_eq⟩
  · intro heq
    have h0 := DFunLike.congr_fun heq x0
    rw [EquivariantEnd.mul_apply, elemTrans_apply_self] at h0
    have h1_not : x1 ∉ MulAction.orbit Unit x0 := by
      rintro ⟨_, h⟩
      have hval := congrArg TrivFin3.val h
      cases hval
    rw [elemTrans_apply_of_not_mem (hstab_eq x0 x2).le h1_not, elemTrans_apply_self] at h0
    have hval := congrArg TrivFin3.val h0
    cases hval

end NonVacuityAndErrata

end Papers.arxiv_2503_14511
