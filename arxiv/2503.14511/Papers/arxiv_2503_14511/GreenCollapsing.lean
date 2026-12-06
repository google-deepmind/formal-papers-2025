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

public import Papers.arxiv_2503_14511.ElementaryCollapsing

/-!
# Green's Relations over Elementary Collapsings

This module formalizes the characterization of Green's relations $\mathcal{L}$, $\mathcal{R}$,
$\mathcal{H}$, and $\mathcal{D}$ on elementary collapsings and fixing elementary transformations
$[x \mapsto y]$ in the monoid $\mathrm{End}_G(X)$ of $G$-equivariant endomorphisms in Lean with
standard axioms.

## Main declarations

- `Papers.arxiv_2503_14511.greenL_elemTrans_symm` and
  `Papers.arxiv_2503_14511.not_greenR_elemTrans_symm`: `[x ↦ y]` and `[y ↦ x]` are
  $\mathcal{L}$-related whenever both exist, and are never $\mathcal{R}$-related when
  $Gx \neq Gy$.
- `Papers.arxiv_2503_14511.greenR_elemTrans_of_orbit_ne` and
  `Papers.arxiv_2503_14511.greenR_elemTrans_iff_exists_smul`: characterization of
  $\mathcal{R}$-equivalence between fixing elementary transformations $[x \mapsto y]$ and
  $[x' \mapsto y']$ via $x' \in Gx$.
- `Papers.arxiv_2503_14511.isElementaryCollapsing_of_greenL`,
  `Papers.arxiv_2503_14511.isSomeElementaryCollapsing_of_greenL`, and
  `Papers.arxiv_2503_14511.isElementaryCollapsing_of_greenH`: preservation of elementary
  collapsings and their collapsing types under $\mathcal{L}$- and $\mathcal{H}$-equivalence.
- `Papers.arxiv_2503_14511.isSomeElementaryCollapsing_iff_exists_greenR_fixing` and
  `Papers.arxiv_2503_14511.isSomeElementaryCollapsing_iff_exists_greenR_elemTrans`: on a finite
  $G$-set $X$, an endomorphism $\tau \in \mathrm{End}_G(X)$ is an elementary collapsing of some
  type if and only if it is $\mathcal{R}$-related to a fixing elementary collapsing.
- `Papers.arxiv_2503_14511.greenR_iff_range_eq_of_isSomeElementaryCollapsing`,
  `Papers.arxiv_2503_14511.conj_of_greenR_of_isElementaryCollapsing`,
  `Papers.arxiv_2503_14511.exists_eq_conjSubgroup_of_greenR_of_isElementaryCollapsing`,
  `Papers.arxiv_2503_14511.isSomeElementaryCollapsing_and_conj_of_greenR`, and
  `Papers.arxiv_2503_14511.isSomeElementaryCollapsing_and_exists_eq_conjSubgroup_of_greenR`:
  image characterization and stabilizer-conjugacy invariants of $\mathcal{R}$-related elementary
  collapsings on finite $G$-sets.
- `Papers.arxiv_2503_14511.eq_of_greenH_of_isFixingElementaryCollapsing`: uniqueness of a fixing
  elementary collapsing within its $\mathcal{H}$-class.
- `Papers.arxiv_2503_14511.isSomeElementaryCollapsing_of_greenD`: closure of elementary
  collapsings under Green's $\mathcal{D}$-relation on finite $G$-sets.

## Source correspondence

- `main.tex` (`arXiv:2503.14511v1`), Section 4:
  - Proposition 23 (`[x ↦ y] ~_L [y ↦ x]`): `greenL_elemTrans_symm`.
  - Lemma 24 (`[x ↦ y]` and `[y ↦ x]` not $\mathcal{R}$-related when `Gx ≠ Gy`):
    `not_greenR_elemTrans_symm`.
  - Proposition 25 (`[x ↦ y] ~_R [x ↦ y']`, repaired with `Gx ≠ Gy` and `Gx ≠ Gy'`):
    `greenR_elemTrans_of_orbit_ne`.
  - Proposition 26: `greenR_elemTrans_iff_exists_smul`.
  - Theorem 27 and Corollary 29 ($\mathcal{L}$- and $\mathcal{H}$-invariance of elementary
    collapsing type): `isElementaryCollapsing_of_greenL`, `isSomeElementaryCollapsing_of_greenL`,
    `isElementaryCollapsing_of_greenH`.
  - Lemma 30 (repaired with existential type quantification and `[Finite X]`):
    `isSomeElementaryCollapsing_iff_exists_greenR_fixing` and
    `isSomeElementaryCollapsing_iff_exists_greenR_elemTrans`.
  - Corollaries 33–34 and Lemma 35:
    `greenR_iff_range_eq_of_isSomeElementaryCollapsing`,
    `isSomeElementaryCollapsing_and_conj_of_greenR`,
    `isSomeElementaryCollapsing_and_exists_eq_conjSubgroup_of_greenR`,
    `conj_of_greenR_of_isElementaryCollapsing`, and
    `exists_eq_conjSubgroup_of_greenR_of_isElementaryCollapsing`.
  - Theorem 37 (uniqueness of a fixing elementary collapsing in its $\mathcal{H}$-class):
    `eq_of_greenH_of_isFixingElementaryCollapsing`.
  - Corollary 38 ($\mathcal{D}$-class closure): `isSomeElementaryCollapsing_of_greenD`.

## Formalization notes

- In Section 4 of `main.tex` (`arXiv:2503.14511v1`), Proposition 25
  claiming `[x ↦ y] ~_R [x ↦ y']` assumes only that `[x ↦ y]` and `[x ↦ y']` exist
  (`G_x ≤ G_y` and `G_x ≤ G_{y'}`), omitting `Gx ≠ Gy` and `Gx ≠ Gy'`. When `Gx = Gy` and
  `Gx ≠ Gy'`, `[x ↦ y]` is bijective whereas `[x ↦ y']` is not surjective
  (`exists_not_greenR_elemTrans_of_orbit_eq`).
- In Lemma 30, the free variables `x, y` in `(G_x, [G_y]_{N_{G_x}})` cannot be
  held fixed because $\mathcal{R}$-equivalence preserves only the conjugacy class of `G_x`
  (`exists_not_isElementaryCollapsing_same_type_of_greenR`), the forward proof's choice `[z ↦ y]`
  fails when the witness `y` lies in the missed orbit `Gz` (repaired by choosing `y' = τ x`), and
  the backward implication requires the standing finiteness hypothesis `[Finite X]` (failing on `ℕ`
  with trivial action via the successor shift,
  `exists_greenR_fixing_and_not_isElementaryCollapsing_infinite`).
- Corollaries 33–34, Lemma 35, and Corollary 38 similarly rely on `[Finite X]`.
-/

@[expose] public section

namespace Papers.arxiv_2503_14511

section PrivateHelpers

private lemma not_mem_orbit_of_orbit_ne {G X : Type*} [Group G] [MulAction G X]
    {x y : X} (horb : MulAction.orbit G x ≠ MulAction.orbit G y) :
    y ∉ MulAction.orbit G x := by
  intro hy
  exact horb (MulAction.orbit_eq_iff.mpr hy).symm

private lemma smul_mem_orbit_iff {G X : Type*} [Group G] [MulAction G X]
    (g : G) (x y : X) : g • y ∈ MulAction.orbit G x ↔ y ∈ MulAction.orbit G x := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨g⁻¹ * k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨g * k, ?_⟩⟩
  · dsimp only at hk ⊢
    rw [mul_smul, hk, inv_smul_smul]
  · dsimp only at hk ⊢
    rw [mul_smul, hk]

private lemma elemTrans_congr_right {G X : Type*} [Group G] [MulAction G X]
    {x y₁ y₂ : X} (hy : y₁ = y₂)
    (h₁ : MulAction.stabilizer G x ≤ MulAction.stabilizer G y₁)
    (h₂ : MulAction.stabilizer G x ≤ MulAction.stabilizer G y₂) :
    elemTrans h₁ = elemTrans h₂ := by
  subst hy
  rfl

end PrivateHelpers

section ElemTransGreenRelations

/-- For any `x, y : X` with `stabilizer G x ≤ stabilizer G y` and
`stabilizer G y ≤ stabilizer G x`, the elementary transformations `[x ↦ y]` and `[y ↦ x]` are
`GreenL`-related. -/
theorem greenL_elemTrans_symm {G X : Type*} [Group G] [MulAction G X] {x y : X}
    (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y)
    (hyx : MulAction.stabilizer G y ≤ MulAction.stabilizer G x) :
    Semigroup.GreenL (elemTrans hxy) (elemTrans hyx) := by
  rw [EquivariantEnd.greenL_iff]
  by_cases horb : MulAction.orbit G x = MulAction.orbit G y
  · refine ⟨⟨elemTrans hxy * elemTrans hxy, ?_⟩, ⟨elemTrans hyx * elemTrans hyx, ?_⟩⟩
    · rw [mul_assoc, elemTrans_mul_symm_of_orbit_eq hxy hyx horb, mul_one]
    · rw [mul_assoc, elemTrans_mul_symm_of_orbit_eq hyx hxy horb.symm, mul_one]
  · exact ⟨⟨elemTrans hxy, elemTrans_mul_symm hxy hyx horb⟩,
      ⟨elemTrans hyx, elemTrans_mul_symm hyx hxy (Ne.symm horb)⟩⟩

/-- When `MulAction.orbit G x ≠ MulAction.orbit G y`, the elementary transformations `[x ↦ y]`
and `[y ↦ x]` are not `GreenR`-related. -/
theorem not_greenR_elemTrans_symm {G X : Type*} [Group G] [MulAction G X] {x y : X}
    (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y)
    (hyx : MulAction.stabilizer G y ≤ MulAction.stabilizer G x)
    (horb : MulAction.orbit G x ≠ MulAction.orbit G y) :
    ¬ Semigroup.GreenR (elemTrans hxy) (elemTrans hyx) := by
  intro hR
  have hy_mem : y ∈ Set.range (elemTrans hxy) := ⟨x, elemTrans_apply_self hxy⟩
  rw [range_eq_of_greenR hR, range_elemTrans_of_orbit_ne hyx horb.symm] at hy_mem
  exact hy_mem (MulAction.mem_orbit_self y)

/-- Two fixing elementary collapsings `[x ↦ y]` and `[x ↦ y']` with the same source orbit
`MulAction.orbit G x` are `GreenR`-related. -/
theorem greenR_elemTrans_of_orbit_ne {G X : Type*} [Group G] [MulAction G X] {x y y' : X}
    (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y)
    (hxy' : MulAction.stabilizer G x ≤ MulAction.stabilizer G y')
    (horb : MulAction.orbit G x ≠ MulAction.orbit G y)
    (horb' : MulAction.orbit G x ≠ MulAction.orbit G y') :
    Semigroup.GreenR (elemTrans hxy) (elemTrans hxy') := by
  rw [EquivariantEnd.greenR_iff]
  exact ⟨⟨elemTrans hxy, elemTrans_mul_elemTrans hxy hxy' horb⟩,
    ⟨elemTrans hxy', elemTrans_mul_elemTrans hxy' hxy horb'⟩⟩

/-- Two fixing elementary collapsings `[x ↦ y]` and `[x' ↦ y']` are `GreenR`-related if and
only if `x' = g • x` for some `g : G`. -/
theorem greenR_elemTrans_iff_exists_smul {G X : Type*} [Group G] [MulAction G X]
    {x y x' y' : X}
    (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y)
    (hxy' : MulAction.stabilizer G x' ≤ MulAction.stabilizer G y')
    (horb : MulAction.orbit G x ≠ MulAction.orbit G y)
    (horb' : MulAction.orbit G x' ≠ MulAction.orbit G y') :
    Semigroup.GreenR (elemTrans hxy) (elemTrans hxy') ↔ ∃ g : G, x' = g • x := by
  constructor
  · intro hR
    have hrange := range_eq_of_greenR hR
    rw [range_elemTrans_of_orbit_ne hxy horb, range_elemTrans_of_orbit_ne hxy' horb'] at hrange
    have hx' : x' ∈ MulAction.orbit G x := by
      by_contra hnot
      have hmem : x' ∈ (MulAction.orbit G x)ᶜ := hnot
      rw [hrange] at hmem
      exact hmem (MulAction.mem_orbit_self x')
    obtain ⟨g, hg⟩ := hx'
    exact ⟨g, hg.symm⟩
  · rintro ⟨g, rfl⟩
    have hxy'' : MulAction.stabilizer G x ≤ MulAction.stabilizer G (g⁻¹ • y') := by
      have h1 := stabilizer_smul_le_stabilizer_smul hxy' g⁻¹
      rwa [inv_smul_smul] at h1
    have heq : elemTrans hxy' = elemTrans hxy'' :=
      (elemTrans_congr_right (smul_inv_smul g y') _ hxy').symm.trans
        (elemTrans_smul_smul hxy'' g)
    have horb'' : MulAction.orbit G x ≠ MulAction.orbit G (g⁻¹ • y') := by
      rwa [← MulAction.orbit_smul g x, MulAction.orbit_smul g⁻¹ y']
    rw [heq]
    exact greenR_elemTrans_of_orbit_ne hxy hxy'' horb horb''

end ElemTransGreenRelations

section GreenLAndGreenHPreservation

/-- If `τ` is an elementary collapsing of type `(H, [K]_{N_H})` and `Semigroup.GreenL τ η`, then
`η` is also an elementary collapsing of type `(H, [K]_{N_H})`. -/
theorem isElementaryCollapsing_of_greenL {G X : Type*} [Group G] [MulAction G X]
    {τ η : EquivariantEnd G X} {H K : Subgroup G}
    (hτ : IsElementaryCollapsing τ H K) (hL : Semigroup.GreenL τ η) :
    IsElementaryCollapsing η H K := by
  obtain ⟨x, y, hw⟩ := hτ
  have hstab := stabilizer_apply_eq_of_greenL hL x
  have hker := greenL_iff_mapKernel_eq.mp hL
  refine ⟨x, y, ⟨hw.orbit_ne, hw.stabilizer_eq, ?_, ?_, ?_⟩⟩
  · rw [← hstab]
    exact hw.nConj_target
  · rw [← hstab]
    exact hw.nConj_type
  · exact hker.symm.trans hw.ker_eq

/-- If `τ` is an elementary collapsing of some type and `Semigroup.GreenL τ η`, then `η` is also
an elementary collapsing of some type. -/
theorem isSomeElementaryCollapsing_of_greenL {G X : Type*} [Group G] [MulAction G X]
    {τ η : EquivariantEnd G X}
    (hτ : IsSomeElementaryCollapsing τ) (hL : Semigroup.GreenL τ η) :
    IsSomeElementaryCollapsing η := by
  obtain ⟨H, K, hτHK⟩ := hτ
  exact ⟨H, K, isElementaryCollapsing_of_greenL hτHK hL⟩

/-- If `τ` is an elementary collapsing of type `(H, [K]_{N_H})` and `Semigroup.GreenH τ η`, then
`η` is also an elementary collapsing of type `(H, [K]_{N_H})`. -/
theorem isElementaryCollapsing_of_greenH {G X : Type*} [Group G] [MulAction G X]
    {τ η : EquivariantEnd G X} {H K : Subgroup G}
    (hτ : IsElementaryCollapsing τ H K) (hH : Semigroup.GreenH τ η) :
    IsElementaryCollapsing η H K :=
  isElementaryCollapsing_of_greenL hτ hH.greenL

end GreenLAndGreenHPreservation

section GreenRAndGreenDCharacterization

/-- On a finite `G`-set `X`, an endomorphism `τ` is an elementary collapsing of some type if and
only if there exists a fixing elementary collapsing `η` with `Semigroup.GreenR τ η`. -/
theorem isSomeElementaryCollapsing_iff_exists_greenR_fixing {G X : Type*}
    [Group G] [MulAction G X] [Finite X] (τ : EquivariantEnd G X) :
    IsSomeElementaryCollapsing τ ↔
      ∃ η : EquivariantEnd G X, IsFixingElementaryCollapsing η ∧ Semigroup.GreenR τ η := by
  constructor
  · rintro ⟨H, K, x, y, hw⟩
    obtain ⟨z, hrange, hstab⟩ := hw.range_eq_compl
    have hy'_not : τ x ∉ MulAction.orbit G z := by
      rw [← Set.mem_compl_iff, ← hrange]
      exact ⟨x, rfl⟩
    have horb' : MulAction.orbit G z ≠ MulAction.orbit G (τ x) := by
      intro heq
      exact hy'_not (heq ▸ MulAction.mem_orbit_self (τ x))
    have hzy' : MulAction.stabilizer G z ≤ MulAction.stabilizer G (τ x) :=
      hstab.symm.le.trans (exists_equivariantEnd_apply_eq_iff.mp ⟨τ, rfl⟩)
    let η : EquivariantEnd G X := elemTrans hzy'
    refine ⟨η, isFixingElementaryCollapsing_elemTrans hzy' horb', ?_⟩
    obtain ⟨σ, hσ_bij, hσ_smul, hσ_compl⟩ := exists_bijectiveSupport hw hrange hstab
    obtain ⟨u, rfl⟩ := EquivariantEnd.isUnit_iff_bijective.mpr hσ_bij
    let σInv : EquivariantEnd G X := ↑u⁻¹
    have hu_inv : (u : EquivariantEnd G X) * σInv = 1 := u.mul_inv
    have hητ : η * τ = τ := by
      ext t
      rw [EquivariantEnd.mul_apply]
      have ht : τ t ∉ MulAction.orbit G z := by
        rw [← Set.mem_compl_iff, ← hrange]
        exact ⟨t, rfl⟩
      exact elemTrans_apply_of_not_mem hzy' ht
    have hτm : τ * (σInv * η) = η := by
      ext t
      rw [EquivariantEnd.mul_apply, EquivariantEnd.mul_apply]
      have hηt : η t ∉ MulAction.orbit G z := by
        have hmem : η t ∈ Set.range (elemTrans hzy') := ⟨t, rfl⟩
        rwa [range_elemTrans_of_orbit_ne hzy' horb'] at hmem
      have hnot : σInv (η t) ∉ MulAction.orbit G x := by
        rintro ⟨g, hg⟩
        apply hηt
        refine ⟨g, ?_⟩
        dsimp only at hg
        calc
          g • z = (u : EquivariantEnd G X) (g • x) := (hσ_smul g).symm
          _ = (u : EquivariantEnd G X) (σInv (η t)) := by rw [hg]
          _ = ((u : EquivariantEnd G X) * σInv) (η t) := rfl
          _ = η t := by rw [hu_inv, EquivariantEnd.one_apply]
      calc
        τ (σInv (η t)) = (u : EquivariantEnd G X) (σInv (η t)) := (hσ_compl _ hnot).symm
        _ = ((u : EquivariantEnd G X) * σInv) (η t) := rfl
        _ = η t := by rw [hu_inv, EquivariantEnd.one_apply]
    exact EquivariantEnd.greenR_iff.mpr ⟨⟨τ, hητ⟩, ⟨σInv * η, hτm⟩⟩
  · rintro ⟨η, hη, hR⟩
    obtain ⟨x', y', hxy', horb', rfl⟩ := exists_eq_elemTrans_of_isFixingElementaryCollapsing hη
    obtain ⟨_, ⟨m₂, hm₂⟩⟩ := EquivariantEnd.greenR_iff.mp hR
    have hrange_τ : Set.range τ = (MulAction.orbit G x')ᶜ :=
      (range_eq_of_greenR hR).trans (range_elemTrans_of_orbit_ne hxy' horb')
    have hm₂_inj : Set.InjOn m₂ (MulAction.orbit G x')ᶜ := by
      intro a ha b hb hab
      calc
        a = elemTrans hxy' a := (elemTrans_apply_of_not_mem hxy' ha).symm
        _ = (τ * m₂) a := by rw [hm₂]
        _ = τ (m₂ b) := by rw [EquivariantEnd.mul_apply, hab]
        _ = (τ * m₂) b := rfl
        _ = elemTrans hxy' b := by rw [hm₂]
        _ = b := elemTrans_apply_of_not_mem hxy' hb
    let Y : SubMulAction G X :=
      { carrier := (MulAction.orbit G x')ᶜ
        smul_mem' := fun g w hw ↦ (smul_mem_orbit_iff g x' w).not.mpr hw }
    let f : Y →[G] X :=
      { toFun := fun w ↦ m₂ w.1
        map_smul' := fun g w ↦ m₂.map_smul g w.1 }
    have hf_inj : Function.Injective f := fun a b hab ↦ Subtype.ext (hm₂_inj a.2 b.2 hab)
    obtain ⟨F, hF_bij, hF_ext⟩ := exists_bijective_extension_of_subMulAction Y f hf_inj
    let z : X := F x'
    have hstab : MulAction.stabilizer G z = MulAction.stabilizer G x' :=
      (exists_bijective_equivariantEnd_apply_eq_iff.mp ⟨F, hF_bij, rfl⟩).symm
    have hF_pre : ∀ u : X, u ∉ MulAction.orbit G z →
        ∃ w : X, w ∉ MulAction.orbit G x' ∧ u = m₂ w := by
      intro u hu
      obtain ⟨w, rfl⟩ := hF_bij.surjective u
      have hw : w ∉ MulAction.orbit G x' := by
        rintro ⟨g, rfl⟩
        exact hu ⟨g, (F.map_smul g x').symm⟩
      exact ⟨w, hw, hF_ext ⟨w, hw⟩⟩
    have hinj_τ : Set.InjOn τ (MulAction.orbit G z)ᶜ := by
      intro u₁ hu₁ u₂ hu₂ hτu
      obtain ⟨w₁, hw₁, rfl⟩ := hF_pre u₁ hu₁
      obtain ⟨w₂, hw₂, rfl⟩ := hF_pre u₂ hu₂
      have hw_eq : w₁ = w₂ := by
        calc
          w₁ = elemTrans hxy' w₁ := (elemTrans_apply_of_not_mem hxy' hw₁).symm
          _ = (τ * m₂) w₁ := by rw [hm₂]
          _ = τ (m₂ w₂) := by rw [EquivariantEnd.mul_apply, hτu]
          _ = (τ * m₂) w₂ := rfl
          _ = elemTrans hxy' w₂ := by rw [hm₂]
          _ = w₂ := elemTrans_apply_of_not_mem hxy' hw₂
      rw [hw_eq]
    exact (isSomeElementaryCollapsing_iff τ).mpr ⟨z, x', hinj_τ, hrange_τ, hstab⟩

/-- On a finite `G`-set `X`, an endomorphism `τ` is an elementary collapsing of some type if and
only if there exist `x', y' : X` with `MulAction.orbit G x' ≠ MulAction.orbit G y'` and
`Semigroup.GreenR τ (elemTrans hxy')`. -/
theorem isSomeElementaryCollapsing_iff_exists_greenR_elemTrans {G X : Type*}
    [Group G] [MulAction G X] [Finite X] (τ : EquivariantEnd G X) :
    IsSomeElementaryCollapsing τ ↔
      ∃ (x' y' : X) (hxy' : MulAction.stabilizer G x' ≤ MulAction.stabilizer G y'),
        MulAction.orbit G x' ≠ MulAction.orbit G y' ∧ Semigroup.GreenR τ (elemTrans hxy') := by
  rw [isSomeElementaryCollapsing_iff_exists_greenR_fixing]
  refine ⟨fun ⟨η, hη, hR⟩ ↦ ?_, fun ⟨x', y', hxy', horb', hR⟩ ↦ ?_⟩
  · obtain ⟨x', y', hxy', horb', rfl⟩ := exists_eq_elemTrans_of_isFixingElementaryCollapsing hη
    exact ⟨x', y', hxy', horb', hR⟩
  · exact ⟨elemTrans hxy', isFixingElementaryCollapsing_elemTrans hxy' horb', hR⟩

/-- On a finite `G`-set `X`, two elementary collapsings `τ` and `η` are `GreenR`-related if and
only if they have the same range. -/
theorem greenR_iff_range_eq_of_isSomeElementaryCollapsing {G X : Type*}
    [Group G] [MulAction G X] [Finite X] {τ η : EquivariantEnd G X}
    (hτ : IsSomeElementaryCollapsing τ) (hη : IsSomeElementaryCollapsing η) :
    Semigroup.GreenR τ η ↔ Set.range τ = Set.range η := by
  refine ⟨range_eq_of_greenR, fun hrange ↦ ?_⟩
  obtain ⟨x₁, y₁, hx₁y₁, horb₁, hR₁⟩ :=
    (isSomeElementaryCollapsing_iff_exists_greenR_elemTrans τ).mp hτ
  obtain ⟨x₂, y₂, hx₂y₂, horb₂, hR₂⟩ :=
    (isSomeElementaryCollapsing_iff_exists_greenR_elemTrans η).mp hη
  have horb_compl : (MulAction.orbit G x₁)ᶜ = (MulAction.orbit G x₂)ᶜ := by
    rw [← range_elemTrans_of_orbit_ne hx₁y₁ horb₁, ← range_eq_of_greenR hR₁, hrange,
      range_eq_of_greenR hR₂, range_elemTrans_of_orbit_ne hx₂y₂ horb₂]
  have hx₂ : x₂ ∈ MulAction.orbit G x₁ := by
    by_contra hnot
    have hmem : x₂ ∈ (MulAction.orbit G x₁)ᶜ := hnot
    rw [horb_compl] at hmem
    exact hmem (MulAction.mem_orbit_self x₂)
  obtain ⟨g, hg⟩ := hx₂
  have hR₁₂ : Semigroup.GreenR (elemTrans hx₁y₁) (elemTrans hx₂y₂) :=
    (greenR_elemTrans_iff_exists_smul hx₁y₁ hx₂y₂ horb₁ horb₂).mpr ⟨g, hg.symm⟩
  exact hR₁.trans (hR₁₂.trans hR₂.symm)

/-- On a finite `G`-set `X`, if `τ` and `η` are `GreenR`-related elementary collapsings of types
`(H, [K]_{N_H})` and `(H', [K']_{N_{H'}})` respectively, then `H` and `H'` are conjugate in
`G`. -/
theorem conj_of_greenR_of_isElementaryCollapsing {G X : Type*}
    [Group G] [MulAction G X] [Finite X] {τ η : EquivariantEnd G X} {H K H' K' : Subgroup G}
    (hτ : IsElementaryCollapsing τ H K) (hη : IsElementaryCollapsing η H' K')
    (hR : Semigroup.GreenR τ η) :
    conjClass H = conjClass H' := by
  obtain ⟨x, y, hwτ⟩ := hτ
  obtain ⟨x', y', hwη⟩ := hη
  obtain ⟨z, hrange_τ, hstab_xz⟩ := hwτ.range_eq_compl
  obtain ⟨z', hrange_η, hstab_x'z'⟩ := hwη.range_eq_compl
  have horb_compl : (MulAction.orbit G z)ᶜ = (MulAction.orbit G z')ᶜ := by
    rw [← hrange_τ, range_eq_of_greenR hR, hrange_η]
  have hz' : z' ∈ MulAction.orbit G z := by
    by_contra hnot
    have hmem : z' ∈ (MulAction.orbit G z)ᶜ := hnot
    rw [horb_compl] at hmem
    exact hmem (MulAction.mem_orbit_self z')
  obtain ⟨g, hg⟩ := hz'
  dsimp only at hg
  have hH' : H' = conjSubgroup g⁻¹ H := by
    calc
      H' = MulAction.stabilizer G x' := hwη.stabilizer_eq.symm
      _ = MulAction.stabilizer G z' := hstab_x'z'
      _ = MulAction.stabilizer G (g • z) := by rw [hg]
      _ = conjSubgroup g⁻¹ (MulAction.stabilizer G z) := stabilizer_smul_eq g z
      _ = conjSubgroup g⁻¹ (MulAction.stabilizer G x) := by rw [hstab_xz]
      _ = conjSubgroup g⁻¹ H := by rw [hwτ.stabilizer_eq]
  exact (conjClass_eq_iff.mpr ⟨g⁻¹, hH'⟩).symm

/-- On a finite `G`-set `X`, if `τ` and `η` are `GreenR`-related elementary collapsings of types
`(H, [K]_{N_H})` and `(H', [K']_{N_{H'}})` respectively, then `H' = conjSubgroup g H` for some
`g : G`. -/
theorem exists_eq_conjSubgroup_of_greenR_of_isElementaryCollapsing {G X : Type*}
    [Group G] [MulAction G X] [Finite X] {τ η : EquivariantEnd G X} {H K H' K' : Subgroup G}
    (hτ : IsElementaryCollapsing τ H K) (hη : IsElementaryCollapsing η H' K')
    (hR : Semigroup.GreenR τ η) :
    ∃ g : G, H' = conjSubgroup g H :=
  conjClass_eq_iff.mp (conj_of_greenR_of_isElementaryCollapsing hτ hη hR).symm

/-- On a finite `G`-set `X`, if `τ` is an elementary collapsing of type `(H, [K]_{N_H})` and
`Semigroup.GreenR τ η`, then `η` is an elementary collapsing of some type `(H', [K']_{N_{H'}})`
with `conjClass H = conjClass H'`. -/
theorem isSomeElementaryCollapsing_and_conj_of_greenR {G X : Type*}
    [Group G] [MulAction G X] [Finite X] {τ η : EquivariantEnd G X} {H K : Subgroup G}
    (hτ : IsElementaryCollapsing τ H K) (hR : Semigroup.GreenR τ η) :
    ∃ H' K' : Subgroup G, IsElementaryCollapsing η H' K' ∧ conjClass H = conjClass H' := by
  obtain ⟨φ, hφ, hRφ⟩ :=
    (isSomeElementaryCollapsing_iff_exists_greenR_fixing τ).mp ⟨H, K, hτ⟩
  obtain ⟨H', K', hη⟩ :=
    (isSomeElementaryCollapsing_iff_exists_greenR_fixing η).mpr ⟨φ, hφ, hR.symm.trans hRφ⟩
  exact ⟨H', K', hη, conj_of_greenR_of_isElementaryCollapsing hτ hη hR⟩

/-- On a finite `G`-set `X`, if `τ` is an elementary collapsing of type `(H, [K]_{N_H})` and
`Semigroup.GreenR τ η`, then `η` is an elementary collapsing of some type `(H', [K']_{N_{H'}})`
with `H' = conjSubgroup g H` for some `g : G`. -/
theorem isSomeElementaryCollapsing_and_exists_eq_conjSubgroup_of_greenR {G X : Type*}
    [Group G] [MulAction G X] [Finite X] {τ η : EquivariantEnd G X} {H K : Subgroup G}
    (hτ : IsElementaryCollapsing τ H K) (hR : Semigroup.GreenR τ η) :
    ∃ H' K' : Subgroup G, IsElementaryCollapsing η H' K' ∧ ∃ g : G, H' = conjSubgroup g H := by
  obtain ⟨H', K', hη, hconj⟩ := isSomeElementaryCollapsing_and_conj_of_greenR hτ hR
  exact ⟨H', K', hη, conjClass_eq_iff.mp hconj.symm⟩

/-- There is at most one fixing elementary collapsing in each `GreenH`-class of
`EquivariantEnd G X`. -/
theorem eq_of_greenH_of_isFixingElementaryCollapsing {G X : Type*}
    [Group G] [MulAction G X] {τ η : EquivariantEnd G X}
    (hτ : IsFixingElementaryCollapsing τ) (hη : IsFixingElementaryCollapsing η)
    (hH : Semigroup.GreenH τ η) :
    τ = η := by
  obtain ⟨x, y, hxy, horb, rfl⟩ := exists_eq_elemTrans_of_isFixingElementaryCollapsing hτ
  obtain ⟨x', y', hxy', horb', rfl⟩ := exists_eq_elemTrans_of_isFixingElementaryCollapsing hη
  obtain ⟨g, rfl⟩ := (greenR_elemTrans_iff_exists_smul hxy hxy' horb horb').mp hH.greenR
  have hker := greenL_iff_mapKernel_eq.mp hH.greenL
  have hy_not : y ∉ MulAction.orbit G x := not_mem_orbit_of_orbit_ne horb
  have hτxy : elemTrans hxy x = elemTrans hxy y := by
    rw [elemTrans_apply_self, elemTrans_apply_of_not_mem hxy hy_not]
  have hηxy : elemTrans hxy' x = elemTrans hxy' y := by
    change (x, y) ∈ mapKernel (elemTrans hxy')
    rw [← hker, mem_mapKernel_iff]
    exact hτxy
  have hy_not' : y ∉ MulAction.orbit G (g • x) := by
    rwa [MulAction.orbit_smul]
  have hηy : elemTrans hxy' y = y := elemTrans_apply_of_not_mem hxy' hy_not'
  have hηx : elemTrans hxy' x = g⁻¹ • y' := by
    calc
      elemTrans hxy' x = elemTrans hxy' (g⁻¹ • (g • x)) := by rw [inv_smul_smul]
      _ = g⁻¹ • elemTrans hxy' (g • x) := (elemTrans hxy').map_smul g⁻¹ (g • x)
      _ = g⁻¹ • y' := by rw [elemTrans_apply_self]
  have hy' : y' = g • y := by
    rw [hηx, hηy, inv_smul_eq_iff] at hηxy
    exact hηxy
  have heq₁ : elemTrans hxy' = elemTrans (stabilizer_smul_le_stabilizer_smul hxy g) :=
    elemTrans_congr_right hy' hxy' (stabilizer_smul_le_stabilizer_smul hxy g)
  exact (heq₁.trans (elemTrans_smul_smul hxy g)).symm

/-- On a finite `G`-set `X`, every element in the `GreenD`-class of an elementary collapsing is
also an elementary collapsing of some type. -/
theorem isSomeElementaryCollapsing_of_greenD {G X : Type*}
    [Group G] [MulAction G X] [Finite X] {τ η : EquivariantEnd G X}
    (hτ : IsSomeElementaryCollapsing τ) (hD : Semigroup.GreenD τ η) :
    IsSomeElementaryCollapsing η := by
  obtain ⟨φ, hL, hR⟩ := EquivariantEnd.greenD_iff.mp hD
  obtain ⟨H, K, hτHK⟩ := hτ
  obtain ⟨H', K', hηHK, _⟩ :=
    isSomeElementaryCollapsing_and_conj_of_greenR (isElementaryCollapsing_of_greenL hτHK hL) hR
  exact ⟨H', K', hηHK⟩

end GreenRAndGreenDCharacterization

section NonVacuityAndErrata

private structure TrivFin2 where
  val : Fin 2
  deriving DecidableEq

private instance : Finite TrivFin2 :=
  Finite.of_injective TrivFin2.val fun ⟨_⟩ ⟨_⟩ h ↦ congrArg TrivFin2.mk h

private instance : MulAction Unit TrivFin2 where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private structure TrivNat where
  val : ℕ
  deriving DecidableEq

private instance : MulAction Unit TrivNat where
  smul _ x := x
  one_smul _ := rfl
  mul_smul _ _ _ := rfl

private structure Swap01Fin4 where
  val : Fin 4
  deriving DecidableEq

private instance : Finite Swap01Fin4 :=
  Finite.of_injective Swap01Fin4.val fun ⟨_⟩ ⟨_⟩ h ↦ congrArg Swap01Fin4.mk h

private def swap01Hom : Equiv.Perm (Fin 2) →* Equiv.Perm (Fin 4) where
  toFun := fun σ ↦ if σ 0 = 0 then 1 else Equiv.swap 0 1
  map_one' := by simp
  map_mul' := fun σ τ ↦ by
    rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with hσ | hσ <;>
      rcases (by omega : τ 0 = 0 ∨ τ 0 = 1) with hτ | hτ
    · have hst : (σ * τ) 0 = 0 := by simp [Equiv.Perm.mul_apply, hτ, hσ]
      simp [hσ, hτ, hst]
    · have hσ1 : σ 1 = 1 := by have := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0); omega
      have hst : (σ * τ) 0 = 1 := by simp [Equiv.Perm.mul_apply, hτ, hσ1]
      simp [hσ, hτ, hst]
    · have hst : (σ * τ) 0 = 1 := by simp [Equiv.Perm.mul_apply, hτ, hσ]
      simp [hσ, hτ, hst]
    · have hσ1 : σ 1 = 0 := by have := σ.injective.ne (by decide : (1 : Fin 2) ≠ 0); omega
      have hst : (σ * τ) 0 = 0 := by simp [Equiv.Perm.mul_apply, hτ, hσ1]
      simp [hσ, hτ, hst, Equiv.swap_mul_self]

private instance : MulAction (Equiv.Perm (Fin 2)) Swap01Fin4 where
  smul σ x := ⟨swap01Hom σ x.val⟩
  one_smul x := by
    change (⟨swap01Hom 1 x.val⟩ : Swap01Fin4) = x
    rw [map_one]
    rfl
  mul_smul σ τ x := by
    change (⟨swap01Hom (σ * τ) x.val⟩ : Swap01Fin4) = ⟨swap01Hom σ (swap01Hom τ x.val)⟩
    rw [map_mul]
    rfl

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

private lemma not_mem_orbit_swap01Fin4_zero {v : Fin 4} (hv : v = 2 ∨ v = 3) :
    (⟨v⟩ : Swap01Fin4) ∉ MulAction.orbit (Equiv.Perm (Fin 2)) ⟨0⟩ := by
  rintro ⟨σ, hσ⟩
  have hval : (if σ 0 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 0 1) 0 = v :=
    congrArg Swap01Fin4.val hσ
  rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with hσ0 | hσ0
  · rw [ite_eq_left hσ0] at hval
    rcases hv with rfl | rfl <;> cases hval
  · rw [ite_eq_right (by omega : σ 0 ≠ 0)] at hval
    rcases hv with rfl | rfl <;> cases hval

/-- Counterexample showing `[x ↦ y]` and `[x ↦ y']` need not be `GreenR`-related when
`MulAction.orbit G x = MulAction.orbit G y` and `MulAction.orbit G x ≠ MulAction.orbit G y'`. -/
theorem exists_not_greenR_elemTrans_of_orbit_eq :
    ∃ (G : Type) (X : Type) (_ : Group G) (_ : MulAction G X)
      (_ : Finite G) (_ : Finite X) (x y y' : X)
      (hxy : MulAction.stabilizer G x ≤ MulAction.stabilizer G y)
      (hxy' : MulAction.stabilizer G x ≤ MulAction.stabilizer G y'),
      ¬ Semigroup.GreenR (elemTrans hxy) (elemTrans hxy') := by
  let x0 : TrivFin2 := ⟨0⟩
  let x1 : TrivFin2 := ⟨1⟩
  have hstab : ∀ a b : TrivFin2, MulAction.stabilizer Unit a ≤ MulAction.stabilizer Unit b :=
    fun _ _ _ _ ↦ rfl
  refine ⟨Unit, TrivFin2, inferInstance, inferInstance, inferInstance, inferInstance,
    x0, x0, x1, hstab x0 x0, hstab x0 x1, ?_⟩
  intro hR
  have h0 : x0 ∈ Set.range (elemTrans (hstab x0 x0)) := ⟨x0, elemTrans_apply_self (hstab x0 x0)⟩
  rw [range_eq_of_greenR hR] at h0
  obtain ⟨⟨vt⟩, ht⟩ := h0
  rcases (by omega : vt = 0 ∨ vt = 1) with rfl | rfl
  · change elemTrans (hstab x0 x1) x0 = x0 at ht
    rw [elemTrans_apply_self] at ht
    cases congrArg TrivFin2.val ht
  · have hnot : x1 ∉ MulAction.orbit Unit x0 := by
      rintro ⟨_, h⟩
      cases congrArg TrivFin2.val h
    change elemTrans (hstab x0 x1) x1 = x0 at ht
    rw [elemTrans_apply_of_not_mem (hstab x0 x1) hnot] at ht
    cases congrArg TrivFin2.val ht

/-- Counterexample showing `τ` can be `GreenR`-related to a fixing elementary collapsing without
being an elementary collapsing of the fixed type `(G_x, [G_y]_{N_{G_x}})`. -/
theorem exists_not_isElementaryCollapsing_same_type_of_greenR :
    ∃ (G : Type) (X : Type) (_ : Group G) (_ : MulAction G X)
      (_ : Finite G) (_ : Finite X) (x y : X) (τ : EquivariantEnd G X),
      (∃ η : EquivariantEnd G X, IsFixingElementaryCollapsing η ∧ Semigroup.GreenR τ η) ∧
        ¬ IsElementaryCollapsing τ (MulAction.stabilizer G x) (MulAction.stabilizer G y) := by
  let x0 : Swap01Fin4 := ⟨0⟩
  let x2 : Swap01Fin4 := ⟨2⟩
  let x3 : Swap01Fin4 := ⟨3⟩
  have hfix : ∀ (v : Fin 4), v = 2 ∨ v = 3 →
      MulAction.stabilizer (Equiv.Perm (Fin 2)) (⟨v⟩ : Swap01Fin4) = ⊤ := by
    intro v hv
    rw [Subgroup.eq_top_iff']
    intro σ
    rw [MulAction.mem_stabilizer_iff]
    refine congrArg Swap01Fin4.mk ?_
    change (if σ 0 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 0 1) v = v
    rcases (by omega : σ 0 = 0 ∨ σ 0 = 1) with hσ | hσ
    · rw [ite_eq_left hσ]
      rfl
    · rw [ite_eq_right (by omega : σ 0 ≠ 0)]
      rcases hv with rfl | rfl <;> decide
  have h02 : MulAction.stabilizer (Equiv.Perm (Fin 2)) x0 ≤
      MulAction.stabilizer (Equiv.Perm (Fin 2)) x2 := by
    rw [hfix 2 (Or.inl rfl)]
    exact le_top
  have horb02 : MulAction.orbit (Equiv.Perm (Fin 2)) x0 ≠
      MulAction.orbit (Equiv.Perm (Fin 2)) x2 := by
    intro heq
    exact not_mem_orbit_swap01Fin4_zero (Or.inl rfl) (heq ▸ MulAction.mem_orbit_self x2)
  let τ : EquivariantEnd (Equiv.Perm (Fin 2)) Swap01Fin4 := elemTrans h02
  refine ⟨Equiv.Perm (Fin 2), Swap01Fin4, inferInstance, inferInstance,
    finite_perm_fin2, inferInstance, x2, x3, τ,
    ⟨τ, isFixingElementaryCollapsing_elemTrans h02 horb02, Semigroup.GreenR.refl τ⟩, ?_⟩
  rintro ⟨a, b, hw⟩
  have ha_top : MulAction.stabilizer (Equiv.Perm (Fin 2)) a = ⊤ :=
    hw.stabilizer_eq.trans (hfix 2 (Or.inl rfl))
  have hb_top : MulAction.stabilizer (Equiv.Perm (Fin 2)) b = ⊤ := by
    have hconj := hw.nConj_type.symm.trans hw.nConj_target.symm
    obtain ⟨n, _, hn⟩ := (mem_nConjugacyClass_iff _ _ _).mp
      ((nConjugacyClass_eq_iff _).mp hconj)
    rw [hfix 3 (Or.inr rfl)] at hn
    rw [Subgroup.eq_top_iff']
    intro g
    have hmem : n⁻¹ * g * n ∈ conjSubgroup n (MulAction.stabilizer (Equiv.Perm (Fin 2)) b) := by
      rw [← hn]
      trivial
    rw [mem_conjSubgroup_iff, ← mul_assoc n (n⁻¹ * g) n, mul_inv_cancel_left,
      mul_inv_cancel_right] at hmem
    exact hmem
  have h23 : ∀ u : Swap01Fin4,
      MulAction.stabilizer (Equiv.Perm (Fin 2)) u = ⊤ → u = x2 ∨ u = x3 := by
    rintro ⟨vu⟩ hu
    let swap01 : Equiv.Perm (Fin 2) := Equiv.swap 0 1
    have hmem : swap01 ∈ MulAction.stabilizer (Equiv.Perm (Fin 2)) (⟨vu⟩ : Swap01Fin4) := by
      rw [hu]
      trivial
    rw [MulAction.mem_stabilizer_iff] at hmem
    have hval := congrArg Swap01Fin4.val hmem
    change (if swap01 0 = 0 then (1 : Equiv.Perm (Fin 4)) else Equiv.swap 0 1) vu = vu at hval
    have hne : swap01 0 ≠ 0 := by decide
    rw [ite_eq_right hne] at hval
    rcases (by omega : vu = 0 ∨ vu = 1 ∨ vu = 2 ∨ vu = 3) with rfl | rfl | rfl | rfl
    · cases hval
    · cases hval
    · exact Or.inl rfl
    · exact Or.inr rfl
  have hτ23 : τ x2 ≠ τ x3 := by
    change elemTrans h02 x2 ≠ elemTrans h02 x3
    rw [elemTrans_apply_of_not_mem h02 (not_mem_orbit_swap01Fin4_zero (Or.inl rfl)),
      elemTrans_apply_of_not_mem h02 (not_mem_orbit_swap01Fin4_zero (Or.inr rfl))]
    intro h
    cases congrArg Swap01Fin4.val h
  rcases h23 a ha_top with rfl | rfl <;> rcases h23 b hb_top with rfl | rfl
  · exact hw.orbit_ne rfl
  · exact hτ23 hw.apply_eq
  · exact hτ23 hw.apply_eq.symm
  · exact hw.orbit_ne rfl

/-- Counterexample showing that without `[Finite X]`, an endomorphism can be `GreenR`-related to
a fixing elementary collapsing without being an elementary collapsing. -/
theorem exists_greenR_fixing_and_not_isElementaryCollapsing_infinite :
    ∃ (G : Type) (X : Type) (_ : Group G) (_ : MulAction G X)
      (τ η : EquivariantEnd G X),
      IsFixingElementaryCollapsing η ∧ Semigroup.GreenR τ η ∧ ¬ IsSomeElementaryCollapsing τ := by
  let x0 : TrivNat := ⟨0⟩
  let x1 : TrivNat := ⟨1⟩
  have h01 : MulAction.stabilizer Unit x0 ≤ MulAction.stabilizer Unit x1 := fun _ _ ↦ rfl
  have horb01 : MulAction.orbit Unit x0 ≠ MulAction.orbit Unit x1 := by
    intro heq
    have hmem : x1 ∈ MulAction.orbit Unit x0 := heq ▸ MulAction.mem_orbit_self x1
    obtain ⟨_, h⟩ := hmem
    cases congrArg TrivNat.val h
  let τ : EquivariantEnd Unit TrivNat := EquivariantEnd.mk (fun n ↦ ⟨n.val + 1⟩) fun _ _ ↦ rfl
  let m : EquivariantEnd Unit TrivNat := EquivariantEnd.mk (fun n ↦ ⟨n.val - 1⟩) fun _ _ ↦ rfl
  let η : EquivariantEnd Unit TrivNat := elemTrans h01
  refine ⟨Unit, TrivNat, inferInstance, inferInstance, τ, η,
    isFixingElementaryCollapsing_elemTrans h01 horb01, ?_, ?_⟩
  · rw [EquivariantEnd.greenR_iff]
    refine ⟨⟨τ, ?_⟩, ⟨m, ?_⟩⟩
    · ext ⟨n⟩
      have hnot : τ ⟨n⟩ ∉ MulAction.orbit Unit x0 := by
        rintro ⟨_, h⟩
        cases congrArg TrivNat.val h
      rw [EquivariantEnd.mul_apply]
      exact elemTrans_apply_of_not_mem h01 hnot
    · ext ⟨n⟩
      cases n with
      | zero =>
        change τ (m x0) = elemTrans h01 x0
        rw [elemTrans_apply_self]
        rfl
      | succ k =>
        have hnot : (⟨k + 1⟩ : TrivNat) ∉ MulAction.orbit Unit x0 := by
          rintro ⟨_, h⟩
          cases congrArg TrivNat.val h
        change τ (m ⟨k + 1⟩) = elemTrans h01 ⟨k + 1⟩
        rw [elemTrans_apply_of_not_mem h01 hnot]
        rfl
  · rintro ⟨H, K, a, b, hw⟩
    have hab : a = b := congrArg TrivNat.mk (Nat.succ.inj (congrArg TrivNat.val hw.apply_eq))
    subst hab
    exact hw.orbit_ne rfl

end NonVacuityAndErrata

end Papers.arxiv_2503_14511
