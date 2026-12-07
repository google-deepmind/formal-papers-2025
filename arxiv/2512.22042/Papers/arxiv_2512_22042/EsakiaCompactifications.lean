module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rodrigo Nicolau Almeida, Guram
   Bezhanishvili, Nick Bezhanishvili, "Esakia order-compactifications and locally Esakia
   spaces", arXiv:2512.22042, https://arxiv.org/abs/2512.22042. Original paper copyright (c)
   2025 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_22042.HeytingEsakiaBases

/-!
# Posets of Heyting and Esakia Order-Compactifications and H- and E-Order-Zero-Dimensionality

Formalization of the posets $\mathcal{K}_H(X)$ and $\mathcal{K}_E(X)$, Proposition 4.13, Theorem
4.14, Proposition 4.15, Definition 4.16, and Theorem 4.17 from Section 4 of Rodrigo Nicolau
Almeida, Guram Bezhanishvili, and Nick Bezhanishvili, *Esakia order-compactifications and locally
Esakia spaces* (`arXiv:2512.22042v1`), formalized in Lean under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2512.22042».HeytingCompactificationClass`,
  `Papers.«arxiv-2512.22042».EsakiaCompactificationClass`,
  `Papers.«arxiv-2512.22042».EsakiaOrderCompactification.isPMorphism_hom`,
  `Papers.«arxiv-2512.22042».EsakiaOrderCompactification.le_iff_exists_esakiaHom`:
  the posets $(\mathcal{K}_H(X), \preceq_H)$ and $(\mathcal{K}_E(X), \preceq_E)$, canonical
  embeddings into $\mathcal{K}_0(X)$, and Proposition 4.13 showing $\preceq_E$ is determined by
  continuous p-morphisms.
- `Papers.«arxiv-2512.22042».heytingCompactificationClassOrderIsoHeytingBasis`,
  `Papers.«arxiv-2512.22042».esakiaCompactificationClassOrderIsoEsakiaBasis`,
  `Papers.«arxiv-2512.22042».IsEsakiaOrderCompactification.isNOrderCompactification`:
  Theorem 4.14 ($\mathcal{K}_H(X) \cong \mathfrak{EB}_H(X)$ and
  $\mathcal{K}_E(X) \cong \mathfrak{EB}_E(X)$) and Proposition 4.15 (every Esakia
  order-compactification is an N-order-compactification).
- `Papers.«arxiv-2512.22042».IsHOrderZeroDimensional`,
  `Papers.«arxiv-2512.22042».IsEOrderZeroDimensional`,
  `Papers.«arxiv-2512.22042».not_isHOrderZeroDimensional_of_compactSpace_not_esakiaSpace`,
  `Papers.«arxiv-2512.22042».IsEOrderZeroDimensional.isContinuouslyOrdered`,
  `Papers.«arxiv-2512.22042».eOrderZeroDimensional_imageCompact_tfae`,
  `Papers.«arxiv-2512.22042».eOrderZeroDimensional_compact_tfae`:
  H- and E-order-zero-dimensionality, the compact non-Esakia obstruction, and the unconditional and
  image-compact/compact equivalences of Theorem 4.17.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2512.22042v1`), Section 4 (lines 849–1011):
- Posets $\mathcal{K}_H(X)$ and $\mathcal{K}_E(X)$ and Proposition 4.13 (lines 849–868):
  `HeytingCompactificationClass`, `EsakiaCompactificationClass`,
  `EsakiaOrderCompactification.isPMorphism_hom`,
  `EsakiaOrderCompactification.le_iff_exists_esakiaHom`.
- Theorem 4.14 (lines 905–917): `heytingCompactificationClassOrderIsoHeytingBasis`,
  `esakiaCompactificationClassOrderIsoEsakiaBasis`.
- Proposition 4.15 (lines 943–957): `IsEsakiaOrderCompactification.isNOrderCompactification`,
  `EsakiaOrderCompactification.isNOrderCompactification`.
- Definition 4.16 (lines 959–969) and Theorem 4.17 (lines 976–1011): `IsHOrderZeroDimensional`,
  `IsEOrderZeroDimensional`, `not_isHOrderZeroDimensional_of_compactSpace_not_esakiaSpace`,
  `isEsakiaOrderCompactification_etaZero_iff_isEsakiaBasis_clopenUpperSet`,
  `IsEOrderZeroDimensional.isContinuouslyOrdered`,
  `EsakiaSpace.isEsakiaBasis_clopenUpperSetPriestleyBasis`,
  `eOrderZeroDimensional_imageCompact_tfae`, `eOrderZeroDimensional_compact_tfae`.
-/

public section

namespace Papers.arxiv_2512_22042

open Set TopologicalSpace Topology
open scoped EsakiaIso

universe u

/-! ### 1. Posets $\mathcal{K}_H(X)$ and $\mathcal{K}_E(X)$ and Proposition 4.13 -/

section PosetsAndPMorphismOrder

/-- The poset $\mathcal{K}_H(X)$ of equivalence classes of Heyting order-compactifications of `X`.
-/
@[expose] def HeytingCompactificationClass (X : Type u) [PartialOrder X] [TopologicalSpace X] :
    Type (u + 1) :=
  Antisymmetrization (HeytingOrderCompactification X) (· ≤ ·)

namespace HeytingCompactificationClass

variable {X : Type u} [PartialOrder X] [TopologicalSpace X]

instance instPartialOrder : PartialOrder (HeytingCompactificationClass X) :=
  instPartialOrderAntisymmetrization

/-- Equivalence class in $\mathcal{K}_H(X)$ represented by `C`. -/
@[expose] def mk (C : HeytingOrderCompactification X) : HeytingCompactificationClass X :=
  toAntisymmetrization (· ≤ ·) C

/-- Chosen representative of a class in $\mathcal{K}_H(X)$. -/
@[expose] noncomputable def out (c : HeytingCompactificationClass X) :
    HeytingOrderCompactification X :=
  ofAntisymmetrization (· ≤ ·) c

/-- Induction principle on `HeytingCompactificationClass X`. -/
theorem ind {motive : HeytingCompactificationClass X → Prop}
    (mk : ∀ C : HeytingOrderCompactification X, motive (mk C))
    (c : HeytingCompactificationClass X) : motive c :=
  Quotient.inductionOn' c mk

@[simp, grind =] theorem mk_out (c : HeytingCompactificationClass X) : mk c.out = c :=
  toAntisymmetrization_ofAntisymmetrization (· ≤ ·) c

@[simp, grind =] theorem mk_le_mk_iff {C₁ C₂ : HeytingOrderCompactification X} :
    mk C₁ ≤ mk C₂ ↔ C₁ ≤ C₂ := Iff.rfl

@[simp, grind =] theorem mk_eq_mk_iff {C₁ C₂ : HeytingOrderCompactification X} :
    mk C₁ = mk C₂ ↔ Nonempty (C₁.toOrderCompactification.Equiv C₂.toOrderCompactification) :=
  (toAntisymmetrization_eq (· ≤ ·) C₁ C₂).trans
    OrderCompactification.le_antisymm_iff_nonempty_equiv

/-- Canonical order-embedding $\mathcal{K}_H(X) \hookrightarrow_o \mathcal{K}_0(X)$. -/
@[expose] def toPriestleyCompactificationClass :
    HeytingCompactificationClass X ↪o PriestleyCompactificationClass X where
  toFun c := Quotient.liftOn' c
    (fun C : HeytingOrderCompactification X ↦
      PriestleyCompactificationClass.mk C.toPriestleyOrderCompactification)
    fun _ _ h ↦ Quotient.sound' h
  inj' c₁ c₂ h := by
    induction c₁ using ind with | mk C₁ =>
    induction c₂ using ind with | mk C₂ =>
    exact mk_eq_mk_iff.mpr (PriestleyCompactificationClass.mk_eq_mk_iff.mp h)
  map_rel_iff' {c₁ c₂} := by
    induction c₁ using ind with | mk C₁ =>
    induction c₂ using ind with | mk C₂ =>
    rfl

@[simp, grind =] theorem toPriestleyCompactificationClass_mk
    (C : HeytingOrderCompactification X) :
    toPriestleyCompactificationClass (mk C) =
      PriestleyCompactificationClass.mk C.toPriestleyOrderCompactification := rfl

end HeytingCompactificationClass

/-- The poset $\mathcal{K}_E(X)$ of equivalence classes of Esakia order-compactifications of `X`. -/
@[expose] def EsakiaCompactificationClass (X : Type u) [PartialOrder X] [TopologicalSpace X] :
    Type (u + 1) :=
  Antisymmetrization (EsakiaOrderCompactification X) (· ≤ ·)

namespace EsakiaCompactificationClass

variable {X : Type u} [PartialOrder X] [TopologicalSpace X]

instance instPartialOrder : PartialOrder (EsakiaCompactificationClass X) :=
  instPartialOrderAntisymmetrization

/-- Equivalence class in $\mathcal{K}_E(X)$ represented by `C`. -/
@[expose] def mk (C : EsakiaOrderCompactification X) : EsakiaCompactificationClass X :=
  toAntisymmetrization (· ≤ ·) C

/-- Chosen representative of a class in $\mathcal{K}_E(X)$. -/
@[expose] noncomputable def out (c : EsakiaCompactificationClass X) :
    EsakiaOrderCompactification X :=
  ofAntisymmetrization (· ≤ ·) c

/-- Induction principle on `EsakiaCompactificationClass X`. -/
theorem ind {motive : EsakiaCompactificationClass X → Prop}
    (mk : ∀ C : EsakiaOrderCompactification X, motive (mk C))
    (c : EsakiaCompactificationClass X) : motive c :=
  Quotient.inductionOn' c mk

@[simp, grind =] theorem mk_out (c : EsakiaCompactificationClass X) : mk c.out = c :=
  toAntisymmetrization_ofAntisymmetrization (· ≤ ·) c

@[simp, grind =] theorem mk_le_mk_iff {C₁ C₂ : EsakiaOrderCompactification X} :
    mk C₁ ≤ mk C₂ ↔ C₁ ≤ C₂ := Iff.rfl

@[simp, grind =] theorem mk_eq_mk_iff {C₁ C₂ : EsakiaOrderCompactification X} :
    mk C₁ = mk C₂ ↔ Nonempty (C₁.toOrderCompactification.Equiv C₂.toOrderCompactification) :=
  (toAntisymmetrization_eq (· ≤ ·) C₁ C₂).trans
    OrderCompactification.le_antisymm_iff_nonempty_equiv

/-- Canonical order-embedding $\mathcal{K}_E(X) \hookrightarrow_o \mathcal{K}_H(X)$. -/
@[expose] def toHeytingCompactificationClass :
    EsakiaCompactificationClass X ↪o HeytingCompactificationClass X where
  toFun c := Quotient.liftOn' c
    (fun C : EsakiaOrderCompactification X ↦
      HeytingCompactificationClass.mk C.toHeytingOrderCompactification)
    fun _ _ h ↦ Quotient.sound' h
  inj' c₁ c₂ h := by
    induction c₁ using ind with | mk C₁ =>
    induction c₂ using ind with | mk C₂ =>
    exact mk_eq_mk_iff.mpr (HeytingCompactificationClass.mk_eq_mk_iff.mp h)
  map_rel_iff' {c₁ c₂} := by
    induction c₁ using ind with | mk C₁ =>
    induction c₂ using ind with | mk C₂ =>
    rfl

@[simp, grind =] theorem toHeytingCompactificationClass_mk (C : EsakiaOrderCompactification X) :
    toHeytingCompactificationClass (mk C) =
      HeytingCompactificationClass.mk C.toHeytingOrderCompactification := rfl

/-- Canonical order-embedding $\mathcal{K}_E(X) \hookrightarrow_o \mathcal{K}_0(X)$. -/
@[expose] def toPriestleyCompactificationClass :
    EsakiaCompactificationClass X ↪o PriestleyCompactificationClass X :=
  toHeytingCompactificationClass.trans HeytingCompactificationClass.toPriestleyCompactificationClass

end EsakiaCompactificationClass

/-- Preimage along an Esakia order-compactification `e : X → Y` commutes with Heyting implication:
`e ⁻¹' (U ⇨ V) = (e ⁻¹' U) ⇨ (e ⁻¹' V)` in `Upset X`. -/
theorem IsEsakiaOrderCompactification.preimage_himp {X Y : Type*} [PartialOrder X]
    [TopologicalSpace X] [PartialOrder Y] [TopologicalSpace Y] [EsakiaSpace Y] {e : X → Y}
    (he : IsEsakiaOrderCompactification e) (U V : ClopenUpperSet Y) :
    e ⁻¹' ((U ⇨ V : ClopenUpperSet Y) : Set Y) =
      ((⟨e ⁻¹' U, U.upper.preimage he.1.isTopOrderEmbedding.monotone⟩ ⇨
        ⟨e ⁻¹' V, V.upper.preimage he.1.isTopOrderEmbedding.monotone⟩ : Upset X) : Set X) := by
  ext x
  simp only [Set.mem_preimage, SetLike.mem_coe, ClopenUpperSet.mem_himp_iff, Upset.mem_himp_iff,
    Upset.mem_mk_iff]
  refine ⟨fun hx x' hxx' hx'U ↦ hx (e x') (he.1.isTopOrderEmbedding.monotone hxx') hx'U,
    fun hx y hxy hyU ↦ ?_⟩
  by_contra hyV
  obtain ⟨_, ⟨hzUV, z, hxz, rfl⟩⟩ := mem_closure_iff.mp (he.2 x hxy) ((U : Set Y) \ V)
    (U.isClopen.diff V.isClopen).isOpen ⟨hyU, hyV⟩
  exact hzUV.2 (hx z hxz hzUV.1)

/-- Every order-compactification morphism `f : C₂ → C₁` between Esakia order-compactifications of
`X` is automatically a p-morphism. -/
theorem EsakiaOrderCompactification.isPMorphism_hom {X : Type u} [PartialOrder X]
    [TopologicalSpace X] {C₁ C₂ : EsakiaOrderCompactification X}
    (f : C₂.toOrderCompactification.Hom C₁.toOrderCompactification) :
    IsPMorphism f := by
  have : IsImageCompact C₂ := inferInstance
  refine (isPMorphism_iff_comap_map_himp f.toContinuousOrderHom).mpr fun U V ↦ ?_
  have hpre : C₂.emb ⁻¹' ((ClopenUpperSet.comap f.toContinuousOrderHom (U ⇨ V) :
      ClopenUpperSet C₂) : Set C₂) =
      C₂.emb ⁻¹' ((ClopenUpperSet.comap f.toContinuousOrderHom U ⇨
        ClopenUpperSet.comap f.toContinuousOrderHom V : ClopenUpperSet C₂) : Set C₂) := by
    have hcomp : ∀ W : ClopenUpperSet C₁,
        C₂.emb ⁻¹' ((ClopenUpperSet.comap f.toContinuousOrderHom W : ClopenUpperSet C₂) : Set C₂) =
          C₁.emb ⁻¹' (W : Set C₁) := fun W ↦ by
      ext x; simp [Set.mem_preimage, f.map_emb x]
    rw [hcomp (U ⇨ V), C₂.isEsakiaOrderCompactification_emb.preimage_himp,
      C₁.isEsakiaOrderCompactification_emb.preimage_himp]
    congr 2 <;> exact Upset.ext fun x ↦ (Set.ext_iff.mp (hcomp _) x).symm
  exact le_antisymm
    (C₂.toPriestleyOrderCompactification.preimage_clopenUpperSet_subset_iff_le.mp hpre.le)
    (C₂.toPriestleyOrderCompactification.preimage_clopenUpperSet_subset_iff_le.mp hpre.symm.le)

/-- For Esakia order-compactifications `C₁` and `C₂` of `X`, `C₁ ≤ C₂` ($C_1 \preceq_E C_2$) holds
if and only if there exists a continuous p-morphism `f : EsakiaHom C₂ C₁` such that
`f ∘ C₂.emb = C₁.emb`. -/
theorem EsakiaOrderCompactification.le_iff_exists_esakiaHom {X : Type u} [PartialOrder X]
    [TopologicalSpace X] {C₁ C₂ : EsakiaOrderCompactification X} :
    C₁ ≤ C₂ ↔ ∃ f : EsakiaHom C₂ C₁, ∀ x : X, f (C₂.emb x) = C₁.emb x := by
  refine ⟨fun ⟨f⟩ ↦ ⟨(EsakiaOrderCompactification.isPMorphism_hom f).toEsakiaHom
    f.toContinuousOrderHom.continuous_toFun, fun x ↦ by simp [f.map_emb x]⟩, ?_⟩
  rintro ⟨f, hf⟩
  exact ⟨OrderCompactification.Hom.mkOfMapEmb f.toContinuousOrderHom hf⟩

end PosetsAndPMorphismOrder

/-! ### 2. Basis Isomorphisms and N-Order-Compactification Property -/

section BasisIsosAndNCompactification

/-- Order-isomorphism between $(\mathcal{K}_H(X), \preceq_H)$ and
$(\mathfrak{EB}_H(X), \subseteq)$. -/
@[expose] noncomputable def heytingCompactificationClassOrderIsoHeytingBasis (X : Type u)
    [PartialOrder X] [TopologicalSpace X] :
    HeytingCompactificationClass X ≃o HeytingBasis X where
  toFun c := Quotient.liftOn' c (fun C : HeytingOrderCompactification X ↦ C.heytingBasis)
    fun C₁ C₂ h ↦ HeytingBasis.ext fun U ↦ Set.ext_iff.mp (congrArg SetLike.coe <|
      le_antisymm (PriestleyOrderCompactification.priestleyBasis_mono h.1)
        (PriestleyOrderCompactification.priestleyBasis_mono h.2)) U
  invFun R := HeytingCompactificationClass.mk R.compactification
  left_inv c := by
    induction c using HeytingCompactificationClass.ind with | mk C =>
    exact HeytingCompactificationClass.mk_eq_mk_iff.mpr
      C.toPriestleyOrderCompactification.nonempty_compactification_priestleyBasis_equiv
  right_inv R := HeytingBasis.ext fun U ↦
    Set.ext_iff.mp (congrArg SetLike.coe R.toPriestleyBasis.priestleyBasis_compactification) U
  map_rel_iff' {c₁ c₂} := by
    induction c₁ using HeytingCompactificationClass.ind with | mk C₁ =>
    induction c₂ using HeytingCompactificationClass.ind with | mk C₂ =>
    exact C₁.toPriestleyOrderCompactification.le_iff_priestleyBasis_le.symm

/-- Order-isomorphism between $(\mathcal{K}_E(X), \preceq_E)$ and
$(\mathfrak{EB}_E(X), \subseteq)$. -/
@[expose] noncomputable def esakiaCompactificationClassOrderIsoEsakiaBasis (X : Type u)
    [PartialOrder X] [TopologicalSpace X] :
    EsakiaCompactificationClass X ≃o EsakiaBasis X where
  toFun c := Quotient.liftOn' c (fun C : EsakiaOrderCompactification X ↦ C.esakiaBasis)
    fun C₁ C₂ h ↦ EsakiaBasis.ext fun U ↦ Set.ext_iff.mp (congrArg SetLike.coe <|
      le_antisymm (PriestleyOrderCompactification.priestleyBasis_mono h.1)
        (PriestleyOrderCompactification.priestleyBasis_mono h.2)) U
  invFun R := EsakiaCompactificationClass.mk R.compactification
  left_inv c := by
    induction c using EsakiaCompactificationClass.ind with | mk C =>
    exact EsakiaCompactificationClass.mk_eq_mk_iff.mpr
      C.toPriestleyOrderCompactification.nonempty_compactification_priestleyBasis_equiv
  right_inv R := EsakiaBasis.ext fun U ↦
    Set.ext_iff.mp (congrArg SetLike.coe R.toPriestleyBasis.priestleyBasis_compactification) U
  map_rel_iff' {c₁ c₂} := by
    induction c₁ using EsakiaCompactificationClass.ind with | mk C₁ =>
    induction c₂ using EsakiaCompactificationClass.ind with | mk C₂ =>
    exact C₁.toPriestleyOrderCompactification.le_iff_priestleyBasis_le.symm

/-- Every Esakia order-compactification `e : X → Y` is an N-order-compactification
($\le_Y = \overline{(e \times e)[\le_X]}$). -/
theorem IsEsakiaOrderCompactification.isNOrderCompactification {X Y : Type*} [PartialOrder X]
    [TopologicalSpace X] [PartialOrder Y] [TopologicalSpace Y] {e : X → Y}
    (he : IsEsakiaOrderCompactification e) :
    IsNOrderCompactification e := by
  have : CompactSpace Y := he.1.compactSpace
  have : EsakiaSpace Y := he.1.esakiaSpace
  have : IsOrderZeroDimensional Y := PriestleySpace.instIsOrderZeroDimensional
  rw [isNOrderCompactification_iff_subset_closure]
  refine ⟨he.1.isOrderCompactification, ?_⟩
  rintro ⟨y₁, y₂⟩ (hy : y₁ ≤ y₂)
  rw [mem_closure_iff]
  intro O hOo hyO
  rw [isOpen_prod_iff] at hOo
  obtain ⟨W₀, V₀, hW₀o, hV₀o, hy₁W₀, hy₂V₀, hWV_O⟩ := hOo y₁ y₂ hyO
  have hlowV₀ : IsOpen (lowerClosure V₀ : Set Y) :=
    (IsContinuouslyOrdered.of_esakiaSpace (X := Y)).isOpen_lowerClosure hV₀o
  have hy₁_inter : y₁ ∈ W₀ ∩ (lowerClosure V₀ : Set Y) :=
    ⟨hy₁W₀, mem_lowerClosure.mpr ⟨y₂, hy₂V₀, hy⟩⟩
  obtain ⟨x', hx'W₀, hx'low⟩ :=
    he.1.denseRange.exists_mem_open (hW₀o.inter hlowV₀) ⟨y₁, hy₁_inter⟩
  obtain ⟨z, hzV₀, hx'z⟩ := mem_lowerClosure.mp hx'low
  obtain ⟨_, ⟨hy'V₀, y', hx'y', rfl⟩⟩ := mem_closure_iff.mp (he.2 x' hx'z) V₀ hV₀o hzV₀
  exact ⟨(e x', e y'), hWV_O ⟨hx'W₀, hy'V₀⟩, ⟨(x', y'), hx'y', rfl⟩⟩

/-- Every bundled Esakia order-compactification `C` of `X` is an N-order-compactification. -/
theorem EsakiaOrderCompactification.isNOrderCompactification {X : Type u} [PartialOrder X]
    [TopologicalSpace X] (C : EsakiaOrderCompactification X) :
    IsNOrderCompactification C.emb :=
  C.isEsakiaOrderCompactification_emb.isNOrderCompactification

end BasisIsosAndNCompactification

/-! ### 3. H- and E-Order-Zero-Dimensionality -/

section HEOrderZeroDimensional

/-- An order-zero-dimensional space `X` is *H-order-zero-dimensional* if it admits a Heyting
order-compactification ($\mathcal{K}_H(X) \ne \emptyset$). -/
class IsHOrderZeroDimensional (X : Type u) [PartialOrder X] [TopologicalSpace X] : Prop
    extends IsOrderZeroDimensional X where
  /-- Existence of a Heyting order-compactification of `X`. -/
  nonempty_heytingOrderCompactification : Nonempty (HeytingOrderCompactification X)

/-- An order-zero-dimensional space `X` is *E-order-zero-dimensional* if it admits an Esakia
order-compactification ($\mathcal{K}_E(X) \ne \emptyset$). -/
class IsEOrderZeroDimensional (X : Type u) [PartialOrder X] [TopologicalSpace X] : Prop
    extends IsOrderZeroDimensional X where
  /-- Existence of an Esakia order-compactification of `X`. -/
  nonempty_esakiaOrderCompactification : Nonempty (EsakiaOrderCompactification X)

@[simp, grind =] theorem isHOrderZeroDimensional_iff {X : Type u} [PartialOrder X]
    [TopologicalSpace X] :
    IsHOrderZeroDimensional X ↔ Nonempty (HeytingOrderCompactification X) :=
  ⟨fun h ↦ h.nonempty_heytingOrderCompactification,
   fun ⟨C⟩ ↦ @IsHOrderZeroDimensional.mk X _ _
     C.isHeytingOrderCompactification_emb.isOrderZeroDimensional_domain ⟨C⟩⟩

theorem isHOrderZeroDimensional_iff_nonempty_class {X : Type u} [PartialOrder X]
    [TopologicalSpace X] :
    IsHOrderZeroDimensional X ↔ Nonempty (HeytingCompactificationClass X) :=
  isHOrderZeroDimensional_iff.trans
    ⟨fun ⟨C⟩ ↦ ⟨HeytingCompactificationClass.mk C⟩, fun ⟨c⟩ ↦ ⟨c.out⟩⟩

theorem isHOrderZeroDimensional_iff_nonempty_basis {X : Type u} [PartialOrder X]
    [TopologicalSpace X] :
    IsHOrderZeroDimensional X ↔ Nonempty (HeytingBasis X) :=
  isHOrderZeroDimensional_iff_nonempty_class.trans
    (heytingCompactificationClassOrderIsoHeytingBasis X).toEquiv.nonempty_congr

@[simp, grind =] theorem isEOrderZeroDimensional_iff {X : Type u} [PartialOrder X]
    [TopologicalSpace X] :
    IsEOrderZeroDimensional X ↔ Nonempty (EsakiaOrderCompactification X) :=
  ⟨fun h ↦ h.nonempty_esakiaOrderCompactification,
   fun ⟨C⟩ ↦ @IsEOrderZeroDimensional.mk X _ _
     C.isEsakiaOrderCompactification_emb.1.isOrderZeroDimensional_domain ⟨C⟩⟩

theorem isEOrderZeroDimensional_iff_nonempty_class {X : Type u} [PartialOrder X]
    [TopologicalSpace X] :
    IsEOrderZeroDimensional X ↔ Nonempty (EsakiaCompactificationClass X) :=
  isEOrderZeroDimensional_iff.trans
    ⟨fun ⟨C⟩ ↦ ⟨EsakiaCompactificationClass.mk C⟩, fun ⟨c⟩ ↦ ⟨c.out⟩⟩

theorem isEOrderZeroDimensional_iff_nonempty_basis {X : Type u} [PartialOrder X]
    [TopologicalSpace X] :
    IsEOrderZeroDimensional X ↔ Nonempty (EsakiaBasis X) :=
  isEOrderZeroDimensional_iff_nonempty_class.trans
    (esakiaCompactificationClassOrderIsoEsakiaBasis X).toEquiv.nonempty_congr

/-- Every E-order-zero-dimensional space is H-order-zero-dimensional. -/
instance (priority := 100) IsEOrderZeroDimensional.toIsHOrderZeroDimensional {X : Type u}
    [PartialOrder X] [TopologicalSpace X] [h : IsEOrderZeroDimensional X] :
    IsHOrderZeroDimensional X where
  toIsOrderZeroDimensional := h.toIsOrderZeroDimensional
  nonempty_heytingOrderCompactification :=
    let ⟨C⟩ := h.nonempty_esakiaOrderCompactification
    ⟨C.toHeytingOrderCompactification⟩

/-- A compact partially ordered space `X` that is not an Esakia space (in particular, a compact
Priestley space that is not Esakia) does not admit any Heyting order-compactification and hence is
not H-order-zero-dimensional. -/
theorem not_isHOrderZeroDimensional_of_compactSpace_not_esakiaSpace {X : Type u} [PartialOrder X]
    [TopologicalSpace X] [CompactSpace X] (hnot : ¬ EsakiaSpace X) :
    ¬ IsHOrderZeroDimensional X := by
  intro hH
  obtain ⟨C⟩ := hH.nonempty_heytingOrderCompactification
  have hsurj : Function.Surjective C.emb := by
    intro y
    have hclosed : IsClosed (Set.range C.emb) :=
      (isCompact_range C.isTopOrderEmbedding_emb.continuous).isClosed
    have hy : y ∈ Set.range C.emb := by
      have := C.denseRange_emb.closure_eq
      rwa [hclosed.closure_eq] at this ▸ Set.mem_univ y
    exact hy
  let bij := Equiv.ofBijective C.emb ⟨C.isTopOrderEmbedding_emb.injective, hsurj⟩
  let φ : X ≃ₑ C :=
    { toEquiv := bij
      map_rel_iff' := C.isTopOrderEmbedding_emb.map_le_iff
      continuous_toFun := C.isTopOrderEmbedding_emb.continuous
      continuous_invFun := by
        rw [continuous_iff_isClosed]
        intro K hK
        change IsClosed (bij.symm ⁻¹' K)
        have h1 : bij.symm ⁻¹' K = C.emb '' K := by
          ext y
          refine ⟨fun hy ↦ ⟨_, hy, bij.apply_symm_apply y⟩, ?_⟩
          rintro ⟨x, hx, rfl⟩
          change bij.symm (bij x) ∈ K
          simpa using hx
        rw [h1]
        exact (hK.isCompact.image C.isTopOrderEmbedding_emb.continuous).isClosed }
  exact hnot (esakiaSpace_of_esakiaIso φ)

/-- A compact partially ordered space `X` that is not an Esakia space is not
E-order-zero-dimensional. -/
theorem not_isEOrderZeroDimensional_of_compactSpace_not_esakiaSpace {X : Type u} [PartialOrder X]
    [TopologicalSpace X] [CompactSpace X] (hnot : ¬ EsakiaSpace X) :
    ¬ IsEOrderZeroDimensional X :=
  fun h ↦ not_isHOrderZeroDimensional_of_compactSpace_not_esakiaSpace hnot
    (@IsEOrderZeroDimensional.toIsHOrderZeroDimensional X _ _ h)

/-- On any order-zero-dimensional space `X`, $\eta_0 X$ is an Esakia order-compactification if and
only if $\mathsf{ClopUp}(X)$ is an Esakia basis. -/
theorem isEsakiaOrderCompactification_etaZero_iff_isEsakiaBasis_clopenUpperSet {X : Type u}
    [PartialOrder X] [TopologicalSpace X] [IsOrderZeroDimensional X] :
    IsEsakiaOrderCompactification (PriestleyOrderCompactification.etaZero X).emb ↔
      IsEsakiaBasis (PriestleyBasis.clopenUpperSetPriestleyBasis X : Set (Upset X)) := by
  rw [(PriestleyOrderCompactification.etaZero X).isEsakiaOrderCompactification_iff_isEsakiaBasis,
    PriestleyOrderCompactification.priestleyBasis_etaZero]

/-- If $\eta_0 X$ is an Esakia order-compactification of an order-zero-dimensional space `X`, then
`X` is E-order-zero-dimensional. -/
theorem isEOrderZeroDimensional_of_isEsakiaOrderCompactification_etaZero {X : Type u}
    [PartialOrder X] [TopologicalSpace X] [IsOrderZeroDimensional X]
    (h : IsEsakiaOrderCompactification (PriestleyOrderCompactification.etaZero X).emb) :
    IsEOrderZeroDimensional X :=
  isEOrderZeroDimensional_iff.mpr
    ⟨EsakiaOrderCompactification.ofPriestleyOrderCompactification
      (PriestleyOrderCompactification.etaZero X) h⟩

/-- Every E-order-zero-dimensional space `X` is continuously ordered. -/
instance (priority := 100) IsEOrderZeroDimensional.isContinuouslyOrdered {X : Type u}
    [PartialOrder X] [TopologicalSpace X] [h : IsEOrderZeroDimensional X] :
    IsContinuouslyOrdered X where
  isClosed_Ici := PriestleySpace.isClosed_Ici
  isOpen_lowerClosure U hU := by
    obtain ⟨C⟩ := h.nonempty_esakiaOrderCompactification
    obtain ⟨W, hWo, rfl⟩ := C.isTopOrderEmbedding_emb.isInducing.isOpen_iff.mp hU
    have hlowW : IsOpen (lowerClosure W : Set C) :=
      (IsContinuouslyOrdered.of_esakiaSpace (X := C)).isOpen_lowerClosure hWo
    have heq : (lowerClosure (C.emb ⁻¹' W) : Set X) = C.emb ⁻¹' (lowerClosure W : Set C) := by
      ext x
      simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_preimage]
      refine ⟨fun ⟨x', hx'W, hxx'⟩ ↦ ⟨C.emb x', hx'W, C.isTopOrderEmbedding_emb.monotone hxx'⟩, ?_⟩
      rintro ⟨y, hyW, hxy⟩
      obtain ⟨_, ⟨hy'W, y', hxy', rfl⟩⟩ := mem_closure_iff.mp (C.subset_closure_image_Ici x hxy)
        W hWo hyW
      exact ⟨y', hy'W, hxy'⟩
    rw [heq]
    exact hlowW.preimage C.isTopOrderEmbedding_emb.continuous

/-- If an order-zero-dimensional space `X` satisfies `EsakiaSpace X` (clopen sets have clopen
downward closures), then $\mathsf{ClopUp}(X)$ is an Esakia basis of `X`. -/
theorem EsakiaSpace.isEsakiaBasis_clopenUpperSetPriestleyBasis {X : Type u} [PartialOrder X]
    [TopologicalSpace X] [IsOrderZeroDimensional X] [EsakiaSpace X] :
    IsEsakiaBasis (PriestleyBasis.clopenUpperSetPriestleyBasis X : Set (Upset X)) := by
  refine isEsakiaBasis_iff_isPriestleyBasis_and_himp_mem.mpr
    ⟨(PriestleyBasis.clopenUpperSetPriestleyBasis X).isPriestleyBasis, fun ⦃E F⦄ hE hF ↦ ?_⟩
  rw [SetLike.mem_coe, PriestleyBasis.mem_clopenUpperSetPriestleyBasis_iff] at hE hF ⊢
  exact (EsakiaSpace.isClopen_lowerClosure (hE.diff hF)).compl

/-- Every order-zero-dimensional `EsakiaSpace X` is E-order-zero-dimensional (witnessed by
$\eta_0 X$). -/
instance (priority := 100) EsakiaSpace.instIsEOrderZeroDimensional {X : Type u} [PartialOrder X]
    [TopologicalSpace X] [IsOrderZeroDimensional X] [EsakiaSpace X] :
    IsEOrderZeroDimensional X :=
  isEOrderZeroDimensional_of_isEsakiaOrderCompactification_etaZero
    (isEsakiaOrderCompactification_etaZero_iff_isEsakiaBasis_clopenUpperSet.mpr
      EsakiaSpace.isEsakiaBasis_clopenUpperSetPriestleyBasis)

/-- For any image-compact order-zero-dimensional space `X`, `EsakiaSpace X`, $\eta_0 X$ being an
Esakia order-compactification, `IsEOrderZeroDimensional X`, and $\mathsf{ClopUp}(X)$ being an
Esakia basis are equivalent. -/
theorem eOrderZeroDimensional_imageCompact_tfae {X : Type u} [PartialOrder X] [TopologicalSpace X]
    [IsOrderZeroDimensional X] [IsImageCompact X] :
    List.TFAE
      [EsakiaSpace X,
        IsEsakiaOrderCompactification (PriestleyOrderCompactification.etaZero X).emb,
        IsEOrderZeroDimensional X,
        IsEsakiaBasis (PriestleyBasis.clopenUpperSetPriestleyBasis X : Set (Upset X))] := by
  tfae_have 1 → 4 := fun h ↦ @EsakiaSpace.isEsakiaBasis_clopenUpperSetPriestleyBasis X _ _ _ h
  tfae_have 4 ↔ 2 := isEsakiaOrderCompactification_etaZero_iff_isEsakiaBasis_clopenUpperSet.symm
  tfae_have 2 → 3 := isEOrderZeroDimensional_of_isEsakiaOrderCompactification_etaZero
  tfae_have 3 → 1 := fun hE ↦ by
    have : IsContinuouslyOrdered X := @IsEOrderZeroDimensional.isContinuouslyOrdered X _ _ hE
    obtain ⟨C⟩ := hE.nonempty_esakiaOrderCompactification
    have hup : IsUpperSet (Set.range C.emb) := by
      rintro a b hab ⟨x, rfl⟩
      have hcompact : IsCompact (C.emb '' Set.Ici x) :=
        (IsImageCompact.isCompact_Ici x).image C.isTopOrderEmbedding_emb.continuous
      have hcl_eq : closure (C.emb '' Set.Ici x) = C.emb '' Set.Ici x :=
        hcompact.isClosed.closure_eq
      obtain ⟨z, -, rfl⟩ := hcl_eq ▸ C.subset_closure_image_Ici x hab
      exact ⟨z, rfl⟩
    refine ⟨fun {s} hs ↦ ⟨?_, IsContinuouslyOrdered.isOpen_lowerClosure hs.isOpen⟩⟩
    obtain ⟨F, hFc, rfl⟩ := C.isTopOrderEmbedding_emb.isInducing.isClosed_iff.mp hs.isClosed
    have hlow : (lowerClosure (C.emb ⁻¹' F) : Set X) = C.emb ⁻¹' (lowerClosure F : Set C) := by
      ext x
      simp only [SetLike.mem_coe, mem_lowerClosure, Set.mem_preimage]
      refine ⟨fun ⟨x', hx'F, hxx'⟩ ↦ ⟨C.emb x', hx'F, C.isTopOrderEmbedding_emb.monotone hxx'⟩, ?_⟩
      rintro ⟨y, hyF, hxy⟩
      obtain ⟨z, rfl⟩ := hup hxy ⟨x, rfl⟩
      exact ⟨z, hyF, C.isTopOrderEmbedding_emb.map_le_iff.mp hxy⟩
    rw [hlow]
    exact (isCompact_isClosed_lowerClosure hFc.isCompact).preimage
      C.isTopOrderEmbedding_emb.continuous
  tfae_finish

/-- For any compact order-zero-dimensional space `X`, `IsContinuouslyOrdered X`, $\eta_0 X$ being
an Esakia order-compactification, `IsEOrderZeroDimensional X`, and $\mathsf{ClopUp}(X)$ being an
Esakia basis are equivalent. -/
theorem eOrderZeroDimensional_compact_tfae {X : Type u} [PartialOrder X] [TopologicalSpace X]
    [IsOrderZeroDimensional X] [CompactSpace X] :
    List.TFAE
      [IsContinuouslyOrdered X,
        IsEsakiaOrderCompactification (PriestleyOrderCompactification.etaZero X).emb,
        IsEOrderZeroDimensional X,
        IsEsakiaBasis (PriestleyBasis.clopenUpperSetPriestleyBasis X : Set (Upset X))] := by
  tfae_have 1 → 4 := fun hco ↦ by
    have he : EsakiaSpace X :=
      (esakiaSpace_iff_priestleySpace_and_isContinuouslyOrdered (X := X)).mpr ⟨inferInstance, hco⟩
    exact @EsakiaSpace.isEsakiaBasis_clopenUpperSetPriestleyBasis X _ _ _ he
  tfae_have 4 ↔ 2 := isEsakiaOrderCompactification_etaZero_iff_isEsakiaBasis_clopenUpperSet.symm
  tfae_have 2 → 3 := isEOrderZeroDimensional_of_isEsakiaOrderCompactification_etaZero
  tfae_have 3 → 1 := fun hE ↦ @IsEOrderZeroDimensional.isContinuouslyOrdered X _ _ hE
  tfae_finish

end HEOrderZeroDimensional

end Papers.arxiv_2512_22042
