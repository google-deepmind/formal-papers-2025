module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Silvia Properzi, Yufei Qin, "L-algebras and
   their ideals: from simplicity to semidirect products", arXiv:2512.08579,
   https://arxiv.org/abs/2512.08579. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_08579.Prerequisites.Logic.QuantumAlgebra.LAlgebra
public import Mathlib.Topology.Bases
public import Mathlib.Topology.Separation.Basic

import Mathlib.Order.CompleteLattice.Basic

/-!
# Ideals, Quotients, Distributivity, and Prime Spectrum of L-Algebras

This module develops the ideal theory of L-algebras (`QuantumAlgebra.LAlgebra`):

- Ideals (`LAlgebra.Ideal`) satisfying detachment and absorption axioms `(I1)`–`(I4)`, minimal
  characterizations in KL-algebras (`Ideal.ofKL`) and CKL-algebras (`Ideal.ofCKL`), preimages
  (`Ideal.comap`), and kernels (`Ideal.ker`).
- Complete lattice structure on `LAlgebra.Ideal X`, ideal generation (`Ideal.span`,
  `Ideal.spanSingleton`), and the explicit iterated-`lMul` characterization of principal ideals in
  CKL-algebras (`Ideal.mem_span_singleton`).
- Ideal congruence `Ideal.EquivMod`, quotient L-algebras (`LAlgebra.Quotient`), the First
  Isomorphism Theorem (`Quotient.kerEquiv`), and the lattice correspondence theorem
  (`Quotient.idealOrderIso`).
- Rump–Vendramin's join formula (`Ideal.mem_sup_iff_exists_equiv`) and distributivity of the ideal
  lattice (`Ideal.instDistribLattice`), together with the Heyting implication `Ideal.lImp` giving
  `Ideal X` the structure of a Hilbert algebra (`Ideal.instHilbertAlgebra`).
- Prime ideals (`Ideal.IsPrime`), equivalence with `LAlgebra.IsPrimeElem` and meet-primeness, the
  Zariski-type prime spectrum (`LAlgebra.PrimeSpectrum`), simple L-algebras (`LAlgebra.IsSimple`),
  and concrete simple and non-simple witnesses.

## Main declarations

- `QuantumAlgebra.LAlgebra.Ideal`, `QuantumAlgebra.LAlgebra.Ideal.ofKL`,
  `QuantumAlgebra.LAlgebra.Ideal.ofCKL`, `QuantumAlgebra.LAlgebra.Ideal.comap`,
  `QuantumAlgebra.LAlgebra.Ideal.ker`.
- `QuantumAlgebra.LAlgebra.Ideal.span`, `QuantumAlgebra.LAlgebra.Ideal.spanSingleton`,
  `QuantumAlgebra.LAlgebra.Ideal.instCompleteLattice`,
  `QuantumAlgebra.LAlgebra.Ideal.mem_span_singleton`.
- `QuantumAlgebra.LAlgebra.Ideal.EquivMod`, `QuantumAlgebra.LAlgebra.Quotient`,
  `QuantumAlgebra.LAlgebra.Quotient.mkHom`, `QuantumAlgebra.LAlgebra.Quotient.lift`,
  `QuantumAlgebra.LAlgebra.Quotient.kerEquiv`, `QuantumAlgebra.LAlgebra.Quotient.idealOrderIso`.
- `QuantumAlgebra.LAlgebra.Ideal.mem_sup_iff_exists_equiv`,
  `QuantumAlgebra.LAlgebra.Ideal.instDistribLattice`, `QuantumAlgebra.LAlgebra.Ideal.lImp`,
  `QuantumAlgebra.LAlgebra.Ideal.instHilbertAlgebra`.
- `QuantumAlgebra.LAlgebra.Ideal.IsPrime`, `QuantumAlgebra.LAlgebra.PrimeSpectrum`,
  `QuantumAlgebra.LAlgebra.IsSimple`, `QuantumAlgebra.Bool.isSimple`,
  `QuantumAlgebra.BooleanAsLAlgebra.not_isSimple_fin2_bool`.
-/

public section

namespace QuantumAlgebra

namespace LAlgebra

section IdealDefs

/-- An *ideal* of an L-algebra `X`: a subset `I` containing `1` and satisfying:
- `(I1)` `x ∈ I → lMul x y ∈ I → y ∈ I`,
- `(I2)` `x ∈ I → lMul y x ∈ I`,
- `(I3)` `x ∈ I → lMul (lMul x y) y ∈ I`,
- `(I4)` `x ∈ I → lMul y (lMul x y) ∈ I`. -/
structure Ideal (X : Type*) [LAlgebra X] where
  /-- Underlying carrier set of the ideal. -/
  carrier : Set X
  /-- Top element `1` belongs to the ideal. -/
  one_mem' : (1 : X) ∈ carrier
  /-- `(I1)`: modus ponens / detachment (`x ∈ I → x · y ∈ I → y ∈ I`). -/
  mem_of_lMul_mem' : ∀ {x y : X}, x ∈ carrier → lMul x y ∈ carrier → y ∈ carrier
  /-- `(I2)`: left absorption (`x ∈ I → y · x ∈ I`). -/
  lMul_mem_left' : ∀ {x : X} (y : X), x ∈ carrier → lMul y x ∈ carrier
  /-- `(I3)`: double-step stability (`x ∈ I → (x · y) · y ∈ I`). -/
  lMul_lMul_mem' : ∀ {x : X} (y : X), x ∈ carrier → lMul (lMul x y) y ∈ carrier
  /-- `(I4)`: right nesting (`x ∈ I → y · (x · y) ∈ I`). -/
  lMul_lMul_self_mem' : ∀ {x : X} (y : X), x ∈ carrier → lMul y (lMul x y) ∈ carrier

namespace Ideal

section Basic

variable {X : Type*} [LAlgebra X]

/-- `SetLike` instance for L-algebra ideals. -/
instance instSetLike : SetLike (Ideal X) X :=
  ⟨Ideal.carrier, fun I J h ↦ by cases I; cases J; congr⟩

/-- Inclusion partial order on `LAlgebra.Ideal X`. -/
instance instPartialOrder : PartialOrder (Ideal X) :=
  PartialOrder.ofSetLike (Ideal X)

/-- Extensionality for `LAlgebra.Ideal X`: two ideals are equal iff they share all elements. -/
@[ext]
theorem ext {I J : Ideal X} (h : ∀ x : X, x ∈ I ↔ x ∈ J) : I = J :=
  SetLike.ext h

@[simp]
lemma mem_mk (s : Set X) (h1 : (1 : X) ∈ s)
    (hI1 : ∀ {x y : X}, x ∈ s → lMul x y ∈ s → y ∈ s)
    (hI2 : ∀ {x : X} (y : X), x ∈ s → lMul y x ∈ s)
    (hI3 : ∀ {x : X} (y : X), x ∈ s → lMul (lMul x y) y ∈ s)
    (hI4 : ∀ {x : X} (y : X), x ∈ s → lMul y (lMul x y) ∈ s) (x : X) :
    x ∈ (⟨s, h1, hI1, hI2, hI3, hI4⟩ : Ideal X) ↔ x ∈ s := Iff.rfl

lemma le_iff {I J : Ideal X} : I ≤ J ↔ ∀ ⦃x : X⦄, x ∈ I → x ∈ J := Iff.rfl

@[simp]
lemma one_mem (I : Ideal X) : (1 : X) ∈ I := I.one_mem'

/-- Axiom `(I1)`: if `x ∈ I` and `lMul x y ∈ I`, then `y ∈ I`. -/
lemma mem_of_lMul_mem (I : Ideal X) {x y : X} (hx : x ∈ I) (hxy : lMul x y ∈ I) : y ∈ I :=
  I.mem_of_lMul_mem' hx hxy

/-- Axiom `(I2)`: if `x ∈ I`, then `lMul y x ∈ I` for every `y`. -/
lemma lMul_mem (I : Ideal X) {x : X} (y : X) (hx : x ∈ I) : lMul y x ∈ I :=
  I.lMul_mem_left' y hx

/-- Axiom `(I3)`: if `x ∈ I`, then `lMul (lMul x y) y ∈ I` for every `y`. -/
lemma lMul_lMul_mem (I : Ideal X) {x : X} (y : X) (hx : x ∈ I) : lMul (lMul x y) y ∈ I :=
  I.lMul_lMul_mem' y hx

/-- Axiom `(I4)`: if `x ∈ I`, then `lMul y (lMul x y) ∈ I` for every `y`. -/
lemma lMul_lMul_self_mem (I : Ideal X) {x : X} (y : X) (hx : x ∈ I) :
    lMul y (lMul x y) ∈ I :=
  I.lMul_lMul_self_mem' y hx

/-- Ideals are upward-closed in the L-algebra order: `x ∈ I → x ≤ y → y ∈ I`. -/
lemma mem_of_le (I : Ideal X) {x y : X} (hx : x ∈ I) (hxy : x ≤ y) : y ∈ I := by
  rw [le_iff_lMul_eq_one] at hxy
  exact I.mem_of_lMul_mem hx (hxy.symm ▸ I.one_mem)

/-- If `x ∈ I` and `(lMul x)^[n] y = 1`, then `y ∈ I`. -/
lemma mem_of_iterate_lMul_eq_one (I : Ideal X) {x y : X} (hx : x ∈ I) :
    ∀ {n : ℕ}, (lMul x)^[n] y = 1 → y ∈ I
  | 0, h => by change y = 1 at h; exact h ▸ I.one_mem
  | n + 1, h => by
    rw [Function.iterate_succ_apply] at h
    exact I.mem_of_lMul_mem hx (I.mem_of_iterate_lMul_eq_one hx h)

/-- Every ideal of `X` is an L-subalgebra of `X`. -/
def toSubalgebra (I : Ideal X) : Subalgebra X where
  carrier := (I : Set X)
  one_mem' := I.one_mem
  lMul_mem' _ hy := I.lMul_mem _ hy

@[simp]
lemma mem_toSubalgebra (I : Ideal X) {x : X} : x ∈ I.toSubalgebra ↔ x ∈ I := Iff.rfl

lemma toSubalgebra_def (I : Ideal X) : (I.toSubalgebra : Set X) = (I : Set X) :=
  Set.ext fun _ ↦ mem_toSubalgebra I

end Basic

section MinimalConstructors

/-- In a `KLAlgebra`, containing `1` together with axioms `(I1)` and `(I3)` suffices for an ideal;
`(I2)` and `(I4)` follow automatically from the KL law and cycloid identity. -/
def ofKL {X : Type*} [KLAlgebra X] (s : Set X) (h1 : (1 : X) ∈ s)
    (hI1 : ∀ {x y : X}, x ∈ s → lMul x y ∈ s → y ∈ s)
    (hI3 : ∀ {x : X} (y : X), x ∈ s → lMul (lMul x y) y ∈ s) : Ideal X :=
  have hle : ∀ {a b : X}, a ∈ s → a ≤ b → b ∈ s := fun ha hab ↦ by
    rw [le_iff_lMul_eq_one] at hab
    exact hI1 ha (hab.symm ▸ h1)
  { carrier := s
    one_mem' := h1
    mem_of_lMul_mem' := hI1
    lMul_mem_left' := fun y hx ↦ hle hx (KLAlgebra.le_lMul_left _ y)
    lMul_lMul_mem' := hI3
    lMul_lMul_self_mem' := fun {x} y hx ↦ by
      have hyx : lMul y x ∈ s := hle hx (KLAlgebra.le_lMul_left x y)
      have hle' : lMul y x ≤ lMul y (lMul x y) := by
        rw [le_iff_lMul_eq_one, cycloid]
        exact KLAlgebra.lMul_lMul_self (lMul x y) x
      exact hle hyx hle' }

@[simp]
lemma mem_ofKL {X : Type*} [KLAlgebra X] (s : Set X) (h1 : (1 : X) ∈ s)
    (hI1 : ∀ {x y : X}, x ∈ s → lMul x y ∈ s → y ∈ s)
    (hI3 : ∀ {x : X} (y : X), x ∈ s → lMul (lMul x y) y ∈ s) (x : X) :
    x ∈ ofKL s h1 hI1 hI3 ↔ x ∈ s := Iff.rfl

/-- In a `CKLAlgebra`, containing `1` and satisfying `(I1)` already characterize ideals. -/
def ofCKL {X : Type*} [CKLAlgebra X] (s : Set X) (h1 : (1 : X) ∈ s)
    (hI1 : ∀ {x y : X}, x ∈ s → lMul x y ∈ s → y ∈ s) : Ideal X :=
  ofKL s h1 hI1 fun {x} y hx ↦ by
    have hle : x ≤ lMul (lMul x y) y := CKLAlgebra.le_lMul_lMul x y
    rw [le_iff_lMul_eq_one] at hle
    exact hI1 hx (hle.symm ▸ h1)

@[simp]
lemma mem_ofCKL {X : Type*} [CKLAlgebra X] (s : Set X) (h1 : (1 : X) ∈ s)
    (hI1 : ∀ {x y : X}, x ∈ s → lMul x y ∈ s → y ∈ s) (x : X) :
    x ∈ ofCKL s h1 hI1 ↔ x ∈ s := Iff.rfl

end MinimalConstructors

section Comap

variable {X Y Z : Type*} [LAlgebra X] [LAlgebra Y] [LAlgebra Z]

/-- Preimage of an ideal `J : Ideal Y` along an `LAlgebra.Hom f : Hom X Y`. -/
def comap (f : Hom X Y) (J : Ideal Y) : Ideal X where
  carrier := f ⁻¹' (J : Set Y)
  one_mem' := by simp
  mem_of_lMul_mem' hx hxy := by
    change f _ ∈ J
    exact J.mem_of_lMul_mem hx (by simpa [Hom.map_lMul] using hxy)
  lMul_mem_left' y hx := by change f (lMul y _) ∈ J; rw [f.map_lMul]; exact J.lMul_mem (f y) hx
  lMul_lMul_mem' y hx := by
    change f (lMul (lMul _ y) y) ∈ J
    rw [f.map_lMul, f.map_lMul]
    exact J.lMul_lMul_mem (f y) hx
  lMul_lMul_self_mem' y hx := by
    change f (lMul y (lMul _ y)) ∈ J
    rw [f.map_lMul, f.map_lMul]
    exact J.lMul_lMul_self_mem (f y) hx

lemma comap_def (f : Hom X Y) (J : Ideal Y) :
    (comap f J : Set X) = f ⁻¹' (J : Set Y) := by rfl

@[simp]
lemma mem_comap (f : Hom X Y) (J : Ideal Y) {x : X} : x ∈ comap f J ↔ f x ∈ J := Iff.rfl

lemma comap_mono (f : Hom X Y) {J₁ J₂ : Ideal Y} (h : J₁ ≤ J₂) : comap f J₁ ≤ comap f J₂ :=
  fun _ hx ↦ h hx

@[simp]
lemma comap_id (I : Ideal X) : comap (Hom.id X) I = I := by ext x; simp

lemma comap_comp (g : Hom Y Z) (f : Hom X Y) (K : Ideal Z) :
    comap (g.comp f) K = comap f (comap g K) := by ext x; simp

end Comap

section CompleteLatticeAndSpan

variable {X : Type*} [LAlgebra X]

instance instBot : Bot (Ideal X) where
  bot :=
    { carrier := {(1 : X)}
      one_mem' := rfl
      mem_of_lMul_mem' := fun hx hxy ↦ by
        simp only [Set.mem_singleton_iff] at hx hxy ⊢; simpa [hx] using hxy
      lMul_mem_left' := fun y hx ↦ by
        simp only [Set.mem_singleton_iff] at hx ⊢; rw [hx, lMul_one]
      lMul_lMul_mem' := fun y hx ↦ by
        simp only [Set.mem_singleton_iff] at hx ⊢; rw [hx, one_lMul, lMul_self]
      lMul_lMul_self_mem' := fun y hx ↦ by
        simp only [Set.mem_singleton_iff] at hx ⊢; rw [hx, one_lMul, lMul_self] }

@[simp] lemma mem_bot {x : X} : x ∈ (⊥ : Ideal X) ↔ x = 1 := Iff.rfl

lemma coe_bot : ((⊥ : Ideal X) : Set X) = {(1 : X)} := by rfl

instance instTop : Top (Ideal X) where
  top :=
    { carrier := Set.univ
      one_mem' := trivial
      mem_of_lMul_mem' := fun _ _ ↦ trivial
      lMul_mem_left' := fun _ _ ↦ trivial
      lMul_lMul_mem' := fun _ _ ↦ trivial
      lMul_lMul_self_mem' := fun _ _ ↦ trivial }

@[simp] lemma mem_top (x : X) : x ∈ (⊤ : Ideal X) := trivial

lemma coe_top : ((⊤ : Ideal X) : Set X) = Set.univ := by rfl

instance instInhabited : Inhabited (Ideal X) := ⟨⊥⟩

instance instMin : Min (Ideal X) where
  min I J :=
    { carrier := (I : Set X) ∩ (J : Set X)
      one_mem' := ⟨I.one_mem, J.one_mem⟩
      mem_of_lMul_mem' := fun hx hxy ↦
        ⟨I.mem_of_lMul_mem hx.1 hxy.1, J.mem_of_lMul_mem hx.2 hxy.2⟩
      lMul_mem_left' := fun y hx ↦ ⟨I.lMul_mem y hx.1, J.lMul_mem y hx.2⟩
      lMul_lMul_mem' := fun y hx ↦ ⟨I.lMul_lMul_mem y hx.1, J.lMul_lMul_mem y hx.2⟩
      lMul_lMul_self_mem' := fun y hx ↦
        ⟨I.lMul_lMul_self_mem y hx.1, J.lMul_lMul_self_mem y hx.2⟩ }

@[simp] lemma mem_inf {I J : Ideal X} {x : X} : x ∈ I ⊓ J ↔ x ∈ I ∧ x ∈ J := Iff.rfl

lemma coe_inf (I J : Ideal X) : ((I ⊓ J : Ideal X) : Set X) = (I : Set X) ∩ (J : Set X) := by rfl

instance instInfSet : InfSet (Ideal X) where
  sInf S :=
    { carrier := ⋂ I ∈ S, (I : Set X)
      one_mem' := Set.mem_iInter₂.mpr fun I _ ↦ I.one_mem
      mem_of_lMul_mem' := fun hx hxy ↦ Set.mem_iInter₂.mpr fun I hI ↦
        I.mem_of_lMul_mem (Set.mem_iInter₂.mp hx I hI) (Set.mem_iInter₂.mp hxy I hI)
      lMul_mem_left' := fun y hx ↦ Set.mem_iInter₂.mpr fun I hI ↦
        I.lMul_mem y (Set.mem_iInter₂.mp hx I hI)
      lMul_lMul_mem' := fun y hx ↦ Set.mem_iInter₂.mpr fun I hI ↦
        I.lMul_lMul_mem y (Set.mem_iInter₂.mp hx I hI)
      lMul_lMul_self_mem' := fun y hx ↦ Set.mem_iInter₂.mpr fun I hI ↦
        I.lMul_lMul_self_mem y (Set.mem_iInter₂.mp hx I hI) }

@[simp]
lemma mem_sInf {S : Set (Ideal X)} {x : X} : x ∈ sInf S ↔ ∀ I ∈ S, x ∈ I :=
  Set.mem_iInter₂

lemma coe_sInf (S : Set (Ideal X)) :
    ((sInf S : Ideal X) : Set X) = ⋂ I ∈ S, (I : Set X) := by rfl

@[simp]
lemma mem_iInf {ι : Sort*} {I : ι → Ideal X} {x : X} : x ∈ (⨅ i, I i) ↔ ∀ i, x ∈ I i := by
  change x ∈ sInf (Set.range I) ↔ _
  simp [mem_sInf]

/-- Kernel of an L-algebra homomorphism `f : Hom X Y`: the ideal `{x : X | f x = 1}`. -/
def ker {Y : Type*} [LAlgebra Y] (f : Hom X Y) : Ideal X := comap f ⊥

lemma ker_def {Y : Type*} [LAlgebra Y] (f : Hom X Y) : ker f = comap f ⊥ := by rfl

@[simp] lemma mem_ker {Y : Type*} [LAlgebra Y] (f : Hom X Y) {x : X} : x ∈ ker f ↔ f x = 1 :=
  Iff.rfl

lemma coe_ker {Y : Type*} [LAlgebra Y] (f : Hom X Y) :
    (ker f : Set X) = {x : X | f x = 1} := by rfl

/-- Ideal generated by a subset `S ⊆ X`: the intersection of all ideals containing `S`. -/
def span (S : Set X) : Ideal X := sInf {I : Ideal X | S ⊆ (I : Set X)}

lemma span_def (S : Set X) : span S = sInf {I : Ideal X | S ⊆ (I : Set X)} := by rfl

lemma subset_span {S : Set X} : S ⊆ (span S : Set X) := fun _ hx ↦
  mem_sInf.mpr fun _ hI ↦ hI hx

lemma mem_span_of_mem {S : Set X} {x : X} (hx : x ∈ S) : x ∈ span S := subset_span hx

lemma span_le {S : Set X} {I : Ideal X} : span S ≤ I ↔ S ⊆ (I : Set X) :=
  ⟨fun h ↦ subset_span.trans h, fun h _ hx ↦ mem_sInf.mp hx I h⟩

lemma span_mono {S T : Set X} (h : S ⊆ T) : span S ≤ span T :=
  span_le.mpr (h.trans subset_span)

@[simp]
lemma span_empty : span (∅ : Set X) = ⊥ :=
  _root_.le_antisymm (span_le.mpr (Set.empty_subset _)) fun _ hx ↦ hx.symm ▸ (span ∅).one_mem

@[simp]
lemma span_eq (I : Ideal X) : span (I : Set X) = I :=
  _root_.le_antisymm (span_le.mpr Set.Subset.rfl) subset_span

/-- Principal ideal generated by a single element `x : X`. -/
def spanSingleton (x : X) : Ideal X := span ({x} : Set X)

lemma spanSingleton_def (x : X) : spanSingleton x = span ({x} : Set X) := by rfl

@[simp] lemma mem_spanSingleton_self (x : X) : x ∈ spanSingleton x := mem_span_of_mem rfl

@[simp]
lemma spanSingleton_le_iff {x : X} {I : Ideal X} : spanSingleton x ≤ I ↔ x ∈ I :=
  span_le.trans Set.singleton_subset_iff

@[simp]
lemma spanSingleton_one : spanSingleton (1 : X) = ⊥ :=
  _root_.le_antisymm (spanSingleton_le_iff.mpr (⊥ : Ideal X).one_mem)
    fun _ hx ↦ hx.symm ▸ (spanSingleton (1 : X)).one_mem

lemma spanSingleton_mono {x y : X} (h : x ≤ y) : spanSingleton y ≤ spanSingleton x :=
  spanSingleton_le_iff.mpr ((spanSingleton x).mem_of_le (mem_spanSingleton_self x) h)

instance instMax : Max (Ideal X) where
  max I J := span ((I : Set X) ∪ (J : Set X))

instance instSupSet : SupSet (Ideal X) where
  sSup S := span (⋃ I ∈ S, (I : Set X))

lemma sup_def (I J : Ideal X) : I ⊔ J = span ((I : Set X) ∪ (J : Set X)) := by rfl

lemma sSup_def (S : Set (Ideal X)) : sSup S = span (⋃ I ∈ S, (I : Set X)) := by rfl

/-- Complete lattice structure on `LAlgebra.Ideal X`, with `⊥ = {1}`, `⊤ = Set.univ`, `⊓` as
intersection, and `⊔`, `sSup` via ideal generation `Ideal.span`. -/
instance instCompleteLattice : CompleteLattice (Ideal X) where
  toPartialOrder := instPartialOrder
  sup := (· ⊔ ·)
  inf := (· ⊓ ·)
  sSup := sSup
  sInf := sInf
  top := ⊤
  bot := ⊥
  le_sup_left _ _ _ hx := mem_span_of_mem (Or.inl hx)
  le_sup_right _ _ _ hx := mem_span_of_mem (Or.inr hx)
  sup_le _ _ _ hI hJ := span_le.mpr (Set.union_subset hI hJ)
  inf_le_left _ _ _ hx := hx.1
  inf_le_right _ _ _ hx := hx.2
  le_inf _ _ _ hI hJ _ hx := ⟨hI hx, hJ hx⟩
  isLUB_sSup _ := ⟨fun _ hI _ hx ↦ mem_span_of_mem (Set.mem_biUnion hI hx),
    fun _ hK ↦ span_le.mpr (Set.iUnion₂_subset hK)⟩
  isGLB_sInf _ := ⟨fun _ hI _ hx ↦ mem_sInf.mp hx _ hI,
    fun _ hK _ hx ↦ mem_sInf.mpr fun _ hI ↦ hK hI hx⟩
  le_top _ _ _ := trivial
  bot_le I _ hx := hx.symm ▸ I.one_mem

end CompleteLatticeAndSpan

section CKLSpanSingleton

private lemma iterate_lMul_lMul_eq {X : Type*} [CKLAlgebra X] (x a b : X) :
    ∀ n : ℕ, (lMul x)^[n] (lMul a b) = lMul a ((lMul x)^[n] b)
  | 0 => rfl
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      iterate_lMul_lMul_eq x a b n, CKLAlgebra.lMul_left_comm]

private lemma iterate_lMul_mono {X : Type*} [CKLAlgebra X] (x : X) {a b : X} (h : a ≤ b) :
    ∀ n : ℕ, (lMul x)^[n] a ≤ (lMul x)^[n] b
  | 0 => h
  | n + 1 => by
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
    exact CKLAlgebra.lMul_mono_right (iterate_lMul_mono x h n) x

/-- In a `CKLAlgebra`, the principal ideal `spanSingleton x` consists precisely of those elements
`y` reduced to `1` by finitely many left multiplications by `x`. -/
theorem mem_span_singleton {X : Type*} [CKLAlgebra X] {x y : X} :
    y ∈ spanSingleton x ↔ ∃ n : ℕ, (lMul x)^[n] y = 1 := by
  refine ⟨fun hy ↦ ?_, fun ⟨n, hn⟩ ↦ ?_⟩
  · let K : Ideal X := ofCKL {z : X | ∃ n : ℕ, (lMul x)^[n] z = 1} ⟨0, rfl⟩
      (fun {a b} ⟨m, hm⟩ ⟨n, hn⟩ ↦ ⟨m + n, by
        rw [iterate_lMul_lMul_eq] at hn
        have hle : a ≤ (lMul x)^[n] b := (le_iff_lMul_eq_one a ((lMul x)^[n] b)).2 hn
        have h1 : (1 : X) ≤ (lMul x)^[m + n] b := by
          rw [Function.iterate_add_apply, ← hm]
          exact iterate_lMul_mono x hle m
        exact eq_one_of_one_le h1⟩)
    have hle : spanSingleton x ≤ K := spanSingleton_le_iff.mpr ⟨1, by simp⟩
    exact hle hy
  · exact (spanSingleton x).mem_of_iterate_lMul_eq_one (mem_spanSingleton_self x) hn

/-- In a `HilbertAlgebra`, the principal ideal `spanSingleton x` is the principal upper set
`{y : X | x ≤ y}`. -/
theorem mem_span_singleton_of_hilbert {X : Type*} [HilbertAlgebra X] {x y : X} :
    y ∈ spanSingleton x ↔ x ≤ y := by
  rw [mem_span_singleton]
  refine ⟨fun ⟨n, hn⟩ ↦ ?_, fun h ↦ ⟨1, (le_iff_lMul_eq_one x y).1 h⟩⟩
  cases n with
  | zero =>
    change y = 1 at hn
    exact hn ▸ le_one x
  | succ k =>
    have hidem : ∀ m : ℕ, (lMul x)^[m + 1] y = lMul x y := by
      intro m
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, HilbertAlgebra.lMul_lMul_eq]
    rw [hidem k] at hn
    exact (le_iff_lMul_eq_one x y).2 hn

end CKLSpanSingleton

end Ideal

end IdealDefs

section QuotientTheory

namespace Ideal

variable {X : Type*} [LAlgebra X]

/-- Congruence relation modulo an ideal `I`: `x ~_I y` iff `lMul x y ∈ I` and `lMul y x ∈ I`. -/
def EquivMod (I : Ideal X) (x y : X) : Prop :=
  lMul x y ∈ I ∧ lMul y x ∈ I

lemma equivMod_def (I : Ideal X) (x y : X) :
    I.EquivMod x y = (lMul x y ∈ I ∧ lMul y x ∈ I) := by rfl

@[simp]
lemma equivMod_iff (I : Ideal X) {x y : X} :
    I.EquivMod x y ↔ lMul x y ∈ I ∧ lMul y x ∈ I := Iff.rfl

lemma equivMod_refl (I : Ideal X) (x : X) : I.EquivMod x x :=
  ⟨by simp, by simp⟩

lemma equivMod_symm (I : Ideal X) {x y : X} (h : I.EquivMod x y) : I.EquivMod y x :=
  ⟨h.2, h.1⟩

private lemma lMul_mem_of_mem_of_mem (I : Ideal X) {a b c : X}
    (hab : lMul a b ∈ I) (hbc : lMul b c ∈ I) : lMul a c ∈ I := by
  have h1 : lMul (lMul b a) (lMul b c) ∈ I := I.lMul_mem (lMul b a) hbc
  rw [← cycloid a b c] at h1
  exact I.mem_of_lMul_mem hab h1

lemma equivMod_trans (I : Ideal X) {x y z : X}
    (hxy : I.EquivMod x y) (hyz : I.EquivMod y z) : I.EquivMod x z :=
  ⟨lMul_mem_of_mem_of_mem I hxy.1 hyz.1, lMul_mem_of_mem_of_mem I hyz.2 hxy.2⟩

lemma equivMod_lMul_right (I : Ideal X) (x : X) {y₁ y₂ : X} (hy : I.EquivMod y₁ y₂) :
    I.EquivMod (lMul x y₁) (lMul x y₂) := by
  refine ⟨?_, ?_⟩
  · rw [cycloid x y₁ y₂]
    exact I.lMul_mem (lMul y₁ x) hy.1
  · rw [cycloid x y₂ y₁]
    exact I.lMul_mem (lMul y₂ x) hy.2

private lemma equivMod_lMul_left_step (I : Ideal X) {x₁ x₂ : X}
    (hx12 : lMul x₁ x₂ ∈ I) (hx21 : lMul x₂ x₁ ∈ I) (y : X) :
    lMul (lMul x₁ y) (lMul x₂ y) ∈ I := by
  have h1 : lMul (lMul x₁ y) (lMul (lMul x₁ x₂) (lMul x₁ y)) ∈ I :=
    I.lMul_lMul_self_mem (lMul x₁ y) hx12
  have h2 : lMul (lMul (lMul x₂ x₁) (lMul x₂ y)) (lMul x₂ y) ∈ I :=
    I.lMul_lMul_mem (lMul x₂ y) hx21
  rw [← cycloid x₁ x₂ y] at h2
  exact lMul_mem_of_mem_of_mem I h1 h2

lemma equivMod_lMul_left (I : Ideal X) {x₁ x₂ : X} (hx : I.EquivMod x₁ x₂) (y : X) :
    I.EquivMod (lMul x₁ y) (lMul x₂ y) :=
  ⟨equivMod_lMul_left_step I hx.1 hx.2 y, equivMod_lMul_left_step I hx.2 hx.1 y⟩

lemma equivMod_lMul (I : Ideal X) {x₁ x₂ y₁ y₂ : X}
    (hx : I.EquivMod x₁ x₂) (hy : I.EquivMod y₁ y₂) :
    I.EquivMod (lMul x₁ y₁) (lMul x₂ y₂) :=
  I.equivMod_trans (I.equivMod_lMul_left hx y₁) (I.equivMod_lMul_right x₂ hy)

lemma equivMod_one_iff (I : Ideal X) {x : X} : I.EquivMod x 1 ↔ x ∈ I := by
  simp

lemma one_equivMod_iff (I : Ideal X) {x : X} : I.EquivMod 1 x ↔ x ∈ I := by
  simp

/-- Equivalence relation `Setoid` induced by an ideal `I`. -/
@[expose]
def setoid (I : Ideal X) : Setoid X where
  r := I.EquivMod
  iseqv :=
    ⟨I.equivMod_refl, fun h ↦ I.equivMod_symm h, fun h₁ h₂ ↦ I.equivMod_trans h₁ h₂⟩

lemma setoid_r (I : Ideal X) {x y : X} : I.setoid.r x y ↔ I.EquivMod x y := Iff.rfl

end Ideal

/-- Quotient of an L-algebra `X` by an ideal `I : Ideal X`. -/
@[expose]
def Quotient {X : Type*} [LAlgebra X] (I : Ideal X) : Type _ :=
  _root_.Quotient I.setoid

namespace Quotient

section Basic

variable {X : Type*} [LAlgebra X]

/-- Canonical projection `X → LAlgebra.Quotient I`. -/
@[expose]
def mk' {I : Ideal X} (x : X) : Quotient I :=
  _root_.Quotient.mk I.setoid x

lemma mk'_eq_mk' {I : Ideal X} {x y : X} : (mk' x : Quotient I) = mk' y ↔ I.EquivMod x y :=
  _root_.Quotient.eq

lemma sound {I : Ideal X} {x y : X} (h : I.EquivMod x y) : (mk' x : Quotient I) = mk' y :=
  _root_.Quotient.sound h

lemma exact {I : Ideal X} {x y : X} (h : (mk' x : Quotient I) = mk' y) : I.EquivMod x y :=
  _root_.Quotient.exact h

@[induction_eliminator]
lemma ind {I : Ideal X} {motive : Quotient I → Prop}
    (h : ∀ x : X, motive (mk' x)) (q : Quotient I) : motive q :=
  _root_.Quotient.ind h q

lemma mk'_surjective (I : Ideal X) : Function.Surjective (mk' (I := I)) :=
  fun q ↦ by induction q using ind with | h x => exact ⟨x, rfl⟩

/-- Canonical `LAlgebra` structure on `LAlgebra.Quotient I`. -/
instance instLAlgebra (I : Ideal X) : LAlgebra (Quotient I) where
  one := mk' (1 : X)
  le a b := _root_.Quotient.map₂ LAlgebra.lMul
    (fun _ _ hx _ _ hy ↦ I.equivMod_lMul hx hy) a b = mk' (1 : X)
  lMul := _root_.Quotient.map₂ LAlgebra.lMul
    (fun _ _ hx _ _ hy ↦ I.equivMod_lMul hx hy)
  one_lMul a := by induction a using ind with | h x => exact sound (by simp)
  lMul_one a := by induction a using ind with | h x => exact sound (by simp)
  lMul_self a := by induction a using ind with | h x => exact sound (by simp)
  cycloid a b c := by
    induction a using ind with | h x =>
    induction b using ind with | h y =>
    induction c using ind with | h z =>
    exact sound <| by rw [cycloid]; exact I.equivMod_refl _
  lMul_antisymm {a b} hab hba := by
    induction a using ind with | h x =>
    induction b using ind with | h y =>
    exact sound ⟨I.equivMod_one_iff.mp (exact hab), I.equivMod_one_iff.mp (exact hba)⟩
  le_iff_lMul_eq_one _ _ := Iff.rfl

@[simp] lemma mk'_one (I : Ideal X) : mk' (1 : X) = (1 : Quotient I) := by rfl

@[simp, grind =]
lemma mk'_lMul (I : Ideal X) (x y : X) :
    mk' (lMul x y) = lMul (mk' x : Quotient I) (mk' y) := by rfl

@[simp]
lemma mk'_eq_one_iff (I : Ideal X) {x : X} : mk' x = (1 : Quotient I) ↔ x ∈ I :=
  (mk'_eq_mk' (I := I)).trans I.equivMod_one_iff

lemma mk'_le_iff (I : Ideal X) {x y : X} :
    (mk' x : Quotient I) ≤ mk' y ↔ lMul x y ∈ I := by
  rw [le_iff_lMul_eq_one, ← mk'_lMul, mk'_eq_one_iff]

end Basic

section Hierarchy

/-- Quotient of a `KLAlgebra` by an ideal is a `KLAlgebra`. -/
instance instKLAlgebra {X : Type*} [KLAlgebra X] (I : Ideal X) : KLAlgebra (Quotient I) where
  toLAlgebra := instLAlgebra I
  lMul_lMul_self a b := by
    induction a using ind with | h x =>
    induction b using ind with | h y =>
    rw [← mk'_lMul, ← mk'_lMul, KLAlgebra.lMul_lMul_self, mk'_one]

/-- Quotient of a `CKLAlgebra` by an ideal is a `CKLAlgebra`. -/
instance instCKLAlgebra {X : Type*} [CKLAlgebra X] (I : Ideal X) : CKLAlgebra (Quotient I) where
  toKLAlgebra := instKLAlgebra I
  lMul_left_comm a b c := by
    induction a using ind with | h x =>
    induction b using ind with | h y =>
    induction c using ind with | h z =>
    rw [← mk'_lMul, ← mk'_lMul, ← mk'_lMul, ← mk'_lMul, CKLAlgebra.lMul_left_comm]

/-- Quotient of a `HilbertAlgebra` by an ideal is a `HilbertAlgebra`. -/
instance instHilbertAlgebra {X : Type*} [HilbertAlgebra X] (I : Ideal X) :
    HilbertAlgebra (Quotient I) where
  toCKLAlgebra := instCKLAlgebra I
  lMul_self_distrib a b c := by
    induction a using ind with | h x =>
    induction b using ind with | h y =>
    induction c using ind with | h z =>
    rw [← mk'_lMul, ← mk'_lMul, ← mk'_lMul, ← mk'_lMul, ← mk'_lMul,
      HilbertAlgebra.lMul_self_distrib]

end Hierarchy

section MorphismsAndIsomorphisms

variable {X Y : Type*} [LAlgebra X] [LAlgebra Y]

/-- Canonical quotient homomorphism `X → LAlgebra.Quotient I`. -/
def mkHom (I : Ideal X) : Hom X (Quotient I) where
  toFun := mk'
  map_lMul' x y := mk'_lMul I x y

lemma mkHom_def (I : Ideal X) : ⇑(mkHom I) = mk' := by rfl

@[simp, grind =]
lemma mkHom_apply (I : Ideal X) (x : X) : mkHom I x = mk' x := by rfl

theorem mkHom_surjective (I : Ideal X) : Function.Surjective (mkHom I) := by
  simpa [mkHom_def] using mk'_surjective I

@[simp]
theorem ker_mkHom (I : Ideal X) : Ideal.ker (mkHom I) = I := by
  ext x; simp [Ideal.mem_ker]

/-- Universal property of `Quotient I`: any homomorphism `f : Hom X Y` vanishing on `I`
(`I ≤ Ideal.ker f`) factors uniquely through `Quotient I`. -/
def lift (I : Ideal X) (f : Hom X Y) (hf : I ≤ Ideal.ker f) : Hom (Quotient I) Y where
  toFun := _root_.Quotient.lift f fun x y hxy ↦ by
    have h1 : f (lMul x y) = 1 := (Ideal.mem_ker f).mp (hf hxy.1)
    have h2 : f (lMul y x) = 1 := (Ideal.mem_ker f).mp (hf hxy.2)
    rw [f.map_lMul] at h1 h2
    exact lMul_antisymm h1 h2
  map_lMul' a b := by
    induction a using ind with | h x =>
    induction b using ind with | h y =>
    rw [← mk'_lMul]
    exact f.map_lMul x y

@[simp, grind =]
theorem lift_mk' (I : Ideal X) (f : Hom X Y) (hf : I ≤ Ideal.ker f) (x : X) :
    lift I f hf (mk' x) = f x := by rfl

@[simp]
theorem lift_comp_mkHom (I : Ideal X) (f : Hom X Y) (hf : I ≤ Ideal.ker f) :
    (lift I f hf).comp (mkHom I) = f := by
  ext x; simp

theorem lift_unique (I : Ideal X) (f : Hom X Y) (hf : I ≤ Ideal.ker f)
    (g : Hom (Quotient I) Y) (hg : g.comp (mkHom I) = f) : g = lift I f hf := by
  ext a
  induction a using ind with | h x =>
  simpa using DFunLike.congr_fun hg x

theorem lift_injective_iff (I : Ideal X) (f : Hom X Y) (hf : I ≤ Ideal.ker f) :
    Function.Injective (lift I f hf) ↔ Ideal.ker f = I := by
  refine ⟨fun hinj ↦ _root_.le_antisymm (fun x hx ↦ ?_) hf, fun hker a b hab ↦ ?_⟩
  · have heq : lift I f hf (mk' x) = lift I f hf 1 := by
      rw [← mk'_one]
      simp [(Ideal.mem_ker f).mp hx]
    exact (mk'_eq_one_iff I).mp (hinj heq)
  · induction a using ind with | h x =>
    induction b using ind with | h y =>
    simp only [lift_mk'] at hab
    apply sound
    refine ⟨?_, ?_⟩
    · rw [← hker, Ideal.mem_ker, f.map_lMul, hab, lMul_self]
    · rw [← hker, Ideal.mem_ker, f.map_lMul, hab, lMul_self]

private lemma lift_ker_bijective (f : Hom X Y) (hf : Function.Surjective f) :
    Function.Bijective (lift (Ideal.ker f) f le_rfl) :=
  ⟨(lift_injective_iff (Ideal.ker f) f le_rfl).2 rfl, fun y ↦
    let ⟨x, hx⟩ := hf y; ⟨mk' x, by simp [hx]⟩⟩

/-- First Isomorphism Theorem for surjective L-algebra homomorphisms:
`Quotient (Ideal.ker f) ≃ Y`. -/
noncomputable def kerEquiv (f : Hom X Y) (hf : Function.Surjective f) :
    Equiv (Quotient (Ideal.ker f)) Y :=
  Equiv.ofBijective (lift (Ideal.ker f) f le_rfl) (lift_ker_bijective f hf)

lemma kerEquiv_def (f : Hom X Y) (hf : Function.Surjective f) :
    ⇑(kerEquiv f hf) = ⇑(lift (Ideal.ker f) f le_rfl) :=
  Equiv.ofBijective_def _ _

@[simp, grind =]
theorem kerEquiv_mk' (f : Hom X Y) (hf : Function.Surjective f) (x : X) :
    kerEquiv f hf (mk' x) = f x :=
  (Equiv.ofBijective_apply _ _ (mk' x)).trans (lift_mk' _ _ _ x)

@[simp]
theorem kerEquiv_toHom (f : Hom X Y) (hf : Function.Surjective f) :
    (kerEquiv f hf).toHom = lift (Ideal.ker f) f le_rfl := by
  ext q
  induction q using ind with | h x =>
  rw [Equiv.toHom_apply, kerEquiv_mk', lift_mk']

private lemma mem_idealMap_mk' (I J : Ideal X) (hIJ : I ≤ J) (x : X) :
    (mk' (I := I) x) ∈ mk' '' (J : Set X) ↔ x ∈ J := by
  refine ⟨fun ⟨z, hzJ, hz⟩ ↦ ?_, fun hxJ ↦ ⟨x, hxJ, rfl⟩⟩
  exact J.mem_of_lMul_mem hzJ (hIJ (exact hz).1)

/-- Lattice Correspondence Theorem: ideals of `LAlgebra.Quotient I` correspond order-isomorphically
to ideals of `X` containing `I`. -/
def idealOrderIso (I : Ideal X) : Ideal (Quotient I) ≃o {J : Ideal X // I ≤ J} where
  toFun K := ⟨Ideal.comap (mkHom I) K, fun x hx ↦ by
    rw [Ideal.mem_comap, mkHom_apply, (mk'_eq_one_iff I).2 hx]
    exact K.one_mem⟩
  invFun J :=
    { carrier := mk' '' (J.1 : Set X)
      one_mem' := ⟨1, J.1.one_mem, mk'_one I⟩
      mem_of_lMul_mem' := by
        rintro _ q ⟨x, hxJ, rfl⟩ hpq
        induction q using ind with | h y =>
        rw [← mk'_lMul] at hpq
        rcases hpq with ⟨z, hzJ, hz⟩
        exact ⟨y, J.1.mem_of_lMul_mem hxJ (J.1.mem_of_lMul_mem hzJ (J.2 (exact hz).1)), rfl⟩
      lMul_mem_left' := by
        rintro _ q ⟨x, hxJ, rfl⟩
        induction q using ind with | h y =>
        exact ⟨lMul y x, J.1.lMul_mem y hxJ, mk'_lMul I y x⟩
      lMul_lMul_mem' := by
        rintro _ q ⟨x, hxJ, rfl⟩
        induction q using ind with | h y =>
        exact ⟨lMul (lMul x y) y, J.1.lMul_lMul_mem y hxJ, by simp [mk'_lMul]⟩
      lMul_lMul_self_mem' := by
        rintro _ q ⟨x, hxJ, rfl⟩
        induction q using ind with | h y =>
        exact ⟨lMul y (lMul x y), J.1.lMul_lMul_self_mem y hxJ, by simp [mk'_lMul]⟩ }
  left_inv K := by
    ext q
    induction q using ind with | h x =>
    have hIK : I ≤ Ideal.comap (mkHom I) K := fun z hz ↦ by
      rw [Ideal.mem_comap, mkHom_apply, (mk'_eq_one_iff I).2 hz]
      exact K.one_mem
    change mk' x ∈ mk' '' (Ideal.comap (mkHom I) K : Set X) ↔ mk' x ∈ K
    rw [mem_idealMap_mk' I (Ideal.comap (mkHom I) K) hIK, Ideal.mem_comap, mkHom_apply]
  right_inv J := by
    ext x
    exact mem_idealMap_mk' I J.1 J.2 x
  map_rel_iff' {K₁ K₂} := by
    refine ⟨fun h q hq ↦ ?_, fun h x hx ↦ h hx⟩
    induction q using ind with | h x =>
    exact h hq

@[simp]
lemma coe_idealOrderIso_apply (I : Ideal X) (K : Ideal (Quotient I)) :
    (idealOrderIso I K : Ideal X) = Ideal.comap (mkHom I) K := by rfl

@[simp]
lemma mem_idealOrderIso_symm_mk' (I : Ideal X) (J : {J : Ideal X // I ≤ J}) (x : X) :
    mk' x ∈ (idealOrderIso I).symm J ↔ x ∈ J.1 :=
  mem_idealMap_mk' I J.1 J.2 x

end MorphismsAndIsomorphisms

end Quotient

end QuotientTheory

section RumpVendraminDistributivity

namespace Ideal

variable {X : Type*} [LAlgebra X]

private lemma lMul_lMul_lMul_mem (I : Ideal X) {x₁ x₂ : X} (hx₁ : x₁ ∈ I) (hx₂ : x₂ ∈ I)
    (z : X) : lMul (lMul x₂ (lMul x₁ z)) z ∈ I := by
  have h1 : lMul (lMul x₁ z) z ∈ I := I.lMul_lMul_mem z hx₁
  have h2 : lMul (lMul x₂ (lMul x₁ z)) (lMul x₁ z) ∈ I := I.lMul_lMul_mem (lMul x₁ z) hx₂
  have h3 : lMul (lMul (lMul x₁ z) (lMul x₂ (lMul x₁ z))) (lMul (lMul x₁ z) z) ∈ I :=
    I.lMul_mem _ h1
  rw [← cycloid (lMul x₂ (lMul x₁ z)) (lMul x₁ z) z] at h3
  exact I.mem_of_lMul_mem h2 h3

/-- Rump–Vendramin Join Characterization (2022): an element `y` lies in `I ⊔ J` iff it is
congruent modulo `J` to some element `x ∈ I`. -/
theorem mem_sup_iff_exists_equiv (I J : Ideal X) {y : X} :
    y ∈ I ⊔ J ↔ ∃ x ∈ I, J.EquivMod x y := by
  refine ⟨fun hy ↦ ?_, fun ⟨x, hxI, hxy⟩ ↦ ?_⟩
  · let K : Ideal X :=
      { carrier := {z : X | ∃ x ∈ I, J.EquivMod x z}
        one_mem' := ⟨1, I.one_mem, J.equivMod_refl 1⟩
        mem_of_lMul_mem' := by
          rintro y z ⟨x₁, hx₁, hx₁y⟩ ⟨x₂, hx₂, hx₂yz⟩
          refine ⟨lMul (lMul x₂ (lMul x₁ z)) z, lMul_lMul_lMul_mem I hx₁ hx₂ z, ?_⟩
          have hstep : J.EquivMod (lMul x₁ z) x₂ :=
            J.equivMod_trans (J.equivMod_lMul_left hx₁y z) (J.equivMod_symm hx₂yz)
          have hl1 : J.EquivMod (lMul x₂ (lMul x₁ z)) (lMul x₂ x₂) :=
            J.equivMod_lMul_right x₂ hstep
          have hl2 : J.EquivMod (lMul x₂ (lMul x₁ z)) 1 := by
            simpa [lMul_self] using hl1
          have hl3 : J.EquivMod (lMul (lMul x₂ (lMul x₁ z)) z) (lMul 1 z) :=
            J.equivMod_lMul_left hl2 z
          simpa [one_lMul] using hl3
        lMul_mem_left' := fun w ⟨x, hxI, hxy⟩ ↦
          ⟨lMul w x, I.lMul_mem w hxI, J.equivMod_lMul_right w hxy⟩
        lMul_lMul_mem' := fun w ⟨x, hxI, hxy⟩ ↦
          ⟨lMul (lMul x w) w, I.lMul_lMul_mem w hxI,
            J.equivMod_lMul_left (J.equivMod_lMul_left hxy w) w⟩
        lMul_lMul_self_mem' := fun w ⟨x, hxI, hxy⟩ ↦
          ⟨lMul w (lMul x w), I.lMul_lMul_self_mem w hxI,
            J.equivMod_lMul_right w (J.equivMod_lMul_left hxy w)⟩ }
    have hIK : I ≤ K := fun z hz ↦ ⟨z, hz, J.equivMod_refl z⟩
    have hJK : J ≤ K := fun z hz ↦ ⟨1, I.one_mem, J.one_equivMod_iff.mpr hz⟩
    exact (sup_le hIK hJK : I ⊔ J ≤ K) hy
  · exact (I ⊔ J).mem_of_lMul_mem (le_iff.mp le_sup_left hxI) (le_iff.mp le_sup_right hxy.1)

private lemma inf_sup_le (I J K : Ideal X) :
    I ⊓ (J ⊔ K) ≤ (I ⊓ J) ⊔ (I ⊓ K) := by
  intro z hz
  obtain ⟨x, hxJ, hxz⟩ := (mem_sup_iff_exists_equiv J K).1 hz.2
  refine (mem_sup_iff_exists_equiv (I ⊓ J) (I ⊓ K)).2 ?_
  refine ⟨lMul (lMul x z) z, ⟨I.lMul_mem _ hz.1, J.lMul_lMul_mem z hxJ⟩, ?_, ?_⟩
  · exact ⟨I.lMul_mem _ hz.1, K.lMul_lMul_mem z hxz.1⟩
  · exact ⟨I.lMul_mem z (I.lMul_mem _ hz.1), K.lMul_lMul_self_mem z hxz.1⟩

/-- Rump–Vendramin Distributivity Theorem (2022): `LAlgebra.Ideal X` is a distributive lattice. -/
instance instDistribLattice : DistribLattice (Ideal X) where
  toLattice := CompleteLattice.toLattice
  le_sup_inf I J K := by
    have h1 : (I ⊔ J) ⊓ (I ⊔ K) ≤ ((I ⊔ J) ⊓ I) ⊔ ((I ⊔ J) ⊓ K) :=
      inf_sup_le (I ⊔ J) I K
    have h2 : (I ⊔ J) ⊓ K ≤ (K ⊓ I) ⊔ (K ⊓ J) := by
      rw [inf_comm]
      exact inf_sup_le K I J
    refine h1.trans (sup_le (inf_le_right.trans le_sup_left) (h2.trans ?_))
    exact sup_le (inf_le_right.trans le_sup_left)
      ((inf_comm K J).symm ▸ le_sup_right)

end Ideal

end RumpVendraminDistributivity

section IdealHeytingAndLAlgebra

namespace Ideal

variable {X : Type*} [LAlgebra X]

/-- Heyting implication `lImp I J` on ideals, with carrier `{x : X | spanSingleton x ⊓ I ≤ J}`. -/
def lImp (I J : Ideal X) : Ideal X where
  carrier := {x : X | spanSingleton x ⊓ I ≤ J}
  one_mem' := by simp
  mem_of_lMul_mem' {x y} hx hxy := by
    have hy : y ∈ spanSingleton x ⊔ spanSingleton (lMul x y) :=
      (spanSingleton x ⊔ spanSingleton (lMul x y)).mem_of_lMul_mem
        (le_iff.mp le_sup_left (mem_spanSingleton_self x))
        (le_iff.mp le_sup_right (mem_spanSingleton_self (lMul x y)))
    have hspan : spanSingleton y ≤ spanSingleton x ⊔ spanSingleton (lMul x y) :=
      spanSingleton_le_iff.mpr hy
    calc
      spanSingleton y ⊓ I ≤ (spanSingleton x ⊔ spanSingleton (lMul x y)) ⊓ I :=
        inf_le_inf_right I hspan
      _ = (spanSingleton x ⊓ I) ⊔ (spanSingleton (lMul x y) ⊓ I) := inf_sup_right _ _ _
      _ ≤ J ⊔ J := sup_le_sup hx hxy
      _ = J := sup_idem J
  lMul_mem_left' {x} y hx :=
    (inf_le_inf_right I (spanSingleton_le_iff.mpr ((spanSingleton x).lMul_mem y
      (mem_spanSingleton_self x)))).trans hx
  lMul_lMul_mem' {x} y hx :=
    (inf_le_inf_right I (spanSingleton_le_iff.mpr ((spanSingleton x).lMul_lMul_mem y
      (mem_spanSingleton_self x)))).trans hx
  lMul_lMul_self_mem' {x} y hx :=
    (inf_le_inf_right I (spanSingleton_le_iff.mpr ((spanSingleton x).lMul_lMul_self_mem y
      (mem_spanSingleton_self x)))).trans hx

lemma lImp_def (I J : Ideal X) :
    (lImp I J : Set X) = {x : X | spanSingleton x ⊓ I ≤ J} := by rfl

@[simp]
lemma mem_lImp_iff (I J : Ideal X) {x : X} :
    x ∈ lImp I J ↔ spanSingleton x ⊓ I ≤ J := Iff.rfl

/-- Residuation adjunction characterizing `Ideal.lImp`: `K ≤ lImp I J ↔ K ⊓ I ≤ J`. -/
theorem le_lImp_iff {I J K : Ideal X} : K ≤ lImp I J ↔ K ⊓ I ≤ J := by
  refine ⟨fun h x hx ↦ ?_, fun h x hx ↦ ?_⟩
  · have hxI : spanSingleton x ⊓ I ≤ J := (mem_lImp_iff I J).1 (h hx.1)
    exact hxI ⟨mem_spanSingleton_self x, hx.2⟩
  · exact (mem_lImp_iff I J).2
      ((inf_le_inf_right I (spanSingleton_le_iff.mpr hx)).trans h)

lemma lImp_inf_le (I J : Ideal X) : lImp I J ⊓ I ≤ J :=
  le_lImp_iff.mp le_rfl

lemma inf_lImp_le (I J : Ideal X) : I ⊓ lImp I J ≤ J := by
  rw [inf_comm]
  exact lImp_inf_le I J

lemma inf_lImp_eq (I J : Ideal X) : I ⊓ lImp I J = I ⊓ J :=
  _root_.le_antisymm (le_inf inf_le_left (inf_lImp_le I J))
    (le_inf inf_le_left (inf_le_right.trans (le_lImp_iff.mpr inf_le_left)))

lemma lImp_sup_left (I J K : Ideal X) : lImp (I ⊔ J) K = lImp I K ⊓ lImp J K := by
  apply _root_.le_antisymm
  · refine le_inf (le_lImp_iff.mpr ?_) (le_lImp_iff.mpr ?_)
    · exact (inf_le_inf_left _ le_sup_left).trans (lImp_inf_le _ _)
    · exact (inf_le_inf_left _ le_sup_right).trans (lImp_inf_le _ _)
  · refine le_lImp_iff.mpr ?_
    rw [inf_sup_left]
    exact sup_le
      ((inf_le_inf_right I inf_le_left).trans (lImp_inf_le I K))
      ((inf_le_inf_right J inf_le_right).trans (lImp_inf_le J K))

lemma lImp_self_distrib (A B C : Ideal X) :
    lImp A (lImp B C) = lImp (lImp A B) (lImp A C) := by
  refine eq_of_forall_le_iff fun M ↦ ?_
  rw [le_lImp_iff, le_lImp_iff, le_lImp_iff, le_lImp_iff,
    inf_assoc M (lImp A B) A, inf_comm (lImp A B) A, inf_lImp_eq, ← inf_assoc]

lemma lImp_left_comm (A B C : Ideal X) :
    lImp A (lImp B C) = lImp B (lImp A C) := by
  refine eq_of_forall_le_iff fun M ↦ ?_
  rw [le_lImp_iff, le_lImp_iff, le_lImp_iff, le_lImp_iff, inf_right_comm]

/-- Frame distributivity on `LAlgebra.Ideal X`: `I ⊓ sSup S = ⨆ J ∈ S, I ⊓ J`. -/
theorem inf_sSup_eq (I : Ideal X) (S : Set (Ideal X)) :
    I ⊓ sSup S = ⨆ J ∈ S, I ⊓ J := by
  apply _root_.le_antisymm
  · rw [inf_comm]
    refine le_lImp_iff.mp (sSup_le fun J hJS ↦ le_lImp_iff.mpr ?_)
    rw [inf_comm]
    exact le_biSup (fun K ↦ I ⊓ K) hJS
  · exact iSup₂_le fun J hJS ↦ inf_le_inf_left I (le_sSup hJS)

/-- Canonical `LAlgebra` structure on `Ideal X` with `1 = ⊤`, reusing `instPartialOrder.toLE`
with lower priority so `LE (Ideal X)` resolves canonically to the inclusion order, and
`lMul := lImp`. -/
instance (priority := 100) instLAlgebra : LAlgebra (Ideal X) where
  one := ⊤
  toLE := instPartialOrder.toLE
  lMul := lImp
  one_lMul I := _root_.le_antisymm
    (by change lImp ⊤ I ≤ I; simpa only [inf_top_eq] using lImp_inf_le ⊤ I)
    (by change I ≤ lImp ⊤ I; exact le_lImp_iff.mpr inf_le_left)
  lMul_one I := by
    change lImp I ⊤ = ⊤
    exact le_top.antisymm (le_lImp_iff.mpr le_top)
  lMul_self I := by
    change lImp I I = ⊤
    exact le_top.antisymm (le_lImp_iff.mpr inf_le_right)
  cycloid I J K := by
    rw [← lImp_self_distrib I J K, lImp_left_comm I J K, lImp_self_distrib J I K]
  lMul_antisymm {I J} hIJ hJI := by
    change lImp I J = ⊤ at hIJ
    change lImp J I = ⊤ at hJI
    exact _root_.le_antisymm
      (by simpa only [top_inf_eq] using (le_lImp_iff (K := ⊤)).mp hIJ.ge)
      (by simpa only [top_inf_eq] using (le_lImp_iff (K := ⊤)).mp hJI.ge)
  le_iff_lMul_eq_one I J := by
    change I ≤ J ↔ lImp I J = ⊤
    exact ⟨fun h ↦ le_top.antisymm (le_lImp_iff.mpr (inf_le_right.trans h)),
      fun h ↦ by simpa only [top_inf_eq] using (le_lImp_iff (K := ⊤)).mp h.ge⟩

@[simp] lemma one_eq_top : (1 : Ideal X) = ⊤ := by rfl

@[simp, grind =] lemma lMul_eq_lImp (I J : Ideal X) : LAlgebra.lMul I J = lImp I J := by rfl

/-- Canonical `CKLAlgebra` structure on `Ideal X`. -/
instance (priority := 100) instCKLAlgebra : CKLAlgebra (Ideal X) where
  toKLAlgebra :=
    { toLAlgebra := instLAlgebra
      lMul_lMul_self := fun I J ↦ by
        change lImp I (lImp J I) = ⊤
        exact le_top.antisymm (le_lImp_iff.mpr (le_lImp_iff.mpr (inf_le_left.trans inf_le_right))) }
  lMul_left_comm I J K := lImp_left_comm I J K

/-- Canonical `HilbertAlgebra` structure on `Ideal X`. -/
instance (priority := 100) instHilbertAlgebra : HilbertAlgebra (Ideal X) where
  toCKLAlgebra := instCKLAlgebra
  lMul_self_distrib I J K := lImp_self_distrib I J K

end Ideal

end IdealHeytingAndLAlgebra

section PrimeAndSpectrum

namespace Ideal

variable {X : Type*} [LAlgebra X]

/-- A proper ideal `P : Ideal X` is *prime* if `I ≤ P` or `Ideal.lImp I P ≤ P` for every ideal
`I : Ideal X`. -/
def IsPrime (P : Ideal X) : Prop :=
  P ≠ ⊤ ∧ ∀ I : Ideal X, I ≤ P ∨ lImp I P ≤ P

lemma isPrime_def (P : Ideal X) :
    P.IsPrime = (P ≠ ⊤ ∧ ∀ I : Ideal X, I ≤ P ∨ lImp I P ≤ P) := by rfl

lemma isPrime_iff {P : Ideal X} :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ I : Ideal X, I ≤ P ∨ lImp I P ≤ P := Iff.rfl

lemma IsPrime.ne_top {P : Ideal X} (hP : P.IsPrime) : P ≠ ⊤ := hP.1

/-- An ideal `P` is prime iff it is a prime element (`LAlgebra.IsPrimeElem`) of the Hilbert
algebra `Ideal X`. -/
theorem isPrime_iff_isPrimeElem {P : Ideal X} : P.IsPrime ↔ IsPrimeElem P := by
  rw [isPrime_iff, isPrimeElem_iff, one_eq_top]
  simp only [lMul_eq_lImp]
  refine ⟨fun ⟨hne, hp⟩ ↦ ⟨hne, fun I ⟨hPI, hnePI⟩ ↦ ?_⟩,
    fun ⟨hne, hp⟩ ↦ ⟨hne, fun I ↦ ?_⟩⟩
  · rcases hp I with hIP | hImp
    · exact absurd (_root_.le_antisymm hPI hIP) hnePI
    · exact hImp
  · by_cases hIP : I ≤ P
    · exact Or.inl hIP
    · refine Or.inr ?_
      have hnePI : P ≠ P ⊔ I := fun heq ↦ hIP (heq ▸ le_sup_right)
      have hImp : lImp (P ⊔ I) P ≤ P := hp (P ⊔ I) ⟨le_sup_left, hnePI⟩
      have heq : lImp (P ⊔ I) P = lImp I P := by
        rw [lImp_sup_left]
        have hPP : lImp P P = ⊤ := lMul_self P
        rw [hPP, top_inf_eq]
      exact heq ▸ hImp

/-- An ideal `P` is prime iff `P ≠ ⊤` and `I₁ ⊓ I₂ ≤ P` implies `I₁ ≤ P` or `I₂ ≤ P`. -/
theorem isPrime_iff_inf_le {P : Ideal X} :
    P.IsPrime ↔ P ≠ ⊤ ∧ ∀ I₁ I₂ : Ideal X, I₁ ⊓ I₂ ≤ P → I₁ ≤ P ∨ I₂ ≤ P := by
  refine ⟨fun ⟨hne, hp⟩ ↦ ⟨hne, fun I₁ I₂ hinf ↦ ?_⟩,
    fun ⟨hne, hp⟩ ↦ ⟨hne, fun I ↦ ?_⟩⟩
  · have hI₂ : I₂ ≤ lImp I₁ P := le_lImp_iff.mpr (inf_comm I₂ I₁ ▸ hinf)
    rcases hp I₁ with hI₁P | hImp
    · exact Or.inl hI₁P
    · exact Or.inr (hI₂.trans hImp)
  · exact hp I (lImp I P) (inf_lImp_le I P)

end Ideal

/-- Prime spectrum of an L-algebra `X`: the space of prime ideals of `X`. -/
structure PrimeSpectrum (X : Type*) [LAlgebra X] where
  /-- Underlying prime ideal. -/
  asIdeal : Ideal X
  /-- Primality proof for `asIdeal`. -/
  isPrime : asIdeal.IsPrime

namespace PrimeSpectrum

variable {X : Type*} [LAlgebra X]

lemma asIdeal_injective : Function.Injective (asIdeal (X := X)) :=
  fun P Q h ↦ by cases P; cases Q; congr

@[ext]
theorem ext {P Q : PrimeSpectrum X} (h : P.asIdeal = Q.asIdeal) : P = Q :=
  asIdeal_injective h

/-- Equivalence with the subtype `{P : Ideal X // P.IsPrime}`. -/
def equivSubtype : PrimeSpectrum X ≃ {P : Ideal X // P.IsPrime} where
  toFun P := ⟨P.asIdeal, P.isPrime⟩
  invFun P := ⟨P.1, P.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Basic open set `D(I) = {P ∈ PrimeSpectrum X | ¬ I ≤ P}` associated with an ideal `I`. -/
def basicOpen (I : Ideal X) : Set (PrimeSpectrum X) :=
  {P : PrimeSpectrum X | ¬ I ≤ P.asIdeal}

lemma basicOpen_def (I : Ideal X) :
    basicOpen I = {P : PrimeSpectrum X | ¬ I ≤ P.asIdeal} := by rfl

@[simp]
lemma mem_basicOpen_iff {I : Ideal X} {P : PrimeSpectrum X} :
    P ∈ basicOpen I ↔ ¬ I ≤ P.asIdeal := Iff.rfl

@[simp]
lemma basicOpen_bot : basicOpen (⊥ : Ideal X) = ∅ := by
  ext P; simp [bot_le]

@[simp]
lemma basicOpen_top : basicOpen (⊤ : Ideal X) = Set.univ := by
  ext P; simp [P.isPrime.ne_top]

@[simp]
lemma basicOpen_inf (I J : Ideal X) :
    basicOpen (I ⊓ J) = basicOpen I ∩ basicOpen J := by
  ext P
  simp only [mem_basicOpen_iff, Set.mem_inter_iff]
  refine ⟨fun h ↦ ⟨fun hI ↦ h (inf_le_left.trans hI), fun hJ ↦ h (inf_le_right.trans hJ)⟩,
    fun ⟨hI, hJ⟩ hinf ↦ ?_⟩
  rcases (Ideal.isPrime_iff_inf_le.1 P.isPrime).2 I J hinf with h1 | h2
  · exact hI h1
  · exact hJ h2

lemma basicOpen_sSup (S : Set (Ideal X)) :
    basicOpen (sSup S) = ⋃ I ∈ S, basicOpen I := by
  ext P
  simp [mem_basicOpen_iff, sSup_le_iff]

lemma basicOpen_iSup {ι : Sort*} (I : ι → Ideal X) :
    basicOpen (⨆ i, I i) = ⋃ i, basicOpen (I i) := by
  ext P
  simp [mem_basicOpen_iff, iSup_le_iff]

lemma basicOpen_mono {I J : Ideal X} (h : I ≤ J) : basicOpen I ⊆ basicOpen J :=
  fun _ hP hJ ↦ hP (h.trans hJ)

/-- Zariski-style topology on `PrimeSpectrum X`, whose open sets are precisely `basicOpen I` for
`I : Ideal X`. -/
instance instTopologicalSpace : TopologicalSpace (PrimeSpectrum X) where
  IsOpen U := ∃ I : Ideal X, basicOpen I = U
  isOpen_univ := ⟨⊤, basicOpen_top⟩
  isOpen_inter := by
    rintro _ _ ⟨I, rfl⟩ ⟨J, rfl⟩
    exact ⟨I ⊓ J, basicOpen_inf I J⟩
  isOpen_sUnion S hS := by
    refine ⟨sSup {I : Ideal X | basicOpen I ∈ S}, ?_⟩
    rw [basicOpen_sSup]
    ext P
    simp only [Set.mem_iUnion, Set.mem_ofPred_eq, Set.mem_sUnion]
    refine ⟨fun ⟨I, hIS, hP⟩ ↦ ⟨basicOpen I, hIS, hP⟩, fun ⟨U, hUS, hPU⟩ ↦ ?_⟩
    obtain ⟨I, rfl⟩ := hS U hUS
    exact ⟨I, hUS, hPU⟩

theorem isOpen_iff_exists {U : Set (PrimeSpectrum X)} :
    IsOpen U ↔ ∃ I : Ideal X, basicOpen I = U := Iff.rfl

theorem isOpen_basicOpen (I : Ideal X) : IsOpen (basicOpen I) := ⟨I, rfl⟩

/-- The family `{basicOpen I | I : Ideal X}` forms a topological basis of `PrimeSpectrum X`. -/
theorem isTopologicalBasis_basicOpen :
    TopologicalSpace.IsTopologicalBasis (Set.range (basicOpen (X := X))) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun _ ⟨I, hI⟩ ↦ hI ▸ isOpen_basicOpen I) ?_
  rintro P U hPU hU
  obtain ⟨I, rfl⟩ := isOpen_iff_exists.mp hU
  exact ⟨basicOpen I, ⟨I, rfl⟩, hPU, Set.Subset.rfl⟩

/-- The principal open sets `{basicOpen (spanSingleton x) | x : X}` form a topological basis of
`PrimeSpectrum X`. -/
theorem isTopologicalBasis_basicOpen_spanSingleton :
    TopologicalSpace.IsTopologicalBasis
      (Set.range fun x : X ↦ basicOpen (Ideal.spanSingleton x)) := by
  refine TopologicalSpace.isTopologicalBasis_of_isOpen_of_nhds
    (fun _ ⟨x, hx⟩ ↦ hx ▸ isOpen_basicOpen (Ideal.spanSingleton x)) ?_
  rintro P U hPU hU
  obtain ⟨I, rfl⟩ := isOpen_iff_exists.mp hU
  have hnle : ¬ I ≤ P.asIdeal := mem_basicOpen_iff.mp hPU
  rw [Ideal.le_iff] at hnle
  push Not at hnle
  obtain ⟨x, hxI, hxP⟩ := hnle
  refine ⟨basicOpen (Ideal.spanSingleton x), ⟨x, rfl⟩, ?_, ?_⟩
  · simpa [mem_basicOpen_iff] using hxP
  · exact basicOpen_mono (Ideal.spanSingleton_le_iff.mpr hxI)

instance instT0Space : T0Space (PrimeSpectrum X) := by
  rw [t0Space_iff_inseparable]
  intro P Q hPQ
  ext1
  apply _root_.le_antisymm
  · by_contra hle
    have hQ : Q ∈ basicOpen P.asIdeal := mem_basicOpen_iff.mpr hle
    have hP : P ∈ basicOpen P.asIdeal :=
      (hPQ.mem_open_iff (isOpen_basicOpen P.asIdeal)).mpr hQ
    exact mem_basicOpen_iff.mp hP le_rfl
  · by_contra hle
    have hP : P ∈ basicOpen Q.asIdeal := mem_basicOpen_iff.mpr hle
    have hQ : Q ∈ basicOpen Q.asIdeal :=
      (hPQ.mem_open_iff (isOpen_basicOpen Q.asIdeal)).mp hP
    exact mem_basicOpen_iff.mp hQ le_rfl

end PrimeSpectrum

/-- An L-algebra `X` is *simple* if its only ideals are `⊥` and `⊤`. -/
def IsSimple (X : Type*) [LAlgebra X] : Prop :=
  ∀ I : Ideal X, I = ⊥ ∨ I = ⊤

lemma isSimple_def (X : Type*) [LAlgebra X] :
    IsSimple X = ∀ I : Ideal X, I = ⊥ ∨ I = ⊤ := by rfl

lemma isSimple_iff {X : Type*} [LAlgebra X] :
    IsSimple X ↔ ∀ I : Ideal X, I = ⊥ ∨ I = ⊤ := Iff.rfl

/-- In a nontrivial simple L-algebra, the trivial ideal `⊥` is prime. -/
lemma Ideal.isPrime_bot_of_isSimple {X : Type*} [LAlgebra X] [Nontrivial X]
    (h : IsSimple X) : (⊥ : Ideal X).IsPrime := by
  refine ⟨fun hbot ↦ ?_, fun I ↦ ?_⟩
  · obtain ⟨x, y, hne⟩ := exists_pair_ne X
    have hx1 : x = 1 := (Ideal.mem_bot).mp (hbot ▸ Ideal.mem_top x)
    have hy1 : y = 1 := (Ideal.mem_bot).mp (hbot ▸ Ideal.mem_top y)
    exact hne (hx1.trans hy1.symm)
  · rcases h I with rfl | rfl
    · exact Or.inl le_rfl
    · exact Or.inr (by simpa only [inf_top_eq] using Ideal.lImp_inf_le ⊤ ⊥)

end PrimeAndSpectrum

end LAlgebra

section ConcreteWitnesses

namespace Bool

/-- The two-element Hilbert algebra `Bool` is simple. -/
theorem isSimple : LAlgebra.IsSimple Bool := by
  intro I
  by_cases h : false ∈ I
  · right
    ext b
    simp only [LAlgebra.Ideal.mem_top, iff_true]
    cases b with
    | false => exact h
    | true => exact I.one_mem
  · left
    ext b
    simp only [LAlgebra.Ideal.mem_bot]
    cases b with
    | false => exact ⟨fun hmem ↦ absurd hmem h, fun hf ↦ Bool.noConfusion hf⟩
    | true => exact iff_of_true I.one_mem rfl

/-- The zero ideal `⊥` of `Bool` is prime. -/
theorem isPrime_bot : (⊥ : LAlgebra.Ideal Bool).IsPrime :=
  LAlgebra.Ideal.isPrime_bot_of_isSimple isSimple

/-- `PrimeSpectrum Bool` is nonempty. -/
theorem nonempty_primeSpectrum : Nonempty (LAlgebra.PrimeSpectrum Bool) :=
  ⟨LAlgebra.PrimeSpectrum.mk ⊥ isPrime_bot⟩

end Bool

namespace BooleanAsLAlgebra

/-- The four-element Boolean algebra `Fin 2 → Bool`, viewed as an L-algebra, is not simple. -/
theorem not_isSimple_fin2_bool :
    ¬ LAlgebra.IsSimple (BooleanAsLAlgebra (Fin 2 → Bool)) := by
  intro h
  let I : LAlgebra.Ideal (BooleanAsLAlgebra (Fin 2 → Bool)) :=
    LAlgebra.Ideal.ofCKL {x | x.val 0 = true} rfl fun {x y} hx hxy ↦ by
      have hx0 : x.val 0 = true := hx
      have hxy0 : (LAlgebra.lMul x y).val 0 = true := hxy
      rw [lMul_val] at hxy0
      have h0 : (x.val 0)ᶜ ⊔ y.val 0 = true := hxy0
      rw [hx0] at h0
      cases hy0 : y.val 0
      · simp [hy0] at h0
      · exact hy0
  rcases h I with hbot | htop
  · let a : BooleanAsLAlgebra (Fin 2 → Bool) := ⟨fun i ↦ decide (i = 0)⟩
    have haI : a ∈ I := rfl
    have ha1 : a = 1 := (LAlgebra.Ideal.mem_bot).mp (hbot ▸ haI)
    have h1 : a.val 1 = (1 : BooleanAsLAlgebra (Fin 2 → Bool)).val 1 := congrArg (·.val 1) ha1
    simp [a, val_one] at h1
  · have h0I : (0 : BooleanAsLAlgebra (Fin 2 → Bool)) ∈ I := htop ▸ LAlgebra.Ideal.mem_top _
    change (0 : BooleanAsLAlgebra (Fin 2 → Bool)).val 0 = true at h0I
    simp [val_zero] at h0I

end BooleanAsLAlgebra

end ConcreteWitnesses

end QuantumAlgebra
