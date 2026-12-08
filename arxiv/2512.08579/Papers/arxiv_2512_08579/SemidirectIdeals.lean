module

/-
Source paper attribution (adapted work):
Title: L-algebras and their ideals: from simplicity to semidirect products
Authors: Silvia Properzi, Yufei Qin
Copyright © 2025 Silvia Properzi, Yufei Qin
Source: https://arxiv.org/abs/2512.08579 (arXiv:2512.08579v1)
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
  https://creativecommons.org/licenses/by/4.0/
  https://creativecommons.org/licenses/by/4.0/legalcode
Adaptation notice: AI-generated Lean 4 formalization adapted from the arXiv preprint.
Disclaimer: Provided "as is" without warranty of any kind (CC BY 4.0 §5).
No endorsement by the original authors is implied.
-/

public import Papers.arxiv_2512_08579.Prerequisites.Logic.QuantumAlgebra.LAlgebraIdeal
public import Papers.arxiv_2512_08579.Prerequisites.Logic.QuantumAlgebra.LAlgebraSemidirect
public import Mathlib.Data.List.TFAE
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Ideals of Semidirect Products of L-Algebras

This module formalizes the ideal theory of semidirect products of L-algebras and symmetric
semidirect products of CKL-algebras:

- Component slices `idealFst`, `idealSnd` and `symIdealFst`, `symIdealSnd`, their realization as
  kernels of quotient homomorphisms, ideal splitting, and identification of every ideal with a
  semidirect product of its component ideals along the restricted operation.
- The three-element non-KL L-algebra `Ex3_5_X`, its two-element endomorphism monoid, the nontrivial
  operation `ex3_5_op` of `Bool` on `Ex3_5_X`, the classification of the three ideals of its
  semidirect product, and non-commutativity of ideal Heyting multiplication with semidirect
  products.
- Necessary and sufficient conditions for `semidirectIdealSet I U` to be an ideal of
  `Semidirect ρ`, the cardinality bound `Nat.card (Ideal (Semidirect ρ)) ≤ ...`, and its
  equality criterion.
- Induced quotient operations `quotFirstOp` and `quotQuotOp`, the quotient isomorphism for ideals of
  semidirect products, and the four-way equivalence characterizing factorizable ideals.
- Principal ideals, Heyting implications of factorizable ideals, the sharp characterization of
  `(X ⋊ {1}) · (I ⋊ U)` via the greatest ideal of `Y` inside `quotOpKerSet`, and explicit
  counterexamples under standard Lean axioms showing that `quotOpKerSet` need not be an ideal of
  `Y` in general (even between Hilbert algebras).

Uses standard Lean axioms only (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2512_08579

open QuantumAlgebra
open QuantumAlgebra.LAlgebra

section ComponentIdeals

variable {X Y : Type*} [LAlgebra X] [LAlgebra Y] {ρ : Operation X Y}

/-- Underlying set `{x : X | (x, 1) ∈ K}` of the first component ideal of `K`. -/
def idealFstSet (K : Ideal (Semidirect ρ)) : Set X := {x : X | (⟨x, 1⟩ : Semidirect ρ) ∈ K}

/-- Underlying set `{u : Y | (1, u) ∈ K}` of the second component ideal of `K`. -/
def idealSndSet (K : Ideal (Semidirect ρ)) : Set Y := {u : Y | (⟨1, u⟩ : Semidirect ρ) ∈ K}

@[simp, grind =] lemma mem_idealFstSet (K : Ideal (Semidirect ρ)) (x : X) :
    x ∈ idealFstSet K ↔ (⟨x, 1⟩ : Semidirect ρ) ∈ K := by rfl

@[simp, grind =] lemma mem_idealSndSet (K : Ideal (Semidirect ρ)) (u : Y) :
    u ∈ idealSndSet K ↔ (⟨1, u⟩ : Semidirect ρ) ∈ K := by rfl

/-- First component ideal `{x : X | (x, 1) ∈ K}` of an ideal `K` of `Semidirect ρ`. -/
def idealFst (K : Ideal (Semidirect ρ)) : Ideal X := Ideal.comap (Semidirect.inlHom ρ) K

/-- Second component ideal `{u : Y | (1, u) ∈ K}` of an ideal `K` of `Semidirect ρ`. -/
def idealSnd (K : Ideal (Semidirect ρ)) : Ideal Y := Ideal.comap (Semidirect.inrHom ρ) K

@[simp, grind =] lemma mem_idealFst (K : Ideal (Semidirect ρ)) (x : X) :
    x ∈ idealFst K ↔ (⟨x, 1⟩ : Semidirect ρ) ∈ K := by
  rw [idealFst, Ideal.mem_comap, Semidirect.inlHom_apply]

@[simp, grind =] lemma mem_idealSnd (K : Ideal (Semidirect ρ)) (u : Y) :
    u ∈ idealSnd K ↔ (⟨1, u⟩ : Semidirect ρ) ∈ K := by
  rw [idealSnd, Ideal.mem_comap, Semidirect.inrHom_apply]

lemma coe_idealFst (K : Ideal (Semidirect ρ)) : (idealFst K : Set X) = idealFstSet K := by
  ext x; simp

lemma coe_idealSnd (K : Ideal (Semidirect ρ)) : (idealSnd K : Set Y) = idealSndSet K := by
  ext u; simp

@[simp] lemma idealFst_bot : idealFst (⊥ : Ideal (Semidirect ρ)) = ⊥ := by
  ext x; simp [Ideal.mem_bot, Semidirect.ext_iff]

@[simp] lemma idealSnd_bot : idealSnd (⊥ : Ideal (Semidirect ρ)) = ⊥ := by
  ext u; simp [Ideal.mem_bot, Semidirect.ext_iff]

@[simp] lemma idealFst_top : idealFst (⊤ : Ideal (Semidirect ρ)) = ⊤ := by ext x; simp
@[simp] lemma idealSnd_top : idealSnd (⊤ : Ideal (Semidirect ρ)) = ⊤ := by ext u; simp

lemma idealFst_mono {K₁ K₂ : Ideal (Semidirect ρ)} (h : K₁ ≤ K₂) : idealFst K₁ ≤ idealFst K₂ :=
  Ideal.comap_mono (Semidirect.inlHom ρ) h

lemma idealSnd_mono {K₁ K₂ : Ideal (Semidirect ρ)} (h : K₁ ≤ K₂) : idealSnd K₁ ≤ idealSnd K₂ :=
  Ideal.comap_mono (Semidirect.inrHom ρ) h

/-- `idealFst K` equals the kernel of `x ↦ [(x, 1)]_K`. -/
theorem idealFst_eq_ker (K : Ideal (Semidirect ρ)) :
    idealFst K = Ideal.ker ((LAlgebra.Quotient.mkHom K).comp (Semidirect.inlHom ρ)) := by
  ext x; simp [Ideal.mem_ker, LAlgebra.Quotient.mk'_eq_one_iff]

/-- `idealSnd K` equals the kernel of `u ↦ [(1, u)]_K`. -/
theorem idealSnd_eq_ker (K : Ideal (Semidirect ρ)) :
    idealSnd K = Ideal.ker ((LAlgebra.Quotient.mkHom K).comp (Semidirect.inrHom ρ)) := by
  ext u; simp [Ideal.mem_ker, LAlgebra.Quotient.mk'_eq_one_iff]

/-- Ideal splitting in a semidirect product: `(x, u) ∈ K` iff `x ∈ idealFst K` and
`u ∈ idealSnd K`. -/
theorem mem_semidirect_ideal_iff (K : Ideal (Semidirect ρ)) (p : Semidirect ρ) :
    p ∈ K ↔ p.fst ∈ idealFst K ∧ p.snd ∈ idealSnd K := by
  rcases p with ⟨x, u⟩
  have hmul : lMul (⟨1, u⟩ : Semidirect ρ) ⟨x, u⟩ = ⟨x, 1⟩ := by
    apply Semidirect.ext <;> simp
  have hmulOne : lMul (⟨x, u⟩ : Semidirect ρ) ⟨1, u⟩ = 1 := by
    apply Semidirect.ext <;> simp
  refine ⟨fun hp ↦ ⟨?_, ?_⟩, fun ⟨hx, hu⟩ ↦ ?_⟩
  · rw [mem_idealFst, ← hmul]; exact K.lMul_mem ⟨1, u⟩ hp
  · rw [mem_idealSnd]; exact K.mem_of_lMul_mem hp (hmulOne.symm ▸ K.one_mem)
  · exact K.mem_of_lMul_mem ((mem_idealSnd K u).1 hu) (hmul.symm ▸ (mem_idealFst K x).1 hx)

theorem coe_ideal_eq_semidirect (K : Ideal (Semidirect ρ)) :
    (K : Set (Semidirect ρ)) = {p : Semidirect ρ | p.fst ∈ idealFst K ∧ p.snd ∈ idealSnd K} :=
  Set.ext fun p ↦ mem_semidirect_ideal_iff K p

theorem ideal_eq_of_idealFst_eq_of_idealSnd_eq {K₁ K₂ : Ideal (Semidirect ρ)}
    (hfst : idealFst K₁ = idealFst K₂) (hsnd : idealSnd K₁ = idealSnd K₂) : K₁ = K₂ := by
  ext p; rw [mem_semidirect_ideal_iff, mem_semidirect_ideal_iff, hfst, hsnd]

-- @probe_exempt
/-- Every element of `idealFst K` is invariant under `ρ v` for all `v : Y`. -/
theorem idealFst_invariant (K : Ideal (Semidirect ρ)) :
    ∀ v : Y, ∀ x ∈ idealFst K, ρ v x ∈ idealFst K := by
  intro v x hx
  have hmul : lMul (⟨1, v⟩ : Semidirect ρ) ⟨x, 1⟩ = ⟨ρ v x, 1⟩ := by
    apply Semidirect.ext <;> simp
  rw [mem_idealFst, ← hmul]
  exact K.lMul_mem ⟨1, v⟩ ((mem_idealFst K x).1 hx)

/-- Restriction of an L-algebra operation `ρ` to a subideal pair `(I, U)` preserving `I`. -/
def restrictOperation (ρ : Operation X Y) (I : Ideal X) (U : Ideal Y)
    (hρ : ∀ u ∈ U, ∀ x ∈ I, ρ u x ∈ I) : Operation ↥I.toSubalgebra ↥U.toSubalgebra where
  toFun u :=
    { toFun := fun x ↦ ⟨ρ u.1 x.1, (Ideal.mem_toSubalgebra I).2
        (hρ u.1 ((Ideal.mem_toSubalgebra U).1 u.2) x.1 ((Ideal.mem_toSubalgebra I).1 x.2))⟩
      map_lMul' := fun a b ↦ Subtype.ext ((ρ u.1).map_lMul a.1 b.1) }
  map_one' := by
    ext x; rw [Hom.id_apply]
    change ρ (1 : ↥U.toSubalgebra).1 x.1 = x.1
    rw [Subalgebra.coe_one, ρ.apply_one]
  map_lMul_comp' u v x := Subtype.ext (ρ.apply_lMul_apply u.1 v.1 x.1)

@[simp, grind =] lemma restrictOperation_apply_val (ρ : Operation X Y) (I : Ideal X) (U : Ideal Y)
    (hρ : ∀ u ∈ U, ∀ x ∈ I, ρ u x ∈ I) (u : ↥U.toSubalgebra) (x : ↥I.toSubalgebra) :
    ((restrictOperation ρ I U hρ u x : ↥I.toSubalgebra) : X) = ρ u.1 x.1 := by rfl

-- @probe_exempt
/-- Canonical isomorphism identifying any ideal `K` of `Semidirect ρ` (as an L-subalgebra) with
`Semidirect (restrictOperation ρ (idealFst K) (idealSnd K) _)`. -/
def idealSemidirectEquiv (K : Ideal (Semidirect ρ)) :
    LAlgebra.Equiv ↥K.toSubalgebra
      (Semidirect (restrictOperation ρ (idealFst K) (idealSnd K)
        (fun u _ x hx ↦ idealFst_invariant K u x hx))) where
  toFun p :=
    ⟨⟨p.1.fst, (Ideal.mem_toSubalgebra _).2
        ((mem_semidirect_ideal_iff K p.1).1 ((Ideal.mem_toSubalgebra K).1 p.2)).1⟩,
      ⟨p.1.snd, (Ideal.mem_toSubalgebra _).2
        ((mem_semidirect_ideal_iff K p.1).1 ((Ideal.mem_toSubalgebra K).1 p.2)).2⟩⟩
  invFun q :=
    ⟨⟨q.fst.1, q.snd.1⟩, (Ideal.mem_toSubalgebra K).2
      ((mem_semidirect_ideal_iff K ⟨q.fst.1, q.snd.1⟩).2
        ⟨(Ideal.mem_toSubalgebra _).1 q.fst.2, (Ideal.mem_toSubalgebra _).1 q.snd.2⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_lMul' _ _ := by apply Semidirect.ext <;> apply Subtype.ext <;> rfl

@[simp, grind =] lemma idealSemidirectEquiv_apply_fst_val (K : Ideal (Semidirect ρ))
    (p : ↥K.toSubalgebra) : ((idealSemidirectEquiv K p).fst : X) = p.1.fst := by rfl

@[simp, grind =] lemma idealSemidirectEquiv_apply_snd_val (K : Ideal (Semidirect ρ))
    (p : ↥K.toSubalgebra) : ((idealSemidirectEquiv K p).snd : Y) = p.1.snd := by rfl

end ComponentIdeals

section SymComponentIdeals

variable {X Y : Type*} [CKLAlgebra X] [CKLAlgebra Y] {ρ : CKLAlgebra.Operation X Y}

/-- First component ideal `{x : X | (x, 1) ∈ L}` of an ideal `L` of `CKLAlgebra.SymSemidirect ρ`.
-/
def symIdealFst (L : Ideal (CKLAlgebra.SymSemidirect ρ)) : Ideal X :=
  Ideal.comap (CKLAlgebra.SymSemidirect.inlHom ρ) L

/-- Second component ideal `{u : Y | (1, u) ∈ L}` of an ideal `L` of
`CKLAlgebra.SymSemidirect ρ`. -/
def symIdealSnd (L : Ideal (CKLAlgebra.SymSemidirect ρ)) : Ideal Y :=
  Ideal.comap (CKLAlgebra.SymSemidirect.inrHom ρ) L

@[simp, grind =] lemma mem_symIdealFst (L : Ideal (CKLAlgebra.SymSemidirect ρ)) (x : X) :
    x ∈ symIdealFst L ↔ CKLAlgebra.SymSemidirect.inlHom ρ x ∈ L := by
  rw [symIdealFst, Ideal.mem_comap]

@[simp, grind =] lemma mem_symIdealSnd (L : Ideal (CKLAlgebra.SymSemidirect ρ)) (u : Y) :
    u ∈ symIdealSnd L ↔ CKLAlgebra.SymSemidirect.inrHom ρ u ∈ L := by
  rw [symIdealSnd, Ideal.mem_comap]

/-- `symIdealFst L` equals the kernel of `x ↦ [(x, 1)]_L`. -/
theorem symIdealFst_eq_ker (L : Ideal (CKLAlgebra.SymSemidirect ρ)) :
    symIdealFst L =
      Ideal.ker ((LAlgebra.Quotient.mkHom L).comp (CKLAlgebra.SymSemidirect.inlHom ρ)) := by
  ext x; simp [Ideal.mem_ker, LAlgebra.Quotient.mk'_eq_one_iff]

/-- `symIdealSnd L` equals the kernel of `u ↦ [(1, u)]_L`. -/
theorem symIdealSnd_eq_ker (L : Ideal (CKLAlgebra.SymSemidirect ρ)) :
    symIdealSnd L =
      Ideal.ker ((LAlgebra.Quotient.mkHom L).comp (CKLAlgebra.SymSemidirect.inrHom ρ)) := by
  ext u; simp [Ideal.mem_ker, LAlgebra.Quotient.mk'_eq_one_iff]

/-- Ideal splitting in a symmetric semidirect product of CKL-algebras. -/
theorem mem_symSemidirect_ideal_iff (L : Ideal (CKLAlgebra.SymSemidirect ρ))
    (p : CKLAlgebra.SymSemidirect ρ) :
    p ∈ L ↔ p.1.fst ∈ symIdealFst L ∧ p.1.snd ∈ symIdealSnd L := by
  rcases p with ⟨⟨x, u⟩, hp⟩
  have hmul : lMul (CKLAlgebra.SymSemidirect.inrHom ρ u) ⟨⟨x, u⟩, hp⟩ =
      CKLAlgebra.SymSemidirect.inlHom ρ x := by
    apply Subtype.ext
    rw [Subalgebra.coe_lMul, CKLAlgebra.SymSemidirect.val_inrHom,
      CKLAlgebra.SymSemidirect.val_inlHom]
    apply Semidirect.ext <;> simp
  have hmulOne : lMul (⟨⟨x, u⟩, hp⟩ : CKLAlgebra.SymSemidirect ρ)
      (CKLAlgebra.SymSemidirect.inrHom ρ u) = 1 := by
    apply Subtype.ext
    rw [Subalgebra.coe_lMul, CKLAlgebra.SymSemidirect.val_inrHom, Subalgebra.coe_one]
    apply Semidirect.ext <;> simp
  refine ⟨fun hL ↦ ⟨?_, ?_⟩, fun ⟨hx, hu⟩ ↦ ?_⟩
  · rw [mem_symIdealFst, ← hmul]; exact L.lMul_mem (CKLAlgebra.SymSemidirect.inrHom ρ u) hL
  · rw [mem_symIdealSnd]; exact L.mem_of_lMul_mem hL (hmulOne.symm ▸ L.one_mem)
  · exact L.mem_of_lMul_mem ((mem_symIdealSnd L u).1 hu)
      (hmul.symm ▸ (mem_symIdealFst L x).1 hx)

-- @probe_exempt
/-- Every element of `symIdealFst L` is invariant under `ρ v` for all `v : Y`. -/
theorem symIdealFst_invariant (L : Ideal (CKLAlgebra.SymSemidirect ρ)) :
    ∀ v : Y, ∀ x ∈ symIdealFst L, ρ v x ∈ symIdealFst L := by
  intro v x hx
  have hmul : lMul (CKLAlgebra.SymSemidirect.inrHom ρ v)
      (CKLAlgebra.SymSemidirect.inlHom ρ x) = CKLAlgebra.SymSemidirect.inlHom ρ (ρ v x) := by
    apply Subtype.ext
    rw [Subalgebra.coe_lMul, CKLAlgebra.SymSemidirect.val_inrHom,
      CKLAlgebra.SymSemidirect.val_inlHom]
    apply Semidirect.ext <;> simp
  rw [mem_symIdealFst, ← hmul]
  exact L.lMul_mem (CKLAlgebra.SymSemidirect.inrHom ρ v) ((mem_symIdealFst L x).1 hx)

/-- Restriction of a CKL-operation `ρ` to a subideal pair `(I, U)` preserving `I`. -/
def symRestrictOperation (ρ : CKLAlgebra.Operation X Y) (I : Ideal X) (U : Ideal Y)
    (hρ : ∀ u ∈ U, ∀ x ∈ I, ρ u x ∈ I) :
    CKLAlgebra.Operation ↥I.toSubalgebra ↥U.toSubalgebra where
  toOperation := restrictOperation ρ.toLAlgebraOperation I U hρ
  le_apply' u x := ρ.le_apply u.1 x.1
  comm_apply' u v x := Subtype.ext (ρ.comm_apply u.1 v.1 x.1)
  apply_lMul' u x y := Subtype.ext (ρ.apply_lMul u.1 x.1 y.1)

@[simp, grind =] lemma symRestrictOperation_apply_val (ρ : CKLAlgebra.Operation X Y)
    (I : Ideal X) (U : Ideal Y) (hρ : ∀ u ∈ U, ∀ x ∈ I, ρ u x ∈ I)
    (u : ↥U.toSubalgebra) (x : ↥I.toSubalgebra) :
    ((symRestrictOperation ρ I U hρ u x : ↥I.toSubalgebra) : X) = ρ u.1 x.1 := by rfl

-- @probe_exempt
/-- Canonical isomorphism identifying any ideal `L` of `CKLAlgebra.SymSemidirect ρ` with
`CKLAlgebra.SymSemidirect (symRestrictOperation ...)`. -/
def symIdealSemidirectEquiv (L : Ideal (CKLAlgebra.SymSemidirect ρ)) :
    LAlgebra.Equiv ↥L.toSubalgebra
      (CKLAlgebra.SymSemidirect (symRestrictOperation ρ (symIdealFst L) (symIdealSnd L)
        (fun u _ x hx ↦ symIdealFst_invariant L u x hx))) where
  toFun p :=
    ⟨⟨⟨p.1.1.fst, (Ideal.mem_toSubalgebra _).2
          ((mem_symSemidirect_ideal_iff L p.1).1 ((Ideal.mem_toSubalgebra L).1 p.2)).1⟩,
        ⟨p.1.1.snd, (Ideal.mem_toSubalgebra _).2
          ((mem_symSemidirect_ideal_iff L p.1).1 ((Ideal.mem_toSubalgebra L).1 p.2)).2⟩⟩,
      (CKLAlgebra.mem_symSubalgebra _ _).2
        (Subtype.ext ((CKLAlgebra.mem_symSubalgebra _ _).1 p.1.2))⟩
  invFun q :=
    ⟨⟨⟨q.1.fst.1, q.1.snd.1⟩, (CKLAlgebra.mem_symSubalgebra _ _).2
        (congrArg Subtype.val ((CKLAlgebra.mem_symSubalgebra _ _).1 q.2))⟩,
      (Ideal.mem_toSubalgebra L).2 ((mem_symSemidirect_ideal_iff L _).2
        ⟨(Ideal.mem_toSubalgebra _).1 q.1.fst.2, (Ideal.mem_toSubalgebra _).1 q.1.snd.2⟩)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_lMul' _ _ := by apply Subtype.ext; apply Semidirect.ext <;> apply Subtype.ext <;> rfl

@[simp, grind =] lemma symIdealSemidirectEquiv_apply_fst_val
    (L : Ideal (CKLAlgebra.SymSemidirect ρ)) (p : ↥L.toSubalgebra) :
    ((symIdealSemidirectEquiv L p).1.fst : X) = p.1.1.fst := by rfl

@[simp, grind =] lemma symIdealSemidirectEquiv_apply_snd_val
    (L : Ideal (CKLAlgebra.SymSemidirect ρ)) (p : ↥L.toSubalgebra) :
    ((symIdealSemidirectEquiv L p).1.snd : Y) = p.1.1.snd := by rfl

end SymComponentIdeals

section Example35

/-- Three-element L-algebra `{1, x, y}` with `x · y = y · x = x` (neither KL nor CKL). -/
inductive Ex3_5_X : Type
  | one | x | y
  deriving DecidableEq

/-- Multiplication on `Ex3_5_X` given by `1 · a = a`, `a · 1 = a · a = 1`, and `x · y = y · x = x`.
-/
def ex3_5_mul : Ex3_5_X → Ex3_5_X → Ex3_5_X
  | .one, a => a
  | _, .one => .one
  | .x, .x => .one
  | .y, .y => .one
  | .x, .y => .x
  | .y, .x => .x

/-- Canonical `LAlgebra` structure on `Ex3_5_X`. -/
instance instLAlgebraEx3_5_X : LAlgebra Ex3_5_X where
  one := .one
  le a b := ex3_5_mul a b = .one
  lMul := ex3_5_mul
  one_lMul a := by cases a <;> rfl
  lMul_one a := by cases a <;> rfl
  lMul_self a := by cases a <;> rfl
  cycloid a b c := by cases a <;> cases b <;> cases c <;> rfl
  lMul_antisymm {a b} := by cases a <;> cases b <;> decide
  le_iff_lMul_eq_one _ _ := Iff.rfl

/-- `Ex3_5_X` has cardinality 3 via equivalence with `Fin 3`. -/
def ex3_5_equivFin3 : Ex3_5_X ≃ Fin 3 where
  toFun | .one => 0 | .x => 1 | .y => 2
  invFun | 0 => .one | 1 => .x | 2 => .y
  left_inv a := by cases a <;> rfl
  right_inv i := by
    rcases i with ⟨_ | _ | _ | n, hi⟩ <;> [rfl; rfl; rfl; exact absurd hi (by omega)]

instance instFiniteEx3_5_X : Finite Ex3_5_X := Finite.of_equiv (Fin 3) ex3_5_equivFin3.symm

@[simp, grind =] lemma ex3_5_one_eq : (1 : Ex3_5_X) = .one := by rfl
@[simp, grind =] lemma ex3_5_lMul_x_y : lMul Ex3_5_X.x Ex3_5_X.y = Ex3_5_X.x := by rfl
@[simp, grind =] lemma ex3_5_lMul_y_x : lMul Ex3_5_X.y Ex3_5_X.x = Ex3_5_X.x := by rfl

/-- `Ex3_5_X` is not a KL-algebra (hence not CKL), since `y · (x · y) = x ≠ 1`. -/
theorem ex3_5_not_kl : ∃ a b : Ex3_5_X, lMul a (lMul b a) ≠ 1 := ⟨.y, .x, by decide⟩

theorem ex3_5_not_kl_instance (A : KLAlgebra Ex3_5_X) : A.toLAlgebra ≠ instLAlgebraEx3_5_X := by
  intro h
  have hkl := @KLAlgebra.lMul_lMul_self Ex3_5_X A .y .x
  have hcongr : ∀ {L : LAlgebra Ex3_5_X}, L = instLAlgebraEx3_5_X →
      @lMul Ex3_5_X L .y (@lMul Ex3_5_X L .x .y) =
        @OfNat.ofNat Ex3_5_X 1 (@One.toOfNat1 Ex3_5_X L.toOne) → False := by
    rintro L rfl hL; exact absurd hL (by decide)
  exact hcongr h hkl

/-- Constant-unit L-algebra homomorphism sending every element to `1`. -/
def constOneHom (X Y : Type*) [LAlgebra X] [LAlgebra Y] : Hom X Y where
  toFun _ := 1
  map_lMul' _ _ := by simp

lemma constOneHom_def (X Y : Type*) [LAlgebra X] [LAlgebra Y] :
    ⇑(constOneHom X Y) = fun _ ↦ (1 : Y) := by rfl

@[simp, grind =] lemma constOneHom_apply {X Y : Type*} [LAlgebra X] [LAlgebra Y] (x : X) :
    constOneHom X Y x = 1 := by rfl

/-- `Ex3_5_X` has exactly two L-algebra endomorphisms: `Hom.id` and `constOneHom`. -/
theorem ex3_5_end_eq (f : Hom Ex3_5_X Ex3_5_X) :
    f = Hom.id Ex3_5_X ∨ f = constOneHom Ex3_5_X Ex3_5_X := by
  have h1 : f .one = .one := f.map_one
  have hxy : f .x = lMul (f .x) (f .y) := by
    simpa [ex3_5_lMul_x_y] using f.map_lMul .x .y
  cases hx : f .x <;> cases hy : f .y <;> rw [hx, hy] at hxy
  · right; ext a; cases a <;> simp [h1, hx, hy]
  · exact absurd hxy (by decide)
  · exact absurd hxy (by decide)
  · exact absurd hxy (by decide)
  · exact absurd hxy (by decide)
  · left; ext a; cases a <;> simp [h1, hx, hy, Hom.id_apply]
  · exact absurd hxy (by decide)
  · exact absurd hxy (by decide)
  · exact absurd hxy (by decide)

theorem ex3_5_id_ne_constOneHom : Hom.id Ex3_5_X ≠ constOneHom Ex3_5_X Ex3_5_X := by
  intro h; have hx := DFunLike.congr_fun h Ex3_5_X.x; simp [Hom.id_apply] at hx

/-- Operation of `Bool` on `Ex3_5_X` sending `true` to `Hom.id` and `false` to `constOneHom`. -/
def ex3_5_op : Operation Ex3_5_X Bool where
  toFun b := if b then Hom.id Ex3_5_X else constOneHom Ex3_5_X Ex3_5_X
  map_one' := by
    have h1 : (1 : Bool) = true := by decide
    simp [h1]
  map_lMul_comp' u v a := by cases u <;> cases v <;> simp [Hom.id_apply, constOneHom_apply]

@[simp, grind =] lemma ex3_5_op_true (a : Ex3_5_X) : ex3_5_op true a = a := by
  change Hom.id Ex3_5_X a = a; exact Hom.id_apply a

@[simp, grind =] lemma ex3_5_op_false (a : Ex3_5_X) : ex3_5_op false a = 1 := by rfl

/-- `Ex3_5_X` is a simple L-algebra, so it has exactly two ideals (`⊥` and `⊤`). -/
theorem ex3_5_X_isSimple : IsSimple Ex3_5_X := by
  rw [isSimple_iff]
  intro I
  by_cases hx : Ex3_5_X.x ∈ I
  · right; ext a; simp only [Ideal.mem_top, iff_true]
    cases a
    · exact I.one_mem
    · exact hx
    · exact I.mem_of_lMul_mem hx (by simpa using hx)
  · by_cases hy : Ex3_5_X.y ∈ I
    · exfalso; exact hx (by simpa using I.lMul_mem Ex3_5_X.x hy)
    · left; ext a; simp only [Ideal.mem_bot, ex3_5_one_eq]
      cases a
      · exact iff_of_true I.one_mem rfl
      · exact iff_of_false hx (by decide)
      · exact iff_of_false hy (by decide)

theorem ex3_5_X_bot_ne_top : (⊥ : Ideal Ex3_5_X) ≠ ⊤ := fun h ↦ by
  have hx : Ex3_5_X.x ∈ (⊥ : Ideal Ex3_5_X) := h ▸ Ideal.mem_top _; simp at hx

private lemma nat_card_ideal_of_isSimple {Z : Type*} [LAlgebra Z]
    (hsim : IsSimple Z) (hne : (⊥ : Ideal Z) ≠ ⊤) : Nat.card (Ideal Z) = 2 := by
  classical
  let e : Ideal Z ≃ Fin 2 :=
    { toFun := fun I ↦ if I = ⊤ then 1 else 0
      invFun := fun | 0 => ⊥ | 1 => ⊤
      left_inv := fun I ↦ by rcases isSimple_iff.1 hsim I with rfl | rfl <;> simp [hne]
      right_inv := fun i ↦ by
        rcases i with ⟨_ | _ | n, hi⟩ <;> [simp [hne]; simp; exact absurd hi (by omega)] }
  rw [Nat.card_congr e, Nat.card_fin]

theorem ex3_5_X_ideal_card : Nat.card (Ideal Ex3_5_X) = 2 :=
  nat_card_ideal_of_isSimple ex3_5_X_isSimple ex3_5_X_bot_ne_top

theorem bool_ideal_card : Nat.card (Ideal Bool) = 2 :=
  nat_card_ideal_of_isSimple Bool.isSimple fun h ↦ by
    have hf : false ∈ (⊥ : Ideal Bool) := h ▸ Ideal.mem_top _; simp at hf

/-- The unique proper nontrivial ideal `⊤ ⋊ ⊥ = ker(sndHom)` of `Semidirect ex3_5_op`. -/
def ex3_5_midIdeal : Ideal (Semidirect ex3_5_op) := Ideal.ker (Semidirect.sndHom ex3_5_op)

@[simp, grind =] lemma mem_ex3_5_midIdeal (p : Semidirect ex3_5_op) :
    p ∈ ex3_5_midIdeal ↔ p.snd = true := by
  rw [ex3_5_midIdeal, Ideal.mem_ker, Semidirect.sndHom_apply]
  have h1 : (1 : Bool) = true := by decide
  rw [h1]

@[simp] lemma idealFst_ex3_5_midIdeal : idealFst ex3_5_midIdeal = ⊤ := by
  have h1 : (1 : Bool) = true := by decide
  ext a; simp [h1]

@[simp] lemma idealSnd_ex3_5_midIdeal : idealSnd ex3_5_midIdeal = ⊥ := by
  have h1 : (1 : Bool) = true := by decide
  ext b; simp [Ideal.mem_bot, h1]

/-- `Semidirect ex3_5_op` has exactly three ideals: `⊥`, `ex3_5_midIdeal`, and `⊤`. -/
theorem ex3_5_semidirect_ideals (K : Ideal (Semidirect ex3_5_op)) :
    K = ⊥ ∨ K = ex3_5_midIdeal ∨ K = ⊤ := by
  rcases isSimple_iff.1 ex3_5_X_isSimple (idealFst K) with hF | hF <;>
    rcases isSimple_iff.1 Bool.isSimple (idealSnd K) with hS | hS
  · left; exact ideal_eq_of_idealFst_eq_of_idealSnd_eq (by simp [hF]) (by simp [hS])
  · exfalso
    have hu : (⟨1, false⟩ : Semidirect ex3_5_op) ∈ K := by
      rw [mem_semidirect_ideal_iff, hF, hS]; exact ⟨Ideal.one_mem _, Ideal.mem_top _⟩
    have hmul : lMul (⟨1, false⟩ : Semidirect ex3_5_op) ⟨Ex3_5_X.x, 1⟩ = 1 := by
      apply Semidirect.ext <;> simp
    have hxK : (⟨Ex3_5_X.x, 1⟩ : Semidirect ex3_5_op) ∈ K :=
      K.mem_of_lMul_mem hu (hmul.symm ▸ K.one_mem)
    have hxF : Ex3_5_X.x ∈ (⊥ : Ideal Ex3_5_X) := hF ▸ (mem_idealFst K Ex3_5_X.x).2 hxK
    simp at hxF
  · right; left; exact ideal_eq_of_idealFst_eq_of_idealSnd_eq (by simp [hF]) (by simp [hS])
  · right; right; exact ideal_eq_of_idealFst_eq_of_idealSnd_eq (by simp [hF]) (by simp [hS])

theorem ex3_5_semidirect_ideal_card : Nat.card (Ideal (Semidirect ex3_5_op)) = 3 := by
  classical
  have h12 : (⊥ : Ideal (Semidirect ex3_5_op)) ≠ ex3_5_midIdeal := fun h ↦ by
    have h1 : (1 : Bool) = true := by decide
    have hx : (⟨Ex3_5_X.x, 1⟩ : Semidirect ex3_5_op) ∈ (⊥ : Ideal (Semidirect ex3_5_op)) := by
      rw [h]; simp [h1]
    exact absurd (congrArg Semidirect.fst (Ideal.mem_bot.mp hx)) (by decide)
  have h23 : ex3_5_midIdeal ≠ ⊤ := fun h ↦ by
    have hf : (⟨1, false⟩ : Semidirect ex3_5_op) ∈ ex3_5_midIdeal := h ▸ Ideal.mem_top _
    simp at hf
  have h13 : (⊥ : Ideal (Semidirect ex3_5_op)) ≠ ⊤ := fun h ↦ by
    have hf : (⟨1, false⟩ : Semidirect ex3_5_op) ∈ (⊥ : Ideal (Semidirect ex3_5_op)) :=
      h ▸ Ideal.mem_top _
    have h1 : (1 : Bool) = true := by decide
    have hs := congrArg Semidirect.snd (Ideal.mem_bot.mp hf)
    simp [h1] at hs
  let e : Ideal (Semidirect ex3_5_op) ≃ Fin 3 :=
    { toFun := fun K ↦ if K = ⊥ then 0 else if K = ex3_5_midIdeal then 1 else 2
      invFun := fun | 0 => ⊥ | 1 => ex3_5_midIdeal | 2 => ⊤
      left_inv := fun K ↦ by
        rcases ex3_5_semidirect_ideals K with rfl | rfl | rfl <;>
          simp [h12.symm, h13.symm, h23.symm]
      right_inv := fun i ↦ by
        rcases i with ⟨_ | _ | _ | n, hi⟩ <;>
          [simp; simp [h12.symm]; simp [h13.symm, h23.symm]; exact absurd hi (by omega)] }
  rw [Nat.card_congr e, Nat.card_fin]

/-- `{1} × Bool` is not an ideal of `Semidirect ex3_5_op`. -/
theorem ex3_5_bot_top_not_ideal :
    ¬ ∃ K : Ideal (Semidirect ex3_5_op),
      (K : Set (Semidirect ex3_5_op)) = {p : Semidirect ex3_5_op | p.fst = 1} := by
  rintro ⟨K, hK⟩
  have hu : (⟨1, false⟩ : Semidirect ex3_5_op) ∈ K := by
    change (⟨1, false⟩ : Semidirect ex3_5_op) ∈ (K : Set (Semidirect ex3_5_op))
    rw [hK]; rfl
  have hmul : lMul (⟨1, false⟩ : Semidirect ex3_5_op) ⟨Ex3_5_X.x, 1⟩ = 1 := by
    apply Semidirect.ext <;> simp
  have hx : (⟨Ex3_5_X.x, 1⟩ : Semidirect ex3_5_op) ∈ K :=
    K.mem_of_lMul_mem hu (hmul.symm ▸ K.one_mem)
  change (⟨Ex3_5_X.x, 1⟩ : Semidirect ex3_5_op) ∈ (K : Set (Semidirect ex3_5_op)) at hx
  rw [hK] at hx; exact absurd hx (by decide)

end Example35

section IdealCharacterization

variable {X Y : Type*} [LAlgebra X] [LAlgebra Y] {ρ : Operation X Y}

/-- Underlying subset `{p : Semidirect ρ | p.fst ∈ I ∧ p.snd ∈ U}` associated to ideals
`I : Ideal X` and `U : Ideal Y`. -/
def semidirectIdealSet (I : Ideal X) (U : Ideal Y) : Set (Semidirect ρ) :=
  {p : Semidirect ρ | p.fst ∈ I ∧ p.snd ∈ U}

@[simp, grind =] lemma mem_semidirectIdealSet (I : Ideal X) (U : Ideal Y) (p : Semidirect ρ) :
    p ∈ semidirectIdealSet (ρ := ρ) I U ↔ p.fst ∈ I ∧ p.snd ∈ U := by rfl

private lemma equivMod_of_operation {I : Ideal X}
    (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I) (w : Y) {a b : X} (hab : I.EquivMod a b) :
    I.EquivMod (ρ w a) (ρ w b) := by
  rw [Ideal.equivMod_iff] at hab ⊢
  rw [← (ρ w).map_lMul, ← (ρ w).map_lMul]
  exact ⟨h1 w _ hab.1, h1 w _ hab.2⟩

private lemma equivMod_apply_self_of_mem {I : Ideal X} {U : Ideal Y}
    (h2 : ∀ u ∈ U, ∀ x ∈ I, ∀ y : X,
      lMul (lMul x (ρ u y)) y ∈ I ∧ lMul y (lMul x (ρ u y)) ∈ I)
    {u : Y} (hu : u ∈ U) (y : X) : I.EquivMod (ρ u y) y :=
  I.equivMod_iff.2 (by simpa only [one_lMul] using h2 u hu 1 I.one_mem y)

private lemma semidirectIdeal_iter_equivMod {I : Ideal X} {U : Ideal Y}
    (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I)
    (h2 : ∀ u ∈ U, ∀ x ∈ I, ∀ y : X,
      lMul (lMul x (ρ u y)) y ∈ I ∧ lMul y (lMul x (ρ u y)) ∈ I)
    (p q : Semidirect ρ) (hx : p.fst ∈ I) (hu : p.snd ∈ U) :
    I.EquivMod (ρ (lMul (lMul p.snd q.snd) q.snd) (lMul p q).fst) q.fst ∧
      I.EquivMod (ρ (lMul q.snd (lMul p.snd q.snd)) q.fst) q.fst := by
  have h1x : I.EquivMod
      (ρ (lMul (lMul p.snd q.snd) q.snd) (ρ (lMul p.snd q.snd) p.fst)) 1 :=
    I.equivMod_one_iff.mpr (h1 _ _ (h1 _ _ hx))
  have h2y : I.EquivMod (ρ (lMul q.snd p.snd) q.fst) q.fst :=
    equivMod_apply_self_of_mem h2 (U.lMul_mem q.snd hu) q.fst
  have h3y : I.EquivMod
      (ρ (lMul (lMul p.snd q.snd) q.snd) (ρ (lMul q.snd p.snd) q.fst)) q.fst :=
    I.equivMod_trans (equivMod_of_operation h1 _ h2y)
      (equivMod_apply_self_of_mem h2 (U.lMul_lMul_mem q.snd hu) q.fst)
  have hfst : I.EquivMod (ρ (lMul (lMul p.snd q.snd) q.snd) (lMul p q).fst) q.fst := by
    rw [Semidirect.fst_lMul, (ρ _).map_lMul]
    simpa only [one_lMul] using I.equivMod_lMul h1x h3y
  exact ⟨hfst, equivMod_apply_self_of_mem h2 (U.lMul_lMul_self_mem q.snd hu) q.fst⟩

/-- Construct an ideal of `Semidirect ρ` with carrier `semidirectIdealSet I U` from `(I'1)` and
`(I'2)`. -/
def semidirectIdeal (I : Ideal X) (U : Ideal Y)
    (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I)
    (h2 : ∀ u ∈ U, ∀ x ∈ I, ∀ y : X,
      lMul (lMul x (ρ u y)) y ∈ I ∧ lMul y (lMul x (ρ u y)) ∈ I) :
    Ideal (Semidirect ρ) where
  carrier := semidirectIdealSet I U
  one_mem' := ⟨I.one_mem, U.one_mem⟩
  mem_of_lMul_mem' {p q} hp hpq := by
    refine ⟨?_, U.mem_of_lMul_mem hp.2 hpq.2⟩
    have hpy : ρ (lMul q.snd p.snd) q.fst ∈ I := I.mem_of_lMul_mem (h1 _ _ hp.1) hpq.1
    exact I.mem_of_lMul_mem hpy
      (I.equivMod_iff.1 (equivMod_apply_self_of_mem h2 (U.lMul_mem q.snd hp.2) q.fst)).1
  lMul_mem_left' {p} q hp := ⟨I.lMul_mem _ (h1 _ _ hp.1), U.lMul_mem q.snd hp.2⟩
  lMul_lMul_mem' {p} q hp := by
    refine ⟨?_, U.lMul_lMul_mem q.snd hp.2⟩
    have ⟨hA, hB⟩ := semidirectIdeal_iter_equivMod h1 h2 p q hp.1 hp.2
    have htot := I.equivMod_lMul hA hB
    rw [lMul_self] at htot; exact I.equivMod_one_iff.mp htot
  lMul_lMul_self_mem' {p} q hp := by
    refine ⟨?_, U.lMul_lMul_self_mem q.snd hp.2⟩
    have ⟨hA, hB⟩ := semidirectIdeal_iter_equivMod h1 h2 p q hp.1 hp.2
    have htot := I.equivMod_lMul hB hA
    rw [lMul_self] at htot; exact I.equivMod_one_iff.mp htot

@[simp, grind =] lemma mem_semidirectIdeal (I : Ideal X) (U : Ideal Y)
    (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I)
    (h2 : ∀ u ∈ U, ∀ x ∈ I, ∀ y : X,
      lMul (lMul x (ρ u y)) y ∈ I ∧ lMul y (lMul x (ρ u y)) ∈ I) (p : Semidirect ρ) :
    p ∈ semidirectIdeal I U h1 h2 ↔ p.fst ∈ I ∧ p.snd ∈ U := by rfl

lemma idealFst_semidirectIdeal (I : Ideal X) (U : Ideal Y)
    (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I)
    (h2 : ∀ u ∈ U, ∀ x ∈ I, ∀ y : X,
      lMul (lMul x (ρ u y)) y ∈ I ∧ lMul y (lMul x (ρ u y)) ∈ I) :
    idealFst (semidirectIdeal I U h1 h2) = I := by ext x; simp [U.one_mem]

lemma idealSnd_semidirectIdeal (I : Ideal X) (U : Ideal Y)
    (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I)
    (h2 : ∀ u ∈ U, ∀ x ∈ I, ∀ y : X,
      lMul (lMul x (ρ u y)) y ∈ I ∧ lMul y (lMul x (ρ u y)) ∈ I) :
    idealSnd (semidirectIdeal I U h1 h2) = U := by ext u; simp [I.one_mem]

/-- Characterization of when `semidirectIdealSet I U` forms an ideal of `Semidirect ρ`. -/
theorem isIdeal_semidirectSet_iff (I : Ideal X) (U : Ideal Y) :
    (∃ K : Ideal (Semidirect ρ), (K : Set (Semidirect ρ)) = semidirectIdealSet I U) ↔
      (∀ v : Y, ∀ x ∈ I, ρ v x ∈ I) ∧
      (∀ u ∈ U, ∀ x ∈ I, ∀ y : X,
        lMul (lMul x (ρ u y)) y ∈ I ∧ lMul y (lMul x (ρ u y)) ∈ I) := by
  refine ⟨fun ⟨K, hK⟩ ↦ ⟨fun v x hx ↦ ?_, fun u hu x hx y ↦ ?_⟩,
    fun ⟨h1, h2⟩ ↦ ⟨semidirectIdeal I U h1 h2, rfl⟩⟩
  · have hmem : ∀ p : Semidirect ρ, p ∈ K ↔ p.fst ∈ I ∧ p.snd ∈ U := fun p ↦ by
      change p ∈ (K : Set (Semidirect ρ)) ↔ _; rw [hK]; rfl
    have hmul : lMul (⟨1, v⟩ : Semidirect ρ) ⟨x, 1⟩ = ⟨ρ v x, 1⟩ := by
      apply Semidirect.ext <;> simp
    exact ((hmem _).1 (hmul ▸ K.lMul_mem ⟨1, v⟩ ((hmem _).2 ⟨hx, U.one_mem⟩))).1
  · have hmem : ∀ p : Semidirect ρ, p ∈ K ↔ p.fst ∈ I ∧ p.snd ∈ U := fun p ↦ by
      change p ∈ (K : Set (Semidirect ρ)) ↔ _; rw [hK]; rfl
    have hpK : (⟨x, u⟩ : Semidirect ρ) ∈ K := (hmem _).2 ⟨hx, hu⟩
    have hmul1 : lMul (⟨x, u⟩ : Semidirect ρ) ⟨y, 1⟩ = ⟨lMul x (ρ u y), 1⟩ := by
      apply Semidirect.ext <;> simp
    have hmul2 : lMul (lMul (⟨x, u⟩ : Semidirect ρ) ⟨y, 1⟩) ⟨y, 1⟩ =
        ⟨lMul (lMul x (ρ u y)) y, 1⟩ := by rw [hmul1]; apply Semidirect.ext <;> simp
    have hmul3 : lMul (⟨y, 1⟩ : Semidirect ρ) (lMul (⟨x, u⟩ : Semidirect ρ) ⟨y, 1⟩) =
        ⟨lMul y (lMul x (ρ u y)), 1⟩ := by rw [hmul1]; apply Semidirect.ext <;> simp
    exact ⟨((hmem _).1 (hmul2 ▸ K.lMul_lMul_mem ⟨y, 1⟩ hpK)).1,
      ((hmem _).1 (hmul3 ▸ K.lMul_lMul_self_mem ⟨y, 1⟩ hpK)).1⟩

-- @probe_exempt
/-- `{1} ⋊ U` is an ideal of `Semidirect ρ` iff `ρ u = Hom.id X` for every `u ∈ U`. -/
theorem isIdeal_bot_semidirect_iff (U : Ideal Y) :
    (∃ K : Ideal (Semidirect ρ),
      (K : Set (Semidirect ρ)) = semidirectIdealSet (⊥ : Ideal X) U) ↔
        ∀ u ∈ U, ρ u = Hom.id X := by
  rw [isIdeal_semidirectSet_iff]
  refine ⟨fun ⟨_, h2⟩ u hu ↦ Hom.ext fun y ↦ ?_, fun hρ ↦ ⟨fun v x hx ↦ ?_, fun u hu x hx y ↦ ?_⟩⟩
  · have hy := h2 u hu 1 (⊥ : Ideal X).one_mem y
    simp only [Ideal.mem_bot, one_lMul] at hy
    rw [Hom.id_apply]; exact lMul_antisymm hy.1 hy.2
  · rw [Ideal.mem_bot] at hx ⊢; rw [hx, ρ.apply_self_one v]
  · rw [Ideal.mem_bot] at hx; rw [hx, one_lMul, hρ u hu, Hom.id_apply, lMul_self]
    exact ⟨Ideal.one_mem ⊥, Ideal.one_mem ⊥⟩

-- @probe_exempt
/-- Upper bound on the number of ideals of a finite semidirect product:
`Nat.card (Ideal (Semidirect ρ)) ≤ Nat.card (Ideal X) * Nat.card (Ideal Y)`. -/
theorem card_ideal_semidirect_le [Finite X] [Finite Y] :
    Nat.card (Ideal (Semidirect ρ)) ≤ Nat.card (Ideal X) * Nat.card (Ideal Y) := by
  have : Finite (Ideal X) := Finite.of_injective (fun I : Ideal X ↦ (I : Set X))
    SetLike.coe_injective
  have : Finite (Ideal Y) := Finite.of_injective (fun U : Ideal Y ↦ (U : Set Y))
    SetLike.coe_injective
  let phi : Ideal (Semidirect ρ) → Ideal X × Ideal Y := fun K ↦ (idealFst K, idealSnd K)
  have hphi : Function.Injective phi := fun K₁ K₂ h ↦
    ideal_eq_of_idealFst_eq_of_idealSnd_eq (congrArg Prod.fst h) (congrArg Prod.snd h)
  rw [← Nat.card_prod]
  exact Nat.card_le_card_of_injective phi hphi

-- @probe_exempt
/-- Equality `Nat.card (Ideal (Semidirect ρ)) = Nat.card (Ideal X) * Nat.card (Ideal Y)` holds
iff `ρ u = Hom.id X` for all `u : Y`. -/
theorem card_ideal_semidirect_eq_iff [Finite X] [Finite Y] :
    Nat.card (Ideal (Semidirect ρ)) = Nat.card (Ideal X) * Nat.card (Ideal Y) ↔
      ∀ u : Y, ρ u = Hom.id X := by
  have : Finite (Ideal X) := Finite.of_injective (fun I : Ideal X ↦ (I : Set X))
    SetLike.coe_injective
  have : Finite (Ideal Y) := Finite.of_injective (fun U : Ideal Y ↦ (U : Set Y))
    SetLike.coe_injective
  let phi : Ideal (Semidirect ρ) → Ideal X × Ideal Y := fun K ↦ (idealFst K, idealSnd K)
  have hphi : Function.Injective phi := fun K₁ K₂ h ↦
    ideal_eq_of_idealFst_eq_of_idealSnd_eq (congrArg Prod.fst h) (congrArg Prod.snd h)
  refine ⟨fun hcard ↦ ?_, fun hρ ↦ ?_⟩
  · rw [← Nat.card_prod] at hcard
    obtain ⟨K, hK⟩ := ((Nat.bijective_iff_injective_and_card phi).2 ⟨hphi, hcard⟩).2 (⊥, ⊤)
    have hK1 : idealFst K = ⊥ := congrArg Prod.fst hK
    have hK2 : idealSnd K = ⊤ := congrArg Prod.snd hK
    have hset : (K : Set (Semidirect ρ)) = semidirectIdealSet (⊥ : Ideal X) (⊤ : Ideal Y) := by
      ext p; rw [SetLike.mem_coe, mem_semidirect_ideal_iff, mem_semidirectIdealSet, hK1, hK2]
    exact fun u ↦ ((isIdeal_bot_semidirect_iff (ρ := ρ) ⊤).1 ⟨K, hset⟩) u (Ideal.mem_top u)
  · have hsurj : Function.Surjective phi := by
      rintro ⟨I, U⟩
      have h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I := fun v x hx ↦ by
        rw [hρ v, Hom.id_apply]; exact hx
      have h2 : ∀ u ∈ U, ∀ x ∈ I, ∀ y : X,
          lMul (lMul x (ρ u y)) y ∈ I ∧ lMul y (lMul x (ρ u y)) ∈ I := fun u _ x hx y ↦ by
        rw [hρ u, Hom.id_apply]; exact ⟨I.lMul_lMul_mem y hx, I.lMul_lMul_self_mem y hx⟩
      exact ⟨semidirectIdeal I U h1 h2,
        Prod.ext (idealFst_semidirectIdeal I U h1 h2) (idealSnd_semidirectIdeal I U h1 h2)⟩
    rw [← Nat.card_prod]
    exact (Nat.bijective_iff_injective_and_card phi).1 ⟨hphi, hsurj⟩ |>.2

-- @probe_exempt
theorem card_ideal_semidirect_eq_iff_triv [Finite X] [Finite Y] :
    Nat.card (Ideal (Semidirect ρ)) = Nat.card (Ideal X) * Nat.card (Ideal Y) ↔
      ρ = Operation.triv X Y := by
  rw [card_ideal_semidirect_eq_iff]
  exact ⟨fun h ↦ Operation.ext fun u ↦ (h u).trans (Operation.triv_def u).symm,
    fun h u ↦ by rw [h, Operation.triv_def]⟩

end IdealCharacterization

section QuotientOperations

variable {X Y : Type*} [LAlgebra X] [LAlgebra Y] {ρ : Operation X Y}

/-- Induced L-algebra operation `ρ^I : Y → End(X / I)` when `I` is `ρ`-invariant. -/
def quotFirstOp (I : Ideal X) (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I) :
    Operation (LAlgebra.Quotient I) Y where
  toFun v := LAlgebra.Quotient.lift I ((LAlgebra.Quotient.mkHom I).comp (ρ v)) fun x hx ↦ by
    rw [Ideal.mem_ker, Hom.comp_apply, LAlgebra.Quotient.mkHom_apply,
      LAlgebra.Quotient.mk'_eq_one_iff]
    exact h1 v x hx
  map_one' := by
    ext q; induction q using LAlgebra.Quotient.ind with | h x =>
    simp [LAlgebra.Quotient.lift_mk', ρ.apply_one, Hom.id_apply]
  map_lMul_comp' u v q := by
    induction q using LAlgebra.Quotient.ind with | h x =>
    simp [LAlgebra.Quotient.lift_mk', ρ.apply_lMul_apply]

@[simp, grind =] lemma quotFirstOp_mk' (I : Ideal X) (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I)
    (v : Y) (x : X) :
    quotFirstOp (ρ := ρ) I h1 v (LAlgebra.Quotient.mk' x) = LAlgebra.Quotient.mk' (ρ v x) := by
  change LAlgebra.Quotient.lift I ((LAlgebra.Quotient.mkHom I).comp (ρ v)) _
    (LAlgebra.Quotient.mk' x) = _
  rw [LAlgebra.Quotient.lift_mk', Hom.comp_apply, LAlgebra.Quotient.mkHom_apply]

/-- Induced quotient operation `ρ̃ : Y / U → End(X / I)` when `I` is `ρ`-invariant and
`quotFirstOp I h1 u = Hom.id` for every `u ∈ U`. -/
def quotQuotOp (I : Ideal X) (U : Ideal Y) (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I)
    (hU : ∀ u ∈ U, quotFirstOp (ρ := ρ) I h1 u = Hom.id (LAlgebra.Quotient I)) :
    Operation (LAlgebra.Quotient I) (LAlgebra.Quotient U) where
  toFun qY := _root_.Quotient.lift (fun v : Y ↦ quotFirstOp (ρ := ρ) I h1 v)
    (fun v w hvw ↦ by
      change U.setoid.r v w at hvw; rw [Ideal.setoid_r, Ideal.equivMod_iff] at hvw
      ext qX
      have hcompat := (quotFirstOp (ρ := ρ) I h1).apply_lMul_apply v w qX
      simpa only [hU _ hvw.1, hU _ hvw.2, Hom.id_apply] using hcompat) qY
  map_one' := by
    rw [← LAlgebra.Quotient.mk'_one U]
    exact (quotFirstOp (ρ := ρ) I h1).map_one
  map_lMul_comp' q₁ q₂ qX := by
    induction q₁ using LAlgebra.Quotient.ind with | h u =>
    induction q₂ using LAlgebra.Quotient.ind with | h v =>
    exact (quotFirstOp (ρ := ρ) I h1).apply_lMul_apply u v qX

@[simp, grind =] lemma quotQuotOp_mk' (I : Ideal X) (U : Ideal Y)
    (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I)
    (hU : ∀ u ∈ U, quotFirstOp (ρ := ρ) I h1 u = Hom.id (LAlgebra.Quotient I)) (v : Y) (x : X) :
    quotQuotOp (ρ := ρ) I U h1 hU (LAlgebra.Quotient.mk' v) (LAlgebra.Quotient.mk' x) =
      LAlgebra.Quotient.mk' (ρ v x) := by
  change quotFirstOp (ρ := ρ) I h1 v (LAlgebra.Quotient.mk' x) = _
  exact quotFirstOp_mk' I h1 v x

private def semidirectQuotProj (I : Ideal X) (U : Ideal Y) (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I)
    (hU : ∀ u ∈ U, quotFirstOp (ρ := ρ) I h1 u = Hom.id (LAlgebra.Quotient I)) :
    Hom (Semidirect ρ) (Semidirect (quotQuotOp (ρ := ρ) I U h1 hU)) where
  toFun p := ⟨LAlgebra.Quotient.mk' p.fst, LAlgebra.Quotient.mk' p.snd⟩
  map_lMul' p q := by
    apply Semidirect.ext <;> dsimp only
    · rw [Semidirect.fst_lMul, Semidirect.fst_lMul]; dsimp only
      rw [← LAlgebra.Quotient.mk'_lMul (I := U) p.snd q.snd,
        ← LAlgebra.Quotient.mk'_lMul (I := U) q.snd p.snd,
        quotQuotOp_mk', quotQuotOp_mk', LAlgebra.Quotient.mk'_lMul]
    · rw [Semidirect.snd_lMul, Semidirect.snd_lMul]; dsimp only
      rw [LAlgebra.Quotient.mk'_lMul]

private lemma ker_semidirectQuotProj (I : Ideal X) (U : Ideal Y)
    (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I)
    (hU : ∀ u ∈ U, quotFirstOp (ρ := ρ) I h1 u = Hom.id (LAlgebra.Quotient I))
    (K : Ideal (Semidirect ρ)) (hK : (K : Set (Semidirect ρ)) = semidirectIdealSet I U) :
    Ideal.ker (semidirectQuotProj (ρ := ρ) I U h1 hU) = K := by
  ext p; rw [Ideal.mem_ker]
  change (⟨LAlgebra.Quotient.mk' p.fst, LAlgebra.Quotient.mk' p.snd⟩ :
      Semidirect (quotQuotOp (ρ := ρ) I U h1 hU)) = 1 ↔ p ∈ (K : Set (Semidirect ρ))
  rw [hK, mem_semidirectIdealSet, Semidirect.ext_iff, Semidirect.fst_one, Semidirect.snd_one,
    LAlgebra.Quotient.mk'_eq_one_iff, LAlgebra.Quotient.mk'_eq_one_iff]

/-- Quotient isomorphism `(X ⋊_ρ Y) / K ≃ (X / I) ⋊_{ρ̃} (Y / U)` for any ideal `K` with carrier
`semidirectIdealSet I U`. -/
noncomputable def quotientSemidirectEquivOfEq (I : Ideal X) (U : Ideal Y)
    (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I)
    (hU : ∀ u ∈ U, quotFirstOp (ρ := ρ) I h1 u = Hom.id (LAlgebra.Quotient I))
    (K : Ideal (Semidirect ρ)) (hK : (K : Set (Semidirect ρ)) = semidirectIdealSet I U) :
    LAlgebra.Equiv (LAlgebra.Quotient K) (Semidirect (quotQuotOp (ρ := ρ) I U h1 hU)) :=
  LAlgebra.Equiv.ofBijective
    (LAlgebra.Quotient.lift K (semidirectQuotProj (ρ := ρ) I U h1 hU)
      (ker_semidirectQuotProj I U h1 hU K hK ▸ le_rfl))
    (show Function.Bijective _ from
      ⟨(LAlgebra.Quotient.lift_injective_iff K _ _).2 (ker_semidirectQuotProj I U h1 hU K hK),
        fun ⟨qx, qu⟩ ↦ by
          obtain ⟨x, rfl⟩ := LAlgebra.Quotient.mk'_surjective I qx
          obtain ⟨u, rfl⟩ := LAlgebra.Quotient.mk'_surjective U qu
          exact ⟨LAlgebra.Quotient.mk' ⟨x, u⟩, by rw [LAlgebra.Quotient.lift_mk']; rfl⟩⟩)

@[simp, grind =] lemma quotientSemidirectEquivOfEq_mk' (I : Ideal X) (U : Ideal Y)
    (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I)
    (hU : ∀ u ∈ U, quotFirstOp (ρ := ρ) I h1 u = Hom.id (LAlgebra.Quotient I))
    (K : Ideal (Semidirect ρ)) (hK : (K : Set (Semidirect ρ)) = semidirectIdealSet I U)
    (p : Semidirect ρ) :
    quotientSemidirectEquivOfEq I U h1 hU K hK (LAlgebra.Quotient.mk' p) =
      ⟨LAlgebra.Quotient.mk' p.fst, LAlgebra.Quotient.mk' p.snd⟩ := by
  rw [quotientSemidirectEquivOfEq, LAlgebra.Equiv.ofBijective_apply, LAlgebra.Quotient.lift_mk']
  rfl

/-- Quotient isomorphism `(X ⋊_ρ Y) / (I ⋊ U) ≃ (X / I) ⋊_{ρ̃} (Y / U)` for a factorizable ideal
`semidirectIdeal I U h1 h2`. -/
noncomputable def quotientSemidirectEquiv (I : Ideal X) (U : Ideal Y)
    (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I)
    (h2 : ∀ u ∈ U, ∀ x ∈ I, ∀ y : X,
      lMul (lMul x (ρ u y)) y ∈ I ∧ lMul y (lMul x (ρ u y)) ∈ I) :
    LAlgebra.Equiv (LAlgebra.Quotient (semidirectIdeal I U h1 h2))
      (Semidirect (quotQuotOp (ρ := ρ) I U h1 fun u hu ↦ Hom.ext fun q ↦ by
        induction q using LAlgebra.Quotient.ind with | h y =>
        rw [quotFirstOp_mk', Hom.id_apply, LAlgebra.Quotient.mk'_eq_mk']
        exact equivMod_apply_self_of_mem h2 hu y)) :=
  quotientSemidirectEquivOfEq I U h1 _ (semidirectIdeal I U h1 h2) rfl

@[simp, grind =] lemma quotientSemidirectEquiv_mk' (I : Ideal X) (U : Ideal Y)
    (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I)
    (h2 : ∀ u ∈ U, ∀ x ∈ I, ∀ y : X,
      lMul (lMul x (ρ u y)) y ∈ I ∧ lMul y (lMul x (ρ u y)) ∈ I) (p : Semidirect ρ) :
    quotientSemidirectEquiv I U h1 h2 (LAlgebra.Quotient.mk' p) =
      ⟨LAlgebra.Quotient.mk' p.fst, LAlgebra.Quotient.mk' p.snd⟩ := by
  rw [quotientSemidirectEquiv]
  exact quotientSemidirectEquivOfEq_mk' I U h1 _ (semidirectIdeal I U h1 h2) rfl p

/-- For any ideal `K` of `Semidirect ρ`, `quotFirstOp (idealFst K) _` acts trivially on
`LAlgebra.Quotient (idealFst K)` for all elements of `idealSnd K`. -/
theorem theorem_3_8_quotFirstOp_eq_id (K : Ideal (Semidirect ρ)) :
    ∀ u ∈ idealSnd K,
      quotFirstOp (ρ := ρ) (idealFst K) (idealFst_invariant K) u =
        Hom.id (LAlgebra.Quotient (idealFst K)) := by
  have hcond := (isIdeal_semidirectSet_iff (ρ := ρ) (idealFst K) (idealSnd K)).1
    ⟨K, coe_ideal_eq_semidirect K⟩
  intro u hu; ext q
  induction q using LAlgebra.Quotient.ind with | h y =>
  rw [quotFirstOp_mk', Hom.id_apply, LAlgebra.Quotient.mk'_eq_mk']
  exact equivMod_apply_self_of_mem hcond.2 hu y

/-- Canonical quotient isomorphism `(X ⋊_ρ Y) / K ≃ (X / K_X) ⋊_{ρ̃} (Y / K_Y)` for every ideal
`K` of `Semidirect ρ`. -/
noncomputable def theorem_3_8_equiv (K : Ideal (Semidirect ρ)) :
    LAlgebra.Equiv (LAlgebra.Quotient K)
      (Semidirect (quotQuotOp (ρ := ρ) (idealFst K) (idealSnd K) (idealFst_invariant K)
        (theorem_3_8_quotFirstOp_eq_id K))) :=
  quotientSemidirectEquivOfEq (idealFst K) (idealSnd K) (idealFst_invariant K)
    (theorem_3_8_quotFirstOp_eq_id K) K (coe_ideal_eq_semidirect K)

@[simp, grind =] lemma theorem_3_8_equiv_mk' (K : Ideal (Semidirect ρ)) (p : Semidirect ρ) :
    theorem_3_8_equiv K (LAlgebra.Quotient.mk' p) =
      ⟨LAlgebra.Quotient.mk' p.fst, LAlgebra.Quotient.mk' p.snd⟩ := by
  rw [theorem_3_8_equiv]
  exact quotientSemidirectEquivOfEq_mk' (idealFst K) (idealSnd K) (idealFst_invariant K)
    (theorem_3_8_quotFirstOp_eq_id K) K (coe_ideal_eq_semidirect K) p

/-- Forward direction of the quotient characterization of ideals in `Semidirect ρ`. -/
theorem theorem_3_8_forward (K : Ideal (Semidirect ρ)) :
    ∃ (ρt : Operation (LAlgebra.Quotient (idealFst K)) (LAlgebra.Quotient (idealSnd K))),
      (∀ v : Y, ∀ x : X,
        ρt (LAlgebra.Quotient.mk' v) (LAlgebra.Quotient.mk' x) =
          LAlgebra.Quotient.mk' (ρ v x)) ∧
      Nonempty (LAlgebra.Equiv (LAlgebra.Quotient K) (Semidirect ρt)) :=
  ⟨quotQuotOp (idealFst K) (idealSnd K) (idealFst_invariant K) (theorem_3_8_quotFirstOp_eq_id K),
    fun v x ↦ quotQuotOp_mk' _ _ _ _ v x, ⟨theorem_3_8_equiv K⟩⟩

lemma restrictOperation_top_eq_triv_iff {Z : Type*} [LAlgebra Z]
    (σ : Operation Z Y) (U : Ideal Y) (hσ : ∀ u ∈ U, ∀ z ∈ (⊤ : Ideal Z), σ u z ∈ (⊤ : Ideal Z)) :
    restrictOperation σ ⊤ U hσ = Operation.triv _ _ ↔ ∀ u ∈ U, σ u = Hom.id Z := by
  refine ⟨fun h u hu ↦ Hom.ext fun z ↦ ?_, fun h ↦ Operation.ext fun u ↦ Hom.ext fun z ↦ ?_⟩
  · have hz := congrArg (fun a : ↥(⊤ : Ideal Z).toSubalgebra ↦ (a : Z))
      (DFunLike.congr_fun (DFunLike.congr_fun h ⟨u, (Ideal.mem_toSubalgebra U).2 hu⟩)
        ⟨z, (Ideal.mem_toSubalgebra _).2 (Ideal.mem_top z)⟩)
    simpa [Operation.triv_apply] using hz
  · apply Subtype.ext
    simp only [restrictOperation_apply_val, Operation.triv_apply,
      h u.1 ((Ideal.mem_toSubalgebra U).1 u.2), Hom.id_apply]

/-- Four-way equivalence characterizing when `semidirectIdealSet I U` is an ideal of
`Semidirect ρ`. -/
theorem corollary_3_9_tfae (I : Ideal X) (U : Ideal Y) :
    List.TFAE
      [ ∃ K : Ideal (Semidirect ρ), (K : Set (Semidirect ρ)) = semidirectIdealSet I U,
        ∃ ρt : Operation (LAlgebra.Quotient I) (LAlgebra.Quotient U),
          (∀ v : Y, ∀ x : X,
            ρt (LAlgebra.Quotient.mk' v) (LAlgebra.Quotient.mk' x) =
              LAlgebra.Quotient.mk' (ρ v x)) ∧
          ∀ K : Ideal (Semidirect ρ), (K : Set (Semidirect ρ)) = semidirectIdealSet I U →
            Nonempty (LAlgebra.Equiv (LAlgebra.Quotient K) (Semidirect ρt)),
        ∃ ρI : Operation (LAlgebra.Quotient I) Y,
          (∀ v : Y, ∀ x : X,
            ρI v (LAlgebra.Quotient.mk' x) = LAlgebra.Quotient.mk' (ρ v x)) ∧
          ∀ u ∈ U, ρI u = Hom.id (LAlgebra.Quotient I),
        ∃ ρI : Operation (LAlgebra.Quotient I) Y,
          (∀ v : Y, ∀ x : X,
            ρI v (LAlgebra.Quotient.mk' x) = LAlgebra.Quotient.mk' (ρ v x)) ∧
          ∃ L : Ideal (Semidirect ρI),
            (L : Set (Semidirect ρI)) =
              semidirectIdealSet (⊥ : Ideal (LAlgebra.Quotient I)) U ] := by
  tfae_have 1 → 2 := by
    rintro ⟨K, hK⟩
    have hcond := (isIdeal_semidirectSet_iff (ρ := ρ) I U).1 ⟨K, hK⟩
    have hU : ∀ u ∈ U, quotFirstOp (ρ := ρ) I hcond.1 u = Hom.id (LAlgebra.Quotient I) := by
      intro u hu; ext q
      induction q using LAlgebra.Quotient.ind with | h y =>
      rw [quotFirstOp_mk', Hom.id_apply, LAlgebra.Quotient.mk'_eq_mk']
      exact equivMod_apply_self_of_mem hcond.2 hu y
    exact ⟨quotQuotOp I U hcond.1 hU, fun v x ↦ quotQuotOp_mk' I U hcond.1 hU v x,
      fun K' hK' ↦ ⟨quotientSemidirectEquivOfEq I U hcond.1 hU K' hK'⟩⟩
  tfae_have 2 → 3 := by
    rintro ⟨ρt, hcompat, _⟩
    have h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I := fun v x hx ↦ by
      rw [← LAlgebra.Quotient.mk'_eq_one_iff I, ← hcompat v x,
        (LAlgebra.Quotient.mk'_eq_one_iff I).2 hx, (ρt (LAlgebra.Quotient.mk' v)).map_one]
    refine ⟨quotFirstOp I h1, fun v x ↦ quotFirstOp_mk' I h1 v x, fun u hu ↦ Hom.ext fun q ↦ ?_⟩
    induction q using LAlgebra.Quotient.ind with | h y =>
    have hu1 : (LAlgebra.Quotient.mk' u : LAlgebra.Quotient U) = 1 :=
      (LAlgebra.Quotient.mk'_eq_one_iff U).2 hu
    rw [quotFirstOp_mk', Hom.id_apply, ← hcompat u y, hu1, ρt.apply_one]
  tfae_have 3 → 4 := fun ⟨ρI, hcompat, hU⟩ ↦
    ⟨ρI, hcompat, (isIdeal_bot_semidirect_iff (ρ := ρI) U).2 hU⟩
  tfae_have 4 → 1 := by
    rintro ⟨ρI, hcompat, L, hL⟩
    have hU : ∀ u ∈ U, ρI u = Hom.id (LAlgebra.Quotient I) :=
      (isIdeal_bot_semidirect_iff (ρ := ρI) U).1 ⟨L, hL⟩
    refine (isIdeal_semidirectSet_iff (ρ := ρ) I U).2 ⟨fun v x hx ↦ ?_, fun u hu x hx y ↦ ?_⟩
    · rw [← LAlgebra.Quotient.mk'_eq_one_iff I, ← hcompat v x,
        (LAlgebra.Quotient.mk'_eq_one_iff I).2 hx, (ρI v).map_one]
    · have hId : LAlgebra.Quotient.mk' (ρ u y) =
          (LAlgebra.Quotient.mk' y : LAlgebra.Quotient I) := by
        rw [← hcompat u y, hU u hu, Hom.id_apply]
      have hx1 : (LAlgebra.Quotient.mk' x : LAlgebra.Quotient I) = 1 :=
        (LAlgebra.Quotient.mk'_eq_one_iff I).2 hx
      refine ⟨(LAlgebra.Quotient.mk'_eq_one_iff I).1 ?_,
        (LAlgebra.Quotient.mk'_eq_one_iff I).1 ?_⟩ <;> simp [LAlgebra.Quotient.mk'_lMul, hx1, hId]
  tfae_finish

end QuotientOperations

section Example310AndLemma311

section Example310

theorem ex3_10_spanSingleton_one : Ideal.spanSingleton Ex3_5_X.one = (⊥ : Ideal Ex3_5_X) := by
  rw [← ex3_5_one_eq]; exact Ideal.spanSingleton_one

theorem ex3_10_spanSingleton_false : Ideal.spanSingleton false = (⊤ : Ideal Bool) := by
  rcases isSimple_iff.1 Bool.isSimple (Ideal.spanSingleton false) with h | h
  · exfalso; have hf : false ∈ (⊥ : Ideal Bool) := h ▸ Ideal.mem_spanSingleton_self false
    simp at hf
  · exact h

theorem ex3_10_spanSingleton_one_false :
    Ideal.spanSingleton (⟨Ex3_5_X.one, false⟩ : Semidirect ex3_5_op) = ⊤ := by
  rcases ex3_5_semidirect_ideals
      (Ideal.spanSingleton (⟨Ex3_5_X.one, false⟩ : Semidirect ex3_5_op)) with h | h | h
  · exfalso
    have hf : (⟨Ex3_5_X.one, false⟩ : Semidirect ex3_5_op) ∈ (⊥ : Ideal (Semidirect ex3_5_op)) :=
      h ▸ Ideal.mem_spanSingleton_self _
    have h1 : (1 : Bool) = true := by decide
    have hs := congrArg Semidirect.snd (Ideal.mem_bot.mp hf)
    simp [h1] at hs
  · exfalso
    have hf : (⟨Ex3_5_X.one, false⟩ : Semidirect ex3_5_op) ∈ ex3_5_midIdeal :=
      h ▸ Ideal.mem_spanSingleton_self _
    simp at hf
  · exact h

theorem ex3_10_lImp_mid_bot :
    Ideal.lImp ex3_5_midIdeal (⊥ : Ideal (Semidirect ex3_5_op)) = ⊥ := by
  rcases ex3_5_semidirect_ideals
      (Ideal.lImp ex3_5_midIdeal (⊥ : Ideal (Semidirect ex3_5_op))) with h | h | h
  · exact h
  · exfalso
    have hle := Ideal.lImp_inf_le ex3_5_midIdeal (⊥ : Ideal (Semidirect ex3_5_op))
    rw [h, inf_idem] at hle
    have hx : (⟨Ex3_5_X.x, true⟩ : Semidirect ex3_5_op) ∈ (⊥ : Ideal (Semidirect ex3_5_op)) :=
      hle (by simp)
    exact absurd (congrArg Semidirect.fst (Ideal.mem_bot.mp hx)) (by decide)
  · exfalso
    have hle := Ideal.lImp_inf_le ex3_5_midIdeal (⊥ : Ideal (Semidirect ex3_5_op))
    rw [h, top_inf_eq] at hle
    have hx : (⟨Ex3_5_X.x, true⟩ : Semidirect ex3_5_op) ∈ (⊥ : Ideal (Semidirect ex3_5_op)) :=
      hle (by simp)
    exact absurd (congrArg Semidirect.fst (Ideal.mem_bot.mp hx)) (by decide)

/-- Ideal Heyting multiplication does not commute with semidirect products in general:
`(I₂ ⋊ J₁) · (I₁ ⋊ J₁) ≠ (I₂ · I₁) ⋊ (J₁ · J₁)` on `Semidirect ex3_5_op`. -/
theorem ex3_10_lImp_ne_semidirect :
    ((Ideal.lImp ex3_5_midIdeal (⊥ : Ideal (Semidirect ex3_5_op)) :
        Ideal (Semidirect ex3_5_op)) : Set (Semidirect ex3_5_op)) ≠
      semidirectIdealSet (Ideal.lImp (⊤ : Ideal Ex3_5_X) ⊥) (Ideal.lImp (⊥ : Ideal Bool) ⊥) := by
  intro h; rw [ex3_10_lImp_mid_bot] at h
  have hmem : (⟨Ex3_5_X.one, false⟩ : Semidirect ex3_5_op) ∈
      semidirectIdealSet (Ideal.lImp (⊤ : Ideal Ex3_5_X) ⊥) (Ideal.lImp (⊥ : Ideal Bool) ⊥) := by
    rw [mem_semidirectIdealSet]
    refine ⟨(Ideal.mem_lImp_iff _ _).2 ?_, (Ideal.mem_lImp_iff _ _).2 inf_le_right⟩
    rw [← ex3_5_one_eq, Ideal.spanSingleton_one, bot_inf_eq]
  rw [← h] at hmem
  have h1 : (1 : Bool) = true := by decide
  have hs := congrArg Semidirect.snd (Ideal.mem_bot.mp hmem)
  simp [h1] at hs

end Example310

section Lemma311

variable {X Y : Type*} [LAlgebra X] [LAlgebra Y] {ρ : Operation X Y}

/-- Kernel set `{u : Y | quotFirstOp I h1 u = Hom.id (LAlgebra.Quotient I)}` of the induced
operation `quotFirstOp I h1`. (This set is not always an ideal of `Y` in general.) -/
def quotOpKerSet (I : Ideal X) (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I) : Set Y :=
  {u : Y | quotFirstOp (ρ := ρ) I h1 u = Hom.id (LAlgebra.Quotient I)}

@[simp, grind =] lemma mem_quotOpKerSet (I : Ideal X) (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I) (u : Y) :
    u ∈ quotOpKerSet (ρ := ρ) I h1 ↔
      quotFirstOp (ρ := ρ) I h1 u = Hom.id (LAlgebra.Quotient I) := by rfl

/-- Second component of the principal ideal generated by `p : Semidirect ρ` is the principal
ideal generated by `p.snd`. -/
theorem idealSnd_spanSingleton (p : Semidirect ρ) :
    idealSnd (Ideal.spanSingleton p) = Ideal.spanSingleton p.snd := by
  apply _root_.le_antisymm
  · let M : Ideal (Semidirect ρ) := Ideal.comap (Semidirect.sndHom ρ) (Ideal.spanSingleton p.snd)
    have hpM : p ∈ M := by
      rw [Ideal.mem_comap, Semidirect.sndHom_apply]; exact Ideal.mem_spanSingleton_self p.snd
    have hKM : Ideal.spanSingleton p ≤ M := Ideal.spanSingleton_le_iff.mpr hpM
    intro u hu
    have huM := hKM ((mem_idealSnd _ _).1 hu)
    rw [Ideal.mem_comap, Semidirect.sndHom_apply] at huM; exact huM
  · exact Ideal.spanSingleton_le_iff.mpr
      ((mem_semidirect_ideal_iff (Ideal.spanSingleton p) p).1 (Ideal.mem_spanSingleton_self p)).2

/-- The principal ideal generated by `p.fst` is contained in `idealFst (Ideal.spanSingleton p)`. -/
theorem spanSingleton_le_idealFst_spanSingleton (p : Semidirect ρ) :
    Ideal.spanSingleton p.fst ≤ idealFst (Ideal.spanSingleton p) :=
  Ideal.spanSingleton_le_iff.mpr
    ((mem_semidirect_ideal_iff (Ideal.spanSingleton p) p).1 (Ideal.mem_spanSingleton_self p)).1

theorem coe_spanSingleton_semidirect (p : Semidirect ρ) :
    (Ideal.spanSingleton p : Set (Semidirect ρ)) =
      semidirectIdealSet (idealFst (Ideal.spanSingleton p)) (Ideal.spanSingleton p.snd) := by
  rw [coe_ideal_eq_semidirect, idealSnd_spanSingleton]; rfl

/-- First-component bound for Heyting implication of ideals in `Semidirect ρ`. -/
theorem idealFst_lImp_le (K₁ K₂ : Ideal (Semidirect ρ)) :
    idealFst (Ideal.lImp K₁ K₂) ≤ Ideal.lImp (idealFst K₁) (idealFst K₂) := by
  intro x hx; rw [Ideal.mem_lImp_iff]; intro z ⟨hzSpan, hzK₁⟩
  have hz1 : (⟨z, 1⟩ : Semidirect ρ) ∈ Ideal.spanSingleton (⟨x, 1⟩ : Semidirect ρ) :=
    (mem_idealFst _ z).1 (spanSingleton_le_idealFst_spanSingleton (⟨x, 1⟩ : Semidirect ρ) hzSpan)
  have hzL : (⟨z, 1⟩ : Semidirect ρ) ∈ Ideal.spanSingleton (⟨x, 1⟩ : Semidirect ρ) ⊓ K₁ :=
    ⟨hz1, (mem_semidirect_ideal_iff K₁ ⟨z, 1⟩).2 ⟨hzK₁, (idealSnd K₁).one_mem⟩⟩
  have hle : Ideal.spanSingleton (⟨x, 1⟩ : Semidirect ρ) ⊓ K₁ ≤ K₂ :=
    (Ideal.mem_lImp_iff K₁ K₂).1 ((mem_idealFst _ x).1 hx)
  exact ((mem_semidirect_ideal_iff K₂ ⟨z, 1⟩).1 (hle hzL)).1

/-- Second-component bound for Heyting implication of ideals in `Semidirect ρ`. -/
theorem idealSnd_lImp_le (K₁ K₂ : Ideal (Semidirect ρ)) :
    idealSnd (Ideal.lImp K₁ K₂) ≤ Ideal.lImp (idealSnd K₁) (idealSnd K₂) := by
  intro u hu; rw [Ideal.mem_lImp_iff]; intro w ⟨hwSpan, hwK₁⟩
  have hwSpan' : w ∈ idealSnd (Ideal.spanSingleton (⟨1, u⟩ : Semidirect ρ)) := by
    rw [idealSnd_spanSingleton]; exact hwSpan
  have hwL : (⟨1, w⟩ : Semidirect ρ) ∈ Ideal.spanSingleton (⟨1, u⟩ : Semidirect ρ) ⊓ K₁ :=
    ⟨(mem_idealSnd _ w).1 hwSpan',
      (mem_semidirect_ideal_iff K₁ ⟨1, w⟩).2 ⟨(idealFst K₁).one_mem, hwK₁⟩⟩
  have hle : Ideal.spanSingleton (⟨1, u⟩ : Semidirect ρ) ⊓ K₁ ≤ K₂ :=
    (Ideal.mem_lImp_iff K₁ K₂).1 ((mem_idealSnd _ u).1 hu)
  exact ((mem_semidirect_ideal_iff K₂ ⟨1, w⟩).1 (hle hwL)).2

/-- Exact element characterization of `Ideal.lImp K₁ K₂` in `Semidirect ρ`. -/
theorem mem_lImp_semidirect_iff (K₁ K₂ : Ideal (Semidirect ρ)) (p : Semidirect ρ) :
    p ∈ Ideal.lImp K₁ K₂ ↔
      p.fst ∈ Ideal.lImp (idealFst K₁) (idealFst K₂) ∧
      p.snd ∈ Ideal.lImp (idealSnd K₁) (idealSnd K₂) ∧
      idealFst (Ideal.spanSingleton p) ⊓ idealFst K₁ ≤ idealFst K₂ := by
  refine ⟨fun hp ↦ ?_, fun ⟨_, hsnd, hfst⟩ ↦ ?_⟩
  · have h1 := ((mem_semidirect_ideal_iff (Ideal.lImp K₁ K₂) p).1 hp).1
    have h2 := ((mem_semidirect_ideal_iff (Ideal.lImp K₁ K₂) p).1 hp).2
    refine ⟨idealFst_lImp_le K₁ K₂ h1, idealSnd_lImp_le K₁ K₂ h2, fun z ⟨hz1, hz2⟩ ↦ ?_⟩
    have hzL : (⟨z, 1⟩ : Semidirect ρ) ∈ Ideal.spanSingleton p ⊓ K₁ :=
      ⟨(mem_idealFst _ z).1 hz1,
        (mem_semidirect_ideal_iff K₁ ⟨z, 1⟩).2 ⟨hz2, (idealSnd K₁).one_mem⟩⟩
    exact ((mem_semidirect_ideal_iff K₂ ⟨z, 1⟩).1 ((Ideal.mem_lImp_iff K₁ K₂).1 hp hzL)).1
  · rw [Ideal.mem_lImp_iff]; intro q ⟨hq1, hq2⟩
    change q ∈ Ideal.spanSingleton p at hq1; change q ∈ K₁ at hq2
    rw [mem_semidirect_ideal_iff] at hq1 hq2 ⊢; rw [idealSnd_spanSingleton] at hq1
    exact ⟨hfst ⟨hq1.1, hq2.1⟩,
      (Ideal.mem_lImp_iff (idealSnd K₁) (idealSnd K₂)).1 hsnd ⟨hq1.2, hq2.2⟩⟩

lemma coe_ker_sndHom :
    (Ideal.ker (Semidirect.sndHom ρ) : Set (Semidirect ρ)) =
      semidirectIdealSet (⊤ : Ideal X) (⊥ : Ideal Y) := by
  ext p; simp [Ideal.mem_ker]

/-- First component of `(X ⋊ {1}) · K`: `idealFst (lImp (ker sndHom) K) = idealFst K`. -/
theorem idealFst_lImp_ker_sndHom (K : Ideal (Semidirect ρ)) :
    idealFst (Ideal.lImp (Ideal.ker (Semidirect.sndHom ρ)) K) = idealFst K := by
  apply _root_.le_antisymm
  · have hle := idealFst_lImp_le (Ideal.ker (Semidirect.sndHom ρ)) K
    have htop : idealFst (Ideal.ker (Semidirect.sndHom ρ)) = ⊤ := by ext x; simp [Ideal.mem_ker]
    rw [htop] at hle
    exact hle.trans fun x hx ↦
      (Ideal.mem_lImp_iff ⊤ (idealFst K)).1 hx ⟨Ideal.mem_spanSingleton_self x, Ideal.mem_top x⟩
  · exact idealFst_mono (Ideal.le_lImp_iff.mpr inf_le_left)

/-- Factorization of `(X ⋊ {1}) · K` as `idealFst K ⋊ V` where
`V = idealSnd (Ideal.lImp (Ideal.ker (Semidirect.sndHom ρ)) K)`. -/
theorem coe_lImp_ker_sndHom (K : Ideal (Semidirect ρ)) :
    (Ideal.lImp (Ideal.ker (Semidirect.sndHom ρ)) K : Set (Semidirect ρ)) =
      semidirectIdealSet (idealFst K)
        (idealSnd (Ideal.lImp (Ideal.ker (Semidirect.sndHom ρ)) K)) := by
  rw [coe_ideal_eq_semidirect, idealFst_lImp_ker_sndHom]; rfl

theorem le_idealSnd_lImp_ker_sndHom_iff (K : Ideal (Semidirect ρ)) (W : Ideal Y) :
    W ≤ idealSnd (Ideal.lImp (Ideal.ker (Semidirect.sndHom ρ)) K) ↔
      ∃ M : Ideal (Semidirect ρ),
        (M : Set (Semidirect ρ)) = semidirectIdealSet (idealFst K) W := by
  let L := Ideal.lImp (Ideal.ker (Semidirect.sndHom ρ)) K
  have hLcond := (isIdeal_semidirectSet_iff (ρ := ρ) (idealFst K) (idealSnd L)).1
    ⟨L, coe_lImp_ker_sndHom K⟩
  refine ⟨fun hW ↦ ?_, fun ⟨M, hM⟩ ↦ ?_⟩
  · exact (isIdeal_semidirectSet_iff (ρ := ρ) (idealFst K) W).2
      ⟨hLcond.1, fun u hu x hx y ↦ hLcond.2 u (hW hu) x hx y⟩
  · have hMK : M ⊓ Ideal.ker (Semidirect.sndHom ρ) ≤ K := by
      intro p ⟨hpM, hpKer⟩
      have hpSet : p ∈ semidirectIdealSet (idealFst K) W := by
        change p ∈ (M : Set (Semidirect ρ)) at hpM; rwa [hM] at hpM
      change p ∈ Ideal.ker (Semidirect.sndHom ρ) at hpKer
      rw [Ideal.mem_ker, Semidirect.sndHom_apply] at hpKer
      exact (mem_semidirect_ideal_iff K p).2 ⟨hpSet.1, hpKer ▸ (idealSnd K).one_mem⟩
    have hML : M ≤ L := Ideal.le_lImp_iff.mpr hMK
    intro u hu
    have huM : (⟨1, u⟩ : Semidirect ρ) ∈ M := by
      change (⟨1, u⟩ : Semidirect ρ) ∈ (M : Set (Semidirect ρ))
      rw [hM]; exact ⟨(idealFst K).one_mem, hu⟩
    exact (mem_idealSnd L u).2 (hML huM)

/-- `idealSnd (lImp (ker sndHom) K)` is the greatest ideal `W` of `Y` such that `idealFst K ⋊ W`
is an ideal of `Semidirect ρ`. -/
theorem idealSnd_lImp_ker_sndHom_isGreatest (K : Ideal (Semidirect ρ)) :
    IsGreatest
      {W : Ideal Y | ∃ M : Ideal (Semidirect ρ),
        (M : Set (Semidirect ρ)) = semidirectIdealSet (idealFst K) W}
      (idealSnd (Ideal.lImp (Ideal.ker (Semidirect.sndHom ρ)) K)) :=
  ⟨(le_idealSnd_lImp_ker_sndHom_iff K _).1 le_rfl,
    fun _ hW ↦ (le_idealSnd_lImp_ker_sndHom_iff K _).2 hW⟩

theorem le_idealSnd_lImp_ker_sndHom_iff_subset_quotOpKerSet (K : Ideal (Semidirect ρ))
    (W : Ideal Y) :
    W ≤ idealSnd (Ideal.lImp (Ideal.ker (Semidirect.sndHom ρ)) K) ↔
      (W : Set Y) ⊆ quotOpKerSet (idealFst K) (idealFst_invariant K) := by
  rw [le_idealSnd_lImp_ker_sndHom_iff]
  have ht := corollary_3_9_tfae (ρ := ρ) (idealFst K) W
  have h13 : (∃ M : Ideal (Semidirect ρ),
        (M : Set (Semidirect ρ)) = semidirectIdealSet (idealFst K) W) ↔
      ∃ ρI : Operation (LAlgebra.Quotient (idealFst K)) Y,
        (∀ v : Y, ∀ x : X,
          ρI v (LAlgebra.Quotient.mk' x) = LAlgebra.Quotient.mk' (ρ v x)) ∧
        ∀ u ∈ W, ρI u = Hom.id (LAlgebra.Quotient (idealFst K)) := ht.out 1 3
  rw [h13]
  refine ⟨fun ⟨ρI, hcompat, hW⟩ u hu ↦ ?_, fun hsub ↦ ?_⟩
  · rw [mem_quotOpKerSet]; ext q
    induction q using LAlgebra.Quotient.ind with | h y =>
    rw [quotFirstOp_mk', ← hcompat u y, hW u hu, Hom.id_apply]
  · exact ⟨quotFirstOp (idealFst K) (idealFst_invariant K),
      fun v x ↦ quotFirstOp_mk' _ _ v x, fun u hu ↦ hsub hu⟩

/-- Sharp replacement for `ker(ρ^I)`: `idealSnd (lImp (ker sndHom) K)` equals the supremum of
all ideals of `Y` contained in `quotOpKerSet (idealFst K) _`. -/
theorem idealSnd_lImp_ker_sndHom_eq_sSup (K : Ideal (Semidirect ρ)) :
    idealSnd (Ideal.lImp (Ideal.ker (Semidirect.sndHom ρ)) K) =
      sSup {W : Ideal Y | (W : Set Y) ⊆ quotOpKerSet (idealFst K) (idealFst_invariant K)} :=
  _root_.le_antisymm
    (le_sSup ((le_idealSnd_lImp_ker_sndHom_iff_subset_quotOpKerSet K _).1 le_rfl))
    (sSup_le fun W hW ↦ (le_idealSnd_lImp_ker_sndHom_iff_subset_quotOpKerSet K W).2 hW)

/-- Whenever `quotOpKerSet (idealFst K) _` is an ideal `V₀` of `Y`, it coincides with
`idealSnd (lImp (ker sndHom) K)`. -/
theorem idealSnd_lImp_ker_sndHom_eq_of_isIdeal (K : Ideal (Semidirect ρ)) (V₀ : Ideal Y)
    (hV₀ : (V₀ : Set Y) = quotOpKerSet (idealFst K) (idealFst_invariant K)) :
    idealSnd (Ideal.lImp (Ideal.ker (Semidirect.sndHom ρ)) K) = V₀ :=
  _root_.le_antisymm
    (show (idealSnd (Ideal.lImp (Ideal.ker (Semidirect.sndHom ρ)) K) : Set Y) ⊆ (V₀ : Set Y) from
      hV₀ ▸ (le_idealSnd_lImp_ker_sndHom_iff_subset_quotOpKerSet K _).1 le_rfl)
    ((le_idealSnd_lImp_ker_sndHom_iff_subset_quotOpKerSet K V₀).2 (hV₀ ▸ Set.Subset.rfl))

end Lemma311

section Lemma311Counterexample

private lemma fin2_lMul_val (a b : BooleanAsLAlgebra (Fin 2 → Bool)) (i : Fin 2) :
    (lMul a b).val i = (!(a.val i) || b.val i) := by rw [BooleanAsLAlgebra.lMul_val]; rfl

private def diagSwapBit (u0 u1 x0 x1 i : Bool) : Bool :=
  if u0 = u1 then (if i then x0 else x1) else (if i then x1 else x0)

private lemma diagSwapBit_comp :
    ∀ u0 u1 v0 v1 x0 x1 b : Bool,
      diagSwapBit (!u0 || v0) (!u1 || v1)
        (diagSwapBit u0 u1 x0 x1 true) (diagSwapBit u0 u1 x0 x1 false) b =
      diagSwapBit (!v0 || u0) (!v1 || u1)
        (diagSwapBit v0 v1 x0 x1 true) (diagSwapBit v0 v1 x0 x1 false) b := by
  decide

private def swapFin2Hom :
    Hom (BooleanAsLAlgebra (Fin 2 → Bool)) (BooleanAsLAlgebra (Fin 2 → Bool)) where
  toFun x := ⟨fun i ↦ x.val (1 - i)⟩
  map_lMul' x y := BooleanAsLAlgebra.ext (funext fun i ↦ by simp only [fin2_lMul_val])

/-- Nontrivial L-algebra operation of `BooleanAsLAlgebra (Fin 2 → Bool)` on itself, mapping
diagonal elements `(t, t)` to `id` and off-diagonal elements to coordinate swap. -/
def finTwoDiagSwapOp :
    Operation (BooleanAsLAlgebra (Fin 2 → Bool)) (BooleanAsLAlgebra (Fin 2 → Bool)) where
  toFun u := if u.val 0 = u.val 1 then Hom.id _ else swapFin2Hom
  map_one' := by simp [BooleanAsLAlgebra.val_one]
  map_lMul_comp' u v x := by
    have hswap : ∀ (z : BooleanAsLAlgebra (Fin 2 → Bool)) (i : Fin 2),
        (swapFin2Hom z).val i = z.val (1 - i) := fun _ _ ↦ rfl
    have hval : ∀ (w z : BooleanAsLAlgebra (Fin 2 → Bool)) (i : Fin 2),
        ((if w.val 0 = w.val 1 then Hom.id _ else swapFin2Hom) z).val i =
          diagSwapBit (w.val 0) (w.val 1) (z.val 0) (z.val 1) (decide (i = 0)) := by
      intro w z i
      have hi : i = 0 ∨ i = 1 := by
        rcases i with ⟨_ | _ | n, hn⟩
        · left; rfl
        · right; rfl
        · exact absurd hn (by omega)
      rcases hi with rfl | rfl <;> split_ifs with h <;>
        simp [diagSwapBit, h, Hom.id_apply, hswap]
    have hd1 : decide ((1 : Fin 2) = 0) = false := by decide
    apply BooleanAsLAlgebra.ext; funext i
    simp only [hval]
    simp only [fin2_lMul_val, hd1]
    exact diagSwapBit_comp (u.val 0) (u.val 1) (v.val 0) (v.val 1) (x.val 0) (x.val 1)
      (decide (i = 0))

@[simp, grind =] lemma finTwoDiagSwapOp_apply (u x : BooleanAsLAlgebra (Fin 2 → Bool)) :
    finTwoDiagSwapOp u x = if u.val 0 = u.val 1 then x else ⟨fun i ↦ x.val (1 - i)⟩ := by
  change (if u.val 0 = u.val 1 then Hom.id _ else swapFin2Hom) x = _
  split_ifs
  · exact Hom.id_apply x
  · rfl

private lemma zero_mem_finTwoDiagSwap_ker :
    (0 : BooleanAsLAlgebra (Fin 2 → Bool)) ∈
      quotOpKerSet (ρ := finTwoDiagSwapOp)
        (idealFst (⊥ : Ideal (Semidirect finTwoDiagSwapOp)))
        (idealFst_invariant (⊥ : Ideal (Semidirect finTwoDiagSwapOp))) := by
  rw [mem_quotOpKerSet]; ext q
  induction q using LAlgebra.Quotient.ind with | h x =>
  simp [finTwoDiagSwapOp_apply, BooleanAsLAlgebra.val_zero, Hom.id_apply]

private lemma e0_not_mem_finTwoDiagSwap_ker :
    (⟨fun i ↦ decide (i = 0)⟩ : BooleanAsLAlgebra (Fin 2 → Bool)) ∉
      quotOpKerSet (ρ := finTwoDiagSwapOp)
        (idealFst (⊥ : Ideal (Semidirect finTwoDiagSwapOp)))
        (idealFst_invariant (⊥ : Ideal (Semidirect finTwoDiagSwapOp))) := by
  intro haKer
  let a : BooleanAsLAlgebra (Fin 2 → Bool) := ⟨fun i ↦ decide (i = 0)⟩
  rw [mem_quotOpKerSet] at haKer
  have he0 := DFunLike.congr_fun haKer (LAlgebra.Quotient.mk' a)
  rw [quotFirstOp_mk', Hom.id_apply, LAlgebra.Quotient.mk'_eq_mk', Ideal.equivMod_iff] at he0
  have hne : a.val 0 ≠ a.val 1 := by decide
  have heq : finTwoDiagSwapOp a a = ⟨fun i ↦ a.val (1 - i)⟩ := by
    simp [finTwoDiagSwapOp_apply, hne]
  rw [heq] at he0
  have h1 : (⟨lMul (⟨fun i ↦ a.val (1 - i)⟩ : BooleanAsLAlgebra (Fin 2 → Bool)) a, 1⟩ :
      Semidirect finTwoDiagSwapOp) = 1 := Ideal.mem_bot.mp ((mem_idealFst _ _).1 he0.1)
  have h0 := congrArg (fun p : Semidirect finTwoDiagSwapOp ↦ p.fst.val 1) h1
  simp [a, fin2_lMul_val, BooleanAsLAlgebra.val_one] at h0

private lemma lMul_zero_e0 :
    lMul (0 : BooleanAsLAlgebra (Fin 2 → Bool)) ⟨fun i ↦ decide (i = 0)⟩ = 1 := by
  apply BooleanAsLAlgebra.ext; funext i
  rw [fin2_lMul_val, BooleanAsLAlgebra.val_zero, BooleanAsLAlgebra.val_one]; simp

/-- Non-vacuity witness for the counterexample setup: `BooleanAsLAlgebra (Fin 2 → Bool)` is a
nontrivial Hilbert algebra carrying `finTwoDiagSwapOp`, and `⊥` is an ideal of
`Semidirect finTwoDiagSwapOp`. -/
theorem lemma_3_11_counterexample_nonvacuity :
    Nontrivial (BooleanAsLAlgebra (Fin 2 → Bool)) ∧
      ∃ ρ : Operation (BooleanAsLAlgebra (Fin 2 → Bool)) (BooleanAsLAlgebra (Fin 2 → Bool)),
        ∃ K : Ideal (Semidirect ρ), idealFst K = ⊥ ∧ idealSnd K = ⊥ :=
  ⟨⟨⟨⟨fun _ ↦ false⟩, ⟨fun _ ↦ true⟩, fun h ↦ by
      have h0 := congrArg (fun a : BooleanAsLAlgebra (Fin 2 → Bool) ↦ a.val 0) h; simp at h0⟩⟩,
    finTwoDiagSwapOp, ⊥, idealFst_bot, idealSnd_bot⟩

/-- Disproof of the literal ideal claim for `ker(ρ^I)`: even when both `X` and `Y` are Hilbert
algebras, `quotOpKerSet (idealFst ⊥) _` need not be an ideal of `Y`. -/
theorem lemma_3_11_part3_ker_not_ideal :
    ¬ ∃ V : Ideal (BooleanAsLAlgebra (Fin 2 → Bool)),
      (V : Set (BooleanAsLAlgebra (Fin 2 → Bool))) =
        quotOpKerSet (ρ := finTwoDiagSwapOp)
          (idealFst (⊥ : Ideal (Semidirect finTwoDiagSwapOp)))
          (idealFst_invariant (⊥ : Ideal (Semidirect finTwoDiagSwapOp))) := by
  rintro ⟨V, hV⟩
  have hzV : (0 : BooleanAsLAlgebra (Fin 2 → Bool)) ∈ V := by
    change (0 : BooleanAsLAlgebra (Fin 2 → Bool)) ∈ (V : Set (BooleanAsLAlgebra (Fin 2 → Bool)))
    rw [hV]; exact zero_mem_finTwoDiagSwap_ker
  have haV : (⟨fun i ↦ decide (i = 0)⟩ : BooleanAsLAlgebra (Fin 2 → Bool)) ∈ V :=
    V.mem_of_lMul_mem hzV (lMul_zero_e0.symm ▸ V.one_mem)
  exact e0_not_mem_finTwoDiagSwap_ker (hV ▸ haV)

/-- Disproof of the literal equality `(X ⋊ {1}) · (I ⋊ U) = I ⋊ ker(ρ^I)` as subsets of
`Semidirect ρ` (even when `X` and `Y` are Hilbert algebras). -/
theorem lemma_3_11_part3_product_ne_ker :
    (Ideal.lImp (Ideal.ker (Semidirect.sndHom finTwoDiagSwapOp))
        (⊥ : Ideal (Semidirect finTwoDiagSwapOp)) :
        Set (Semidirect finTwoDiagSwapOp)) ≠
      {p : Semidirect finTwoDiagSwapOp |
        p.fst ∈ idealFst (⊥ : Ideal (Semidirect finTwoDiagSwapOp)) ∧
        p.snd ∈ quotOpKerSet (ρ := finTwoDiagSwapOp)
          (idealFst (⊥ : Ideal (Semidirect finTwoDiagSwapOp)))
          (idealFst_invariant (⊥ : Ideal (Semidirect finTwoDiagSwapOp)))} := by
  intro h
  let L := Ideal.lImp (Ideal.ker (Semidirect.sndHom finTwoDiagSwapOp))
    (⊥ : Ideal (Semidirect finTwoDiagSwapOp))
  have hzL : (⟨1, 0⟩ : Semidirect finTwoDiagSwapOp) ∈ L := by
    change (⟨1, 0⟩ : Semidirect finTwoDiagSwapOp) ∈ (L : Set (Semidirect finTwoDiagSwapOp))
    rw [h]; exact ⟨Ideal.one_mem _, zero_mem_finTwoDiagSwap_ker⟩
  have h1za : lMul (⟨1, 0⟩ : Semidirect finTwoDiagSwapOp) ⟨1, ⟨fun i ↦ decide (i = 0)⟩⟩ = 1 := by
    apply Semidirect.ext
    · simp
    · exact lMul_zero_e0
  have haL : (⟨1, ⟨fun i ↦ decide (i = 0)⟩⟩ : Semidirect finTwoDiagSwapOp) ∈ L :=
    L.mem_of_lMul_mem hzL (h1za.symm ▸ L.one_mem)
  have hsub := (le_idealSnd_lImp_ker_sndHom_iff_subset_quotOpKerSet
    (ρ := finTwoDiagSwapOp) ⊥ (idealSnd L)).1 le_rfl
  exact e0_not_mem_finTwoDiagSwap_ker (hsub ((mem_idealSnd L _).2 haL))

/-- Universal disproof of the literal `ker(ρ^I)` claim in Lemma 3.11(3) over L-algebras. -/
theorem lemma_3_11_part3_not_forall :
    ¬ ∀ (X Y : Type) [LAlgebra X] [LAlgebra Y] (ρ : Operation X Y)
        (I : Ideal X) (U : Ideal Y) (K : Ideal (Semidirect ρ)),
      (K : Set (Semidirect ρ)) = semidirectIdealSet I U →
        ∀ (h1 : ∀ v : Y, ∀ x ∈ I, ρ v x ∈ I),
          (∃ V : Ideal Y, (V : Set Y) = quotOpKerSet (ρ := ρ) I h1) ∧
          ((Ideal.lImp (Ideal.ker (Semidirect.sndHom ρ)) K : Set (Semidirect ρ)) =
            {p : Semidirect ρ | p.fst ∈ I ∧ p.snd ∈ quotOpKerSet (ρ := ρ) I h1}) := by
  intro h
  have hbot := h (BooleanAsLAlgebra (Fin 2 → Bool)) (BooleanAsLAlgebra (Fin 2 → Bool))
    finTwoDiagSwapOp (idealFst ⊥) (idealSnd ⊥) ⊥ (coe_ideal_eq_semidirect ⊥)
    (idealFst_invariant (⊥ : Ideal (Semidirect finTwoDiagSwapOp)))
  exact lemma_3_11_part3_ker_not_ideal hbot.1

end Lemma311Counterexample

end Example310AndLemma311

end Papers.arxiv_2512_08579
