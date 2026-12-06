module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu,
   "Implicative-ortholattices as orthogonality spaces", arXiv:2503.01848 (v1),
   https://arxiv.org/abs/2503.01848. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Logic.QuantumAlgebra.ImplicativeOrtholattice
public import PaperLib.Order.Lattice.Orthoposet.OrthogonalitySpace
import Papers.arxiv_2503_01848.Preliminaries

/-!
# Implicative Ortholattices as Orthogonality Spaces

This module formalizes Section 3 of Lavinia Corina Ciungu,
*Implicative-ortholattices as orthogonality spaces* (`arXiv:2503.01848v1`), introducing the
implicative orthogonality relation $x \perp y \iff x^* = x \to y$ on an implicative ortholattice,
its basic properties, characterizations of implicative orthomodular lattices via orthogonality,
the associated orthogonality space $(X', \perp)$ on nonzero elements $X' = X \setminus \{0\}$,
and the implicative ortholattice structure on the orthoclosed subsets
$\mathcal{CL}(X', \perp)$. All proofs use only standard Lean axioms.

## Source correspondence

Corresponds to Section 3 of `Implicative-ortholattices_as_orthogonality_spaces.tex`:

- Definition 3.2 (`Implicative-ortholattices_as_orthogonality_spaces.tex:755`): `iolOrtho`,
  `iolOrtho_def`, `iolOrtho_iff`, `instDecidableIolOrtho`.
- Lemma 3.3 (`Implicative-ortholattices_as_orthogonality_spaces.tex:762`): `iolOrtho_comm`,
  `iolOrtho_symm`, `iolOrtho_self_iff`, `iolOrtho_zero`, `iolOrtho_one_iff`,
  `iolOrtho_bCompl_of_leL`, `iolOrtho_bCompl_imp`, `iolOrtho_iff_leL_bCompl`.
- Lemma 3.4 (`Implicative-ortholattices_as_orthogonality_spaces.tex:773`):
  `iolOrtho_imp_bCompl_bCompl`, `not_ooml30_part3_literal_bool`, `not_ooml30_part2_benzeneO6`,
  `not_ooml30_part3_repaired_benzeneO6`, `not_ooml30_part4_benzeneO6`,
  `ioml_imp_imp_bCompl_left`, `ioml_imp_imp_bCompl_right`, `ioml_imp_bCompl_bCompl_imp`.
- Proposition 3.5 (`Implicative-ortholattices_as_orthogonality_spaces.tex:789`):
  `ioml_iolOrtho_iff_cap_eq_zero`.
- Proposition 3.6 (`Implicative-ortholattices_as_orthogonality_spaces.tex:803`):
  `ioml_iff_iolOrtho_imp_cap_bCompl`.
- Associated orthogonality space `(X', ⊥)` (`:814`): `Nonzero`, `instOrthogonalitySpaceNonzero`,
  `ortho_nonzero_iff`.
- Remarks 3.7 (`Implicative-ortholattices_as_orthogonality_spaces.tex:823`) and Proposition 3.9
  (`:843`): `nonzero_subset_perpSet_perpSet`, `nonzero_perpSet_perpSet_perpSet`,
  `nonzero_isOrthoclosed_perpSet`, `nonzero_isOrthoclosed_inter`,
  `nonzero_isOrthoclosed_sup`, `orthoclosedImplicativeOrtholattice`,
  `orthoclosedCompleteImplicativeOrtholattice`, `orthoclosedIOL_imp_coe`,
  `orthoclosedIOL_bCompl_coe`, `orthoclosedIOL_zero_coe`, `orthoclosedIOL_one_coe`,
  `orthoclosedIOL_odot_coe`, `orthoclosedIOL_oplus_coe`, `orthoclosedIOL_leL_iff`.

## Formalization Notes

In `arXiv:2503.01848v1`, Lemma 3.4 (`Implicative-ortholattices_as_orthogonality_spaces.tex:773`)
states parts (1)–(4) for an arbitrary implicative ortholattice, with part (3) written literally as
$(x^* \to y) \to x = x^*$. The literal part (3) already fails on `Bool` for $x = 0, y = 1$ (see
`not_ooml30_part3_literal_bool`), and part (2), the intended part (3)
$(x^* \to y) \to y = x^*$, and part (4) all fail in the six-element benzene implicative
ortholattice `BenzeneO6` for $x = a, y = b$ (see `not_ooml30_part2_benzeneO6`,
`not_ooml30_part3_repaired_benzeneO6`, `not_ooml30_part4_benzeneO6`). Part (1) holds in every
implicative ortholattice (`iolOrtho_imp_bCompl_bCompl`), while parts (2), repaired (3), and (4)
hold in every implicative orthomodular lattice (`ioml_imp_imp_bCompl_left`,
`ioml_imp_imp_bCompl_right`, `ioml_imp_bCompl_bCompl_imp`).
-/

public section

namespace Papers.arxiv_2503_01848

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumAlgebra
open PaperLib.Orthoposet PaperLib.Orthoposet.OrthogonalitySpace

/-! ### Orthogonality relation on an implicative ortholattice -/

section OrthogonalityRelation

variable {X : Type*} [ImplicativeOrtholattice X]

/-- The binary orthogonality relation on an implicative ortholattice:
$x \perp y \iff x^* = x \to y$. -/
def iolOrtho (x y : X) : Prop :=
  bCompl x = imp x y

/-- Unfolded definition of `iolOrtho`. -/
lemma iolOrtho_def (x y : X) : iolOrtho x y = (bCompl x = imp x y) := by
  rfl

/-- Characterization of `iolOrtho`. -/
@[simp, grind =]
lemma iolOrtho_iff {x y : X} : iolOrtho x y ↔ bCompl x = imp x y :=
  Iff.rfl

/-- Decidability of `iolOrtho` when equality on `X` is decidable. -/
instance instDecidableIolOrtho [DecidableEq X] (x y : X) : Decidable (iolOrtho x y) :=
  inferInstanceAs (Decidable (bCompl x = imp x y))

/-- Symmetry of `iolOrtho` as an equivalence: $x \perp y \iff y \perp x$. -/
theorem iolOrtho_comm {x y : X} : iolOrtho x y ↔ iolOrtho y x :=
  iol_bCompl_eq_imp_iff

/-- Symmetry of `iolOrtho`: $x \perp y \implies y \perp x$. -/
theorem iolOrtho_symm {x y : X} (h : iolOrtho x y) : iolOrtho y x :=
  iolOrtho_comm.mp h

/-- Self-orthogonality characterizes $0$: $x \perp x \iff x = 0$. -/
theorem iolOrtho_self_iff {x : X} : iolOrtho x x ↔ x = 0 := by
  rw [iolOrtho_iff, BEAlgebra.imp_self]
  constructor
  · intro h
    have h' := congrArg bCompl h
    rwa [bCompl_bCompl, bCompl_one] at h'
  · rintro rfl
    exact bCompl_zero

/-- Zero is orthogonal to every element: $0 \perp x$. -/
theorem iolOrtho_zero (x : X) : iolOrtho (0 : X) x := by
  rw [iolOrtho_iff, bCompl_zero, zero_imp]

/-- Every element is orthogonal to zero: $x \perp 0$. -/
theorem iolOrtho_zero_right (x : X) : iolOrtho x (0 : X) :=
  iolOrtho_symm (iolOrtho_zero x)

/-- Orthogonality to $1$ characterizes $0$: $1 \perp x \iff x = 0$. -/
theorem iolOrtho_one_iff {x : X} : iolOrtho (1 : X) x ↔ x = 0 := by
  rw [iolOrtho_iff, bCompl_one, one_imp, eq_comm]

/-- Order-induced orthogonality: $x \le_L y \implies x \perp y^*$. -/
theorem iolOrtho_bCompl_of_leL {x y : X} (h : leL x y) : iolOrtho x (bCompl y) :=
  leL_iff_bCompl.mp h

/-- Every element is orthogonal to $(y \to x)^*$: $x \perp (y \to x)^*$. -/
theorem iolOrtho_bCompl_imp (x y : X) : iolOrtho x (bCompl (imp y x)) :=
  iolOrtho_bCompl_of_leL (iol_leL_imp x y).1

/-- Characterization of orthogonality via $\le_L$: $x \perp y \iff x \le_L y^*$. -/
theorem iolOrtho_iff_leL_bCompl {x y : X} : iolOrtho x y ↔ leL x (bCompl y) := by
  rw [iolOrtho_iff, leL_iff_bCompl, bCompl_bCompl]

/-- Complemented implication identities for orthogonal elements in an implicative ortholattice:
if $x \perp y$, then $x^* \to y^* = y^*$ and $y^* \to x^* = x^*$. -/
theorem iolOrtho_imp_bCompl_bCompl {x y : X} (h : iolOrtho x y) :
    imp (bCompl x) (bCompl y) = bCompl y ∧ imp (bCompl y) (bCompl x) = bCompl x := by
  have hy : bCompl y = imp y x := iolOrtho_iff.mp (iolOrtho_symm h)
  have hx : bCompl x = imp x y := iolOrtho_iff.mp h
  exact ⟨by rw [bCompl_imp_bCompl, ← hy], by rw [bCompl_imp_bCompl, ← hx]⟩

end OrthogonalityRelation

/-! ### Orthogonality identities in i-OMLs and discrepancy witnesses -/

section OrthogonalityIOML

/-- Counterexample on `Bool` refuting the literal identity $(x^* \to y) \to x = x^*$ for
orthogonal elements $x \perp y$. -/
theorem not_ooml30_part3_literal_bool :
    ∃ x y : Bool, iolOrtho x y ∧ imp (imp (bCompl x) y) x ≠ bCompl x :=
  ⟨false, true, by simp, by simp⟩

private lemma iolOrtho_benzeneO6_a_b :
    @iolOrtho BenzeneO6
      (QuantumAlgebra.Ortholattice.toImplicativeOrtholattice inferInstance)
      BenzeneO6.a BenzeneO6.b := by
  rw [@iolOrtho_iff BenzeneO6
      (QuantumAlgebra.Ortholattice.toImplicativeOrtholattice inferInstance),
    QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_bCompl,
    QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_imp_eq_compl_sup]
  decide

/-- Counterexample on `BenzeneO6` showing that $(x^* \to y) \to x = y^*$ for $x \perp y$ fails
in general implicative ortholattices. -/
theorem not_ooml30_part2_benzeneO6 :
    let _ : ImplicativeOrtholattice BenzeneO6 :=
      QuantumAlgebra.Ortholattice.toImplicativeOrtholattice inferInstance
    ∃ x y : BenzeneO6, iolOrtho x y ∧ imp (imp (bCompl x) y) x ≠ bCompl y := by
  dsimp only
  refine ⟨BenzeneO6.a, BenzeneO6.b, iolOrtho_benzeneO6_a_b, ?_⟩
  rw [QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_bCompl,
    QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_bCompl,
    QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_imp_eq_compl_sup,
    QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_imp_eq_compl_sup]
  decide

/-- Counterexample on `BenzeneO6` showing that the repaired identity $(x^* \to y) \to y = x^*$
for $x \perp y$ fails in general implicative ortholattices. -/
theorem not_ooml30_part3_repaired_benzeneO6 :
    let _ : ImplicativeOrtholattice BenzeneO6 :=
      QuantumAlgebra.Ortholattice.toImplicativeOrtholattice inferInstance
    ∃ x y : BenzeneO6, iolOrtho x y ∧ imp (imp (bCompl x) y) y ≠ bCompl x := by
  dsimp only
  refine ⟨BenzeneO6.a, BenzeneO6.b, iolOrtho_benzeneO6_a_b, ?_⟩
  rw [QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_bCompl,
    QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_imp_eq_compl_sup,
    QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_imp_eq_compl_sup]
  decide

/-- Counterexample on `BenzeneO6` showing that $x^* \to (x^* \to y)^* = y^*$ for $x \perp y$
fails in general implicative ortholattices. -/
theorem not_ooml30_part4_benzeneO6 :
    let _ : ImplicativeOrtholattice BenzeneO6 :=
      QuantumAlgebra.Ortholattice.toImplicativeOrtholattice inferInstance
    ∃ x y : BenzeneO6, iolOrtho x y ∧ imp (bCompl x) (bCompl (imp (bCompl x) y)) ≠ bCompl y := by
  dsimp only
  refine ⟨BenzeneO6.a, BenzeneO6.b, iolOrtho_benzeneO6_a_b, ?_⟩
  rw [QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_bCompl,
    QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_bCompl,
    QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_bCompl,
    QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_imp_eq_compl_sup,
    QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_imp_eq_compl_sup]
  decide

section IOML

variable {X : Type*} [ImplicativeOrthomodularLattice X]

/-- In an implicative orthomodular lattice, $x \perp y$ implies $(x^* \to y) \to x = y^*$. -/
theorem ioml_imp_imp_bCompl_left {x y : X} (h : iolOrtho x y) :
    imp (imp (bCompl x) y) x = bCompl y := by
  have hy : bCompl y = imp y x := iolOrtho_iff.mp (iolOrtho_symm h)
  calc imp (imp (bCompl x) y) x
      = imp (imp (bCompl y) x) x := by rw [bCompl_imp_comm]
    _ = imp (imp (imp y x) x) x := by rw [hy]
    _ = imp (cup y x) x := by rw [← cup_def y x]
    _ = imp y x := ioml_imp_cup_right y x
    _ = bCompl y := hy.symm

/-- In an implicative orthomodular lattice, $x \perp y$ implies $(x^* \to y) \to y = x^*$. -/
theorem ioml_imp_imp_bCompl_right {x y : X} (h : iolOrtho x y) :
    imp (imp (bCompl x) y) y = bCompl x := by
  have hx : bCompl x = imp x y := iolOrtho_iff.mp h
  calc imp (imp (bCompl x) y) y
      = imp (imp (imp x y) y) y := by rw [hx]
    _ = imp (cup x y) y := by rw [← cup_def x y]
    _ = imp x y := ioml_imp_cup_right x y
    _ = bCompl x := hx.symm

/-- In an implicative orthomodular lattice, $x \perp y$ implies
$x^* \to (x^* \to y)^* = y^*$. -/
theorem ioml_imp_bCompl_bCompl_imp {x y : X} (h : iolOrtho x y) :
    imp (bCompl x) (bCompl (imp (bCompl x) y)) = bCompl y := by
  calc imp (bCompl x) (bCompl (imp (bCompl x) y))
      = imp (imp (bCompl x) y) x := bCompl_imp_bCompl x (imp (bCompl x) y)
    _ = bCompl y := ioml_imp_imp_bCompl_left h

/-- In an implicative orthomodular lattice, $x \perp y \iff x \Cap y = 0$. -/
theorem ioml_iolOrtho_iff_cap_eq_zero {x y : X} : iolOrtho x y ↔ cap x y = 0 := by
  rw [iolOrtho_iff_leL_bCompl, ioml_leL_iff_cap_bCompl_eq_zero, bCompl_bCompl]

end IOML

/-- Characterization of implicative orthomodular lattices via orthogonality: an implicative
ortholattice is orthomodular if and only if $x \perp y \implies x \Cap y^* = x$ for all
$x, y$. -/
theorem ioml_iff_iolOrtho_imp_cap_bCompl {X : Type*} [ImplicativeOrtholattice X] :
    (∀ x y : X, cap x (imp y x) = x) ↔ (∀ x y : X, iolOrtho x y → cap x (bCompl y) = x) := by
  constructor
  · intro hiom x y hxy
    let _ : ImplicativeOrthomodularLattice X := ⟨hiom⟩
    have h0 : cap x (bCompl (bCompl y)) = 0 := by
      rw [bCompl_bCompl]
      exact ioml_iolOrtho_iff_cap_eq_zero.mp hxy
    exact ioml_cap_eq_self_of_cap_bCompl_eq_zero h0
  · intro h x y
    have hxy : iolOrtho x (bCompl (imp y x)) := iolOrtho_bCompl_imp x y
    have hcap := h x (bCompl (imp y x)) hxy
    rwa [bCompl_bCompl] at hcap

end OrthogonalityIOML

/-! ### Associated orthogonality space `(X', ⊥)` and its orthoclosed sets -/

section AssociatedOrthogonalitySpace

/-- The nonzero elements $X' = X \setminus \{0\}$ of a type with zero. -/
@[ext]
structure Nonzero (X : Type*) [Zero X] where
  /-- The underlying element of `X`. -/
  val : X
  /-- Proof that the underlying element is nonzero. -/
  ne_zero : val ≠ 0

namespace Nonzero

/-- The projection `Nonzero.val` is injective. -/
lemma val_injective {X : Type*} [Zero X] : Function.Injective (Nonzero.val (X := X)) :=
  fun _ _ h ↦ Nonzero.ext h

/-- Decidable equality on `Nonzero X` when equality on `X` is decidable. -/
instance instDecidableEq {X : Type*} [Zero X] [DecidableEq X] : DecidableEq (Nonzero X) :=
  fun u v ↦ decidable_of_iff (u.val = v.val) ⟨Nonzero.ext, congrArg Nonzero.val⟩

end Nonzero

/-- The associated orthogonality space $(X', \perp)$ of an implicative ortholattice `X`, where
$X' = X \setminus \{0\}$ and $u \perp v \iff u^* = u \to v$. -/
instance instOrthogonalitySpaceNonzero {X : Type*} [ImplicativeOrtholattice X] :
    OrthogonalitySpace (Nonzero X) where
  ortho u v := iolOrtho u.val v.val
  ortho_symm h := iolOrtho_symm h
  ortho_irrefl u h := u.ne_zero (iolOrtho_self_iff.mp h)

/-- Orthogonality in `Nonzero X` is `iolOrtho` on underlying values. -/
@[simp, grind =]
lemma ortho_nonzero_iff {X : Type*} [ImplicativeOrtholattice X] {u v : Nonzero X} :
    ortho u v ↔ iolOrtho u.val v.val :=
  Iff.rfl

section OrthoclosedStructure

variable {X : Type*} [ImplicativeOrtholattice X]

/-- Every subset of $X'$ is contained in its double orthogonal complement. -/
theorem nonzero_subset_perpSet_perpSet (A : Set (Nonzero X)) :
    A ⊆ perpSet (perpSet A) :=
  subset_perpSet_perpSet A

/-- The triple orthogonal complement of any subset of $X'$ equals its orthogonal complement. -/
theorem nonzero_perpSet_perpSet_perpSet (A : Set (Nonzero X)) :
    perpSet (perpSet (perpSet A)) = perpSet A :=
  perpSet_perpSet_perpSet A

/-- The orthogonal complement of an orthoclosed subset of $X'$ is orthoclosed. -/
theorem nonzero_isOrthoclosed_perpSet (A : Orthoclosed (Nonzero X)) :
    IsOrthoclosed (perpSet (A : Set (Nonzero X))) :=
  isOrthoclosed_perpSet (A : Set (Nonzero X))

/-- The intersection of two orthoclosed subsets of $X'$ is orthoclosed. -/
theorem nonzero_isOrthoclosed_inter (A B : Orthoclosed (Nonzero X)) :
    IsOrthoclosed ((A : Set (Nonzero X)) ∩ B) :=
  isOrthoclosed_inter A.isOrthoclosed B.isOrthoclosed

/-- The join $(A^\perp \cap B^\perp)^\perp$ of two orthoclosed subsets of $X'$ is orthoclosed. -/
theorem nonzero_isOrthoclosed_sup (A B : Orthoclosed (Nonzero X)) :
    IsOrthoclosed (perpSet (perpSet (A : Set (Nonzero X)) ∩ perpSet (B : Set (Nonzero X)))) :=
  isOrthoclosed_perpSet _

variable (X) in
/-- The implicative ortholattice structure on $\mathcal{CL}(X', \perp)$ induced by the complete
ortholattice of orthoclosed subsets of the associated orthogonality space $(X', \perp)$.
Defined as a `def` rather than a global instance to avoid an `LE` diamond with
`Orthoclosed.instCompleteOrtholattice`. -/
@[instance_reducible]
def orthoclosedImplicativeOrtholattice :
    ImplicativeOrtholattice (Orthoclosed (Nonzero X)) :=
  QuantumAlgebra.Ortholattice.toImplicativeOrtholattice inferInstance

variable (X) in
/-- The complete implicative ortholattice structure on $\mathcal{CL}(X', \perp)$ induced by the
complete ortholattice of orthoclosed subsets of $(X', \perp)$. -/
@[instance_reducible]
def orthoclosedCompleteImplicativeOrtholattice :
    CompleteImplicativeOrtholattice (Orthoclosed (Nonzero X)) :=
  QuantumAlgebra.CompleteOrtholattice.toCompleteImplicativeOrtholattice inferInstance

/-- Implication in $(\mathcal{CL}(X', \perp), \to, ^*, X')$ is
$A \to B = (A \cap B^\perp)^\perp$. -/
theorem orthoclosedIOL_imp_coe (A B : Orthoclosed (Nonzero X)) :
    ((@imp _ (orthoclosedImplicativeOrtholattice X).toBEAlgebra A B :
      Orthoclosed (Nonzero X)) : Set (Nonzero X)) =
      perpSet ((A : Set (Nonzero X)) ∩ perpSet (B : Set (Nonzero X))) := by
  rw [orthoclosedImplicativeOrtholattice,
    QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_imp]
  rfl

/-- Complementation in $(\mathcal{CL}(X', \perp), \to, ^*, X')$ is $A^* = A^\perp$. -/
theorem orthoclosedIOL_bCompl_coe (A : Orthoclosed (Nonzero X)) :
    ((@bCompl _ (orthoclosedImplicativeOrtholattice X).toBoundedBEAlgebra A :
      Orthoclosed (Nonzero X)) : Set (Nonzero X)) =
      perpSet (A : Set (Nonzero X)) := by
  rw [orthoclosedImplicativeOrtholattice,
    QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_bCompl, Orthoclosed.coe_compl]

/-- Bottom element of $(\mathcal{CL}(X', \perp), \to, ^*, X')$ is $\emptyset$. -/
theorem orthoclosedIOL_zero_coe :
    ((@Zero.zero _ (orthoclosedImplicativeOrtholattice X).toZero :
      Orthoclosed (Nonzero X)) : Set (Nonzero X)) = ∅ := by
  rw [orthoclosedImplicativeOrtholattice,
    QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_zero, Orthoclosed.coe_bot]

/-- Top element of $(\mathcal{CL}(X', \perp), \to, ^*, X')$ is $X'$. -/
theorem orthoclosedIOL_one_coe :
    ((@One.one _ (orthoclosedImplicativeOrtholattice X).toOne :
      Orthoclosed (Nonzero X)) : Set (Nonzero X)) = Set.univ := by
  rw [orthoclosedImplicativeOrtholattice,
    QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_one, Orthoclosed.coe_top]

/-- Product $\odot$ in $(\mathcal{CL}(X', \perp), \to, ^*, X')$ is set intersection $A \cap B$. -/
theorem orthoclosedIOL_odot_coe (A B : Orthoclosed (Nonzero X)) :
    ((@odot _ (orthoclosedImplicativeOrtholattice X).toInvolutiveBEAlgebra A B :
      Orthoclosed (Nonzero X)) : Set (Nonzero X)) =
      (A : Set (Nonzero X)) ∩ B := by
  rw [orthoclosedImplicativeOrtholattice,
    QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_odot, Orthoclosed.coe_inf]

/-- Disjunction $\oplus$ in $(\mathcal{CL}(X', \perp), \to, ^*, X')$ is
$(A^\perp \cap B^\perp)^\perp$. -/
theorem orthoclosedIOL_oplus_coe (A B : Orthoclosed (Nonzero X)) :
    ((@oplus _ (orthoclosedImplicativeOrtholattice X).toInvolutiveBEAlgebra A B :
      Orthoclosed (Nonzero X)) : Set (Nonzero X)) =
      perpSet (perpSet (A : Set (Nonzero X)) ∩ perpSet (B : Set (Nonzero X))) := by
  rw [orthoclosedImplicativeOrtholattice,
    QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_oplus, Orthoclosed.coe_sup]

/-- Lattice order $\le_L$ in $(\mathcal{CL}(X', \perp), \to, ^*, X')$ coincides with set
inclusion $A \subseteq B$. -/
theorem orthoclosedIOL_leL_iff (A B : Orthoclosed (Nonzero X)) :
    @leL _ (orthoclosedImplicativeOrtholattice X).toInvolutiveBEAlgebra A B ↔
      (A : Set (Nonzero X)) ⊆ B := by
  rw [orthoclosedImplicativeOrtholattice,
    QuantumAlgebra.Ortholattice.toImplicativeOrtholattice_leL, Orthoclosed.coe_le_iff]

/-- Justification of the lattice order on $\mathcal{CL}(X', \perp)$:
$A \subseteq B \iff A = (A \to B^*)^*$. -/
theorem orthoclosedIOL_subset_iff_eq_bCompl_imp_bCompl (A B : Orthoclosed (Nonzero X)) :
    (A : Set (Nonzero X)) ⊆ B ↔
      A = @bCompl _ (orthoclosedImplicativeOrtholattice X).toBoundedBEAlgebra
        (@imp _ (orthoclosedImplicativeOrtholattice X).toBEAlgebra A
          (@bCompl _ (orthoclosedImplicativeOrtholattice X).toBoundedBEAlgebra B)) := by
  rw [← orthoclosedIOL_leL_iff A B]
  exact @leL_iff _ (orthoclosedImplicativeOrtholattice X).toInvolutiveBEAlgebra A B

end OrthoclosedStructure

end AssociatedOrthogonalitySpace

attribute [nolint defsWithUnderscore]
  iolOrtho instDecidableIolOrtho Nonzero.val Nonzero.instDecidableEq
  instOrthogonalitySpaceNonzero orthoclosedImplicativeOrtholattice
  orthoclosedCompleteImplicativeOrtholattice

end Papers.arxiv_2503_01848

end
