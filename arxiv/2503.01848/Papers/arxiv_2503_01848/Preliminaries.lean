module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Corina Ciungu,
   "Implicative-ortholattices as orthogonality spaces", arXiv:2503.01848 (v5),
   https://arxiv.org/abs/2503.01848. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Logic.QuantumAlgebra.ImplicativeOrtholattice
public import Mathlib.Data.List.TFAE
import Mathlib.Tactic.TFAE

/-!
# Preliminaries on Implicative Ortholattices and Implicative Orthomodular Lattices

This module formalizes Section 2 of Lavinia Corina Ciungu,
*Implicative-ortholattices as orthogonality spaces* (`arXiv:2503.01848v5`), covering basic
identities of BE algebras and involutive BE algebras, axioms and order properties of implicative
ortholattices, characterizations and arithmetic of implicative orthomodular lattices, and
distributivity characterizations of implicative Boolean algebras. All proofs use only standard
Lean axioms.

## Source correspondence

Corresponds to Section 2 of `Implicative-ortholattices_as_orthogonality_spaces.tex`:

- Lemma 2.1 (`Implicative-ortholattices_as_orthogonality_spaces.tex:206`): `be_imp_imp_self`,
  `be_le_cup`, `be_imp_bCompl_comm`, `be_le_bCompl_bCompl`, `be_bCompl_imp_comm`,
  `be_bCompl_imp_bCompl`, `be_bCompl_imp_imp`, `be_imp_imp_eq_bCompl_imp_bCompl_imp`,
  `be_bCompl_imp_self_eq`.
- Proposition 2.2 (`Implicative-ortholattices_as_orthogonality_spaces.tex:232`):
  `invBE_leQ_imp_cap_and_cup`, `invBE_leQ_refl`, `invBE_leQ_antisymm`,
  `invBE_cup_eq_bCompl_cap_bCompl`, `invBE_le_of_leQ`, `invBE_eq_of_leQ_of_imp_eq`,
  `invBE_le_of_leL`, `invBE_leL_antisymm`, `invBE_leL_trans`, `invBE_leL_odot_of_leL`,
  `invBE_imp_odot_imp_bCompl_comm`.
- Lemma 2.8 (`Implicative-ortholattices_as_orthogonality_spaces.tex:305`): `iG_iff_dual`,
  `iG_iff_odot_self`, `iol_bCompl_imp_self`, `iol_imp_bCompl_self`, `iol_odot_self`,
  `iol_imp_imp_imp_self`, `iol_imp_imp_eq_imp`.
- Remarks 2.9 (`Implicative-ortholattices_as_orthogonality_spaces.tex:313`): `leL_refl_iff_iG`,
  `iol_leL_isPartialOrder`.
- Lemma 2.10 (`Implicative-ortholattices_as_orthogonality_spaces.tex:319`): `implicative_tfae`.
- Lemma 2.11 (`Implicative-ortholattices_as_orthogonality_spaces.tex:326`): `iol_leL_iff_bCompl`,
  `iol_leL_of_leQ`, `iol_leL_imp`, `iol_odot_leL`, `iol_bCompl_eq_imp_iff`,
  `iol_cap_bCompl_eq_zero_of_cap_eq`, `iol_cap_bCompl_eq_zero_of_leL`, `iol_imp_leL_of_leL`,
  `iol_cup_cap_leL_of_leL`, `iol_oplus_leL`, `iol_imp_imp_bCompl_leL`, `iol_oplus_leL_oplus`.
- Lemma 2.12 (`Implicative-ortholattices_as_orthogonality_spaces.tex:377`): `iom_tfae`.
- Theorem 2.16 (`Implicative-ortholattices_as_orthogonality_spaces.tex:419`): `ioml_tfae_order`.
- Corollary 2.17 (`Implicative-ortholattices_as_orthogonality_spaces.tex:426`): `ioml_leQ_iff_leL`.
- Proposition 2.18 (`Implicative-ortholattices_as_orthogonality_spaces.tex:433`):
  `ioml_imp_cap_right`, `ioml_imp_cup_bCompl_imp`, `ioml_cap_cap_imp`, `ioml_imp_imp_cap`,
  `not_ioml50_part5_literal_bool`, `ioml_eq_of_leL_of_le`, `ioml_cap_leL_and_leL_cup`,
  `ioml_imp_cap_comm_eq_one`, `ioml_imp_cup_comm_eq_one`, `ioml_imp_cup_right`,
  `ioml_cap_cap_right`.
- Proposition 2.19 (`Implicative-ortholattices_as_orthogonality_spaces.tex:447`): `ioml_leL_cap`,
  `ioml_cap_cap_of_leL_right`, `ioml_eq_of_le_of_leL`, `ioml_cup_leL`, `ioml_imp_cap_left`,
  `ioml_cap_eq_self_of_cap_bCompl_eq_zero`.
- Theorem 2.20 (`Implicative-ortholattices_as_orthogonality_spaces.tex:495`): `ioml_tfae`.
- Remarks 2.21 (`Implicative-ortholattices_as_orthogonality_spaces.tex:543`):
  `ioml_leQ_iff_cap_bCompl_eq_zero`, `ioml_leL_iff_cap_bCompl_eq_zero`.
- Definition 2.24 (`Implicative-ortholattices_as_orthogonality_spaces.tex:662`), Proposition 2.25
  (`:677`), Definition 2.26 (`:689`), Theorem 2.28 (`:718`): `SatisfiesIdis1`, `SatisfiesIdis2`,
  `SatisfiesIdiv`, `SatisfiesAt`, `satisfiesIdiv_iff_satisfiesAt`,
  `satisfiesIdis1_iff_odot_oplus_distrib`, `satisfiesIdis2_iff_oplus_odot_distrib`,
  `ioml_distributive_iff_satisfiesIdiv`, `implicativeBoolean_tfae`.

## Formalization Notes

In `arXiv:2503.01848v5`, Proposition 2.18(5)
(`Implicative-ortholattices_as_orthogonality_spaces.tex:439`) states that $x \le_L y$ and
$x \le y$ imply $x = y$, which is false on `Bool` for $x = 0, y = 1$ (see
`not_ioml50_part5_literal_bool`). The intended hypothesis is $y \le_L x$ and $x \le y$, proved in
`ioml_eq_of_leL_of_le` and `ioml_eq_of_le_of_leL`.
-/

public section

namespace Papers.arxiv_2503_01848

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumAlgebra

/-! ### Basic identities of BE algebras and involutive BE algebras -/

section BEIdentities

/-- Implication self-absorption in a BE algebra: $x \to (y \to x) = 1$. -/
theorem be_imp_imp_self {X : Type*} [BEAlgebra X] (x y : X) :
    imp x (imp y x) = 1 :=
  BEAlgebra.imp_imp_self x y

/-- Lower bound for the derived join in a BE algebra: $x \le (x \to y) \to y$. -/
theorem be_le_cup {X : Type*} [BEAlgebra X] (x y : X) :
    x ≤ imp (imp x y) y := by
  rw [← cup_def]
  exact BEAlgebra.le_cup x y

/-- Symmetry of implication into complements in a bounded BE algebra:
$x \to y^* = y \to x^*$. -/
theorem be_imp_bCompl_comm {X : Type*} [BoundedBEAlgebra X] (x y : X) :
    imp x (bCompl y) = imp y (bCompl x) :=
  BoundedBEAlgebra.imp_bCompl_comm x y

/-- Double-complementation bound in a bounded BE algebra: $x \le x^{**}$. -/
theorem be_le_bCompl_bCompl {X : Type*} [BoundedBEAlgebra X] (x : X) :
    x ≤ bCompl (bCompl x) :=
  BoundedBEAlgebra.le_bCompl_bCompl x

/-- Symmetry of implication from complements in an involutive BE algebra:
$x^* \to y = y^* \to x$. -/
theorem be_bCompl_imp_comm {X : Type*} [InvolutiveBEAlgebra X] (x y : X) :
    imp (bCompl x) y = imp (bCompl y) x :=
  InvolutiveBEAlgebra.bCompl_imp_comm x y

/-- Contraposition in an involutive BE algebra: $x^* \to y^* = y \to x$. -/
theorem be_bCompl_imp_bCompl {X : Type*} [InvolutiveBEAlgebra X] (x y : X) :
    imp (bCompl x) (bCompl y) = imp y x :=
  InvolutiveBEAlgebra.bCompl_imp_bCompl x y

/-- Exportation of complemented implication in an involutive BE algebra:
$(x \to y)^* \to z = x \to (y^* \to z)$. -/
theorem be_bCompl_imp_imp {X : Type*} [InvolutiveBEAlgebra X] (x y z : X) :
    imp (bCompl (imp x y)) z = imp x (imp (bCompl y) z) :=
  InvolutiveBEAlgebra.bCompl_imp_imp x y z

/-- Importation of nested implication in an involutive BE algebra:
$x \to (y \to z) = (x \to y^*)^* \to z$. -/
theorem be_imp_imp_eq_bCompl_imp_bCompl_imp {X : Type*} [InvolutiveBEAlgebra X] (x y z : X) :
    imp x (imp y z) = imp (bCompl (imp x (bCompl y))) z :=
  InvolutiveBEAlgebra.imp_imp_eq_bCompl_imp_bCompl_imp x y z

/-- Diagonal identity in an involutive BE algebra:
$(x^* \to y)^* \to (x^* \to y) = (x^* \to x)^* \to (y^* \to y)$. -/
theorem be_bCompl_imp_self_eq {X : Type*} [InvolutiveBEAlgebra X] (x y : X) :
    imp (bCompl (imp (bCompl x) y)) (imp (bCompl x) y) =
      imp (bCompl (imp (bCompl x) x)) (imp (bCompl y) y) :=
  InvolutiveBEAlgebra.bCompl_imp_self_eq x y

end BEIdentities

/-! ### Properties of `leQ` and `leL` in involutive BE algebras -/

section InvolutiveBEProperties

variable {X : Type*} [InvolutiveBEAlgebra X]

/-- In an involutive BE algebra, $x \le_Q y$ implies $x = y \Cap x$ and $y = x \Cup y$. -/
theorem invBE_leQ_imp_cap_and_cup {x y : X} (h : leQ x y) :
    x = cap y x ∧ y = cup x y :=
  leQ_imp_cap_comm_and_cup h

/-- The relation $\le_Q$ is reflexive in an involutive BE algebra. -/
theorem invBE_leQ_refl (x : X) : leQ x x :=
  leQ_refl x

/-- The relation $\le_Q$ is antisymmetric in an involutive BE algebra. -/
theorem invBE_leQ_antisymm {x y : X} (hxy : leQ x y) (hyx : leQ y x) : x = y :=
  leQ_antisymm hxy hyx

/-- De Morgan expression of $\Cup$ via $\Cap$: $x \Cup y = (x^* \Cap y^*)^*$. -/
theorem invBE_cup_eq_bCompl_cap_bCompl (x y : X) :
    cup x y = bCompl (cap (bCompl x) (bCompl y)) :=
  cup_eq_bCompl_cap_bCompl x y

/-- The relation $\le_Q$ implies the BE preorder $\le$. -/
theorem invBE_le_of_leQ {x y : X} (h : leQ x y) : x ≤ y :=
  le_of_leQ h

/-- Cancellation law for $\le_Q$: if $x, y \le_Q z$ and $z \to x = z \to y$, then $x = y$. -/
theorem invBE_eq_of_leQ_of_imp_eq {x y z : X} (hx : leQ x z) (hy : leQ y z)
    (himp : imp z x = imp z y) : x = y :=
  eq_of_leQ_of_imp_eq hx hy himp

/-- The relation $\le_L$ implies the BE preorder $\le$. -/
theorem invBE_le_of_leL {x y : X} (h : leL x y) : x ≤ y :=
  le_of_leL h

/-- The relation $\le_L$ is antisymmetric in an involutive BE algebra. -/
theorem invBE_leL_antisymm {x y : X} (hxy : leL x y) (hyx : leL y x) : x = y :=
  leL_antisymm hxy hyx

/-- The relation $\le_L$ is transitive in an involutive BE algebra. -/
theorem invBE_leL_trans {x y z : X} (hxy : leL x y) (hyz : leL y z) : leL x z :=
  leL_trans hxy hyz

/-- Lower-bound closure of $\le_L$ under $(x \to y^*)^*$. -/
theorem invBE_leL_odot_of_leL {x y z : X} (hzx : leL z x) (hzy : leL z y) :
    leL z (bCompl (imp x (bCompl y))) := by
  rw [← odot_def]
  exact leL_odot_of_leL hzx hzy

/-- Symmetry identity $(x \to y^*)^* \to (z \to u^*) = (x \to z^*)^* \to (y \to u^*)$ in an
involutive BE algebra. -/
theorem invBE_imp_odot_imp_bCompl_comm (x y z u : X) :
    imp (bCompl (imp x (bCompl y))) (imp z (bCompl u)) =
      imp (bCompl (imp x (bCompl z))) (imp y (bCompl u)) := by
  calc imp (bCompl (imp x (bCompl y))) (imp z (bCompl u))
      = imp x (imp y (imp z (bCompl u))) :=
        (imp_imp_eq_bCompl_imp_bCompl_imp x y (imp z (bCompl u))).symm
    _ = imp x (imp z (imp y (bCompl u))) := by rw [imp_left_comm y z (bCompl u)]
    _ = imp (bCompl (imp x (bCompl z))) (imp y (bCompl u)) :=
        imp_imp_eq_bCompl_imp_bCompl_imp x z (imp y (bCompl u))

end InvolutiveBEProperties

/-! ### Axioms and characterizations of implicative ortholattices -/

section ImplicativeOrtholatticeAxioms

section Involutive

variable {X : Type*} [InvolutiveBEAlgebra X]

/-- In an involutive BE algebra, $x^* \to x = x$ for all $x$ is equivalent to
$x \to x^* = x^*$ for all $x$. -/
theorem iG_iff_dual :
    (∀ x : X, imp (bCompl x) x = x) ↔ (∀ x : X, imp x (bCompl x) = bCompl x) := by
  constructor
  · intro h x
    simpa only [bCompl_bCompl] using h (bCompl x)
  · intro h x
    simpa only [bCompl_bCompl] using h (bCompl x)

/-- In an involutive BE algebra, $x^* \to x = x$ for all $x$ is equivalent to idempotence
$x \odot x = x$ for all $x$. -/
theorem iG_iff_odot_self :
    (∀ x : X, imp (bCompl x) x = x) ↔ (∀ x : X, odot x x = x) := by
  rw [iG_iff_dual]
  constructor
  · intro h x
    rw [odot_def, h x, bCompl_bCompl]
  · intro h x
    have hx := congrArg bCompl (h x)
    rwa [odot_def, bCompl_bCompl] at hx

/-- In an involutive BE algebra, reflexivity of $\le_L$ is equivalent to $x^* \to x = x$. -/
theorem leL_refl_iff_iG :
    (∀ x : X, leL x x) ↔ (∀ x : X, imp (bCompl x) x = x) := by
  rw [iG_iff_odot_self]
  constructor
  · intro h x
    exact (leL_iff_odot.mp (h x)).symm
  · intro h x
    exact leL_iff_odot.mpr (h x).symm

/-- Characterization of implicativity among involutive BE algebras: the implicative axiom
$(x \to y) \to x = x$, the pair of $x^* \to x = x$ and $(x \to (x \to y)) \to x = x$, and the pair
of $x \to (x \to y) = x \to y$ and $(x \to (x \to y)) \to x = x$ are equivalent. -/
theorem implicative_tfae :
    [ ∀ x y : X, imp (imp x y) x = x,
      (∀ x : X, imp (bCompl x) x = x) ∧ (∀ x y : X, imp (imp x (imp x y)) x = x),
      (∀ x y : X, imp x (imp x y) = imp x y) ∧ (∀ x y : X, imp (imp x (imp x y)) x = x) ].TFAE := by
  tfae_have 1 → 2 := by
    intro h
    have hiG : ∀ x : X, imp (bCompl x) x = x := fun x ↦ by
      rw [bCompl_def]
      exact h x 0
    have hodot : ∀ x : X, odot x x = x := iG_iff_odot_self.mp hiG
    refine ⟨hiG, fun x y ↦ ?_⟩
    have hpi : imp x (imp x y) = imp x y := by
      rw [imp_imp_eq_bCompl_imp_bCompl_imp, ← odot_def, hodot]
    rw [hpi, h x y]
  tfae_have 2 → 3 := by
    rintro ⟨hiG, hiabs⟩
    have hodot : ∀ x : X, odot x x = x := iG_iff_odot_self.mp hiG
    refine ⟨fun x y ↦ ?_, hiabs⟩
    rw [imp_imp_eq_bCompl_imp_bCompl_imp, ← odot_def, hodot]
  tfae_have 3 → 1 := by
    rintro ⟨hpi, hiabs⟩ x y
    rw [← hpi x y, hiabs x y]
  tfae_finish

end Involutive

section IOL

variable {X : Type*} [ImplicativeOrtholattice X]

/-- In an implicative ortholattice, $x^* \to x = x$. -/
theorem iol_bCompl_imp_self (x : X) : imp (bCompl x) x = x :=
  ImplicativeOrtholattice.bCompl_imp_self x

/-- In an implicative ortholattice, $x \to x^* = x^*$. -/
theorem iol_imp_bCompl_self (x : X) : imp x (bCompl x) = bCompl x :=
  ImplicativeOrtholattice.imp_bCompl_self x

/-- In an implicative ortholattice, $x \odot x = x$. -/
theorem iol_odot_self (x : X) : odot x x = x :=
  ImplicativeOrtholattice.odot_self x

/-- In an implicative ortholattice, $(x \to (x \to y)) \to x = x$. -/
theorem iol_imp_imp_imp_self (x y : X) : imp (imp x (imp x y)) x = x := by
  rw [ImplicativeOrtholattice.imp_imp_eq_imp, ImplicativeBEAlgebra.imp_imp_self_left]

/-- In an implicative ortholattice, $x \to (x \to y) = x \to y$. -/
theorem iol_imp_imp_eq_imp (x y : X) : imp x (imp x y) = imp x y :=
  ImplicativeOrtholattice.imp_imp_eq_imp x y

/-- In an implicative ortholattice, $\le_L$ is a partial order (reflexive, antisymmetric, and
transitive). -/
theorem iol_leL_isPartialOrder :
    (∀ x : X, leL x x) ∧ (∀ x y : X, leL x y → leL y x → x = y) ∧
      (∀ x y z : X, leL x y → leL y z → leL x z) :=
  ⟨ImplicativeOrtholattice.leL_refl, fun _ _ ↦ leL_antisymm, fun _ _ _ ↦ leL_trans⟩

/-- Antitonicity of complementation under $\le_L$: $x \le_L y \iff y^* \le_L x^*$. -/
theorem iol_leL_iff_bCompl {x y : X} : leL x y ↔ leL (bCompl y) (bCompl x) :=
  ImplicativeOrtholattice.bCompl_leL_bCompl_iff.symm

/-- In an implicative ortholattice, $x \le_Q y$ implies $x \le_L y$. -/
theorem iol_leL_of_leQ {x y : X} (h : leQ x y) : leL x y := by
  rw [leL_iff_bCompl]
  have hx : x = cap x y := leQ_iff x y |>.mp h
  calc bCompl x = bCompl (cap x y) := by rw [← hx]
    _ = imp (imp (bCompl x) (bCompl y)) (bCompl y) := by rw [cap_def, bCompl_bCompl]
    _ = imp (imp (bCompl x) (bCompl y)) (imp y (bCompl y)) := by rw [iol_imp_bCompl_self]
    _ = imp y (imp (imp (bCompl x) (bCompl y)) (bCompl y)) := imp_left_comm _ _ _
    _ = imp y (bCompl (cap x y)) := by rw [cap_def, bCompl_bCompl]
    _ = imp (cap x y) (bCompl y) := imp_bCompl_comm y (cap x y)
    _ = imp x (bCompl y) := by rw [← hx]

/-- Implication upper bounds in an implicative ortholattice:
$x \le_L y \to x$ and $x \le_L x^* \to y$. -/
theorem iol_leL_imp (x y : X) : leL x (imp y x) ∧ leL x (imp (bCompl x) y) := by
  constructor
  · rw [leL_iff_bCompl, imp_bCompl_comm, ← bCompl_imp_bCompl x y,
      ImplicativeBEAlgebra.imp_imp_self_left]
  · rw [leL_iff_bCompl, imp_bCompl_comm, ImplicativeBEAlgebra.imp_imp_self_left]

/-- Meet lower bounds in an implicative ortholattice:
$(x \to y^*)^* \le_L x$ and $(x \to y^*)^* \le_L y$. -/
theorem iol_odot_leL (x y : X) :
    leL (bCompl (imp x (bCompl y))) x ∧ leL (bCompl (imp x (bCompl y))) y := by
  rw [← odot_def]
  exact ⟨ImplicativeOrtholattice.odot_leL_left x y, ImplicativeOrtholattice.odot_leL_right x y⟩

/-- Symmetry of the orthogonality equation in an implicative ortholattice:
$x^* = x \to y \iff y^* = y \to x$. -/
theorem iol_bCompl_eq_imp_iff {x y : X} : bCompl x = imp x y ↔ bCompl y = imp y x := by
  have fwd : ∀ a b : X, bCompl a = imp a b → bCompl b = imp b a := by
    intro a b hab
    symm
    calc imp b a = imp b (bCompl (bCompl a)) := by rw [bCompl_bCompl]
      _ = imp b (bCompl (imp a b)) := by rw [hab]
      _ = imp (imp a b) (bCompl b) := imp_bCompl_comm b (imp a b)
      _ = imp (imp (bCompl b) (bCompl a)) (bCompl b) := by rw [bCompl_imp_bCompl]
      _ = bCompl b := ImplicativeBEAlgebra.imp_imp_self_left (bCompl b) (bCompl a)
  exact ⟨fwd x y, fwd y x⟩

/-- In an implicative ortholattice, $x \Cap y = x$ implies $x \Cap y^* = 0$. -/
theorem iol_cap_bCompl_eq_zero_of_cap_eq {x y : X} (h : cap x y = x) :
    cap x (bCompl y) = 0 := by
  have hx : bCompl x = imp y (bCompl (imp y x)) := by
    calc bCompl x = bCompl (cap x y) := by rw [h]
      _ = imp (imp y x) (bCompl y) := by rw [cap_eq_bCompl_imp_imp, bCompl_bCompl]
      _ = imp y (bCompl (imp y x)) := imp_bCompl_comm (imp y x) y
  rw [cap_def, bCompl_bCompl, hx, ImplicativeBEAlgebra.imp_imp_self_left,
    BEAlgebra.imp_self, bCompl_one]

/-- In an implicative ortholattice, $x \le_L y$ implies $x \Cap y^* = 0$. -/
theorem iol_cap_bCompl_eq_zero_of_leL {x y : X} (h : leL x y) : cap x (bCompl y) = 0 := by
  have hx : bCompl x = imp y (bCompl x) :=
    (leL_iff_bCompl.mp h).trans (imp_bCompl_comm x y)
  rw [cap_def, bCompl_bCompl, hx, ImplicativeBEAlgebra.imp_imp_self_left,
    BEAlgebra.imp_self, bCompl_one]

/-- Monotonicity and antitonicity of implication under $\le_L$ in an implicative ortholattice:
$x \le_L y$ implies $y \to z \le_L x \to z$ and $z \to x \le_L z \to y$. -/
theorem iol_imp_leL_of_leL {x y : X} (h : leL x y) (z : X) :
    leL (imp y z) (imp x z) ∧ leL (imp z x) (imp z y) := by
  have hanti : ∀ {a b : X}, leL a b → ∀ c : X, leL (imp b c) (imp a c) := by
    intro a b hab c
    have ha : bCompl a = imp a (bCompl b) := leL_iff_bCompl.mp hab
    have hax : imp a c = imp a (imp b c) := by
      calc imp a c = imp (bCompl c) (bCompl a) := (bCompl_imp_bCompl c a).symm
        _ = imp (bCompl c) (imp a (bCompl b)) := by rw [ha]
        _ = imp a (imp (bCompl c) (bCompl b)) := imp_left_comm _ _ _
        _ = imp a (imp b c) := by rw [bCompl_imp_bCompl]
    rw [leL_iff]
    calc imp b c = bCompl (bCompl (imp b c)) := (bCompl_bCompl _).symm
      _ = bCompl (imp (imp (bCompl (imp b c)) (bCompl a)) (bCompl (imp b c))) := by
          rw [ImplicativeBEAlgebra.imp_imp_self_left]
      _ = bCompl (imp (imp a (imp b c)) (bCompl (imp b c))) := by rw [bCompl_imp_bCompl]
      _ = bCompl (imp (imp a c) (bCompl (imp b c))) := by rw [← hax]
      _ = bCompl (imp (imp b c) (bCompl (imp a c))) := by rw [imp_bCompl_comm]
  refine ⟨hanti h z, ?_⟩
  have h' := hanti (iol_leL_iff_bCompl.mp h) (bCompl z)
  rwa [bCompl_imp_bCompl, bCompl_imp_bCompl] at h'

/-- Monotonicity of $\Cup$ and $\Cap$ in the first argument under $\le_L$ in an implicative
ortholattice. -/
theorem iol_cup_cap_leL_of_leL {x y : X} (h : leL x y) (z : X) :
    leL (cup x z) (cup y z) ∧ leL (cap x z) (cap y z) := by
  have hcup : ∀ {a b : X}, leL a b → ∀ c : X, leL (cup a c) (cup b c) := by
    intro a b hab c
    rw [cup_def, cup_def]
    exact (iol_imp_leL_of_leL (iol_imp_leL_of_leL hab c).1 c).1
  refine ⟨hcup h z, ?_⟩
  rw [cap_eq_bCompl_cup_bCompl, cap_eq_bCompl_cup_bCompl, ← iol_leL_iff_bCompl]
  exact hcup (iol_leL_iff_bCompl.mp h) (bCompl z)

/-- Join least upper bound in an implicative ortholattice:
$x \le_L z$ and $y \le_L z$ imply $x^* \to y \le_L z$. -/
theorem iol_oplus_leL {x y z : X} (hx : leL x z) (hy : leL y z) :
    leL (imp (bCompl x) y) z := by
  rw [← oplus_def]
  exact ImplicativeOrtholattice.oplus_leL hx hy

/-- Derived inequality $(x \to y^*) \to (x \to y)^* \le_L x$ in an implicative ortholattice. -/
theorem iol_imp_imp_bCompl_leL (x y : X) :
    leL (imp (imp x (bCompl y)) (bCompl (imp x y))) x := by
  have h1 : leL (bCompl (imp x (bCompl y))) x := (iol_odot_leL x y).1
  have h2 : leL (bCompl (imp x y)) x := by
    simpa only [bCompl_bCompl] using (iol_odot_leL x (bCompl y)).1
  simpa only [bCompl_bCompl] using iol_oplus_leL h1 h2

/-- Monotonicity of $x^* \to z$ in both arguments under $\le_L$ in an implicative ortholattice. -/
theorem iol_oplus_leL_oplus {x y z u : X} (hxy : leL x y) (hzu : leL z u) :
    leL (imp (bCompl x) z) (imp (bCompl y) u) := by
  have h1 : leL (imp (bCompl x) z) (imp (bCompl y) z) :=
    (iol_imp_leL_of_leL (iol_leL_iff_bCompl.mp hxy) z).1
  have h2 : leL (imp (bCompl y) z) (imp (bCompl y) u) :=
    (iol_imp_leL_of_leL hzu (bCompl y)).2
  exact leL_trans h1 h2

end IOL

end ImplicativeOrtholatticeAxioms

/-! ### Implicative orthomodular lattices and their characterizations -/

section ImplicativeOrthomodular

/-- Equivalence of the three implicative orthomodular conditions in an involutive BE algebra. -/
theorem iom_tfae {X : Type*} [InvolutiveBEAlgebra X] :
    [ ∀ x y : X, cap x (imp y x) = x,
      ∀ x y : X, cap x (imp (bCompl x) y) = x,
      ∀ x y : X, cup x (bCompl (imp x y)) = x ].TFAE := by
  tfae_have 1 → 2 := by
    intro h x y
    rw [bCompl_imp_comm]
    exact h x (bCompl y)
  tfae_have 2 → 3 := by
    intro h x y
    have h' := congrArg bCompl (h (bCompl x) y)
    rw [bCompl_bCompl, cap_eq_bCompl_cup_bCompl, bCompl_bCompl, bCompl_bCompl] at h'
    exact h'
  tfae_have 3 → 1 := by
    intro h x y
    have h' := congrArg bCompl (h (bCompl x) (bCompl y))
    rw [cup_eq_bCompl_cap_bCompl, bCompl_bCompl, bCompl_bCompl, bCompl_bCompl,
      bCompl_imp_bCompl] at h'
    exact h'
  tfae_finish

/-- Order-theoretic characterizations of implicative orthomodular lattices among implicative
ortholattices. -/
theorem ioml_tfae_order {X : Type*} [ImplicativeOrtholattice X] :
    [ ∀ x y : X, cap x (imp y x) = x,
      ∀ x y : X, leL x y → leQ x y,
      ∀ x y : X, leL x y → y = cup y x ].TFAE := by
  tfae_have 1 → 2 := by
    intro h x y hxy
    have hy : imp (bCompl y) x = y := by
      rw [← oplus_def, oplus_comm]
      exact ImplicativeOrtholattice.leL_iff_oplus_eq_right.mp hxy
    rw [leQ_iff]
    conv_rhs => rw [← hy]
    exact (h x (bCompl y)).symm
  tfae_have 2 → 3 := by
    intro h x y hxy
    have hq : leQ (bCompl y) (bCompl x) := h (bCompl y) (bCompl x) (iol_leL_iff_bCompl.mp hxy)
    have heq := congrArg bCompl (leQ_iff (bCompl y) (bCompl x) |>.mp hq)
    rwa [bCompl_bCompl, ← cup_eq_bCompl_cap_bCompl] at heq
  tfae_have 3 → 1 := by
    intro h x y
    have hle : leL (bCompl (imp y x)) (bCompl x) :=
      iol_leL_iff_bCompl.mp (iol_leL_imp x y).1
    have hcup := h (bCompl (imp y x)) (bCompl x) hle
    have heq := congrArg bCompl hcup
    rw [bCompl_bCompl, ← cap_eq_bCompl_cup_bCompl] at heq
    exact heq.symm
  tfae_finish

section IOMLProperties

variable {X : Type*} [ImplicativeOrthomodularLattice X]

/-- In an implicative orthomodular lattice, $\le_Q$ coincides with $\le_L$. -/
theorem ioml_leQ_iff_leL {x y : X} : leQ x y ↔ leL x y := by
  have h12 : (∀ a b : X, cap a (imp b a) = a) ↔ (∀ a b : X, leL a b → leQ a b) :=
    ioml_tfae_order.out 1 2
  exact ⟨iol_leL_of_leQ, h12.mp ImplicativeOrthomodularLattice.cap_imp_self x y⟩

/-- In an implicative orthomodular lattice, $x \to (y \Cap x) = x \to y$. -/
theorem ioml_imp_cap_right (x y : X) : imp x (cap y x) = imp x y := by
  have hle : leL (bCompl x) (imp x y) := by
    simpa only [bCompl_bCompl] using (iol_leL_imp (bCompl x) y).2
  have h13 : (∀ a b : X, cap a (imp b a) = a) ↔ (∀ a b : X, leL a b → b = cup b a) :=
    ioml_tfae_order.out 1 3
  have hcup : imp x y = cup (imp x y) (bCompl x) :=
    h13.mp ImplicativeOrthomodularLattice.cap_imp_self _ _ hle
  calc imp x (cap y x)
      = imp x (bCompl (imp (imp x y) (bCompl x))) := by rw [cap_eq_bCompl_imp_imp]
    _ = imp (imp (imp x y) (bCompl x)) (bCompl x) := imp_bCompl_comm x _
    _ = cup (imp x y) (bCompl x) := (cup_def _ _).symm
    _ = imp x y := hcup.symm

/-- In an implicative orthomodular lattice, $(x \Cup y) \to (x \to y)^* = y^*$. -/
theorem ioml_imp_cup_bCompl_imp (x y : X) :
    imp (cup x y) (bCompl (imp x y)) = bCompl y := by
  have hle : leL (bCompl (imp x y)) (bCompl y) :=
    iol_leL_iff_bCompl.mp (iol_leL_imp y x).1
  have h13 : (∀ a b : X, cap a (imp b a) = a) ↔ (∀ a b : X, leL a b → b = cup b a) :=
    ioml_tfae_order.out 1 3
  have hcup : bCompl y = cup (bCompl y) (bCompl (imp x y)) :=
    h13.mp ImplicativeOrthomodularLattice.cap_imp_self _ _ hle
  calc imp (cup x y) (bCompl (imp x y))
      = imp (imp (imp x y) y) (bCompl (imp x y)) := by rw [cup_def]
    _ = imp (imp (bCompl y) (bCompl (imp x y))) (bCompl (imp x y)) := by rw [bCompl_imp_bCompl]
    _ = cup (bCompl y) (bCompl (imp x y)) := (cup_def _ _).symm
    _ = bCompl y := hcup.symm

/-- Auxiliary absorption law: if $a \le_L y$ in an implicative orthomodular lattice, then
$a \Cap (y \Cap z) = a \Cap z$. -/
private lemma ioml_cap_cap_of_leL {a y : X} (h : leL a y) (z : X) :
    cap a (cap y z) = cap a z := by
  have hle : leL (imp z a) (imp z y) := (iol_imp_leL_of_leL h z).2
  have hq : imp z a = cap (imp z a) (imp z y) := (leQ_iff _ _).mp (ioml_leQ_iff_leL.mpr hle)
  have hmid : imp (imp z y) (bCompl (imp (imp z y) (imp z a))) = bCompl (imp z a) := by
    calc imp (imp z y) (bCompl (imp (imp z y) (imp z a)))
        = imp (imp (imp z y) (imp z a)) (bCompl (imp z y)) := imp_bCompl_comm _ _
      _ = bCompl (cap (imp z a) (imp z y)) := by rw [cap_eq_bCompl_imp_imp, bCompl_bCompl]
      _ = bCompl (imp z a) := by rw [← hq]
  apply bCompl_injective
  calc bCompl (cap a (cap y z))
      = imp (imp (cap y z) a) (bCompl (cap y z)) := by rw [cap_eq_bCompl_imp_imp, bCompl_bCompl]
    _ = imp (imp (imp z y) (imp z a)) (imp (imp z y) (bCompl z)) := by
        rw [cap_imp, cap_eq_bCompl_imp_imp, bCompl_bCompl]
    _ = imp (imp z y) (imp (imp (imp z y) (imp z a)) (bCompl z)) := imp_left_comm _ _ _
    _ = imp (imp z y) (imp z (bCompl (imp (imp z y) (imp z a)))) := by rw [imp_bCompl_comm]
    _ = imp z (imp (imp z y) (bCompl (imp (imp z y) (imp z a)))) := imp_left_comm _ _ _
    _ = imp z (bCompl (imp z a)) := by rw [hmid]
    _ = imp (imp z a) (bCompl z) := imp_bCompl_comm _ _
    _ = bCompl (cap a z) := by rw [cap_eq_bCompl_imp_imp, bCompl_bCompl]

/-- In an implicative orthomodular lattice, $x \Cap ((y \to x) \Cap (z \to x)) = x$. -/
theorem ioml_cap_cap_imp (x y z : X) : cap x (cap (imp y x) (imp z x)) = x := by
  rw [ioml_cap_cap_of_leL (iol_leL_imp x y).1 (imp z x),
    ImplicativeOrthomodularLattice.cap_imp_self]

/-- In an implicative orthomodular lattice, $(x \to y) \to (y \Cap x) = x$. -/
theorem ioml_imp_imp_cap (x y : X) : imp (imp x y) (cap y x) = x := by
  have h13 : (∀ a b : X, cap a (imp b a) = a) ↔ (∀ a b : X, cup a (bCompl (imp a b)) = a) :=
    iom_tfae.out 1 3
  have hiom'' : cup x (bCompl (imp x y)) = x :=
    h13.mp ImplicativeOrthomodularLattice.cap_imp_self x y
  calc imp (imp x y) (cap y x)
      = imp (bCompl (cap y x)) (bCompl (imp x y)) := (bCompl_imp_bCompl _ _).symm
    _ = imp (imp (imp (bCompl y) (bCompl x)) (bCompl x)) (bCompl (imp x y)) := by
        rw [cap_def, bCompl_bCompl]
    _ = imp (imp (imp x y) (bCompl x)) (bCompl (imp x y)) := by rw [bCompl_imp_bCompl]
    _ = imp (imp x (bCompl (imp x y))) (bCompl (imp x y)) := by
        rw [imp_bCompl_comm (imp x y) x]
    _ = cup x (bCompl (imp x y)) := (cup_def _ _).symm
    _ = x := hiom''

/-- In an implicative orthomodular lattice, $x \le y$ and $y \le_L x$ imply $x = y$. -/
theorem ioml_eq_of_leL_of_le {x y : X} (hyx : leL y x) (hxy : x ≤ y) : x = y := by
  have h1 : cap y x = x := by
    rw [cap_eq_bCompl_imp_imp, (le_iff_imp_eq_one x y).mp hxy, one_imp, bCompl_bCompl]
  have hy : bCompl y = imp y (bCompl x) := leL_iff_bCompl.mp hyx
  have h2 : cap y x = y := by
    calc cap y x = bCompl (imp (imp (bCompl y) (bCompl x)) (bCompl x)) := cap_def y x
      _ = bCompl (imp (imp (imp y (bCompl x)) (bCompl x)) (bCompl x)) := by rw [hy]
      _ = bCompl (imp (cup y (bCompl x)) (bCompl x)) := by rw [← cup_def y (bCompl x)]
      _ = bCompl (imp x (bCompl (cup y (bCompl x)))) := by rw [imp_bCompl_comm]
      _ = bCompl (imp x (cap (bCompl y) x)) := by rw [bCompl_cup, bCompl_bCompl]
      _ = bCompl (imp x (bCompl y)) := by rw [ioml_imp_cap_right]
      _ = bCompl (imp y (bCompl x)) := by rw [imp_bCompl_comm]
      _ = bCompl (bCompl y) := by rw [← hy]
      _ = y := bCompl_bCompl y
  exact h1.symm.trans h2

/-- In an implicative orthomodular lattice, $x \Cap y \le_L y$ and $y \le_L x \Cup y$. -/
theorem ioml_cap_leL_and_leL_cup (x y : X) : leL (cap x y) y ∧ leL y (cup x y) := by
  constructor
  · rw [cap_eq_bCompl_imp_imp, ← odot_def]
    exact ImplicativeOrtholattice.odot_leL_right (imp y x) y
  · rw [cup_def]
    exact (iol_leL_imp y (imp x y)).1

/-- In an implicative orthomodular lattice, $x \to (x \Cap y) = x \to y$. -/
theorem ioml_imp_cap_left (x y : X) : imp x (cap x y) = imp x y := by
  have hx : x = bCompl (imp x (bCompl (imp (bCompl x) (bCompl y)))) := by
    rw [imp_bCompl_comm, ImplicativeBEAlgebra.imp_imp_self_left, bCompl_bCompl]
  calc imp x (cap x y)
      = imp (bCompl (imp x (bCompl (imp (bCompl x) (bCompl y))))) (cap x y) := by
        conv_lhs => arg 1; rw [hx]
    _ = imp (bCompl (imp x (bCompl (imp (bCompl x) (bCompl y)))))
          (bCompl (imp (imp (bCompl x) (bCompl y)) (bCompl y))) := by rw [cap_def]
    _ = imp x (imp (imp (bCompl x) (bCompl y))
          (bCompl (imp (imp (bCompl x) (bCompl y)) (bCompl y)))) := by
        rw [bCompl_imp_imp, bCompl_bCompl]
    _ = imp x (imp (imp (imp (bCompl x) (bCompl y)) (bCompl y))
          (bCompl (imp (bCompl x) (bCompl y)))) := by rw [imp_bCompl_comm]
    _ = imp x (imp (imp y (bCompl (imp (bCompl x) (bCompl y))))
          (bCompl (imp (bCompl x) (bCompl y)))) := by rw [imp_bCompl_comm _ y]
    _ = imp x (cup y (bCompl (imp (bCompl x) (bCompl y)))) := by rw [← cup_def]
    _ = imp x (bCompl (cap (bCompl y) (imp (bCompl x) (bCompl y)))) := by
        rw [cup_eq_bCompl_cap_bCompl, bCompl_bCompl]
    _ = imp x (bCompl (bCompl y)) := by
        rw [ImplicativeOrthomodularLattice.cap_imp_self]
    _ = imp x y := by rw [bCompl_bCompl]

/-- In an implicative orthomodular lattice, $(x \Cap y) \to (y \Cap x) = 1$. -/
theorem ioml_imp_cap_comm_eq_one (x y : X) : imp (cap x y) (cap y x) = 1 := by
  rw [cap_imp, ioml_imp_cap_left, BEAlgebra.imp_self]

/-- In an implicative orthomodular lattice, $(x \Cup y) \to (y \Cup x) = 1$. -/
theorem ioml_imp_cup_comm_eq_one (x y : X) : imp (cup x y) (cup y x) = 1 := by
  calc imp (cup x y) (cup y x)
      = imp (bCompl (cup y x)) (bCompl (cup x y)) := by
        rw [bCompl_imp_bCompl]
    _ = imp (cap (bCompl y) (bCompl x)) (cap (bCompl x) (bCompl y)) := by
        rw [bCompl_cup, bCompl_cup]
    _ = 1 := ioml_imp_cap_comm_eq_one (bCompl y) (bCompl x)

/-- In an implicative orthomodular lattice, $(x \Cup y) \to y = x \to y$. -/
theorem ioml_imp_cup_right (x y : X) : imp (cup x y) y = imp x y := by
  calc imp (cup x y) y
      = imp (bCompl y) (bCompl (cup x y)) := (bCompl_imp_bCompl y (cup x y)).symm
    _ = imp (bCompl y) (cap (bCompl x) (bCompl y)) := by rw [bCompl_cup]
    _ = imp (bCompl y) (bCompl x) := ioml_imp_cap_right (bCompl y) (bCompl x)
    _ = imp x y := bCompl_imp_bCompl y x

/-- In an implicative orthomodular lattice, $(x \Cap y) \Cap (y \Cap z) = (x \Cap y) \Cap z$. -/
theorem ioml_cap_cap_right (x y z : X) : cap (cap x y) (cap y z) = cap (cap x y) z :=
  ioml_cap_cap_of_leL (ioml_cap_leL_and_leL_cup x y).1 z

/-- In an implicative orthomodular lattice, $x \le_L y$ and $x \le_L z$ imply
$x \le_L y \Cap z$. -/
theorem ioml_leL_cap {x y z : X} (hxy : leL x y) (hxz : leL x z) : leL x (cap y z) := by
  have h1 : x = cap x y := (leQ_iff x y).mp (ioml_leQ_iff_leL.mpr hxy)
  have h2 : x = cap x z := (leQ_iff x z).mp (ioml_leQ_iff_leL.mpr hxz)
  rw [← ioml_leQ_iff_leL, leQ_iff]
  calc x = cap x z := h2
    _ = cap (cap x y) z := by rw [← h1]
    _ = cap (cap x y) (cap y z) := (ioml_cap_cap_right x y z).symm
    _ = cap x (cap y z) := by rw [← h1]

/-- In an implicative orthomodular lattice, $x \le_L y$ implies $(z \Cap y) \Cap x = z \Cap x$. -/
theorem ioml_cap_cap_of_leL_right {x y : X} (hxy : leL x y) (z : X) :
    cap (cap z y) x = cap z x := by
  have hx : bCompl x = imp x (bCompl y) := leL_iff_bCompl.mp hxy
  calc cap (cap z y) x
      = bCompl (imp (imp (bCompl (cap z y)) (bCompl x)) (bCompl x)) := cap_def _ _
    _ = bCompl (imp (imp (bCompl (cap z y)) (imp x (bCompl y))) (bCompl x)) := by rw [hx]
    _ = bCompl (imp (imp x (imp (bCompl (cap z y)) (bCompl y))) (bCompl x)) := by
        rw [imp_left_comm]
    _ = bCompl (imp (imp x (imp y (cap z y))) (bCompl x)) := by rw [bCompl_imp_bCompl]
    _ = bCompl (imp (imp x (imp y z)) (bCompl x)) := by rw [ioml_imp_cap_right]
    _ = bCompl (imp (imp x (imp (bCompl z) (bCompl y))) (bCompl x)) := by rw [bCompl_imp_bCompl]
    _ = bCompl (imp (imp (bCompl z) (imp x (bCompl y))) (bCompl x)) := by rw [imp_left_comm]
    _ = bCompl (imp (imp (bCompl z) (bCompl x)) (bCompl x)) := by rw [← hx]
    _ = cap z x := (cap_def z x).symm

/-- In an implicative orthomodular lattice, $x \le y$ and $y \le_L x$ imply $x = y$. -/
theorem ioml_eq_of_le_of_leL {x y : X} (hxy : x ≤ y) (hyx : leL y x) : x = y :=
  ioml_eq_of_leL_of_le hyx hxy

/-- In an implicative orthomodular lattice, $y \le_L x$ and $z \le_L x$ imply
$y \Cup z \le_L x$. -/
theorem ioml_cup_leL {x y z : X} (hyx : leL y x) (hzx : leL z x) : leL (cup y z) x := by
  rw [iol_leL_iff_bCompl, bCompl_cup]
  exact ioml_leL_cap (iol_leL_iff_bCompl.mp hyx) (iol_leL_iff_bCompl.mp hzx)

/-- In an implicative orthomodular lattice, $x \Cap y^* = 0$ implies $x \Cap y = x$. -/
theorem ioml_cap_eq_self_of_cap_bCompl_eq_zero {x y : X} (h : cap x (bCompl y) = 0) :
    cap x y = x := by
  have h1 : imp (imp (bCompl x) y) y = 1 := by
    have h' := congrArg bCompl h
    rw [cap_def, bCompl_bCompl, bCompl_bCompl, bCompl_zero] at h'
    exact h'
  have hle : imp (bCompl x) y ≤ y := (le_iff_imp_eq_one _ _).mpr h1
  have hleL : leL y (imp (bCompl x) y) := (iol_leL_imp y (bCompl x)).1
  have hy : y = imp (bCompl x) y := (ioml_eq_of_le_of_leL hle hleL).symm
  have hy' : y = imp (bCompl y) x := hy.trans (bCompl_imp_comm x y)
  calc cap x y = bCompl (imp (imp y x) (bCompl y)) := cap_eq_bCompl_imp_imp x y
    _ = bCompl (imp (imp (imp (bCompl y) x) x) (bCompl y)) := by
        conv_lhs => arg 1; arg 1; arg 1; rw [hy']
    _ = bCompl (imp (cup (bCompl y) x) (bCompl y)) := by rw [← cup_def]
    _ = bCompl (imp y (bCompl (cup (bCompl y) x))) := by rw [imp_bCompl_comm]
    _ = bCompl (imp y (cap y (bCompl x))) := by rw [bCompl_cup, bCompl_bCompl]
    _ = bCompl (imp y (bCompl x)) := by rw [ioml_imp_cap_left]
    _ = bCompl (imp (imp (bCompl x) y) (bCompl x)) := by rw [← hy]
    _ = bCompl (bCompl x) := by rw [ImplicativeBEAlgebra.imp_imp_self_left]
    _ = x := bCompl_bCompl x

/-- In an implicative orthomodular lattice, $x \le_Q y \iff x \Cap y^* = 0$. -/
theorem ioml_leQ_iff_cap_bCompl_eq_zero {x y : X} : leQ x y ↔ cap x (bCompl y) = 0 :=
  ⟨fun h ↦ iol_cap_bCompl_eq_zero_of_cap_eq ((leQ_iff x y).mp h).symm,
    fun h ↦ (leQ_iff x y).mpr (ioml_cap_eq_self_of_cap_bCompl_eq_zero h).symm⟩

/-- In an implicative orthomodular lattice, $x \le_L y \iff x \Cap y^* = 0$. -/
theorem ioml_leL_iff_cap_bCompl_eq_zero {x y : X} : leL x y ↔ cap x (bCompl y) = 0 :=
  ioml_leQ_iff_leL.symm.trans ioml_leQ_iff_cap_bCompl_eq_zero

end IOMLProperties

/-- Counterexample on `Bool` refuting the literal statement
$x \le_L y \wedge x \le y \implies x = y$ in an implicative orthomodular lattice. -/
theorem not_ioml50_part5_literal_bool :
    ∃ x y : Bool, leL x y ∧ x ≤ y ∧ x ≠ y :=
  ⟨false, true, by simp, by decide, by decide⟩

/-- Five-way characterization of implicative orthomodular lattices among implicative
ortholattices. -/
theorem ioml_tfae {X : Type*} [ImplicativeOrtholattice X] :
    [ ∀ x y : X, cap x (imp y x) = x,
      ∀ x y : X, imp (imp x y) (cap y x) = x,
      ∀ x y : X, x ≤ y → leL y x → x = y,
      ∀ x y : X, cap x (bCompl y) = 0 → cap x y = x,
      ∀ x y : X, imp x (cap x y) = imp x y ].TFAE := by
  tfae_have 1 → 2 := by
    intro h
    let _ : ImplicativeOrthomodularLattice X := ⟨h⟩
    exact ioml_imp_imp_cap
  tfae_have 2 → 1 := by
    intro h
    refine (iom_tfae.out 3 1).mp (fun x y ↦ ?_)
    calc cup x (bCompl (imp x y))
        = imp (imp x (bCompl (imp x y))) (bCompl (imp x y)) := cup_def _ _
      _ = imp (imp (imp x y) (bCompl x)) (bCompl (imp x y)) := by
          rw [imp_bCompl_comm x (imp x y)]
      _ = imp (imp (imp (bCompl y) (bCompl x)) (bCompl x)) (bCompl (imp x y)) := by
          rw [bCompl_imp_bCompl]
      _ = imp (bCompl (cap y x)) (bCompl (imp x y)) := by rw [cap_def, bCompl_bCompl]
      _ = imp (imp x y) (cap y x) := bCompl_imp_bCompl _ _
      _ = x := h x y
  tfae_have 1 → 3 := by
    intro h
    let _ : ImplicativeOrthomodularLattice X := ⟨h⟩
    exact fun _ _ ↦ ioml_eq_of_le_of_leL
  tfae_have 3 → 1 := by
    intro h
    refine (ioml_tfae_order.out 2 1).mp (fun x y hxy ↦ ?_)
    have hle : cap x y ≤ x := cap_le_left x y
    have hx : bCompl x = imp x (bCompl y) := leL_iff_bCompl.mp hxy
    have hleL : leL x (cap x y) := by
      rw [leL_iff]
      calc x = bCompl (bCompl x) := (bCompl_bCompl x).symm
        _ = bCompl (imp (imp (bCompl x) (bCompl y)) (bCompl x)) := by
            rw [ImplicativeBEAlgebra.imp_imp_self_left]
        _ = bCompl (imp (imp (bCompl x) (bCompl y)) (imp x (bCompl y))) := by rw [← hx]
        _ = bCompl (imp x (imp (imp (bCompl x) (bCompl y)) (bCompl y))) := by rw [imp_left_comm]
        _ = bCompl (imp x (bCompl (cap x y))) := by rw [cap_def, bCompl_bCompl]
    exact (leQ_iff x y).mpr (h (cap x y) x hle hleL).symm
  tfae_have 1 → 4 := by
    intro h
    let _ : ImplicativeOrthomodularLattice X := ⟨h⟩
    exact fun _ _ ↦ ioml_cap_eq_self_of_cap_bCompl_eq_zero
  tfae_have 4 → 1 := by
    intro h x y
    have h0 : cap x (bCompl (imp y x)) = 0 := by
      rw [cap_def, bCompl_bCompl, imp_left_comm (bCompl x) y x, iol_bCompl_imp_self,
        BEAlgebra.imp_self, bCompl_one]
    exact h x (imp y x) h0
  tfae_have 1 → 5 := by
    intro h
    let _ : ImplicativeOrthomodularLattice X := ⟨h⟩
    exact ioml_imp_cap_left
  tfae_have 5 → 1 := by
    intro h
    have hstep : ∀ x y : X,
        imp x (bCompl (imp x (bCompl (imp y (bCompl x))))) = imp y (bCompl x) := by
      intro x y
      have hcap : cap x (imp y (bCompl x)) = bCompl (imp x (bCompl (imp y (bCompl x)))) := by
        rw [cap_eq_bCompl_imp_imp, imp_bCompl_comm y x, ImplicativeBEAlgebra.imp_imp_self_left]
      have hrhs : imp x (imp y (bCompl x)) = imp y (bCompl x) := by
        rw [imp_left_comm, iol_imp_bCompl_self]
      calc imp x (bCompl (imp x (bCompl (imp y (bCompl x)))))
          = imp x (cap x (imp y (bCompl x))) := by rw [← hcap]
        _ = imp x (imp y (bCompl x)) := h x (imp y (bCompl x))
        _ = imp y (bCompl x) := hrhs
    refine (iom_tfae.out 3 1).mp (fun x y ↦ ?_)
    have hspec := hstep (imp x y) (bCompl x)
    have hsimp : imp (bCompl x) (bCompl (imp x y)) = x := by
      rw [bCompl_imp_bCompl, ImplicativeBEAlgebra.imp_imp_self_left]
    rw [hsimp] at hspec
    calc cup x (bCompl (imp x y))
        = imp (imp x (bCompl (imp x y))) (bCompl (imp x y)) := cup_def _ _
      _ = imp (imp (imp x y) (bCompl x)) (bCompl (imp x y)) := by
          rw [imp_bCompl_comm x (imp x y)]
      _ = imp (imp x y) (bCompl (imp (imp x y) (bCompl x))) := imp_bCompl_comm _ _
      _ = x := hspec
  tfae_finish

end ImplicativeOrthomodular

/-! ### Distributivity and implicative Boolean algebras -/

section DistributivityAndBoolean

variable (X : Type*) [ImplicativeOrtholattice X]

/-- First implicative distributivity law:
$((x^* \to y) \to z^*)^* = (x \to z^*) \to (y \to z^*)^*$. -/
def SatisfiesIdis1 : Prop :=
  ∀ x y z : X,
    bCompl (imp (imp (bCompl x) y) (bCompl z)) =
      imp (imp x (bCompl z)) (bCompl (imp y (bCompl z)))

/-- Unfolded definition of `SatisfiesIdis1`. -/
lemma satisfiesIdis1_def :
    SatisfiesIdis1 X =
      (∀ x y z : X,
        bCompl (imp (imp (bCompl x) y) (bCompl z)) =
          imp (imp x (bCompl z)) (bCompl (imp y (bCompl z)))) := by
  rfl

/-- Characterization of `SatisfiesIdis1`. -/
@[simp, grind =]
lemma satisfiesIdis1_iff :
    SatisfiesIdis1 X ↔
      ∀ x y z : X,
        bCompl (imp (imp (bCompl x) y) (bCompl z)) =
          imp (imp x (bCompl z)) (bCompl (imp y (bCompl z))) :=
  Iff.rfl

/-- Second implicative distributivity law:
$((x \to y^*) \to z)^* = (z^* \to x) \to (z^* \to y)^*$. -/
def SatisfiesIdis2 : Prop :=
  ∀ x y z : X,
    bCompl (imp (imp x (bCompl y)) z) =
      imp (imp (bCompl z) x) (bCompl (imp (bCompl z) y))

/-- Unfolded definition of `SatisfiesIdis2`. -/
lemma satisfiesIdis2_def :
    SatisfiesIdis2 X =
      (∀ x y z : X,
        bCompl (imp (imp x (bCompl y)) z) =
          imp (imp (bCompl z) x) (bCompl (imp (bCompl z) y))) := by
  rfl

/-- Characterization of `SatisfiesIdis2`. -/
@[simp, grind =]
lemma satisfiesIdis2_iff :
    SatisfiesIdis2 X ↔
      ∀ x y z : X,
        bCompl (imp (imp x (bCompl y)) z) =
          imp (imp (bCompl z) x) (bCompl (imp (bCompl z) y)) :=
  Iff.rfl

/-- Implicative divisibility law: $x \to (x \to y)^* = x \to y^*$. -/
def SatisfiesIdiv : Prop :=
  ∀ x y : X, imp x (bCompl (imp x y)) = imp x (bCompl y)

/-- Unfolded definition of `SatisfiesIdiv`. -/
lemma satisfiesIdiv_def :
    SatisfiesIdiv X = (∀ x y : X, imp x (bCompl (imp x y)) = imp x (bCompl y)) := by
  rfl

/-- Characterization of `SatisfiesIdiv`. -/
@[simp, grind =]
lemma satisfiesIdiv_iff :
    SatisfiesIdiv X ↔ ∀ x y : X, imp x (bCompl (imp x y)) = imp x (bCompl y) :=
  Iff.rfl

/-- Implicative Boolean axiom: $(y^* \to x) \to y = x \to y$. -/
def SatisfiesAt : Prop :=
  ∀ x y : X, imp (imp (bCompl y) x) y = imp x y

/-- Unfolded definition of `SatisfiesAt`. -/
lemma satisfiesAt_def :
    SatisfiesAt X = (∀ x y : X, imp (imp (bCompl y) x) y = imp x y) := by
  rfl

/-- Characterization of `SatisfiesAt`. -/
@[simp, grind =]
lemma satisfiesAt_iff :
    SatisfiesAt X ↔ ∀ x y : X, imp (imp (bCompl y) x) y = imp x y :=
  Iff.rfl

/-- Equivalence of the divisibility law and the implicative Boolean axiom in an implicative
ortholattice. -/
theorem satisfiesIdiv_iff_satisfiesAt : SatisfiesIdiv X ↔ SatisfiesAt X := by
  constructor
  · intro hidiv x y
    calc imp (imp (bCompl y) x) y
        = imp (bCompl y) (bCompl (imp (bCompl y) x)) := by
          rw [imp_bCompl_comm, bCompl_bCompl]
      _ = imp (bCompl y) (bCompl x) := hidiv (bCompl y) x
      _ = imp x y := bCompl_imp_bCompl y x
  · intro hat x y
    calc imp x (bCompl (imp x y))
        = imp (imp x y) (bCompl x) := imp_bCompl_comm x (imp x y)
      _ = imp (imp (bCompl (bCompl x)) y) (bCompl x) := by rw [bCompl_bCompl]
      _ = imp y (bCompl x) := hat y (bCompl x)
      _ = imp x (bCompl y) := imp_bCompl_comm y x

/-- First implicative distributivity law coincides with the lattice meet-over-join distributive
law $z \odot (x \oplus y) = (z \odot x) \oplus (z \odot y)$. -/
theorem satisfiesIdis1_iff_odot_oplus_distrib :
    SatisfiesIdis1 X ↔ ∀ x y z : X, odot z (oplus x y) = oplus (odot z x) (odot z y) := by
  constructor
  · intro h x y z
    calc odot z (oplus x y) = odot (oplus x y) z := odot_comm _ _
      _ = bCompl (imp (imp (bCompl x) y) (bCompl z)) := by rw [odot_def, oplus_def]
      _ = imp (imp x (bCompl z)) (bCompl (imp y (bCompl z))) := h x y z
      _ = imp (bCompl (odot x z)) (odot y z) := by rw [odot_def, odot_def, bCompl_bCompl]
      _ = oplus (odot x z) (odot y z) := (oplus_def _ _).symm
      _ = oplus (odot z x) (odot z y) := by rw [odot_comm x z, odot_comm y z]
  · intro h x y z
    calc bCompl (imp (imp (bCompl x) y) (bCompl z))
        = odot (oplus x y) z := by rw [odot_def, oplus_def]
      _ = odot z (oplus x y) := odot_comm _ _
      _ = oplus (odot z x) (odot z y) := h x y z
      _ = oplus (odot x z) (odot y z) := by rw [odot_comm z x, odot_comm z y]
      _ = imp (bCompl (odot x z)) (odot y z) := oplus_def _ _
      _ = imp (imp x (bCompl z)) (bCompl (imp y (bCompl z))) := by
          rw [odot_def, odot_def, bCompl_bCompl]

/-- Second implicative distributivity law coincides with the lattice join-over-meet distributive
law $z \oplus (x \odot y) = (z \oplus x) \odot (z \oplus y)$. -/
theorem satisfiesIdis2_iff_oplus_odot_distrib :
    SatisfiesIdis2 X ↔ ∀ x y z : X, oplus z (odot x y) = odot (oplus z x) (oplus z y) := by
  constructor
  · intro h x y z
    apply bCompl_injective
    calc bCompl (oplus z (odot x y))
        = bCompl (oplus (odot x y) z) := by rw [oplus_comm]
      _ = bCompl (imp (imp x (bCompl y)) z) := by rw [oplus_def, odot_def, bCompl_bCompl]
      _ = imp (imp (bCompl z) x) (bCompl (imp (bCompl z) y)) := h x y z
      _ = bCompl (odot (oplus z x) (oplus z y)) := by
          rw [odot_def, oplus_def, oplus_def, bCompl_bCompl]
  · intro h x y z
    calc bCompl (imp (imp x (bCompl y)) z)
        = bCompl (oplus (odot x y) z) := by rw [oplus_def, odot_def, bCompl_bCompl]
      _ = bCompl (oplus z (odot x y)) := by rw [oplus_comm]
      _ = bCompl (odot (oplus z x) (oplus z y)) := by rw [h x y z]
      _ = imp (imp (bCompl z) x) (bCompl (imp (bCompl z) y)) := by
          rw [odot_def, oplus_def, oplus_def, bCompl_bCompl]

/-- Characterization of implicative Boolean algebras among implicative ortholattices:
the implicative Boolean axiom, divisibility, both implicative distributivity laws, and lattice
distributivity of the induced ortholattice are all equivalent. -/
theorem implicativeBoolean_tfae :
    [ SatisfiesAt X,
      SatisfiesIdiv X,
      SatisfiesIdis1 X,
      SatisfiesIdis2 X,
      ∀ x y z : X,
        @Min.min X (ImplicativeOrtholattice.toOrtholattice inferInstance).toMin z
          (@Max.max X (ImplicativeOrtholattice.toOrtholattice inferInstance).toMax x y) =
          @Max.max X (ImplicativeOrtholattice.toOrtholattice inferInstance).toMax
            (@Min.min X (ImplicativeOrtholattice.toOrtholattice inferInstance).toMin z x)
            (@Min.min X (ImplicativeOrtholattice.toOrtholattice inferInstance).toMin z y)
    ].TFAE := by
  have h5_iff :
      (∀ x y z : X,
        @Min.min X (ImplicativeOrtholattice.toOrtholattice inferInstance).toMin z
          (@Max.max X (ImplicativeOrtholattice.toOrtholattice inferInstance).toMax x y) =
          @Max.max X (ImplicativeOrtholattice.toOrtholattice inferInstance).toMax
            (@Min.min X (ImplicativeOrtholattice.toOrtholattice inferInstance).toMin z x)
            (@Min.min X (ImplicativeOrtholattice.toOrtholattice inferInstance).toMin z y)) ↔
      (∀ x y z : X, odot z (oplus x y) = oplus (odot z x) (odot z y)) := by
    simp only [ImplicativeOrtholattice.toOrtholattice_inf,
      ImplicativeOrtholattice.toOrtholattice_sup]
  tfae_have 1 ↔ 2 := (satisfiesIdiv_iff_satisfiesAt X).symm
  tfae_have 3 ↔ 5 := (satisfiesIdis1_iff_odot_oplus_distrib X).trans h5_iff.symm
  tfae_have 1 → 5 := by
    intro hat
    rw [h5_iff]
    intro x y z
    let B : ImplicativeBooleanAlgebra X := ⟨hat⟩
    have h := @inf_sup_left X B.toBooleanAlgebra.toDistribLattice z x y
    rw [B.toBooleanAlgebra_inf, B.toBooleanAlgebra_sup, B.toBooleanAlgebra_sup,
      B.toBooleanAlgebra_inf, B.toBooleanAlgebra_inf] at h
    exact h
  tfae_have 5 → 2 := by
    intro hdist
    rw [h5_iff] at hdist
    intro x y
    have h1 : odot x (imp x y) = odot x y := by
      calc odot x (imp x y)
          = odot x (oplus (bCompl x) y) := by rw [oplus_def, bCompl_bCompl]
        _ = oplus (odot x (bCompl x)) (odot x y) := hdist (bCompl x) y x
        _ = oplus 0 (odot x y) := by rw [odot_bCompl_self]
        _ = odot x y := zero_oplus _
    have h2 := congrArg bCompl h1
    rwa [odot_def, odot_def, bCompl_bCompl, bCompl_bCompl] at h2
  tfae_have 5 ↔ 4 := by
    rw [h5_iff, satisfiesIdis2_iff_oplus_odot_distrib]
    have hbOdot : ∀ a b : X, bCompl (odot a b) = oplus (bCompl a) (bCompl b) := fun a b ↦ by
      rw [oplus_eq_bCompl_odot, bCompl_bCompl, bCompl_bCompl]
    have hbOplus : ∀ a b : X, bCompl (oplus a b) = odot (bCompl a) (bCompl b) := fun a b ↦ by
      rw [oplus_eq_bCompl_odot, bCompl_bCompl]
    constructor
    · intro h x y z
      have h' := congrArg bCompl (h (bCompl x) (bCompl y) (bCompl z))
      simp only [hbOdot, hbOplus, bCompl_bCompl] at h'
      exact h'
    · intro h x y z
      have h' := congrArg bCompl (h (bCompl x) (bCompl y) (bCompl z))
      simp only [hbOdot, hbOplus, bCompl_bCompl] at h'
      exact h'
  tfae_finish

/-- An implicative orthomodular lattice is distributive if and only if it satisfies the
divisibility condition. -/
theorem ioml_distributive_iff_satisfiesIdiv {Y : Type*} [ImplicativeOrthomodularLattice Y] :
    SatisfiesIdis1 Y ↔ SatisfiesIdiv Y :=
  (implicativeBoolean_tfae Y).out 3 2

end DistributivityAndBoolean

attribute [nolint defsWithUnderscore]
  SatisfiesIdis1 SatisfiesIdis2 SatisfiesIdiv SatisfiesAt

end Papers.arxiv_2503_01848

end
