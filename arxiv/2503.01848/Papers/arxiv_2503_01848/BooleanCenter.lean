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

public import Papers.arxiv_2503_01848.SasakiProjections
public import Papers.arxiv_2503_01848.Preliminaries
public import Mathlib.Algebra.Group.Defs
import Mathlib.Tactic.TFAE

/-!
# Implicative-Boolean Center of an Implicative Orthomodular Lattice

This module formalizes Section 5 of Lavinia Corina Ciungu,
*Implicative-ortholattices as orthogonality spaces* (`arXiv:2503.01848v1`), introducing the
divisibility relation $x \mathrel{\mathcal{D}} y$ on implicative ortholattices, proving its
equivalence with commutativity $x \mathrel{\mathcal{C}} y$, characterizing implicative Boolean
algebras among implicative orthomodular lattices, defining the implicative-Boolean center
$\mathcal{CC}(X)$ and proving that it is an implicative Boolean subalgebra of $X$, characterizing
implicative orthomodular lattices via orthogonal pairs lying in implicative Boolean subalgebras,
and proving that the Sasaki projections indexed by the center form a commutative monoid under
composition. All proofs use only standard Lean axioms.

## Source correspondence

Corresponds to Section 5 of `Implicative-ortholattices_as_orthogonality_spaces.tex`:

- Definition 5.1 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1268`): `iolDiv`,
  `iolDiv_def`, `iolDiv_iff`, `instDecidableIolDiv`.
- Lemma 5.2 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1275`): `iolComm_iff_iolDiv`.
- Corollary 5.3 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1283`):
  `ioml_iff_iolDiv_symm`, `iolDiv_symm`, `iolDiv_comm`, `iolDiv_bCompl`.
- Lemma 5.4 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1287`): `iolDiv_self`,
  `iolDiv_zero_right`, `iolDiv_zero_left`, `iolDiv_one_right`, `iolDiv_one_left`,
  `iolDiv_bCompl_right`, `iolDiv_bCompl_left`, `iolDiv_of_leL`, `iolDiv_of_leL_bCompl`,
  `iolDiv_of_leL_or_leL_bCompl`, `iolDiv_imp_left`, `iolDiv_bCompl_imp_left`,
  `iolDiv_bCompl_imp_right`, `iolDiv_of_iolOrtho`, `iolDiv_bCompl_imp_variants`.
- Proposition 5.5 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1303`):
  `implicativeBoolean_cap_imp_self`, `implicativeBooleanToIOML`.
- Theorem 5.6 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1324`): `ioml_isBoolean_tfae`.
- Theorem 5.7 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1336`):
  `ioml_isBoolean_tfae_order`.
- Theorem 5.8 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1356`):
  `ioml_isBoolean_iff_le_imp_leL`.
- Corollary 5.9 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1370`):
  `implicativeBoolean_orders_eq`.
- Definition 5.10 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1373`): `centerSet`,
  `centerSet_def`, `mem_centerSet_iff`.
- Lemma 5.11 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1382`): `leL_imp_comm_witness`.
- Theorem 5.12 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1406`): `centerSubalgebra`,
  `mem_centerSubalgebra_iff`, `centerSubalgebra_isImplicativeBoolean`,
  `instImplicativeBooleanAlgebraCenter`.
- Corollary 5.13 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1423`):
  `ioml_isBoolean_iff_center_eq_univ`.
- Theorem 5.14 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1428`):
  `ioml_iff_ortho_mem_booleanSubalgebra`.
- Theorem 5.16 (`Implicative-ortholattices_as_orthogonality_spaces.tex:1484`): `CenterSasakiProj`,
  `instCommMonoidCenterSasakiProj`.

## Formalization Notes

In `arXiv:2503.01848v1`, Theorem 5.6(e)–(f)
(`Implicative-ortholattices_as_orthogonality_spaces.tex:1329-1330`) and Corollary 5.13
(`:1423-1426`) write $x \mathrel{\mathcal{C}} y = y \mathrel{\mathcal{C}} x$ and
$x \mathrel{\mathcal{D}} y = y \mathrel{\mathcal{D}} x$ as conditions equivalent to an
implicative orthomodular lattice being an implicative Boolean algebra. Interpreted as logical
equivalence $\iff$, both hold in every implicative orthomodular lattice (including non-Boolean
ones) by symmetry of $\mathcal{C}$ and $\mathcal{D}$. The intended equivalent conditions are
$\forall x, y, x \mathrel{\mathcal{C}} y$ and $\forall x, y, x \mathrel{\mathcal{D}} y$, which
are formalized in `ioml_isBoolean_tfae` and `ioml_isBoolean_iff_center_eq_univ`.
-/

public section

namespace Papers.arxiv_2503_01848

open BEAlgebra BoundedBEAlgebra InvolutiveBEAlgebra QuantumAlgebra

/-! ### Divisibility relation on implicative ortholattices -/

section DivisibilityIOL

variable {X : Type*} [ImplicativeOrtholattice X]

/-- The divisibility relation $x \mathrel{\mathcal{D}} y$ on an implicative ortholattice, defined
by $x \to (x \to y)^* = x \to y^*$. -/
def iolDiv (x y : X) : Prop :=
  imp x (bCompl (imp x y)) = imp x (bCompl y)

/-- Unfolded definition of `iolDiv`. -/
lemma iolDiv_def (x y : X) :
    iolDiv x y = (imp x (bCompl (imp x y)) = imp x (bCompl y)) := by
  rfl

/-- Characterization of `iolDiv`. -/
@[simp, grind =]
lemma iolDiv_iff {x y : X} :
    iolDiv x y ↔ imp x (bCompl (imp x y)) = imp x (bCompl y) :=
  Iff.rfl

/-- Decidability of `iolDiv` when equality on `X` is decidable. -/
instance instDecidableIolDiv [DecidableEq X] (x y : X) : Decidable (iolDiv x y) :=
  inferInstanceAs (Decidable (imp x (bCompl (imp x y)) = imp x (bCompl y)))

/-- In an implicative ortholattice, commutativity coincides with divisibility:
$x \mathrel{\mathcal{C}} y \iff x \mathrel{\mathcal{D}} y$. -/
theorem iolComm_iff_iolDiv (x y : X) : iolComm x y ↔ iolDiv x y := by
  rw [iolComm_iff, iolDiv_iff, sasakiProj_apply, cap_def, bCompl_inj, bCompl_imp_bCompl,
    imp_bCompl_comm (imp x y) x]

/-- Reflexivity of divisibility: $x \mathrel{\mathcal{D}} x$. -/
theorem iolDiv_self (x : X) : iolDiv x x :=
  (iolComm_iff_iolDiv x x).mp (iolComm_self x)

/-- Every element is divisible with $0$: $x \mathrel{\mathcal{D}} 0$. -/
theorem iolDiv_zero_right (x : X) : iolDiv x (0 : X) :=
  (iolComm_iff_iolDiv x 0).mp (iolComm_zero_right x)

/-- Zero is divisible with every element: $0 \mathrel{\mathcal{D}} x$. -/
theorem iolDiv_zero_left (x : X) : iolDiv (0 : X) x :=
  (iolComm_iff_iolDiv 0 x).mp (iolComm_zero_left x)

/-- Every element is divisible with $1$: $x \mathrel{\mathcal{D}} 1$. -/
theorem iolDiv_one_right (x : X) : iolDiv x (1 : X) :=
  (iolComm_iff_iolDiv x 1).mp (iolComm_one_right x)

/-- Top is divisible with every element: $1 \mathrel{\mathcal{D}} x$. -/
theorem iolDiv_one_left (x : X) : iolDiv (1 : X) x :=
  (iolComm_iff_iolDiv 1 x).mp (iolComm_one_left x)

/-- Every element is divisible with its complement: $x \mathrel{\mathcal{D}} x^*$. -/
theorem iolDiv_bCompl_right (x : X) : iolDiv x (bCompl x) :=
  (iolComm_iff_iolDiv x (bCompl x)).mp (iolComm_bCompl_right x)

/-- Every complement is divisible with its element: $x^* \mathrel{\mathcal{D}} x$. -/
theorem iolDiv_bCompl_left (x : X) : iolDiv (bCompl x) x :=
  (iolComm_iff_iolDiv (bCompl x) x).mp (iolComm_bCompl_left x)

/-- If $x \le_L y$, then $x \mathrel{\mathcal{D}} y$. -/
theorem iolDiv_of_leL {x y : X} (h : leL x y) : iolDiv x y :=
  (iolComm_iff_iolDiv x y).mp (iolComm_of_leL h)

/-- If $x \le_L y^*$, then $x \mathrel{\mathcal{D}} y$. -/
theorem iolDiv_of_leL_bCompl {x y : X} (h : leL x (bCompl y)) : iolDiv x y :=
  (iolComm_iff_iolDiv x y).mp (iolComm_of_leL_bCompl h)

/-- If $x \le_L y$ or $x \le_L y^*$, then $x \mathrel{\mathcal{D}} y$. -/
theorem iolDiv_of_leL_or_leL_bCompl {x y : X} (h : leL x y ∨ leL x (bCompl y)) :
    iolDiv x y :=
  (iolComm_iff_iolDiv x y).mp (iolComm_of_leL_or_leL_bCompl h)

/-- Every element is divisible with $y \to x$: $x \mathrel{\mathcal{D}} (y \to x)$. -/
theorem iolDiv_imp_left (x y : X) : iolDiv x (imp y x) :=
  (iolComm_iff_iolDiv x (imp y x)).mp (iolComm_imp_left x y)

/-- Every element is divisible with $x^* \to y$: $x \mathrel{\mathcal{D}} (x^* \to y)$. -/
theorem iolDiv_bCompl_imp_left (x y : X) : iolDiv x (imp (bCompl x) y) :=
  (iolComm_iff_iolDiv x (imp (bCompl x) y)).mp (iolComm_bCompl_imp_left x y)

/-- Every element $y$ is divisible with $x^* \to y$: $y \mathrel{\mathcal{D}} (x^* \to y)$. -/
theorem iolDiv_bCompl_imp_right (x y : X) : iolDiv y (imp (bCompl x) y) :=
  (iolComm_iff_iolDiv y (imp (bCompl x) y)).mp (iolComm_bCompl_imp_right x y)

end DivisibilityIOL

/-- Symmetry of the divisibility relation characterizes implicative orthomodular lattices among
implicative ortholattices. -/
theorem ioml_iff_iolDiv_symm {X : Type*} [ImplicativeOrtholattice X] :
    (∀ x y : X, cap x (imp y x) = x) ↔ (∀ x y : X, iolDiv x y → iolDiv y x) := by
  rw [ioml_iff_iolComm_symm]
  exact forall₂_congr fun x y ↦ imp_congr (iolComm_iff_iolDiv x y) (iolComm_iff_iolDiv y x)

section DivisibilityIOML

variable {X : Type*} [ImplicativeOrthomodularLattice X]

/-- In an implicative orthomodular lattice, divisibility is symmetric. -/
theorem iolDiv_symm {x y : X} (h : iolDiv x y) : iolDiv y x :=
  (iolComm_iff_iolDiv y x).mp (iolComm_symm ((iolComm_iff_iolDiv x y).mpr h))

/-- Equivalence form of symmetry of divisibility in an implicative orthomodular lattice. -/
theorem iolDiv_comm {x y : X} : iolDiv x y ↔ iolDiv y x :=
  ⟨iolDiv_symm, iolDiv_symm⟩

/-- Closure of divisibility under complementation in an implicative orthomodular lattice. -/
theorem iolDiv_bCompl {x y : X} (h : iolDiv x y) :
    iolDiv x (bCompl y) ∧ iolDiv (bCompl x) y ∧ iolDiv (bCompl x) (bCompl y) := by
  have hc := iolComm_bCompl ((iolComm_iff_iolDiv x y).mpr h)
  exact ⟨(iolComm_iff_iolDiv _ _).mp hc.1, (iolComm_iff_iolDiv _ _).mp hc.2.1,
    (iolComm_iff_iolDiv _ _).mp hc.2.2⟩

/-- In an implicative orthomodular lattice, $x \perp y$ implies $x \mathrel{\mathcal{D}} y$,
$y \mathrel{\mathcal{D}} x$, $x \mathrel{\mathcal{D}} y^*$, and
$y^* \mathrel{\mathcal{D}} x$. -/
theorem iolDiv_of_iolOrtho {x y : X} (h : iolOrtho x y) :
    iolDiv x y ∧ iolDiv y x ∧ iolDiv x (bCompl y) ∧ iolDiv (bCompl y) x := by
  have hxy : iolDiv x y := (iolComm_iff_iolDiv x y).mp (iolComm_of_iolOrtho h)
  have hxy' : iolDiv x (bCompl y) := (iolDiv_bCompl hxy).1
  exact ⟨hxy, iolDiv_symm hxy, hxy', iolDiv_symm hxy'⟩

/-- Complemented divisibility identities for $x^* \to y$ in an implicative orthomodular lattice:
$x^* \mathrel{\mathcal{D}} (x^* \to y)$, $y^* \mathrel{\mathcal{D}} (x^* \to y)$,
$x \mathrel{\mathcal{D}} (x^* \to y)^*$, and $y \mathrel{\mathcal{D}} (x^* \to y)^*$. -/
theorem iolDiv_bCompl_imp_variants (x y : X) :
    iolDiv (bCompl x) (imp (bCompl x) y) ∧ iolDiv (bCompl y) (imp (bCompl x) y) ∧
      iolDiv x (bCompl (imp (bCompl x) y)) ∧ iolDiv y (bCompl (imp (bCompl x) y)) := by
  have hx : iolDiv x (imp (bCompl x) y) := iolDiv_bCompl_imp_left x y
  have hy : iolDiv y (imp (bCompl x) y) := iolDiv_bCompl_imp_right x y
  exact ⟨(iolDiv_bCompl hx).2.1, (iolDiv_bCompl hy).2.1, (iolDiv_bCompl hx).1,
    (iolDiv_bCompl hy).1⟩

end DivisibilityIOML

/-! ### Implicative Boolean algebras and their characterizations -/

section BooleanCharacterizations

/-- Every implicative Boolean algebra satisfies the implicative orthomodular axiom
$x \Cap (y \to x) = x$. -/
theorem implicativeBoolean_cap_imp_self {X : Type*} [ImplicativeBooleanAlgebra X] (x y : X) :
    cap x (imp y x) = x := by
  have hat : SatisfiesAt X := (satisfiesAt_iff X).mpr ImplicativeBooleanAlgebra.imp_bCompl_imp_eq
  have h13 : SatisfiesAt X ↔ SatisfiesIdis1 X := (implicativeBoolean_tfae X).out 1 3
  have hdis1 := (satisfiesIdis1_iff X).mp (h13.mp hat)
  have haux : ∀ a b : X, cup a b = imp (bCompl a) b := fun a b ↦ by
    have h := congrArg bCompl (hdis1 (bCompl a) b (bCompl b))
    simp only [bCompl_bCompl, BEAlgebra.imp_self, bCompl_one, ← bCompl_def] at h
    rw [cup_def]
    exact h
  have hcup : ∀ a b : X, leL a b → b = cup b a := fun a b hab ↦ by
    have hle : imp a b = 1 := (le_iff_imp_eq_one a b).mp (le_of_leL hab)
    calc b = imp 1 b := (one_imp b).symm
      _ = imp (imp a b) b := by rw [hle]
      _ = cup a b := (cup_def a b).symm
      _ = imp (bCompl a) b := haux a b
      _ = imp (bCompl b) a := bCompl_imp_comm a b
      _ = cup b a := (haux b a).symm
  have h31 : (∀ a b : X, leL a b → b = cup b a) ↔ (∀ a b : X, cap a (imp b a) = a) :=
    ioml_tfae_order.out 3 1
  exact h31.mp hcup x y

/-- Any implicative Boolean algebra carries an `ImplicativeOrthomodularLattice` structure.
Defined as a non-instance `def` to avoid typeclass diamonds. -/
@[instance_reducible]
def implicativeBooleanToIOML (X : Type*) [ImplicativeBooleanAlgebra X] :
    ImplicativeOrthomodularLattice X where
  cap_imp_self := implicativeBoolean_cap_imp_self

/-- Six-way characterization of implicative Boolean algebras among implicative orthomodular
lattices. -/
theorem ioml_isBoolean_tfae (X : Type*) [ImplicativeOrthomodularLattice X] :
    [ SatisfiesAt X,
      ∀ x y : X, cap x y = bCompl (imp x (bCompl y)),
      ∀ x y : X, cap x y = cap y x,
      ∀ x y : X, cup x y = cup y x,
      ∀ x y : X, iolComm x y,
      ∀ x y : X, iolDiv x y ].TFAE := by
  tfae_have 1 ↔ 6 := by
    rw [← satisfiesIdiv_iff_satisfiesAt X, satisfiesIdiv_iff]
    exact forall₂_congr fun x y ↦ (iolDiv_iff (x := x) (y := y)).symm
  tfae_have 5 ↔ 6 := forall₂_congr fun x y ↦ iolComm_iff_iolDiv x y
  tfae_have 5 ↔ 2 := forall₂_congr fun x y ↦ iolComm_iff_cap_eq_bCompl_imp
  tfae_have 5 ↔ 3 := forall₂_congr fun x y ↦ (iolComm_tfae x y).out 1 2
  tfae_have 5 ↔ 4 := forall₂_congr fun x y ↦ (iolComm_tfae x y).out 1 3
  tfae_finish

/-- Order-theoretic characterization of implicative Boolean algebras among implicative orthomodular
lattices via `cap` and `cup` bounds under $\le_L$. -/
theorem ioml_isBoolean_tfae_order (X : Type*) [ImplicativeOrthomodularLattice X] :
    [ SatisfiesAt X,
      ∀ x y : X, leL (cap x y) x,
      ∀ x y : X, leL x (cup x y) ].TFAE := by
  have h13 : SatisfiesAt X ↔ ∀ x y : X, cap x y = cap y x := (ioml_isBoolean_tfae X).out 1 3
  have h14 : SatisfiesAt X ↔ ∀ x y : X, cup x y = cup y x := (ioml_isBoolean_tfae X).out 1 4
  tfae_have 1 → 2 := by
    intro hat x y
    rw [h13.mp hat x y]
    exact (ioml_cap_leL_and_leL_cup y x).1
  tfae_have 2 → 1 := by
    intro hle
    refine h13.mpr (fun x y ↦ ?_)
    have h1 : leL (cap x y) (cap y x) :=
      ioml_leL_cap (ioml_cap_leL_and_leL_cup x y).1 (hle x y)
    have h2 : leL (cap y x) (cap x y) :=
      ioml_leL_cap (ioml_cap_leL_and_leL_cup y x).1 (hle y x)
    exact leL_antisymm h1 h2
  tfae_have 1 → 3 := by
    intro hat x y
    rw [h14.mp hat x y]
    exact (ioml_cap_leL_and_leL_cup y x).2
  tfae_have 3 → 1 := by
    intro hle
    refine h14.mpr (fun x y ↦ ?_)
    have h1 : leL (cup y x) (cup x y) :=
      ioml_cup_leL (ioml_cap_leL_and_leL_cup x y).2 (hle x y)
    have h2 : leL (cup x y) (cup y x) :=
      ioml_cup_leL (ioml_cap_leL_and_leL_cup y x).2 (hle y x)
    exact leL_antisymm h2 h1
  tfae_finish

/-- An implicative orthomodular lattice is an implicative Boolean algebra if and only if the BE
preorder $\le$ implies the lattice order $\le_L$. -/
theorem ioml_isBoolean_iff_le_imp_leL (X : Type*) [ImplicativeOrthomodularLattice X] :
    SatisfiesAt X ↔ ∀ x y : X, x ≤ y → leL x y := by
  constructor
  · intro hat x y hxy
    have hidiv := (satisfiesIdiv_iff X).mp ((satisfiesIdiv_iff_satisfiesAt X).mpr hat)
    have himp : imp x y = 1 := (le_iff_imp_eq_one x y).mp hxy
    rw [leL_iff_bCompl, ← hidiv x y, himp, bCompl_one, bCompl_def]
  · intro hle
    have h31 : (∀ x y : X, cap x y = cap y x) ↔ SatisfiesAt X := (ioml_isBoolean_tfae X).out 3 1
    refine h31.mp (fun x y ↦ ?_)
    have h1 : leL (cap x y) (cap y x) :=
      hle _ _ ((le_iff_imp_eq_one _ _).mpr (ioml_imp_cap_comm_eq_one x y))
    have h2 : leL (cap y x) (cap x y) :=
      hle _ _ ((le_iff_imp_eq_one _ _).mpr (ioml_imp_cap_comm_eq_one y x))
    exact leL_antisymm h1 h2

/-- In any implicative Boolean algebra, the three order relations $\le$, $\le_L$, and $\le_Q$
coincide. -/
theorem implicativeBoolean_orders_eq {X : Type*} [ImplicativeBooleanAlgebra X] (x y : X) :
    (x ≤ y ↔ leL x y) ∧ (leL x y ↔ leQ x y) := by
  let _ : ImplicativeOrthomodularLattice X := implicativeBooleanToIOML X
  have hat : SatisfiesAt X := (satisfiesAt_iff X).mpr ImplicativeBooleanAlgebra.imp_bCompl_imp_eq
  exact ⟨⟨(ioml_isBoolean_iff_le_imp_leL X).mp hat x y, le_of_leL⟩, ioml_leQ_iff_leL.symm⟩

end BooleanCharacterizations

/-! ### Implicative-Boolean center of an implicative orthomodular lattice -/

section Center

variable {X : Type*} [ImplicativeOrthomodularLattice X]

variable (X) in
/-- The implicative-Boolean center $\mathcal{CC}(X) = \{x \in X \mid \forall y \in X,\;
x \mathrel{\mathcal{C}} y\}$ of an implicative orthomodular lattice `X`. -/
def centerSet : Set X :=
  {x : X | ∀ y : X, iolComm x y}

variable (X) in
/-- Unfolded definition of `centerSet`. -/
lemma centerSet_def : centerSet X = {x : X | ∀ y : X, iolComm x y} := by
  rfl

/-- Membership characterization of `centerSet`. -/
@[simp, grind =]
lemma mem_centerSet_iff {x : X} : x ∈ centerSet X ↔ ∀ y : X, iolComm x y :=
  Iff.rfl

/-- Key inequality for closure of the center under implication: if $x \mathrel{\mathcal{C}} z$
and $y \mathrel{\mathcal{C}} z$, then
$x \to y \le_L ((x \to y) \to z^*) \to ((x \to y) \to z)^*$. -/
theorem leL_imp_comm_witness {x y z : X} (hx : iolComm x z) (hy : iolComm y z) :
    leL (imp x y) (imp (imp (imp x y) (bCompl z)) (bCompl (imp (imp x y) z))) := by
  have hx_le : leL (bCompl x) (imp x y) := by
    simpa only [bCompl_bCompl] using (iol_leL_imp (bCompl x) y).2
  have hy_le : leL y (imp x y) := (iol_leL_imp y x).1
  have hstep : ∀ w : X,
      leL (imp (imp (bCompl x) w) (bCompl (imp y w))) (bCompl (imp (imp x y) w)) := fun w ↦ by
    have h1 : leL (bCompl (imp (bCompl x) w)) (bCompl (imp (imp x y) w)) :=
      iol_leL_iff_bCompl.mp (iol_imp_leL_of_leL hx_le w).1
    have h2 : leL (bCompl (imp y w)) (bCompl (imp (imp x y) w)) :=
      iol_leL_iff_bCompl.mp (iol_imp_leL_of_leL hy_le w).1
    simpa only [bCompl_bCompl] using iol_oplus_leL h1 h2
  have hboth := iol_oplus_leL_oplus (hstep (bCompl z)) (hstep z)
  rw [bCompl_bCompl, invBE_imp_odot_imp_bCompl_comm] at hboth
  have hx' : imp (imp (bCompl x) (bCompl z)) (bCompl (imp (bCompl x) z)) = bCompl x :=
    iolComm_iff_imp_imp_bCompl.mp (iolComm_bCompl hx).2.1
  have hy' : imp (imp y (bCompl z)) (bCompl (imp y z)) = y :=
    iolComm_iff_imp_imp_bCompl.mp hy
  rwa [hx', hy', bCompl_bCompl] at hboth

variable (X) in
/-- The center $\mathcal{CC}(X)$ as an implicative subalgebra of `X`. -/
def centerSubalgebra : ImplicativeSubalgebra X where
  carrier := centerSet X
  zero_mem' := iolComm_zero_left
  one_mem' := iolComm_one_left
  imp_mem' x y hx hy z :=
    iolComm_iff_imp_imp_bCompl.mpr
      (leL_antisymm (iol_imp_imp_bCompl_leL (imp x y) z) (leL_imp_comm_witness (hx z) (hy z)))

/-- Membership characterization of `centerSubalgebra`. -/
@[simp, grind =]
lemma mem_centerSubalgebra_iff {x : X} : x ∈ centerSubalgebra X ↔ x ∈ centerSet X :=
  Iff.rfl

variable (X) in
/-- The center subalgebra $\mathcal{CC}(X)$ is an implicative Boolean subalgebra of `X`. -/
theorem centerSubalgebra_isImplicativeBoolean : (centerSubalgebra X).IsImplicativeBoolean := by
  rw [ImplicativeSubalgebra.isImplicativeBoolean_iff]
  intro x _ y hy
  have hyc : ∀ z : X, iolComm y z := mem_centerSet_iff.mp (mem_centerSubalgebra_iff.mp hy)
  have hdiv : iolDiv (bCompl y) x :=
    (iolComm_iff_iolDiv (bCompl y) x).mp (iolComm_bCompl (hyc x)).2.1
  calc imp (imp (bCompl y) x) y
      = imp (imp (bCompl y) x) (bCompl (bCompl y)) := by rw [bCompl_bCompl]
    _ = imp (bCompl y) (bCompl (imp (bCompl y) x)) := imp_bCompl_comm _ _
    _ = imp (bCompl y) (bCompl x) := iolDiv_iff.mp hdiv
    _ = imp x y := bCompl_imp_bCompl y x

/-- Canonical `ImplicativeBooleanAlgebra` instance on the center subalgebra $\mathcal{CC}(X)$. -/
instance instImplicativeBooleanAlgebraCenter :
    ImplicativeBooleanAlgebra (centerSubalgebra X) where
  imp_bCompl_imp_eq a b := by
    apply Subtype.ext
    rw [ImplicativeSubalgebra.coe_imp, ImplicativeSubalgebra.coe_imp,
      ImplicativeSubalgebra.coe_bCompl, ImplicativeSubalgebra.coe_imp]
    exact (ImplicativeSubalgebra.isImplicativeBoolean_iff (centerSubalgebra X)).mp
      (centerSubalgebra_isImplicativeBoolean X) a.1 a.2 b.1 b.2

variable (X) in
/-- Four-way characterization of implicative Boolean algebras via the center $\mathcal{CC}(X)$:
$X$ is implicative Boolean iff $\mathcal{CC}(X) = X$, iff every pair commutes, iff every pair is
divisible. -/
theorem ioml_isBoolean_iff_center_eq_univ :
    [ SatisfiesAt X,
      centerSet X = Set.univ,
      ∀ x y : X, iolComm x y,
      ∀ x y : X, iolDiv x y ].TFAE := by
  tfae_have 2 ↔ 3 := by
    simp only [Set.eq_univ_iff_forall, mem_centerSet_iff]
  tfae_have 1 ↔ 3 := (ioml_isBoolean_tfae X).out 1 5
  tfae_have 1 ↔ 4 := (ioml_isBoolean_tfae X).out 1 6
  tfae_finish

end Center

/-! ### Characterization of implicative orthomodular lattices via Boolean subalgebras -/

section BooleanSubalgebraCharacterization

section OrthoEightSubalgebra

variable {X : Type*} [ImplicativeOrthomodularLattice X]

private lemma ortho_imp_self_bCompl_imp {x y : X} :
    imp x (imp (bCompl x) y) = 1 :=
  (le_iff_imp_eq_one _ _).mp (le_of_leL (iol_leL_imp x y).2)

private lemma ortho_imp_bCompl_imp_bCompl {x y : X} :
    imp x (bCompl (imp (bCompl x) y)) = bCompl x :=
  (iolOrtho_iff.mp (iolOrtho_bCompl_of_leL (iol_leL_imp x y).2)).symm

private lemma ortho_imp_bCompl_right {x y : X} (h : iolOrtho x y) :
    imp x (bCompl y) = 1 :=
  (le_iff_imp_eq_one _ _).mp (le_of_leL (iolOrtho_iff_leL_bCompl.mp h))

private lemma ortho_imp_bCompl_imp_right_self {x y : X} :
    imp (imp (bCompl x) y) (bCompl y) = bCompl y := by
  rw [bCompl_imp_comm x y]
  exact ImplicativeBEAlgebra.imp_imp_self_left (bCompl y) x

private lemma ortho_imp_bCompl_bCompl_imp_right {x y : X} (h : iolOrtho x y) :
    imp (bCompl y) (bCompl (imp (bCompl x) y)) = bCompl x := by
  rw [bCompl_imp_comm x y]
  exact ioml_imp_bCompl_bCompl_imp (iolOrtho_symm h)

private lemma ortho_imp_bCompl_imp_bCompl_x {x y : X} :
    imp (bCompl (imp (bCompl x) y)) (bCompl x) = 1 := by
  rw [bCompl_imp_bCompl]
  exact ortho_imp_self_bCompl_imp

private lemma ortho_imp_bCompl_imp_bCompl_y {x y : X} :
    imp (bCompl (imp (bCompl x) y)) (bCompl y) = 1 := by
  rw [bCompl_imp_bCompl, bCompl_imp_comm x y]
  exact ortho_imp_self_bCompl_imp

private def orthoSubalgebra {x y : X} (h : iolOrtho x y) : ImplicativeSubalgebra X where
  carrier :=
    {0, x, y, imp (bCompl x) y, bCompl x, bCompl y, bCompl (imp (bCompl x) y), 1}
  zero_mem' := by simp
  one_mem' := by simp
  imp_mem' a b ha hb := by
    have hx : imp x y = bCompl x := (iolOrtho_iff.mp h).symm
    have hy : imp y x = bCompl y := (iolOrtho_iff.mp (iolOrtho_symm h)).symm
    have hx_ny : imp x (bCompl y) = 1 := ortho_imp_bCompl_right h
    have hy_nx : imp y (bCompl x) = 1 := ortho_imp_bCompl_right (iolOrtho_symm h)
    have hxy_b : imp (bCompl x) (bCompl y) = bCompl y := (iolOrtho_imp_bCompl_bCompl h).1
    have hyx_b : imp (bCompl y) (bCompl x) = bCompl x := (iolOrtho_imp_bCompl_bCompl h).2
    have hwx : imp (imp (bCompl x) y) x = bCompl y := ioml_imp_imp_bCompl_left h
    have hwy : imp (imp (bCompl x) y) y = bCompl x := ioml_imp_imp_bCompl_right h
    have hxnw : imp (bCompl x) (bCompl (imp (bCompl x) y)) = bCompl y :=
      ioml_imp_bCompl_bCompl_imp h
    have hynw : imp (bCompl y) (bCompl (imp (bCompl x) y)) = bCompl x :=
      ortho_imp_bCompl_bCompl_imp_right h
    have hxw : imp x (imp (bCompl x) y) = 1 := ortho_imp_self_bCompl_imp
    have hyw : imp y (imp (bCompl x) y) = 1 := by
      rw [bCompl_imp_comm x y]
      exact ortho_imp_self_bCompl_imp
    have hxnw' : imp x (bCompl (imp (bCompl x) y)) = bCompl x := ortho_imp_bCompl_imp_bCompl
    have hynw' : imp y (bCompl (imp (bCompl x) y)) = bCompl y := by
      rw [bCompl_imp_comm x y]
      exact ortho_imp_bCompl_imp_bCompl
    have hny_x : imp (bCompl y) x = imp (bCompl x) y := (bCompl_imp_comm x y).symm
    have hny_w : imp (bCompl y) (imp (bCompl x) y) = imp (bCompl x) y := by
      rw [bCompl_imp_comm x y, iol_imp_imp_eq_imp]
    have hnw_x : imp (bCompl (imp (bCompl x) y)) x = imp (bCompl x) y := by
      rw [bCompl_imp_comm, iol_imp_imp_eq_imp]
    have hnw_y : imp (bCompl (imp (bCompl x) y)) y = imp (bCompl x) y := by
      rw [bCompl_imp_comm, hny_w]
    have hnw_nx : imp (bCompl (imp (bCompl x) y)) (bCompl x) = 1 :=
      ortho_imp_bCompl_imp_bCompl_x
    have hnw_ny : imp (bCompl (imp (bCompl x) y)) (bCompl y) = 1 :=
      ortho_imp_bCompl_imp_bCompl_y
    have hw_ny : imp (imp (bCompl x) y) (bCompl y) = bCompl y :=
      ortho_imp_bCompl_imp_right_self
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb ⊢
    rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      simp [← bCompl_def, hx, hy, hx_ny, hy_nx, hxy_b, hyx_b, hwx, hwy, hxnw, hynw, hxw, hyw,
        hxnw', hynw', hny_x, hny_w, hnw_x, hnw_y, hnw_nx, hnw_ny, hw_ny]

private lemma mem_orthoSubalgebra_iff {x y a : X} (h : iolOrtho x y) :
    a ∈ orthoSubalgebra h ↔
      a ∈ ({0, x, y, imp (bCompl x) y, bCompl x, bCompl y,
        bCompl (imp (bCompl x) y), 1} : Set X) :=
  Iff.rfl

private lemma iolComm_of_mem_orthoSubalgebra {x y : X} (h : iolOrtho x y)
    {a b : X} (ha : a ∈ orthoSubalgebra h) (hb : b ∈ orthoSubalgebra h) :
    iolComm a b := by
  have hxy : iolComm x y := iolComm_of_iolOrtho h
  have hxw : iolComm x (imp (bCompl x) y) := iolComm_bCompl_imp_left x y
  have hyw : iolComm y (imp (bCompl x) y) := iolComm_bCompl_imp_right x y
  have hxy_all := iolComm_bCompl hxy
  have hxw_all := iolComm_bCompl hxw
  have hyw_all := iolComm_bCompl hyw
  rw [mem_orthoSubalgebra_iff] at ha hb
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
  rcases ha with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hb with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact iolComm_zero_left _
  · exact iolComm_zero_left _
  · exact iolComm_zero_left _
  · exact iolComm_zero_left _
  · exact iolComm_zero_left _
  · exact iolComm_zero_left _
  · exact iolComm_zero_left _
  · exact iolComm_zero_left _
  · exact iolComm_zero_right _
  · exact iolComm_self _
  · exact hxy
  · exact hxw
  · exact iolComm_bCompl_right _
  · exact hxy_all.1
  · exact hxw_all.1
  · exact iolComm_one_right _
  · exact iolComm_zero_right _
  · exact iolComm_symm hxy
  · exact iolComm_self _
  · exact hyw
  · exact iolComm_symm hxy_all.2.1
  · exact iolComm_bCompl_right _
  · exact hyw_all.1
  · exact iolComm_one_right _
  · exact iolComm_zero_right _
  · exact iolComm_symm hxw
  · exact iolComm_symm hyw
  · exact iolComm_self _
  · exact iolComm_symm hxw_all.2.1
  · exact iolComm_symm hyw_all.2.1
  · exact iolComm_bCompl_right _
  · exact iolComm_one_right _
  · exact iolComm_zero_right _
  · exact iolComm_bCompl_left _
  · exact hxy_all.2.1
  · exact hxw_all.2.1
  · exact iolComm_self _
  · exact hxy_all.2.2
  · exact hxw_all.2.2
  · exact iolComm_one_right _
  · exact iolComm_zero_right _
  · exact iolComm_symm hxy_all.1
  · exact iolComm_bCompl_left _
  · exact hyw_all.2.1
  · exact iolComm_symm hxy_all.2.2
  · exact iolComm_self _
  · exact hyw_all.2.2
  · exact iolComm_one_right _
  · exact iolComm_zero_right _
  · exact iolComm_symm hxw_all.1
  · exact iolComm_symm hyw_all.1
  · exact iolComm_bCompl_left _
  · exact iolComm_symm hxw_all.2.2
  · exact iolComm_symm hyw_all.2.2
  · exact iolComm_self _
  · exact iolComm_one_right _
  · exact iolComm_one_left _
  · exact iolComm_one_left _
  · exact iolComm_one_left _
  · exact iolComm_one_left _
  · exact iolComm_one_left _
  · exact iolComm_one_left _
  · exact iolComm_one_left _
  · exact iolComm_one_left _

private lemma orthoSubalgebra_isImplicativeBoolean {x y : X} (h : iolOrtho x y) :
    (orthoSubalgebra h).IsImplicativeBoolean := by
  rw [ImplicativeSubalgebra.isImplicativeBoolean_iff]
  intro a ha b hb
  have hnb : bCompl b ∈ orthoSubalgebra h := (orthoSubalgebra h).bCompl_mem hb
  have hdiv : iolDiv (bCompl b) a :=
    (iolComm_iff_iolDiv (bCompl b) a).mp (iolComm_of_mem_orthoSubalgebra h hnb ha)
  calc imp (imp (bCompl b) a) b
      = imp (imp (bCompl b) a) (bCompl (bCompl b)) := by rw [bCompl_bCompl]
    _ = imp (bCompl b) (bCompl (imp (bCompl b) a)) := imp_bCompl_comm _ _
    _ = imp (bCompl b) (bCompl a) := iolDiv_iff.mp hdiv
    _ = imp a b := bCompl_imp_bCompl b a

end OrthoEightSubalgebra

/-- Characterization of implicative orthomodular lattices via implicative Boolean subalgebras:
an implicative ortholattice is orthomodular if and only if every pair of orthogonal elements lies
in an implicative Boolean subalgebra. -/
theorem ioml_iff_ortho_mem_booleanSubalgebra {X : Type*} [ImplicativeOrtholattice X] :
    (∀ x y : X, cap x (imp y x) = x) ↔
      (∀ x y : X, iolOrtho x y →
        ∃ S : ImplicativeSubalgebra X, S.IsImplicativeBoolean ∧ x ∈ S ∧ y ∈ S) := by
  constructor
  · intro hiom x y hxy
    let _ : ImplicativeOrthomodularLattice X := ⟨hiom⟩
    refine ⟨orthoSubalgebra hxy, orthoSubalgebra_isImplicativeBoolean hxy, ?_, ?_⟩
    · rw [mem_orthoSubalgebra_iff]
      simp
    · rw [mem_orthoSubalgebra_iff]
      simp
  · intro h
    have h31 : (∀ x y : X, leL x y → y = cup y x) ↔ (∀ x y : X, cap x (imp y x) = x) :=
      ioml_tfae_order.out 3 1
    refine h31.mp (fun x y hxy ↦ ?_)
    rcases h x (bCompl y) (iolOrtho_bCompl_of_leL hxy) with ⟨S, hS, hx, hny⟩
    have hy : y ∈ S := by
      simpa only [bCompl_bCompl] using S.bCompl_mem hny
    let _ : ImplicativeBooleanAlgebra S :=
      { imp_bCompl_imp_eq := fun a b ↦ by
          apply Subtype.ext
          rw [ImplicativeSubalgebra.coe_imp, ImplicativeSubalgebra.coe_imp,
            ImplicativeSubalgebra.coe_bCompl, ImplicativeSubalgebra.coe_imp]
          exact (ImplicativeSubalgebra.isImplicativeBoolean_iff S).mp hS a.1 a.2 b.1 b.2 }
    let xS : S := ⟨x, hx⟩
    let yS : S := ⟨y, hy⟩
    have hxyS : leL xS yS := (ImplicativeSubalgebra.coe_leL_iff xS yS).mpr hxy
    have h13S : (∀ a b : S, cap a (imp b a) = a) ↔ (∀ a b : S, leL a b → b = cup b a) :=
      ioml_tfae_order.out 1 3
    have hcupS : yS = cup yS xS := h13S.mp implicativeBoolean_cap_imp_self xS yS hxyS
    have hcoe := congrArg Subtype.val hcupS
    simpa only [ImplicativeSubalgebra.coe_cup] using hcoe

end BooleanSubalgebraCharacterization

/-! ### Abelian monoid of Sasaki projections on the center -/

section CenterSasakiProjMonoid

/-- The set $\mathcal{SP}(\mathcal{CC}(X)) = \{\varphi_a \mid a \in \mathcal{CC}(X)\}$ of Sasaki
projections associated with elements of the implicative-Boolean center of an implicative
orthomodular lattice `X`. -/
@[ext]
structure CenterSasakiProj (X : Type*) [ImplicativeOrthomodularLattice X] where
  /-- The underlying self-map $X \to X$. -/
  toFun : X → X
  /-- Witness that `toFun` is the Sasaki projection of some central element. -/
  mem_center : ∃ a ∈ centerSet X, toFun = sasakiProj a

namespace CenterSasakiProj

variable {X : Type*} [ImplicativeOrthomodularLattice X]

/-- `FunLike` instance viewing each element of `CenterSasakiProj X` as a self-map `X → X`. -/
instance instFunLike : FunLike (CenterSasakiProj X) X X where
  coe f := f.toFun
  coe_injective _ _ h := CenterSasakiProj.ext h

/-- Construct the central Sasaki projection $\varphi_a$ for $a \in \mathcal{CC}(X)$. -/
def ofCenter (a : X) (ha : a ∈ centerSet X) : CenterSasakiProj X :=
  ⟨sasakiProj a, ⟨a, ha, rfl⟩⟩

/-- Underlying function of `ofCenter`. -/
@[simp]
lemma ofCenter_toFun (a : X) (ha : a ∈ centerSet X) :
    (ofCenter a ha).toFun = sasakiProj a := by
  rfl

/-- Evaluation of `ofCenter`. -/
@[simp]
lemma ofCenter_apply (a : X) (ha : a ∈ centerSet X) (x : X) :
    ofCenter a ha x = sasakiProj a x := by
  rfl

end CenterSasakiProj

/-- Commutative monoid structure on $\mathcal{SP}(\mathcal{CC}(X))$ with multiplication given by
function composition and identity $\varphi_1$. -/
instance instCommMonoidCenterSasakiProj {X : Type*} [ImplicativeOrthomodularLattice X] :
    CommMonoid (CenterSasakiProj X) where
  mul f g :=
    ⟨f.toFun ∘ g.toFun, by
      rcases f.mem_center with ⟨a, ha, hfa⟩
      rcases g.mem_center with ⟨b, hb, hgb⟩
      have hab : cap a b ∈ centerSet X :=
        mem_centerSubalgebra_iff.mp
          ((centerSubalgebra X).cap_mem
            (mem_centerSubalgebra_iff.mpr ha) (mem_centerSubalgebra_iff.mpr hb))
      refine ⟨cap a b, hab, ?_⟩
      rw [hfa, hgb]
      funext x
      have h12 : iolComm a b ↔
          (∀ y : X, sasakiProj a (sasakiProj b y) = sasakiProj (cap a b) y ∧
            sasakiProj b (sasakiProj a y) = sasakiProj (cap a b) y) :=
        (iolComm_sasakiProj_tfae a b).out 1 2
      exact (h12.mp (mem_centerSet_iff.mp ha b) x).1⟩
  one := ⟨sasakiProj (1 : X), ⟨1, mem_centerSet_iff.mpr iolComm_one_left, rfl⟩⟩
  mul_assoc _ _ _ := CenterSasakiProj.ext rfl
  one_mul f := CenterSasakiProj.ext <| funext fun x ↦ sasakiProj_one (f.toFun x)
  mul_one f := CenterSasakiProj.ext <| funext fun x ↦ congrArg f.toFun (sasakiProj_one x)
  mul_comm f g := CenterSasakiProj.ext <| by
    rcases f.mem_center with ⟨a, ha, hfa⟩
    rcases g.mem_center with ⟨b, hb, hgb⟩
    change f.toFun ∘ g.toFun = g.toFun ∘ f.toFun
    rw [hfa, hgb]
    exact sasakiProj_comp_comm_iff.mpr (mem_centerSet_iff.mp ha b)

namespace CenterSasakiProj

variable {X : Type*} [ImplicativeOrthomodularLattice X]

/-- The identity element of `CenterSasakiProj X` has underlying function $\varphi_1$. -/
@[simp]
lemma one_toFun : (1 : CenterSasakiProj X).toFun = sasakiProj (1 : X) := by
  rfl

/-- Multiplication in `CenterSasakiProj X` has underlying function given by composition. -/
@[simp]
lemma mul_toFun (f g : CenterSasakiProj X) : (f * g).toFun = f.toFun ∘ g.toFun := by
  rfl

/-- Pointwise evaluation of the identity in `CenterSasakiProj X`. -/
@[simp]
lemma one_apply (x : X) : (1 : CenterSasakiProj X) x = x :=
  sasakiProj_one x

/-- Pointwise evaluation of multiplication in `CenterSasakiProj X`. -/
@[simp]
lemma mul_apply (f g : CenterSasakiProj X) (x : X) : (f * g) x = f (g x) := by
  rfl

/-- Compatibility of `ofCenter` with `1`. -/
@[simp]
lemma ofCenter_one : ofCenter (1 : X) (mem_centerSet_iff.mpr iolComm_one_left) = 1 := by
  rfl

/-- Compatibility of `ofCenter` with multiplication:
$\varphi_a \circ \varphi_b = \varphi_{a \Cap b}$ for $a, b \in \mathcal{CC}(X)$. -/
@[simp]
lemma ofCenter_mul (a b : X) (ha : a ∈ centerSet X) (hb : b ∈ centerSet X) :
    ofCenter a ha * ofCenter b hb =
      ofCenter (cap a b)
        (mem_centerSubalgebra_iff.mp
          ((centerSubalgebra X).cap_mem
            (mem_centerSubalgebra_iff.mpr ha) (mem_centerSubalgebra_iff.mpr hb))) := by
  ext x
  have h12 : iolComm a b ↔
      (∀ y : X, sasakiProj a (sasakiProj b y) = sasakiProj (cap a b) y ∧
        sasakiProj b (sasakiProj a y) = sasakiProj (cap a b) y) :=
    (iolComm_sasakiProj_tfae a b).out 1 2
  exact (h12.mp (mem_centerSet_iff.mp ha b) x).1

end CenterSasakiProj

end CenterSasakiProjMonoid

attribute [nolint defsWithUnderscore]
  iolDiv instDecidableIolDiv implicativeBooleanToIOML centerSet centerSubalgebra
  instImplicativeBooleanAlgebraCenter CenterSasakiProj.toFun CenterSasakiProj.instFunLike
  CenterSasakiProj.ofCenter instCommMonoidCenterSasakiProj

end Papers.arxiv_2503_01848

end
