module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marzia Mazzotta, Paola Stefanelli,
   Magdalena Wiertel, "Quasi racks, quasi bijective and quasi non-degenerate set-theoretic
   solutions of the Yang-Baxter equation", arXiv:2512.04215 (v2),
   https://arxiv.org/abs/2512.04215, DOI: https://doi.org/10.1142/s0219498827501982. Original
   paper copyright (c) 2026 Marzia Mazzotta, Paola Stefanelli, Magdalena Wiertel, licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Algebra.YangBaxter.StrongSemilattice
public import PaperLib.GroupTheory.Semigroup.RelativeInverse

/-!
# Core Definitions: Quasi Solutions, Quasi Racks, Derived Operations, and Structural Conditions

This module formalizes the core definitions and immediate algebraic API introduced in Sections 2
and 3 of Mazzotta, Stefanelli, and Wiertel, *Quasi racks, quasi bijective and quasi
non-degenerate set-theoretic solutions of the Yang--Baxter equation* (`arXiv:2512.04215v2`).

## Main declarations

- `Papers.arxiv_2512_04215.IsQuasiBijective`: quasi bijective set-theoretic YBE solutions.
- `Papers.arxiv_2512_04215.IsQuasiLeftNondegenerate`,
  `Papers.arxiv_2512_04215.IsQuasiRightNondegenerate`,
  `Papers.arxiv_2512_04215.IsQuasiNondegenerate`: quasi left, right, and two-sided
  non-degenerate set-theoretic YBE solutions and their commuting-idempotent APIs.
- `Papers.arxiv_2512_04215.QuasiRack`, `Papers.arxiv_2512_04215.QuasiQuandle`,
  `Papers.arxiv_2512_04215.RightShelf`, `Papers.arxiv_2512_04215.RightQuasiRack`:
  left and right quasi racks and quasi quandles, canonical instances from `Rack` and `Quandle`,
  derived maps `QuasiRack.derivedMap` and `RightQuasiRack.derivedMap`, and conditions
  `QuasiRack.CondStar` ($\ast$), `QuasiRack.CondDoubleStar` ($\ast\ast$), and
  `QuasiRack.CondTripleStar` ($\ast\ast\ast$).
- `Papers.arxiv_2512_04215.derivedShelfOp`, `Papers.arxiv_2512_04215.CondA`,
  `Papers.arxiv_2512_04215.CondB`, `Papers.arxiv_2512_04215.CondC`,
  `Papers.arxiv_2512_04215.IsQuasiLeftRegularY1`: derived binary operation
  $x \triangleright_r y = \lambda_x(\rho_{\lambda_y^-(x)}(y))$ and structural conditions (A), (B),
  (C) of Section 3.

## Source correspondence

- `arXiv:2512.04215v2`, Section 2 (lines 553–830):
  - Definition 2.1 (lines 553–558): `IsQuasiBijective`.
  - Definition 2.3 (lines 570–591) & line 616:
    `IsQuasiLeftNondegenerate`, `IsQuasiRightNondegenerate`, `IsQuasiNondegenerate`,
    `IsQuasiLeftNondegenerate.comm_relInv`, `IsQuasiLeftNondegenerate.comm_relIdem`,
    `IsQuasiRightNondegenerate.comm_relInv`, `IsQuasiRightNondegenerate.comm_relIdem`.
  - Definition 2.8 (lines 646–659) & Lemma 2.23 (lines 1202–1217): `QuasiRack`, `QuasiQuandle`,
    `QuasiRack.relIdem_leftMul_comp`, `RightShelf`, `RightQuasiRack`.
  - Definition 2.14 (lines 824–830) & lines
    320–324: `QuasiRack.derivedMap`, `QuasiRack.CondStar`, `QuasiRack.CondDoubleStar`,
    `QuasiRack.CondTripleStar`, `QuasiRack.derivedMap_quasiNondegenerate_of_isYBESolution`.
- `arXiv:2512.04215v2`, Section 3 (lines 1351–1570):
  - Derived binary operation (line 1354): `derivedShelfOp`, `derivedShelfOp_eq_invFun`.
  - Conditions (A), (B), (C) (lines 1405, 1432, 1578) & Remark 3.4:
    `CondA`, `CondB`, `CondC`, `IsQuasiLeftRegularY1`.

## Formalization Notes

None.
-/

public section

open scoped Quandles

namespace Papers.arxiv_2512_04215

open YangBaxter

/-! ### 1. Quasi Bijective and Quasi Non-Degenerate Solutions -/

section QuasiSolutions
variable {X : Type*}

/-- A map $r : X \times X \to X \times X$ is *left non-degenerate* if every left component map
$\lambda_x$ is bijective. -/
@[expose] def IsLeftNondegenerate (r : X × X → X × X) : Prop :=
  ∀ x : X, Function.Bijective (ybeLeft r x)

lemma isLeftNondegenerate_def (r : X × X → X × X) :
    IsLeftNondegenerate r = ∀ x : X, Function.Bijective (ybeLeft r x) := by rfl

@[simp, grind =] lemma isLeftNondegenerate_iff (r : X × X → X × X) :
    IsLeftNondegenerate r ↔ ∀ x : X, Function.Bijective (ybeLeft r x) := by rfl

/-- A map $r : X \times X \to X \times X$ is *right non-degenerate* if every right component map
$\rho_y$ is bijective. -/
@[expose] def IsRightNondegenerate (r : X × X → X × X) : Prop :=
  ∀ y : X, Function.Bijective (ybeRight r y)

lemma isRightNondegenerate_def (r : X × X → X × X) :
    IsRightNondegenerate r = ∀ y : X, Function.Bijective (ybeRight r y) := by rfl

@[simp, grind =] lemma isRightNondegenerate_iff (r : X × X → X × X) :
    IsRightNondegenerate r ↔ ∀ y : X, Function.Bijective (ybeRight r y) := by rfl

/-- A set-theoretic YBE solution $r$ is *quasi bijective* if it admits a commuting relative inverse
$r'$ that is itself a set-theoretic YBE solution. -/
def IsQuasiBijective (r : X × X → X × X) : Prop :=
  IsYBESolution r ∧ ∃ r' : X × X → X × X, IsYBESolution r' ∧ Function.IsRelInv r r'

lemma isQuasiBijective_def (r : X × X → X × X) :
    IsQuasiBijective r =
      (IsYBESolution r ∧ ∃ r' : X × X → X × X, IsYBESolution r' ∧ Function.IsRelInv r r') := by rfl

@[simp, grind =] lemma isQuasiBijective_iff (r : X × X → X × X) :
    IsQuasiBijective r ↔
      IsYBESolution r ∧ ∃ r' : X × X → X × X, IsYBESolution r' ∧ Function.IsRelInv r r' := by rfl

/-- A set-theoretic YBE solution $r$ is *quasi left non-degenerate* if each $\lambda_x$ admits a
commuting relative inverse whose idempotent $\lambda_x^0$ commutes with every $\lambda_y$
(Definition 2.3(1)). -/
def IsQuasiLeftNondegenerate (r : X × X → X × X) : Prop :=
  IsYBESolution r ∧
    (∀ x : X, Function.HasRelInv (ybeLeft r x)) ∧
    (∀ x y : X,
      Function.relIdem (ybeLeft r x) ∘ ybeLeft r y =
        ybeLeft r y ∘ Function.relIdem (ybeLeft r x))

lemma isQuasiLeftNondegenerate_def (r : X × X → X × X) :
    IsQuasiLeftNondegenerate r =
      (IsYBESolution r ∧
        (∀ x : X, Function.HasRelInv (ybeLeft r x)) ∧
        (∀ x y : X,
          Function.relIdem (ybeLeft r x) ∘ ybeLeft r y =
            ybeLeft r y ∘ Function.relIdem (ybeLeft r x))) := by rfl

@[simp, grind =] lemma isQuasiLeftNondegenerate_iff (r : X × X → X × X) :
    IsQuasiLeftNondegenerate r ↔
      IsYBESolution r ∧
        (∀ x : X, Function.HasRelInv (ybeLeft r x)) ∧
        (∀ x y : X,
          Function.relIdem (ybeLeft r x) ∘ ybeLeft r y =
            ybeLeft r y ∘ Function.relIdem (ybeLeft r x)) := by rfl

/-- A set-theoretic YBE solution $r$ is *quasi right non-degenerate* if each $\rho_x$ admits a
commuting relative inverse whose idempotent $\rho_x^0$ commutes with every $\rho_y$
(Definition 2.3(2)). -/
def IsQuasiRightNondegenerate (r : X × X → X × X) : Prop :=
  IsYBESolution r ∧
    (∀ x : X, Function.HasRelInv (ybeRight r x)) ∧
    (∀ x y : X,
      Function.relIdem (ybeRight r x) ∘ ybeRight r y =
        ybeRight r y ∘ Function.relIdem (ybeRight r x))

lemma isQuasiRightNondegenerate_def (r : X × X → X × X) :
    IsQuasiRightNondegenerate r =
      (IsYBESolution r ∧
        (∀ x : X, Function.HasRelInv (ybeRight r x)) ∧
        (∀ x y : X,
          Function.relIdem (ybeRight r x) ∘ ybeRight r y =
            ybeRight r y ∘ Function.relIdem (ybeRight r x))) := by rfl

@[simp, grind =] lemma isQuasiRightNondegenerate_iff (r : X × X → X × X) :
    IsQuasiRightNondegenerate r ↔
      IsYBESolution r ∧
        (∀ x : X, Function.HasRelInv (ybeRight r x)) ∧
        (∀ x y : X,
          Function.relIdem (ybeRight r x) ∘ ybeRight r y =
            ybeRight r y ∘ Function.relIdem (ybeRight r x)) := by rfl

/-- A set-theoretic YBE solution $r$ is *quasi non-degenerate* if it is both quasi left and quasi
right non-degenerate (Definition 2.3(3)). -/
def IsQuasiNondegenerate (r : X × X → X × X) : Prop :=
  IsQuasiLeftNondegenerate r ∧ IsQuasiRightNondegenerate r

lemma isQuasiNondegenerate_def (r : X × X → X × X) :
    IsQuasiNondegenerate r = (IsQuasiLeftNondegenerate r ∧ IsQuasiRightNondegenerate r) := by rfl

@[simp, grind =] lemma isQuasiNondegenerate_iff (r : X × X → X × X) :
    IsQuasiNondegenerate r ↔ IsQuasiLeftNondegenerate r ∧ IsQuasiRightNondegenerate r := by rfl

namespace IsQuasiLeftNondegenerate
variable {r : X × X → X × X}

/-- Underlying YBE solution proof from `IsQuasiLeftNondegenerate`. -/
theorem isYBESolution (h : IsQuasiLeftNondegenerate r) : IsYBESolution r := h.1

/-- Every $\lambda_x$ admits a commuting relative inverse in a quasi left non-degenerate
solution. -/
theorem hasRelInv_ybeLeft (h : IsQuasiLeftNondegenerate r) (x : X) :
    Function.HasRelInv (ybeLeft r x) := h.2.1 x

/-- In a quasi left non-degenerate solution, $\lambda_x^0$ commutes with $\lambda_y$. -/
theorem comm_ybeLeft (h : IsQuasiLeftNondegenerate r) (x y : X) :
    Function.relIdem (ybeLeft r x) ∘ ybeLeft r y =
      ybeLeft r y ∘ Function.relIdem (ybeLeft r x) := h.2.2 x y

/-- In a quasi left non-degenerate solution, $\lambda_x^0$ commutes with $\lambda_y^-$. -/
theorem comm_relInv (h : IsQuasiLeftNondegenerate r) (x y : X) :
    Function.relIdem (ybeLeft r x) ∘ Function.relInv (ybeLeft r y) =
      Function.relInv (ybeLeft r y) ∘ Function.relIdem (ybeLeft r x) :=
  ((h.2.1 y).comm_relInv_of_comm (h.2.2 x y).symm).symm

/-- In a quasi left non-degenerate solution, $\lambda_x^0$ commutes with $\lambda_y^0$. -/
theorem comm_relIdem (h : IsQuasiLeftNondegenerate r) (x y : X) :
    Function.relIdem (ybeLeft r x) ∘ Function.relIdem (ybeLeft r y) =
      Function.relIdem (ybeLeft r y) ∘ Function.relIdem (ybeLeft r x) :=
  ((h.2.1 y).comm_relIdem_of_comm (h.2.2 x y).symm).symm

/-- In a quasi left non-degenerate solution, $\lambda_x \circ \lambda_y$ has a commuting relative
inverse. -/
theorem hasRelInv_comp (h : IsQuasiLeftNondegenerate r) (x y : X) :
    Function.HasRelInv (ybeLeft r x ∘ ybeLeft r y) :=
  ⟨_, ((h.2.1 x).comp_of_comm_relIdem (h.2.1 y) (h.2.2 x y) (h.2.2 y x)).1⟩

/-- In a quasi left non-degenerate solution,
$(\lambda_x \circ \lambda_y)^- = \lambda_y^- \circ \lambda_x^-$. -/
theorem relInv_comp (h : IsQuasiLeftNondegenerate r) (x y : X) :
    Function.relInv (ybeLeft r x ∘ ybeLeft r y) =
      Function.relInv (ybeLeft r y) ∘ Function.relInv (ybeLeft r x) :=
  ((h.2.1 x).comp_of_comm_relIdem (h.2.1 y) (h.2.2 x y) (h.2.2 y x)).2.1

/-- In a quasi left non-degenerate solution,
$(\lambda_x \circ \lambda_y)^0 = \lambda_x^0 \circ \lambda_y^0$. -/
theorem relIdem_comp (h : IsQuasiLeftNondegenerate r) (x y : X) :
    Function.relIdem (ybeLeft r x ∘ ybeLeft r y) =
      Function.relIdem (ybeLeft r x) ∘ Function.relIdem (ybeLeft r y) :=
  ((h.2.1 x).comp_of_comm_relIdem (h.2.1 y) (h.2.2 x y) (h.2.2 y x)).2.2

end IsQuasiLeftNondegenerate

namespace IsQuasiRightNondegenerate
variable {r : X × X → X × X}

/-- Underlying YBE solution proof from `IsQuasiRightNondegenerate`. -/
theorem isYBESolution (h : IsQuasiRightNondegenerate r) : IsYBESolution r := h.1

/-- Every $\rho_x$ admits a commuting relative inverse in a quasi right non-degenerate solution. -/
theorem hasRelInv_ybeRight (h : IsQuasiRightNondegenerate r) (x : X) :
    Function.HasRelInv (ybeRight r x) := h.2.1 x

/-- In a quasi right non-degenerate solution, $\rho_x^0$ commutes with $\rho_y$. -/
theorem comm_ybeRight (h : IsQuasiRightNondegenerate r) (x y : X) :
    Function.relIdem (ybeRight r x) ∘ ybeRight r y =
      ybeRight r y ∘ Function.relIdem (ybeRight r x) := h.2.2 x y

/-- In a quasi right non-degenerate solution, $\rho_x^0$ commutes with $\rho_y^-$. -/
theorem comm_relInv (h : IsQuasiRightNondegenerate r) (x y : X) :
    Function.relIdem (ybeRight r x) ∘ Function.relInv (ybeRight r y) =
      Function.relInv (ybeRight r y) ∘ Function.relIdem (ybeRight r x) :=
  ((h.2.1 y).comm_relInv_of_comm (h.2.2 x y).symm).symm

/-- In a quasi right non-degenerate solution, $\rho_x^0$ commutes with $\rho_y^0$. -/
theorem comm_relIdem (h : IsQuasiRightNondegenerate r) (x y : X) :
    Function.relIdem (ybeRight r x) ∘ Function.relIdem (ybeRight r y) =
      Function.relIdem (ybeRight r y) ∘ Function.relIdem (ybeRight r x) :=
  ((h.2.1 y).comm_relIdem_of_comm (h.2.2 x y).symm).symm

/-- In a quasi right non-degenerate solution, $\rho_x \circ \rho_y$ has a commuting relative
inverse. -/
theorem hasRelInv_comp (h : IsQuasiRightNondegenerate r) (x y : X) :
    Function.HasRelInv (ybeRight r x ∘ ybeRight r y) :=
  ⟨_, ((h.2.1 x).comp_of_comm_relIdem (h.2.1 y) (h.2.2 x y) (h.2.2 y x)).1⟩

/-- In a quasi right non-degenerate solution,
$(\rho_x \circ \rho_y)^- = \rho_y^- \circ \rho_x^-$. -/
theorem relInv_comp (h : IsQuasiRightNondegenerate r) (x y : X) :
    Function.relInv (ybeRight r x ∘ ybeRight r y) =
      Function.relInv (ybeRight r y) ∘ Function.relInv (ybeRight r x) :=
  ((h.2.1 x).comp_of_comm_relIdem (h.2.1 y) (h.2.2 x y) (h.2.2 y x)).2.1

/-- In a quasi right non-degenerate solution,
$(\rho_x \circ \rho_y)^0 = \rho_x^0 \circ \rho_y^0$. -/
theorem relIdem_comp (h : IsQuasiRightNondegenerate r) (x y : X) :
    Function.relIdem (ybeRight r x ∘ ybeRight r y) =
      Function.relIdem (ybeRight r x) ∘ Function.relIdem (ybeRight r y) :=
  ((h.2.1 x).comp_of_comm_relIdem (h.2.1 y) (h.2.2 x y) (h.2.2 y x)).2.2

end IsQuasiRightNondegenerate

end QuasiSolutions

/-! ### 2. Quasi Racks, Quasi Quandles, Right Quasi Racks, and Derived Maps -/

/-- A *quasi rack* is a left shelf $(X, \triangleright)$ in which every left multiplication $L_x$
admits a commuting relative inverse $L_x^-$ whose associated idempotent $L_x^0 = L_x \circ L_x^-$
commutes with every $L_y$. -/
class QuasiRack (X : Type*) extends Shelf X where
  /-- Commuting relative inverse $L_x^-$ of the left multiplication $L_x$. -/
  leftMulInv : X → X → X
  /-- Verification that `leftMulInv x` is a commuting relative inverse of `Shelf.leftMul x`. -/
  isRelInv_leftMul : ∀ x : X, Function.IsRelInv (Shelf.leftMul x) (leftMulInv x)
  /-- Commutativity of $L_x^0 = L_x \circ L_x^-$ with every $L_y$. -/
  leftMulIdem_comm : ∀ x y : X,
    (Shelf.leftMul x ∘ leftMulInv x) ∘ Shelf.leftMul y =
      Shelf.leftMul y ∘ (Shelf.leftMul x ∘ leftMulInv x)

namespace QuasiRack
section BasicAPI
variable {X : Type*} [QuasiRack X]

/-- The idempotent endofunction $L_x^0 = L_x \circ L_x^-$ of an element $x$ in a quasi rack. -/
def leftMulIdem (x : X) : X → X := Shelf.leftMul x ∘ QuasiRack.leftMulInv x

lemma leftMulIdem_def (x : X) :
    leftMulIdem x = Shelf.leftMul x ∘ QuasiRack.leftMulInv x := by rfl

@[simp, grind =] lemma leftMulIdem_apply (x y : X) :
    leftMulIdem x y = x ◃ QuasiRack.leftMulInv x y := by rfl

/-- Every left multiplication in a quasi rack admits a commuting relative inverse. -/
theorem hasRelInv_leftMul (x : X) : Function.HasRelInv (Shelf.leftMul x) :=
  ⟨QuasiRack.leftMulInv x, QuasiRack.isRelInv_leftMul x⟩

/-- `QuasiRack.leftMulInv x` coincides with `Function.relInv (Shelf.leftMul x)`. -/
theorem leftMulInv_eq_relInv (x : X) :
    QuasiRack.leftMulInv x = Function.relInv (Shelf.leftMul x) :=
  (QuasiRack.isRelInv_leftMul x).eq_relInv

/-- `QuasiRack.leftMulIdem x` coincides with `Function.relIdem (Shelf.leftMul x)`. -/
theorem leftMulIdem_eq_relIdem (x : X) :
    leftMulIdem x = Function.relIdem (Shelf.leftMul x) :=
  (QuasiRack.isRelInv_leftMul x).comp_eq_relIdem

/-- $L_x^0 = L_x^- \circ L_x$ in a quasi rack. -/
theorem leftMulIdem_eq_inv_comp (x : X) :
    leftMulIdem x = QuasiRack.leftMulInv x ∘ Shelf.leftMul x :=
  (QuasiRack.isRelInv_leftMul x).2.2

/-- $L_x \circ L_x^0 = L_x$ in a quasi rack. -/
theorem leftMul_comp_idem (x : X) : Shelf.leftMul x ∘ leftMulIdem x = Shelf.leftMul x := by
  rw [leftMulIdem_eq_relIdem]; exact (hasRelInv_leftMul x).comp_relIdem

/-- $L_x^0 \circ L_x = L_x$ in a quasi rack. -/
theorem idem_comp_leftMul (x : X) : leftMulIdem x ∘ Shelf.leftMul x = Shelf.leftMul x :=
  (QuasiRack.isRelInv_leftMul x).1

/-- $L_x^- \circ L_x^0 = L_x^-$ in a quasi rack. -/
theorem leftMulInv_comp_idem (x : X) :
    QuasiRack.leftMulInv x ∘ leftMulIdem x = QuasiRack.leftMulInv x :=
  (QuasiRack.isRelInv_leftMul x).2.1

/-- $L_x^0 \circ L_x^- = L_x^-$ in a quasi rack. -/
theorem idem_comp_leftMulInv (x : X) :
    leftMulIdem x ∘ QuasiRack.leftMulInv x = QuasiRack.leftMulInv x := by
  rw [leftMulIdem_eq_inv_comp]; exact (QuasiRack.isRelInv_leftMul x).2.1

/-- $L_x^0 \circ L_x^0 = L_x^0$ in a quasi rack. -/
theorem leftMulIdem_idem (x : X) : leftMulIdem x ∘ leftMulIdem x = leftMulIdem x := by
  rw [leftMulIdem_eq_relIdem]; exact (hasRelInv_leftMul x).relIdem_idem

/-- $L_x^0 \circ L_y = L_y \circ L_x^0$ in a quasi rack. -/
theorem leftMulIdem_comm_leftMul (x y : X) :
    leftMulIdem x ∘ Shelf.leftMul y = Shelf.leftMul y ∘ leftMulIdem x :=
  QuasiRack.leftMulIdem_comm x y

/-- $L_x^0 \circ L_y^- = L_y^- \circ L_x^0$ in a quasi rack. -/
theorem leftMulIdem_comm_inv (x y : X) :
    leftMulIdem x ∘ QuasiRack.leftMulInv y = QuasiRack.leftMulInv y ∘ leftMulIdem x := by
  rw [leftMulInv_eq_relInv, leftMulIdem_def]
  exact ((hasRelInv_leftMul y).comm_relInv_of_comm (QuasiRack.leftMulIdem_comm x y).symm).symm

/-- $L_x^0 \circ L_y^0 = L_y^0 \circ L_x^0$ in a quasi rack. -/
theorem leftMulIdem_comm_idem (x y : X) :
    leftMulIdem x ∘ leftMulIdem y = leftMulIdem y ∘ leftMulIdem x := by
  rw [leftMulIdem_eq_relIdem y, leftMulIdem_def x]
  exact ((hasRelInv_leftMul y).comm_relIdem_of_comm (QuasiRack.leftMulIdem_comm x y).symm).symm

/-- $(L_x \circ L_y)^- = L_y^- \circ L_x^-$ in a quasi rack. -/
theorem relInv_leftMul_comp (x y : X) :
    Function.relInv (Shelf.leftMul x ∘ Shelf.leftMul y) =
      QuasiRack.leftMulInv y ∘ QuasiRack.leftMulInv x := by
  rw [leftMulInv_eq_relInv, leftMulInv_eq_relInv]
  exact ((hasRelInv_leftMul x).comp_of_comm_relIdem (hasRelInv_leftMul y)
    (by rw [← leftMulIdem_eq_relIdem]; exact QuasiRack.leftMulIdem_comm x y)
    (by rw [← leftMulIdem_eq_relIdem]; exact QuasiRack.leftMulIdem_comm y x)).2.1

/-- $(L_x \circ L_y)^0 = L_x^0 \circ L_y^0$ in a quasi rack. -/
theorem relIdem_leftMul_comp (x y : X) :
    Function.relIdem (Shelf.leftMul x ∘ Shelf.leftMul y) = leftMulIdem x ∘ leftMulIdem y := by
  rw [leftMulIdem_eq_relIdem, leftMulIdem_eq_relIdem]
  exact ((hasRelInv_leftMul x).comp_of_comm_relIdem (hasRelInv_leftMul y)
    (by rw [← leftMulIdem_eq_relIdem]; exact QuasiRack.leftMulIdem_comm x y)
    (by rw [← leftMulIdem_eq_relIdem]; exact QuasiRack.leftMulIdem_comm y x)).2.2

end BasicAPI

section DerivedAndConds
variable (X : Type*) [QuasiRack X]

/-- The derived map $r_\triangleright(x, y) = (L_x^0(y), y \triangleright x)$ associated with a
quasi rack $X$. -/
def derivedMap (p : X × X) : X × X := (leftMulIdem p.1 p.2, p.2 ◃ p.1)

lemma derivedMap_def (p : X × X) : derivedMap X p = (leftMulIdem p.1 p.2, p.2 ◃ p.1) := by rfl

/-- Condition ($\ast$): $L_{x \triangleright y}^0 = L_x^0 \circ L_y^0$ for all $x, y \in X$. -/
def CondStar : Prop := ∀ x y : X, leftMulIdem (x ◃ y) = leftMulIdem x ∘ leftMulIdem y

lemma condStar_def :
    CondStar X = ∀ x y : X, leftMulIdem (x ◃ y) = leftMulIdem x ∘ leftMulIdem y := by rfl

@[simp, grind =] lemma condStar_iff :
    CondStar X ↔ ∀ x y : X, leftMulIdem (x ◃ y) = leftMulIdem x ∘ leftMulIdem y := by rfl

/-- Condition ($\ast\ast$): $y \triangleright x = L_x^0(y) \triangleright x$ for all
$x, y \in X$. -/
def CondDoubleStar : Prop := ∀ x y : X, y ◃ x = (leftMulIdem x y) ◃ x

lemma condDoubleStar_def :
    CondDoubleStar X = ∀ x y : X, y ◃ x = (leftMulIdem x y) ◃ x := by rfl

@[simp, grind =] lemma condDoubleStar_iff :
    CondDoubleStar X ↔ ∀ x y : X, y ◃ x = (leftMulIdem x y) ◃ x := by rfl

/-- Condition ($\ast\ast\ast$): $L_x^0(x) = x$ for all $x \in X$. -/
def CondTripleStar : Prop := ∀ x : X, leftMulIdem x x = x

lemma condTripleStar_def : CondTripleStar X = ∀ x : X, leftMulIdem x x = x := by rfl

@[simp, grind =] lemma condTripleStar_iff : CondTripleStar X ↔ ∀ x : X, leftMulIdem x x = x :=
  by rfl

end DerivedAndConds

section DerivedAPI
variable {X : Type*} [QuasiRack X]

@[simp, grind =] lemma derivedMap_apply (x y : X) :
    derivedMap X (x, y) = (leftMulIdem x y, y ◃ x) := by rfl

/-- Left component maps of `QuasiRack.derivedMap X` are the idempotents $L_x^0$. -/
@[simp, grind =] theorem ybeLeft_derivedMap (x : X) :
    ybeLeft (derivedMap X) x = leftMulIdem x := by rfl

/-- Right component maps of `QuasiRack.derivedMap X` are the left multiplications $L_y$. -/
@[simp, grind =] theorem ybeRight_derivedMap (y : X) :
    ybeRight (derivedMap X) y = Shelf.leftMul y := by rfl

/-- Whenever the derived map `QuasiRack.derivedMap X` satisfies the YBE, it is automatically quasi
non-degenerate. -/
theorem derivedMap_quasiNondegenerate_of_isYBESolution
    (hYBE : IsYBESolution (derivedMap X)) :
    IsQuasiNondegenerate (derivedMap X) := by
  refine ⟨⟨hYBE, fun x ↦ ?_, fun x y ↦ ?_⟩, ⟨hYBE, fun x ↦ ?_, fun x y ↦ ?_⟩⟩
  · rw [ybeLeft_derivedMap]
    exact ⟨leftMulIdem x, Function.IsRelInv.of_idem (leftMulIdem_idem x)⟩
  · rw [ybeLeft_derivedMap, ybeLeft_derivedMap, leftMulIdem_eq_relIdem,
      (hasRelInv_leftMul x).relIdem_relIdem, ← leftMulIdem_eq_relIdem]
    exact leftMulIdem_comm_idem x y
  · rw [ybeRight_derivedMap]; exact hasRelInv_leftMul x
  · rw [ybeRight_derivedMap, ybeRight_derivedMap, ← leftMulIdem_eq_relIdem]
    exact QuasiRack.leftMulIdem_comm x y

end DerivedAPI
end QuasiRack

/-- Every rack is canonically a quasi rack with `leftMulInv := Rack.invAct` and idempotents `id`. -/
instance (priority := 100) instQuasiRackOfRack {X : Type*} [Rack X] : QuasiRack X where
  leftMulInv := Rack.invAct
  isRelInv_leftMul x :=
    ⟨funext fun y ↦ by simp only [Function.comp_apply, Shelf.leftMul_apply, Rack.invAct_act_eq],
      funext fun y ↦ by simp only [Function.comp_apply, Shelf.leftMul_apply, Rack.act_invAct_eq],
      funext fun y ↦ by
        simp only [Function.comp_apply, Shelf.leftMul_apply, Rack.act_invAct_eq,
          Rack.invAct_act_eq]⟩
  leftMulIdem_comm x y := funext fun z ↦ by
    simp only [Function.comp_apply, Shelf.leftMul_apply, Rack.act_invAct_eq]

/-- In a rack viewed as a quasi rack, every idempotent `QuasiRack.leftMulIdem x` is `id`. -/
@[simp, grind =] theorem QuasiRack.leftMulIdem_eq_id_of_rack {X : Type*} [Rack X] (x : X) :
    QuasiRack.leftMulIdem x = id := funext fun y ↦ Rack.act_invAct_eq x y

/-- A *quasi quandle* is a quasi rack satisfying $x \triangleright x = x$. -/
class QuasiQuandle (X : Type*) extends QuasiRack X where
  /-- Idempotency axiom $x \triangleright x = x$ for every $x \in X$. -/
  fix : ∀ x : X, x ◃ x = x

/-- Every quandle is canonically a quasi quandle. -/
instance (priority := 100) instQuasiQuandleOfQuandle {X : Type*} [Quandle X] : QuasiQuandle X where
  fix _ := Quandle.fix

/-- A *right shelf* is a set equipped with a right self-distributive binary operation
$(x \triangleleft y) \triangleleft z = (x \triangleleft z) \triangleleft (y \triangleleft z)$. -/
class RightShelf (X : Type*) where
  /-- Right self-distributive binary operation. -/
  ract : X → X → X
  /-- Right self-distributivity axiom. -/
  right_self_distrib : ∀ x y z : X, ract (ract x y) z = ract (ract x z) (ract y z)

namespace RightShelf
variable {X : Type*} [RightShelf X]

/-- Right multiplication map $R_x : X \to X$, $y \mapsto y \triangleleft x$, of a right shelf. -/
def rightMul (x y : X) : X := RightShelf.ract y x

lemma rightMul_def (x : X) : rightMul x = fun y ↦ RightShelf.ract y x := by rfl

@[simp, grind =] lemma rightMul_apply (x y : X) : rightMul x y = RightShelf.ract y x := by rfl

end RightShelf

/-- A *right quasi rack* is a right shelf in which every right multiplication $R_x$ admits a
commuting relative inverse $R_x^-$ whose idempotent $R_x \circ R_x^-$ commutes with every $R_y$. -/
class RightQuasiRack (X : Type*) extends RightShelf X where
  /-- Commuting relative inverse $R_x^-$ of the right multiplication $R_x$. -/
  rightMulInv : X → X → X
  /-- Verification that `rightMulInv x` is a commuting relative inverse of
  `RightShelf.rightMul x`. -/
  isRelInv_rightMul : ∀ x : X, Function.IsRelInv (RightShelf.rightMul x) (rightMulInv x)
  /-- Commutativity of $R_x \circ R_x^-$ with every $R_y$. -/
  rightMulIdem_comm : ∀ x y : X,
    (RightShelf.rightMul x ∘ rightMulInv x) ∘ RightShelf.rightMul y =
      RightShelf.rightMul y ∘ (RightShelf.rightMul x ∘ rightMulInv x)

namespace RightQuasiRack

/-- The idempotent endofunction $R_x \circ R_x^-$ of an element $x$ in a right quasi rack. -/
def rightMulIdem {X : Type*} [RightQuasiRack X] (x : X) : X → X :=
  RightShelf.rightMul x ∘ RightQuasiRack.rightMulInv x

lemma rightMulIdem_def {X : Type*} [RightQuasiRack X] (x : X) :
    rightMulIdem x = RightShelf.rightMul x ∘ RightQuasiRack.rightMulInv x := by rfl

@[simp, grind =] lemma rightMulIdem_apply {X : Type*} [RightQuasiRack X] (x y : X) :
    rightMulIdem x y = RightShelf.ract (RightQuasiRack.rightMulInv x y) x := by rfl

/-- The derived map $(x, y) \mapsto (R_x(y), (R_y \circ R_y^-)(x))$ of a right quasi rack. -/
def derivedMap (X : Type*) [RightQuasiRack X] (p : X × X) : X × X :=
  (RightShelf.rightMul p.1 p.2, rightMulIdem p.2 p.1)

lemma derivedMap_def (X : Type*) [RightQuasiRack X] (p : X × X) :
    derivedMap X p = (RightShelf.rightMul p.1 p.2, rightMulIdem p.2 p.1) := by rfl

@[simp, grind =] lemma derivedMap_apply {X : Type*} [RightQuasiRack X] (x y : X) :
    derivedMap X (x, y) = (RightShelf.rightMul x y, rightMulIdem y x) := by rfl

end RightQuasiRack

/-! ### 3. Derived Binary Operation and Section 3 Structural Conditions (A), (B), (C) -/

section DerivedOpAndCondABC
variable {X : Type*}

/-- The derived binary operation $x \triangleright_r y = \lambda_x(\rho_{\lambda_y^-(x)}(y))$ of a
map $r : X \times X \to X \times X$. -/
noncomputable def derivedShelfOp (r : X × X → X × X) (x y : X) : X :=
  ybeLeft r x (ybeRight r (Function.relInv (ybeLeft r y) x) y)

lemma derivedShelfOp_def (r : X × X → X × X) (x y : X) :
    derivedShelfOp r x y = ybeLeft r x (ybeRight r (Function.relInv (ybeLeft r y) x) y) := by rfl

@[simp, grind =] lemma derivedShelfOp_apply (r : X × X → X × X) (x y : X) :
    derivedShelfOp r x y = ybeLeft r x (ybeRight r (Function.relInv (ybeLeft r y) x) y) := by rfl

/-- On a left non-degenerate map $r$ on a nonempty carrier, `derivedShelfOp` coincides with
$(x, y) \mapsto \lambda_x(\rho_{\lambda_y^{-1}(x)}(y))$ using `Function.invFun`. -/
theorem derivedShelfOp_eq_invFun [Nonempty X] {r : X × X → X × X}
    (hr : IsLeftNondegenerate r) (x y : X) :
    derivedShelfOp r x y = ybeLeft r x (ybeRight r (Function.invFun (ybeLeft r y) x) y) := by
  rw [derivedShelfOp_def, (Function.HasRelInv.of_bijective (hr y)).2.2]

/-- Condition (A): $\lambda_{\lambda_x(y)}^0 = \lambda_x^0 \circ \lambda_y^0$ for all
$x, y \in X$. -/
def CondA (r : X × X → X × X) : Prop :=
  ∀ x y : X,
    Function.relIdem (ybeLeft r (ybeLeft r x y)) =
      Function.relIdem (ybeLeft r x) ∘ Function.relIdem (ybeLeft r y)

lemma condA_def (r : X × X → X × X) :
    CondA r = ∀ x y : X,
      Function.relIdem (ybeLeft r (ybeLeft r x y)) =
        Function.relIdem (ybeLeft r x) ∘ Function.relIdem (ybeLeft r y) := by rfl

@[simp, grind =] lemma condA_iff (r : X × X → X × X) :
    CondA r ↔ ∀ x y : X,
      Function.relIdem (ybeLeft r (ybeLeft r x y)) =
        Function.relIdem (ybeLeft r x) ∘ Function.relIdem (ybeLeft r y) := by rfl

/-- Condition (B): $\rho_y(x) = \lambda_{\lambda_x(y)}^0(\rho_{\lambda_x^0(y)}(x))$ for all
$x, y \in X$. -/
def CondB (r : X × X → X × X) : Prop :=
  ∀ x y : X,
    ybeRight r y x =
      Function.relIdem (ybeLeft r (ybeLeft r x y))
        (ybeRight r (Function.relIdem (ybeLeft r x) y) x)

lemma condB_def (r : X × X → X × X) :
    CondB r = ∀ x y : X,
      ybeRight r y x =
        Function.relIdem (ybeLeft r (ybeLeft r x y))
          (ybeRight r (Function.relIdem (ybeLeft r x) y) x) := by rfl

@[simp, grind =] lemma condB_iff (r : X × X → X × X) :
    CondB r ↔ ∀ x y : X,
      ybeRight r y x =
        Function.relIdem (ybeLeft r (ybeLeft r x y))
          (ybeRight r (Function.relIdem (ybeLeft r x) y) x) := by rfl

/-- Condition (C): $\lambda_x^0 \circ \rho_y = \rho_y \circ \lambda_x^0$ for all $x, y \in X$. -/
def CondC (r : X × X → X × X) : Prop :=
  ∀ x y : X,
    Function.relIdem (ybeLeft r x) ∘ ybeRight r y =
      ybeRight r y ∘ Function.relIdem (ybeLeft r x)

lemma condC_def (r : X × X → X × X) :
    CondC r = ∀ x y : X,
      Function.relIdem (ybeLeft r x) ∘ ybeRight r y =
        ybeRight r y ∘ Function.relIdem (ybeLeft r x) := by rfl

@[simp, grind =] lemma condC_iff (r : X × X → X × X) :
    CondC r ↔ ∀ x y : X,
      Function.relIdem (ybeLeft r x) ∘ ybeRight r y =
        ybeRight r y ∘ Function.relIdem (ybeLeft r x) := by rfl

/-- `(Y1)`-only left regularity: equation `(Y1)` holds, each $\lambda_x$ admits a commuting
relative inverse, and $\lambda_x^0$ commutes with every $\lambda_y$. -/
def IsQuasiLeftRegularY1 (r : X × X → X × X) : Prop :=
  (∀ x y z : X,
    ybeLeft r x (ybeLeft r y z) =
      ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z)) ∧
    (∀ x : X, Function.HasRelInv (ybeLeft r x)) ∧
    (∀ x y : X,
      Function.relIdem (ybeLeft r x) ∘ ybeLeft r y =
        ybeLeft r y ∘ Function.relIdem (ybeLeft r x))

lemma isQuasiLeftRegularY1_def (r : X × X → X × X) :
    IsQuasiLeftRegularY1 r =
      ((∀ x y z : X,
        ybeLeft r x (ybeLeft r y z) =
          ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z)) ∧
        (∀ x : X, Function.HasRelInv (ybeLeft r x)) ∧
        (∀ x y : X,
          Function.relIdem (ybeLeft r x) ∘ ybeLeft r y =
            ybeLeft r y ∘ Function.relIdem (ybeLeft r x))) := by rfl

@[simp, grind =] lemma isQuasiLeftRegularY1_iff (r : X × X → X × X) :
    IsQuasiLeftRegularY1 r ↔
      (∀ x y z : X,
        ybeLeft r x (ybeLeft r y z) =
          ybeLeft r (ybeLeft r x y) (ybeLeft r (ybeRight r y x) z)) ∧
        (∀ x : X, Function.HasRelInv (ybeLeft r x)) ∧
        (∀ x y : X,
          Function.relIdem (ybeLeft r x) ∘ ybeLeft r y =
            ybeLeft r y ∘ Function.relIdem (ybeLeft r x)) := by rfl

/-- Every quasi left non-degenerate YBE solution satisfies `IsQuasiLeftRegularY1`. -/
theorem IsQuasiLeftNondegenerate.isQuasiLeftRegularY1 {r : X × X → X × X}
    (hr : IsQuasiLeftNondegenerate r) : IsQuasiLeftRegularY1 r :=
  ⟨((isYBESolution_iff_y1_y2_y3 r).mp hr.1).1, hr.2.1, hr.2.2⟩

namespace IsQuasiLeftRegularY1
variable {r : X × X → X × X}

/-- Composition form of `(Y1)`:
$\lambda_x \circ \lambda_y = \lambda_{\lambda_x(y)} \circ \lambda_{\rho_y(x)}$. -/
theorem y1_comp (h : IsQuasiLeftRegularY1 r) (x y : X) :
    ybeLeft r x ∘ ybeLeft r y = ybeLeft r (ybeLeft r x y) ∘ ybeLeft r (ybeRight r y x) :=
  funext (h.1 x y)

/-- Under `IsQuasiLeftRegularY1 r`, $\lambda_x^0$ commutes with $\lambda_y^-$. -/
theorem comm_relInv (h : IsQuasiLeftRegularY1 r) (x y : X) :
    Function.relIdem (ybeLeft r x) ∘ Function.relInv (ybeLeft r y) =
      Function.relInv (ybeLeft r y) ∘ Function.relIdem (ybeLeft r x) :=
  ((h.2.1 y).comm_relInv_of_comm (h.2.2 x y).symm).symm

/-- Under `IsQuasiLeftRegularY1 r`, $\lambda_x^0$ commutes with $\lambda_y^0$. -/
theorem comm_relIdem (h : IsQuasiLeftRegularY1 r) (x y : X) :
    Function.relIdem (ybeLeft r x) ∘ Function.relIdem (ybeLeft r y) =
      Function.relIdem (ybeLeft r y) ∘ Function.relIdem (ybeLeft r x) :=
  ((h.2.1 y).comm_relIdem_of_comm (h.2.2 x y).symm).symm

/-- Under `IsQuasiLeftRegularY1 r`,
$(\lambda_x \circ \lambda_y)^- = \lambda_y^- \circ \lambda_x^-$. -/
theorem relInv_comp (h : IsQuasiLeftRegularY1 r) (x y : X) :
    Function.relInv (ybeLeft r x ∘ ybeLeft r y) =
      Function.relInv (ybeLeft r y) ∘ Function.relInv (ybeLeft r x) :=
  ((h.2.1 x).comp_of_comm_relIdem (h.2.1 y) (h.2.2 x y) (h.2.2 y x)).2.1

/-- Under `IsQuasiLeftRegularY1 r`,
$(\lambda_x \circ \lambda_y)^0 = \lambda_x^0 \circ \lambda_y^0$. -/
theorem relIdem_comp (h : IsQuasiLeftRegularY1 r) (x y : X) :
    Function.relIdem (ybeLeft r x ∘ ybeLeft r y) =
      Function.relIdem (ybeLeft r x) ∘ Function.relIdem (ybeLeft r y) :=
  ((h.2.1 x).comp_of_comm_relIdem (h.2.1 y) (h.2.2 x y) (h.2.2 y x)).2.2

end IsQuasiLeftRegularY1

end DerivedOpAndCondABC

end Papers.arxiv_2512_04215
