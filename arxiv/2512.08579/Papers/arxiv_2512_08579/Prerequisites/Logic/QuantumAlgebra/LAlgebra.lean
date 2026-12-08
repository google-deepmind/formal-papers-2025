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

public import PaperLib.Logic.QuantumAlgebra.BCKAlgebra
public import Mathlib.Order.BooleanAlgebra.Defs

/-!
# L-Algebras, KL-Algebras, CKL-Algebras, Hilbert Algebras, and Glivenko Algebras

This module introduces Rump's hierarchy of L-algebras (`QuantumAlgebra.LAlgebra`) together with
KL-algebras (`KLAlgebra`), CKL-algebras (`CKLAlgebra`), Hilbert algebras (`HilbertAlgebra`),
bounded L-algebras (`BoundedLAlgebra`), and Glivenko algebras (`GlivenkoAlgebra`), along with
homomorphisms (`LAlgebra.Hom`), isomorphisms (`LAlgebra.Equiv`), subalgebras
(`LAlgebra.Subalgebra`), invariant and prime elements, definitional bridges to `BCKAlgebra` and
self-distributive `BEAlgebra`s, and canonical models on `Bool` and Boolean algebras.

## Main declarations

- `QuantumAlgebra.LAlgebra`, `QuantumAlgebra.KLAlgebra`, `QuantumAlgebra.CKLAlgebra`,
  `QuantumAlgebra.HilbertAlgebra`, `QuantumAlgebra.BoundedLAlgebra`,
  `QuantumAlgebra.GlivenkoAlgebra`: core algebraic hierarchy.
- `QuantumAlgebra.LAlgebra.toPartialOrder`, `QuantumAlgebra.LAlgebra.leftMul`,
  `QuantumAlgebra.LAlgebra.IsInvariantElem`, `QuantumAlgebra.LAlgebra.IsPrimeElem`: induced
  partial order, left multiplication maps $\sigma_x$, invariant elements, and prime elements.
- `QuantumAlgebra.CKLAlgebra.toBCKAlgebra`, `QuantumAlgebra.BCKAlgebra.toCKLAlgebra`,
  `QuantumAlgebra.CKLAlgebra.equivBCKAlgebra`, `QuantumAlgebra.HilbertAlgebra.isSelfDistributive`:
  bridges with `BCKAlgebra` and self-distributive `BEAlgebra`s.
- `QuantumAlgebra.LAlgebra.Hom`, `QuantumAlgebra.LAlgebra.Equiv`,
  `QuantumAlgebra.LAlgebra.Subalgebra`: morphisms, isomorphisms, and subalgebras across the
  L-algebra hierarchy.
- `QuantumAlgebra.Bool.instHilbertAlgebra`, `QuantumAlgebra.Bool.instGlivenkoAlgebra`,
  `QuantumAlgebra.BooleanAsLAlgebra`: concrete finite and Boolean models.
-/

public section

namespace QuantumAlgebra

section LAlgebraHierarchy

/-- An *L-algebra* $(X, \cdot, 1)$ with partial order $x \le y \iff x \cdot y = 1$, satisfying
$1 \cdot x = x$, $x \cdot 1 = x \cdot x = 1$, the cycloid equation
$(x \cdot y) \cdot (x \cdot z) = (y \cdot x) \cdot (y \cdot z)$, and antisymmetry
$x \cdot y = y \cdot x = 1 \implies x = y$. -/
class LAlgebra (X : Type*) extends One X, LE X where
  /-- Binary L-algebra operation $x \cdot y$. -/
  lMul : X → X → X
  /-- Left unit law: $1 \cdot x = x$. -/
  one_lMul (x : X) : lMul 1 x = x
  /-- Right absorption of top: $x \cdot 1 = 1$. -/
  lMul_one (x : X) : lMul x 1 = 1
  /-- Self-annihilation to top: $x \cdot x = 1$. -/
  lMul_self (x : X) : lMul x x = 1
  /-- Cycloid identity: $(x \cdot y) \cdot (x \cdot z) = (y \cdot x) \cdot (y \cdot z)$. -/
  cycloid (x y z : X) : lMul (lMul x y) (lMul x z) = lMul (lMul y x) (lMul y z)
  /-- Antisymmetry of $x \cdot y = 1$: if $x \cdot y = 1$ and $y \cdot x = 1$ then $x = y$. -/
  lMul_antisymm {x y : X} : lMul x y = 1 → lMul y x = 1 → x = y
  /-- Partial order characterization: $x \le y \iff x \cdot y = 1$. -/
  le_iff_lMul_eq_one (x y : X) : x ≤ y ↔ lMul x y = 1

attribute [simp, grind =]
  LAlgebra.one_lMul
  LAlgebra.lMul_one
  LAlgebra.lMul_self

namespace LAlgebra

/-- Extensionality for `LAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : LAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (hmul : ∀ x y : X, @lMul X A x y = @lMul X B x y) : A = B := by
  cases A
  cases B
  dsimp only at h1 hmul
  rename_i oA leA mulA _ _ _ _ _ lhA oB leB mulB _ _ _ _ _ lhB
  have ho : oA = oB := by cases oA; cases oB; exact congrArg One.mk h1
  subst ho
  have hmulf : mulA = mulB := funext₂ hmul
  subst hmulf
  have hle : leA = leB := by
    cases leA; cases leB
    congr 1
    funext x y
    exact propext ((lhA x y).trans (lhB x y).symm)
  subst hle
  rfl

section BasicOrder

variable {X : Type*} [LAlgebra X]

/-- Reflexivity of the natural L-algebra order: $x \le x$. -/
@[simp]
lemma le_refl (x : X) : x ≤ x :=
  (le_iff_lMul_eq_one x x).2 (lMul_self x)

/-- Top element property of $1$: $x \le 1$. -/
@[simp]
lemma le_one (x : X) : x ≤ 1 :=
  (le_iff_lMul_eq_one x 1).2 (lMul_one x)

/-- Antisymmetry of the natural L-algebra order. -/
lemma le_antisymm {x y : X} (hxy : x ≤ y) (hyx : y ≤ x) : x = y :=
  lMul_antisymm ((le_iff_lMul_eq_one x y).1 hxy) ((le_iff_lMul_eq_one y x).1 hyx)

/-- Transitivity of the natural L-algebra order. -/
lemma le_trans {x y z : X} (hxy : x ≤ y) (hyz : y ≤ z) : x ≤ z := by
  rw [le_iff_lMul_eq_one] at hxy hyz ⊢
  calc
    lMul x z = lMul 1 (lMul x z) := (one_lMul _).symm
    _ = lMul (lMul x y) (lMul x z) := by rw [hxy]
    _ = lMul (lMul y x) (lMul y z) := cycloid x y z
    _ = lMul (lMul y x) 1 := by rw [hyz]
    _ = 1 := lMul_one _

/-- If $1 \le x$ in an L-algebra, then $x = 1$. -/
lemma eq_one_of_one_le {x : X} (hx : (1 : X) ≤ x) : x = 1 :=
  le_antisymm (le_one x) hx

/-- Characterization $1 \le x \iff x = 1$ in an L-algebra. -/
@[simp]
lemma one_le_iff {x : X} : (1 : X) ≤ x ↔ x = 1 :=
  ⟨eq_one_of_one_le, fun h ↦ h ▸ LAlgebra.le_refl (1 : X)⟩

/-- Left multiplication map $\sigma_x(y) := x \cdot y$. -/
def leftMul (x y : X) : X :=
  lMul x y

/-- Definitional unfolding of `leftMul`. -/
lemma leftMul_def (x y : X) : leftMul x y = lMul x y := by rfl

/-- Evaluation of `leftMul`. -/
@[simp, grind =]
lemma leftMul_apply (x y : X) : leftMul x y = lMul x y := by rfl

/-- An element $x \in X$ is *invariant* if $y \cdot x = x$ for every $y > x$ (i.e., $x \le y$ and
$x \ne y$). -/
def IsInvariantElem (x : X) : Prop :=
  ∀ y : X, x ≤ y ∧ x ≠ y → lMul y x = x

/-- Definitional unfolding of `IsInvariantElem`. -/
lemma isInvariantElem_def (x : X) :
    IsInvariantElem x = ∀ y : X, x ≤ y ∧ x ≠ y → lMul y x = x := by rfl

/-- Equivalence characterizing `IsInvariantElem`. -/
@[simp, grind =]
lemma isInvariantElem_iff {x : X} :
    IsInvariantElem x ↔ ∀ y : X, x ≤ y ∧ x ≠ y → lMul y x = x := by rfl

/-- The top element $1$ is invariant in every L-algebra (vacuously, since $1 \le y \implies
y = 1$). -/
lemma isInvariantElem_one : IsInvariantElem (1 : X) := by
  intro y ⟨hy, hne⟩
  exact absurd (eq_one_of_one_le hy).symm hne

/-- An element $x \in X$ is *prime* (as an element) if $x \ne 1$ and $y \cdot x \le x$ for every
$y > x$. -/
def IsPrimeElem (x : X) : Prop :=
  x ≠ 1 ∧ ∀ y : X, x ≤ y ∧ x ≠ y → lMul y x ≤ x

/-- Definitional unfolding of `IsPrimeElem`. -/
lemma isPrimeElem_def (x : X) :
    IsPrimeElem x = (x ≠ 1 ∧ ∀ y : X, x ≤ y ∧ x ≠ y → lMul y x ≤ x) := by rfl

/-- Equivalence characterizing `IsPrimeElem`. -/
@[simp, grind =]
lemma isPrimeElem_iff {x : X} :
    IsPrimeElem x ↔ x ≠ 1 ∧ ∀ y : X, x ≤ y ∧ x ≠ y → lMul y x ≤ x := by rfl

end BasicOrder

/-- Canonical `PartialOrder` induced by an `LAlgebra`, sharing `LE` definitionally. Exposed as an
`@[instance_reducible] def` to avoid typeclass diamonds on types with existing orders. -/
@[instance_reducible]
def toPartialOrder (X : Type*) [A : LAlgebra X] : PartialOrder X where
  toLE := A.toLE
  le_refl := LAlgebra.le_refl
  le_trans _ _ _ := LAlgebra.le_trans
  le_antisymm _ _ := LAlgebra.le_antisymm

/-- Order comparison under `LAlgebra.toPartialOrder` coincides with `LE.le`. -/
lemma toPartialOrder_le_iff {X : Type*} [A : LAlgebra X] (x y : X) :
    @LE.le X (toPartialOrder X).toLE x y ↔ x ≤ y := by rfl

end LAlgebra

/-- A *KL-algebra* is an L-algebra satisfying $x \cdot (y \cdot x) = 1$ (equivalently
$x \le y \cdot x$) for all $x, y$. -/
class KLAlgebra (X : Type*) extends LAlgebra X where
  /-- KL axiom: $x \cdot (y \cdot x) = 1$. -/
  lMul_lMul_self (x y : X) : lMul x (lMul y x) = 1

attribute [simp, grind =] KLAlgebra.lMul_lMul_self

namespace KLAlgebra

open LAlgebra

/-- Extensionality for `KLAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : KLAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (hmul : ∀ x y : X, @lMul X A.toLAlgebra x y = @lMul X B.toLAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  exact LAlgebra.ext h1 hmul

variable {X : Type*} [KLAlgebra X]

/-- In a KL-algebra, $x \le y \cdot x$ for all $x, y$. -/
@[simp]
lemma le_lMul_left (x y : X) : x ≤ lMul y x :=
  (le_iff_lMul_eq_one x (lMul y x)).2 (lMul_lMul_self x y)

/-- In a KL-algebra, an element $x$ is prime iff $x \ne 1$ and $x$ is invariant. -/
lemma isPrimeElem_iff_ne_one_and_isInvariant {x : X} :
    IsPrimeElem x ↔ x ≠ 1 ∧ IsInvariantElem x := by
  refine ⟨fun ⟨hne, hp⟩ ↦ ⟨hne, fun y hy ↦ le_antisymm (hp y hy) (le_lMul_left x y)⟩,
    fun ⟨hne, hi⟩ ↦ ⟨hne, fun y hy ↦ ?_⟩⟩
  rw [hi y hy]
  exact LAlgebra.le_refl x

end KLAlgebra

/-- A *CKL-algebra* is a KL-algebra satisfying the exchange identity
$x \cdot (y \cdot z) = y \cdot (x \cdot z)$. -/
class CKLAlgebra (X : Type*) extends KLAlgebra X where
  /-- Exchange identity: $x \cdot (y \cdot z) = y \cdot (x \cdot z)$. -/
  lMul_left_comm (x y z : X) : lMul x (lMul y z) = lMul y (lMul x z)

namespace CKLAlgebra

open LAlgebra

/-- Extensionality for `CKLAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : CKLAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (hmul : ∀ x y : X, @lMul X A.toLAlgebra x y = @lMul X B.toLAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  exact KLAlgebra.ext h1 hmul

/-- Construct a `CKLAlgebra` from an `LAlgebra` satisfying the exchange law; the KL axiom follows
automatically from exchange and `lMul_self`. -/
@[instance_reducible]
def ofLAlgebra {X : Type*} [A : LAlgebra X]
    (hcomm : ∀ x y z : X, lMul x (lMul y z) = lMul y (lMul x z)) : CKLAlgebra X where
  toLAlgebra := A
  lMul_lMul_self x y := by rw [hcomm, lMul_self, lMul_one]
  lMul_left_comm := hcomm

section BasicCalculus

variable {X : Type*} [CKLAlgebra X]

/-- Prefixing law in a CKL-algebra: $(x \cdot y) \cdot ((y \cdot z) \cdot (x \cdot z)) = 1$. -/
@[simp, grind =]
lemma lMul_trans (x y z : X) :
    lMul (lMul x y) (lMul (lMul y z) (lMul x z)) = 1 := by
  rw [lMul_left_comm (lMul x y), cycloid x y z, KLAlgebra.lMul_lMul_self]

/-- Left antitonicity of `lMul` in a CKL-algebra: $x \le y \implies y \cdot z \le x \cdot z$. -/
lemma lMul_anti_left {x y : X} (h : x ≤ y) (z : X) : lMul y z ≤ lMul x z := by
  rw [le_iff_lMul_eq_one] at h ⊢
  have ht := lMul_trans x y z
  rwa [h, one_lMul] at ht

/-- Right monotonicity of `lMul` in a CKL-algebra: $x \le y \implies z \cdot x \le z \cdot y$. -/
lemma lMul_mono_right {x y : X} (h : x ≤ y) (z : X) : lMul z x ≤ lMul z y := by
  rw [le_iff_lMul_eq_one] at h ⊢
  have ht := lMul_trans z x y
  rwa [lMul_left_comm, h, one_lMul] at ht

/-- Double implication bound $x \le (x \cdot y) \cdot y$ in a CKL-algebra. -/
lemma le_lMul_lMul (x y : X) : x ≤ lMul (lMul x y) y := by
  rw [le_iff_lMul_eq_one, lMul_left_comm, lMul_self]

/-- Galois-like symmetry $z \le y \cdot x \iff y \le z \cdot x$ in a CKL-algebra. -/
lemma le_lMul_comm (x y z : X) : z ≤ lMul y x ↔ y ≤ lMul z x := by
  rw [le_iff_lMul_eq_one, le_iff_lMul_eq_one, lMul_left_comm]

/-- Key detachment law $x \cdot ((a \cdot b) \cdot ((x \cdot a) \cdot b)) = 1$ in a CKL-algebra. -/
lemma lMul_lMul_lMul_eq_one (x a b : X) :
    lMul x (lMul (lMul a b) (lMul (lMul x a) b)) = 1 := by
  rw [lMul_left_comm x (lMul a b), lMul_left_comm x (lMul x a), lMul_left_comm (lMul a b)]
  exact lMul_trans x a b

end BasicCalculus

/-- Every `CKLAlgebra` induces a canonical `BCKAlgebra` sharing `1`, `≤`, and multiplication
definitionally. -/
@[instance_reducible]
def toBCKAlgebra {X : Type*} (A : CKLAlgebra X) : _root_.BCKAlgebra X where
  toOne := A.toOne
  toLE := A.toLE
  bckImp := lMul
  bckImp_trans := @lMul_trans X A
  one_bckImp := @one_lMul X A.toLAlgebra
  bckImp_one := @lMul_one X A.toLAlgebra
  bckImp_antisymm := @lMul_antisymm X A.toLAlgebra
  le_iff_bckImp_eq_one := @le_iff_lMul_eq_one X A.toLAlgebra

@[simp]
lemma toBCKAlgebra_bckImp {X : Type*} (A : CKLAlgebra X) (x y : X) :
    @_root_.BCKAlgebra.bckImp X A.toBCKAlgebra x y = @lMul X A.toLAlgebra x y := by rfl

end CKLAlgebra

namespace BCKAlgebra

/-- A `BCKAlgebra` satisfying the cycloid identity induces a `CKLAlgebra` sharing `1`, `≤`, and
implication definitionally. -/
@[instance_reducible]
def toCKLAlgebraOfCycloid {X : Type*} (A : _root_.BCKAlgebra X)
    (hcyc : ∀ x y z : X,
      A.bckImp (A.bckImp x y) (A.bckImp x z) = A.bckImp (A.bckImp y x) (A.bckImp y z)) :
    CKLAlgebra X where
  toOne := A.toOne
  toLE := A.toLE
  lMul := A.bckImp
  one_lMul := A.one_bckImp
  lMul_one := A.bckImp_one
  lMul_self := @_root_.BCKAlgebra.bckImp_self X A
  cycloid := hcyc
  lMul_antisymm := A.bckImp_antisymm
  le_iff_lMul_eq_one := A.le_iff_bckImp_eq_one
  lMul_lMul_self := @_root_.BCKAlgebra.bckImp_bckImp_self X A
  lMul_left_comm := @_root_.BCKAlgebra.bckImp_left_comm X A

end BCKAlgebra

/-- A *Hilbert algebra* is a CKL-algebra satisfying self-distributivity
$x \cdot (y \cdot z) = (x \cdot y) \cdot (x \cdot z)$. -/
class HilbertAlgebra (X : Type*) extends CKLAlgebra X where
  /-- Left self-distributivity: $x \cdot (y \cdot z) = (x \cdot y) \cdot (x \cdot z)$. -/
  lMul_self_distrib (x y z : X) : lMul x (lMul y z) = lMul (lMul x y) (lMul x z)

namespace HilbertAlgebra

open LAlgebra

/-- Extensionality for `HilbertAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : HilbertAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (hmul : ∀ x y : X, @lMul X A.toLAlgebra x y = @lMul X B.toLAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  exact CKLAlgebra.ext h1 hmul

/-- Construct a `HilbertAlgebra` directly from an `LAlgebra` satisfying self-distributivity; the
exchange and KL laws follow from self-distributivity and the cycloid equation. -/
@[instance_reducible]
def ofLAlgebra {X : Type*} [A : LAlgebra X]
    (hsd : ∀ x y z : X, lMul x (lMul y z) = lMul (lMul x y) (lMul x z)) : HilbertAlgebra X :=
  let hcomm : ∀ x y z : X, lMul x (lMul y z) = lMul y (lMul x z) := fun x y z ↦ by
    rw [hsd x y z, cycloid, ← hsd]
  { toCKLAlgebra := CKLAlgebra.ofLAlgebra hcomm
    lMul_self_distrib := hsd }

section Calculus

variable {X : Type*} [A : HilbertAlgebra X]

/-- Idempotent contraction law in a Hilbert algebra: $x \cdot (x \cdot y) = x \cdot y$. -/
@[simp, grind =]
lemma lMul_lMul_eq (x y : X) : lMul x (lMul x y) = lMul x y := by
  rw [lMul_self_distrib, lMul_self, one_lMul]

/-- Every `HilbertAlgebra` is self-distributive as a `BEAlgebra` via `CKLAlgebra.toBCKAlgebra`. -/
theorem isSelfDistributive :
    @BEAlgebra.IsSelfDistributive X
      (@_root_.BCKAlgebra.toBEAlgebra X A.toCKLAlgebra.toBCKAlgebra) := by
  exact lMul_self_distrib

end Calculus

end HilbertAlgebra

/-- A *bounded L-algebra* is an L-algebra equipped with a least element $0 \le x$ for all $x$. -/
class BoundedLAlgebra (X : Type*) extends LAlgebra X, Zero X where
  /-- Least element axiom: $0 \le x$ for all $x \in X$. -/
  zero_le (x : X) : (0 : X) ≤ x

attribute [simp] BoundedLAlgebra.zero_le

namespace BoundedLAlgebra

open LAlgebra

/-- Extensionality for `BoundedLAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : BoundedLAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (hmul : ∀ x y : X, @lMul X A.toLAlgebra x y = @lMul X B.toLAlgebra x y) : A = B := by
  cases A
  cases B
  rename_i baseA zA _ baseB zB _
  have hbase : baseA = baseB := LAlgebra.ext h1 hmul
  subst hbase
  have hz : zA = zB := by cases zA; cases zB; exact congrArg Zero.mk h0
  subst hz
  rfl

variable {X : Type*} [BoundedLAlgebra X]

/-- Evaluation $0 \cdot x = 1$ in a bounded L-algebra. -/
@[simp, grind =]
lemma zero_lMul (x : X) : lMul (0 : X) x = 1 :=
  (le_iff_lMul_eq_one 0 x).1 (zero_le x)

/-- Negation $x^* := x \cdot 0$ in a bounded L-algebra. -/
def lNeg (x : X) : X :=
  lMul x 0

/-- Definitional unfolding of `lNeg`. -/
lemma lNeg_def (x : X) : lNeg x = lMul x 0 := by rfl

/-- Negation of $0$: $0^* = 1$. -/
@[simp, grind =]
lemma lNeg_zero : lNeg (0 : X) = 1 := by
  rw [lNeg_def, zero_lMul]

/-- Negation of $1$: $1^* = 0$. -/
@[simp, grind =]
lemma lNeg_one : lNeg (1 : X) = 0 := by
  rw [lNeg_def, one_lMul]

end BoundedLAlgebra

/-- A *Glivenko algebra* is a bounded CKL-algebra. -/
class GlivenkoAlgebra (X : Type*) extends CKLAlgebra X, BoundedLAlgebra X

namespace GlivenkoAlgebra

open LAlgebra BoundedLAlgebra

/-- Extensionality for `GlivenkoAlgebra` instances on the same carrier `X`. -/
@[ext]
theorem ext {X : Type*} {A B : GlivenkoAlgebra X}
    (h1 : @One.one X A.toOne = @One.one X B.toOne)
    (h0 : @Zero.zero X A.toZero = @Zero.zero X B.toZero)
    (hmul : ∀ x y : X, @lMul X A.toLAlgebra x y = @lMul X B.toLAlgebra x y) : A = B := by
  cases A
  cases B
  congr
  · exact CKLAlgebra.ext h1 hmul
  · cases ‹Zero X›; cases ‹Zero X›; exact congrArg Zero.mk h0

variable {X : Type*} [GlivenkoAlgebra X]

/-- Double negation bound $x \le x^{**}$ in a Glivenko algebra. -/
lemma le_lNeg_lNeg (x : X) : x ≤ lNeg (lNeg x) := by
  rw [lNeg_def, lNeg_def]
  exact CKLAlgebra.le_lMul_lMul x 0

end GlivenkoAlgebra

end LAlgebraHierarchy

section MorphismsAndSubalgebras

open LAlgebra

/-- Bundled homomorphism `f : X → Y` between L-algebras preserving `lMul` (and automatically
preserving `1` and `≤`). -/
structure LAlgebra.Hom (X Y : Type*) [LAlgebra X] [LAlgebra Y] where
  /-- Underlying function of an L-algebra homomorphism. -/
  toFun : X → Y
  /-- Preservation of the L-algebra binary operation `lMul`. -/
  map_lMul' (x y : X) : toFun (lMul x y) = lMul (toFun x) (toFun y)

namespace LAlgebra.Hom

variable {X Y Z : Type*} [LAlgebra X] [LAlgebra Y] [LAlgebra Z]

/-- `FunLike` instance for L-algebra homomorphisms. -/
instance instFunLike : FunLike (Hom X Y) X Y where
  coe f := f.toFun
  coe_injective f₁ f₂ h := by cases f₁; cases f₂; congr

/-- Extensionality for `LAlgebra.Hom`: two homomorphisms are equal if they agree pointwise. -/
@[ext]
theorem ext {f₁ f₂ : Hom X Y} (h : ∀ x : X, f₁ x = f₂ x) : f₁ = f₂ :=
  DFunLike.ext f₁ f₂ h

@[simp]
lemma toFun_eq_coe (f : Hom X Y) : f.toFun = f := rfl

/-- Every `LAlgebra.Hom` preserves `lMul`. -/
@[simp, grind =]
lemma map_lMul (f : Hom X Y) (x y : X) : f (lMul x y) = lMul (f x) (f y) :=
  f.map_lMul' x y

/-- Every `LAlgebra.Hom` preserves `1`. -/
@[simp, grind =]
lemma map_one (f : Hom X Y) : f 1 = 1 := by
  rw [← lMul_self (1 : X), map_lMul, lMul_self]

/-- Every `LAlgebra.Hom` preserves `≤`. -/
lemma map_le {f : Hom X Y} {x y : X} (h : x ≤ y) : f x ≤ f y := by
  rw [le_iff_lMul_eq_one] at h ⊢
  rw [← map_lMul, h, map_one]

/-- Every `LAlgebra.Hom` preserves left multiplication maps $\sigma_x$. -/
lemma map_leftMul (f : Hom X Y) (x y : X) : f (leftMul x y) = leftMul (f x) (f y) :=
  f.map_lMul x y

variable (X) in
/-- Identity L-algebra homomorphism on `X`. -/
def id : Hom X X := ⟨_root_.id, fun _ _ ↦ rfl⟩

variable (X) in
/-- Underlying function of `LAlgebra.Hom.id X`. -/
lemma id_def : ⇑(Hom.id X) = _root_.id := by rfl

/-- Evaluation of the identity homomorphism. -/
@[simp, grind =]
lemma id_apply (x : X) : Hom.id X x = x := by rfl

/-- Composition of L-algebra homomorphisms. -/
def comp (g : Hom Y Z) (f : Hom X Y) : Hom X Z :=
  ⟨g ∘ f, fun x y ↦ (congrArg g (f.map_lMul x y)).trans (g.map_lMul (f x) (f y))⟩

/-- Underlying function of `g.comp f`. -/
lemma comp_def (g : Hom Y Z) (f : Hom X Y) : ⇑(g.comp f) = g ∘ f := by rfl

/-- Evaluation of `g.comp f`. -/
@[simp, grind =]
lemma comp_apply (g : Hom Y Z) (f : Hom X Y) (x : X) : (g.comp f) x = g (f x) := by rfl

@[simp]
lemma comp_id (f : Hom X Y) : f.comp (Hom.id X) = f := by ext; rfl

@[simp]
lemma id_comp (f : Hom X Y) : (Hom.id Y).comp f = f := by ext; rfl

lemma comp_assoc {W : Type*} [LAlgebra W] (h : Hom Z W) (g : Hom Y Z) (f : Hom X Y) :
    (h.comp g).comp f = h.comp (g.comp f) := by rfl

end LAlgebra.Hom

/-- Bundled isomorphism `e : LAlgebra.Equiv X Y` between L-algebras. -/
structure LAlgebra.Equiv (X Y : Type*) [LAlgebra X] [LAlgebra Y] extends X ≃ Y where
  /-- Preservation of `lMul`. -/
  map_lMul' (x y : X) : toFun (lMul x y) = lMul (toFun x) (toFun y)

namespace LAlgebra.Equiv

variable {X Y Z : Type*} [LAlgebra X] [LAlgebra Y] [LAlgebra Z]

/-- `EquivLike` instance for L-algebra isomorphisms. -/
instance instEquivLike : EquivLike (Equiv X Y) X Y where
  coe e := e.toFun
  inv e := e.invFun
  left_inv e := e.left_inv
  right_inv e := e.right_inv
  coe_injective' e₁ e₂ h _ := by
    cases e₁; cases e₂; congr; exact _root_.Equiv.coe_fn_injective h

/-- Extensionality for `LAlgebra.Equiv`. -/
@[ext]
theorem ext {e₁ e₂ : Equiv X Y} (h : ∀ x : X, e₁ x = e₂ x) : e₁ = e₂ :=
  DFunLike.ext e₁ e₂ h

@[simp, grind =]
lemma toEquiv_apply (e : Equiv X Y) (x : X) : e.toEquiv x = e x := by rfl

/-- Underlying homomorphism `LAlgebra.Hom X Y` of an isomorphism `e`. -/
def toHom (e : Equiv X Y) : Hom X Y := ⟨e, e.map_lMul'⟩

lemma toHom_def (e : Equiv X Y) : ⇑e.toHom = ⇑e := by rfl

@[simp, grind =]
lemma toHom_apply (e : Equiv X Y) (x : X) : e.toHom x = e x := by rfl

@[simp, grind =]
lemma map_lMul (e : Equiv X Y) (x y : X) : e (lMul x y) = lMul (e x) (e y) := e.map_lMul' x y

@[simp, grind =]
lemma map_one (e : Equiv X Y) : e 1 = 1 := e.toHom.map_one

lemma map_le_iff (e : Equiv X Y) {x y : X} : e x ≤ e y ↔ x ≤ y := by
  refine ⟨fun h ↦ ?_, fun h ↦ e.toHom.map_le h⟩
  rw [le_iff_lMul_eq_one] at h ⊢
  have h1 : (e : X → Y) (lMul x y) = (e : X → Y) 1 := by rw [e.map_lMul, h, e.map_one]
  exact e.toEquiv.injective h1

variable (X) in
/-- Identity isomorphism on an L-algebra `X`. -/
@[refl]
def refl : Equiv X X := ⟨_root_.Equiv.refl X, fun _ _ ↦ rfl⟩

lemma refl_def : ⇑(Equiv.refl X) = _root_.id := by rfl

@[simp, grind =]
lemma refl_apply (x : X) : Equiv.refl X x = x := by rfl

/-- Inverse of an L-algebra isomorphism `e`. -/
@[symm]
def symm (e : Equiv X Y) : Equiv Y X where
  toEquiv := e.toEquiv.symm
  map_lMul' y₁ y₂ := e.toEquiv.injective <|
    (e.right_inv (lMul y₁ y₂)).trans
      ((congrArg₂ lMul (e.right_inv y₁).symm (e.right_inv y₂).symm).trans
        (e.map_lMul' _ _).symm)

lemma symm_def (e : Equiv X Y) : ⇑e.symm = e.invFun := by rfl

@[simp, grind =]
lemma toEquiv_symm_apply (e : Equiv X Y) (y : Y) : e.toEquiv.symm y = e.symm y := by rfl

@[simp, grind =]
lemma symm_apply_apply (e : Equiv X Y) (x : X) : e.symm (e x) = x := e.left_inv x

@[simp, grind =]
lemma apply_symm_apply (e : Equiv X Y) (y : Y) : e (e.symm y) = y := e.right_inv y

@[simp]
lemma symm_symm (e : Equiv X Y) : e.symm.symm = e := ext fun _ ↦ rfl

/-- Composition of L-algebra isomorphisms. -/
@[trans]
def trans (e₁ : Equiv X Y) (e₂ : Equiv Y Z) : Equiv X Z where
  toEquiv := e₁.toEquiv.trans e₂.toEquiv
  map_lMul' x y :=
    (congrArg e₂.toFun (e₁.map_lMul' x y)).trans (e₂.map_lMul' (e₁.toFun x) (e₁.toFun y))

lemma trans_def (e₁ : Equiv X Y) (e₂ : Equiv Y Z) : ⇑(e₁.trans e₂) = e₂ ∘ e₁ := by rfl

@[simp, grind =]
lemma trans_apply (e₁ : Equiv X Y) (e₂ : Equiv Y Z) (x : X) :
    (e₁.trans e₂) x = e₂ (e₁ x) := by rfl

/-- Construct an `LAlgebra.Equiv X Y` from a bijective `LAlgebra.Hom X Y`. -/
noncomputable def ofBijective (f : Hom X Y) (hf : Function.Bijective f) : Equiv X Y :=
  ⟨_root_.Equiv.ofBijective f hf, f.map_lMul⟩

lemma ofBijective_def (f : Hom X Y) (hf : Function.Bijective f) :
    ⇑(ofBijective f hf) = ⇑f := by rfl

@[simp, grind =]
lemma ofBijective_apply (f : Hom X Y) (hf : Function.Bijective f) (x : X) :
    ofBijective f hf x = f x := by rfl

end LAlgebra.Equiv

/-- An *L-subalgebra* of an L-algebra `X`: a subset containing `1` and closed under `lMul`. -/
structure LAlgebra.Subalgebra (X : Type*) [LAlgebra X] where
  /-- Underlying subset of `X`. -/
  carrier : Set X
  /-- Top element `1` belongs to the subalgebra. -/
  one_mem' : (1 : X) ∈ carrier
  /-- Closure under `lMul`. -/
  lMul_mem' : ∀ {x y : X}, x ∈ carrier → y ∈ carrier → lMul x y ∈ carrier

namespace LAlgebra.Subalgebra

section

variable {X : Type*} [LAlgebra X]

/-- `SetLike` instance for `LAlgebra.Subalgebra X`. -/
instance instSetLike : SetLike (Subalgebra X) X :=
  ⟨Subalgebra.carrier, fun S₁ S₂ h ↦ by cases S₁; cases S₂; congr⟩

/-- Inclusion partial order on `LAlgebra.Subalgebra X`. -/
instance instPartialOrder : PartialOrder (Subalgebra X) :=
  PartialOrder.ofSetLike (Subalgebra X)

/-- Extensionality for `LAlgebra.Subalgebra X`. -/
@[ext]
theorem ext {S₁ S₂ : Subalgebra X} (h : ∀ x : X, x ∈ S₁ ↔ x ∈ S₂) : S₁ = S₂ :=
  SetLike.ext h

/-- Construct an `LAlgebra.Subalgebra X` from any nonempty subset closed under `lMul`. -/
def ofNonempty (s : Set X) (hne : s.Nonempty) (hmul : ∀ {x y : X}, x ∈ s → y ∈ s → lMul x y ∈ s) :
    Subalgebra X where
  carrier := s
  one_mem' := let ⟨x, hx⟩ := hne; lMul_self x ▸ hmul hx hx
  lMul_mem' := hmul

@[simp]
lemma one_mem (S : Subalgebra X) : (1 : X) ∈ S := S.one_mem'

lemma lMul_mem (S : Subalgebra X) {x y : X} (hx : x ∈ S) (hy : y ∈ S) : lMul x y ∈ S :=
  S.lMul_mem' hx hy

/-- Induced `LAlgebra` structure on a subalgebra `S`. -/
instance instLAlgebra (S : Subalgebra X) : LAlgebra S where
  one := ⟨1, S.one_mem⟩
  le x y := (x : X) ≤ (y : X)
  lMul x y := ⟨lMul x.1 y.1, S.lMul_mem x.2 y.2⟩
  one_lMul x := by exact Subtype.ext (one_lMul x.1)
  lMul_one x := by exact Subtype.ext (lMul_one x.1)
  lMul_self x := by exact Subtype.ext (lMul_self x.1)
  cycloid x y z := by exact Subtype.ext (cycloid x.1 y.1 z.1)
  lMul_antisymm {x y} h1 h2 := by
    exact Subtype.ext (lMul_antisymm (congrArg Subtype.val h1) (congrArg Subtype.val h2))
  le_iff_lMul_eq_one x y := by
    refine (le_iff_lMul_eq_one x.1 y.1).trans ?_
    exact ⟨fun h ↦ Subtype.ext h, fun h ↦ congrArg Subtype.val h⟩

@[simp, norm_cast]
lemma coe_one (S : Subalgebra X) : ((1 : S) : X) = 1 := by rfl

@[simp, norm_cast, grind =]
lemma coe_lMul (S : Subalgebra X) (x y : S) :
    ((lMul x y : S) : X) = lMul (x : X) (y : X) := by rfl

@[grind =]
lemma coe_le_iff (S : Subalgebra X) {x y : S} : x ≤ y ↔ (x : X) ≤ (y : X) := by rfl

/-- Canonical subtype inclusion `S → X` as an `LAlgebra.Hom`. -/
def subtypeHom (S : Subalgebra X) : Hom S X := ⟨Subtype.val, fun _ _ ↦ by rfl⟩

lemma subtypeHom_def (S : Subalgebra X) : ⇑S.subtypeHom = Subtype.val := by rfl

@[simp, grind =]
lemma subtypeHom_apply (S : Subalgebra X) (x : S) : S.subtypeHom x = (x : X) := by rfl

lemma subtypeHom_injective (S : Subalgebra X) : Function.Injective S.subtypeHom := by
  exact Subtype.val_injective

end

/-- Subalgebra of a `KLAlgebra` is a `KLAlgebra`. -/
instance instKLAlgebra {X : Type*} [KLAlgebra X] (S : Subalgebra X) : KLAlgebra S where
  lMul_lMul_self x y := by
    apply Subtype.ext
    rw [coe_lMul, coe_lMul, coe_one]
    exact KLAlgebra.lMul_lMul_self x.1 y.1

/-- Subalgebra of a `CKLAlgebra` is a `CKLAlgebra`. -/
instance instCKLAlgebra {X : Type*} [CKLAlgebra X] (S : Subalgebra X) : CKLAlgebra S where
  lMul_left_comm x y z := by
    apply Subtype.ext
    rw [coe_lMul, coe_lMul, coe_lMul, coe_lMul]
    exact CKLAlgebra.lMul_left_comm x.1 y.1 z.1

/-- Subalgebra of a `HilbertAlgebra` is a `HilbertAlgebra`. -/
instance instHilbertAlgebra {X : Type*} [HilbertAlgebra X] (S : Subalgebra X) :
    HilbertAlgebra S where
  lMul_self_distrib x y z := by
    apply Subtype.ext
    rw [coe_lMul, coe_lMul, coe_lMul, coe_lMul, coe_lMul]
    exact HilbertAlgebra.lMul_self_distrib x.1 y.1 z.1

end LAlgebra.Subalgebra

end MorphismsAndSubalgebras

section ConcreteModels

namespace Bool

/-- Canonical Hilbert algebra structure on `Bool` with $a \cdot b = \neg a \lor b$,
$1 = \mathrm{true}$, and $0 = \mathrm{false}$. -/
instance instHilbertAlgebra : HilbertAlgebra Bool where
  lMul a b := !a || b
  one_lMul a := by cases a <;> rfl
  lMul_one a := by cases a <;> rfl
  lMul_self a := by cases a <;> rfl
  cycloid a b c := by cases a <;> cases b <;> cases c <;> rfl
  lMul_antisymm {a b} := by cases a <;> cases b <;> decide
  le_iff_lMul_eq_one a b := by cases a <;> cases b <;> decide
  lMul_lMul_self a b := by cases a <;> cases b <;> rfl
  lMul_left_comm a b c := by cases a <;> cases b <;> cases c <;> rfl
  lMul_self_distrib a b c := by cases a <;> cases b <;> cases c <;> rfl

/-- Canonical Glivenko algebra structure on `Bool`. -/
instance instGlivenkoAlgebra : GlivenkoAlgebra Bool where
  zero_le a := by cases a <;> decide

@[simp]
lemma lMul_eq (a b : Bool) : LAlgebra.lMul a b = (!a || b) := by rfl

end Bool

/-- Type synonym wrapping a `BooleanAlgebra` `B` as a Hilbert/Glivenko L-algebra with
$1 = \top$, $0 = \bot$, and $a \cdot b = a^c \sqcup b$, avoiding `One`/`Zero` diamonds. -/
structure BooleanAsLAlgebra (B : Type*) where
  /-- Wrapped element of the Boolean algebra. -/
  val : B
  deriving DecidableEq

namespace BooleanAsLAlgebra

@[ext]
lemma ext {B : Type*} {a b : BooleanAsLAlgebra B} (h : a.val = b.val) : a = b := by
  cases a; cases b; exact congrArg mk h

/-- Order equivalence between `BooleanAsLAlgebra B` and `B`. -/
def equiv {B : Type*} : BooleanAsLAlgebra B ≃ B where
  toFun := val
  invFun := mk
  left_inv _ := rfl
  right_inv _ := rfl

section Instances

variable {B : Type*} [BooleanAlgebra B]

instance instOne : One (BooleanAsLAlgebra B) := ⟨⟨⊤⟩⟩

instance instZero : Zero (BooleanAsLAlgebra B) := ⟨⟨⊥⟩⟩

instance instLE : LE (BooleanAsLAlgebra B) := ⟨fun a b ↦ a.val ≤ b.val⟩

@[simp] lemma val_one : (1 : BooleanAsLAlgebra B).val = ⊤ := by rfl

@[simp] lemma val_zero : (0 : BooleanAsLAlgebra B).val = ⊥ := by rfl

@[simp] lemma le_iff {a b : BooleanAsLAlgebra B} : a ≤ b ↔ a.val ≤ b.val := by rfl

private lemma bool_le_of_compl_sup {x y : B} (h : xᶜ ⊔ y = ⊤) : x ≤ y :=
  (le_inf le_rfl (le_top.trans h.symm.le)).trans
    (by rw [inf_sup_left, inf_compl_self, bot_sup_eq]; exact inf_le_right)

/-- Canonical `HilbertAlgebra` structure on `BooleanAsLAlgebra B` for any Boolean algebra `B`
(in particular on `BooleanAsLAlgebra (Set α)`). -/
instance instHilbertAlgebra : HilbertAlgebra (BooleanAsLAlgebra B) where
  lMul a b := ⟨a.valᶜ ⊔ b.val⟩
  one_lMul a := ext (by simp)
  lMul_one a := ext (by simp)
  lMul_self a := ext (by simp)
  cycloid a b c := ext (by
    dsimp only
    rw [compl_sup, compl_sup, compl_compl, compl_compl]
    have h1 : (a.val ⊓ b.valᶜ) ⊔ (a.valᶜ ⊔ c.val) = (a.valᶜ ⊔ b.valᶜ) ⊔ c.val := by
      calc (a.val ⊓ b.valᶜ) ⊔ (a.valᶜ ⊔ c.val)
        _ = ((a.val ⊓ b.valᶜ) ⊔ a.valᶜ) ⊔ c.val := (sup_assoc _ _ _).symm
        _ = ((a.val ⊔ a.valᶜ) ⊓ (b.valᶜ ⊔ a.valᶜ)) ⊔ c.val := by rw [sup_inf_right]
        _ = (⊤ ⊓ (b.valᶜ ⊔ a.valᶜ)) ⊔ c.val := by rw [sup_compl_eq_top]
        _ = (a.valᶜ ⊔ b.valᶜ) ⊔ c.val := by rw [top_inf_eq, sup_comm b.valᶜ a.valᶜ]
    have h2 : (b.val ⊓ a.valᶜ) ⊔ (b.valᶜ ⊔ c.val) = (a.valᶜ ⊔ b.valᶜ) ⊔ c.val := by
      calc (b.val ⊓ a.valᶜ) ⊔ (b.valᶜ ⊔ c.val)
        _ = ((b.val ⊓ a.valᶜ) ⊔ b.valᶜ) ⊔ c.val := (sup_assoc _ _ _).symm
        _ = ((b.val ⊔ b.valᶜ) ⊓ (a.valᶜ ⊔ b.valᶜ)) ⊔ c.val := by rw [sup_inf_right]
        _ = (⊤ ⊓ (a.valᶜ ⊔ b.valᶜ)) ⊔ c.val := by rw [sup_compl_eq_top]
        _ = (a.valᶜ ⊔ b.valᶜ) ⊔ c.val := by rw [top_inf_eq]
    exact h1.trans h2.symm)
  lMul_antisymm {a b} hab hba := by
    apply ext
    exact le_antisymm
      (bool_le_of_compl_sup (by rw [← val_one]; exact congrArg val hab))
      (bool_le_of_compl_sup (by rw [← val_one]; exact congrArg val hba))
  le_iff_lMul_eq_one a b := by
    refine ⟨fun h ↦ ext ?_, fun h ↦ ?_⟩
    · rw [val_one, eq_top_iff, ← compl_sup_eq_top (x := a.val)]
      exact sup_le_sup_left h (a.valᶜ)
    · exact bool_le_of_compl_sup (by rw [← val_one]; exact congrArg val h)
  lMul_lMul_self a b := ext (by
    rw [val_one, sup_left_comm, compl_sup_eq_top, sup_top_eq])
  lMul_left_comm a b c := ext (by dsimp only; rw [sup_left_comm])
  lMul_self_distrib a b c := ext (by
    dsimp only
    rw [compl_sup, compl_compl]
    calc a.valᶜ ⊔ (b.valᶜ ⊔ c.val)
      _ = (a.valᶜ ⊔ b.valᶜ) ⊔ c.val := (sup_assoc _ _ _).symm
      _ = (⊤ ⊓ (b.valᶜ ⊔ a.valᶜ)) ⊔ c.val := by rw [sup_comm a.valᶜ b.valᶜ, top_inf_eq]
      _ = ((a.val ⊔ a.valᶜ) ⊓ (b.valᶜ ⊔ a.valᶜ)) ⊔ c.val := by rw [sup_compl_eq_top]
      _ = ((a.val ⊓ b.valᶜ) ⊔ a.valᶜ) ⊔ c.val := by rw [← sup_inf_right]
      _ = (a.val ⊓ b.valᶜ) ⊔ (a.valᶜ ⊔ c.val) := sup_assoc _ _ _)

/-- Canonical `GlivenkoAlgebra` structure on `BooleanAsLAlgebra B`. -/
instance instGlivenkoAlgebra : GlivenkoAlgebra (BooleanAsLAlgebra B) where
  zero_le _ := bot_le

@[simp]
lemma lMul_val {a b : BooleanAsLAlgebra B} : (LAlgebra.lMul a b).val = a.valᶜ ⊔ b.val := by rfl

end Instances

end BooleanAsLAlgebra

end ConcreteModels

end QuantumAlgebra
