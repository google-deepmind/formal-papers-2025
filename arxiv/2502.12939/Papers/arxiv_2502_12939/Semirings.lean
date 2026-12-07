module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Timon Barlag, Nicolas Fröhlich, Teemu
   Hankala, Miika Hannula, Minna Hirvonen, Vivian Holzapfel, Juha Kontinen, Arne Meier, Laura
   Strieker, "Logic and Computation through the Lens of Semirings", arXiv:2502.12939v1,
   https://arxiv.org/abs/2502.12939v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Order.Ring.Defs
public import Mathlib.Algebra.Ring.Hom.Defs
public import Mathlib.Algebra.Tropical.Basic
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.Order.Ring.Nat
import Mathlib.Basic.NNReal.Basic

/-!
# Semirings, Positive Semirings, and Comparison Operators

This module formalizes the algebraic preliminaries of `arXiv:2502.12939` (Section 2,
`main.tex:262-272`, `main.tex:924-959`): ordered semirings, positive semirings (zero-divisor-free
and zero-sum-free), the Boolean semiring `BoolSemiring`, the characteristic homomorphism
`xiHom : K →+* BoolSemiring`, and the comparison operator context `BranchOrder K` handling both
unordered (`O ⊆ {=, ≠}`) and ordered (`O ⊆ {=, ≠, ≤, ≰}`) semirings uniformly without narrowing
domains.

## Main definitions

* `Papers.arxiv_2502_12939.IsPaperOrderedSemiring`: ordered semiring as defined in Section 2
  (`main.tex:267`).
* `Papers.arxiv_2502_12939.IsPositiveSemiring`: positive semiring (`NoZeroDivisors` and
  `Subsingleton (AddUnits K)`, `main.tex:269`).
* `Papers.arxiv_2502_12939.BoolSemiring`: the Boolean semiring `(Bool, ||, &&, false, true)`
  with `0 < 1`.
* `Papers.arxiv_2502_12939.xiHom`: the characteristic semiring homomorphism
  `ξ_K : K →+* BoolSemiring` (`main.tex:956`).
* `Papers.arxiv_2502_12939.RelOp`, `Papers.arxiv_2502_12939.BranchOrder`: uniform treatment of
  comparison operators `O ⊆ {=, ≠, ≤, ≰}` for unordered and ordered semirings.
-/

public section

namespace Papers.arxiv_2502_12939

universe u

/-! ### Ordered and Positive Semirings -/

/-- An ordered semiring in the sense of Section 2 (`main.tex:267`): a semiring equipped with a
partial order such that addition is right-monotone and the product of nonnegative elements is
nonnegative. -/
class IsPaperOrderedSemiring (K : Type u) [Semiring K] [PartialOrder K] : Prop where
  /-- Addition preserves the partial order. -/
  add_le_add_right : ∀ a b c : K, a ≤ b → a + c ≤ b + c
  /-- The product of two nonnegative elements is nonnegative. -/
  mul_nonneg : ∀ a b : K, 0 ≤ a → 0 ≤ b → 0 ≤ a * b

/-- Every Mathlib `IsOrderedRing` semiring is an ordered semiring in the paper's sense. -/
theorem IsPaperOrderedSemiring.of_isOrderedRing {K : Type u} [Semiring K] [PartialOrder K]
    [IsOrderedRing K] : IsPaperOrderedSemiring K where
  add_le_add_right _ _ c h := add_le_add_left h c
  mul_nonneg _ _ ha hb := _root_.mul_nonneg ha hb

/-- A positive semiring (`main.tex:269`): no zero divisors (`a * b = 0 → a = 0 ∨ b = 0`) and
zero-sum-free (`a + b = 0 → a = 0 ∧ b = 0`, expressed canonically in Mathlib via
`Subsingleton (AddUnits K)`). -/
class IsPositiveSemiring (K : Type u) [Semiring K] : Prop extends
    NoZeroDivisors K, Subsingleton (AddUnits K)

/-- In a positive semiring, a sum of two elements is zero iff both summands are zero. -/
theorem add_eq_zero_iff_of_positive {K : Type u} [Semiring K] [IsPositiveSemiring K] {a b : K} :
    a + b = 0 ↔ a = 0 ∧ b = 0 := by
  refine ⟨fun h => ?_, ?_⟩
  · have hba : b + a = 0 := by rw [add_comm, h]
    let u : AddUnits K := ⟨a, b, h, hba⟩
    have hu : u = 0 := Subsingleton.elim u 0
    have ha : a = 0 := congrArg AddUnits.val hu
    have hb : b = 0 := congrArg AddUnits.neg hu
    exact ⟨ha, hb⟩
  · rintro ⟨rfl, rfl⟩
    exact add_zero 0

/-- Characterization of `IsPositiveSemiring` matching Definition in Section 2 (`main.tex:269`). -/
theorem isPositiveSemiring_iff {K : Type u} [Semiring K] :
    IsPositiveSemiring K ↔
      (∀ a b : K, a ≠ 0 → b ≠ 0 → a * b ≠ 0) ∧
      (∀ a b : K, a + b = 0 → a = 0 ∧ b = 0) := by
  constructor
  · intro h
    exact ⟨fun a b ha hb => mul_ne_zero ha hb, fun a b hab => add_eq_zero_iff_of_positive.mp hab⟩
  · rintro ⟨hmul, hadd⟩
    have : NoZeroDivisors K :=
      ⟨fun {a b} hab => by
        by_contra h
        push Not at h
        exact hmul a b h.1 h.2 hab⟩
    have : Subsingleton (AddUnits K) :=
      ⟨fun u v => by
        have hu := hadd u.val u.neg u.val_neg
        have hv := hadd v.val v.neg v.val_neg
        ext
        exact hu.1.trans hv.1.symm⟩
    exact {}

/-- In a positive semiring, a finite sum vanishes iff every summand vanishes. -/
theorem finset_sum_eq_zero_iff_of_positive {K : Type u} {ι : Type*} [Semiring K]
    [IsPositiveSemiring K] (s : Finset ι) (f : ι → K) :
    (∑ i ∈ s, f i) = 0 ↔ ∀ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, add_eq_zero_iff_of_positive, ih]
    simp

/-- In a positive commutative semiring, a finite product vanishes iff some factor vanishes. -/
theorem finset_prod_eq_zero_iff_of_positive {K : Type u} {ι : Type*} [CommSemiring K]
    [Nontrivial K] [IsPositiveSemiring K] (s : Finset ι) (f : ι → K) :
    (∏ i ∈ s, f i) = 0 ↔ ∃ i ∈ s, f i = 0 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, mul_eq_zero, ih]
    simp

/-- `ℕ` is a positive semiring. -/
instance instIsPositiveSemiringNat : IsPositiveSemiring ℕ :=
  isPositiveSemiring_iff.mpr
    ⟨fun _ _ ha hb => mul_ne_zero ha hb, fun _ _ h => Nat.add_eq_zero_iff.mp h⟩

/-- `ℕ` is a paper-ordered semiring. -/
instance instIsPaperOrderedSemiringNat : IsPaperOrderedSemiring ℕ :=
  IsPaperOrderedSemiring.of_isOrderedRing

/-- `NNReal` (the probability semiring `ℝ≥0`) is a positive semiring. -/
instance instIsPositiveSemiringNNReal : IsPositiveSemiring NNReal :=
  isPositiveSemiring_iff.mpr
    ⟨fun _ _ ha hb => mul_ne_zero ha hb, fun _ _ h => add_eq_zero.mp h⟩

/-- `NNReal` is a paper-ordered semiring. -/
instance instIsPaperOrderedSemiringNNReal : IsPaperOrderedSemiring NNReal :=
  IsPaperOrderedSemiring.of_isOrderedRing

/-- The min-tropical semiring over `WithTop ℤ` is positive (`0 = ⊤`, `1 = 0`, `+ = min`,
`* = +`). -/
instance instIsPositiveSemiringMinTropicalInt : IsPositiveSemiring (MinTropical (WithTop ℤ)) :=
  isPositiveSemiring_iff.mpr
    ⟨fun a b ha hb h => by
      have ha' : MinTropical.untrop a ≠ ⊤ := fun htop =>
        ha (MinTropical.untrop_injective (htop.trans MinTropical.untrop_zero.symm))
      have hb' : MinTropical.untrop b ≠ ⊤ := fun htop =>
        hb (MinTropical.untrop_injective (htop.trans MinTropical.untrop_zero.symm))
      have h' : MinTropical.untrop a + MinTropical.untrop b = ⊤ := by
        rw [← MinTropical.untrop_mul, h, MinTropical.untrop_zero]
      rw [WithTop.add_eq_top] at h'
      exact h'.elim ha' hb',
     fun a b h => MinTropical.add_eq_zero_iff.mp h⟩

/-! ### The Boolean Semiring -/

/-- The Boolean semiring `𝔹 = ({false, true}, ||, &&, false, true)` with `0 < 1`
(`main.tex:216`, `main.tex:937`, `main.tex:974`). -/
@[ext]
structure BoolSemiring : Type where
  /-- The underlying Boolean truth value (`false = 0`, `true = 1`). -/
  val : Bool
  deriving DecidableEq

namespace BoolSemiring

/-- `0` is `false`. -/
instance instZero : Zero BoolSemiring := ⟨⟨false⟩⟩

/-- `1` is `true`. -/
instance instOne : One BoolSemiring := ⟨⟨true⟩⟩

/-- Addition is logical disjunction `||`. -/
instance instAdd : Add BoolSemiring := ⟨fun a b => ⟨a.val || b.val⟩⟩

/-- Multiplication is logical conjunction `&&`. -/
instance instMul : Mul BoolSemiring := ⟨fun a b => ⟨a.val && b.val⟩⟩

/-- Order on `BoolSemiring` induced by `false < true`. -/
instance instLinearOrder : LinearOrder BoolSemiring :=
  LinearOrder.lift' BoolSemiring.val fun _ _ h => BoolSemiring.ext h

/-- Finiteness of `BoolSemiring`. -/
instance instFintype : Fintype BoolSemiring :=
  Fintype.ofEquiv Bool ⟨BoolSemiring.mk, BoolSemiring.val, fun _ => rfl, fun _ => rfl⟩

/-- `BoolSemiring` is a commutative semiring. -/
instance instCommSemiring : CommSemiring BoolSemiring where
  add_assoc a b c := by cases a; cases b; cases c; simp [HAdd.hAdd, Add.add, Bool.or_assoc]
  zero_add a := by cases a; simp [OfNat.ofNat, Zero.zero, HAdd.hAdd, Add.add]
  add_zero a := by cases a; simp [OfNat.ofNat, Zero.zero, HAdd.hAdd, Add.add]
  nsmul := nsmulRec
  add_comm a b := by cases a; cases b; simp [HAdd.hAdd, Add.add, Bool.or_comm]
  left_distrib a b c := by
    cases a; cases b; cases c
    simp [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, Bool.and_or_distrib_left]
  right_distrib a b c := by
    cases a; cases b; cases c
    simp [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, Bool.and_or_distrib_right]
  zero_mul a := by cases a; simp [OfNat.ofNat, Zero.zero, HMul.hMul, Mul.mul]
  mul_zero a := by cases a; simp [OfNat.ofNat, Zero.zero, HMul.hMul, Mul.mul]
  mul_assoc a b c := by cases a; cases b; cases c; simp [HMul.hMul, Mul.mul, Bool.and_assoc]
  one_mul a := by cases a; simp [OfNat.ofNat, One.one, HMul.hMul, Mul.mul]
  mul_one a := by cases a; simp [OfNat.ofNat, One.one, HMul.hMul, Mul.mul]
  mul_comm a b := by cases a; cases b; simp [HMul.hMul, Mul.mul, Bool.and_comm]

/-- `BoolSemiring` is nontrivial (`0 ≠ 1`). -/
instance instNontrivial : Nontrivial BoolSemiring :=
  ⟨⟨0, 1, by decide⟩⟩

/-- `BoolSemiring` is positive. -/
instance instIsPositiveSemiring : IsPositiveSemiring BoolSemiring :=
  isPositiveSemiring_iff.mpr
    ⟨by
      rintro ⟨a⟩ ⟨b⟩ ha hb
      cases a <;> cases b <;> simp_all [OfNat.ofNat, Zero.zero, HMul.hMul, Mul.mul],
     by
      rintro ⟨a⟩ ⟨b⟩ hab
      cases a <;> cases b <;> simp_all [OfNat.ofNat, Zero.zero, HAdd.hAdd, Add.add]⟩

/-- `BoolSemiring` is an ordered ring in Mathlib's sense. -/
instance instIsOrderedRing : IsOrderedRing BoolSemiring where
  add_le_add_left := by
    rintro ⟨a⟩ ⟨b⟩ hab ⟨c⟩
    cases a <;> cases b <;> cases c <;> simp_all [LE.le, HAdd.hAdd, Add.add]
  zero_le_one := by decide
  mul_le_mul_of_nonneg_left := by
    rintro ⟨a⟩ _ ⟨b⟩ ⟨c⟩ hbc
    cases a <;> cases b <;> cases c <;> simp_all [LE.le, HMul.hMul, Mul.mul]
  mul_le_mul_of_nonneg_right := by
    rintro ⟨a⟩ _ ⟨b⟩ ⟨c⟩ hbc
    cases a <;> cases b <;> cases c <;> simp_all [LE.le, HMul.hMul, Mul.mul]

/-- `BoolSemiring` is a paper-ordered semiring. -/
instance instIsPaperOrderedSemiring : IsPaperOrderedSemiring BoolSemiring :=
  IsPaperOrderedSemiring.of_isOrderedRing

/-- Boolean complement on `BoolSemiring`. -/
def compl (b : BoolSemiring) : BoolSemiring := ⟨!b.val⟩

@[simp] theorem val_zero : (0 : BoolSemiring).val = false := by rfl
@[simp] theorem val_one : (1 : BoolSemiring).val = true := by rfl
@[simp] theorem val_add (a b : BoolSemiring) : (a + b).val = (a.val || b.val) := by rfl
@[simp] theorem val_mul (a b : BoolSemiring) : (a * b).val = (a.val && b.val) := by rfl
@[simp] theorem val_compl (a : BoolSemiring) : a.compl.val = !a.val := by rfl

@[simp] theorem compl_zero : (0 : BoolSemiring).compl = 1 := by rfl
@[simp] theorem compl_one : (1 : BoolSemiring).compl = 0 := by rfl
@[simp] theorem one_add_one : (1 : BoolSemiring) + 1 = 1 := by rfl
@[simp] theorem zero_le (a : BoolSemiring) : 0 ≤ a := Bool.false_le a.val
@[simp] theorem compl_compl (a : BoolSemiring) : a.compl.compl = a := by
  cases a; simp [compl]

/-- Every element of `BoolSemiring` is either `0` or `1`. -/
theorem eq_zero_or_eq_one (a : BoolSemiring) : a = 0 ∨ a = 1 := by
  rcases a with ⟨_ | _⟩
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- In `BoolSemiring`, `a ≠ 0` iff `a = 1`. -/
theorem ne_zero_iff_eq_one {a : BoolSemiring} : a ≠ 0 ↔ a = 1 := by
  rcases a with ⟨_ | _⟩ <;> decide

/-- In `BoolSemiring`, `a ≠ 1` iff `a = 0`. -/
theorem ne_one_iff_eq_zero {a : BoolSemiring} : a ≠ 1 ↔ a = 0 := by
  rcases a with ⟨_ | _⟩ <;> decide

/-- In `BoolSemiring`, `a.compl = 1` iff `a = 0`. -/
theorem compl_eq_one_iff {a : BoolSemiring} : a.compl = 1 ↔ a = 0 := by
  rcases a with ⟨_ | _⟩ <;> decide

/-- In `BoolSemiring`, `a.compl = 0` iff `a = 1`. -/
theorem compl_eq_zero_iff {a : BoolSemiring} : a.compl = 0 ↔ a = 1 := by
  rcases a with ⟨_ | _⟩ <;> decide

/-- In `BoolSemiring`, a finite sum equals `1` iff some summand equals `1`. -/
theorem finset_sum_eq_one_iff {ι : Type*} (s : Finset ι) (f : ι → BoolSemiring) :
    (∑ i ∈ s, f i) = 1 ↔ ∃ i ∈ s, f i = 1 := by
  rw [← ne_zero_iff_eq_one, ne_eq, finset_sum_eq_zero_iff_of_positive]
  push Not
  simp only [ne_zero_iff_eq_one]

/-- In `BoolSemiring`, a finite product equals `1` iff every factor equals `1`. -/
theorem finset_prod_eq_one_iff {ι : Type*} (s : Finset ι) (f : ι → BoolSemiring) :
    (∏ i ∈ s, f i) = 1 ↔ ∀ i ∈ s, f i = 1 := by
  rw [← ne_zero_iff_eq_one, ne_eq, finset_prod_eq_zero_iff_of_positive]
  push Not
  simp only [ne_zero_iff_eq_one]

/-- Construct a `BoolSemiring` element from a decidable proposition (`1` if true, `0` if false). -/
def ofProp (P : Prop) [Decidable P] : BoolSemiring :=
  if P then 1 else 0

@[simp] theorem ofProp_eq_one_iff (P : Prop) [Decidable P] : ofProp P = 1 ↔ P := by
  unfold ofProp
  split_ifs with h <;> simp [h]

@[simp] theorem ofProp_eq_zero_iff (P : Prop) [Decidable P] : ofProp P = 0 ↔ ¬P := by
  unfold ofProp
  split_ifs with h <;> simp [h]

end BoolSemiring

/-! ### The Characteristic Homomorphism `ξ_K : K →+* BoolSemiring` -/

/-- The characteristic mapping `ξ_K : K →+* BoolSemiring` (`main.tex:956`), mapping `0 ↦ 0` and
every nonzero element to `1`. For any nontrivial positive semiring `K`, this is a semiring
homomorphism. -/
noncomputable def xiHom (K : Type u) [Semiring K] [Nontrivial K] [IsPositiveSemiring K] :
    K →+* BoolSemiring where
  toFun a := by
    classical
    exact if a = 0 then 0 else 1
  map_zero' := by
    classical
    simp
  map_one' := by
    classical
    simp
  map_add' a b := by
    classical
    change (if a + b = 0 then (0 : BoolSemiring) else 1) =
      (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1)
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · have hab : a + b ≠ 0 := fun h => ha (add_eq_zero_iff_of_positive.mp h).1
      simp only [ha, hb, hab, ↓reduceIte]
      rfl
  map_mul' a b := by
    classical
    change (if a * b = 0 then (0 : BoolSemiring) else 1) =
      (if a = 0 then 0 else 1) * (if b = 0 then 0 else 1)
    by_cases ha : a = 0 <;> by_cases hb : b = 0
    · simp [ha, hb]
    · simp [ha, hb]
    · simp [ha, hb]
    · have hab : a * b ≠ 0 := mul_ne_zero ha hb
      simp [ha, hb, hab]

/-- `xiHom K a = 0` iff `a = 0`. -/
@[simp]
theorem xiHom_eq_zero_iff {K : Type u} [Semiring K] [Nontrivial K] [IsPositiveSemiring K]
    (a : K) : xiHom K a = 0 ↔ a = 0 := by
  classical
  change (if a = 0 then (0 : BoolSemiring) else 1) = 0 ↔ a = 0
  split_ifs with h <;> simp [h]

/-- `xiHom K a = 1` iff `a ≠ 0`. -/
@[simp]
theorem xiHom_eq_one_iff {K : Type u} [Semiring K] [Nontrivial K] [IsPositiveSemiring K]
    (a : K) : xiHom K a = 1 ↔ a ≠ 0 := by
  rw [← BoolSemiring.ne_zero_iff_eq_one, ne_eq, xiHom_eq_zero_iff]

/-! ### Comparison Operators and Unordered/Ordered Context -/

/-- Binary comparison operators in `{=, ≠, ≤, ≰}` (`main.tex:736`, `main.tex:815`). -/
inductive RelOp : Type
  /-- Equality `=`. -/
  | eq
  /-- Disequality `≠`. -/
  | neq
  /-- Order `≤`. -/
  | le
  /-- Negated order `≰`. -/
  | nle
  deriving DecidableEq

namespace RelOp

/-- Finiteness of `RelOp`. -/
instance instFintype : Fintype RelOp where
  elems := {.eq, .neq, .le, .nle}
  complete x := by cases x <;> simp

/-- Whether a comparison operator requires an ordering on the underlying semiring. -/
def RequiresOrder : RelOp → Prop
  | .eq | .neq => False
  | .le | .nle => True

/-- The full set of equality/disequality operators `{=, ≠}`. -/
def eqOps : Set RelOp := {.eq, .neq}

/-- The full set of all four comparison operators `{=, ≠, ≤, ≰}`. -/
abbrev allOps : Set RelOp := Set.univ

end RelOp

/-- Branching/comparison mode of a semiring `K`: either `.unordered` (no order assumed; only
equality/disequality comparisons are permitted) or `.ordered` (carries a `PartialOrder K`; all
four comparisons `{=, ≠, ≤, ≰}` are permitted). This mirrors the paper's standing convention
(`main.tex:332-333`, `main.tex:566`, `main.tex:737`, `main.tex:826`). -/
inductive BranchOrder (K : Type u) : Type u
  /-- Unordered semiring: no order relation is available. -/
  | unordered
  /-- Ordered semiring: equipped with a `PartialOrder K`. -/
  | ordered [PartialOrder K]

namespace BranchOrder

/-- Whether a comparison operator is permitted under `bo`. -/
def AllowsOp {K : Type u} : BranchOrder K → RelOp → Prop
  | .unordered, .eq => True
  | .unordered, .neq => True
  | .unordered, .le => False
  | .unordered, .nle => False
  | @ordered _ _, _ => True

/-- Whether every operator in a set `O` is permitted under `bo`. -/
@[expose] def AllowsSet {K : Type u} (bo : BranchOrder K) (O : Set RelOp) : Prop :=
  ∀ op ∈ O, bo.AllowsOp op

/-- Evaluate a comparison operator `op` on `a, b : K` under `bo`. -/
def evalRel {K : Type u} (bo : BranchOrder K) (op : RelOp) (a b : K) : Prop :=
  match bo, op with
  | _, .eq => a = b
  | _, .neq => a ≠ b
  | @ordered _ inst, .le => @LE.le K inst.toLE a b
  | @ordered _ inst, .nle => ¬ @LE.le K inst.toLE a b
  | .unordered, .le => False
  | .unordered, .nle => False

/-- Characteristic value in `{0, 1} ⊆ K` of the binary comparison `op` on `a, b : K`. -/
noncomputable def relChar {K : Type u} [Semiring K] (bo : BranchOrder K) (op : RelOp) (a b : K) :
    K := by
  classical
  exact if bo.evalRel op a b then 1 else 0

/-- The primitive branch condition tested by a `BSS_K` machine branch node (`main.tex:332-333`):
`a = b` in the unordered mode, and `a ≤ b` in the ordered mode. -/
def branchCond {K : Type u} (bo : BranchOrder K) (a b : K) : Prop :=
  match bo with
  | .unordered => a = b
  | @ordered _ inst => @LE.le K inst.toLE a b

@[simp]
theorem branchCond_unordered {K : Type u} (a b : K) :
    (BranchOrder.unordered (K := K)).branchCond a b ↔ a = b := by
  rfl

@[simp]
theorem branchCond_ordered {K : Type u} [PartialOrder K] (a b : K) :
    (BranchOrder.ordered (K := K)).branchCond a b ↔ a ≤ b := by
  rfl

@[simp]
theorem allowsOp_eq {K : Type u} (bo : BranchOrder K) : bo.AllowsOp .eq := by
  cases bo <;> simp [AllowsOp]

@[simp]
theorem allowsOp_neq {K : Type u} (bo : BranchOrder K) : bo.AllowsOp .neq := by
  cases bo <;> simp [AllowsOp]

@[simp]
theorem allowsOp_ordered {K : Type u} [PartialOrder K] (op : RelOp) :
    (BranchOrder.ordered (K := K)).AllowsOp op := by
  simp [AllowsOp]

@[simp]
theorem not_allowsOp_unordered_le {K : Type u} :
    ¬ (BranchOrder.unordered (K := K)).AllowsOp .le := id

@[simp]
theorem not_allowsOp_unordered_nle {K : Type u} :
    ¬ (BranchOrder.unordered (K := K)).AllowsOp .nle := id

@[simp]
theorem allowsSet_empty {K : Type u} (bo : BranchOrder K) : bo.AllowsSet ∅ := by
  intro _ h
  exact False.elim h

@[simp]
theorem allowsSet_ordered {K : Type u} [PartialOrder K] (O : Set RelOp) :
    (BranchOrder.ordered (K := K)).AllowsSet O := by
  intro _ _
  simp [AllowsOp]

@[simp]
theorem evalRel_eq {K : Type u} (bo : BranchOrder K) (a b : K) :
    bo.evalRel .eq a b ↔ a = b := by
  cases bo <;> simp [evalRel]

@[simp]
theorem evalRel_neq {K : Type u} (bo : BranchOrder K) (a b : K) :
    bo.evalRel .neq a b ↔ a ≠ b := by
  cases bo <;> simp [evalRel]

@[simp]
theorem evalRel_ordered_le {K : Type u} [PartialOrder K] (a b : K) :
    (BranchOrder.ordered (K := K)).evalRel .le a b ↔ a ≤ b := by
  simp [evalRel]

@[simp]
theorem evalRel_ordered_nle {K : Type u} [PartialOrder K] (a b : K) :
    (BranchOrder.ordered (K := K)).evalRel .nle a b ↔ ¬ a ≤ b := by
  simp [evalRel]

@[simp]
theorem relChar_eq {K : Type u} [Semiring K] (bo : BranchOrder K) (a b : K) [Decidable (a = b)] :
    bo.relChar .eq a b = if a = b then 1 else 0 := by
  classical
  unfold relChar
  simp only [evalRel_eq]

@[simp]
theorem relChar_neq {K : Type u} [Semiring K] (bo : BranchOrder K) (a b : K) [Decidable (a ≠ b)] :
    bo.relChar .neq a b = if a ≠ b then 1 else 0 := by
  classical
  unfold relChar
  simp only [evalRel_neq]

@[simp]
theorem relChar_ordered_le {K : Type u} [Semiring K] [PartialOrder K] (a b : K)
    [Decidable (a ≤ b)] :
    (BranchOrder.ordered (K := K)).relChar .le a b = if a ≤ b then 1 else 0 := by
  classical
  unfold relChar
  simp only [evalRel_ordered_le]

@[simp]
theorem relChar_ordered_nle {K : Type u} [Semiring K] [PartialOrder K] (a b : K)
    [Decidable (¬ a ≤ b)] :
    (BranchOrder.ordered (K := K)).relChar .nle a b = if ¬ a ≤ b then 1 else 0 := by
  classical
  unfold relChar
  simp only [evalRel_ordered_nle]

/-- `relChar` equals `1` if `evalRel` holds and `0` otherwise. -/
theorem relChar_eq_one_of {K : Type u} [Semiring K] (bo : BranchOrder K) {op : RelOp} {a b : K}
    (h : bo.evalRel op a b) : bo.relChar op a b = 1 := by
  classical
  simp [relChar, h]

/-- `relChar` equals `0` if `evalRel` fails. -/
theorem relChar_eq_zero_of {K : Type u} [Semiring K] (bo : BranchOrder K) {op : RelOp} {a b : K}
    (h : ¬ bo.evalRel op a b) : bo.relChar op a b = 0 := by
  classical
  simp [relChar, h]

/-- In both unordered and ordered modes, `a = b` holds iff both `branchCond a b` and
`branchCond b a` hold (by antisymmetry of `PartialOrder`). -/
theorem eq_iff_branchCond_and {K : Type u} (bo : BranchOrder K) (a b : K) :
    a = b ↔ bo.branchCond a b ∧ bo.branchCond b a := by
  cases bo with
  | unordered =>
    simp [branchCond]
    tauto
  | @ordered inst =>
    let _ := inst
    exact le_antisymm_iff

end BranchOrder

end Papers.arxiv_2502_12939
