module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Neil Thapen, "On the consistency of
   stronger lower bounds for NEXP", arXiv:2504.03320, https://arxiv.org/abs/2504.03320, DOI:
   https://doi.org/10.46298/lmcs-21(4:23)2025. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Nat.Size
public import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-!
# Two-sorted bounded arithmetic syntax, semantics, and theories

This module defines the two-sorted first-order language of bounded arithmetic from Buss (1985)
as used in Thapen (2025), including:
- Number-sort terms `BATerm` over `{0, 1, +, ·, ⌊·/2⌋, #, |·|}`, Cantor pairing `pair`, and
  polynomially-iterated smash terms `pow2 c y` evaluating to `2 ^ (|y| ^ c)`.
- Two-sorted formulas `Formula n m` with `n` free number variables and `m` free set variables,
  bounded-formula classes `IsSigma1b0` ($\Sigma^{1,b}_0$ / $\Sigma^b_\infty(\vec X)$),
  `IsSigmaTilde1b1` ($\tilde\Sigma^{1,b}_1$), and `IsForallSigmaTilde1b1`.
- Two-sorted structures `TwoSortedStruct Num SetSort`, the standard model `StdModel` (number sort
  `ℕ`, set sort all bounded subsets of `ℕ`), semantic entailment `Entails`, model-theoretic
  consistency `Consistent`, and a sound two-sorted first-order Hilbert proof system `Provable`.
- The theories `BASIC`, relativized `ModelsT2Rel` ($T_2(\vec X)$), `V02` ($V^0_2$), and
  `ForallSigmaTilde1b1True` ($\forall\tilde\Sigma^{1,b}_1(\mathbb{N})$, Definition 1.4).
-/

public section

namespace Papers.arxiv_2504_03320

/-! ## Number-sort terms of bounded arithmetic -/

/-- Number-sort terms in the language `{0, 1, +, ·, ⌊·/2⌋, #, |·|}` with `n` free variables. -/
inductive BATerm : ℕ → Type
  | var {n : ℕ} : Fin n → BATerm n
  | zero {n : ℕ} : BATerm n
  | one {n : ℕ} : BATerm n
  | add {n : ℕ} : BATerm n → BATerm n → BATerm n
  | mul {n : ℕ} : BATerm n → BATerm n → BATerm n
  | half {n : ℕ} : BATerm n → BATerm n
  | smash {n : ℕ} : BATerm n → BATerm n → BATerm n
  | len {n : ℕ} : BATerm n → BATerm n
  deriving DecidableEq

namespace BATerm

/-- Relabel free number variables in a term. -/
@[expose] def relabel {n n' : ℕ} (f : Fin n → Fin n') : BATerm n → BATerm n'
  | var i => var (f i)
  | zero => zero
  | one => one
  | add t₁ t₂ => add (t₁.relabel f) (t₂.relabel f)
  | mul t₁ t₂ => mul (t₁.relabel f) (t₂.relabel f)
  | half t => half (t.relabel f)
  | smash t₁ t₂ => smash (t₁.relabel f) (t₂.relabel f)
  | len t => len (t.relabel f)

/-- Weaken a term by shifting all free variables up by 1 (leaving variable `0` fresh). -/
@[expose] def weaken {n : ℕ} (t : BATerm n) : BATerm (n + 1) :=
  t.relabel Fin.succ

/-- Substitute terms for all free variables. -/
@[expose] def subst {n n' : ℕ} (σ : Fin n → BATerm n') : BATerm n → BATerm n'
  | var i => σ i
  | zero => zero
  | one => one
  | add t₁ t₂ => add (t₁.subst σ) (t₂.subst σ)
  | mul t₁ t₂ => mul (t₁.subst σ) (t₂.subst σ)
  | half t => half (t.subst σ)
  | smash t₁ t₂ => smash (t₁.subst σ) (t₂.subst σ)
  | len t => len (t.subst σ)

/-- Substitute term `s` for variable `0`, shifting remaining variables down by 1. -/
@[expose] def subst0 {n : ℕ} (t : BATerm (n + 1)) (s : BATerm n) : BATerm n :=
  t.subst (Fin.cases s var)

/-- Standard numeral term for `k : ℕ`. -/
@[expose] def natConst {n : ℕ} : ℕ → BATerm n
  | 0 => zero
  | 1 => one
  | k + 1 => add (natConst k) one

/-- Cantor pairing term `⌊(t₁ + t₂) · (t₁ + t₂ + 1) / 2⌋ + t₂`. -/
@[expose] def pair {n : ℕ} (t₁ t₂ : BATerm n) : BATerm n :=
  add (half (mul (add t₁ t₂) (add (add t₁ t₂) one))) t₂

/-- Term evaluating to `2 ^ (|y| ^ c)` in the standard model. -/
@[expose] def pow2 {n : ℕ} : ℕ → BATerm n → BATerm n
  | 0, _ => add one one
  | 1, y => smash y one
  | c + 1, y => smash (half (pow2 c y)) y

theorem relabel_comp {n₁ n₂ n₃ : ℕ} (f : Fin n₁ → Fin n₂) (g : Fin n₂ → Fin n₃) (t : BATerm n₁) :
    (t.relabel f).relabel g = t.relabel (g ∘ f) := by
  induction t with
  | var _ | zero | one => rfl
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | smash _ _ ih₁ ih₂ => simp [relabel, ih₁, ih₂]
  | half _ ih | len _ ih => simp [relabel, ih]

theorem relabel_id {n : ℕ} (t : BATerm n) : t.relabel id = t := by
  induction t with
  | var _ | zero | one => rfl
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | smash _ _ ih₁ ih₂ => simp [relabel, ih₁, ih₂]
  | half _ ih | len _ ih => simp [relabel, ih]

end BATerm

/-! ## Two-sorted formulas -/

/-- Two-sorted formulas with `n` free number variables and `m` free set variables. -/
inductive Formula : ℕ → ℕ → Type
  | eq {n m : ℕ} : BATerm n → BATerm n → Formula n m
  | le {n m : ℕ} : BATerm n → BATerm n → Formula n m
  | mem {n m : ℕ} : BATerm n → Fin m → Formula n m
  | bot {n m : ℕ} : Formula n m
  | imp {n m : ℕ} : Formula n m → Formula n m → Formula n m
  | allNum {n m : ℕ} : Formula (n + 1) m → Formula n m
  | allSet {n m : ℕ} : Formula n (m + 1) → Formula n m
  deriving DecidableEq

/-- A closed two-sorted formula (sentence). -/
public abbrev Sentence := Formula 0 0

namespace Formula

/-- Negation `¬φ`. -/
@[expose] def not {n m : ℕ} (φ : Formula n m) : Formula n m :=
  imp φ bot

/-- Truth `⊤`. -/
@[expose] def top {n m : ℕ} : Formula n m :=
  not bot

/-- Disjunction `φ ∨ ψ`. -/
@[expose] def or {n m : ℕ} (φ ψ : Formula n m) : Formula n m :=
  imp (not φ) ψ

/-- Conjunction `φ ∧ ψ`. -/
@[expose] def and {n m : ℕ} (φ ψ : Formula n m) : Formula n m :=
  not (imp φ (not ψ))

/-- Biconditional `φ ↔ ψ`. -/
@[expose] def iff {n m : ℕ} (φ ψ : Formula n m) : Formula n m :=
  and (imp φ ψ) (imp ψ φ)

/-- Existential number quantifier `∃ x, φ`. -/
@[expose] def exNum {n m : ℕ} (φ : Formula (n + 1) m) : Formula n m :=
  not (allNum (not φ))

/-- Existential set quantifier `∃ X, φ`. -/
@[expose] def exSet {n m : ℕ} (φ : Formula n (m + 1)) : Formula n m :=
  not (allSet (not φ))

/-- Strict inequality `t₁ < t₂`. -/
@[expose] def lt {n m : ℕ} (t₁ t₂ : BATerm n) : Formula n m :=
  and (le t₁ t₂) (not (eq t₁ t₂))

/-- Bounded universal number quantifier `∀ x < t, φ(x)` (variable `0` is bound). -/
@[expose] def bAllNum {n m : ℕ} (t : BATerm n) (φ : Formula (n + 1) m) : Formula n m :=
  allNum (imp (lt (BATerm.var 0) t.weaken) φ)

/-- Bounded existential number quantifier `∃ x < t, φ(x)` (variable `0` is bound). -/
@[expose] def bExNum {n m : ℕ} (t : BATerm n) (φ : Formula (n + 1) m) : Formula n m :=
  not (bAllNum t (not φ))

/-- Bounded universal number quantifier `∀ x ≤ t, φ(x)`. -/
@[expose] def bAllLe {n m : ℕ} (t : BATerm n) (φ : Formula (n + 1) m) : Formula n m :=
  bAllNum (BATerm.add t BATerm.one) φ

/-- Bounded existential number quantifier `∃ x ≤ t, φ(x)`. -/
@[expose] def bExLe {n m : ℕ} (t : BATerm n) (φ : Formula (n + 1) m) : Formula n m :=
  bExNum (BATerm.add t BATerm.one) φ

/-- Iterated universal number quantifier prefix closing all `r` number variables. -/
@[expose] def allNumIter : ∀ {r m : ℕ}, Formula r m → Formula 0 m
  | 0, _, φ => φ
  | _ + 1, _, φ => allNumIter (allNum φ)

/-- Iterated universal set quantifier prefix closing all `k` set variables. -/
@[expose] def allSetIter : ∀ {n k : ℕ}, Formula n k → Formula n 0
  | _, 0, φ => φ
  | _, _ + 1, φ => allSetIter (allSet φ)

/-- Iterated existential set quantifier prefix closing all `k` set variables. -/
@[expose] def exSetIter : ∀ {n k : ℕ}, Formula n k → Formula n 0
  | _, 0, φ => φ
  | _, _ + 1, φ => exSetIter (exSet φ)

/-- Universal closure of a formula over all its free number and set variables. -/
@[expose] def closure {n m : ℕ} (φ : Formula n m) : Sentence :=
  allNumIter (allSetIter φ)

/-- Lift a variable map by fixing `0` and shifting all other indices by `1`. -/
@[expose] def liftFin {n n' : ℕ} (f : Fin n → Fin n') : Fin (n + 1) → Fin (n' + 1) :=
  Fin.cases 0 (fun i => (f i).succ)

/-- Relabel free number and set variables in a formula. -/
@[expose] def relabel {n n' m m' : ℕ} (fn : Fin n → Fin n') (fs : Fin m → Fin m') :
    Formula n m → Formula n' m'
  | eq t₁ t₂ => eq (t₁.relabel fn) (t₂.relabel fn)
  | le t₁ t₂ => le (t₁.relabel fn) (t₂.relabel fn)
  | mem t j => mem (t.relabel fn) (fs j)
  | bot => bot
  | imp φ ψ => imp (φ.relabel fn fs) (ψ.relabel fn fs)
  | allNum φ => allNum (φ.relabel (liftFin fn) fs)
  | allSet φ => allSet (φ.relabel fn (liftFin fs))

/-- Weaken a formula by inserting a fresh number variable at index `0`. -/
@[expose] def weakenNum {n m : ℕ} (φ : Formula n m) : Formula (n + 1) m :=
  φ.relabel Fin.succ id

/-- Weaken a formula by inserting a fresh set variable at index `0`. -/
@[expose] def weakenSet {n m : ℕ} (φ : Formula n m) : Formula n (m + 1) :=
  φ.relabel id Fin.succ

/-- Lift a number-term substitution across a number binder. -/
@[expose] def liftSubstNum {n n' : ℕ} (σ : Fin n → BATerm n') : Fin (n + 1) → BATerm (n' + 1) :=
  Fin.cases (BATerm.var 0) (fun i => (σ i).weaken)

/-- Substitute number terms for all free number variables in a formula. -/
@[expose] def substNum {n n' m : ℕ} (σ : Fin n → BATerm n') : Formula n m → Formula n' m
  | eq t₁ t₂ => eq (t₁.subst σ) (t₂.subst σ)
  | le t₁ t₂ => le (t₁.subst σ) (t₂.subst σ)
  | mem t j => mem (t.subst σ) j
  | bot => bot
  | imp φ ψ => imp (φ.substNum σ) (ψ.substNum σ)
  | allNum φ => allNum (φ.substNum (liftSubstNum σ))
  | allSet φ => allSet (φ.substNum σ)

/-- Substitute term `s` for number variable `0`. -/
@[expose] def substNum0 {n m : ℕ} (φ : Formula (n + 1) m) (s : BATerm n) : Formula n m :=
  φ.substNum (Fin.cases s BATerm.var)

/-- Substitute set variable `j` for set variable `0`. -/
@[expose] def substSet0 {n m : ℕ} (φ : Formula n (m + 1)) (j : Fin m) : Formula n m :=
  φ.relabel id (Fin.cases j id)

end Formula

/-! ## Bounded formula classes ($\Sigma^{1,b}_0$, $\tilde\Sigma^{1,b}_1$) -/

/-- A formula is $\Sigma^{1,b}_0$ (equivalently $\Sigma^b_\infty(\vec X)$) if it contains no set
quantifiers and every number quantifier is bounded. -/
inductive IsSigma1b0 : ∀ {n m : ℕ}, Formula n m → Prop
  | eq {n m : ℕ} (t₁ t₂ : BATerm n) : IsSigma1b0 (Formula.eq (m := m) t₁ t₂)
  | le {n m : ℕ} (t₁ t₂ : BATerm n) : IsSigma1b0 (Formula.le (m := m) t₁ t₂)
  | mem {n m : ℕ} (t : BATerm n) (j : Fin m) : IsSigma1b0 (Formula.mem t j)
  | bot {n m : ℕ} : IsSigma1b0 (Formula.bot (n := n) (m := m))
  | imp {n m : ℕ} {φ ψ : Formula n m} :
      IsSigma1b0 φ → IsSigma1b0 ψ → IsSigma1b0 (Formula.imp φ ψ)
  | bAllNum {n m : ℕ} (t : BATerm n) {φ : Formula (n + 1) m} :
      IsSigma1b0 φ → IsSigma1b0 (Formula.bAllNum t φ)

namespace IsSigma1b0

theorem not {n m : ℕ} {φ : Formula n m} (h : IsSigma1b0 φ) : IsSigma1b0 φ.not :=
  .imp h .bot

theorem top {n m : ℕ} : IsSigma1b0 (Formula.top (n := n) (m := m)) :=
  .not .bot

theorem or {n m : ℕ} {φ ψ : Formula n m} (hφ : IsSigma1b0 φ) (hψ : IsSigma1b0 ψ) :
    IsSigma1b0 (φ.or ψ) :=
  .imp hφ.not hψ

theorem and {n m : ℕ} {φ ψ : Formula n m} (hφ : IsSigma1b0 φ) (hψ : IsSigma1b0 ψ) :
    IsSigma1b0 (φ.and ψ) :=
  (IsSigma1b0.imp hφ hψ.not).not

theorem iff {n m : ℕ} {φ ψ : Formula n m} (hφ : IsSigma1b0 φ) (hψ : IsSigma1b0 ψ) :
    IsSigma1b0 (φ.iff ψ) :=
  (IsSigma1b0.imp hφ hψ).and (IsSigma1b0.imp hψ hφ)

theorem lt {n m : ℕ} (t₁ t₂ : BATerm n) : IsSigma1b0 (Formula.lt (m := m) t₁ t₂) :=
  (IsSigma1b0.le t₁ t₂).and (IsSigma1b0.eq t₁ t₂).not

theorem bExNum {n m : ℕ} (t : BATerm n) {φ : Formula (n + 1) m} (h : IsSigma1b0 φ) :
    IsSigma1b0 (Formula.bExNum t φ) :=
  (IsSigma1b0.bAllNum t h.not).not

theorem bAllLe {n m : ℕ} (t : BATerm n) {φ : Formula (n + 1) m} (h : IsSigma1b0 φ) :
    IsSigma1b0 (Formula.bAllLe t φ) :=
  .bAllNum _ h

theorem bExLe {n m : ℕ} (t : BATerm n) {φ : Formula (n + 1) m} (h : IsSigma1b0 φ) :
    IsSigma1b0 (Formula.bExLe t φ) :=
  .bExNum _ h

theorem relabel {n n' m m' : ℕ} (fn : Fin n → Fin n') (fs : Fin m → Fin m')
    {φ : Formula n m} (h : IsSigma1b0 φ) : IsSigma1b0 (φ.relabel fn fs) := by
  induction h generalizing n' m' with
  | eq _ _ => exact .eq _ _
  | le _ _ => exact .le _ _
  | mem _ _ => exact .mem _ _
  | bot => exact .bot
  | imp _ _ ih₁ ih₂ => exact .imp (ih₁ fn fs) (ih₂ fn fs)
  | bAllNum t _ ih =>
    have hw : t.weaken.relabel (Formula.liftFin fn) = (t.relabel fn).weaken := by
      simp only [BATerm.weaken, BATerm.relabel_comp]
      congr 1
    simpa only [Formula.bAllNum, Formula.relabel, Formula.lt, Formula.and, Formula.not,
      Formula.liftFin, BATerm.relabel, hw, Fin.cases_zero] using
      IsSigma1b0.bAllNum (t.relabel fn) (ih (Formula.liftFin fn) fs)

end IsSigma1b0

/-- A formula with `n` free number variables and no free set variables is $\tilde\Sigma^{1,b}_1$
if it has the form $\exists \vec X \phi(\vec X, \vec z)$ with $\phi \in \Sigma^b_\infty(\vec X)$. -/
@[expose] def IsSigmaTilde1b1 {n : ℕ} (φ : Formula n 0) : Prop :=
  ∃ (k : ℕ) (ψ : Formula n k), IsSigma1b0 ψ ∧ φ = Formula.exSetIter ψ

/-- A sentence is $\forall\tilde\Sigma^{1,b}_1$ if it has the form
$\forall \vec z \exists \vec X \phi(\vec X, \vec z)$ with $\phi \in \Sigma^b_\infty(\vec X)$. -/
@[expose] def IsForallSigmaTilde1b1 (σ : Sentence) : Prop :=
  ∃ (r k : ℕ) (ψ : Formula r k),
    IsSigma1b0 ψ ∧ σ = Formula.allNumIter (Formula.exSetIter ψ)

/-! ## Two-sorted structures and semantics -/

universe u v

/-- A two-sorted structure for the language of two-sorted bounded arithmetic on carriers
`Num` (number sort) and `SetSort` (set sort). -/
structure TwoSortedStruct (Num : Type u) (SetSort : Type v) where
  /-- Witness that the number sort is nonempty. -/
  nonemptyNum : Nonempty Num
  /-- Witness that the set sort is nonempty. -/
  nonemptySet : Nonempty SetSort
  /-- Interpretation of `0`. -/
  zero : Num
  /-- Interpretation of `1`. -/
  one : Num
  /-- Interpretation of addition `+`. -/
  add : Num → Num → Num
  /-- Interpretation of multiplication `*`. -/
  mul : Num → Num → Num
  /-- Interpretation of floor-halving `⌊x / 2⌋`. -/
  half : Num → Num
  /-- Interpretation of the smash function `#`. -/
  smash : Num → Num → Num
  /-- Interpretation of binary length `|x|`. -/
  len : Num → Num
  /-- Interpretation of the order relation `≤` as a subset of `Num × Num`. -/
  leRel : Set (Num × Num)
  /-- Interpretation of set membership `∈` as a subset of `Num × SetSort`. -/
  memRel : Set (Num × SetSort)

/-- Order relation `a ≤ b` in a two-sorted structure. -/
abbrev TwoSortedStruct.le {Num : Type u} {SetSort : Type v}
    (M : TwoSortedStruct Num SetSort) (a b : Num) : Prop :=
  (a, b) ∈ M.leRel

/-- Membership relation `a ∈ X` in a two-sorted structure. -/
abbrev TwoSortedStruct.mem {Num : Type u} {SetSort : Type v}
    (M : TwoSortedStruct Num SetSort) (a : Num) (X : SetSort) : Prop :=
  (a, X) ∈ M.memRel

namespace BATerm

/-- Evaluate a number-sort term in a two-sorted structure. -/
@[expose] def eval {N : Type u} {S : Type v} {n : ℕ} (M : TwoSortedStruct N S) (v : Fin n → N) :
    BATerm n → N
  | var i => v i
  | zero => M.zero
  | one => M.one
  | add t₁ t₂ => M.add (t₁.eval M v) (t₂.eval M v)
  | mul t₁ t₂ => M.mul (t₁.eval M v) (t₂.eval M v)
  | half t => M.half (t.eval M v)
  | smash t₁ t₂ => M.smash (t₁.eval M v) (t₂.eval M v)
  | len t => M.len (t.eval M v)

theorem eval_var {N : Type u} {S : Type v} {n : ℕ} (M : TwoSortedStruct N S) (v : Fin n → N)
    (i : Fin n) : (BATerm.var i).eval M v = v i := rfl

theorem eval_zero {N : Type u} {S : Type v} {n : ℕ} (M : TwoSortedStruct N S) (v : Fin n → N) :
    (BATerm.zero (n := n)).eval M v = M.zero := rfl

theorem eval_one {N : Type u} {S : Type v} {n : ℕ} (M : TwoSortedStruct N S) (v : Fin n → N) :
    (BATerm.one (n := n)).eval M v = M.one := rfl

theorem eval_add {N : Type u} {S : Type v} {n : ℕ} (M : TwoSortedStruct N S) (v : Fin n → N)
    (t₁ t₂ : BATerm n) : (t₁.add t₂).eval M v = M.add (t₁.eval M v) (t₂.eval M v) := rfl

theorem eval_mul {N : Type u} {S : Type v} {n : ℕ} (M : TwoSortedStruct N S) (v : Fin n → N)
    (t₁ t₂ : BATerm n) : (t₁.mul t₂).eval M v = M.mul (t₁.eval M v) (t₂.eval M v) := rfl

theorem eval_half {N : Type u} {S : Type v} {n : ℕ} (M : TwoSortedStruct N S) (v : Fin n → N)
    (t : BATerm n) : t.half.eval M v = M.half (t.eval M v) := rfl

theorem eval_smash {N : Type u} {S : Type v} {n : ℕ} (M : TwoSortedStruct N S) (v : Fin n → N)
    (t₁ t₂ : BATerm n) : (t₁.smash t₂).eval M v = M.smash (t₁.eval M v) (t₂.eval M v) := rfl

theorem eval_len {N : Type u} {S : Type v} {n : ℕ} (M : TwoSortedStruct N S) (v : Fin n → N)
    (t : BATerm n) : t.len.eval M v = M.len (t.eval M v) := rfl

theorem eval_relabel {N : Type u} {S : Type v} {n n' : ℕ} (M : TwoSortedStruct N S)
    (f : Fin n → Fin n') (v : Fin n' → N) (t : BATerm n) :
    (t.relabel f).eval M v = t.eval M (v ∘ f) := by
  induction t with
  | var _ | zero | one => rfl
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | smash _ _ ih₁ ih₂ => simp [relabel, eval, ih₁, ih₂]
  | half _ ih | len _ ih => simp [relabel, eval, ih]

theorem eval_weaken {N : Type u} {S : Type v} {n : ℕ} (M : TwoSortedStruct N S)
    (a : N) (v : Fin n → N) (t : BATerm n) :
    t.weaken.eval M (Fin.cons a v) = t.eval M v := by
  rw [weaken, eval_relabel M]
  rfl

theorem eval_subst {N : Type u} {S : Type v} {n n' : ℕ} (M : TwoSortedStruct N S)
    (σ : Fin n → BATerm n') (v : Fin n' → N) (t : BATerm n) :
    (t.subst σ).eval M v = t.eval M (fun i => (σ i).eval M v) := by
  induction t with
  | var _ | zero | one => rfl
  | add _ _ ih₁ ih₂ | mul _ _ ih₁ ih₂ | smash _ _ ih₁ ih₂ => simp [subst, eval, ih₁, ih₂]
  | half _ ih | len _ ih => simp [subst, eval, ih]

theorem eval_subst0 {N : Type u} {S : Type v} {n : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (t : BATerm (n + 1)) (s : BATerm n) :
    (t.subst0 s).eval M v = t.eval M (Fin.cons (s.eval M v) v) := by
  rw [subst0, eval_subst M]
  congr 1
  ext i
  refine Fin.cases ?_ ?_ i <;> simp [eval]

end BATerm

namespace Formula

/-- Tarski satisfaction of a two-sorted formula in a two-sorted structure. -/
@[expose] def Realize {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) : Formula n m → Prop
  | eq t₁ t₂ => t₁.eval M v = t₂.eval M v
  | le t₁ t₂ => M.le (t₁.eval M v) (t₂.eval M v)
  | mem t j => M.mem (t.eval M v) (V j)
  | bot => False
  | imp φ ψ => φ.Realize M v V → ψ.Realize M v V
  | allNum φ => ∀ a : N, φ.Realize M (Fin.cons a v) V
  | allSet φ => ∀ A : S, φ.Realize M v (Fin.cons A V)

theorem realize_eq {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (t₁ t₂ : BATerm n) :
    (Formula.eq (m := m) t₁ t₂).Realize M v V ↔ t₁.eval M v = t₂.eval M v := Iff.rfl

theorem realize_le {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (t₁ t₂ : BATerm n) :
    (Formula.le (m := m) t₁ t₂).Realize M v V ↔ M.le (t₁.eval M v) (t₂.eval M v) := Iff.rfl

theorem realize_mem {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (t : BATerm n) (j : Fin m) :
    (Formula.mem t j).Realize M v V ↔ M.mem (t.eval M v) (V j) := by rfl

theorem realize_bot {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) :
    (Formula.bot (n := n) (m := m)).Realize M v V ↔ False := Iff.rfl

theorem realize_imp {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (φ ψ : Formula n m) :
    (φ.imp ψ).Realize M v V ↔ (φ.Realize M v V → ψ.Realize M v V) := by rfl

theorem realize_allNum {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (φ : Formula (n + 1) m) :
    φ.allNum.Realize M v V ↔ ∀ a : N, φ.Realize M (Fin.cons a v) V := by rfl

theorem realize_allSet {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (φ : Formula n (m + 1)) :
    φ.allSet.Realize M v V ↔ ∀ A : S, φ.Realize M v (Fin.cons A V) := by rfl

theorem not_eq_imp_bot {n m : ℕ} (φ : Formula n m) : φ.not = φ.imp .bot := rfl

theorem and_eq_not_imp {n m : ℕ} (φ ψ : Formula n m) :
    φ.and ψ = (φ.imp ψ.not).not := rfl

theorem lt_eq_and_not_eq {n m : ℕ} (t₁ t₂ : BATerm n) :
    Formula.lt (m := m) t₁ t₂ = (Formula.le t₁ t₂).and (Formula.eq t₁ t₂).not := rfl

theorem bAllNum_eq_allNum_imp {n m : ℕ} (t : BATerm n) (φ : Formula (n + 1) m) :
    Formula.bAllNum t φ = Formula.allNum (Formula.imp (Formula.lt (BATerm.var 0) t.weaken) φ) :=
  rfl

theorem liftFin_zero {n n' : ℕ} (f : Fin n → Fin n') : liftFin f 0 = 0 := rfl

theorem liftFin_succ {n n' : ℕ} (f : Fin n → Fin n') (i : Fin n) :
    liftFin f i.succ = (f i).succ := rfl

theorem liftSubstNum_zero {n n' : ℕ} (σ : Fin n → BATerm n') :
    liftSubstNum σ 0 = BATerm.var 0 := rfl

theorem liftSubstNum_succ {n n' : ℕ} (σ : Fin n → BATerm n') (i : Fin n) :
    liftSubstNum σ i.succ = (σ i).weaken := rfl

@[simp] theorem realize_not {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (φ : Formula n m) :
    φ.not.Realize M v V ↔ ¬ φ.Realize M v V := by rfl

@[simp] theorem realize_top {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) :
    (Formula.top (n := n) (m := m)).Realize M v V ↔ True := by
  simp [top, Realize]

@[simp] theorem realize_or {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (φ ψ : Formula n m) :
    (φ.or ψ).Realize M v V ↔ φ.Realize M v V ∨ ψ.Realize M v V := by
  simp only [or, realize_not M, realize_imp M]
  tauto

@[simp] theorem realize_and {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (φ ψ : Formula n m) :
    (φ.and ψ).Realize M v V ↔ φ.Realize M v V ∧ ψ.Realize M v V := by
  simp only [and, realize_not M, realize_imp M]
  tauto

@[simp] theorem realize_iff {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (φ ψ : Formula n m) :
    (φ.iff ψ).Realize M v V ↔ (φ.Realize M v V ↔ ψ.Realize M v V) := by
  simp only [iff, realize_and M, realize_imp M]
  tauto

@[simp] theorem realize_exNum {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (φ : Formula (n + 1) m) :
    φ.exNum.Realize M v V ↔ ∃ a : N, φ.Realize M (Fin.cons a v) V := by
  simp only [exNum, realize_not M, realize_allNum M, not_forall, Classical.not_not]

@[simp] theorem realize_exSet {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (φ : Formula n (m + 1)) :
    φ.exSet.Realize M v V ↔ ∃ A : S, φ.Realize M v (Fin.cons A V) := by
  simp only [exSet, realize_not M, realize_allSet M, not_forall, Classical.not_not]

@[simp] theorem realize_lt {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (t₁ t₂ : BATerm n) :
    (Formula.lt t₁ t₂).Realize M v V ↔
      M.le (t₁.eval M v) (t₂.eval M v) ∧ t₁.eval M v ≠ t₂.eval M v := by
  simp [lt, realize_and M, realize_not M, Realize]

@[simp] theorem realize_bAllNum {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (t : BATerm n) (φ : Formula (n + 1) m) :
    (Formula.bAllNum t φ).Realize M v V ↔
      ∀ a : N, M.le a (t.eval M v) ∧ a ≠ t.eval M v → φ.Realize M (Fin.cons a v) V := by
  simp [bAllNum, realize_allNum M, realize_imp M, realize_lt M, BATerm.eval,
    BATerm.eval_weaken M]

@[simp] theorem realize_bExNum {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (t : BATerm n) (φ : Formula (n + 1) m) :
    (Formula.bExNum t φ).Realize M v V ↔
      ∃ a : N, (M.le a (t.eval M v) ∧ a ≠ t.eval M v) ∧ φ.Realize M (Fin.cons a v) V := by
  simp [bExNum, realize_not M, realize_bAllNum M, and_assoc]

theorem realize_bAllLe {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (t : BATerm n) (φ : Formula (n + 1) m) :
    (Formula.bAllLe t φ).Realize M v V ↔
      ∀ a : N, M.le a (M.add (t.eval M v) M.one) ∧ a ≠ M.add (t.eval M v) M.one →
        φ.Realize M (Fin.cons a v) V := by
  simp [bAllLe, realize_bAllNum M, BATerm.eval]

theorem realize_bExLe {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (t : BATerm n) (φ : Formula (n + 1) m) :
    (Formula.bExLe t φ).Realize M v V ↔
      ∃ a : N, (M.le a (M.add (t.eval M v) M.one) ∧ a ≠ M.add (t.eval M v) M.one) ∧
        φ.Realize M (Fin.cons a v) V := by
  simp [bExLe, realize_bExNum M, BATerm.eval]

theorem realize_relabel {N : Type u} {S : Type v} {n n' m m' : ℕ} (M : TwoSortedStruct N S)
    (fn : Fin n → Fin n') (fs : Fin m → Fin m')
    (v : Fin n' → N) (V : Fin m' → S) (φ : Formula n m) :
    (φ.relabel fn fs).Realize M v V ↔ φ.Realize M (v ∘ fn) (V ∘ fs) := by
  induction φ generalizing n' m' with
  | eq t₁ t₂ => simp [relabel, Realize, BATerm.eval_relabel M]
  | le t₁ t₂ => simp [relabel, Realize, BATerm.eval_relabel M]
  | mem t j => simp [relabel, Realize, BATerm.eval_relabel M]
  | bot => rfl
  | imp φ ψ ih₁ ih₂ => simp [relabel, Realize, ih₁, ih₂]
  | allNum φ ih =>
    simp only [relabel, Realize]
    refine forall_congr' fun a => ?_
    rw [ih]
    have hc : Fin.cons a v ∘ liftFin fn = Fin.cons a (v ∘ fn) := by
      ext i
      refine Fin.cases ?_ ?_ i <;> simp [liftFin]
    rw [hc]
  | allSet φ ih =>
    simp only [relabel, Realize]
    refine forall_congr' fun A => ?_
    rw [ih]
    have hc : Fin.cons A V ∘ liftFin fs = Fin.cons A (V ∘ fs) := by
      ext i
      refine Fin.cases ?_ ?_ i <;> simp [liftFin]
    rw [hc]

theorem realize_weakenNum {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (a : N) (v : Fin n → N) (V : Fin m → S) (φ : Formula n m) :
    φ.weakenNum.Realize M (Fin.cons a v) V ↔ φ.Realize M v V := by
  rw [weakenNum, realize_relabel M]
  rfl

theorem realize_weakenSet {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (A : S) (v : Fin n → N) (V : Fin m → S) (φ : Formula n m) :
    φ.weakenSet.Realize M v (Fin.cons A V) ↔ φ.Realize M v V := by
  rw [weakenSet, realize_relabel M]
  rfl

theorem realize_substNum {N : Type u} {S : Type v} {n n' m : ℕ} (M : TwoSortedStruct N S)
    (σ : Fin n → BATerm n') (v : Fin n' → N) (V : Fin m → S) (φ : Formula n m) :
    (φ.substNum σ).Realize M v V ↔ φ.Realize M (fun i => (σ i).eval M v) V := by
  induction φ generalizing n' with
  | eq t₁ t₂ => simp [substNum, Realize, BATerm.eval_subst]
  | le t₁ t₂ => simp [substNum, Realize, BATerm.eval_subst]
  | mem t j => simp [substNum, Realize, BATerm.eval_subst]
  | bot => rfl
  | imp φ ψ ih₁ ih₂ => simp [substNum, Realize, ih₁, ih₂]
  | allNum φ ih =>
    simp only [substNum, Realize]
    refine forall_congr' fun a => ?_
    rw [ih]
    have hc : (fun i => (liftSubstNum σ i).eval M (Fin.cons a v)) =
        Fin.cons a (fun i => (σ i).eval M v) := by
      ext i
      refine Fin.cases ?_ ?_ i <;> simp [liftSubstNum, BATerm.eval, BATerm.eval_weaken]
    rw [hc]
  | allSet φ ih =>
    simp only [substNum, Realize]
    exact forall_congr' fun A => ih σ v (Fin.cons A V)

theorem realize_substNum0 {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (φ : Formula (n + 1) m) (s : BATerm n) :
    (φ.substNum0 s).Realize M v V ↔ φ.Realize M (Fin.cons (s.eval M v) v) V := by
  rw [substNum0, realize_substNum]
  have hc : (fun i => (Fin.cases (motive := fun _ => BATerm n) s BATerm.var i).eval M v) =
      Fin.cons (s.eval M v) v := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp [BATerm.eval]
  rw [hc]

theorem realize_substSet0 {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (V : Fin m → S) (φ : Formula n (m + 1)) (j : Fin m) :
    (φ.substSet0 j).Realize M v V ↔ φ.Realize M v (Fin.cons (V j) V) := by
  rw [substSet0, realize_relabel M]
  have hc : V ∘ Fin.cases j id = Fin.cons (V j) V := by
    ext i
    refine Fin.cases ?_ ?_ i <;> simp
  rw [hc]
  rfl

theorem realize_allNumIter {N : Type u} {S : Type v} {r m : ℕ} (M : TwoSortedStruct N S)
    (V : Fin m → S) (φ : Formula r m) :
    (allNumIter φ).Realize M Fin.elim0 V ↔ ∀ v : Fin r → N, φ.Realize M v V := by
  induction r with
  | zero =>
    simp only [allNumIter]
    exact ⟨fun h v => by rwa [Subsingleton.elim v Fin.elim0], fun h => h Fin.elim0⟩
  | succ r ih =>
    simp only [allNumIter, ih, Realize]
    constructor
    · intro h w
      have hw : w = Fin.cons (w 0) (fun i => w i.succ) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [hw]
      exact h (fun i => w i.succ) (w 0)
    · intro h v a
      exact h (Fin.cons a v)

theorem realize_allSetIter {N : Type u} {S : Type v} {n k : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (φ : Formula n k) :
    (allSetIter φ).Realize M v Fin.elim0 ↔ ∀ V : Fin k → S, φ.Realize M v V := by
  induction k with
  | zero =>
    simp only [allSetIter]
    exact ⟨fun h V => by rwa [Subsingleton.elim V Fin.elim0], fun h => h Fin.elim0⟩
  | succ k ih =>
    simp only [allSetIter, ih, Realize]
    constructor
    · intro h W
      have hW : W = Fin.cons (W 0) (fun i => W i.succ) := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      rw [hW]
      exact h (fun i => W i.succ) (W 0)
    · intro h V A
      exact h (Fin.cons A V)

theorem realize_exSetIter {N : Type u} {S : Type v} {n k : ℕ} (M : TwoSortedStruct N S)
    (v : Fin n → N) (φ : Formula n k) :
    (exSetIter φ).Realize M v Fin.elim0 ↔ ∃ V : Fin k → S, φ.Realize M v V := by
  induction k with
  | zero =>
    simp only [exSetIter]
    exact ⟨fun h => ⟨Fin.elim0, h⟩, fun ⟨V, h⟩ => by rwa [Subsingleton.elim Fin.elim0 V]⟩
  | succ k ih =>
    simp only [exSetIter, ih, realize_exSet]
    constructor
    · rintro ⟨V, A, h⟩
      exact ⟨Fin.cons A V, h⟩
    · rintro ⟨W, h⟩
      refine ⟨fun i => W i.succ, W 0, ?_⟩
      have hW : Fin.cons (W 0) (fun i => W i.succ) = W := by
        ext i; refine Fin.cases ?_ ?_ i <;> simp
      rwa [hW]

theorem realize_closure {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (φ : Formula n m) :
    φ.closure.Realize M Fin.elim0 Fin.elim0 ↔
      ∀ (v : Fin n → N) (V : Fin m → S), φ.Realize M v V := by
  rw [closure, realize_allNumIter]
  exact forall_congr' fun v => realize_allSetIter M v φ

end Formula

/-- A two-sorted structure models a set of sentences. -/
@[expose] def TwoSortedStruct.Models {N : Type u} {S : Type v}
    (M : TwoSortedStruct N S) (T : Set Sentence) : Prop :=
  ∀ σ ∈ T, σ.Realize M Fin.elim0 Fin.elim0

/-- Semantic consistency (satisfiability in a two-sorted structure). -/
@[expose] def Consistent (T : Set Sentence) : Prop :=
  ∃ (N : Type) (S : Type) (M : TwoSortedStruct N S), M.Models T

/-- Semantic entailment in two-sorted first-order logic. -/
@[expose] def Entails (T : Set Sentence) (σ : Sentence) : Prop :=
  ∀ (N : Type) (S : Type) (M : TwoSortedStruct N S),
    M.Models T → σ.Realize M Fin.elim0 Fin.elim0

/-! ## Two-sorted first-order Hilbert proof system and soundness -/

/-- A standard two-sorted first-order Hilbert proof system with equality axioms. -/
inductive Provable (T : Set Sentence) : ∀ {n m : ℕ}, Formula n m → Prop
  | ax {σ : Sentence} : σ ∈ T → Provable T σ
  | propK {n m : ℕ} (φ ψ : Formula n m) : Provable T (φ.imp (ψ.imp φ))
  | propS {n m : ℕ} (φ ψ χ : Formula n m) :
      Provable T ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | propDN {n m : ℕ} (φ : Formula n m) : Provable T (φ.not.not.imp φ)
  | mp {n m : ℕ} {φ ψ : Formula n m} :
      Provable T (φ.imp ψ) → Provable T φ → Provable T ψ
  | genNum {n m : ℕ} {φ : Formula (n + 1) m} :
      Provable T φ → Provable T φ.allNum
  | genSet {n m : ℕ} {φ : Formula n (m + 1)} :
      Provable T φ → Provable T φ.allSet
  | allNumElim {n m : ℕ} (φ : Formula (n + 1) m) (t : BATerm n) :
      Provable T (φ.allNum.imp (φ.substNum0 t))
  | allSetElim {n m : ℕ} (φ : Formula n (m + 1)) (j : Fin m) :
      Provable T (φ.allSet.imp (φ.substSet0 j))
  | allNumDist {n m : ℕ} (φ : Formula n m) (ψ : Formula (n + 1) m) :
      Provable T ((φ.weakenNum.imp ψ).allNum.imp (φ.imp ψ.allNum))
  | allSetDist {n m : ℕ} (φ : Formula n m) (ψ : Formula n (m + 1)) :
      Provable T ((φ.weakenSet.imp ψ).allSet.imp (φ.imp ψ.allSet))
  | eqRefl {n m : ℕ} (t : BATerm n) : Provable T (Formula.eq (m := m) t t)
  | eqSubst {n m : ℕ} (φ : Formula (n + 1) m) (t₁ t₂ : BATerm n) :
      Provable T ((Formula.eq t₁ t₂).imp ((φ.substNum0 t₁).imp (φ.substNum0 t₂)))

/-- Soundness of the two-sorted Hilbert calculus: every provable formula holds in every model. -/
theorem Provable.sound {T : Set Sentence} {n m : ℕ} {φ : Formula n m} (h : Provable T φ)
    {N : Type u} {S : Type v} (M : TwoSortedStruct N S) (hM : M.Models T)
    (v : Fin n → N) (V : Fin m → S) :
    φ.Realize M v V := by
  induction h with
  | ax hσ =>
    rw [Subsingleton.elim v Fin.elim0, Subsingleton.elim V Fin.elim0]
    exact hM _ hσ
  | propK _ _ => intro h1 _; exact h1
  | propS _ _ _ => intro h1 h2 h3; exact h1 h3 (h2 h3)
  | propDN _ => intro h1; exact Classical.byContradiction h1
  | mp _ _ ih₁ ih₂ => exact ih₁ v V (ih₂ v V)
  | genNum _ ih => intro a; exact ih (Fin.cons a v) V
  | genSet _ ih => intro A; exact ih v (Fin.cons A V)
  | allNumElim φ t =>
    intro h1
    rw [Formula.realize_substNum0]
    exact h1 (t.eval M v)
  | allSetElim φ j =>
    intro h1
    rw [Formula.realize_substSet0]
    exact h1 (V j)
  | allNumDist φ ψ =>
    intro h1 h2 a
    exact h1 a ((Formula.realize_weakenNum M a v V φ).mpr h2)
  | allSetDist φ ψ =>
    intro h1 h2 A
    exact h1 A ((Formula.realize_weakenSet M A v V φ).mpr h2)
  | eqRefl _ => rfl
  | eqSubst φ t₁ t₂ =>
    intro heq h1
    rw [Formula.realize_substNum0] at h1 ⊢
    rw [← heq]
    exact h1

theorem not_entails_of_countermodel {T : Set Sentence} {σ : Sentence}
    {N S : Type} (M : TwoSortedStruct N S) (hM : M.Models T)
    (hσ : ¬ σ.Realize M Fin.elim0 Fin.elim0) :
    ¬ Entails T σ :=
  fun h => hσ (h N S M hM)

theorem not_provable_of_not_entails {T : Set Sentence} {σ : Sentence} (h : ¬ Entails T σ) :
    ¬ Provable T σ :=
  fun hp => h (fun _ _ M hM => hp.sound M hM Fin.elim0 Fin.elim0)

/-! ## The standard model $\mathbb{N}$ with bounded subsets -/

/-- Bounded subsets of `ℕ` (the set sort of the standard two-sorted model). -/
@[expose] def BddSet : Type := { S : Set ℕ // ∃ B : ℕ, ∀ x ∈ S, x < B }

/-- The standard two-sorted model: number sort `ℕ`, set sort all bounded subsets of `ℕ`. -/
@[expose] def StdModel : TwoSortedStruct ℕ BddSet where
  nonemptyNum := ⟨0⟩
  nonemptySet := ⟨⟨∅, 0, by simp⟩⟩
  zero := 0
  one := 1
  add := (· + ·)
  mul := (· * ·)
  half := (· / 2)
  smash := fun x y => 2 ^ (x.size * y.size)
  len := Nat.size
  leRel := { p | p.1 ≤ p.2 }
  memRel := { p | p.1 ∈ p.2.1 }

/-- Standard Cantor pairing function on `ℕ`. -/
@[expose] def cantorPair (a b : ℕ) : ℕ :=
  (a + b) * (a + b + 1) / 2 + b

theorem cantorPair_eq (a b : ℕ) :
    cantorPair a b = (a + b) * (a + b + 1) / 2 + b := rfl

theorem cantorPair_injective {a₁ b₁ a₂ b₂ : ℕ}
    (h : cantorPair a₁ b₁ = cantorPair a₂ b₂) : a₁ = a₂ ∧ b₁ = b₂ := by
  have htri : ∀ s : ℕ, 2 * (s * (s + 1) / 2) = s * (s + 1) := fun s => by
    have hev : Even (s * (s + 1)) := Nat.even_mul_succ_self s
    rcases hev with ⟨k, hk⟩
    omega
  have h1 := htri (a₁ + b₁)
  have h2 := htri (a₂ + b₂)
  have hsum : a₁ + b₁ = a₂ + b₂ := by
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hgt
    · have hle : a₁ + b₁ + 1 ≤ a₂ + b₂ := hlt
      have hsq : (a₁ + b₁ + 1) * (a₁ + b₁ + 2) ≤ (a₂ + b₂) * (a₂ + b₂ + 1) :=
        Nat.mul_le_mul hle (by omega)
      simp only [cantorPair] at h
      nlinarith
    · have hle : a₂ + b₂ + 1 ≤ a₁ + b₁ := hgt
      have hsq : (a₂ + b₂ + 1) * (a₂ + b₂ + 2) ≤ (a₁ + b₁) * (a₁ + b₁ + 1) :=
        Nat.mul_le_mul hle (by omega)
      simp only [cantorPair] at h
      nlinarith
  simp only [cantorPair, hsum] at h
  omega

theorem eval_natConst_std {n : ℕ} (v : Fin n → ℕ) (k : ℕ) :
    (BATerm.natConst k).eval StdModel v = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    cases k with
    | zero => rfl
    | succ k' =>
      change (BATerm.natConst (k' + 1)).eval StdModel v + 1 = k' + 2
      rw [ih]

theorem eval_pair_std {n : ℕ} (v : Fin n → ℕ) (t₁ t₂ : BATerm n) :
    (BATerm.pair t₁ t₂).eval StdModel v = cantorPair (t₁.eval StdModel v) (t₂.eval StdModel v) :=
  rfl

private theorem size_two_pow_pred (m : ℕ) (hm : 1 ≤ m) :
    (2 ^ m / 2).size = m := by
  have hdiv : 2 ^ m / 2 = 2 ^ (m - 1) := by
    cases m with
    | zero => omega
    | succ k => simp [Nat.pow_succ]
  rw [hdiv, Nat.size_pow]
  omega

theorem eval_pow2_std {n : ℕ} (v : Fin n → ℕ) (c : ℕ) (y : BATerm n) :
    (BATerm.pow2 c y).eval StdModel v = 2 ^ ((y.eval StdModel v).size ^ c) := by
  induction c with
  | zero => rfl
  | succ c ih =>
    cases c with
    | zero =>
      change 2 ^ ((y.eval StdModel v).size * Nat.size 1) = 2 ^ ((y.eval StdModel v).size ^ 1)
      simp
    | succ c' =>
      change 2 ^ (((BATerm.pow2 (c' + 1) y).eval StdModel v / 2).size *
        (y.eval StdModel v).size) = 2 ^ ((y.eval StdModel v).size ^ (c' + 2))
      rw [ih]
      by_cases hy : (y.eval StdModel v).size = 0
      · simp [hy]
      · have hpos : 1 ≤ (y.eval StdModel v).size ^ (c' + 1) :=
          Nat.one_le_pow _ _ (Nat.pos_of_ne_zero hy)
        rw [size_two_pow_pred _ hpos, ← pow_succ]

/-! ## Bounded arithmetic theories: `BASIC`, `T2Rel`, `V02`, and `∀Σ̃¹ᵇ₁(ℕ)` -/

/-- Buss's standard quantifier-free `BASIC` axioms (closed universally), fixing the basic
properties of `{0, 1, +, ·, ⌊·/2⌋, #, |·|, ≤}` including linear order, arithmetic, length,
and smash laws. -/
@[expose] def BASIC : Set Sentence :=
  let v0 {n} : BATerm (n + 1) := BATerm.var 0
  let v1 {n} : BATerm (n + 2) := BATerm.var 1
  let v2 {n} : BATerm (n + 3) := BATerm.var 2
  let v3 {n} : BATerm (n + 4) := BATerm.var 3
  let two {n} : BATerm n := BATerm.add BATerm.one BATerm.one
  { -- Order axioms
    (Formula.le (m := 0) (v0 (n := 0)) v0).closure,
    (Formula.imp (Formula.and (Formula.le (m := 0) (v0 (n := 1)) v1)
      (Formula.le v1 v0)) (Formula.eq v0 v1)).closure,
    (Formula.imp (Formula.and (Formula.le (m := 0) (v0 (n := 2)) v1)
      (Formula.le v1 v2)) (Formula.le v0 v2)).closure,
    (Formula.or (Formula.le (m := 0) (v0 (n := 1)) v1) (Formula.le v1 v0)).closure,
    (Formula.le (m := 0) BATerm.zero (v0 (n := 0))).closure,
    (Formula.not (Formula.eq (m := 0) (BATerm.add (v0 (n := 0)) BATerm.one) BATerm.zero)).closure,
    (Formula.iff (Formula.le (m := 0) (v0 (n := 1)) (BATerm.add v1 BATerm.one))
      (Formula.or (Formula.le v0 v1) (Formula.eq v0 (BATerm.add v1 BATerm.one)))).closure,
    (Formula.iff (Formula.lt (m := 0) (v0 (n := 1)) v1)
      (Formula.le (BATerm.add v0 BATerm.one) v1)).closure,
    (Formula.or (Formula.eq (m := 0) (v0 (n := 0)) BATerm.zero)
      (Formula.bExNum v0 (Formula.eq (BATerm.add (BATerm.var 0) BATerm.one)
        (BATerm.var 1)))).closure,
    -- Addition axioms
    (Formula.eq (m := 0) (BATerm.add (v0 (n := 0)) BATerm.zero) v0).closure,
    (Formula.eq (m := 0) (BATerm.add (v0 (n := 1)) v1) (BATerm.add v1 v0)).closure,
    (Formula.eq (m := 0) (BATerm.add (BATerm.add (v0 (n := 2)) v1) v2)
      (BATerm.add v0 (BATerm.add v1 v2))).closure,
    (Formula.iff (Formula.le (m := 0) (v0 (n := 2)) v1)
      (Formula.le (BATerm.add v0 v2) (BATerm.add v1 v2))).closure,
    -- Multiplication axioms
    (Formula.eq (m := 0) (BATerm.mul (v0 (n := 0)) BATerm.zero) BATerm.zero).closure,
    (Formula.eq (m := 0) (BATerm.mul (v0 (n := 0)) BATerm.one) v0).closure,
    (Formula.eq (m := 0) (BATerm.mul (v0 (n := 1)) v1) (BATerm.mul v1 v0)).closure,
    (Formula.eq (m := 0) (BATerm.mul (BATerm.mul (v0 (n := 2)) v1) v2)
      (BATerm.mul v0 (BATerm.mul v1 v2))).closure,
    (Formula.eq (m := 0) (BATerm.mul (v0 (n := 2)) (BATerm.add v1 v2))
      (BATerm.add (BATerm.mul v0 v1) (BATerm.mul v0 v2))).closure,
    (Formula.imp (Formula.le (m := 0) (v0 (n := 2)) v1)
      (Formula.le (BATerm.mul v0 v2) (BATerm.mul v1 v2))).closure,
    -- Half axioms
    (Formula.or (Formula.eq (m := 0) (v0 (n := 0))
        (BATerm.mul two (BATerm.half v0)))
      (Formula.eq (m := 0) (v0 (n := 0))
        (BATerm.add (BATerm.mul two (BATerm.half v0))
          BATerm.one))).closure,
    (Formula.le (m := 0) (BATerm.half (v0 (n := 0))) v0).closure,
    (Formula.eq (m := 0) (BATerm.half (BATerm.mul two (v0 (n := 0)))) v0).closure,
    (Formula.eq (m := 0)
      (BATerm.half (BATerm.add (BATerm.mul two (v0 (n := 0))) BATerm.one)) v0).closure,
    -- Length and smash axioms
    (Formula.eq (n := 0) (m := 0) (BATerm.len BATerm.zero) BATerm.zero).closure,
    (Formula.eq (n := 0) (m := 0) (BATerm.len BATerm.one) BATerm.one).closure,
    (Formula.imp (Formula.not (Formula.eq (m := 0) (v0 (n := 0)) BATerm.zero))
      (Formula.eq (BATerm.len (BATerm.mul two v0))
        (BATerm.add (BATerm.len v0) BATerm.one))).closure,
    (Formula.eq (m := 0)
      (BATerm.len (BATerm.add (BATerm.mul two (v0 (n := 0))) BATerm.one))
      (BATerm.add (BATerm.len v0) BATerm.one)).closure,
    (Formula.imp (Formula.le (m := 0) (v0 (n := 1)) v1)
      (Formula.le (BATerm.len v0) (BATerm.len v1))).closure,
    (Formula.le (m := 0) (BATerm.len (v0 (n := 0))) v0).closure,
    (Formula.eq (m := 0) (BATerm.len (BATerm.smash (v0 (n := 1)) v1))
      (BATerm.add (BATerm.mul (BATerm.len v0) (BATerm.len v1)) BATerm.one)).closure,
    (Formula.eq (m := 0) (BATerm.smash (v0 (n := 0)) BATerm.zero) BATerm.one).closure,
    (Formula.imp (Formula.not (Formula.eq (m := 0) (v0 (n := 0)) BATerm.zero))
      (Formula.eq (BATerm.smash BATerm.one (BATerm.mul two v0))
        (BATerm.mul two (BATerm.smash BATerm.one v0)))).closure,
    (Formula.eq (m := 0)
      (BATerm.smash BATerm.one (BATerm.add (BATerm.mul two (v0 (n := 0))) BATerm.one))
      (BATerm.mul two (BATerm.smash BATerm.one v0))).closure,
    (Formula.eq (m := 0) (BATerm.smash (v0 (n := 1)) v1) (BATerm.smash v1 v0)).closure,
    (Formula.le (m := 0) BATerm.one (BATerm.smash (v0 (n := 1)) v1)).closure,
    (Formula.imp (Formula.eq (m := 0) (BATerm.len (v0 (n := 2))) (BATerm.len v1))
      (Formula.eq (BATerm.smash v0 v2) (BATerm.smash v1 v2))).closure,
    (Formula.imp
      (Formula.eq (m := 0) (BATerm.len (v0 (n := 3)))
        (BATerm.add (BATerm.len v1) (BATerm.len v2)))
      (Formula.eq (BATerm.smash v0 v3)
        (BATerm.mul (BATerm.smash v1 v3) (BATerm.smash v2 v3)))).closure,
    -- Cantor pairing injectivity (follows from BASIC arithmetic, included as universal axiom)
    (Formula.imp (Formula.eq (m := 0)
        (BATerm.pair (BATerm.var (n := 4) 0) (BATerm.var 1))
        (BATerm.pair (BATerm.var 2) (BATerm.var 3)))
      (Formula.and (Formula.eq (BATerm.var 0) (BATerm.var 2))
        (Formula.eq (BATerm.var 1) (BATerm.var 3)))).closure }

theorem basic_is_closure_sigma1b0 {σ : Sentence} (hσ : σ ∈ BASIC) :
    ∃ (n : ℕ) (φ : Formula n 0), IsSigma1b0 φ ∧ σ = φ.closure := by
  simp only [BASIC, Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals refine ⟨_, _, ?_, rfl⟩
  · exact .le _ _
  · exact ((IsSigma1b0.le _ _).and (.le _ _)).imp (.eq _ _)
  · exact ((IsSigma1b0.le _ _).and (.le _ _)).imp (.le _ _)
  · exact (IsSigma1b0.le _ _).or (.le _ _)
  · exact .le _ _
  · exact (IsSigma1b0.eq _ _).not
  · exact (IsSigma1b0.le _ _).iff ((IsSigma1b0.le _ _).or (.eq _ _))
  · exact (IsSigma1b0.lt _ _).iff (.le _ _)
  · exact (IsSigma1b0.eq _ _).or (IsSigma1b0.bExNum _ (.eq _ _))
  · exact .eq _ _
  · exact .eq _ _
  · exact .eq _ _
  · exact (IsSigma1b0.le _ _).iff (.le _ _)
  · exact .eq _ _
  · exact .eq _ _
  · exact .eq _ _
  · exact .eq _ _
  · exact .eq _ _
  · exact (IsSigma1b0.le _ _).imp (.le _ _)
  · exact (IsSigma1b0.eq _ _).or (.eq _ _)
  · exact .le _ _
  · exact .eq _ _
  · exact .eq _ _
  · exact .eq _ _
  · exact .eq _ _
  · exact (IsSigma1b0.eq _ _).not.imp (.eq _ _)
  · exact .eq _ _
  · exact (IsSigma1b0.le _ _).imp (.le _ _)
  · exact .le _ _
  · exact .eq _ _
  · exact .eq _ _
  · exact (IsSigma1b0.eq _ _).not.imp (.eq _ _)
  · exact .eq _ _
  · exact .eq _ _
  · exact .le _ _
  · exact (IsSigma1b0.eq _ _).imp (.eq _ _)
  · exact (IsSigma1b0.eq _ _).imp (.eq _ _)
  · exact (IsSigma1b0.eq _ _).imp ((IsSigma1b0.eq _ _).and (.eq _ _))

theorem basic_mem_le_refl :
    (Formula.le (m := 0) (BATerm.var (n := 1) 0) (BATerm.var 0)).closure ∈ BASIC := by
  simp [BASIC]

theorem basic_mem_le_antisymm :
    (Formula.imp
      (Formula.and (Formula.le (m := 0) (BATerm.var (n := 2) 0) (BATerm.var 1))
        (Formula.le (BATerm.var 1) (BATerm.var 0)))
      (Formula.eq (BATerm.var 0) (BATerm.var 1))).closure ∈ BASIC := by
  simp [BASIC]

theorem basic_mem_le_trans :
    (Formula.imp
      (Formula.and (Formula.le (m := 0) (BATerm.var (n := 3) 0) (BATerm.var 1))
        (Formula.le (BATerm.var 1) (BATerm.var 2)))
      (Formula.le (BATerm.var 0) (BATerm.var 2))).closure ∈ BASIC := by
  simp [BASIC]

theorem basic_mem_le_total :
    (Formula.or (Formula.le (m := 0) (BATerm.var (n := 2) 0) (BATerm.var 1))
      (Formula.le (BATerm.var 1) (BATerm.var 0))).closure ∈ BASIC := by
  simp [BASIC]

theorem basic_mem_zero_le :
    (Formula.le (m := 0) BATerm.zero (BATerm.var (n := 1) 0)).closure ∈ BASIC := by
  simp [BASIC]

theorem basic_mem_add_one_ne_zero :
    (Formula.not (Formula.eq (m := 0)
      (BATerm.add (BATerm.var (n := 1) 0) BATerm.one) BATerm.zero)).closure ∈ BASIC := by
  simp [BASIC]

theorem basic_mem_le_add_one_iff :
    (Formula.iff
      (Formula.le (m := 0) (BATerm.var (n := 2) 0) (BATerm.add (BATerm.var 1) BATerm.one))
      (Formula.or (Formula.le (BATerm.var 0) (BATerm.var 1))
        (Formula.eq (BATerm.var 0) (BATerm.add (BATerm.var 1) BATerm.one)))).closure ∈ BASIC := by
  simp [BASIC]

theorem basic_mem_lt_iff_add_one_le :
    (Formula.iff (Formula.lt (m := 0) (BATerm.var (n := 2) 0) (BATerm.var 1))
      (Formula.le (BATerm.add (BATerm.var 0) BATerm.one) (BATerm.var 1))).closure ∈ BASIC := by
  simp [BASIC]

theorem basic_mem_zero_or_succ :
    (Formula.or (Formula.eq (m := 0) (BATerm.var (n := 1) 0) BATerm.zero)
      (Formula.bExNum (BATerm.var 0)
        (Formula.eq (BATerm.add (BATerm.var 0) BATerm.one) (BATerm.var 1)))).closure ∈ BASIC := by
  simp [BASIC]

theorem basic_mem_add_zero :
    (Formula.eq (m := 0) (BATerm.add (BATerm.var (n := 1) 0) BATerm.zero)
      (BATerm.var 0)).closure ∈ BASIC := by
  simp [BASIC]

theorem basic_mem_add_comm :
    (Formula.eq (m := 0) (BATerm.add (BATerm.var (n := 2) 0) (BATerm.var 1))
      (BATerm.add (BATerm.var 1) (BATerm.var 0))).closure ∈ BASIC := by
  simp [BASIC]

theorem basic_mem_add_assoc :
    (Formula.eq (m := 0)
      (BATerm.add (BATerm.add (BATerm.var (n := 3) 0) (BATerm.var 1)) (BATerm.var 2))
      (BATerm.add (BATerm.var 0) (BATerm.add (BATerm.var 1) (BATerm.var 2)))).closure ∈ BASIC := by
  simp [BASIC]

theorem basic_mem_add_le_add_right_iff :
    (Formula.iff (Formula.le (m := 0) (BATerm.var (n := 3) 0) (BATerm.var 1))
      (Formula.le (BATerm.add (BATerm.var 0) (BATerm.var 2))
        (BATerm.add (BATerm.var 1) (BATerm.var 2)))).closure ∈ BASIC := by
  simp [BASIC]

theorem basic_mem_mul_comm :
    (Formula.eq (m := 0) (BATerm.mul (BATerm.var (n := 2) 0) (BATerm.var 1))
      (BATerm.mul (BATerm.var 1) (BATerm.var 0))).closure ∈ BASIC := by
  simp [BASIC]

theorem basic_mem_mul_le_mul_right :
    (Formula.imp (Formula.le (m := 0) (BATerm.var (n := 3) 0) (BATerm.var 1))
      (Formula.le (BATerm.mul (BATerm.var 0) (BATerm.var 2))
        (BATerm.mul (BATerm.var 1) (BATerm.var 2)))).closure ∈ BASIC := by
  simp [BASIC]

theorem basic_mem_half_le :
    (Formula.le (m := 0) (BATerm.half (BATerm.var (n := 1) 0)) (BATerm.var 0)).closure ∈ BASIC := by
  simp [BASIC]

theorem basic_mem_pair_inj :
    (Formula.imp (Formula.eq (m := 0)
        (BATerm.pair (BATerm.var (n := 4) 0) (BATerm.var 1))
        (BATerm.pair (BATerm.var 2) (BATerm.var 3)))
      (Formula.and (Formula.eq (BATerm.var 0) (BATerm.var 2))
        (Formula.eq (BATerm.var 1) (BATerm.var 3)))).closure ∈ BASIC := by
  simp [BASIC]

private theorem size_two_mul {x : ℕ} (hx : x ≠ 0) : (2 * x).size = x.size + 1 := by
  have h1 : 2 * x < 2 ^ (x.size + 1) := by
    have hlt : x < 2 ^ x.size := Nat.size_le.mp le_rfl
    rw [pow_succ']
    omega
  have h2 : 2 ^ x.size ≤ 2 * x := by
    have hpos : 0 < x.size := Nat.lt_size.mpr (Nat.one_le_iff_ne_zero.mpr hx)
    have hle : 2 ^ (x.size - 1) ≤ x := Nat.lt_size.mp (by omega)
    have hpow : 2 ^ x.size = 2 * 2 ^ (x.size - 1) := by
      cases hs : x.size with
      | zero => omega
      | succ k => simp [pow_succ']
    omega
  exact le_antisymm (Nat.size_le.mpr h1) (Nat.lt_size.mpr h2)

private theorem size_two_mul_add_one (x : ℕ) : (2 * x + 1).size = x.size + 1 := by
  have h1 : 2 * x + 1 < 2 ^ (x.size + 1) := by
    have hlt : x < 2 ^ x.size := Nat.size_le.mp le_rfl
    rw [pow_succ']
    omega
  have h2 : 2 ^ x.size ≤ 2 * x + 1 := by
    rcases eq_or_ne x 0 with rfl | hx
    · simp
    · have hpos : 0 < x.size := Nat.lt_size.mpr (Nat.one_le_iff_ne_zero.mpr hx)
      have hle : 2 ^ (x.size - 1) ≤ x := Nat.lt_size.mp (by omega)
      have hpow : 2 ^ x.size = 2 * 2 ^ (x.size - 1) := by
        cases hs : x.size with
        | zero => omega
        | succ k => simp [pow_succ']
      omega
  exact le_antisymm (Nat.size_le.mpr h1) (Nat.lt_size.mpr h2)

theorem stdModel_models_BASIC : StdModel.Models BASIC := by
  intro σ hσ
  simp only [BASIC, Set.mem_insert_iff, Set.mem_singleton_iff] at hσ
  rcases hσ with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  all_goals rw [Formula.realize_closure]
  all_goals intro v _
  · exact Nat.le_refl _
  · rw [Formula.Realize, Formula.realize_and]; exact fun ⟨h1, h2⟩ => Nat.le_antisymm h1 h2
  · rw [Formula.Realize, Formula.realize_and]; exact fun ⟨h1, h2⟩ => Nat.le_trans h1 h2
  · rw [Formula.realize_or]; exact Nat.le_total _ _
  · exact Nat.zero_le _
  · rw [Formula.realize_not]; change ¬ v 0 + 1 = 0; omega
  · rw [Formula.realize_iff, Formula.realize_or]
    change v 0 ≤ v 1 + 1 ↔ v 0 ≤ v 1 ∨ v 0 = v 1 + 1; omega
  · rw [Formula.realize_iff, Formula.realize_lt]
    change v 0 ≤ v 1 ∧ v 0 ≠ v 1 ↔ v 0 + 1 ≤ v 1; omega
  · rw [Formula.realize_or, Formula.realize_bExNum]
    change v 0 = 0 ∨ ∃ a : ℕ, (a ≤ v 0 ∧ a ≠ v 0) ∧ a + 1 = v 0
    rcases Nat.eq_zero_or_pos (v 0) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨v 0 - 1, ⟨by omega, by omega⟩, by omega⟩
  · change v 0 + 0 = v 0; omega
  · change v 0 + v 1 = v 1 + v 0; omega
  · change v 0 + v 1 + v 2 = v 0 + (v 1 + v 2); omega
  · rw [Formula.realize_iff]
    change v 0 ≤ v 1 ↔ v 0 + v 2 ≤ v 1 + v 2; omega
  · change v 0 * 0 = 0; simp
  · change v 0 * 1 = v 0; simp
  · exact Nat.mul_comm _ _
  · exact Nat.mul_assoc _ _ _
  · exact Nat.mul_add _ _ _
  · exact fun h => Nat.mul_le_mul_right (v 2) h
  · rw [Formula.realize_or]
    change v 0 = (1 + 1) * (v 0 / 2) ∨ v 0 = (1 + 1) * (v 0 / 2) + 1; omega
  · exact Nat.div_le_self _ _
  · change ((1 + 1) * v 0) / 2 = v 0; omega
  · change ((1 + 1) * v 0 + 1) / 2 = v 0; omega
  · change Nat.size 0 = 0; simp
  · change Nat.size 1 = 1; simp
  · intro hne
    change v 0 ≠ 0 at hne
    change ((1 + 1) * v 0).size = (v 0).size + 1
    have h2 : (1 + 1) * v 0 = 2 * v 0 := by ring
    rw [h2]
    exact size_two_mul hne
  · change ((1 + 1) * v 0 + 1).size = (v 0).size + 1
    have h2 : (1 + 1) * v 0 + 1 = 2 * v 0 + 1 := by ring
    rw [h2]
    exact size_two_mul_add_one (v 0)
  · exact Nat.size_le_size
  · change (v 0).size ≤ v 0; exact Nat.size_le.mpr Nat.lt_two_pow_self
  · change (2 ^ ((v 0).size * (v 1).size)).size = (v 0).size * (v 1).size + 1
    exact Nat.size_pow
  · change 2 ^ ((v 0).size * Nat.size 0) = 1; simp
  · intro hne
    change v 0 ≠ 0 at hne
    change 2 ^ (Nat.size 1 * ((1 + 1) * v 0).size) = (1 + 1) * 2 ^ (Nat.size 1 * (v 0).size)
    have h2 : (1 + 1) * v 0 = 2 * v 0 := by ring
    rw [Nat.size_one, one_mul, one_mul, h2, size_two_mul hne, pow_succ']
  · change 2 ^ (Nat.size 1 * ((1 + 1) * v 0 + 1).size) =
      (1 + 1) * 2 ^ (Nat.size 1 * (v 0).size)
    have h2 : (1 + 1) * v 0 + 1 = 2 * v 0 + 1 := by ring
    rw [Nat.size_one, one_mul, one_mul, h2, size_two_mul_add_one (v 0), pow_succ']
  · change 2 ^ ((v 0).size * (v 1).size) = 2 ^ ((v 1).size * (v 0).size)
    rw [Nat.mul_comm]
  · exact Nat.one_le_two_pow
  · intro hlen
    change 2 ^ ((v 0).size * (v 2).size) = 2 ^ ((v 1).size * (v 2).size)
    change (v 0).size = (v 1).size at hlen
    rw [hlen]
  · intro hlen
    change 2 ^ ((v 0).size * (v 3).size) =
      2 ^ ((v 1).size * (v 3).size) * 2 ^ ((v 2).size * (v 3).size)
    change (v 0).size = (v 1).size + (v 2).size at hlen
    rw [hlen, add_mul, pow_add]
  · rw [Formula.Realize, Formula.realize_and]
    exact cantorPair_injective

/-- The induction axiom for `φ(x, y₁, ..., y_n; X₁, ..., X_m)` (variable `0` is the induction
variable):
`∀ z ∀ y⃗ ∀ X⃗, (φ(0) ∧ (∀ y < z, φ(y) → φ(y + 1))) → φ(z)`. -/
@[expose] def IndAxiom {n m : ℕ} (φ : Formula (n + 1) m) : Sentence :=
  let φ' : Formula (n + 2) m := φ.relabel (Formula.liftFin Fin.succ) id
  let base : Formula (n + 1) m := φ'.substNum0 BATerm.zero
  let step : Formula (n + 1) m :=
    Formula.bAllNum (BATerm.var 0)
      (Formula.imp φ'
        ((φ'.relabel (Formula.liftFin Fin.succ) id).substNum0
          (BATerm.add (BATerm.var 0) BATerm.one)))
  let concl : Formula (n + 1) m := φ'.substNum0 (BATerm.var 0)
  (Formula.imp (Formula.and base step) concl).closure

theorem realize_indAxiom {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (φ : Formula (n + 1) m) :
    (IndAxiom φ).Realize M Fin.elim0 Fin.elim0 ↔
      ∀ (v : Fin n → N) (V : Fin m → S) (z : N),
        φ.Realize M (Fin.cons M.zero v) V →
        (∀ y : N, (M.le y z ∧ y ≠ z) →
          φ.Realize M (Fin.cons y v) V → φ.Realize M (Fin.cons (M.add y M.one) v) V) →
        φ.Realize M (Fin.cons z v) V := by
  simp only [IndAxiom, Formula.realize_closure, Formula.Realize, Formula.realize_and,
    Formula.realize_bAllNum, Formula.realize_substNum0, Formula.realize_relabel,
    BATerm.eval]
  have hfn : ∀ (a z : N) (w : Fin n → N),
      (Fin.cons a (Fin.cons z w)) ∘ Formula.liftFin Fin.succ = Fin.cons a w := fun a z w => by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [Formula.liftFin]
  have hfn3 : ∀ (y z : N) (w : Fin n → N),
      ((Fin.cons (M.add y M.one) (Fin.cons y (Fin.cons z w))) ∘ Formula.liftFin Fin.succ) ∘
        Formula.liftFin Fin.succ = Fin.cons (M.add y M.one) w := fun y z w => by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [Formula.liftFin]
  constructor
  · intro h v V z h0 hstep
    have hz := h (Fin.cons z v) V
    simp only [Fin.cons_zero, hfn, hfn3] at hz
    exact hz ⟨h0, hstep⟩
  · intro h w V ⟨h0, hstep⟩
    have hw : w = Fin.cons (w 0) (fun i => w i.succ) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp
    rw [hw] at h0 hstep ⊢
    simp only [Fin.cons_zero, hfn, hfn3] at h0 hstep ⊢
    exact h (fun i => w i.succ) V (w 0) h0 hstep

/-- Bounded comprehension axiom for `φ(x, y₁, ..., y_n; X₁, ..., X_m)`:
`∀ b ∀ y⃗ ∀ X⃗, ∃ Y, ∀ x < b, (x ∈ Y ↔ φ(x, y⃗, X⃗))`. -/
@[expose] def CAAxiom {n m : ℕ} (φ : Formula (n + 1) m) : Sentence :=
  let φ' : Formula (n + 2) (m + 1) :=
    (φ.relabel (Formula.liftFin Fin.succ) Fin.succ)
  let body : Formula (n + 1) m :=
    Formula.exSet
      (Formula.bAllNum (BATerm.var 0)
        (Formula.iff (Formula.mem (BATerm.var 0) 0) φ'))
  body.closure

theorem realize_caAxiom {N : Type u} {S : Type v} {n m : ℕ} (M : TwoSortedStruct N S)
    (φ : Formula (n + 1) m) :
    (CAAxiom φ).Realize M Fin.elim0 Fin.elim0 ↔
      ∀ (v : Fin n → N) (V : Fin m → S) (b : N),
        ∃ Y : S, ∀ x : N, (M.le x b ∧ x ≠ b) →
          (M.mem x Y ↔ φ.Realize M (Fin.cons x v) V) := by
  simp only [CAAxiom, Formula.realize_closure, Formula.realize_exSet, Formula.realize_bAllNum,
    Formula.realize_iff, Formula.Realize, Formula.realize_relabel, BATerm.eval]
  have hfn : ∀ (x b : N) (w : Fin n → N),
      (Fin.cons x (Fin.cons b w)) ∘ Formula.liftFin Fin.succ = Fin.cons x w := fun x b w => by
    ext i; refine Fin.cases ?_ ?_ i <;> simp [Formula.liftFin]
  constructor
  · intro h v V b
    obtain ⟨Y, hY⟩ := h (Fin.cons b v) V
    refine ⟨Y, fun x hx => ?_⟩
    simpa [hfn] using hY x hx
  · intro h w V
    have hw : w = Fin.cons (w 0) (fun i => w i.succ) := by
      ext i; refine Fin.cases ?_ ?_ i <;> simp
    rw [hw]
    obtain ⟨Y, hY⟩ := h (fun i => w i.succ) V (w 0)
    refine ⟨Y, fun x hx => ?_⟩
    simpa [hfn] using hY x hx

/-- The two-sorted bounded arithmetic theory $V^0_2 = \mathrm{BASIC} + \Sigma^{1,b}_0\text{-IND} +
\Sigma^{1,b}_0\text{-CA}$. -/
@[expose] def V02 : Set Sentence :=
  BASIC ∪
    { σ | ∃ (n m : ℕ) (φ : Formula (n + 1) m), IsSigma1b0 φ ∧ σ = IndAxiom φ } ∪
    { σ | ∃ (n m : ℕ) (φ : Formula (n + 1) m), IsSigma1b0 φ ∧ σ = CAAxiom φ }

/-- Satisfaction of the relativized theory $T_2(\vec X) = \mathrm{BASIC} +
\Sigma^b_\infty(\vec X)\text{-IND}$ in a structure `M` with fixed predicate tuple `V`. -/
@[expose] def ModelsT2Rel {N : Type u} {S : Type v} {m : ℕ}
    (M : TwoSortedStruct N S) (V : Fin m → S) : Prop :=
  M.Models BASIC ∧
    ∀ (n : ℕ) (φ : Formula (n + 1) m), IsSigma1b0 φ →
      ∀ (v : Fin n → N) (z : N),
        φ.Realize M (Fin.cons M.zero v) V →
        (∀ y : N, (M.le y z ∧ y ≠ z) →
          φ.Realize M (Fin.cons y v) V → φ.Realize M (Fin.cons (M.add y M.one) v) V) →
        φ.Realize M (Fin.cons z v) V

/-- Definition 1.4 (`def:St_1` in Thapen 2025): the theory $\forall\tilde\Sigma^{1,b}_1(\mathbb{N})$
consisting of every sentence of the form $\forall \vec z \exists \vec X \phi(\vec X, \vec z)$
(with $\phi \in \Sigma^b_\infty(\vec X)$) that is true in the standard model. -/
@[expose] def ForallSigmaTilde1b1True : Set Sentence :=
  { σ : Sentence | IsForallSigmaTilde1b1 σ ∧ σ.Realize StdModel Fin.elim0 Fin.elim0 }

theorem stdModel_models_V02 : StdModel.Models V02 := by
  intro σ hσ
  rcases hσ with (hB | ⟨n, m, φ, _, rfl⟩) | ⟨n, m, φ, _, rfl⟩
  · exact stdModel_models_BASIC σ hB
  · rw [realize_indAxiom]
    intro v V z h0 hstep
    induction z with
    | zero => exact h0
    | succ k ih =>
      have hk : k ≤ k + 1 ∧ k ≠ k + 1 := ⟨Nat.le_succ k, Nat.ne_of_lt (Nat.lt_succ_self k)⟩
      exact hstep k hk
        (ih fun y hy => hstep y ⟨le_trans hy.1 (Nat.le_succ k),
          Nat.ne_of_lt (Nat.lt_succ_of_le hy.1)⟩)
  · rw [realize_caAxiom]
    intro v V b
    refine ⟨⟨{ x : ℕ | x < b ∧ φ.Realize StdModel (Fin.cons x v) V }, b, fun _ hx => hx.1⟩, ?_⟩
    intro x hx
    have hlt : x < b := lt_of_le_of_ne hx.1 hx.2
    exact ⟨fun h => h.2, fun h => ⟨hlt, h⟩⟩

theorem stdModel_models_forallSigmaTilde1b1True : StdModel.Models ForallSigmaTilde1b1True :=
  fun _ h => h.2

end Papers.arxiv_2504_03320
