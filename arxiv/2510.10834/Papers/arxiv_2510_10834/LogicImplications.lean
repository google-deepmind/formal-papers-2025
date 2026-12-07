module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jeffrey Shallit, "The Tribonacci constant
   and finite automata", arXiv:2510.10834 (v2), https://arxiv.org/abs/2510.10834v2. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.ModelTheory.Definability
public import Mathlib.ModelTheory.Semantics
public import Mathlib.ModelTheory.Syntax
public import Papers.arxiv_2510_10834.AdditionAutomaton

import Mathlib.Tactic.FinCases

/-!
# First-Order Tribonacci Arithmetic and Büchi–Bruyère Recognizability

This module formalizes the first-order model-theoretic framework and the Tribonacci analogue of the
Büchi–Bruyère theorem used in Section 5 ("Implications for logic", lines 272–305) of Jeffrey
Shallit, *The Tribonacci constant and finite automata* (`arXiv:2510.10834v2`), parameterized over
any convention $V'(0) = c \in \mathbb{N}$ for the value of the smallest-Tribonacci-summand function
at $0$:

1. **First-order language and structures $\langle \mathbb{N}, +, V'_c(n) \rangle$**
   (`tribLogicFunc`, `tribLogicLang`, `tribValuationWithZero`, `tribLogicStructureWithZero`,
   `tribLogicStructure`, `tribLogicTheory`):
   - the algebraic first-order language `tribLogicLang` with binary addition `+` and unary
     smallest-Tribonacci-summand valuation $V'$,
   - the parameterized family `tribLogicStructureWithZero c : tribLogicLang.Structure ℕ` setting
     $V'_c(0) = c$ and $V'_c(n) = V'(n)$ for $n \ge 1$ (with `tribLogicStructure` at $c = 0$),
   - term constructors `addTribTerm`, `vpTribTerm` and `@[simp]` realization lemmas.
2. **Parameter-free first-order formulas for $0$, $1$, $\le$, $<$, and Tribonacci numbers**
   (`zeroTribFormula`, `leTribFormula`, `ltTribFormula`, `isTribNumFormula`, `oneTribFormula`).
3. **Büchi–Bruyère theorem for $\langle \mathbb{N}, +, V'_c(n) \rangle$**
   (`isTribonacciRecognizable_const`, `isTribonacciRecognizable_tribValuationWithZero`,
   `isTribonacciRecognizable_term_graph_withZero`,
   `isTribonacciRecognizable_realize_boundedFormula_withZero`,
   `isTribonacciRecognizable_of_definable_withZero`, and the $c = 0$ specializations).
4. **Section 5 reductions for $a(n) = \lfloor \psi n \rfloor$**
   (`isTribonacciSynchronized_of_exists_boundedFormula_withZero`,
   `isTribonacciSynchronized_of_definable_graph_withZero`,
   `isTribonacciSynchronized_of_definable₂_withZero`, and the $c = 0$ specializations).

## Source correspondence

* `trib2.tex`, Section 5 (lines 272–305, `arXiv:2510.10834v2`).
-/

public section

namespace Papers.arxiv_2510_10834

open FirstOrder FirstOrder.Language

/-! ### 1. First-Order Language and Structures $\langle \mathbb{N}, +, V'_c(n) \rangle$ -/

/-- Function symbols of the first-order structure $\langle \mathbb{N}, +, V'(n) \rangle$
(Section 5, line 287 of `arXiv:2510.10834v2`). -/
inductive tribLogicFunc : ℕ → Type
  /-- The binary addition symbol `+`. -/
  | add : tribLogicFunc 2
  /-- The unary smallest-Tribonacci-summand valuation symbol `V'`. -/
  | vp : tribLogicFunc 1
  deriving DecidableEq

/-- The algebraic first-order language of Tribonacci arithmetic
$\langle \mathbb{N}, +, V'(n) \rangle$, with function symbols `+` (arity $2$) and `V'` (arity $1$)
and no relation symbols. -/
@[expose]
def tribLogicLang : FirstOrder.Language where
  Functions := tribLogicFunc
  Relations _ := Empty

/-- Definitional unfolding of `tribLogicLang`. -/
theorem tribLogicLang_def :
    tribLogicLang = { Functions := tribLogicFunc, Relations := fun _ ↦ Empty } := rfl

/-- `tribLogicLang` has no relation symbols and is therefore an algebraic first-order language. -/
instance instIsAlgebraicTribLogicLang : tribLogicLang.IsAlgebraic :=
  fun _ ↦ inferInstanceAs (IsEmpty Empty)

/-- Explicit equivalence between `tribLogicLang.Symbols` and `Fin 2`. -/
def tribLogicSymbolsEquiv : tribLogicLang.Symbols ≃ Fin 2 where
  toFun
    | .inl ⟨2, .add⟩ => 0
    | .inl ⟨1, .vp⟩ => 1
    | .inr ⟨_, r⟩ => r.elim
  invFun
    | 0 => .inl ⟨2, tribLogicFunc.add⟩
    | 1 => .inl ⟨1, tribLogicFunc.vp⟩
  left_inv
    | .inl ⟨2, .add⟩ => rfl
    | .inl ⟨1, .vp⟩ => rfl
    | .inr ⟨_, r⟩ => r.elim
  right_inv
    | ⟨0, _⟩ => rfl
    | ⟨1, _⟩ => rfl

/-- Finite enumeration of `tribLogicLang.Symbols`. -/
instance instFintypeTribLogicSymbols : Fintype tribLogicLang.Symbols :=
  Fintype.ofEquiv (Fin 2) tribLogicSymbolsEquiv.symm

/-- The symbol cardinality of `tribLogicLang` is $2$. -/
@[simp]
theorem card_tribLogicLang : tribLogicLang.card = 2 := by
  have h := Fintype.card_congr tribLogicSymbolsEquiv
  rw [Language.card, Cardinal.mk_fintype, h]
  rfl

/-- Parameterized smallest-Tribonacci-summand valuation $V'_c(n)$ taking an arbitrary convention
value $c \in \mathbb{N}$ at $n = 0$ and agreeing with `tribValuation n` for all $n \ge 1$. -/
def tribValuationWithZero (c : ℕ) (n : ℕ) : ℕ :=
  if n = 0 then c else tribValuation n

theorem tribValuationWithZero_def (c n : ℕ) :
    tribValuationWithZero c n = if n = 0 then c else tribValuation n := by rfl

@[simp]
theorem tribValuationWithZero_zero (c : ℕ) : tribValuationWithZero c 0 = c := by
  simp [tribValuationWithZero_def]

theorem tribValuationWithZero_of_ne_zero (c : ℕ) {n : ℕ} (hn : n ≠ 0) :
    tribValuationWithZero c n = tribValuation n := by
  simp [tribValuationWithZero_def, hn]

@[simp]
theorem tribValuationWithZero_zero_eq : tribValuationWithZero 0 = tribValuation := by
  funext n
  rw [tribValuationWithZero_def]
  split_ifs with h
  · simp [h]
  · rfl

/-- First-order structure $\langle \mathbb{N}, +, V'_c(n) \rangle$ on $\mathbb{N}$, interpreting
`tribLogicFunc.add` as `(· + ·)` and `tribLogicFunc.vp` as `tribValuationWithZero c` (arbitrary
convention $V'(0) = c \in \mathbb{N}$). -/
@[expose, instance_reducible]
def tribLogicStructureWithZero (c : ℕ) : tribLogicLang.Structure ℕ where
  funMap
    | .add, v => v 0 + v 1
    | .vp, v => tribValuationWithZero c (v 0)
  RelMap r _ := (IsEmpty.false r).elim

/-- The standard first-order structure $\langle \mathbb{N}, +, V'(n) \rangle$ on $\mathbb{N}$
with convention $V'(0) = 0$. -/
@[expose, instance_reducible]
def tribLogicStructure : tribLogicLang.Structure ℕ :=
  tribLogicStructureWithZero 0

/-- Scoped standard `tribLogicLang.Structure ℕ` instance on $\mathbb{N}$ ($V'(0) = 0$). -/
scoped instance instTribLogicStructureNat : tribLogicLang.Structure ℕ :=
  tribLogicStructure

/-- The binary addition symbol `tribLogicFunc.add` typed in `tribLogicLang.Functions 2`. -/
abbrev addTribFunc : tribLogicLang.Functions 2 := tribLogicFunc.add

/-- The unary valuation symbol `tribLogicFunc.vp` typed in `tribLogicLang.Functions 1`. -/
abbrev vpTribFunc : tribLogicLang.Functions 1 := tribLogicFunc.vp

/-- Binary sum term $t_1 + t_2$ in `tribLogicLang.Term α`. -/
@[expose]
def addTribTerm {α : Type*} (t₁ t₂ : tribLogicLang.Term α) : tribLogicLang.Term α :=
  Functions.apply₂ addTribFunc t₁ t₂

/-- Unary valuation term $V'(t)$ in `tribLogicLang.Term α`. -/
@[expose]
def vpTribTerm {α : Type*} (t : tribLogicLang.Term α) : tribLogicLang.Term α :=
  Functions.apply₁ vpTribFunc t

@[simp]
theorem funMap_addTribFunc_withZero (c : ℕ) (v : Fin 2 → ℕ) :
    @Structure.funMap tribLogicLang ℕ (tribLogicStructureWithZero c) 2 tribLogicFunc.add v =
      v 0 + v 1 := rfl

@[simp]
theorem funMap_vpTribFunc_withZero (c : ℕ) (v : Fin 1 → ℕ) :
    @Structure.funMap tribLogicLang ℕ (tribLogicStructureWithZero c) 1 tribLogicFunc.vp v =
      tribValuationWithZero c (v 0) := rfl

@[simp]
theorem funMap_addTribFunc (v : Fin 2 → ℕ) :
    Structure.funMap (L := tribLogicLang) tribLogicFunc.add v = v 0 + v 1 := rfl

theorem funMap_vpTribFunc (v : Fin 1 → ℕ) :
    Structure.funMap (L := tribLogicLang) tribLogicFunc.vp v = tribValuation (v 0) := by
  change tribValuationWithZero 0 (v 0) = tribValuation (v 0)
  rw [tribValuationWithZero_zero_eq]

@[simp]
theorem realize_func_add {α : Type*} (v : α → ℕ) (ts : Fin 2 → tribLogicLang.Term α) :
    (Term.func (L := tribLogicLang) tribLogicFunc.add ts).realize v =
      (ts 0).realize v + (ts 1).realize v := rfl

@[simp]
theorem realize_func_vp {α : Type*} (v : α → ℕ) (ts : Fin 1 → tribLogicLang.Term α) :
    (Term.func (L := tribLogicLang) tribLogicFunc.vp ts).realize v =
      tribValuation ((ts 0).realize v) := by
  change tribValuationWithZero 0 ((ts 0).realize v) = tribValuation ((ts 0).realize v)
  rw [tribValuationWithZero_zero_eq]

/-- Realization of `addTribTerm t₁ t₂` in $\langle \mathbb{N}, +, V'(n) \rangle$ is
`t₁.realize v + t₂.realize v`. -/
@[simp]
theorem realize_addTribTerm {α : Type*} (v : α → ℕ) (t₁ t₂ : tribLogicLang.Term α) :
    (addTribTerm t₁ t₂).realize v = t₁.realize v + t₂.realize v := rfl

/-- Realization of `vpTribTerm t` in $\langle \mathbb{N}, +, V'(n) \rangle$ is
`tribValuation (t.realize v)`. -/
@[simp]
theorem realize_vpTribTerm {α : Type*} (v : α → ℕ) (t : tribLogicLang.Term α) :
    (vpTribTerm t).realize v = tribValuation (t.realize v) := by
  change tribValuationWithZero 0 (t.realize v) = tribValuation (t.realize v)
  rw [tribValuationWithZero_zero_eq]

@[simp]
theorem relabel_addTribTerm {α β : Type*} (g : α → β) (t₁ t₂ : tribLogicLang.Term α) :
    (addTribTerm t₁ t₂).relabel g = addTribTerm (t₁.relabel g) (t₂.relabel g) := by
  change Term.func addTribFunc _ = Term.func addTribFunc ![t₁.relabel g, t₂.relabel g]
  exact congr rfl (funext fun i ↦ by fin_cases i <;> rfl)

@[simp]
theorem relabel_vpTribTerm {α β : Type*} (g : α → β) (t : tribLogicLang.Term α) :
    (vpTribTerm t).relabel g = vpTribTerm (t.relabel g) := by
  change Term.func vpTribFunc _ = Term.func vpTribFunc ![t.relabel g]
  exact congr rfl (funext fun i ↦ by fin_cases i; rfl)

/-- The complete first-order theory of the structure $\langle \mathbb{N}, +, V'(n) \rangle$. -/
def tribLogicTheory : tribLogicLang.Theory :=
  tribLogicLang.completeTheory ℕ

@[simp]
theorem mem_tribLogicTheory_iff (φ : tribLogicLang.Sentence) :
    φ ∈ tribLogicTheory ↔ ℕ ⊨ φ := Iff.rfl

/-- `ℕ` equipped with `tribLogicStructure` is a model of `tribLogicTheory`. -/
theorem models_tribLogicTheory_nat : ℕ ⊨ tribLogicTheory :=
  Language.model_completeTheory

/-! ### 2. First-Order Expressibility of $0$, $1$, Order, and Tribonacci Numbers -/

/-- Parameter-free bounded formula $t + t = t$ defining $t = 0$ in
$\langle \mathbb{N}, +, V'(n) \rangle$. -/
def zeroTribFormula {α : Type*} {n : ℕ} (t : tribLogicLang.Term (α ⊕ Fin n)) :
    tribLogicLang.BoundedFormula α n :=
  (addTribTerm t t).bdEqual t

/-- In $\langle \mathbb{N}, +, V'(n) \rangle$, `zeroTribFormula t` holds if and only if $t$
evaluates to $0$. -/
@[simp]
theorem realize_zeroTribFormula {α : Type*} {n : ℕ} (v : α → ℕ) (xs : Fin n → ℕ)
    (t : tribLogicLang.Term (α ⊕ Fin n)) :
    (zeroTribFormula t).Realize v xs ↔ t.realize (Sum.elim v xs) = 0 := by
  simp only [zeroTribFormula, BoundedFormula.realize_bdEqual, realize_addTribTerm]
  omega

/-- Parameter-free bounded formula $\exists z,\, t_1 + z = t_2$ defining $t_1 \le t_2$ in
$\langle \mathbb{N}, +, V'(n) \rangle$. -/
def leTribFormula {α : Type*} {n : ℕ} (t₁ t₂ : tribLogicLang.Term (α ⊕ Fin n)) :
    tribLogicLang.BoundedFormula α n :=
  (addTribTerm (t₁.relabel (Sum.map id Fin.castSucc)) (&(Fin.last n)) ='
    t₂.relabel (Sum.map id Fin.castSucc)).ex

/-- In $\langle \mathbb{N}, +, V'(n) \rangle$, `leTribFormula t₁ t₂` holds if and only if
$t_1 \le t_2$. -/
@[simp]
theorem realize_leTribFormula {α : Type*} {n : ℕ} (v : α → ℕ) (xs : Fin n → ℕ)
    (t₁ t₂ : tribLogicLang.Term (α ⊕ Fin n)) :
    (leTribFormula t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) ≤ t₂.realize (Sum.elim v xs) := by
  rw [leTribFormula, BoundedFormula.realize_ex, le_iff_exists_add]
  have hrel (t : tribLogicLang.Term (α ⊕ Fin n)) (z : ℕ) :
      (t.relabel (Sum.map id Fin.castSucc)).realize (Sum.elim v (Fin.snoc xs z)) =
        t.realize (Sum.elim v xs) := by
    rw [Term.realize_relabel]
    congr 1
    ext x
    cases x <;> simp
  refine exists_congr fun z ↦ ?_
  simp [BoundedFormula.realize_bdEqual, hrel, eq_comm]

/-- Parameter-free bounded formula $\exists z,\, \neg(z + z = z) \wedge t_1 + z = t_2$ defining
strict inequality $t_1 < t_2$ in $\langle \mathbb{N}, +, V'(n) \rangle$. -/
def ltTribFormula {α : Type*} {n : ℕ} (t₁ t₂ : tribLogicLang.Term (α ⊕ Fin n)) :
    tribLogicLang.BoundedFormula α n :=
  ((zeroTribFormula (&(Fin.last n))).not ⊓
    (addTribTerm (t₁.relabel (Sum.map id Fin.castSucc)) (&(Fin.last n)) ='
      t₂.relabel (Sum.map id Fin.castSucc))).ex

/-- In $\langle \mathbb{N}, +, V'(n) \rangle$, `ltTribFormula t₁ t₂` holds if and only if
$t_1 < t_2$. -/
@[simp]
theorem realize_ltTribFormula {α : Type*} {n : ℕ} (v : α → ℕ) (xs : Fin n → ℕ)
    (t₁ t₂ : tribLogicLang.Term (α ⊕ Fin n)) :
    (ltTribFormula t₁ t₂).Realize v xs ↔
      t₁.realize (Sum.elim v xs) < t₂.realize (Sum.elim v xs) := by
  rw [ltTribFormula, BoundedFormula.realize_ex]
  have hrel (t : tribLogicLang.Term (α ⊕ Fin n)) (z : ℕ) :
      (t.relabel (Sum.map id Fin.castSucc)).realize (Sum.elim v (Fin.snoc xs z)) =
        t.realize (Sum.elim v xs) := by
    rw [Term.realize_relabel]
    congr 1
    ext x
    cases x <;> simp
  simp only [BoundedFormula.realize_inf, BoundedFormula.realize_not, realize_zeroTribFormula,
    BoundedFormula.realize_bdEqual, realize_addTribTerm, hrel, Function.comp_apply,
    Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  constructor
  · rintro ⟨z, hz, heq⟩
    omega
  · intro hlt
    exact ⟨t₂.realize (Sum.elim v xs) - t₁.realize (Sum.elim v xs), by omega, by omega⟩

/-- Parameter-free bounded formula $\neg(t + t = t) \wedge V'(t) = t$ characterizing the positive
fixed points of $V'$ (the Tribonacci numbers $T_i$ for $i \ge 2$). -/
def isTribNumFormula {α : Type*} {n : ℕ} (t : tribLogicLang.Term (α ⊕ Fin n)) :
    tribLogicLang.BoundedFormula α n :=
  (zeroTribFormula t).not ⊓ ((vpTribTerm t).bdEqual t)

/-- Realization of `isTribNumFormula t` in $\langle \mathbb{N}, +, V'(n) \rangle$. -/
@[simp]
theorem realize_isTribNumFormula {α : Type*} {n : ℕ} (v : α → ℕ) (xs : Fin n → ℕ)
    (t : tribLogicLang.Term (α ⊕ Fin n)) :
    (isTribNumFormula t).Realize v xs ↔
      t.realize (Sum.elim v xs) ≠ 0 ∧
        tribValuation (t.realize (Sum.elim v xs)) = t.realize (Sum.elim v xs) := by
  simp [isTribNumFormula]

/-- Every Tribonacci number $T_{i+2}$ ($i \in \mathbb{N}$) satisfies `isTribNumFormula`. -/
theorem realize_isTribNumFormula_tribonacci (i : ℕ) :
    (isTribNumFormula (&(0 : Fin 1) : tribLogicLang.Term (Empty ⊕ Fin 1))).Realize
      Empty.elim ![tribonacci (i + 2)] := by
  rw [realize_isTribNumFormula]
  have hpos : 0 < tribonacci (i + 2) := tribonacci_pos (by omega)
  simp [hpos.ne', tribValuation_tribonacci]

/-- Parameter-free bounded formula $\neg(t + t = t) \wedge \forall y,\, (y < t \to y + y = y)$
defining $t = 1$ in $\langle \mathbb{N}, +, V'(n) \rangle$. -/
def oneTribFormula {α : Type*} {n : ℕ} (t : tribLogicLang.Term (α ⊕ Fin n)) :
    tribLogicLang.BoundedFormula α n :=
  (zeroTribFormula t).not ⊓
    ((ltTribFormula (&(Fin.last n)) (t.relabel (Sum.map id Fin.castSucc))).imp
      (zeroTribFormula (&(Fin.last n)))).all

/-- In $\langle \mathbb{N}, +, V'(n) \rangle$, `oneTribFormula t` holds if and only if $t$
evaluates to $1$. -/
@[simp]
theorem realize_oneTribFormula {α : Type*} {n : ℕ} (v : α → ℕ) (xs : Fin n → ℕ)
    (t : tribLogicLang.Term (α ⊕ Fin n)) :
    (oneTribFormula t).Realize v xs ↔ t.realize (Sum.elim v xs) = 1 := by
  rw [oneTribFormula, BoundedFormula.realize_inf, BoundedFormula.realize_not,
    realize_zeroTribFormula, BoundedFormula.realize_all]
  have hrel (z : ℕ) :
      (t.relabel (Sum.map id Fin.castSucc)).realize (Sum.elim v (Fin.snoc xs z)) =
        t.realize (Sum.elim v xs) := by
    rw [Term.realize_relabel]
    congr 1
    ext x
    cases x <;> simp
  simp only [BoundedFormula.realize_imp, realize_ltTribFormula, realize_zeroTribFormula, hrel,
    Function.comp_apply, Term.realize_var, Sum.elim_inr, Fin.snoc_last]
  constructor
  · rintro ⟨hne, hmin⟩
    by_contra hne1
    have hgt : 1 < t.realize (Sum.elim v xs) := by omega
    exact absurd (hmin 1 hgt) one_ne_zero
  · intro heq
    rw [heq]
    exact ⟨one_ne_zero, fun y hy ↦ by omega⟩

/-! ### 3. Closure of `IsTribonacciRecognizable` under Constants, $V'_c$, and Composition -/

/-- The empty relation $\emptyset \subseteq \mathbb{N}^k$ is Tribonacci-recognizable for every
arity $k \in \mathbb{N}$. -/
theorem isTribonacciRecognizable_empty (k : ℕ) :
    IsTribonacciRecognizable (∅ : Set (Fin k → ℕ)) := by
  simpa using (isTribonacciRecognizable_univ k).compl

/-- Every constant singleton $\{v \in \mathbb{N}^1 \mid v_0 = c\}$ ($c \in \mathbb{N}$) is
Tribonacci-recognizable. -/
theorem isTribonacciRecognizable_const (c : ℕ) :
    IsTribonacciRecognizable {v : Fin 1 → ℕ | v 0 = c} := by
  induction c with
  | zero => exact isTribonacciRecognizable_zero
  | succ c ih =>
    have h1 : IsTribonacciRecognizable {x : Fin 2 → ℕ | x 1 = c} :=
      ih.comap ![1]
    have h2 : IsTribonacciRecognizable {x : Fin 2 → ℕ | x 1 + 1 = x 0} :=
      isTribonacciRecognizable_succ.comap ![1, 0]
    convert (h1.inter h2).ex using 1
    ext v
    simp only [Set.mem_ofPred_eq, Set.mem_inter_iff]
    constructor
    · intro h
      refine ⟨c, ?_, ?_⟩
      · simp [Fin.snoc]
      · simpa [Fin.snoc] using h.symm
    · rintro ⟨y, hy1, hy2⟩
      have hc : y = c := by simpa [Fin.snoc] using hy1
      have hs : y + 1 = v 0 := by simpa [Fin.snoc] using hy2
      omega

/-- Coordinate constant relation $\{v \in \mathbb{N}^k \mid v_i = c\}$ is
Tribonacci-recognizable. -/
theorem isTribonacciRecognizable_coord_eq_const {k : ℕ} (i : Fin k) (c : ℕ) :
    IsTribonacciRecognizable {v : Fin k → ℕ | v i = c} := by
  simpa using (isTribonacciRecognizable_const c).comap ![i]

/-- Coordinate equality relation $\{v \in \mathbb{N}^k \mid v_i = v_j\}$ is
Tribonacci-recognizable. -/
theorem isTribonacciRecognizable_coord_eq {k : ℕ} (i j : Fin k) :
    IsTribonacciRecognizable {v : Fin k → ℕ | v i = v j} := by
  simpa using isTribonacciRecognizable_eq.comap ![i, j]

/-- For every convention $c \in \mathbb{N}$ on $V'(0) = c$, the graph of `tribValuationWithZero c`
is Tribonacci-recognizable. -/
theorem isTribonacciRecognizable_tribValuationWithZero (c : ℕ) :
    IsTribonacciRecognizable {v : Fin 2 → ℕ | tribValuationWithZero c (v 0) = v 1} := by
  have h0 : IsTribonacciRecognizable {v : Fin 2 → ℕ | v 0 = 0 ∧ v 1 = c} :=
    (isTribonacciRecognizable_coord_eq_const (0 : Fin 2) 0).inter
      (isTribonacciRecognizable_coord_eq_const (1 : Fin 2) c)
  have hpos : IsTribonacciRecognizable {v : Fin 2 → ℕ | v 0 ≠ 0 ∧ tribValuation (v 0) = v 1} :=
    (isTribonacciRecognizable_coord_eq_const (0 : Fin 2) 0).compl.inter
      isTribonacciRecognizable_tribValuation
  convert h0.union hpos using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_union, tribValuationWithZero_def]
  by_cases hv : v 0 = 0 <;> simp [hv, eq_comm]

/-- Coordinate map sending the first $k$ indices of `Fin (k + 1)` to `0, ..., k - 1` in
`Fin (k + 2)` and the last index `Fin.last k` to `Fin.last (k + 1)` (skipping index $k$). -/
private def liftIdx (k : ℕ) : Fin (k + 1) → Fin (k + 2) :=
  Fin.snoc (fun i : Fin k ↦ i.castSucc.castSucc) (Fin.last (k + 1))

@[simp]
private lemma init_comp_liftIdx {k : ℕ} (w : Fin (k + 2) → ℕ) :
    Fin.init (fun j : Fin (k + 1) ↦ w (liftIdx k j)) = Fin.init (Fin.init w) := by
  funext i
  simp [Fin.init, liftIdx, Fin.snoc_castSucc]

@[simp]
private lemma last_comp_liftIdx (k : ℕ) :
    liftIdx k (Fin.last k) = Fin.last (k + 1) := by
  simp [liftIdx, Fin.snoc_last]

@[simp]
private lemma init_comp_liftIdx_castSucc {k : ℕ} (w : Fin (k + 3) → ℕ) :
    Fin.init (fun j : Fin (k + 1) ↦ w (liftIdx k j).castSucc) =
      Fin.init (Fin.init (Fin.init w)) := by
  funext i
  simp [Fin.init, liftIdx, Fin.snoc_castSucc]

@[simp]
private lemma init_comp_liftIdx_two {k : ℕ} (w : Fin (k + 3) → ℕ) :
    Fin.init (fun j : Fin (k + 1) ↦ w (liftIdx (k + 1) (liftIdx k j))) =
      Fin.init (Fin.init (Fin.init w)) := by
  funext i
  simp [Fin.init, liftIdx, Fin.snoc_castSucc]

/-- If the graphs of two functions $f_1, f_2 : \mathbb{N}^k \to \mathbb{N}$ are
Tribonacci-recognizable, then their equalizer $\{v \in \mathbb{N}^k \mid f_1(v) = f_2(v)\}$ is
Tribonacci-recognizable. -/
theorem isTribonacciRecognizable_eq_of_graphs {k : ℕ} (f₁ f₂ : (Fin k → ℕ) → ℕ)
    (hf₁ : IsTribonacciRecognizable {v : Fin (k + 1) → ℕ | f₁ (Fin.init v) = v (Fin.last k)})
    (hf₂ : IsTribonacciRecognizable {v : Fin (k + 1) → ℕ | f₂ (Fin.init v) = v (Fin.last k)}) :
    IsTribonacciRecognizable {v : Fin k → ℕ | f₁ v = f₂ v} := by
  convert (hf₁.inter hf₂).ex using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, Fin.init_snoc, Fin.snoc_last]
  exact ⟨fun h ↦ ⟨f₁ v, rfl, h.symm⟩, fun ⟨y, h1, h2⟩ ↦ h1.trans h2.symm⟩

/-- Unary composition of Tribonacci-recognizable function graphs: if the graph of
$f : \mathbb{N}^k \to \mathbb{N}$ and the graph of $g : \mathbb{N} \to \mathbb{N}$ are
Tribonacci-recognizable, then the graph of $v \mapsto g(f(v))$ is Tribonacci-recognizable. -/
theorem isTribonacciRecognizable_comp_unary {k : ℕ} (f : (Fin k → ℕ) → ℕ) (g : ℕ → ℕ)
    (hf : IsTribonacciRecognizable {v : Fin (k + 1) → ℕ | f (Fin.init v) = v (Fin.last k)})
    (hg : IsTribonacciRecognizable {u : Fin 2 → ℕ | g (u 0) = u 1}) :
    IsTribonacciRecognizable {v : Fin (k + 1) → ℕ | g (f (Fin.init v)) = v (Fin.last k)} := by
  have h1 := hf.comap (liftIdx k)
  have h2 := hg.comap ![Fin.last (k + 1), (Fin.last k).castSucc]
  convert (h1.inter h2).ex using 1
  ext v
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, init_comp_liftIdx, last_comp_liftIdx,
    Fin.init_snoc, Fin.snoc_last, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_fin_one, Fin.snoc_castSucc]
  exact ⟨fun h ↦ ⟨f (Fin.init v), rfl, h⟩, fun ⟨y, hy1, hy2⟩ ↦ hy1 ▸ hy2⟩

/-- Binary composition of Tribonacci-recognizable function graphs: if the graphs of
$f_1, f_2 : \mathbb{N}^k \to \mathbb{N}$ and $h : \mathbb{N} \to \mathbb{N} \to \mathbb{N}$ are
Tribonacci-recognizable, then the graph of $v \mapsto h(f_1(v), f_2(v))$ is
Tribonacci-recognizable. -/
theorem isTribonacciRecognizable_comp_binary {k : ℕ} (f₁ f₂ : (Fin k → ℕ) → ℕ)
    (h : ℕ → ℕ → ℕ)
    (hf₁ : IsTribonacciRecognizable {v : Fin (k + 1) → ℕ | f₁ (Fin.init v) = v (Fin.last k)})
    (hf₂ : IsTribonacciRecognizable {v : Fin (k + 1) → ℕ | f₂ (Fin.init v) = v (Fin.last k)})
    (hh : IsTribonacciRecognizable {u : Fin 3 → ℕ | h (u 0) (u 1) = u 2}) :
    IsTribonacciRecognizable
      {v : Fin (k + 1) → ℕ | h (f₁ (Fin.init v)) (f₂ (Fin.init v)) = v (Fin.last k)} := by
  have h1 := hf₁.comap (fun j : Fin (k + 1) ↦ (liftIdx k j).castSucc)
  have h2 := hf₂.comap (fun j : Fin (k + 1) ↦ liftIdx (k + 1) (liftIdx k j))
  have h3 := hh.comap ![(Fin.last (k + 1)).castSucc, Fin.last (k + 2),
    (Fin.last k).castSucc.castSucc]
  convert ((h1.inter h2).inter h3).ex.ex using 1
  ext v
  have hvec2 :
      ![(Fin.last (k + 1)).castSucc, Fin.last (k + 2), (Fin.last k).castSucc.castSucc]
        (2 : Fin 3) = (Fin.last k).castSucc.castSucc := rfl
  simp only [Set.mem_ofPred_eq, Set.mem_inter_iff, init_comp_liftIdx_castSucc,
    init_comp_liftIdx_two, last_comp_liftIdx, Fin.init_snoc, Fin.snoc_castSucc, Fin.snoc_last,
    Matrix.cons_val_zero, Matrix.cons_val_one, hvec2]
  constructor
  · intro hval
    exact ⟨f₁ (Fin.init v), f₂ (Fin.init v), ⟨rfl, rfl⟩, hval⟩
  · rintro ⟨y₁, y₂, ⟨hy₁, hy₂⟩, hval⟩
    rw [hy₁, hy₂, hval]

/-! ### 4. Büchi–Bruyère Theorem for $\langle \mathbb{N}, +, V'_c(n) \rangle$ -/

/-- **Term graph recognizability in $\langle \mathbb{N}, +, V'_c(n) \rangle$**:
For any convention $V'(0) = c \in \mathbb{N}$, any parameter assignment
$\mathrm{env} : \alpha \to \mathbb{N}$, and any term
$t : \mathrm{tribLogicLang.Term}(\alpha \oplus \mathrm{Fin}\, k)$, the graph of $t$ in
$\mathbb{N}^{k+1}$ is Tribonacci-recognizable. -/
theorem isTribonacciRecognizable_term_graph_withZero (c : ℕ) {α : Type*} (env : α → ℕ) (k : ℕ)
    (t : tribLogicLang.Term (α ⊕ Fin k)) :
    IsTribonacciRecognizable {v : Fin (k + 1) → ℕ |
      @Term.realize _ ℕ (tribLogicStructureWithZero c) _ (Sum.elim env (Fin.init v)) t =
        v (Fin.last k)} := by
  let : tribLogicLang.Structure ℕ := tribLogicStructureWithZero c
  induction t with
  | var x =>
    rcases x with a | j
    · convert isTribonacciRecognizable_coord_eq_const (Fin.last k) (env a) using 1
      ext v
      simp [eq_comm]
    · convert isTribonacciRecognizable_coord_eq j.castSucc (Fin.last k) using 1
      ext v
      simp [Fin.init]
  | func f ts ih =>
    cases f with
    | vp =>
      exact isTribonacciRecognizable_comp_unary
        (fun x : Fin k → ℕ ↦ (ts 0).realize (Sum.elim env x))
        (tribValuationWithZero c) (ih 0) (isTribonacciRecognizable_tribValuationWithZero c)
    | add =>
      exact isTribonacciRecognizable_comp_binary
        (fun x : Fin k → ℕ ↦ (ts 0).realize (Sum.elim env x))
        (fun x : Fin k → ℕ ↦ (ts 1).realize (Sum.elim env x))
        (· + ·) (ih 0) (ih 1) isTribonacciRecognizable_add

/-- **Büchi–Bruyère theorem for bounded formulas of $\langle \mathbb{N}, +, V'_c(n) \rangle$**:
For any convention $V'(0) = c \in \mathbb{N}$, any parameter assignment
$\mathrm{env} : \alpha \to \mathbb{N}$, and any bounded formula
$\varphi : \mathrm{tribLogicLang.BoundedFormula}\, \alpha\, k$, the realization set
$\{v \in \mathbb{N}^k \mid \varphi(\mathrm{env}, v)\}$ is Tribonacci-recognizable. -/
theorem isTribonacciRecognizable_realize_boundedFormula_withZero (c : ℕ) {α : Type*}
    (env : α → ℕ) :
    ∀ {k : ℕ} (φ : tribLogicLang.BoundedFormula α k),
      IsTribonacciRecognizable
        {v : Fin k → ℕ | @BoundedFormula.Realize _ ℕ (tribLogicStructureWithZero c) _ _ φ env v}
  | k, .falsum => isTribonacciRecognizable_empty k
  | k, .equal t₁ t₂ =>
    isTribonacciRecognizable_eq_of_graphs
      (fun x : Fin k → ℕ ↦
        @Term.realize _ ℕ (tribLogicStructureWithZero c) _ (Sum.elim env x) t₁)
      (fun x : Fin k → ℕ ↦
        @Term.realize _ ℕ (tribLogicStructureWithZero c) _ (Sum.elim env x) t₂)
      (isTribonacciRecognizable_term_graph_withZero c env k t₁)
      (isTribonacciRecognizable_term_graph_withZero c env k t₂)
  | _, .rel r _ => (IsEmpty.false r).elim
  | _, .imp φ₁ φ₂ => by
    let : tribLogicLang.Structure ℕ := tribLogicStructureWithZero c
    have ih₁ := isTribonacciRecognizable_realize_boundedFormula_withZero c env φ₁
    have ih₂ := isTribonacciRecognizable_realize_boundedFormula_withZero c env φ₂
    convert ih₁.compl.union ih₂ using 1
    ext v
    simp [BoundedFormula.realize_imp, imp_iff_not_or]
  | _, .all φ => by
    let : tribLogicLang.Structure ℕ := tribLogicStructureWithZero c
    have ih := isTribonacciRecognizable_realize_boundedFormula_withZero c env φ
    convert ih.compl.ex.compl using 1
    ext v
    simp [BoundedFormula.realize_all]

/-- **Büchi–Bruyère theorem for formulas of $\langle \mathbb{N}, +, V'_c(n) \rangle$**. -/
theorem isTribonacciRecognizable_realize_formula_withZero (c : ℕ) {α : Type*}
    (env : α → ℕ) (k : ℕ) (φ : tribLogicLang.Formula (α ⊕ Fin k)) :
    IsTribonacciRecognizable
      {v : Fin k → ℕ |
        @Formula.Realize _ ℕ (tribLogicStructureWithZero c) _ φ (Sum.elim env v)} := by
  let : tribLogicLang.Structure ℕ := tribLogicStructureWithZero c
  let ψ : tribLogicLang.BoundedFormula α k := BoundedFormula.relabel id φ
  have hψ := isTribonacciRecognizable_realize_boundedFormula_withZero c env ψ
  convert hψ using 1
  ext v
  simp only [Set.mem_ofPred_eq, ψ, BoundedFormula.realize_relabel, Formula.Realize,
    Function.comp_id, Fin.castAdd_zero, Fin.cast_refl]
  exact iff_of_eq (congr rfl (Subsingleton.elim _ _))

/-- **Büchi–Bruyère theorem for definable sets in $\langle \mathbb{N}, +, V'_c(n) \rangle$**:
for every convention $V'(0) = c \in \mathbb{N}$, every first-order definable $k$-ary relation
$A \subseteq \mathbb{N}^k$ over any parameter set $S \subseteq \mathbb{N}$ is
Tribonacci-recognizable. -/
theorem isTribonacciRecognizable_of_definable_withZero (c : ℕ) {k : ℕ}
    (A : Set (Fin k → ℕ)) (S : Set ℕ)
    (hA : @Set.Definable ℕ S tribLogicLang (tribLogicStructureWithZero c) _ A) :
    IsTribonacciRecognizable A := by
  let : tribLogicLang.Structure ℕ := tribLogicStructureWithZero c
  obtain ⟨φ, rfl⟩ := Set.definable_iff_exists_formula_sum.mp hA
  exact isTribonacciRecognizable_realize_formula_withZero c Subtype.val k φ

/-- Term graph recognizability in the standard $V'(0) = 0$ structure
$\langle \mathbb{N}, +, V'(n) \rangle$. -/
theorem isTribonacciRecognizable_term_graph {α : Type*} (env : α → ℕ) (k : ℕ)
    (t : tribLogicLang.Term (α ⊕ Fin k)) :
    IsTribonacciRecognizable {v : Fin (k + 1) → ℕ |
      t.realize (Sum.elim env (Fin.init v)) = v (Fin.last k)} :=
  isTribonacciRecognizable_term_graph_withZero 0 env k t

/-- Büchi–Bruyère theorem for bounded formulas in the standard $V'(0) = 0$ structure. -/
theorem isTribonacciRecognizable_realize_boundedFormula {α : Type*} (env : α → ℕ)
    {k : ℕ} (φ : tribLogicLang.BoundedFormula α k) :
    IsTribonacciRecognizable {v : Fin k → ℕ | φ.Realize env v} :=
  isTribonacciRecognizable_realize_boundedFormula_withZero 0 env φ

/-- Büchi–Bruyère theorem for formulas in the standard $V'(0) = 0$ structure. -/
theorem isTribonacciRecognizable_realize_formula {α : Type*} (env : α → ℕ) (k : ℕ)
    (φ : tribLogicLang.Formula (α ⊕ Fin k)) :
    IsTribonacciRecognizable {v : Fin k → ℕ | φ.Realize (Sum.elim env v)} :=
  isTribonacciRecognizable_realize_formula_withZero 0 env k φ

/-- Büchi–Bruyère theorem for definable sets in the standard $V'(0) = 0$ structure. -/
theorem isTribonacciRecognizable_of_definable {k : ℕ} (A : Set (Fin k → ℕ)) (S : Set ℕ)
    (hA : S.Definable tribLogicLang A) :
    IsTribonacciRecognizable A :=
  isTribonacciRecognizable_of_definable_withZero 0 A S hA

/-- Unary specialization of `isTribonacciRecognizable_of_definable` for `Set.Definable₁`. -/
theorem isTribonacciRecognizable_of_definable₁ (A : Set ℕ) (S : Set ℕ)
    (hA : S.Definable₁ tribLogicLang A) :
    IsTribonacciRecognizable {v : Fin 1 → ℕ | v 0 ∈ A} :=
  isTribonacciRecognizable_of_definable {v : Fin 1 → ℕ | v 0 ∈ A} S hA

/-- Binary specialization of `isTribonacciRecognizable_of_definable` for `Set.Definable₂`. -/
theorem isTribonacciRecognizable_of_definable₂ (R : Set (ℕ × ℕ)) (S : Set ℕ)
    (hR : S.Definable₂ tribLogicLang R) :
    IsTribonacciRecognizable {v : Fin 2 → ℕ | (v 0, v 1) ∈ R} :=
  isTribonacciRecognizable_of_definable {v : Fin 2 → ℕ | (v 0, v 1) ∈ R} S hR

/-! ### 5. Section 5 Reductions for $a(n) = \lfloor \psi n \rfloor$, $b(n)$, and $c(n)$ -/

/-- Any function $f : \mathbb{N} \to \mathbb{N}$ whose graph $x = f(n)$ is defined by a bounded
formula $\varphi$ of `tribLogicLang` in $\langle \mathbb{N}, +, V'_c(n) \rangle$ (with parameters
$\mathrm{env} : \alpha \to \mathbb{N}$) is Tribonacci-synchronized. -/
theorem isTribonacciSynchronized_of_exists_boundedFormula_fun_withZero (c : ℕ) {α : Type*}
    (f : ℕ → ℕ) (env : α → ℕ) (φ : tribLogicLang.BoundedFormula α 2)
    (hφ : ∀ n x : ℕ,
      @BoundedFormula.Realize _ ℕ (tribLogicStructureWithZero c) _ _ φ env ![n, x] ↔ x = f n) :
    IsTribonacciSynchronized f := by
  have hrec := isTribonacciRecognizable_realize_boundedFormula_withZero c env φ
  rw [isTribonacciSynchronized_def]
  convert hrec using 1
  ext v
  have hv : ![v 0, v 1] = v := by
    ext i
    fin_cases i <;> rfl
  simp only [Set.mem_ofPred_eq, ← hφ (v 0) (v 1), hv]

/-- Section 5 bounded-formula reduction for `aNatSeq` under any convention $V'(0) = c$. -/
theorem isTribonacciSynchronized_of_exists_boundedFormula_withZero (c : ℕ) {α : Type*}
    (env : α → ℕ) (φ : tribLogicLang.BoundedFormula α 2)
    (hφ : ∀ n x : ℕ,
      @BoundedFormula.Realize _ ℕ (tribLogicStructureWithZero c) _ _ φ env ![n, x] ↔
        x = aNatSeq n) :
    IsTribonacciSynchronized aNatSeq :=
  isTribonacciSynchronized_of_exists_boundedFormula_fun_withZero c aNatSeq env φ hφ

/-- Section 5 `Set.Definable` reduction for `aNatSeq` under any convention $V'(0) = c$. -/
theorem isTribonacciSynchronized_of_definable_graph_withZero (c : ℕ) (S : Set ℕ)
    (h : @Set.Definable ℕ S tribLogicLang (tribLogicStructureWithZero c) _
      {v : Fin 2 → ℕ | v 1 = aNatSeq (v 0)}) :
    IsTribonacciSynchronized aNatSeq := by
  rw [isTribonacciSynchronized_def]
  exact isTribonacciRecognizable_of_definable_withZero c {v : Fin 2 → ℕ | v 1 = aNatSeq (v 0)} S h

/-- Section 5 `Set.Definable₂` reduction for `aNatSeq` under any convention $V'(0) = c$. -/
theorem isTribonacciSynchronized_of_definable₂_withZero (c : ℕ) (S : Set ℕ)
    (h : @Set.Definable₂ ℕ S tribLogicLang (tribLogicStructureWithZero c)
      {p : ℕ × ℕ | p.2 = aNatSeq p.1}) :
    IsTribonacciSynchronized aNatSeq :=
  isTribonacciSynchronized_of_definable_graph_withZero c S h

/-- **Section 5 bounded-formula reduction for $a(n) = \lfloor \psi n \rfloor$** (`trib2.tex`,
lines 296–303): if a bounded formula $\varphi$ of `tribLogicLang` defines $x = \lfloor \psi n
\rfloor$ in $\langle \mathbb{N}, +, V'(n) \rangle$, then `aNatSeq` is Tribonacci-synchronized. -/
theorem isTribonacciSynchronized_of_exists_boundedFormula {α : Type*} (env : α → ℕ)
    (φ : tribLogicLang.BoundedFormula α 2)
    (hφ : ∀ n x : ℕ, φ.Realize env ![n, x] ↔ x = aNatSeq n) :
    IsTribonacciSynchronized aNatSeq :=
  isTribonacciSynchronized_of_exists_boundedFormula_withZero 0 env φ hφ

/-- Formula version of `isTribonacciSynchronized_of_exists_boundedFormula`. -/
theorem isTribonacciSynchronized_of_exists_formula {α : Type*} (env : α → ℕ)
    (φ : tribLogicLang.Formula (α ⊕ Fin 2))
    (hφ : ∀ n x : ℕ, φ.Realize (Sum.elim env ![n, x]) ↔ x = aNatSeq n) :
    IsTribonacciSynchronized aNatSeq := by
  have hrec := isTribonacciRecognizable_realize_formula env 2 φ
  rw [isTribonacciSynchronized_def]
  convert hrec using 1
  ext v
  have hv : ![v 0, v 1] = v := by
    ext i
    fin_cases i <;> rfl
  simp only [Set.mem_ofPred_eq, ← hφ (v 0) (v 1), hv]

/-- **Section 5 `Set.Definable` reduction for $a(n) = \lfloor \psi n \rfloor$**. -/
theorem isTribonacciSynchronized_of_definable_graph (S : Set ℕ)
    (h : S.Definable tribLogicLang {v : Fin 2 → ℕ | v 1 = aNatSeq (v 0)}) :
    IsTribonacciSynchronized aNatSeq :=
  isTribonacciSynchronized_of_definable_graph_withZero 0 S h

/-- **Section 5 `Set.Definable₂` reduction for $a(n) = \lfloor \psi n \rfloor$**. -/
theorem isTribonacciSynchronized_of_definable₂ (S : Set ℕ)
    (h : S.Definable₂ tribLogicLang {p : ℕ × ℕ | p.2 = aNatSeq p.1}) :
    IsTribonacciSynchronized aNatSeq :=
  isTribonacciSynchronized_of_definable_graph S h

/-- Variant of `isTribonacciSynchronized_of_definable₂` for `Function.graph aNatSeq`. -/
theorem isTribonacciSynchronized_of_definable₂_graph (S : Set ℕ)
    (h : S.Definable₂ tribLogicLang aNatSeq.graph) :
    IsTribonacciSynchronized aNatSeq := by
  have hrec := isTribonacciRecognizable_of_definable₂ aNatSeq.graph S h
  rw [isTribonacciSynchronized_def]
  convert hrec using 1
  ext v
  simp [Function.graph, eq_comm]

/-- If `aNatSeq` is `Set.TermDefinable₁` in $\langle \mathbb{N}, +, V'(n) \rangle$, then
`aNatSeq` is Tribonacci-synchronized. -/
theorem isTribonacciSynchronized_of_termDefinable₁ (S : Set ℕ)
    (h : S.TermDefinable₁ tribLogicLang aNatSeq) :
    IsTribonacciSynchronized aNatSeq :=
  isTribonacciSynchronized_of_definable₂_graph S h.definable₂_graph

/-- Combined Section 4–5 reduction: if a bounded formula of `tribLogicLang` defines
$x = \lfloor \psi n \rfloor$, then $c(n)$ is Tribonacci-automatic. -/
theorem isTribonacciAutomatic_cSeq_of_exists_boundedFormula {α : Type*} (env : α → ℕ)
    (φ : tribLogicLang.BoundedFormula α 2)
    (hφ : ∀ n x : ℕ, φ.Realize env ![n, x] ↔ x = aNatSeq n) :
    IsTribonacciAutomatic cSeq :=
  (isTribonacciSynchronized_of_exists_boundedFormula env φ hφ).isTribonacciAutomatic_cSeq

/-- Combined Section 4–5 reduction: if the graph of `aNatSeq` is first-order definable in
$\langle \mathbb{N}, +, V'(n) \rangle$, then $c(n)$ is Tribonacci-automatic. -/
theorem isTribonacciAutomatic_cSeq_of_definable_graph (S : Set ℕ)
    (h : S.Definable tribLogicLang {v : Fin 2 → ℕ | v 1 = aNatSeq (v 0)}) :
    IsTribonacciAutomatic cSeq :=
  (isTribonacciSynchronized_of_definable_graph S h).isTribonacciAutomatic_cSeq

/-- Combined Section 4–5 reduction: if $\{(n, x) \mid x = a(n)\}$ is `Set.Definable₂` in
$\langle \mathbb{N}, +, V'(n) \rangle$, then $c(n)$ is Tribonacci-automatic. -/
theorem isTribonacciAutomatic_cSeq_of_definable₂ (S : Set ℕ)
    (h : S.Definable₂ tribLogicLang {p : ℕ × ℕ | p.2 = aNatSeq p.1}) :
    IsTribonacciAutomatic cSeq :=
  (isTribonacciSynchronized_of_definable₂ S h).isTribonacciAutomatic_cSeq

end Papers.arxiv_2510_10834
