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

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Sort
public import Mathlib.ModelTheory.Semantics
public import Papers.arxiv_2502_12939.Semirings
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.List.OfFn
import Mathlib.Tactic.FinCases

/-!
# First-Order Logic under Semiring Interpretations (`FO(O)` and `FO(O, F)`)

This module formalizes Section 2.3 of `arXiv:2502.12939` (`main.tex:798-1173`): finite relational
vocabularies, `FO(O)` formulas (both with nested comparisons as used in `main.tex:858, 1205, 1777,
1845` and the unnested predicate `IsUnnested` matching the literal BNF at `main.tex:817`),
`K`-interpretations, model-defining interpretations, the Grädel–Tannen correspondence with
classical first-order semantics, semiring homomorphism preservation and `equivprop`, the Boolean
expressivity proposition (`main.tex:975-980` with both the counterexample without model-defining
and the repaired equivalence over model-defining interpretations), the `ℕ` separation examples
(`main.tex:982-999`), the tropical flight-network example (`main.tex:924-934`), interpretation
encodings `enc(π)` (`main.tex:1011-1021`), and built-in function families `Arb_K` and `FO(O, F)`
(`main.tex:1046-1148`).
-/

public section

namespace Papers.arxiv_2502_12939

universe u

/-! ### Finite Relational Vocabularies and `K`-Interpretations -/

/-- A finite ordered relational vocabulary `τ = {R_0, ..., R_{m-1}}` (`main.tex:830`,
`main.tex:1010`), where each relation symbol `R : Fin numRels` has arity `arity R`. -/
@[ext]
structure RelVocab : Type where
  /-- Number of relation symbols in `τ`. -/
  numRels : ℕ
  /-- Arity of each relation symbol. -/
  arity : Fin numRels → ℕ

/-- The Mathlib `FirstOrder.Language` associated with a finite relational vocabulary `τ`. -/
@[expose]
def RelVocab.toLanguage (τ : RelVocab) : FirstOrder.Language.{0, 0} where
  Functions _ := Empty
  Relations k := { R : Fin τ.numRels // τ.arity R = k }

/-- A literal `R(ā)` (`pos = true`) or `¬R(ā)` (`pos = false`) in `Lit_{A, τ}`
(`main.tex:830`). -/
@[ext]
structure Literal (τ : RelVocab) (A : Type*) where
  /-- Relation symbol `R ∈ τ`. -/
  rel : Fin τ.numRels
  /-- `true` for positive fact `R(ā)`, `false` for negated fact `¬R(ā)`. -/
  pos : Bool
  /-- Tuple of domain elements `ā ∈ A^{ar(R)}`. -/
  args : Fin (τ.arity rel) → A

/-- A `K`-interpretation `π : Lit_{A, τ} → K` (`main.tex:830`). -/
abbrev KInterp (τ : RelVocab) (A : Type*) (K : Type u) : Type _ :=
  Literal τ A → K

/-- A `K`-interpretation `π` is model-defining (`main.tex:876`) if for every `R(ā)`,
`π(R(ā)) = 0 ↔ π(¬R(ā)) ≠ 0`. -/
def IsModelDefining {τ : RelVocab} {A : Type*} {K : Type u} [Zero K] (π : KInterp τ A K) : Prop :=
  ∀ (R : Fin τ.numRels) (args : Fin (τ.arity R) → A),
    π ⟨R, true, args⟩ = 0 ↔ π ⟨R, false, args⟩ ≠ 0

/-! ### Syntax and Semantics of `FO(O)` (`main.tex:812-866`) -/

/-- Formulas of `FO(O)` over vocabulary `τ` and comparison operators `O ⊆ {=, ≠, ≤, ≰}`
(`main.tex:812-824`, `main.tex:858`, `main.tex:1205`, `main.tex:1845`). Variables are indexed by
`ℕ`. Nested comparisons `cmp` are allowed in the core AST; the literal unnested restriction from
`main.tex:817` is captured by `FOFormula.IsUnnested`. -/
inductive FOFormula (τ : RelVocab) (O : Set RelOp) : Type
  /-- Variable equality `x = y`. -/
  | eqVar (x y : ℕ)
  /-- Variable disequality `x ≠ y`. -/
  | neqVar (x y : ℕ)
  /-- Positive relational atom `R(x̄)`. -/
  | relAtom (R : Fin τ.numRels) (vars : Fin (τ.arity R) → ℕ)
  /-- Negated relational atom `¬R(x̄)`. -/
  | negRelAtom (R : Fin τ.numRels) (vars : Fin (τ.arity R) → ℕ)
  /-- Conjunction `φ ∧ ψ`. -/
  | and (φ ψ : FOFormula τ O)
  /-- Disjunction `φ ∨ ψ`. -/
  | or (φ ψ : FOFormula τ O)
  /-- Existential quantifier `∃ x φ`. -/
  | exists_ (x : ℕ) (φ : FOFormula τ O)
  /-- Universal quantifier `∀ x φ`. -/
  | forall_ (x : ℕ) (φ : FOFormula τ O)
  /-- Formula comparison `φ ∘ ψ` for `∘ ∈ O`. -/
  | cmp (op : RelOp) (hop : op ∈ O) (φ ψ : FOFormula τ O)

namespace FOFormula

variable {τ : RelVocab} {O O' : Set RelOp}

/-- Predicate selecting pure `FO` formulas containing no formula comparisons `cmp`. -/
def IsPureFO : FOFormula τ O → Prop
  | .eqVar _ _ => True
  | .neqVar _ _ => True
  | .relAtom _ _ => True
  | .negRelAtom _ _ => True
  | .and φ ψ => φ.IsPureFO ∧ ψ.IsPureFO
  | .or φ ψ => φ.IsPureFO ∧ ψ.IsPureFO
  | .exists_ _ φ => φ.IsPureFO
  | .forall_ _ φ => φ.IsPureFO
  | .cmp _ _ _ _ => False

/-- Predicate selecting formulas matching the literal unnested BNF of `main.tex:817`, where `∘`
may only be applied to pure `FO` subformulas. -/
def IsUnnested : FOFormula τ O → Prop
  | .eqVar _ _ => True
  | .neqVar _ _ => True
  | .relAtom _ _ => True
  | .negRelAtom _ _ => True
  | .and φ ψ => φ.IsUnnested ∧ ψ.IsUnnested
  | .or φ ψ => φ.IsUnnested ∧ ψ.IsUnnested
  | .exists_ _ φ => φ.IsUnnested
  | .forall_ _ φ => φ.IsUnnested
  | .cmp _ _ φ ψ => φ.IsPureFO ∧ ψ.IsPureFO

/-- Cast a formula along a subset inclusion `O ⊆ O'`. -/
def mapOps (h : O ⊆ O') : FOFormula τ O → FOFormula τ O'
  | .eqVar x y => .eqVar x y
  | .neqVar x y => .neqVar x y
  | .relAtom R vs => .relAtom R vs
  | .negRelAtom R vs => .negRelAtom R vs
  | .and φ ψ => .and (φ.mapOps h) (ψ.mapOps h)
  | .or φ ψ => .or (φ.mapOps h) (ψ.mapOps h)
  | .exists_ x φ => .exists_ x (φ.mapOps h)
  | .forall_ x φ => .forall_ x (φ.mapOps h)
  | .cmp op hop φ ψ => .cmp op (h hop) (φ.mapOps h) (ψ.mapOps h)

/-- Free variables `FV(φ)` of a formula (`main.tex:827`). -/
def freeVars : FOFormula τ O → Finset ℕ
  | .eqVar x y => {x, y}
  | .neqVar x y => {x, y}
  | .relAtom _ vs => Finset.univ.image vs
  | .negRelAtom _ vs => Finset.univ.image vs
  | .and φ ψ => φ.freeVars ∪ ψ.freeVars
  | .or φ ψ => φ.freeVars ∪ ψ.freeVars
  | .exists_ x φ => φ.freeVars.erase x
  | .forall_ x φ => φ.freeVars.erase x
  | .cmp _ _ φ ψ => φ.freeVars ∪ ψ.freeVars

@[simp] theorem freeVars_eqVar (x y : ℕ) :
    (FOFormula.eqVar (τ := τ) (O := O) x y).freeVars = {x, y} := by rfl
@[simp] theorem freeVars_neqVar (x y : ℕ) :
    (FOFormula.neqVar (τ := τ) (O := O) x y).freeVars = {x, y} := by rfl
@[simp] theorem freeVars_relAtom (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    (FOFormula.relAtom (O := O) R vs).freeVars = Finset.univ.image vs := by rfl
@[simp] theorem freeVars_negRelAtom (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    (FOFormula.negRelAtom (O := O) R vs).freeVars = Finset.univ.image vs := by rfl
@[simp] theorem freeVars_and (φ ψ : FOFormula τ O) :
    (φ.and ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl
@[simp] theorem freeVars_or (φ ψ : FOFormula τ O) :
    (φ.or ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl
@[simp] theorem freeVars_exists_ (x : ℕ) (φ : FOFormula τ O) :
    (FOFormula.exists_ x φ).freeVars = φ.freeVars.erase x := by rfl
@[simp] theorem freeVars_forall_ (x : ℕ) (φ : FOFormula τ O) :
    (FOFormula.forall_ x φ).freeVars = φ.freeVars.erase x := by rfl
@[simp] theorem freeVars_cmp (op : RelOp) (hop : op ∈ O) (φ ψ : FOFormula τ O) :
    (FOFormula.cmp op hop φ ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by rfl

/-- A formula is a sentence iff it has no free variables (`main.tex:827`). -/
def IsSentence (φ : FOFormula τ O) : Prop :=
  φ.freeVars = ∅

/-- Syntax-tree node count `|φ|` of a formula (always `≥ 1`). -/
def size : FOFormula τ O → ℕ
  | .eqVar _ _ => 1
  | .neqVar _ _ => 1
  | .relAtom _ _ => 1
  | .negRelAtom _ _ => 1
  | .and φ ψ => 1 + φ.size + ψ.size
  | .or φ ψ => 1 + φ.size + ψ.size
  | .exists_ _ φ => 1 + φ.size
  | .forall_ _ φ => 1 + φ.size
  | .cmp _ _ φ ψ => 1 + φ.size + ψ.size

theorem size_pos (φ : FOFormula τ O) : 1 ≤ φ.size := by
  cases φ <;> simp [size] <;> omega

/-- Number of quantifiers (`∃`, `∀`) in `φ`. -/
def quantCount : FOFormula τ O → ℕ
  | .eqVar _ _ => 0
  | .neqVar _ _ => 0
  | .relAtom _ _ => 0
  | .negRelAtom _ _ => 0
  | .and φ ψ => φ.quantCount + ψ.quantCount
  | .or φ ψ => φ.quantCount + ψ.quantCount
  | .exists_ _ φ => 1 + φ.quantCount
  | .forall_ _ φ => 1 + φ.quantCount
  | .cmp _ _ φ ψ => φ.quantCount + ψ.quantCount

theorem quantCount_le_size (φ : FOFormula τ O) : φ.quantCount ≤ φ.size := by
  induction φ <;> simp [quantCount, size] <;> omega

/-- Negation normal form `nnf(¬α)` of a pure `FO` formula (`main.tex:979`). -/
def nnfNeg : FOFormula τ ∅ → FOFormula τ ∅
  | .eqVar x y => .neqVar x y
  | .neqVar x y => .eqVar x y
  | .relAtom R vs => .negRelAtom R vs
  | .negRelAtom R vs => .relAtom R vs
  | .and φ ψ => .or φ.nnfNeg ψ.nnfNeg
  | .or φ ψ => .and φ.nnfNeg ψ.nnfNeg
  | .exists_ x φ => .forall_ x φ.nnfNeg
  | .forall_ x φ => .exists_ x φ.nnfNeg
  | .cmp _ hop _ _ => False.elim hop

@[simp]
theorem freeVars_nnfNeg (α : FOFormula τ ∅) : α.nnfNeg.freeVars = α.freeVars := by
  induction α with
  | eqVar _ _ => rfl
  | neqVar _ _ => rfl
  | relAtom _ _ => rfl
  | negRelAtom _ _ => rfl
  | and _ _ ih1 ih2 => simp [nnfNeg, freeVars, ih1, ih2]
  | or _ _ ih1 ih2 => simp [nnfNeg, freeVars, ih1, ih2]
  | exists_ _ _ ih => simp [nnfNeg, freeVars, ih]
  | forall_ _ _ ih => simp [nnfNeg, freeVars, ih]
  | cmp _ hop _ _ => exact False.elim hop

/-- Semiring evaluation `⟦φ⟧_{π, s}` (`main.tex:842-866`, Definition `interpretation`). -/
noncomputable def eval {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {A : Type*} [Fintype A] [DecidableEq A] (π : KInterp τ A K) (s : ℕ → A) :
    FOFormula τ O → K
  | .eqVar x y => if s x = s y then 1 else 0
  | .neqVar x y => if s x ≠ s y then 1 else 0
  | .relAtom R vs => π ⟨R, true, fun i => s (vs i)⟩
  | .negRelAtom R vs => π ⟨R, false, fun i => s (vs i)⟩
  | .and φ ψ => φ.eval bo π s * ψ.eval bo π s
  | .or φ ψ => φ.eval bo π s + ψ.eval bo π s
  | .exists_ x φ => ∑ a : A, φ.eval bo π (Function.update s x a)
  | .forall_ x φ => ∏ a : A, φ.eval bo π (Function.update s x a)
  | .cmp op _ φ ψ => bo.relChar op (φ.eval bo π s) (ψ.eval bo π s)

@[simp] theorem eval_eqVar {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {A : Type*} [Fintype A] [DecidableEq A] (π : KInterp τ A K) (s : ℕ → A) (x y : ℕ) :
    (FOFormula.eqVar (τ := τ) (O := O) x y).eval bo π s = if s x = s y then 1 else 0 := by rfl
@[simp] theorem eval_neqVar {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {A : Type*} [Fintype A] [DecidableEq A] (π : KInterp τ A K) (s : ℕ → A) (x y : ℕ) :
    (FOFormula.neqVar (τ := τ) (O := O) x y).eval bo π s = if s x ≠ s y then 1 else 0 := by rfl
@[simp] theorem eval_relAtom {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {A : Type*} [Fintype A] [DecidableEq A] (π : KInterp τ A K) (s : ℕ → A)
    (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    (FOFormula.relAtom (O := O) R vs).eval bo π s = π ⟨R, true, fun i => s (vs i)⟩ := by rfl
@[simp] theorem eval_negRelAtom {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {A : Type*} [Fintype A] [DecidableEq A] (π : KInterp τ A K) (s : ℕ → A)
    (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    (FOFormula.negRelAtom (O := O) R vs).eval bo π s = π ⟨R, false, fun i => s (vs i)⟩ := by rfl
@[simp] theorem eval_and {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {A : Type*} [Fintype A] [DecidableEq A] (π : KInterp τ A K) (s : ℕ → A)
    (φ ψ : FOFormula τ O) :
    (FOFormula.and φ ψ).eval bo π s = φ.eval bo π s * ψ.eval bo π s := by rfl
@[simp] theorem eval_or {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {A : Type*} [Fintype A] [DecidableEq A] (π : KInterp τ A K) (s : ℕ → A)
    (φ ψ : FOFormula τ O) :
    (FOFormula.or φ ψ).eval bo π s = φ.eval bo π s + ψ.eval bo π s := by rfl
@[simp] theorem eval_exists_ {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {A : Type*} [Fintype A] [DecidableEq A] (π : KInterp τ A K) (s : ℕ → A)
    (x : ℕ) (φ : FOFormula τ O) :
    (FOFormula.exists_ x φ).eval bo π s = ∑ a : A, φ.eval bo π (Function.update s x a) := by rfl
@[simp] theorem eval_forall_ {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {A : Type*} [Fintype A] [DecidableEq A] (π : KInterp τ A K) (s : ℕ → A)
    (x : ℕ) (φ : FOFormula τ O) :
    (FOFormula.forall_ x φ).eval bo π s = ∏ a : A, φ.eval bo π (Function.update s x a) := by rfl
@[simp] theorem eval_cmp {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {A : Type*} [Fintype A] [DecidableEq A] (π : KInterp τ A K) (s : ℕ → A)
    (op : RelOp) (hop : op ∈ O) (φ ψ : FOFormula τ O) :
    (FOFormula.cmp op hop φ ψ).eval bo π s = bo.relChar op (φ.eval bo π s) (ψ.eval bo π s) := by
  rfl

/-- Evaluation depends only on the values of `s` on `φ.freeVars`. -/
theorem eval_congr_freeVars {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {A : Type*} [Fintype A] [DecidableEq A] (π : KInterp τ A K) {s₁ s₂ : ℕ → A}
    (φ : FOFormula τ O) (h : ∀ x ∈ φ.freeVars, s₁ x = s₂ x) :
    φ.eval bo π s₁ = φ.eval bo π s₂ := by
  induction φ generalizing s₁ s₂ with
  | eqVar x y =>
    have hx : s₁ x = s₂ x := h x (by simp [freeVars])
    have hy : s₁ y = s₂ y := h y (by simp [freeVars])
    simp [eval, hx, hy]
  | neqVar x y =>
    have hx : s₁ x = s₂ x := h x (by simp [freeVars])
    have hy : s₁ y = s₂ y := h y (by simp [freeVars])
    simp [eval, hx, hy]
  | relAtom R vs =>
    simp only [eval]
    congr 2
    funext i
    exact h (vs i) (by simp [freeVars])
  | negRelAtom R vs =>
    simp only [eval]
    congr 2
    funext i
    exact h (vs i) (by simp [freeVars])
  | and φ ψ ih1 ih2 =>
    simp only [eval]
    rw [ih1 fun x hx => h x (Finset.mem_union_left _ hx),
        ih2 fun x hx => h x (Finset.mem_union_right _ hx)]
  | or φ ψ ih1 ih2 =>
    simp only [eval]
    rw [ih1 fun x hx => h x (Finset.mem_union_left _ hx),
        ih2 fun x hx => h x (Finset.mem_union_right _ hx)]
  | exists_ x φ ih =>
    simp only [eval]
    refine Finset.sum_congr rfl fun a _ => ih fun y hy => ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Function.update_of_ne hyx]
      exact h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
  | forall_ x φ ih =>
    simp only [eval]
    refine Finset.prod_congr rfl fun a _ => ih fun y hy => ?_
    by_cases hyx : y = x
    · subst hyx; simp
    · simp only [Function.update_of_ne hyx]
      exact h y (Finset.mem_erase.mpr ⟨hyx, hy⟩)
  | cmp op hop φ ψ ih1 ih2 =>
    simp only [eval]
    rw [ih1 fun x hx => h x (Finset.mem_union_left _ hx),
        ih2 fun x hx => h x (Finset.mem_union_right _ hx)]

/-- Evaluate a sentence on a nonempty domain using any default assignment (`main.tex:865`). -/
noncomputable def evalSentence {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {A : Type*} [Fintype A] [DecidableEq A] (π : KInterp τ A K) (φ : FOFormula τ O)
    (s : ℕ → A) : K :=
  φ.eval bo π s

/-- Evaluation of a pure `FO` formula is preserved by any semiring homomorphism `h : K₁ →+* K₂`
(Grädel–Tannen fundamental property of semiring semantics). -/
theorem eval_map_ringHom {K₁ K₂ : Type*} [CommSemiring K₁] [CommSemiring K₂]
    (bo₁ : BranchOrder K₁) (bo₂ : BranchOrder K₂)
    {A : Type*} [Fintype A] [DecidableEq A] (h : K₁ →+* K₂)
    (π : KInterp τ A K₁) (s : ℕ → A) (α : FOFormula τ ∅) :
    h (α.eval bo₁ π s) = α.eval bo₂ (fun l => h (π l)) s := by
  induction α generalizing s with
  | eqVar x y =>
    simp only [eval]
    split_ifs <;> simp
  | neqVar x y =>
    simp only [eval]
    split_ifs <;> simp
  | relAtom R vs => rfl
  | negRelAtom R vs => rfl
  | and φ ψ ih1 ih2 => simp only [eval, map_mul, ih1, ih2]
  | or φ ψ ih1 ih2 => simp only [eval, map_add, ih1, ih2]
  | exists_ x φ ih =>
    simp only [eval, map_sum]
    exact Finset.sum_congr rfl fun a _ => ih _
  | forall_ x φ ih =>
    simp only [eval, map_prod]
    exact Finset.prod_congr rfl fun a _ => ih _
  | cmp _ hop _ _ => exact False.elim hop

/-- Evaluation of `mapOps` agrees with evaluation before casting. -/
theorem eval_mapOps {K : Type u} [CommSemiring K] (bo : BranchOrder K)
    {A : Type*} [Fintype A] [DecidableEq A] (π : KInterp τ A K) (s : ℕ → A)
    (h : O ⊆ O') (φ : FOFormula τ O) :
    (φ.mapOps h).eval bo π s = φ.eval bo π s := by
  induction φ generalizing s with
  | eqVar _ _ => rfl
  | neqVar _ _ => rfl
  | relAtom _ _ => rfl
  | negRelAtom _ _ => rfl
  | and _ _ ih1 ih2 => simp [mapOps, eval, ih1, ih2]
  | or _ _ ih1 ih2 => simp [mapOps, eval, ih1, ih2]
  | exists_ _ _ ih => simp [mapOps, eval, ih]
  | forall_ _ _ ih => simp [mapOps, eval, ih]
  | cmp _ _ _ _ ih1 ih2 => simp [mapOps, eval, ih1, ih2]

/-- Pure `FO` evaluation on `BoolSemiring` is monotone in the interpretation `π`. -/
theorem eval_mono_bool {A : Type*} [Fintype A] [DecidableEq A]
    {π₁ π₂ : KInterp τ A BoolSemiring} (hle : ∀ l, π₁ l ≤ π₂ l) (s : ℕ → A)
    (α : FOFormula τ ∅) :
    α.eval .ordered π₁ s ≤ α.eval .ordered π₂ s := by
  induction α generalizing s with
  | eqVar _ _ => exact le_rfl
  | neqVar _ _ => exact le_rfl
  | relAtom _ _ => exact hle _
  | negRelAtom _ _ => exact hle _
  | and _ _ ih1 ih2 =>
    exact mul_le_mul (ih1 s) (ih2 s) (BoolSemiring.zero_le _) (BoolSemiring.zero_le _)
  | or _ _ ih1 ih2 =>
    exact add_le_add (ih1 s) (ih2 s)
  | exists_ _ _ ih =>
    exact Finset.sum_le_sum fun a _ => ih _
  | forall_ x φ ih =>
    simp only [eval]
    have hprod : ∀ (S : Finset A),
        (∏ a ∈ S, φ.eval .ordered π₁ (Function.update s x a)) ≤
          ∏ a ∈ S, φ.eval .ordered π₂ (Function.update s x a) := by
      intro S
      induction S using Finset.induction_on with
      | empty => exact le_rfl
      | insert a S ha ihS =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul (ih _) ihS (BoolSemiring.zero_le _) (BoolSemiring.zero_le _)
    exact hprod Finset.univ
  | cmp _ hop _ _ => exact False.elim hop

end FOFormula

/-! ### Classical Semantics Correspondence (Grädel–Tannen Proposition, `main.tex:950-952`) -/

/-- Canonical relation symbol in `τ.toLanguage.Relations (τ.arity R)` for `R : Fin τ.numRels`. -/
def RelVocab.relSym (τ : RelVocab) (R : Fin τ.numRels) :
    τ.toLanguage.Relations (τ.arity R) :=
  ⟨R, rfl⟩

/-- Canonical Boolean truth interpretation `π_𝒜` associated to a Mathlib relational
`τ.toLanguage.Structure A` (`main.tex:937-945`). -/
noncomputable def canonicalTruthInterp (τ : RelVocab) (A : Type*) [τ.toLanguage.Structure A] :
    KInterp τ A BoolSemiring := fun l => by
  classical
  exact if l.pos then
    BoolSemiring.ofProp
      (FirstOrder.Language.Structure.RelMap (L := τ.toLanguage) (M := A) (τ.relSym l.rel) l.args)
  else
    (BoolSemiring.ofProp
      (FirstOrder.Language.Structure.RelMap (L := τ.toLanguage) (M := A) (τ.relSym l.rel)
        l.args)).compl

/-- `canonicalTruthInterp` is model-defining. -/
theorem isModelDefining_canonicalTruthInterp (τ : RelVocab) (A : Type*)
    [τ.toLanguage.Structure A] : IsModelDefining (canonicalTruthInterp τ A) := by
  intro R args
  classical
  simp only [canonicalTruthInterp, ↓reduceIte, Bool.false_eq_true, BoolSemiring.ofProp_eq_zero_iff,
    BoolSemiring.ne_zero_iff_eq_one, BoolSemiring.compl_eq_one_iff]

/-- Classical satisfaction `𝒜 ⊨_s α` for a pure `FO` formula `α` in a Mathlib
`τ.toLanguage.Structure A` (equivalent to `FirstOrder.Language.Formula.Realize`). -/
def FOFormula.ClassicalModels {τ : RelVocab} {A : Type*} [τ.toLanguage.Structure A]
    (s : ℕ → A) : FOFormula τ ∅ → Prop
  | .eqVar x y => s x = s y
  | .neqVar x y => s x ≠ s y
  | .relAtom R vs =>
    FirstOrder.Language.Structure.RelMap (L := τ.toLanguage) (M := A) (τ.relSym R)
      (fun i => s (vs i))
  | .negRelAtom R vs =>
    ¬ FirstOrder.Language.Structure.RelMap (L := τ.toLanguage) (M := A) (τ.relSym R)
      (fun i => s (vs i))
  | .and φ ψ => φ.ClassicalModels s ∧ ψ.ClassicalModels s
  | .or φ ψ => φ.ClassicalModels s ∨ ψ.ClassicalModels s
  | .exists_ x φ => ∃ a : A, φ.ClassicalModels (Function.update s x a)
  | .forall_ x φ => ∀ a : A, φ.ClassicalModels (Function.update s x a)
  | .cmp _ hop _ _ => False.elim hop

/-- Translate a pure `FOFormula τ ∅` into Mathlib's `FirstOrder.Language.Formula ℕ`. -/
noncomputable def FOFormula.toMathlibFormula {τ : RelVocab} :
    FOFormula τ ∅ → τ.toLanguage.Formula ℕ
  | .eqVar x y =>
    FirstOrder.Language.BoundedFormula.equal (.var (Sum.inl x)) (.var (Sum.inl y))
  | .neqVar x y =>
    (FirstOrder.Language.BoundedFormula.equal (.var (Sum.inl x)) (.var (Sum.inl y))).not
  | .relAtom R vs =>
    FirstOrder.Language.BoundedFormula.rel (τ.relSym R) (fun i => .var (Sum.inl (vs i)))
  | .negRelAtom R vs =>
    (FirstOrder.Language.BoundedFormula.rel (τ.relSym R) (fun i => .var (Sum.inl (vs i)))).not
  | .and φ ψ => φ.toMathlibFormula ⊓ ψ.toMathlibFormula
  | .or φ ψ => φ.toMathlibFormula ⊔ ψ.toMathlibFormula
  | .exists_ x φ =>
    FirstOrder.Language.BoundedFormula.ex
      (FirstOrder.Language.BoundedFormula.relabel
        (fun y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) φ.toMathlibFormula)
  | .forall_ x φ =>
    FirstOrder.Language.BoundedFormula.all
      (FirstOrder.Language.BoundedFormula.relabel
        (fun y => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) φ.toMathlibFormula)
  | .cmp _ hop _ _ => False.elim hop

/-- `FOFormula.ClassicalModels` coincides with Mathlib's `FirstOrder.Language.Formula.Realize`. -/
theorem FOFormula.realize_toMathlibFormula {τ : RelVocab} {A : Type*} [τ.toLanguage.Structure A]
    (s : ℕ → A) (α : FOFormula τ ∅) :
    α.toMathlibFormula.Realize s ↔ α.ClassicalModels s := by
  induction α generalizing s with
  | eqVar x y =>
    simp [toMathlibFormula, ClassicalModels, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.Realize]
  | neqVar x y =>
    simp [toMathlibFormula, ClassicalModels, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.Realize]
  | relAtom R vs =>
    simp [toMathlibFormula, ClassicalModels, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.Realize]
  | negRelAtom R vs =>
    simp [toMathlibFormula, ClassicalModels, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.Realize]
  | and φ ψ ih1 ih2 =>
    rw [toMathlibFormula, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_inf]
    exact and_congr (ih1 s) (ih2 s)
  | or φ ψ ih1 ih2 =>
    rw [toMathlibFormula, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_sup]
    exact or_congr (ih1 s) (ih2 s)
  | exists_ x φ ih =>
    simp only [toMathlibFormula, ClassicalModels, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_ex,
      FirstOrder.Language.BoundedFormula.realize_relabel]
    refine exists_congr fun a => ?_
    have hcomp : (Sum.elim s (Fin.snoc (α := fun _ => A) ![] a) ∘
        fun y : ℕ => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) = Function.update s x a := by
      funext y
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
    exact (iff_of_eq (congrArg₂ (FirstOrder.Language.BoundedFormula.Realize φ.toMathlibFormula)
      hcomp (Subsingleton.elim _ _))).trans (ih (Function.update s x a))
  | forall_ x φ ih =>
    simp only [toMathlibFormula, ClassicalModels, FirstOrder.Language.Formula.Realize,
      FirstOrder.Language.BoundedFormula.realize_all,
      FirstOrder.Language.BoundedFormula.realize_relabel]
    refine forall_congr' fun a => ?_
    have hcomp : (Sum.elim s (Fin.snoc (α := fun _ => A) ![] a) ∘
        fun y : ℕ => if y = x then Sum.inr (0 : Fin 1) else Sum.inl y) = Function.update s x a := by
      funext y
      by_cases hy : y = x
      · subst hy; simp
      · simp [hy]
    exact (iff_of_eq (congrArg₂ (FirstOrder.Language.BoundedFormula.Realize φ.toMathlibFormula)
      hcomp (Subsingleton.elim _ _))).trans (ih (Function.update s x a))
  | cmp _ hop _ _ => exact False.elim hop

/-- **Proposition (`main.tex:950-952`, Grädel–Tannen)**: for any pure `FO` formula `α` and finite
relational structure `𝒜`, `⟦α⟧_{π_𝒜, s} = 1` iff `𝒜 ⊨_s α`. -/
theorem eval_canonicalTruthInterp_eq_one_iff {τ : RelVocab} {A : Type*}
    [Fintype A] [DecidableEq A] [τ.toLanguage.Structure A] (s : ℕ → A) (α : FOFormula τ ∅) :
    α.eval .ordered (canonicalTruthInterp τ A) s = 1 ↔ α.toMathlibFormula.Realize s := by
  rw [FOFormula.realize_toMathlibFormula]
  induction α generalizing s with
  | eqVar x y =>
    by_cases h : s x = s y <;> simp [FOFormula.eval, FOFormula.ClassicalModels, h]
  | neqVar x y =>
    by_cases h : s x = s y <;> simp [FOFormula.eval, FOFormula.ClassicalModels, h]
  | relAtom R vs =>
    classical
    simp [FOFormula.eval, FOFormula.ClassicalModels, canonicalTruthInterp]
  | negRelAtom R vs =>
    classical
    simp [FOFormula.eval, FOFormula.ClassicalModels, canonicalTruthInterp,
      BoolSemiring.compl_eq_one_iff]
  | and φ ψ ih1 ih2 =>
    simp only [FOFormula.eval, FOFormula.ClassicalModels, ← ih1 s, ← ih2 s]
    rcases BoolSemiring.eq_zero_or_eq_one
      (φ.eval .ordered (canonicalTruthInterp τ A) s) with h1 | h1 <;>
    rcases BoolSemiring.eq_zero_or_eq_one
      (ψ.eval .ordered (canonicalTruthInterp τ A) s) with h2 | h2 <;>
      simp [h1, h2]
  | or φ ψ ih1 ih2 =>
    simp only [FOFormula.eval, FOFormula.ClassicalModels, ← ih1 s, ← ih2 s]
    rcases BoolSemiring.eq_zero_or_eq_one
      (φ.eval .ordered (canonicalTruthInterp τ A) s) with h1 | h1 <;>
    rcases BoolSemiring.eq_zero_or_eq_one
      (ψ.eval .ordered (canonicalTruthInterp τ A) s) with h2 | h2 <;>
      simp [h1, h2]
  | exists_ x φ ih =>
    simp only [FOFormula.eval, FOFormula.ClassicalModels, BoolSemiring.finset_sum_eq_one_iff,
      Finset.mem_univ, true_and]
    exact exists_congr fun a => ih (Function.update s x a)
  | forall_ x φ ih =>
    simp only [FOFormula.eval, FOFormula.ClassicalModels, BoolSemiring.finset_prod_eq_one_iff,
      Finset.mem_univ, forall_true_left]
    exact forall_congr' fun a => ih (Function.update s x a)
  | cmp _ hop _ _ => exact False.elim hop

/-! ### Proposition `equivprop` (`main.tex:957-959`) -/

/-- **Proposition `equivprop` (`main.tex:957-959`)**: for a positive nontrivial commutative
semiring `K`, `K`-interpretation `π`, and pure `FO` formula `α`,
`⟦α⟧_{π, s} = 0 ↔ ⟦α⟧_{ξ_K ∘ π, s} = 0`. -/
theorem eval_eq_zero_iff_xiHom {K : Type u} [CommSemiring K] [Nontrivial K] [IsPositiveSemiring K]
    (bo : BranchOrder K) {τ : RelVocab} {A : Type*} [Fintype A] [DecidableEq A]
    (π : KInterp τ A K) (s : ℕ → A) (α : FOFormula τ ∅) :
    α.eval bo π s = 0 ↔ α.eval .ordered (fun l => xiHom K (π l)) s = 0 := by
  rw [← FOFormula.eval_map_ringHom bo .ordered (xiHom K) π s α, xiHom_eq_zero_iff]

/-! ### Boolean Expressivity (`main.tex:970-980`) and `ℕ` Separation (`main.tex:982-999`) -/

/-- `K`-equivalence of two sentences over ALL `K`-interpretations (`main.tex:970-972`). -/
def KEquiv {K : Type u} [CommSemiring K] (bo : BranchOrder K) {τ : RelVocab} {O₁ O₂ : Set RelOp}
    (φ : FOFormula τ O₁) (ψ : FOFormula τ O₂) : Prop :=
  ∀ (n : ℕ) (π : KInterp τ (Fin n) K) (s : ℕ → Fin n),
    φ.eval bo π s = ψ.eval bo π s

/-- `K`-equivalence of two sentences over model-defining `K`-interpretations (`main.tex:876`,
`main.tex:970-972`). -/
def KEquivMD {K : Type u} [CommSemiring K] (bo : BranchOrder K) {τ : RelVocab} {O₁ O₂ : Set RelOp}
    (φ : FOFormula τ O₁) (ψ : FOFormula τ O₂) : Prop :=
  ∀ (n : ℕ) (π : KInterp τ (Fin n) K) (s : ℕ → Fin n),
    IsModelDefining π → φ.eval bo π s = ψ.eval bo π s

/-- On a model-defining `BoolSemiring`-interpretation, `nnf(¬α)` evaluates to the Boolean
complement of `α`. -/
theorem eval_nnfNeg_bool_of_modelDefining {τ : RelVocab} {A : Type*} [Fintype A] [DecidableEq A]
    {π : KInterp τ A BoolSemiring} (hmd : IsModelDefining π) (s : ℕ → A) (α : FOFormula τ ∅) :
    α.nnfNeg.eval .ordered π s = (α.eval .ordered π s).compl := by
  induction α generalizing s with
  | eqVar x y =>
    by_cases h : s x = s y <;> simp [FOFormula.nnfNeg, FOFormula.eval, h]
  | neqVar x y =>
    by_cases h : s x = s y <;> simp [FOFormula.nnfNeg, FOFormula.eval, h]
  | relAtom R vs =>
    simp only [FOFormula.nnfNeg, FOFormula.eval]
    have hm := hmd R (fun i => s (vs i))
    rcases BoolSemiring.eq_zero_or_eq_one (π ⟨R, true, fun i => s (vs i)⟩) with h1 | h1 <;>
    rcases BoolSemiring.eq_zero_or_eq_one (π ⟨R, false, fun i => s (vs i)⟩) with h2 | h2 <;>
      simp_all
  | negRelAtom R vs =>
    simp only [FOFormula.nnfNeg, FOFormula.eval]
    have hm := hmd R (fun i => s (vs i))
    rcases BoolSemiring.eq_zero_or_eq_one (π ⟨R, true, fun i => s (vs i)⟩) with h1 | h1 <;>
    rcases BoolSemiring.eq_zero_or_eq_one (π ⟨R, false, fun i => s (vs i)⟩) with h2 | h2 <;>
      simp_all
  | and φ ψ ih1 ih2 =>
    simp only [FOFormula.nnfNeg, FOFormula.eval, ih1 s, ih2 s]
    rcases BoolSemiring.eq_zero_or_eq_one (φ.eval .ordered π s) with h1 | h1 <;>
    rcases BoolSemiring.eq_zero_or_eq_one (ψ.eval .ordered π s) with h2 | h2 <;>
      simp [h1, h2]
  | or φ ψ ih1 ih2 =>
    simp only [FOFormula.nnfNeg, FOFormula.eval, ih1 s, ih2 s]
    rcases BoolSemiring.eq_zero_or_eq_one (φ.eval .ordered π s) with h1 | h1 <;>
    rcases BoolSemiring.eq_zero_or_eq_one (ψ.eval .ordered π s) with h2 | h2 <;>
      simp [h1, h2]
  | exists_ x φ ih =>
    simp only [FOFormula.nnfNeg, FOFormula.eval]
    rcases BoolSemiring.eq_zero_or_eq_one
        (∏ a : A, φ.nnfNeg.eval .ordered π (Function.update s x a)) with hp | hp
    · rw [hp]
      symm
      rw [BoolSemiring.compl_eq_zero_iff, BoolSemiring.finset_sum_eq_one_iff]
      rw [finset_prod_eq_zero_iff_of_positive] at hp
      rcases hp with ⟨a, ha, hfa⟩
      rw [ih, BoolSemiring.compl_eq_zero_iff] at hfa
      exact ⟨a, ha, hfa⟩
    · rw [hp]
      symm
      rw [BoolSemiring.compl_eq_one_iff, finset_sum_eq_zero_iff_of_positive]
      rw [BoolSemiring.finset_prod_eq_one_iff] at hp
      intro a ha
      have hfa := hp a ha
      rw [ih, BoolSemiring.compl_eq_one_iff] at hfa
      exact hfa
  | forall_ x φ ih =>
    simp only [FOFormula.nnfNeg, FOFormula.eval]
    rcases BoolSemiring.eq_zero_or_eq_one
        (∑ a : A, φ.nnfNeg.eval .ordered π (Function.update s x a)) with hs | hs
    · rw [hs]
      symm
      rw [BoolSemiring.compl_eq_zero_iff, BoolSemiring.finset_prod_eq_one_iff]
      rw [finset_sum_eq_zero_iff_of_positive] at hs
      intro a ha
      have hfa := hs a ha
      rw [ih, BoolSemiring.compl_eq_zero_iff] at hfa
      exact hfa
    · rw [hs]
      symm
      rw [BoolSemiring.compl_eq_one_iff, finset_prod_eq_zero_iff_of_positive]
      rw [BoolSemiring.finset_sum_eq_one_iff] at hs
      rcases hs with ⟨a, ha, hfa⟩
      rw [ih, BoolSemiring.compl_eq_one_iff] at hfa
      exact ⟨a, ha, hfa⟩
  | cmp _ hop _ _ => exact False.elim hop

/-- Translate any `FO(O)` formula into a pure `FO` formula over `BoolSemiring` using the four
`nnf` equivalences of `main.tex:979`. -/
def FOFormula.elimCmpBool {τ : RelVocab} {O : Set RelOp} : FOFormula τ O → FOFormula τ ∅
  | .eqVar x y => .eqVar x y
  | .neqVar x y => .neqVar x y
  | .relAtom R vs => .relAtom R vs
  | .negRelAtom R vs => .negRelAtom R vs
  | .and φ ψ => .and φ.elimCmpBool ψ.elimCmpBool
  | .or φ ψ => .or φ.elimCmpBool ψ.elimCmpBool
  | .exists_ x φ => .exists_ x φ.elimCmpBool
  | .forall_ x φ => .forall_ x φ.elimCmpBool
  | .cmp op _ φ ψ =>
    let a := φ.elimCmpBool
    let b := ψ.elimCmpBool
    match op with
    | .le => .or a.nnfNeg b
    | .nle => .and a b.nnfNeg
    | .eq => .or (.and a b) (.and a.nnfNeg b.nnfNeg)
    | .neq => .or (.and a.nnfNeg b) (.and a b.nnfNeg)

theorem FOFormula.freeVars_elimCmpBool {τ : RelVocab} {O : Set RelOp} (φ : FOFormula τ O) :
    φ.elimCmpBool.freeVars = φ.freeVars := by
  induction φ with
  | eqVar _ _ => rfl
  | neqVar _ _ => rfl
  | relAtom _ _ => rfl
  | negRelAtom _ _ => rfl
  | and _ _ ih1 ih2 => simp [elimCmpBool, freeVars, ih1, ih2]
  | or _ _ ih1 ih2 => simp [elimCmpBool, freeVars, ih1, ih2]
  | exists_ _ _ ih => simp [elimCmpBool, freeVars, ih]
  | forall_ _ _ ih => simp [elimCmpBool, freeVars, ih]
  | cmp op _ _ _ ih1 ih2 =>
    cases op <;> simp [elimCmpBool, freeVars, ih1, ih2]

/-- **Repaired Proposition (`main.tex:975-980`)**: over model-defining
`BoolSemiring`-interpretations, every `FO(=, ≠, ≤, ≰)` formula `φ` is `𝔹`-equivalent to the pure
`FO` formula `φ.elimCmpBool` (with the same free variables, so sentences map to sentences). -/
theorem fo_equiv_fo_full_bool_of_modelDefining {τ : RelVocab} {O : Set RelOp}
    (φ : FOFormula τ O) :
    KEquivMD (K := BoolSemiring) .ordered φ φ.elimCmpBool ∧
    φ.elimCmpBool.freeVars = φ.freeVars := by
  refine ⟨fun n π s hmd => ?_, φ.freeVars_elimCmpBool⟩
  induction φ generalizing s with
  | eqVar _ _ => rfl
  | neqVar _ _ => rfl
  | relAtom _ _ => rfl
  | negRelAtom _ _ => rfl
  | and _ _ ih1 ih2 => simp [FOFormula.elimCmpBool, FOFormula.eval, ih1 s, ih2 s]
  | or _ _ ih1 ih2 => simp [FOFormula.elimCmpBool, FOFormula.eval, ih1 s, ih2 s]
  | exists_ _ _ ih =>
    simp only [FOFormula.elimCmpBool, FOFormula.eval]
    exact Finset.sum_congr rfl fun a _ => ih _
  | forall_ _ _ ih =>
    simp only [FOFormula.elimCmpBool, FOFormula.eval]
    exact Finset.prod_congr rfl fun a _ => ih _
  | cmp op hop φ ψ ih1 ih2 =>
    simp only [FOFormula.elimCmpBool, FOFormula.eval]
    rw [ih1 s, ih2 s]
    cases op <;>
      simp only [FOFormula.eval, eval_nnfNeg_bool_of_modelDefining hmd] <;>
      rcases BoolSemiring.eq_zero_or_eq_one (φ.elimCmpBool.eval .ordered π s) with h1 | h1 <;>
      rcases BoolSemiring.eq_zero_or_eq_one (ψ.elimCmpBool.eval .ordered π s) with h2 | h2 <;>
      simp [h1, h2]

/-- **Counterexample to unrestricted Proposition (`main.tex:970-980`)**: without the
`model-defining` hypothesis (commented out at `main.tex:971`), `FO` and `FO(=)` are NOT equally
expressive over `BoolSemiring`. Specifically, for `τ = {P^1}`, the unnested sentence
`(∀ x P(x)) = (∀ x (x ≠ x))` is NOT `𝔹`-equivalent over all `BoolSemiring`-interpretations to
any pure `FO` formula `α`, because pure `FO` evaluation is monotone in `π` whereas `φ` is not. -/
theorem not_fo_equiv_fo_full_bool_unrestricted :
    let τ : RelVocab := ⟨1, fun _ => 1⟩
    let φ : FOFormula τ RelOp.allOps :=
      .cmp .eq trivial (.forall_ 0 (.relAtom 0 fun _ => 0)) (.forall_ 0 (.neqVar 0 0))
    φ.IsSentence ∧ φ.IsUnnested ∧
    ¬ ∃ α : FOFormula τ ∅, KEquiv (K := BoolSemiring) .ordered φ α := by
  intro τ φ
  refine ⟨?_, ?_, ?_⟩
  · simp [φ, FOFormula.IsSentence, FOFormula.freeVars]
  · simp [φ, FOFormula.IsUnnested, FOFormula.IsPureFO]
  · rintro ⟨α, hα⟩
    let π₀ : KInterp τ (Fin 1) BoolSemiring := fun _ => 0
    let π₁ : KInterp τ (Fin 1) BoolSemiring := fun l => if l.pos then 1 else 0
    have hle : ∀ l, π₀ l ≤ π₁ l := fun l => by
      simp only [π₀, π₁]
      split_ifs <;> decide
    have hmono := α.eval_mono_bool hle (fun _ => (0 : Fin 1))
    have h0 : φ.eval .ordered π₀ (fun _ => (0 : Fin 1)) = 1 := by
      simp [φ, FOFormula.eval, π₀]
    have h1 : φ.eval .ordered π₁ (fun _ => (0 : Fin 1)) = 0 := by
      simp [φ, FOFormula.eval, π₁]
    rw [← hα 1 π₀ (fun _ => 0), ← hα 1 π₁ (fun _ => 0), h0, h1] at hmono
    exact absurd hmono (by decide)

/-- **Example (`main.tex:982-999`)**: over the natural numbers semiring `ℕ`, none of the four
sentences `∀ x P(x) = ∀ x Q(x)`, `∀ x P(x) ≠ ∀ x Q(x)`, `∀ x Q(x) ≤ ∀ x P(x)`, and
`∀ x Q(x) ≰ ∀ x P(x)` is `ℕ`-equivalent to any pure `FO` formula, even when restricted to
model-defining `ℕ`-interpretations. -/
theorem not_fo_equiv_nat_examples :
    let τ : RelVocab := ⟨2, fun _ => 1⟩
    let P : FOFormula τ RelOp.allOps := .forall_ 0 (.relAtom 0 fun _ => 0)
    let Q : FOFormula τ RelOp.allOps := .forall_ 0 (.relAtom 1 fun _ => 0)
    (¬ ∃ α : FOFormula τ ∅, KEquivMD (K := ℕ) .ordered (.cmp .eq trivial P Q) α) ∧
    (¬ ∃ α : FOFormula τ ∅, KEquivMD (K := ℕ) .ordered (.cmp .neq trivial P Q) α) ∧
    (¬ ∃ α : FOFormula τ ∅, KEquivMD (K := ℕ) .ordered (.cmp .le trivial Q P) α) ∧
    (¬ ∃ α : FOFormula τ ∅, KEquivMD (K := ℕ) .ordered (.cmp .nle trivial Q P) α) := by
  intro τ P Q
  let π : KInterp τ (Fin 1) ℕ := fun l => if l.pos then 1 else 0
  let π' : KInterp τ (Fin 1) ℕ := fun l =>
    if l.pos then (if l.rel = 0 then 1 else 2) else 0
  have hmd : IsModelDefining π := fun R args => by simp [π]
  have hmd' : IsModelDefining π' := fun R args => by
    fin_cases R <;> simp [π']
  have hxi : (fun l => xiHom ℕ (π l)) = (fun l => xiHom ℕ (π' l)) := by
    have h2 : xiHom ℕ 2 = 1 := (xiHom_eq_one_iff 2).mpr (by decide)
    funext l
    rcases l with ⟨R, pos, args⟩
    fin_cases R <;> cases pos <;> simp [π, π', h2]
  have helper : ∀ (φ : FOFormula τ RelOp.allOps),
      (φ.eval .ordered π (fun _ => 0) = 1 ∧ φ.eval .ordered π' (fun _ => 0) = 0 ∨
       φ.eval .ordered π (fun _ => 0) = 0 ∧ φ.eval .ordered π' (fun _ => 0) = 1) →
      ¬ ∃ α : FOFormula τ ∅, KEquivMD (K := ℕ) .ordered φ α := by
    rintro φ hsep ⟨α, hα⟩
    have h1 := eval_eq_zero_iff_xiHom (K := ℕ) .ordered π (fun _ => 0) α
    have h2 := eval_eq_zero_iff_xiHom (K := ℕ) .ordered π' (fun _ => 0) α
    rw [hxi] at h1
    have hiff : α.eval .ordered π (fun _ => 0) = 0 ↔ α.eval .ordered π' (fun _ => 0) = 0 :=
      h1.trans h2.symm
    rw [← hα 1 π (fun _ => 0) hmd, ← hα 1 π' (fun _ => 0) hmd'] at hiff
    rcases hsep with ⟨ha, hb⟩ | ⟨ha, hb⟩ <;> simp [ha, hb] at hiff
  have hP : P.eval .ordered π (fun _ => 0) = 1 := by
    simp [P, FOFormula.eval, π]
  have hQ : Q.eval .ordered π (fun _ => 0) = 1 := by
    simp [Q, FOFormula.eval, π]
  have hP' : P.eval .ordered π' (fun _ => 0) = 1 := by
    simp [P, FOFormula.eval, π']
  have hQ' : Q.eval .ordered π' (fun _ => 0) = 2 := by
    have h10 : (1 : Fin 2) ≠ 0 := by decide
    simp [Q, FOFormula.eval, π', h10]
  refine ⟨helper _ (Or.inl ?_), helper _ (Or.inr ?_), helper _ (Or.inl ?_),
      helper _ (Or.inr ?_)⟩
  · simp [FOFormula.eval, hP, hQ, hP', hQ']
  · simp [FOFormula.eval, hP, hQ, hP', hQ']
  · simp [FOFormula.eval, hP, hQ, hP', hQ']
  · simp [FOFormula.eval, hP, hQ, hP', hQ']

/-! ### Tropical Flight-Network Example (`main.tex:904-934`, Figure `fig:air`) -/

/-- Flight-network `MinTropical (WithTop ℤ)` interpretation from Figure `fig:air`
(`main.tex:904-934`), with airports `0 = HEL`, `1 = NRT`, `2 = MEL`, `3 = LAX`. -/
def flightNetworkInterp : KInterp ⟨1, fun _ => 2⟩ (Fin 4) (MinTropical (WithTop ℤ)) := fun l =>
  let a := l.args 0
  let b := l.args 1
  let w : WithTop ℤ :=
    if (a = 0 ∧ b = 1) ∨ (a = 1 ∧ b = 0) then (13 : ℤ)
    else if (a = 0 ∧ b = 3) ∨ (a = 3 ∧ b = 0) then (11 : ℤ)
    else if (a = 2 ∧ b = 3) ∨ (a = 3 ∧ b = 2) then (16 : ℤ)
    else if (a = 3 ∧ b = 1) ∨ (a = 1 ∧ b = 3) then (10 : ℤ)
    else if (a = 2 ∧ b = 1) ∨ (a = 1 ∧ b = 2) then (10 : ℤ)
    else ⊤
  if l.pos then MinTropical.trop w else if w = ⊤ then 1 else 0

/-- `flightNetworkInterp` is model-defining. -/
theorem isModelDefining_flightNetworkInterp : IsModelDefining flightNetworkInterp := by
  intro R args
  fin_cases R
  have hargs : args = ![args 0, args 1] := by
    funext i
    fin_cases i <;> rfl
  rw [hargs]
  generalize args 0 = a
  generalize args 1 = b
  rw [← MinTropical.untrop_inj_iff, MinTropical.untrop_zero, ne_eq,
    ← MinTropical.untrop_inj_iff, MinTropical.untrop_zero]
  fin_cases a <;> fin_cases b <;> decide

/-- For every direct flight edge `(x, y)` in Figure `fig:air`, the direct duration is strictly
shorter than every 2-hop flight duration `E(x, z) + E(z, y)` (tropical product
`E(x, z) * E(z, y)`). -/
theorem flightNetwork_direct_shorter_two_hop (x y z : Fin 4)
    (hdir : flightNetworkInterp ⟨0, true, ![x, y]⟩ ≠ 0) :
    flightNetworkInterp ⟨0, true, ![x, y]⟩ <
      flightNetworkInterp ⟨0, true, ![x, z]⟩ * flightNetworkInterp ⟨0, true, ![z, y]⟩ := by
  rw [ne_eq, ← MinTropical.untrop_inj_iff, MinTropical.untrop_zero] at hdir
  rw [← MinTropical.untrop_lt_iff, MinTropical.untrop_mul]
  fin_cases x <;> fin_cases y <;> fin_cases z <;>
    simp only [flightNetworkInterp, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ↓reduceIte, MinTropical.untrop_trop] at hdir ⊢ <;>
    first | exact absurd rfl hdir | decide

/-! ### Encoding `enc(π)` (`main.tex:1011-1021`) -/

/-- Exact length `|enc(π)| = ∑_{R ∈ τ} |A|^{max(ar(R), 1)} * 2` (`main.tex:1035`). -/
def encLength (τ : RelVocab) (m : ℕ) : ℕ :=
  ∑ R : Fin τ.numRels, m ^ max (τ.arity R) 1 * 2

/-- For a nonempty relational vocabulary `τ`, `m ↦ encLength τ m` is strictly increasing. -/
theorem encLength_strictMono {τ : RelVocab} (hne : 0 < τ.numRels) :
    StrictMono (encLength τ) := by
  intro m₁ m₂ hm
  unfold encLength
  refine Finset.sum_lt_sum (fun R _ => ?_) ⟨⟨0, hne⟩, Finset.mem_univ _, ?_⟩
  · exact Nat.mul_le_mul_right 2 (Nat.pow_le_pow_left hm.le _)
  · exact Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hm (by omega)) (by omega)

/-- For a nonempty relational vocabulary `τ`, `|A|` is uniquely determined by `|enc(π)|`. -/
theorem encLength_injective {τ : RelVocab} (hne : 0 < τ.numRels) :
    Function.Injective (encLength τ) :=
  (encLength_strictMono hne).injective

/-- For a nonempty vocabulary `τ`, `2 * m ≤ encLength τ m`. -/
theorem two_mul_le_encLength {τ : RelVocab} (hne : 0 < τ.numRels) (m : ℕ) :
    2 * m ≤ encLength τ m := by
  unfold encLength
  have hmem : (⟨0, hne⟩ : Fin τ.numRels) ∈ Finset.univ := Finset.mem_univ _
  have hle : m ^ max (τ.arity ⟨0, hne⟩) 1 * 2 ≤
      ∑ R : Fin τ.numRels, m ^ max (τ.arity R) 1 * 2 :=
    Finset.single_le_sum (f := fun R : Fin τ.numRels => m ^ max (τ.arity R) 1 * 2)
      (fun _ _ => Nat.zero_le _) hmem
  have hpow : m ≤ m ^ max (τ.arity ⟨0, hne⟩) 1 := by
    rcases Nat.eq_zero_or_pos m with rfl | hm
    · exact Nat.zero_le _
    · calc m = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ max (τ.arity ⟨0, hne⟩) 1 := Nat.pow_le_pow_right hm (le_max_right _ _)
  omega

/-- Canonical bijection `Fin (m ^ r) ≃ (Fin r → Fin m)` in mixed-radix / lexicographic order. -/
def finPowEquiv (m : ℕ) : ∀ r : ℕ, Fin (m ^ r) ≃ (Fin r → Fin m)
  | 0 =>
    { toFun := fun _ => Fin.elim0
      invFun := fun _ => ⟨0, by simp⟩
      left_inv := fun i => by ext; exact (Nat.lt_one_iff.mp (by simpa using i.isLt)).symm
      right_inv := fun f => funext fun i => Fin.elim0 i }
  | r + 1 =>
    { toFun := fun i =>
        have hpos : 0 < m := by
          by_contra h0
          have hm : m = 0 := by omega
          have hpow : m ^ (r + 1) = 0 := by rw [hm, zero_pow (Nat.succ_ne_zero r)]
          exact Nat.not_lt_zero i.val (lt_of_lt_of_eq i.isLt hpow)
        let q : Fin (m ^ r) := ⟨i.val / m, (Nat.div_lt_iff_lt_mul hpos).mpr (by
          simpa [pow_succ] using i.isLt)⟩
        let rem : Fin m := ⟨i.val % m, Nat.mod_lt _ hpos⟩
        Fin.snoc (finPowEquiv m r q) rem
      invFun := fun f =>
        let head : Fin (m ^ r) := (finPowEquiv m r).symm (Fin.init f)
        let tail : Fin m := f (Fin.last r)
        ⟨head.val * m + tail.val, by
          have h1 := head.isLt
          have h2 := tail.isLt
          rw [pow_succ]
          nlinarith⟩
      left_inv := fun i => by
        ext
        simp only [Fin.init_snoc, Equiv.symm_apply_apply, Fin.snoc_last]
        exact Nat.div_add_mod' i.val m
      right_inv := fun f => by
        have hpos : 0 < m := Nat.pos_of_ne_zero fun hm =>
          (Fin.elim0 (hm ▸ f (Fin.last r)) : False)
        funext j
        refine Fin.lastCases ?_ (fun j' => ?_) j
        · simp only [Fin.snoc_last]
          ext
          simp only [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt (f (Fin.last r)).isLt]
        · simp only [Fin.snoc_castSucc]
          have hquot : (((finPowEquiv m r).symm (Fin.init f)).val * m + (f (Fin.last r)).val) / m =
              ((finPowEquiv m r).symm (Fin.init f)).val := by
            rw [mul_comm, Nat.mul_add_div hpos, Nat.div_eq_of_lt (f (Fin.last r)).isLt, add_zero]
          have hq : (⟨(((finPowEquiv m r).symm (Fin.init f)).val * m + (f (Fin.last r)).val) / m,
              hquot.symm ▸ ((finPowEquiv m r).symm (Fin.init f)).isLt⟩ : Fin (m ^ r)) =
              (finPowEquiv m r).symm (Fin.init f) := by
            ext; exact hquot
          rw [hq, Equiv.apply_symm_apply]
          rfl }

/-- Encode the literals of a single relation symbol `R` over `Fin m`: positive literals followed
by negative literals, repeating arity-0 symbols `m` times (`main.tex:1020`). -/
def encodeRel (τ : RelVocab) {m : ℕ} {K : Type u} (π : KInterp τ (Fin m) K)
    (R : Fin τ.numRels) : List K :=
  if h0 : τ.arity R = 0 then
    let posVal := π ⟨R, true, fun i => Fin.elim0 (h0 ▸ i)⟩
    let negVal := π ⟨R, false, fun i => Fin.elim0 (h0 ▸ i)⟩
    List.replicate m posVal ++ List.replicate m negVal
  else
    let posList := List.ofFn fun i : Fin (m ^ τ.arity R) =>
      π ⟨R, true, finPowEquiv m (τ.arity R) i⟩
    let negList := List.ofFn fun i : Fin (m ^ τ.arity R) =>
      π ⟨R, false, finPowEquiv m (τ.arity R) i⟩
    posList ++ negList

theorem encodeRel_length (τ : RelVocab) {m : ℕ} {K : Type u} (π : KInterp τ (Fin m) K)
    (R : Fin τ.numRels) :
    (encodeRel τ π R).length = m ^ max (τ.arity R) 1 * 2 := by
  unfold encodeRel
  split_ifs with h0
  · simp [h0, mul_two]
  · have hmax : max (τ.arity R) 1 = τ.arity R := max_eq_left (by omega)
    simp [hmax, mul_two]

/-- Encode a `K`-interpretation on `Fin m` into `K^*` (`main.tex:1011-1021`, `def:enc`). -/
def encodeInterpFin (τ : RelVocab) {m : ℕ} {K : Type u} (π : KInterp τ (Fin m) K) : List K :=
  (List.ofFn fun R : Fin τ.numRels => encodeRel τ π R).flatten

theorem encodeInterpFin_length (τ : RelVocab) {m : ℕ} {K : Type u} (π : KInterp τ (Fin m) K) :
    (encodeInterpFin τ π).length = encLength τ m := by
  unfold encodeInterpFin encLength
  rw [List.length_flatten, List.map_ofFn, List.sum_ofFn]
  exact Finset.sum_congr rfl fun R _ => encodeRel_length τ π R

/-- Encode a `K`-interpretation on any finite linearly ordered set `A` into `K^*` via its unique
order isomorphism `Fin (Fintype.card A) ≃o A` (`main.tex:1011-1021`). -/
noncomputable def encodeInterp (τ : RelVocab) {A : Type*} [Fintype A] [LinearOrder A] {K : Type u}
    (π : KInterp τ A K) : List K :=
  let e : Fin (Fintype.card A) ≃o (Finset.univ : Finset A) := Finset.univ.orderIsoOfFin rfl
  encodeInterpFin τ fun l => π ⟨l.rel, l.pos, fun i => (e (l.args i)).1⟩

theorem encodeInterp_length (τ : RelVocab) {A : Type*} [Fintype A] [LinearOrder A] {K : Type u}
    (π : KInterp τ A K) :
    (encodeInterp τ π).length = encLength τ (Fintype.card A) :=
  encodeInterpFin_length τ _

theorem encodeInterp_eq (τ : RelVocab) {A : Type*} [Fintype A] [LinearOrder A] {K : Type u}
    (π : KInterp τ A K) :
    encodeInterp τ π =
      encodeInterpFin τ
        (fun l => π ⟨l.rel, l.pos, fun i => ((Finset.univ.orderIsoOfFin rfl) (l.args i)).1⟩) := by
  rfl

/-- Starting index of relation `R`'s block inside `encodeInterpFin τ π`. -/
def relOffset (τ : RelVocab) (m : ℕ) (R : Fin τ.numRels) : ℕ :=
  ∑ S : Fin τ.numRels, if S < R then m ^ max (τ.arity S) 1 * 2 else 0

/-- Exact index in `encodeInterpFin τ π` of the literal `⟨R, pos, args⟩` (for `m ≥ 1` when
`arity R = 0`, using copy `0`). -/
def literalIndex (τ : RelVocab) (m : ℕ) (l : Literal τ (Fin m)) : ℕ :=
  let base := relOffset τ m l.rel
  let block := m ^ max (τ.arity l.rel) 1
  let signOff := if l.pos then 0 else block
  let tupleIdx :=
    if _h0 : τ.arity l.rel = 0 then 0
    else ((finPowEquiv m (τ.arity l.rel)).symm l.args).val
  base + signOff + tupleIdx

theorem literalIndex_lt_encLength (τ : RelVocab) {m : ℕ} (hm : 0 < m)
    (l : Literal τ (Fin m)) : literalIndex τ m l < encLength τ m := by
  unfold literalIndex relOffset encLength
  have hsplit :
      (∑ S : Fin τ.numRels, if S < l.rel then m ^ max (τ.arity S) 1 * 2 else 0) +
        m ^ max (τ.arity l.rel) 1 * 2 ≤
      ∑ S : Fin τ.numRels, m ^ max (τ.arity S) 1 * 2 := by
    have hle : ∀ S : Fin τ.numRels,
        (if S < l.rel then m ^ max (τ.arity S) 1 * 2 else 0) +
          (if S = l.rel then m ^ max (τ.arity S) 1 * 2 else 0) ≤
        m ^ max (τ.arity S) 1 * 2 := fun S => by
      by_cases h1 : S < l.rel
      · have h2 : S ≠ l.rel := ne_of_lt h1
        simp [h1, h2]
      · by_cases h2 : S = l.rel <;> simp [h1, h2]
    calc
      (∑ S : Fin τ.numRels, if S < l.rel then m ^ max (τ.arity S) 1 * 2 else 0) +
          m ^ max (τ.arity l.rel) 1 * 2
        = (∑ S : Fin τ.numRels, if S < l.rel then m ^ max (τ.arity S) 1 * 2 else 0) +
            (∑ S : Fin τ.numRels, if S = l.rel then m ^ max (τ.arity S) 1 * 2 else 0) := by
          simp
      _ = ∑ S : Fin τ.numRels, ((if S < l.rel then m ^ max (τ.arity S) 1 * 2 else 0) +
            (if S = l.rel then m ^ max (τ.arity S) 1 * 2 else 0)) := by
          rw [← Finset.sum_add_distrib]
      _ ≤ ∑ S : Fin τ.numRels, m ^ max (τ.arity S) 1 * 2 :=
          Finset.sum_le_sum fun S _ => hle S
  have hinner : (if l.pos then 0 else m ^ max (τ.arity l.rel) 1) +
      (if _h0 : τ.arity l.rel = 0 then 0
        else ((finPowEquiv m (τ.arity l.rel)).symm l.args).val) <
      m ^ max (τ.arity l.rel) 1 * 2 := by
    split_ifs with hp h0 h0'
    · have : 0 < m ^ max (τ.arity l.rel) 1 := Nat.pow_pos hm
      omega
    · have hlt := ((finPowEquiv m (τ.arity l.rel)).symm l.args).isLt
      have hmax : max (τ.arity l.rel) 1 = τ.arity l.rel := max_eq_left (by omega)
      rw [hmax]; omega
    · have : 0 < m ^ max (τ.arity l.rel) 1 := Nat.pow_pos hm
      omega
    · have hlt := ((finPowEquiv m (τ.arity l.rel)).symm l.args).isLt
      have hmax : max (τ.arity l.rel) 1 = τ.arity l.rel := max_eq_left (by omega)
      rw [hmax]; omega
  dsimp only
  linarith

/-- Helper: indexing into the `flatten` of `List.ofFn f`. -/
theorem getElem_flatten_ofFn {α : Type*} {N : ℕ} (f : Fin N → List α)
    (R : Fin N) (k : ℕ) (hk : k < (f R).length) :
    let off := ∑ S : Fin N, if S < R then (f S).length else 0
    have hlt : off + k < (List.ofFn f).flatten.length := by
      simp only [List.length_flatten, List.map_ofFn, List.sum_ofFn, Function.comp_apply]
      have hle : (∑ S : Fin N, if S < R then (f S).length else 0) + (f R).length ≤
          ∑ S : Fin N, (f S).length := by
        calc
          (∑ S : Fin N, if S < R then (f S).length else 0) + (f R).length
            = (∑ S : Fin N, if S < R then (f S).length else 0) +
                (∑ S : Fin N, if S = R then (f S).length else 0) := by simp
          _ = ∑ S : Fin N, ((if S < R then (f S).length else 0) +
                (if S = R then (f S).length else 0)) := (Finset.sum_add_distrib).symm
          _ ≤ ∑ S : Fin N, (f S).length := Finset.sum_le_sum fun S _ => by
              by_cases h1 : S < R
              · simp [h1, ne_of_lt h1]
              · by_cases h2 : S = R <;> simp [h1, h2]
      dsimp only [off]
      omega
    (List.ofFn f).flatten[off + k]'hlt = (f R)[k]'hk := by
  induction N with
  | zero => exact Fin.elim0 R
  | succ N ih =>
    revert R hk
    refine Fin.cases ?_ (fun R' => ?_)
    · intro hk off hlt
      simp only [List.ofFn_succ, List.flatten_cons]
      have hoff : off = 0 := by
        simp only [off]
        exact Finset.sum_eq_zero fun S _ => by simp
      simp only [hoff, zero_add]
      exact List.getElem_append_left hk
    · intro hk off hlt
      simp only [List.ofFn_succ, List.flatten_cons]
      have h0lt : (0 : Fin (N + 1)) < R'.succ := Fin.succ_pos R'
      have hoff : off = (f 0).length + ∑ S : Fin N, if S < R' then (f S.succ).length else 0 := by
        simp only [off, Fin.sum_univ_succ, h0lt, ↓reduceIte, Fin.succ_lt_succ_iff]
      have hge : (f 0).length ≤ off + k := by omega
      rw [List.getElem_append_right hge]
      have hsub : off + k - (f 0).length =
          (∑ S : Fin N, if S < R' then (f S.succ).length else 0) + k := by omega
      simp only [hsub]
      exact ih (fun S => f S.succ) R' hk

/-- Reading `encodeInterpFin τ π` at `literalIndex τ m l` recovers `π l` (for `m > 0`). -/
theorem getElem_encodeInterpFin_literalIndex (τ : RelVocab) {m : ℕ} (hm : 0 < m)
    {K : Type u} (π : KInterp τ (Fin m) K) (l : Literal τ (Fin m)) :
    (encodeInterpFin τ π)[literalIndex τ m l]'(by
      rw [encodeInterpFin_length]; exact literalIndex_lt_encLength τ hm l) = π l := by
  let f : Fin τ.numRels → List K := fun R => encodeRel τ π R
  let block := m ^ max (τ.arity l.rel) 1
  let k := (if l.pos then 0 else block) +
    (if _h0 : τ.arity l.rel = 0 then 0
      else ((finPowEquiv m (τ.arity l.rel)).symm l.args).val)
  have hk : k < (f l.rel).length := by
    rw [encodeRel_length]
    dsimp only [k, block]
    split_ifs with hp h0 h0'
    · have : 0 < m ^ max (τ.arity l.rel) 1 := Nat.pow_pos hm; omega
    · have hlt := ((finPowEquiv m (τ.arity l.rel)).symm l.args).isLt
      have hmax : max (τ.arity l.rel) 1 = τ.arity l.rel := max_eq_left (by omega)
      rw [hmax]; omega
    · have : 0 < m ^ max (τ.arity l.rel) 1 := Nat.pow_pos hm; omega
    · have hlt := ((finPowEquiv m (τ.arity l.rel)).symm l.args).isLt
      have hmax : max (τ.arity l.rel) 1 = τ.arity l.rel := max_eq_left (by omega)
      rw [hmax]; omega
  have hoff : relOffset τ m l.rel = ∑ S : Fin τ.numRels, if S < l.rel then (f S).length else 0 :=
    Finset.sum_congr rfl fun S _ => by simp [f, encodeRel_length]
  have hidx : literalIndex τ m l =
      (∑ S : Fin τ.numRels, if S < l.rel then (f S).length else 0) + k := by
    simp only [literalIndex, ← hoff, k, block, add_assoc]
  have hmain := getElem_flatten_ofFn f l.rel k hk
  have hget : (encodeInterpFin τ π)[literalIndex τ m l]'(by
      rw [encodeInterpFin_length]; exact literalIndex_lt_encLength τ hm l) = (f l.rel)[k]'hk := by
    have hfl : encodeInterpFin τ π = (List.ofFn f).flatten := rfl
    simp only [hfl, hidx]
    exact hmain
  rw [hget]
  rcases l with ⟨R, pos, args⟩
  dsimp only [f, encodeRel, k, block]
  by_cases h0 : τ.arity R = 0
  · cases pos
    · simp only [h0, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, add_zero]
      rw [List.getElem_append_right (by simp), List.getElem_replicate]
      congr 1; congr 1; funext i; exact Fin.elim0 (h0 ▸ i)
    · simp only [h0, ↓reduceDIte, ↓reduceIte, add_zero]
      rw [List.getElem_append_left (by simpa using hm), List.getElem_replicate]
      congr 1; congr 1; funext i; exact Fin.elim0 (h0 ▸ i)
  · have hmax : max (τ.arity R) 1 = τ.arity R := max_eq_left (by omega)
    cases pos
    · simp only [h0, ↓reduceDIte, Bool.false_eq_true, ↓reduceIte, hmax]
      rw [List.getElem_append_right (by simp), List.getElem_ofFn]
      simp only [List.length_ofFn, Nat.add_sub_cancel_left]
      congr 1; congr 1
      exact Equiv.apply_symm_apply (finPowEquiv m (τ.arity R)) args
    · simp only [h0, ↓reduceDIte, ↓reduceIte, zero_add]
      rw [List.getElem_append_left (by simp), List.getElem_ofFn]
      congr 1; congr 1
      exact Equiv.apply_symm_apply (finPowEquiv m (τ.arity R)) args

/-- Formula for `encLength τ m` as a finite sum over `Fin τ.numRels`. -/
theorem encLength_eq_sum (τ : RelVocab) (m : ℕ) :
    encLength τ m = ∑ R : Fin τ.numRels, m ^ max (τ.arity R) 1 * 2 := by rfl

/-- Formula for `relOffset τ m R` as a prefix sum over `S < R`. -/
theorem relOffset_eq_sum (τ : RelVocab) (m : ℕ) (R : Fin τ.numRels) :
    relOffset τ m R = ∑ S : Fin τ.numRels, if S < R then m ^ max (τ.arity S) 1 * 2 else 0 := by rfl

/-- Functoriality of `encodeInterpFin` under post-composition `g ∘ π`. -/
theorem encodeInterpFin_map (τ : RelVocab) {m : ℕ} {α β : Type*}
    (π : KInterp τ (Fin m) α) (g : α → β) :
    encodeInterpFin τ (g ∘ π) = (encodeInterpFin τ π).map g := by
  unfold encodeInterpFin
  rw [List.map_flatten, List.map_ofFn]
  congr 1
  apply List.ext_getElem (by simp)
  intro j _ _
  simp only [List.getElem_ofFn, Function.comp_apply]
  unfold encodeRel
  split_ifs with h0
  · simp [List.map_append, List.map_replicate]
  · simp [List.map_append, List.map_ofFn, Function.comp_def]

/-- Explicit expansion of `encodeInterpFin τ π` as `(List.ofFn (encodeRel τ π)).flatten`. -/
theorem encodeInterpFin_eq_flatten (τ : RelVocab) {m : ℕ} {α : Type*} (π : KInterp τ (Fin m) α) :
    encodeInterpFin τ π = (List.ofFn fun R => encodeRel τ π R).flatten := by rfl

/-- Explicit expansion of `encodeRel τ π R` when `τ.arity R = 0`. -/
theorem encodeRel_eq_of_zero (τ : RelVocab) {m : ℕ} {α : Type*} (π : KInterp τ (Fin m) α)
    (R : Fin τ.numRels) (h0 : τ.arity R = 0) :
    encodeRel τ π R =
      List.replicate m (π ⟨R, true, fun i => Fin.elim0 (h0 ▸ i)⟩) ++
      List.replicate m (π ⟨R, false, fun i => Fin.elim0 (h0 ▸ i)⟩) := by
  unfold encodeRel
  simp [h0]

/-- Explicit expansion of `encodeRel τ π R` when `τ.arity R ≠ 0`. -/
theorem encodeRel_eq_of_ne_zero (τ : RelVocab) {m : ℕ} {α : Type*} (π : KInterp τ (Fin m) α)
    (R : Fin τ.numRels) (h0 : τ.arity R ≠ 0) :
    encodeRel τ π R =
      List.ofFn (fun i : Fin (m ^ τ.arity R) => π ⟨R, true, finPowEquiv m (τ.arity R) i⟩) ++
      List.ofFn (fun i : Fin (m ^ τ.arity R) => π ⟨R, false, finPowEquiv m (τ.arity R) i⟩) := by
  unfold encodeRel
  simp [h0]

/-- Every `FO(O)` formula has at least one more AST node than quantifiers (`q + 1 ≤ |φ|`). -/
theorem FOFormula.quantCount_add_one_le_size {τ : RelVocab} {O : Set RelOp} (φ : FOFormula τ O) :
    φ.quantCount + 1 ≤ φ.size := by
  induction φ <;> simp [FOFormula.quantCount, FOFormula.size] <;> omega

/-- Semantic size equations for `FOFormula.size`. -/
@[simp] theorem FOFormula.size_eqVar {τ : RelVocab} {O : Set RelOp} (x y : ℕ) :
    (FOFormula.eqVar (τ := τ) (O := O) x y).size = 1 := by rfl
@[simp] theorem FOFormula.size_neqVar {τ : RelVocab} {O : Set RelOp} (x y : ℕ) :
    (FOFormula.neqVar (τ := τ) (O := O) x y).size = 1 := by rfl
@[simp] theorem FOFormula.size_relAtom {τ : RelVocab} {O : Set RelOp}
    (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    (FOFormula.relAtom (O := O) R vs).size = 1 := by rfl
@[simp] theorem FOFormula.size_negRelAtom {τ : RelVocab} {O : Set RelOp}
    (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    (FOFormula.negRelAtom (O := O) R vs).size = 1 := by rfl
@[simp] theorem FOFormula.size_and {τ : RelVocab} {O : Set RelOp} (φ ψ : FOFormula τ O) :
    (FOFormula.and φ ψ).size = 1 + φ.size + ψ.size := by rfl
@[simp] theorem FOFormula.size_or {τ : RelVocab} {O : Set RelOp} (φ ψ : FOFormula τ O) :
    (FOFormula.or φ ψ).size = 1 + φ.size + ψ.size := by rfl
@[simp] theorem FOFormula.size_exists_ {τ : RelVocab} {O : Set RelOp} (x : ℕ)
    (φ : FOFormula τ O) : (FOFormula.exists_ x φ).size = 1 + φ.size := by rfl
@[simp] theorem FOFormula.size_forall_ {τ : RelVocab} {O : Set RelOp} (x : ℕ)
    (φ : FOFormula τ O) : (FOFormula.forall_ x φ).size = 1 + φ.size := by rfl
@[simp] theorem FOFormula.size_cmp {τ : RelVocab} {O : Set RelOp} (op : RelOp) (hop : op ∈ O)
    (φ ψ : FOFormula τ O) : (FOFormula.cmp op hop φ ψ).size = 1 + φ.size + ψ.size := by rfl

/-- Semantic quantifier-count equations for `FOFormula.quantCount`. -/
@[simp] theorem FOFormula.quantCount_eqVar {τ : RelVocab} {O : Set RelOp} (x y : ℕ) :
    (FOFormula.eqVar (τ := τ) (O := O) x y).quantCount = 0 := by rfl
@[simp] theorem FOFormula.quantCount_neqVar {τ : RelVocab} {O : Set RelOp} (x y : ℕ) :
    (FOFormula.neqVar (τ := τ) (O := O) x y).quantCount = 0 := by rfl
@[simp] theorem FOFormula.quantCount_relAtom {τ : RelVocab} {O : Set RelOp}
    (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    (FOFormula.relAtom (O := O) R vs).quantCount = 0 := by rfl
@[simp] theorem FOFormula.quantCount_negRelAtom {τ : RelVocab} {O : Set RelOp}
    (R : Fin τ.numRels) (vs : Fin (τ.arity R) → ℕ) :
    (FOFormula.negRelAtom (O := O) R vs).quantCount = 0 := by rfl
@[simp] theorem FOFormula.quantCount_and {τ : RelVocab} {O : Set RelOp} (φ ψ : FOFormula τ O) :
    (FOFormula.and φ ψ).quantCount = φ.quantCount + ψ.quantCount := by rfl
@[simp] theorem FOFormula.quantCount_or {τ : RelVocab} {O : Set RelOp} (φ ψ : FOFormula τ O) :
    (FOFormula.or φ ψ).quantCount = φ.quantCount + ψ.quantCount := by rfl
@[simp] theorem FOFormula.quantCount_exists_ {τ : RelVocab} {O : Set RelOp} (x : ℕ)
    (φ : FOFormula τ O) : (FOFormula.exists_ x φ).quantCount = 1 + φ.quantCount := by rfl
@[simp] theorem FOFormula.quantCount_forall_ {τ : RelVocab} {O : Set RelOp} (x : ℕ)
    (φ : FOFormula τ O) : (FOFormula.forall_ x φ).quantCount = 1 + φ.quantCount := by rfl
@[simp] theorem FOFormula.quantCount_cmp {τ : RelVocab} {O : Set RelOp} (op : RelOp)
    (hop : op ∈ O) (φ ψ : FOFormula τ O) :
    (FOFormula.cmp op hop φ ψ).quantCount = φ.quantCount + ψ.quantCount := by rfl

/-- Horner-rule recurrence for `(finPowEquiv m (k + 1)).symm`. -/
theorem finPowEquiv_symm_succ_val (m k : ℕ) (args : Fin (k + 1) → Fin m) :
    ((finPowEquiv m (k + 1)).symm args).val =
      ((finPowEquiv m k).symm (Fin.init args)).val * m + (args (Fin.last k)).val := by rfl

/-- Explicit formula for `literalIndex` on an arity-0 relation symbol. -/
theorem literalIndex_eq_of_zero (τ : RelVocab) (m : ℕ) (l : Literal τ (Fin m))
    (h0 : τ.arity l.rel = 0) :
    literalIndex τ m l = relOffset τ m l.rel + (if l.pos then 0 else m) := by
  cases hl : l.pos <;> simp [literalIndex, h0, hl]

/-- Explicit formula for `literalIndex` on a positive-arity relation symbol. -/
theorem literalIndex_eq_of_ne_zero (τ : RelVocab) (m : ℕ) (l : Literal τ (Fin m))
    (h0 : τ.arity l.rel ≠ 0) :
    literalIndex τ m l =
      relOffset τ m l.rel + (if l.pos then 0 else m ^ τ.arity l.rel) +
        ((finPowEquiv m (τ.arity l.rel)).symm l.args).val := by
  unfold literalIndex
  have hmax : max (τ.arity l.rel) 1 = τ.arity l.rel := max_eq_left (by omega)
  simp [h0, hmax]

/-- Every relation block `[relOffset τ m R, relOffset τ m R + m ^ max (τ.arity R) 1 * 2)` fits
inside `encLength τ m`. -/
theorem relOffset_add_block_le_encLength (τ : RelVocab) (m : ℕ) (R : Fin τ.numRels) :
    relOffset τ m R + m ^ max (τ.arity R) 1 * 2 ≤ encLength τ m := by
  unfold relOffset encLength
  calc
    (∑ S : Fin τ.numRels, if S < R then m ^ max (τ.arity S) 1 * 2 else 0) +
        m ^ max (τ.arity R) 1 * 2
      = (∑ S : Fin τ.numRels, if S < R then m ^ max (τ.arity S) 1 * 2 else 0) +
          (∑ S : Fin τ.numRels, if S = R then m ^ max (τ.arity S) 1 * 2 else 0) := by simp
    _ = ∑ S : Fin τ.numRels, ((if S < R then m ^ max (τ.arity S) 1 * 2 else 0) +
          (if S = R then m ^ max (τ.arity S) 1 * 2 else 0)) := (Finset.sum_add_distrib).symm
    _ ≤ ∑ S : Fin τ.numRels, m ^ max (τ.arity S) 1 * 2 := Finset.sum_le_sum fun S _ => by
        by_cases h1 : S < R
        · simp [h1, ne_of_lt h1]
        · by_cases h2 : S = R <;> simp [h1, h2]

end Papers.arxiv_2502_12939
