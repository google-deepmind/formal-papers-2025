module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: José Luis Castiglioni, Rodolfo C.
   Ertola-Biraben, "Rough sets semantics for the three-valued extension of first-order Priest's
   da Costa logic", arXiv:2505.09302v2, https://arxiv.org/abs/2505.09302. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Order.Closure.RoughSet.Basic
public import «Papers».arxiv_2505_09302.Syntax

/-!
# Algebraic, Kripke, and Rough-Set Semantics for `ID₃` (Sections 3 & 4)

This module formalizes Sections 3 and 4 of Castiglioni and Ertola-Biraben (`arXiv:2505.09302v2`):

- **Subsection 3.1 (`ThreeVal`, `AlgConsequence`)**: The three-element regular bi-Stone double
  p-algebra $\mathbf{3} = \{0 < \frac{1}{2} < 1\}$ (`ThreeVal`), its meet-complement $\neg$ and
  join-complement $D$, verification of regularity ($x \wedge Dx \le x \vee \neg x$) and the
  bi-Stone laws ($\neg x \vee \neg\neg x = 1$, $Dx \wedge DDx = 0$), and propositional algebraic
  consequence.
- **Subsection 3.2 (`TwoNode`, `TwoNodeKripkeStructure`, `TwoNodeKripkeModel`, `forces`,
  `KripkeConsequence`, `KripkeValid`)**: Constant-domain Kripke semantics over the two-node poset
  $(K, \le) = \{1 < \frac{1}{2}\}$, upward persistence (`forces_mono`), and capture-avoiding
  substitution (`forces_subst`).
- **Section 4 (`RoughStructure`, `RoughInterpretation`, `roughVal`, `RoughConsequence`)**:
  Pawlak approximation-space semantics assigning truth values
  $v_{\mathcal{I}}(\alpha) \in \mathbf{3}$ via lower and upper approximations in $(U^n, \theta^n)$,
  Remark 3 characterizing $\Box$ and $\neg\neg$ as lower and upper rough approximations, and
  rough-set semantic consequence $\Gamma \vDash \alpha$.
-/

public section

namespace Papers.arxiv_2505_09302

universe u v w

/-! ### Algebraic semantics on the 3-element regular bi-Stone double p-algebra `3` (Section 3.1) -/

/-- The three-element universe `{0 < 1/2 < 1}` of the regular bi-Stone double p-algebra **3**
(Section 3.1, line 669). -/
inductive ThreeVal : Type
  /-- Falsity truth value `0`. -/
  | zero : ThreeVal
  /-- Intermediate rough-boundary truth value `1/2`. -/
  | half : ThreeVal
  /-- Designated truth value `1`. -/
  | one : ThreeVal
  deriving DecidableEq, Repr

namespace ThreeVal

instance instInhabited : Inhabited ThreeVal := ⟨.zero⟩

/-- Order-preserving encoding of `ThreeVal` into `Fin 3` (`0 ↦ 0`, `1/2 ↦ 1`, `1 ↦ 2`). -/
@[expose]
def toFin3 : ThreeVal → Fin 3
  | .zero => 0
  | .half => 1
  | .one => 2

/-- Decoding of `Fin 3` into `ThreeVal`. -/
@[expose]
def ofFin3 : Fin 3 → ThreeVal
  | 0 => .zero
  | 1 => .half
  | 2 => .one

theorem toFin3_injective : Function.Injective toFin3 := by
  intro a b h
  cases a <;> cases b <;> simp [toFin3] at h ⊢

@[simp]
theorem ofFin3_toFin3 (x : ThreeVal) : ofFin3 (toFin3 x) = x := by
  cases x <;> rfl

@[simp]
theorem toFin3_ofFin3 (n : Fin 3) : toFin3 (ofFin3 n) = n := by
  rcases n with ⟨_ | _ | _ | n, hn⟩
  · rfl
  · rfl
  · rfl
  · omega

/-- Linear order `0 < 1/2 < 1` on `ThreeVal`. -/
instance instLinearOrder : LinearOrder ThreeVal :=
  LinearOrder.lift' toFin3 toFin3_injective

instance instBoundedOrder : BoundedOrder ThreeVal where
  bot := .zero
  top := .one
  bot_le x := by cases x <;> decide
  le_top x := by cases x <;> decide

@[simp] theorem zero_le (x : ThreeVal) : ThreeVal.zero ≤ x := bot_le
@[simp] theorem le_one (x : ThreeVal) : x ≤ ThreeVal.one := le_top
@[simp] theorem zero_lt_half : ThreeVal.zero < ThreeVal.half := by decide
@[simp] theorem half_lt_one : ThreeVal.half < ThreeVal.one := by decide
@[simp] theorem zero_lt_one : ThreeVal.zero < ThreeVal.one := by decide

theorem eq_zero_or_half_or_one (x : ThreeVal) :
    x = .zero ∨ x = .half ∨ x = .one := by
  cases x <;> simp

theorem half_le_iff_ne_zero {x : ThreeVal} :
    ThreeVal.half ≤ x ↔ x ≠ .zero := by
  cases x <;> decide

theorem eq_one_iff_not_le_half {x : ThreeVal} :
    x = .one ↔ ¬(x ≤ .half) := by
  cases x <;> decide

/-- Meet-complement (intuitionistic negation) `¬` on **3** (`0 ↦ 1`, `1/2 ↦ 0`, `1 ↦ 0`). -/
@[expose]
def neg : ThreeVal → ThreeVal
  | .zero => .one
  | .half => .zero
  | .one => .zero

/-- Join-complement (dual intuitionistic negation) `D` on **3** (`0 ↦ 1`, `1/2 ↦ 1`, `1 ↦ 0`). -/
@[expose]
def dualNeg : ThreeVal → ThreeVal
  | .zero => .one
  | .half => .one
  | .one => .zero

@[simp] theorem neg_zero : ThreeVal.zero.neg = .one := rfl
@[simp] theorem neg_half : ThreeVal.half.neg = .zero := rfl
@[simp] theorem neg_one : ThreeVal.one.neg = .zero := rfl

@[simp] theorem dualNeg_zero : ThreeVal.zero.dualNeg = .one := rfl
@[simp] theorem dualNeg_half : ThreeVal.half.dualNeg = .one := rfl
@[simp] theorem dualNeg_one : ThreeVal.one.dualNeg = .zero := rfl

/-- Meet-complement adjunction `x ∧ y = 0 ↔ y ≤ ¬x` on **3** (Section 3.1, line 656). -/
theorem inf_eq_zero_iff_le_neg (x y : ThreeVal) :
    x ⊓ y = .zero ↔ y ≤ x.neg := by
  cases x <;> cases y <;> decide

/-- Join-complement adjunction `x ∨ y = 1 ↔ Dx ≤ y` on **3** (Section 3.1, line 656). -/
theorem sup_eq_one_iff_dualNeg_le (x y : ThreeVal) :
    x ⊔ y = .one ↔ x.dualNeg ≤ y := by
  cases x <;> cases y <;> decide

theorem inf_neg_self (x : ThreeVal) : x ⊓ x.neg = .zero := by
  cases x <;> decide

theorem sup_dualNeg_self (x : ThreeVal) : x ⊔ x.dualNeg = .one := by
  cases x <;> decide

/-- Regularity law `x ∧ Dx ≤ x ∨ ¬x` on **3** (Section 3.1, line 661). -/
theorem regular (x : ThreeVal) : x ⊓ x.dualNeg ≤ x ⊔ x.neg := by
  cases x <;> decide

/-- Stone law `¬x ∨ ¬¬x = 1` on **3** (Section 3.1, line 665). -/
theorem stone (x : ThreeVal) : x.neg ⊔ x.neg.neg = .one := by
  cases x <;> decide

/-- Co-Stone law `Dx ∧ DDx = 0` on **3** (Section 3.1, line 665). -/
theorem coStone (x : ThreeVal) : x.dualNeg ⊓ x.dualNeg.dualNeg = .zero := by
  cases x <;> decide

/-- Derived bi-Stone identity `¬Dx = ¬D¬Dx` on **3** (Section 3.1, line 667). -/
theorem neg_dualNeg_idem (x : ThreeVal) :
    x.dualNeg.neg = x.dualNeg.neg.dualNeg.neg := by
  cases x <;> decide

/-- Derived bi-Stone identity `D¬x = D¬D¬x` on **3** (Section 3.1, line 667). -/
theorem dualNeg_neg_idem (x : ThreeVal) :
    x.neg.dualNeg = x.neg.dualNeg.neg.dualNeg := by
  cases x <;> decide

/-- Set infimum `min S` in the complete 3-element chain **3** (`min ∅ = 1`). -/
@[expose]
noncomputable def sInf (S : Set ThreeVal) : ThreeVal := by
  classical
  exact if .zero ∈ S then .zero else if .half ∈ S then .half else .one

/-- Set supremum `max S` in the complete 3-element chain **3** (`max ∅ = 0`). -/
@[expose]
noncomputable def sSup (S : Set ThreeVal) : ThreeVal := by
  classical
  exact if .one ∈ S then .one else if .half ∈ S then .half else .zero

/-- Indexed infimum `min_{a} f(a)` in **3**. -/
@[expose]
noncomputable def iInfVal {α : Type*} (f : α → ThreeVal) : ThreeVal :=
  sInf (Set.range f)

/-- Indexed supremum `max_{a} f(a)` in **3**. -/
@[expose]
noncomputable def iSupVal {α : Type*} (f : α → ThreeVal) : ThreeVal :=
  sSup (Set.range f)

theorem sInf_eq_one_iff {S : Set ThreeVal} :
    sInf S = .one ↔ ∀ x ∈ S, x = .one := by
  classical
  unfold sInf
  constructor
  · intro h x hx
    split_ifs at h with h0 h1
    rcases eq_zero_or_half_or_one x with rfl | rfl | rfl
    · exact absurd hx h0
    · exact absurd hx h1
    · rfl
  · intro h
    have h0 : ThreeVal.zero ∉ S := fun hm ↦ by cases h _ hm
    have h1 : ThreeVal.half ∉ S := fun hm ↦ by cases h _ hm
    simp [h0, h1]

theorem half_le_sInf_iff {S : Set ThreeVal} :
    ThreeVal.half ≤ sInf S ↔ ∀ x ∈ S, ThreeVal.half ≤ x := by
  classical
  unfold sInf
  constructor
  · intro h x hx
    split_ifs at h with h0 h1
    · cases h
    · rcases eq_zero_or_half_or_one x with rfl | rfl | rfl
      · exact absurd hx h0
      · exact le_rfl
      · decide
    · rcases eq_zero_or_half_or_one x with rfl | rfl | rfl
      · exact absurd hx h0
      · exact absurd hx h1
      · decide
  · intro h
    have h0 : ThreeVal.zero ∉ S := fun hm ↦ by
      have := h _ hm
      cases this
    simp only [h0, ↓reduceIte]
    split_ifs <;> decide

theorem iInfVal_eq_one_iff {α : Type*} {f : α → ThreeVal} :
    iInfVal f = .one ↔ ∀ a : α, f a = .one := by
  simp [iInfVal, sInf_eq_one_iff]

theorem half_le_iInfVal_iff {α : Type*} {f : α → ThreeVal} :
    ThreeVal.half ≤ iInfVal f ↔ ∀ a : α, ThreeVal.half ≤ f a := by
  simp [iInfVal, half_le_sInf_iff]

theorem iSupVal_eq_one_iff {α : Type*} {f : α → ThreeVal} :
    iSupVal f = .one ↔ ∃ a : α, f a = .one := by
  classical
  unfold iSupVal sSup
  simp only [Set.mem_range]
  split_ifs with h1 h2
  · simp [h1]
  · simp [h1]
  · simp [h1]

theorem half_le_iSupVal_iff {α : Type*} {f : α → ThreeVal} :
    ThreeVal.half ≤ iSupVal f ↔ ∃ a : α, ThreeVal.half ≤ f a := by
  classical
  unfold iSupVal sSup
  simp only [Set.mem_range]
  constructor
  · intro h
    split_ifs at h with h1 h2
    · rcases h1 with ⟨a, ha⟩; exact ⟨a, ha ▸ by decide⟩
    · rcases h2 with ⟨a, ha⟩; exact ⟨a, ha ▸ le_rfl⟩
    · cases h
  · rintro ⟨a, ha⟩
    have hex : (∃ x, f x = .one) ∨ (∃ x, f x = .half) := by
      rcases eq_zero_or_half_or_one (f a) with h0 | h1 | h2
      · rw [h0] at ha; cases ha
      · exact Or.inr ⟨a, h1⟩
      · exact Or.inl ⟨a, h2⟩
    rcases hex with h1 | h2
    · simp [h1]
    · split_ifs <;> decide

theorem iInfVal_const {α : Type*} [Nonempty α] (c : ThreeVal) :
    iInfVal (fun _ : α ↦ c) = c := by
  classical
  cases c <;> simp [iInfVal, sInf]

theorem iSupVal_const {α : Type*} [Nonempty α] (c : ThreeVal) :
    iSupVal (fun _ : α ↦ c) = c := by
  classical
  cases c <;> simp [iSupVal, sSup]

end ThreeVal

/-- Propositional formulas over `{∧, ∨, ¬, D, ⊥}` for algebraic consequence on **3**
(Section 3.1, line 671). -/
inductive PropFormula (PVar : Type v) : Type v
  | bot : PropFormula PVar
  | var (p : PVar) : PropFormula PVar
  | and (α β : PropFormula PVar) : PropFormula PVar
  | or (α β : PropFormula PVar) : PropFormula PVar
  | neg (α : PropFormula PVar) : PropFormula PVar
  | dualNeg (α : PropFormula PVar) : PropFormula PVar

/-- Valuation of a propositional formula into the regular bi-Stone double p-algebra **3**
(Section 3.1, line 673). -/
@[expose]
def propEval {PVar : Type v} (val : PVar → ThreeVal) : PropFormula PVar → ThreeVal
  | .bot => .zero
  | .var p => val p
  | .and α β => propEval val α ⊓ propEval val β
  | .or α β => propEval val α ⊔ propEval val β
  | .neg α => (propEval val α).neg
  | .dualNeg α => (propEval val α).dualNeg

/-- Propositional algebraic consequence `min {v(γ) : γ ∈ Γ} ≤ v(α)` over **3**
(Section 3.1, line 673). -/
@[expose]
def AlgConsequence {PVar : Type v} (Γ : Set (PropFormula PVar)) (α : PropFormula PVar) : Prop :=
  ∀ val : PVar → ThreeVal, ThreeVal.sInf (propEval val '' Γ) ≤ propEval val α

/-! ### Kripke semantics for `ID₃` over the two-node frame `{1 < 1/2}` (Section 3.2) -/

/-- The two-element Kripke frame `(K, ≤) = {1 < 1/2}` used for Kripke semantics of **ID₃**
(Section 3.2, line 724; Section 5, line 840). Note `1 < 1/2` in the frame order. -/
inductive TwoNode : Type
  /-- Bottom node `1` (stronger truth: `1 ⊩ α` implies `1/2 ⊩ α`). -/
  | one : TwoNode
  /-- Top node `1/2`. -/
  | half : TwoNode
  deriving DecidableEq, Repr

namespace TwoNode

instance instInhabited : Inhabited TwoNode := ⟨.one⟩

/-- Order-preserving encoding `1 ↦ 0`, `1/2 ↦ 1` into `Fin 2`. -/
@[expose]
def toFin2 : TwoNode → Fin 2
  | .one => 0
  | .half => 1

theorem toFin2_injective : Function.Injective toFin2 := by
  intro a b h
  cases a <;> cases b <;> simp [toFin2] at h ⊢

/-- Frame order `1 < 1/2` on `TwoNode`. -/
instance instLinearOrder : LinearOrder TwoNode :=
  LinearOrder.lift' toFin2 toFin2_injective

instance instBoundedOrder : BoundedOrder TwoNode where
  bot := .one
  top := .half
  bot_le k := by cases k <;> decide
  le_top k := by cases k <;> decide

@[simp] theorem one_le (k : TwoNode) : TwoNode.one ≤ k := bot_le
@[simp] theorem le_half (k : TwoNode) : k ≤ TwoNode.half := le_top
@[simp] theorem one_lt_half : TwoNode.one < TwoNode.half := by decide
@[simp] theorem not_half_le_one : ¬(TwoNode.half ≤ TwoNode.one) := by decide

end TwoNode

/-- A constant-domain first-order $L$-Kripke structure `(K, ≤, U, ρ)` over the two-node frame
`(K, ≤) = {1 < 1/2}` (Section 3.2, Definition at line 685 & line 724). -/
structure TwoNodeKripkeStructure (Rel : ℕ+ → Type u) : Type (max u (w + 1)) where
  /-- Non-empty constant domain `U`. -/
  U : Type w
  /-- Witness that `U` is non-empty. -/
  [nonemptyU : Nonempty U]
  /-- Monotone realization `R^ρ_k ⊆ U^n` of each `n`-ary predicate symbol at each node `k`. -/
  rel : ∀ (n : ℕ+), Rel n → TwoNode → Set (Fin n → U)
  /-- Upward persistence `k ≤ k' ⟹ R^ρ_k ⊆ R^ρ_{k'}` along the frame order. -/
  mono : ∀ (n : ℕ+) (r : Rel n) {k k' : TwoNode}, k ≤ k' → rel n r k ⊆ rel n r k'

instance TwoNodeKripkeStructure.instNonemptyU {Rel : ℕ+ → Type u}
    (S : TwoNodeKripkeStructure.{u, w} Rel) : Nonempty S.U :=
  S.nonemptyU

/-- A first-order $L$-Kripke model `K = (K, ≤, U, ρ, e)` over `(K, ≤) = {1 < 1/2}` equipped
with a variable assignment `e : Var → U` (Section 3.2, Definition at line 693). -/
structure TwoNodeKripkeModel (Rel : ℕ+ → Type u) (Var : Type v) : Type (max u v (w + 1))
    extends TwoNodeKripkeStructure.{u, w} Rel where
  /-- Variable assignment `e : Var → U`. -/
  assign : Var → U

namespace TwoNodeKripkeModel

/-- $x$-variant Kripke model `K^{u/x}` updating `e` at variable `x` to `u ∈ U`
(Section 3.2, line 689). -/
@[expose]
def update {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (M : TwoNodeKripkeModel.{u, v, w} Rel Var) (x : Var) (u : M.U) :
    TwoNodeKripkeModel.{u, v, w} Rel Var where
  toTwoNodeKripkeStructure := M.toTwoNodeKripkeStructure
  assign := Function.update M.assign x u

@[simp]
theorem update_toStructure {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (M : TwoNodeKripkeModel.{u, v, w} Rel Var) (x : Var) (u : M.U) :
    (M.update x u).toTwoNodeKripkeStructure = M.toTwoNodeKripkeStructure := rfl

@[simp]
theorem update_assign_self {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (M : TwoNodeKripkeModel.{u, v, w} Rel Var) (x : Var) (u : M.U) :
    (M.update x u).assign x = u := by
  simp [update]

@[simp]
theorem update_assign_of_ne {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (M : TwoNodeKripkeModel.{u, v, w} Rel Var) {x y : Var} (hyx : y ≠ x) (u : M.U) :
    (M.update x u).assign y = M.assign y := by
  simp [update, hyx]

/-- Kripke forcing relation `k ⊩ α` in `K = (K, ≤, U, ρ, e)` (Section 3.2, lines 696–715). -/
@[expose]
def forces {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (M : TwoNodeKripkeModel.{u, v, w} Rel Var) : TwoNode → Formula Rel Var → Prop
  | _, .bot => False
  | k, .rel n r args => (fun i ↦ M.assign (args i)) ∈ M.rel n r k
  | k, .and α β => M.forces k α ∧ M.forces k β
  | k, .or α β => M.forces k α ∨ M.forces k β
  | k, .neg α => ∀ k' : TwoNode, k ≤ k' → ¬ M.forces k' α
  | k, .dualNeg α => ∃ k' : TwoNode, k' ≤ k ∧ ¬ M.forces k' α
  | k, .all x α => ∀ k' : TwoNode, k ≤ k' → ∀ u : M.U, (M.update x u).forces k' α
  | k, .ex x α => ∃ u : M.U, (M.update x u).forces k α

@[simp] theorem forces_bot {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (M : TwoNodeKripkeModel.{u, v, w} Rel Var) (k : TwoNode) :
    M.forces k .bot ↔ False := Iff.rfl

@[simp] theorem forces_rel {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (M : TwoNodeKripkeModel.{u, v, w} Rel Var) (k : TwoNode) (n : ℕ+) (r : Rel n)
    (args : Fin n → Var) :
    M.forces k (.rel n r args) ↔ (fun i ↦ M.assign (args i)) ∈ M.rel n r k := Iff.rfl

@[simp] theorem forces_and {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (M : TwoNodeKripkeModel.{u, v, w} Rel Var) (k : TwoNode) (α β : Formula Rel Var) :
    M.forces k (.and α β) ↔ M.forces k α ∧ M.forces k β := Iff.rfl

@[simp] theorem forces_or {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (M : TwoNodeKripkeModel.{u, v, w} Rel Var) (k : TwoNode) (α β : Formula Rel Var) :
    M.forces k (.or α β) ↔ M.forces k α ∨ M.forces k β := Iff.rfl

@[simp] theorem forces_neg {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (M : TwoNodeKripkeModel.{u, v, w} Rel Var) (k : TwoNode) (α : Formula Rel Var) :
    M.forces k (.neg α) ↔ ∀ k' : TwoNode, k ≤ k' → ¬ M.forces k' α := Iff.rfl

@[simp] theorem forces_dualNeg {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (M : TwoNodeKripkeModel.{u, v, w} Rel Var) (k : TwoNode) (α : Formula Rel Var) :
    M.forces k (.dualNeg α) ↔ ∃ k' : TwoNode, k' ≤ k ∧ ¬ M.forces k' α := Iff.rfl

@[simp] theorem forces_all {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (M : TwoNodeKripkeModel.{u, v, w} Rel Var) (k : TwoNode) (x : Var) (α : Formula Rel Var) :
    M.forces k (.all x α) ↔ ∀ k' : TwoNode, k ≤ k' → ∀ u : M.U, (M.update x u).forces k' α :=
  Iff.rfl

@[simp] theorem forces_ex {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (M : TwoNodeKripkeModel.{u, v, w} Rel Var) (k : TwoNode) (x : Var) (α : Formula Rel Var) :
    M.forces k (.ex x α) ↔ ∃ u : M.U, (M.update x u).forces k α := Iff.rfl

/-- Upward persistence (monotonicity) of Kripke forcing: `k ≤ k' ⟹ k ⊩ α ⟹ k' ⊩ α`. -/
theorem forces_mono {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    {M : TwoNodeKripkeModel.{u, v, w} Rel Var} {k k' : TwoNode} (hkk' : k ≤ k')
    {α : Formula Rel Var} (h : M.forces k α) : M.forces k' α := by
  induction α generalizing M k k' with
  | bot => exact h
  | rel n r args => exact M.mono n r hkk' h
  | and _ _ ih₁ ih₂ => exact ⟨ih₁ hkk' h.1, ih₂ hkk' h.2⟩
  | or _ _ ih₁ ih₂ => exact h.imp (ih₁ hkk') (ih₂ hkk')
  | neg _ _ => intro k'' hk'k''; exact h k'' (hkk'.trans hk'k'')
  | dualNeg _ _ =>
    rcases h with ⟨k₀, hk₀k, hk₀⟩
    exact ⟨k₀, hk₀k.trans hkk', hk₀⟩
  | all _ _ _ => intro k'' hk'k'' u; exact h k'' (hkk'.trans hk'k'') u
  | ex _ _ ih =>
    rcases h with ⟨u, hu⟩
    exact ⟨u, ih hkk' hu⟩

/-- Specialization of `forces_mono` from node `1` to node `1/2`. -/
theorem forces_half_of_forces_one {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    {M : TwoNodeKripkeModel.{u, v, w} Rel Var} {α : Formula Rel Var}
    (h : M.forces .one α) : M.forces .half α :=
  forces_mono (TwoNode.one_le .half) h

/-- Coincidence lemma: Kripke forcing of `α` depends only on the assignment on `α.freeVars`. -/
theorem forces_congr_assign {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (S : TwoNodeKripkeStructure.{u, w} Rel) {e₁ e₂ : Var → S.U}
    {α : Formula Rel Var} (he : ∀ v ∈ α.freeVars, e₁ v = e₂ v) (k : TwoNode) :
    ({ toTwoNodeKripkeStructure := S, assign := e₁ } : TwoNodeKripkeModel Rel Var).forces k α ↔
    ({ toTwoNodeKripkeStructure := S, assign := e₂ } : TwoNodeKripkeModel Rel Var).forces k α := by
  induction α generalizing e₁ e₂ k with
  | bot => rfl
  | rel n r args =>
    simp only [forces_rel]
    have hfun : (fun i ↦ e₁ (args i)) = (fun i ↦ e₂ (args i)) := by
      funext i
      exact he (args i) (Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩)
    rw [hfun]
  | and α β ih₁ ih₂ =>
    simp only [Formula.freeVars_and, Finset.mem_union] at he
    simp only [forces_and, ih₁ (fun v hv ↦ he v (Or.inl hv)), ih₂ (fun v hv ↦ he v (Or.inr hv))]
  | or α β ih₁ ih₂ =>
    simp only [Formula.freeVars_or, Finset.mem_union] at he
    simp only [forces_or, ih₁ (fun v hv ↦ he v (Or.inl hv)), ih₂ (fun v hv ↦ he v (Or.inr hv))]
  | neg α ih =>
    simp only [forces_neg]
    exact forall₂_congr fun k' _ ↦ not_congr (ih he k')
  | dualNeg α ih =>
    simp only [forces_dualNeg]
    exact exists_congr fun k' ↦ and_congr_right fun _ ↦ not_congr (ih he k')
  | all x α ih =>
    simp only [forces_all, update]
    refine forall₂_congr fun k' _ ↦ forall_congr' fun u ↦ ih (fun v hv ↦ ?_) k'
    by_cases hvx : v = x
    · subst hvx; simp
    · simp only [Function.update_of_ne hvx]
      exact he v (Finset.mem_erase.mpr ⟨hvx, hv⟩)
  | ex x α ih =>
    simp only [forces_ex, update]
    refine exists_congr fun u ↦ ih (fun v hv ↦ ?_) k
    by_cases hvx : v = x
    · subst hvx; simp
    · simp only [Function.update_of_ne hvx]
      exact he v (Finset.mem_erase.mpr ⟨hvx, hv⟩)

/-- Renaming variables via `f : Var → Var` in a formula corresponds to precomposing the assignment
with `f` whenever `f` is injective on `α.allVars`. -/
theorem forces_mapVars_of_injOn {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (S : TwoNodeKripkeStructure.{u, w} Rel) (e : Var → S.U) (f : Var → Var)
    {α : Formula Rel Var} (hinj : Set.InjOn f ↑α.allVars) (k : TwoNode) :
    ({ toTwoNodeKripkeStructure := S, assign := e } : TwoNodeKripkeModel Rel Var).forces k
      (α.mapVars f) ↔
    ({ toTwoNodeKripkeStructure := S, assign := e ∘ f } :
      TwoNodeKripkeModel Rel Var).forces k α := by
  induction α generalizing e k with
  | bot => rfl
  | rel n r args => simp [Formula.mapVars_rel, forces_rel]
  | and α β ih₁ ih₂ =>
    simp only [Formula.allVars_and, Finset.coe_union] at hinj
    simp only [Formula.mapVars_and, forces_and,
      ih₁ e (hinj.mono Set.subset_union_left) k,
      ih₂ e (hinj.mono Set.subset_union_right) k]
  | or α β ih₁ ih₂ =>
    simp only [Formula.allVars_or, Finset.coe_union] at hinj
    simp only [Formula.mapVars_or, forces_or,
      ih₁ e (hinj.mono Set.subset_union_left) k,
      ih₂ e (hinj.mono Set.subset_union_right) k]
  | neg α ih =>
    simp only [Formula.mapVars_neg, forces_neg]
    exact forall₂_congr fun k' _ ↦ not_congr (ih e hinj k')
  | dualNeg α ih =>
    simp only [Formula.mapVars_dualNeg, forces_dualNeg]
    exact exists_congr fun k' ↦ and_congr_right fun _ ↦ not_congr (ih e hinj k')
  | all x α ih =>
    simp only [Formula.allVars_all, Finset.coe_insert] at hinj
    simp only [Formula.mapVars_all, forces_all, update]
    refine forall₂_congr fun k' _ ↦ forall_congr' fun u ↦ ?_
    rw [ih (Function.update e (f x) u) (hinj.mono (Set.subset_insert _ _)) k']
    apply forces_congr_assign S
    intro v hv
    by_cases hvx : v = x
    · subst hvx; simp
    · have hfv : f v ≠ f x := fun hfx ↦ hvx (hinj
        (Set.mem_insert_of_mem x (Finset.mem_coe.mpr (Formula.freeVars_subset_allVars _ hv)))
        (Set.mem_insert _ _) hfx)
      simp [Function.comp_def, hvx, hfv]
  | ex x α ih =>
    simp only [Formula.allVars_ex, Finset.coe_insert] at hinj
    simp only [Formula.mapVars_ex, forces_ex, update]
    refine exists_congr fun u ↦ ?_
    rw [ih (Function.update e (f x) u) (hinj.mono (Set.subset_insert _ _)) k]
    apply forces_congr_assign S
    intro v hv
    by_cases hvx : v = x
    · subst hvx; simp
    · have hfv : f v ≠ f x := fun hfx ↦ hvx (hinj
        (Set.mem_insert_of_mem x (Finset.mem_coe.mpr (Formula.freeVars_subset_allVars _ hv)))
        (Set.mem_insert _ _) hfx)
      simp [Function.comp_def, hvx, hfv]

/-- Semantic substitution lemma for Kripke forcing: `K^{e(y)/x}, k ⊩ α ↔ K, k ⊩ α[y/x]`. -/
theorem forces_subst {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var] [Infinite Var]
    (M : TwoNodeKripkeModel.{u, v, w} Rel Var) (x y : Var) (k : TwoNode)
    (α : Formula Rel Var) :
    (M.update x (M.assign y)).forces k α ↔ M.forces k (α.subst x y) := by
  rcases M with ⟨S, e⟩
  induction α using Formula.subst.induct (Rel := Rel) x y generalizing k e with
  | case1 => simp
  | case2 n r args =>
    simp only [Formula.subst_rel, forces_rel, update]
    have hfun : (fun i ↦ Function.update e x (e y) (args i)) =
        (fun i ↦ e (if args i = x then y else args i)) := by
      funext i
      by_cases hix : args i = x <;> simp [hix]
    rw [hfun]
  | case3 _ _ ih₁ ih₂ =>
    simp only [Formula.subst_and, forces_and, ih₁ k e, ih₂ k e]
  | case4 _ _ ih₁ ih₂ =>
    simp only [Formula.subst_or, forces_or, ih₁ k e, ih₂ k e]
  | case5 _ ih =>
    simp only [Formula.subst_neg, forces_neg]
    exact forall₂_congr fun k' _ ↦ not_congr (ih k' e)
  | case6 _ ih =>
    simp only [Formula.subst_dualNeg, forces_dualNeg]
    exact exists_congr fun k' ↦ and_congr_right fun _ ↦ not_congr (ih k' e)
  | case7 =>
    simp only [Formula.subst, ↓reduceIte, forces_all, update]
    refine forall₂_congr fun k' _ ↦ forall_congr' fun u ↦ ?_
    simp [Function.update_idem]
  | case8 z α hz hxy _ ih =>
    rw [Formula.subst, ite_eq_right hz, ite_eq_left hxy]
    simp only [forces_all, update]
    set w := freshVar ({x, y} ∪ α.allVars)
    have hw : w ∉ ({x, y} ∪ α.allVars) := freshVar_notMem _
    have hwα : w ∉ α.allVars := fun h ↦ hw (by simp [h])
    refine forall₂_congr fun k' _ ↦ forall_congr' fun u ↦ ?_
    rw [← ih k' (Function.update e w u)]
    have hinj : Set.InjOn (varVariant id z w) ↑α.allVars := by
      intro a ha b hb hab
      by_cases haz : a = z <;> by_cases hbz : b = z
      · exact haz.trans hbz.symm
      · subst haz
        rw [varVariant_self, varVariant_of_ne _ _ hbz, id_eq] at hab
        exact absurd hab (fun h ↦ hwα (h ▸ Finset.mem_coe.mp hb))
      · subst hbz
        rw [varVariant_of_ne _ _ haz, varVariant_self, id_eq] at hab
        exact absurd hab.symm (fun h ↦ hwα (h ▸ Finset.mem_coe.mp ha))
      · simpa [varVariant_of_ne _ _ haz, varVariant_of_ne _ _ hbz] using hab
    refine Iff.trans ?_ (forces_mapVars_of_injOn S (Function.update (Function.update e w u) x
      ((Function.update e w u) y)) (varVariant id z _) hinj k').symm
    apply forces_congr_assign S
    intro v hv
    have hvy : y ≠ w := fun h ↦ hw (by simp [h])
    have hxw : w ≠ x := fun h ↦ hw (by simp [h])
    simp only [Function.update_of_ne hvy]
    by_cases hvz : v = z
    · subst hvz
      simp [hxw]
    · by_cases hvx : v = x
      · subst hvx
        simp [hvz]
      · have hvw : v ≠ w := fun h ↦ hwα (h ▸ Formula.freeVars_subset_allVars _ hv)
        simp [hvz, hvx, hvw]
  | case9 z α hz hxy ih =>
    rw [Formula.subst, ite_eq_right hz, ite_eq_right hxy]
    simp only [forces_all, update]
    refine forall₂_congr fun k' _ ↦ forall_congr' fun u ↦ ?_
    by_cases hzy : z = y
    · subst hzy
      have hx_not_free : x ∉ α.freeVars := fun hx ↦ hxy ⟨rfl, hx⟩
      rw [← ih k' (Function.update e z u)]
      apply forces_congr_assign S
      intro v hv
      by_cases hvz : v = z
      · subst hvz
        by_cases hvx : v = x <;> simp [hvx]
      · have hvx : v ≠ x := fun h ↦ hx_not_free (h ▸ hv)
        simp [hvz, hvx]
    · have hcomm : Function.update (Function.update e x (e y)) z u =
          Function.update (Function.update e z u) x (Function.update e z u y) := by
        funext v
        by_cases hvz : v = z
        · subst hvz; simp [hz]
        · by_cases hvx : v = x
          · subst hvx
            simp [hvz, Ne.symm hzy]
          · simp [hvz, hvx]
      rw [hcomm]
      exact ih k' (Function.update e z u)
  | case10 =>
    simp only [Formula.subst, ↓reduceIte, forces_ex, update]
    refine exists_congr fun u ↦ ?_
    simp [Function.update_idem]
  | case11 z α hz hxy _ ih =>
    rw [Formula.subst, ite_eq_right hz, ite_eq_left hxy]
    simp only [forces_ex, update]
    set w := freshVar ({x, y} ∪ α.allVars)
    have hw : w ∉ ({x, y} ∪ α.allVars) := freshVar_notMem _
    have hwα : w ∉ α.allVars := fun h ↦ hw (by simp [h])
    refine exists_congr fun u ↦ ?_
    rw [← ih k (Function.update e w u)]
    have hinj : Set.InjOn (varVariant id z w) ↑α.allVars := by
      intro a ha b hb hab
      by_cases haz : a = z <;> by_cases hbz : b = z
      · exact haz.trans hbz.symm
      · subst haz
        rw [varVariant_self, varVariant_of_ne _ _ hbz, id_eq] at hab
        exact absurd hab (fun h ↦ hwα (h ▸ Finset.mem_coe.mp hb))
      · subst hbz
        rw [varVariant_of_ne _ _ haz, varVariant_self, id_eq] at hab
        exact absurd hab.symm (fun h ↦ hwα (h ▸ Finset.mem_coe.mp ha))
      · simpa [varVariant_of_ne _ _ haz, varVariant_of_ne _ _ hbz] using hab
    refine Iff.trans ?_ (forces_mapVars_of_injOn S (Function.update (Function.update e w u) x
      ((Function.update e w u) y)) (varVariant id z _) hinj k).symm
    apply forces_congr_assign S
    intro v hv
    have hvy : y ≠ w := fun h ↦ hw (by simp [h])
    have hxw : w ≠ x := fun h ↦ hw (by simp [h])
    simp only [Function.update_of_ne hvy]
    by_cases hvz : v = z
    · subst hvz
      simp [hxw]
    · by_cases hvx : v = x
      · subst hvx
        simp [hvz]
      · have hvw : v ≠ w := fun h ↦ hwα (h ▸ Formula.freeVars_subset_allVars _ hv)
        simp [hvz, hvx, hvw]
  | case12 z α hz hxy ih =>
    rw [Formula.subst, ite_eq_right hz, ite_eq_right hxy]
    simp only [forces_ex, update]
    refine exists_congr fun u ↦ ?_
    by_cases hzy : z = y
    · subst hzy
      have hx_not_free : x ∉ α.freeVars := fun hx ↦ hxy ⟨rfl, hx⟩
      rw [← ih k (Function.update e z u)]
      apply forces_congr_assign S
      intro v hv
      by_cases hvz : v = z
      · subst hvz
        by_cases hvx : v = x <;> simp [hvx]
      · have hvx : v ≠ x := fun h ↦ hx_not_free (h ▸ hv)
        simp [hvz, hvx]
    · have hcomm : Function.update (Function.update e x (e y)) z u =
          Function.update (Function.update e z u) x (Function.update e z u y) := by
        funext v
        by_cases hvz : v = z
        · subst hvz; simp [hz]
        · by_cases hvx : v = x
          · subst hvx
            simp [hvz, Ne.symm hzy]
          · simp [hvz, hvx]
      rw [hcomm]
      exact ih k (Function.update e z u)

end TwoNodeKripkeModel

/-- Two-node Kripke semantic consequence `Γ ⊩ α`: at every node `k ∈ {1, 1/2}` of every
two-node Kripke model `K`, if `k ⊩ γ` for all `γ ∈ Γ`, then `k ⊩ α`
(Section 3.2, Definition at line 719 & line 724). -/
@[expose]
def KripkeConsequence {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (Γ : Set (Formula Rel Var)) (α : Formula Rel Var) : Prop :=
  ∀ (M : TwoNodeKripkeModel.{u, v, max u v} Rel Var) (k : TwoNode),
    (∀ γ ∈ Γ, M.forces k γ) → M.forces k α

/-- Two-node Kripke validity `⊩ α` (Section 3.2, Definition at line 721). -/
@[expose]
def KripkeValid {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (α : Formula Rel Var) : Prop :=
  ∀ (M : TwoNodeKripkeModel.{u, v, max u v} Rel Var) (k : TwoNode), M.forces k α

/-! ### Rough-set semantics on Pawlak approximation spaces `(U, θ)` (Section 4) -/

/-- Lower approximation of `X ⊆ U` with respect to an equivalence relation `s : Setoid U`. -/
abbrev setoidLowerApprox {U : Type w} (s : Setoid U) (X : Set U) : Set U :=
  PaperLib.Setoid.lowerApprox s X

/-- Upper approximation of `X ⊆ U` with respect to an equivalence relation `s : Setoid U`. -/
abbrev setoidUpperApprox {U : Type w} (s : Setoid U) (X : Set U) : Set U :=
  PaperLib.Setoid.upperApprox s X

theorem setoidLowerApprox_subset_setoidUpperApprox {U : Type w} (s : Setoid U) (X : Set U) :
    setoidLowerApprox s X ⊆ setoidUpperApprox s X :=
  PaperLib.Setoid.lowerApprox_subset_upperApprox s X

/-- `n`-th power equivalence relation `θ^n` on `Fin n → U` (Section 4, line 754). -/
abbrev powSetoid {U : Type w} (s : Setoid U) (n : ℕ) :
    Setoid (Fin n → U) :=
  PaperLib.Setoid.powSetoid s n

/-- A rough $L$-structure `(U, θ, σ)` consisting of a Pawlak approximation space `(U, θ)` and an
interpretation `σ(R) = R^σ ⊆ U^n` of each `n`-ary predicate symbol
(Section 4, Definition at line 766). -/
structure RoughStructure (Rel : ℕ+ → Type u) : Type (max u (w + 1)) where
  /-- Non-empty universe `U`. -/
  U : Type w
  /-- Witness that `U` is non-empty. -/
  [nonemptyU : Nonempty U]
  /-- Indiscernibility equivalence relation `θ` on `U`. -/
  setoid : Setoid U
  /-- Interpretation `R^σ ⊆ U^n` of each `n`-ary predicate letter. -/
  interp : ∀ (n : ℕ+), Rel n → Set (Fin n → U)

instance RoughStructure.instNonemptyU {Rel : ℕ+ → Type u}
    (S : RoughStructure.{u, w} Rel) : Nonempty S.U :=
  S.nonemptyU

/-- A rough interpretation `I = (U, θ, σ, f)` of a first-order language `L`
(Section 4, Definition at line 770). -/
structure RoughInterpretation (Rel : ℕ+ → Type u) (Var : Type v) : Type (max u v (w + 1))
    extends RoughStructure.{u, w} Rel where
  /-- Variable assignment `f : Var → U`. -/
  assign : Var → U

namespace RoughInterpretation

/-- $x$-variant rough interpretation `I^{a/x}` updating `f` at `x` to `a ∈ U`
(Section 4, line 774). -/
@[expose]
def update {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (I : RoughInterpretation.{u, v, w} Rel Var) (x : Var) (a : I.U) :
    RoughInterpretation.{u, v, w} Rel Var where
  toRoughStructure := I.toRoughStructure
  assign := Function.update I.assign x a

@[simp]
theorem update_toStructure {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (I : RoughInterpretation.{u, v, w} Rel Var) (x : Var) (a : I.U) :
    (I.update x a).toRoughStructure = I.toRoughStructure := rfl

@[simp]
theorem update_assign_self {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (I : RoughInterpretation.{u, v, w} Rel Var) (x : Var) (a : I.U) :
    (I.update x a).assign x = a := by
  simp [update]

@[simp]
theorem update_assign_of_ne {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (I : RoughInterpretation.{u, v, w} Rel Var) {x y : Var} (hyx : y ≠ x) (a : I.U) :
    (I.update x a).assign y = I.assign y := by
  simp [update, hyx]

/-- The **3**-valuation `v_I : 𝔉_L → 3` associated to a rough interpretation `I = (U, θ, σ, f)`
(Section 4, Definition at lines 780–807). -/
@[expose]
noncomputable def roughVal {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (I : RoughInterpretation.{u, v, w} Rel Var) : Formula Rel Var → ThreeVal
  | .bot => .zero
  | .rel n r args => by
      classical
      let tuple : Fin n → I.U := fun i ↦ I.assign (args i)
      let θn := powSetoid I.setoid n
      exact if tuple ∈ setoidLowerApprox θn (I.interp n r) then .one
        else if tuple ∈ setoidUpperApprox θn (I.interp n r) then .half
        else .zero
  | .and α β => I.roughVal α ⊓ I.roughVal β
  | .or α β => I.roughVal α ⊔ I.roughVal β
  | .neg α => (I.roughVal α).neg
  | .dualNeg α => (I.roughVal α).dualNeg
  | .all x α => ThreeVal.iInfVal fun a : I.U ↦ (I.update x a).roughVal α
  | .ex x α => ThreeVal.iSupVal fun a : I.U ↦ (I.update x a).roughVal α

@[simp] theorem roughVal_bot {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (I : RoughInterpretation.{u, v, w} Rel Var) :
    I.roughVal .bot = .zero := rfl

@[simp] theorem roughVal_and {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (I : RoughInterpretation.{u, v, w} Rel Var) (α β : Formula Rel Var) :
    I.roughVal (.and α β) = I.roughVal α ⊓ I.roughVal β := rfl

@[simp] theorem roughVal_or {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (I : RoughInterpretation.{u, v, w} Rel Var) (α β : Formula Rel Var) :
    I.roughVal (.or α β) = I.roughVal α ⊔ I.roughVal β := rfl

@[simp] theorem roughVal_neg {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (I : RoughInterpretation.{u, v, w} Rel Var) (α : Formula Rel Var) :
    I.roughVal (.neg α) = (I.roughVal α).neg := rfl

@[simp] theorem roughVal_dualNeg {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (I : RoughInterpretation.{u, v, w} Rel Var) (α : Formula Rel Var) :
    I.roughVal (.dualNeg α) = (I.roughVal α).dualNeg := rfl

@[simp] theorem roughVal_all {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (I : RoughInterpretation.{u, v, w} Rel Var) (x : Var) (α : Formula Rel Var) :
    I.roughVal (.all x α) = ThreeVal.iInfVal fun a : I.U ↦ (I.update x a).roughVal α := rfl

@[simp] theorem roughVal_ex {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (I : RoughInterpretation.{u, v, w} Rel Var) (x : Var) (α : Formula Rel Var) :
    I.roughVal (.ex x α) = ThreeVal.iSupVal fun a : I.U ↦ (I.update x a).roughVal α := rfl

/-- Atomic characterization of `v_I(R(x₁, …, xₙ)) = 1` via lower approximation. -/
theorem roughVal_rel_eq_one_iff {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (I : RoughInterpretation.{u, v, w} Rel Var) (n : ℕ+) (r : Rel n) (args : Fin n → Var) :
    I.roughVal (.rel n r args) = .one ↔
      (fun i ↦ I.assign (args i)) ∈ setoidLowerApprox (powSetoid I.setoid n) (I.interp n r) := by
  classical
  simp only [roughVal]
  split_ifs with h1 h2 <;> simp_all

/-- Atomic characterization of `1/2 ≤ v_I(R(x₁, …, xₙ))` via upper approximation. -/
theorem half_le_roughVal_rel_iff {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (I : RoughInterpretation.{u, v, w} Rel Var) (n : ℕ+) (r : Rel n) (args : Fin n → Var) :
    ThreeVal.half ≤ I.roughVal (.rel n r args) ↔
      (fun i ↦ I.assign (args i)) ∈ setoidUpperApprox (powSetoid I.setoid n) (I.interp n r) := by
  classical
  simp only [roughVal]
  split_ifs with h1 h2
  · exact ⟨fun _ ↦ setoidLowerApprox_subset_setoidUpperApprox _ _ h1,
      fun _ ↦ ThreeVal.half_lt_one.le⟩
  · exact ⟨fun _ ↦ h2, fun _ ↦ le_rfl⟩
  · simp [h2]

/-- Remark 3(i) (`Section 4`, line 813): under the translation `□ := ¬D`, `v_I(□R(x₁, …, xₙ)) = 1`
iff `(f(x₁), …, f(xₙ)) ∈ lowerApprox(R^σ)` ("surely belongs"). -/
theorem remark3_box_atom {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (I : RoughInterpretation.{u, v, w} Rel Var) (n : ℕ+) (r : Rel n) (args : Fin n → Var) :
    I.roughVal (.neg (.dualNeg (.rel n r args))) = .one ↔
      (fun i ↦ I.assign (args i)) ∈ setoidLowerApprox (powSetoid I.setoid n) (I.interp n r) := by
  rw [← roughVal_rel_eq_one_iff]
  simp only [roughVal_neg, roughVal_dualNeg]
  cases h : I.roughVal (.rel n r args) <;> simp

/-- Remark 3(ii) (`Section 4`, line 815): `v_I(¬¬R(x₁, …, xₙ)) = 1` iff
`(f(x₁), …, f(xₙ)) ∈ upperApprox(R^σ)` ("possibly belongs"). -/
theorem remark3_dneg_atom {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (I : RoughInterpretation.{u, v, w} Rel Var) (n : ℕ+) (r : Rel n) (args : Fin n → Var) :
    I.roughVal (.neg (.neg (.rel n r args))) = .one ↔
      (fun i ↦ I.assign (args i)) ∈ setoidUpperApprox (powSetoid I.setoid n) (I.interp n r) := by
  rw [← half_le_roughVal_rel_iff]
  simp only [roughVal_neg]
  cases h : I.roughVal (.rel n r args) <;> simp

/-- Remark 3 (`Section 4`, line 811): `v_I(¬Dα)` only takes values `0` or `1`. -/
theorem remark3_box_twoValued {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (I : RoughInterpretation.{u, v, w} Rel Var) (α : Formula Rel Var) :
    I.roughVal (.neg (.dualNeg α)) = .zero ∨ I.roughVal (.neg (.dualNeg α)) = .one := by
  simp only [roughVal_neg, roughVal_dualNeg]
  cases I.roughVal α <;> simp

/-- Remark 3 (`Section 4`, line 811): `v_I(¬¬α)` only takes values `0` or `1`. -/
theorem remark3_dneg_twoValued {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (I : RoughInterpretation.{u, v, w} Rel Var) (α : Formula Rel Var) :
    I.roughVal (.neg (.neg α)) = .zero ∨ I.roughVal (.neg (.neg α)) = .one := by
  simp only [roughVal_neg]
  cases I.roughVal α <;> simp

end RoughInterpretation

/-- Rough-set semantic consequence `Γ ⊨ α`: for every rough interpretation `I`,
`min {v_I(γ) : γ ∈ Γ} ≤ v_I(α)` in **3** (Section 4, Definition at line 823). -/
@[expose]
def RoughConsequence {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (Γ : Set (Formula Rel Var)) (α : Formula Rel Var) : Prop :=
  ∀ I : RoughInterpretation.{u, v, max u v} Rel Var,
    ThreeVal.sInf (I.roughVal '' Γ) ≤ I.roughVal α

/-- Characterization of `RoughConsequence Γ α` in terms of preservation of truth values `= 1`
and `≥ 1/2` in **3**. -/
theorem roughConsequence_iff {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    {Γ : Set (Formula Rel Var)} {α : Formula Rel Var} :
    RoughConsequence Γ α ↔
      ∀ I : RoughInterpretation.{u, v, max u v} Rel Var,
        ((∀ γ ∈ Γ, I.roughVal γ = .one) → I.roughVal α = .one) ∧
        ((∀ γ ∈ Γ, ThreeVal.half ≤ I.roughVal γ) → ThreeVal.half ≤ I.roughVal α) := by
  constructor
  · intro h I
    have hI := h I
    refine ⟨fun h1 ↦ ?_, fun hhalf ↦ ?_⟩
    · have hs : ThreeVal.sInf (I.roughVal '' Γ) = .one := by
        rw [ThreeVal.sInf_eq_one_iff]
        rintro _ ⟨γ, hγ, rfl⟩
        exact h1 γ hγ
      rw [hs] at hI
      exact le_antisymm (ThreeVal.le_one _) hI
    · have hs : ThreeVal.half ≤ ThreeVal.sInf (I.roughVal '' Γ) := by
        rw [ThreeVal.half_le_sInf_iff]
        rintro _ ⟨γ, hγ, rfl⟩
        exact hhalf γ hγ
      exact hs.trans hI
  · intro h I
    rcases h I with ⟨h1, hhalf⟩
    rcases ThreeVal.eq_zero_or_half_or_one (ThreeVal.sInf (I.roughVal '' Γ)) with h0 | hm | ht
    · rw [h0]; exact ThreeVal.zero_le _
    · rw [hm]
      apply hhalf
      intro γ hγ
      have hle : ThreeVal.half ≤ ThreeVal.sInf (I.roughVal '' Γ) := hm ▸ le_rfl
      exact (ThreeVal.half_le_sInf_iff.mp hle) (I.roughVal γ) ⟨γ, hγ, rfl⟩
    · rw [ht]
      have hall : ∀ γ ∈ Γ, I.roughVal γ = .one := fun γ hγ ↦
        (ThreeVal.sInf_eq_one_iff.mp ht) (I.roughVal γ) ⟨γ, hγ, rfl⟩
      rw [h1 hall]

end Papers.arxiv_2505_09302
