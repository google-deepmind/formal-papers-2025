module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Norihiro Kamide, "Unified Gentzen Approach
   to Connexive Logics over Wansing's C", arXiv:2501.00498, https://arxiv.org/abs/2501.00498,
   DOI: https://doi.org/10.4204/EPTCS.415.19. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Union

/-!
# Syntax, Embedding Translation, and Gentzen Sequent Calculi for Connexive Logics

Propositional languages $\mathcal{L}_{\mathrm{MC}}$ (`Formula`) with connexive negation $\sim$
and positive intuitionistic language $\mathcal{L}_{\mathrm{Int}+}$ (`PosFormula`), the
Gurevich–Vorob'ev–Rautenberg translation `fTrans : Formula α → PosFormula (α ⊕ α)`, and the
Gentzen-style single-succedent set-context sequent calculi $\mathrm{LJ}^+$, $\mathrm{LJ}^+ +
(\mathrm{Peirce})$, $\mathrm{sC}$, $\mathrm{sC3}$, $\mathrm{sMC}$, $\mathrm{sCN}$,
$\mathrm{sMC}^*$, and $\mathrm{sCN}^*$, together with initial sequents and admissibility of
weakening (`weaken`).

## Main declarations

- `Papers.arxiv_2501_00498.PosFormula`, `Papers.arxiv_2501_00498.Formula`: positive and
  connexive propositional formulas over an arbitrary propositional variable type `α : Type u`.
- `Papers.arxiv_2501_00498.Formula.fTrans`, `Papers.arxiv_2501_00498.Formula.fTrans_surjective`:
  translation from connexive formulas into doubled-variable positive formulas.
- `Papers.arxiv_2501_00498.PosSeqSystem`, `Papers.arxiv_2501_00498.PosSeqDeriv`,
  `Papers.arxiv_2501_00498.PosSeqProves`, `Papers.arxiv_2501_00498.PosSeqCutFreeProves`:
  positive intuitionistic sequent calculi $\mathrm{LJ}^+$ and $\mathrm{LJ}^+ + (\mathrm{Peirce})$.
- `Papers.arxiv_2501_00498.SeqSystem`, `Papers.arxiv_2501_00498.SeqDeriv`,
  `Papers.arxiv_2501_00498.SeqProves`, `Papers.arxiv_2501_00498.SeqCutFreeProves`:
  connexive sequent calculi $\mathrm{sC}$, $\mathrm{sC3}$, $\mathrm{sMC}$, $\mathrm{sCN}$,
  $\mathrm{sMC}^*$, and $\mathrm{sCN}^*$.
- `Papers.arxiv_2501_00498.PosSeqDeriv.initFormula`,
  `Papers.arxiv_2501_00498.PosSeqDeriv.weaken`,
  `Papers.arxiv_2501_00498.SeqDeriv.initFormula`, `Papers.arxiv_2501_00498.SeqDeriv.weaken`:
  generalized initial sequents and cut-free admissibility of weakening across all calculi.

## Source correspondence

- `connexive-logics-EPTCS.tex` (`arXiv:2501.00498`, Section 2 `c3-sequent-calculi-section`):
  `sC-family-definition` ($\mathrm{LJ}^+$, $\mathrm{sC}$, $\mathrm{sC3}$, $\mathrm{sMC}$,
  $\mathrm{sCN}$), `cut-eli-C-systems` (language $\mathcal{L}_{\mathrm{MC}}$ and translation $f$),
  `initial-sequent-prop` and `we-prop`, `sMC-star-sCN-star-def` ($\mathrm{sMC}^*$,
  $\mathrm{sCN}^*$), Proposition 2.10, and `we-prop-2`.

## Formalization Notes

None for the definitions and propositions in this module.
-/

public section

namespace Papers.arxiv_2501_00498

universe u

/-! ### Propositional Languages and the Embedding Translation -/

/-- Positive intuitionistic propositional formulas over a variable type `α`, built from atomic
variables and the connectives `∧`, `∨`, and `→`. -/
inductive PosFormula (α : Type u) : Type u
  /-- Atomic propositional variable `p`. -/
  | var (p : α) : PosFormula α
  /-- Positive conjunction `φ ∧ ψ`. -/
  | and (φ ψ : PosFormula α) : PosFormula α
  /-- Positive disjunction `φ ∨ ψ`. -/
  | or (φ ψ : PosFormula α) : PosFormula α
  /-- Positive implication `φ → ψ`. -/
  | imp (φ ψ : PosFormula α) : PosFormula α
  deriving DecidableEq

/-- Connexive propositional formulas over a variable type `α`, built from atomic variables and the
connectives `∧`, `∨`, `→`, and connexive negation `∼`. -/
inductive Formula (α : Type u) : Type u
  /-- Atomic propositional variable `p`. -/
  | var (p : α) : Formula α
  /-- Conjunction `α ∧ β`. -/
  | and (φ ψ : Formula α) : Formula α
  /-- Disjunction `α ∨ β`. -/
  | or (φ ψ : Formula α) : Formula α
  /-- Implication `α → β`. -/
  | imp (φ ψ : Formula α) : Formula α
  /-- Connexive negation `∼α`. -/
  | cneg (φ : Formula α) : Formula α
  deriving DecidableEq

namespace PosFormula

variable {α : Type u}

/-- Default inhabitant for positive formulas over an inhabited variable type. -/
instance instInhabited [Inhabited α] : Inhabited (PosFormula α) := ⟨.var default⟩

/-- Structural connective complexity of a positive formula `φ`. -/
@[expose] def size : PosFormula α → ℕ
  | var _ => 1
  | and φ ψ | or φ ψ | imp φ ψ => φ.size + ψ.size + 1

@[simp, grind =] lemma size_var (p : α) : (var p).size = 1 := rfl
@[simp, grind =] lemma size_and (φ ψ : PosFormula α) :
    (φ.and ψ).size = φ.size + ψ.size + 1 := rfl
@[simp, grind =] lemma size_or (φ ψ : PosFormula α) :
    (φ.or ψ).size = φ.size + ψ.size + 1 := rfl
@[simp, grind =] lemma size_imp (φ ψ : PosFormula α) :
    (φ.imp ψ).size = φ.size + ψ.size + 1 := rfl

/-- Every positive formula has strictly positive structural size. -/
theorem size_pos (φ : PosFormula α) : 0 < φ.size := by
  cases φ <;> simp

/-- Set of propositional variables occurring in a positive formula `φ`. -/
@[expose] def vars [DecidableEq α] : PosFormula α → Finset α
  | var p => {p}
  | and φ ψ | or φ ψ | imp φ ψ => φ.vars ∪ ψ.vars

@[simp, grind =] lemma vars_var [DecidableEq α] (p : α) : (var p).vars = {p} := rfl
@[simp, grind =] lemma vars_and [DecidableEq α] (φ ψ : PosFormula α) :
    (φ.and ψ).vars = φ.vars ∪ ψ.vars := rfl
@[simp, grind =] lemma vars_or [DecidableEq α] (φ ψ : PosFormula α) :
    (φ.or ψ).vars = φ.vars ∪ ψ.vars := rfl
@[simp, grind =] lemma vars_imp [DecidableEq α] (φ ψ : PosFormula α) :
    (φ.imp ψ).vars = φ.vars ∪ ψ.vars := rfl

/-- Every positive formula contains at least one propositional variable. -/
theorem vars_nonempty [DecidableEq α] (φ : PosFormula α) : φ.vars.Nonempty := by
  induction φ with
  | var p => exact ⟨p, Finset.mem_singleton_self p⟩
  | and _ _ ih _ | or _ _ ih _ | imp _ _ ih _ =>
    rcases ih with ⟨p, hp⟩; exact ⟨p, Finset.mem_union_left _ hp⟩

/-- Inclusion of `PosFormula α` into connexive `Formula α`. -/
@[expose] def toFormula : PosFormula α → Formula α
  | var p => .var p
  | and φ ψ => .and φ.toFormula ψ.toFormula
  | or φ ψ => .or φ.toFormula ψ.toFormula
  | imp φ ψ => .imp φ.toFormula ψ.toFormula

@[simp, grind =] lemma toFormula_var (p : α) : (var p).toFormula = Formula.var p := rfl
@[simp, grind =] lemma toFormula_and (φ ψ : PosFormula α) :
    (φ.and ψ).toFormula = φ.toFormula.and ψ.toFormula := rfl
@[simp, grind =] lemma toFormula_or (φ ψ : PosFormula α) :
    (φ.or ψ).toFormula = φ.toFormula.or ψ.toFormula := rfl
@[simp, grind =] lemma toFormula_imp (φ ψ : PosFormula α) :
    (φ.imp ψ).toFormula = φ.toFormula.imp ψ.toFormula := rfl

/-- Classical Boolean evaluation of a positive formula under `v : α → Bool`. -/
@[expose] def evalBool (v : α → Bool) : PosFormula α → Bool
  | var p => v p
  | and φ ψ => φ.evalBool v && ψ.evalBool v
  | or φ ψ => φ.evalBool v || ψ.evalBool v
  | imp φ ψ => (!(φ.evalBool v)) || ψ.evalBool v

@[simp, grind =] lemma evalBool_var (v : α → Bool) (p : α) : (var p).evalBool v = v p := rfl
@[simp, grind =] lemma evalBool_and (v : α → Bool) (φ ψ : PosFormula α) :
    (φ.and ψ).evalBool v = (φ.evalBool v && ψ.evalBool v) := rfl
@[simp, grind =] lemma evalBool_or (v : α → Bool) (φ ψ : PosFormula α) :
    (φ.or ψ).evalBool v = (φ.evalBool v || ψ.evalBool v) := rfl
@[simp, grind =] lemma evalBool_imp (v : α → Bool) (φ ψ : PosFormula α) :
    (φ.imp ψ).evalBool v = (!(φ.evalBool v) || ψ.evalBool v) := rfl

end PosFormula

namespace Formula

variable {α : Type u}

/-- Default inhabitant for connexive formulas over an inhabited variable type. -/
instance instInhabited [Inhabited α] : Inhabited (Formula α) := ⟨.var default⟩

/-- Structural connective complexity of a connexive formula `φ`. -/
@[expose] def size : Formula α → ℕ
  | var _ => 1
  | and φ ψ | or φ ψ | imp φ ψ => φ.size + ψ.size + 1
  | cneg φ => φ.size + 1

@[simp, grind =] lemma size_var (p : α) : (var p).size = 1 := rfl
@[simp, grind =] lemma size_and (φ ψ : Formula α) : (φ.and ψ).size = φ.size + ψ.size + 1 := rfl
@[simp, grind =] lemma size_or (φ ψ : Formula α) : (φ.or ψ).size = φ.size + ψ.size + 1 := rfl
@[simp, grind =] lemma size_imp (φ ψ : Formula α) : (φ.imp ψ).size = φ.size + ψ.size + 1 := rfl
@[simp, grind =] lemma size_cneg (φ : Formula α) : φ.cneg.size = φ.size + 1 := rfl

/-- Every connexive formula has strictly positive structural size. -/
theorem size_pos (φ : Formula α) : 0 < φ.size := by
  cases φ <;> simp

/-- Set of propositional variables occurring in a connexive formula `φ`. -/
@[expose] def vars [DecidableEq α] : Formula α → Finset α
  | var p => {p}
  | and φ ψ | or φ ψ | imp φ ψ => φ.vars ∪ ψ.vars
  | cneg φ => φ.vars

@[simp, grind =] lemma vars_var [DecidableEq α] (p : α) : (var p).vars = {p} := rfl
@[simp, grind =] lemma vars_and [DecidableEq α] (φ ψ : Formula α) :
    (φ.and ψ).vars = φ.vars ∪ ψ.vars := rfl
@[simp, grind =] lemma vars_or [DecidableEq α] (φ ψ : Formula α) :
    (φ.or ψ).vars = φ.vars ∪ ψ.vars := rfl
@[simp, grind =] lemma vars_imp [DecidableEq α] (φ ψ : Formula α) :
    (φ.imp ψ).vars = φ.vars ∪ ψ.vars := rfl
@[simp, grind =] lemma vars_cneg [DecidableEq α] (φ : Formula α) : φ.cneg.vars = φ.vars := rfl

/-- Mutual auxiliary translation `f` on `Formula α` paired with its negated translation `f (~φ)`.
Here `Sum.inl p` represents the unnegated atom `p` and `Sum.inr p` represents its fresh companion
atom `p'`. -/
@[expose] def fPair : Formula α → PosFormula (α ⊕ α) × PosFormula (α ⊕ α)
  | var p => (.var (.inl p), .var (.inr p))
  | and φ ψ =>
      let pφ := φ.fPair
      let pψ := ψ.fPair
      (.and pφ.1 pψ.1, .or pφ.2 pψ.2)
  | or φ ψ =>
      let pφ := φ.fPair
      let pψ := ψ.fPair
      (.or pφ.1 pψ.1, .and pφ.2 pψ.2)
  | imp φ ψ =>
      let pφ := φ.fPair
      let pψ := ψ.fPair
      (.imp pφ.1 pψ.1, .imp pφ.1 pψ.2)
  | cneg φ =>
      let pφ := φ.fPair
      (pφ.2, pφ.1)

/-- Gurevich–Vorob'ev–Rautenberg translation `f : Formula α → PosFormula (α ⊕ α)` mapping
connexive formulas over `α` to positive intuitionistic formulas over `α ⊕ α`, where `Sum.inl p`
encodes `p` and `Sum.inr p` encodes `p'`. -/
@[expose] def fTrans (φ : Formula α) : PosFormula (α ⊕ α) := φ.fPair.1

/-- Definitional unfolding of `Formula.fTrans`. -/
lemma fTrans_def (φ : Formula α) : φ.fTrans = φ.fPair.1 := rfl

@[simp, grind =] theorem fTrans_var (p : α) :
    (var p).fTrans = PosFormula.var (.inl p) := rfl
@[simp, grind =] theorem fTrans_cneg_var (p : α) :
    (cneg (var p)).fTrans = PosFormula.var (.inr p) := rfl
@[simp, grind =] theorem fTrans_and (φ ψ : Formula α) :
    (φ.and ψ).fTrans = φ.fTrans.and ψ.fTrans := rfl
@[simp, grind =] theorem fTrans_or (φ ψ : Formula α) :
    (φ.or ψ).fTrans = φ.fTrans.or ψ.fTrans := rfl
@[simp, grind =] theorem fTrans_imp (φ ψ : Formula α) :
    (φ.imp ψ).fTrans = φ.fTrans.imp ψ.fTrans := rfl
@[simp, grind =] theorem fTrans_cneg_cneg (φ : Formula α) :
    φ.cneg.cneg.fTrans = φ.fTrans := rfl
@[simp, grind =] theorem fTrans_cneg_and (φ ψ : Formula α) :
    (φ.and ψ).cneg.fTrans = φ.cneg.fTrans.or ψ.cneg.fTrans := rfl
@[simp, grind =] theorem fTrans_cneg_or (φ ψ : Formula α) :
    (φ.or ψ).cneg.fTrans = φ.cneg.fTrans.and ψ.cneg.fTrans := rfl
@[simp, grind =] theorem fTrans_cneg_imp (φ ψ : Formula α) :
    (φ.imp ψ).cneg.fTrans = φ.fTrans.imp ψ.cneg.fTrans := rfl

/-- Note `φ.fPair.2 = φ.cneg.fTrans`. -/
@[simp, grind =] theorem fPair_snd (φ : Formula α) : φ.fPair.2 = φ.cneg.fTrans := rfl

/-- Canonical right inverse embedding `PosFormula (α ⊕ α)` back into `Formula α` as negation-normal
connexive formulas (`Sum.inl p ↦ var p`, `Sum.inr p ↦ cneg (var p)`). -/
def ofPosDoubled : PosFormula (α ⊕ α) → Formula α
  | .var (.inl p) => .var p
  | .var (.inr p) => .cneg (.var p)
  | .and φ ψ => .and (ofPosDoubled φ) (ofPosDoubled ψ)
  | .or φ ψ => .or (ofPosDoubled φ) (ofPosDoubled ψ)
  | .imp φ ψ => .imp (ofPosDoubled φ) (ofPosDoubled ψ)

/-- `Formula.ofPosDoubled` is a right inverse to `Formula.fTrans`. -/
@[simp] theorem fTrans_ofPosDoubled (χ : PosFormula (α ⊕ α)) :
    (ofPosDoubled χ).fTrans = χ := by
  induction χ with
  | var s => cases s <;> rfl
  | and φ ψ ih₁ ih₂ => simp [ofPosDoubled, ih₁, ih₂]
  | or φ ψ ih₁ ih₂ => simp [ofPosDoubled, ih₁, ih₂]
  | imp φ ψ ih₁ ih₂ => simp [ofPosDoubled, ih₁, ih₂]

/-- Every positive formula over `α ⊕ α` lies in the image of `Formula.fTrans`. -/
theorem fTrans_surjective : Function.Surjective (fTrans (α := α)) :=
  fun χ ↦ ⟨ofPosDoubled χ, fTrans_ofPosDoubled χ⟩

/-- `fTrans` preserves the positive fragment `PosFormula α` via `Sum.inl`. -/
def liftPosSumInl : PosFormula α → PosFormula (α ⊕ α)
  | .var p => .var (.inl p)
  | .and φ ψ => .and (liftPosSumInl φ) (liftPosSumInl ψ)
  | .or φ ψ => .or (liftPosSumInl φ) (liftPosSumInl ψ)
  | .imp φ ψ => .imp (liftPosSumInl φ) (liftPosSumInl ψ)

@[simp] theorem fTrans_toFormula (φ : PosFormula α) :
    φ.toFormula.fTrans = liftPosSumInl φ := by
  induction φ with
  | var p => rfl
  | and _ _ ih₁ ih₂ => simp [liftPosSumInl, ih₁, ih₂]
  | or _ _ ih₁ ih₂ => simp [liftPosSumInl, ih₁, ih₂]
  | imp _ _ ih₁ ih₂ => simp [liftPosSumInl, ih₁, ih₂]

end Formula

/-! ### Gentzen Sequent Calculi: Positive and Connexive Families -/

/-- Positive Gentzen-style single-succedent calculi: `LJ^+` and `LJ^+ + (Peirce)`. -/
inductive PosSeqSystem : Type
  /-- Positive intuitionistic sequent calculus $\mathrm{LJ}^+$. -/
  | ljPlus
  /-- Positive intuitionistic calculus augmented with the Peirce rule. -/
  | ljPlusPeirce
  deriving DecidableEq, Repr

namespace PosSeqSystem

/-- Whether the Peirce rule is enabled in `L : PosSeqSystem`. -/
@[expose] def hasPeirce : PosSeqSystem → Bool
  | ljPlus => false
  | ljPlusPeirce => true

@[simp] lemma hasPeirce_ljPlus : ljPlus.hasPeirce = false := rfl
@[simp] lemma hasPeirce_ljPlusPeirce : ljPlusPeirce.hasPeirce = true := rfl

end PosSeqSystem

/-- Gentzen derivations in `PosSeqSystem` over finite-set antecedents `Γ : Finset (PosFormula α)`.
The Boolean flag `hasCut` controls whether `(cut)` is permitted (`true`) or excluded (`false`). -/
inductive PosSeqDeriv {α : Type u} [DecidableEq α] (L : PosSeqSystem) (hasCut : Bool) :
    Finset (PosFormula α) → PosFormula α → Type u
  /-- Initial sequent `(init1)`: `p, Γ ⇒ p`. -/
  | init1 (p : α) (Γ : Finset (PosFormula α)) :
      PosSeqDeriv L hasCut (insert (.var p) Γ) (.var p)
  /-- Cut rule `(cut)`, available only when `hasCut = true`. -/
  | cut (hCut : hasCut = true) (φ : PosFormula α) {Γ Ξ : Finset (PosFormula α)}
      {γ : PosFormula α} :
      PosSeqDeriv L hasCut Γ φ → PosSeqDeriv L hasCut (insert φ Ξ) γ →
      PosSeqDeriv L hasCut (Γ ∪ Ξ) γ
  /-- Left implication rule `(→ left)`: from `Γ ⇒ φ` and `ψ, Δ ⇒ γ` infer `φ → ψ, Γ, Δ ⇒ γ`. -/
  | impL (φ ψ : PosFormula α) {Γ Δ : Finset (PosFormula α)} {γ : PosFormula α} :
      PosSeqDeriv L hasCut Γ φ → PosSeqDeriv L hasCut (insert ψ Δ) γ →
      PosSeqDeriv L hasCut (insert (.imp φ ψ) (Γ ∪ Δ)) γ
  /-- Right implication rule `(→ right)`: from `φ, Γ ⇒ ψ` infer `Γ ⇒ φ → ψ`. -/
  | impR (φ ψ : PosFormula α) {Γ : Finset (PosFormula α)} :
      PosSeqDeriv L hasCut (insert φ Γ) ψ → PosSeqDeriv L hasCut Γ (.imp φ ψ)
  /-- Left conjunction rule `(∧ left)`: from `φ, ψ, Γ ⇒ γ` infer `φ ∧ ψ, Γ ⇒ γ`. -/
  | andL (φ ψ : PosFormula α) {Γ : Finset (PosFormula α)} {γ : PosFormula α} :
      PosSeqDeriv L hasCut (insert φ (insert ψ Γ)) γ →
      PosSeqDeriv L hasCut (insert (.and φ ψ) Γ) γ
  /-- Right conjunction rule `(∧ right)`: from `Γ ⇒ φ` and `Γ ⇒ ψ` infer `Γ ⇒ φ ∧ ψ`. -/
  | andR (φ ψ : PosFormula α) {Γ : Finset (PosFormula α)} :
      PosSeqDeriv L hasCut Γ φ → PosSeqDeriv L hasCut Γ ψ →
      PosSeqDeriv L hasCut Γ (.and φ ψ)
  /-- Left disjunction rule `(∨ left)`: from `φ, Γ ⇒ γ` and `ψ, Γ ⇒ γ` infer `φ ∨ ψ, Γ ⇒ γ`. -/
  | orL (φ ψ : PosFormula α) {Γ : Finset (PosFormula α)} {γ : PosFormula α} :
      PosSeqDeriv L hasCut (insert φ Γ) γ → PosSeqDeriv L hasCut (insert ψ Γ) γ →
      PosSeqDeriv L hasCut (insert (.or φ ψ) Γ) γ
  /-- First right disjunction rule `(∨ right1)`: from `Γ ⇒ φ` infer `Γ ⇒ φ ∨ ψ`. -/
  | orR1 (φ ψ : PosFormula α) {Γ : Finset (PosFormula α)} :
      PosSeqDeriv L hasCut Γ φ → PosSeqDeriv L hasCut Γ (.or φ ψ)
  /-- Second right disjunction rule `(∨ right2)`: from `Γ ⇒ ψ` infer `Γ ⇒ φ ∨ ψ`. -/
  | orR2 (φ ψ : PosFormula α) {Γ : Finset (PosFormula α)} :
      PosSeqDeriv L hasCut Γ ψ → PosSeqDeriv L hasCut Γ (.or φ ψ)
  /-- Peirce rule `(Peirce)`: from `φ → ψ, Γ ⇒ φ` infer `Γ ⇒ φ`. -/
  | peirce (hP : L.hasPeirce = true) (φ ψ : PosFormula α) {Γ : Finset (PosFormula α)} :
      PosSeqDeriv L hasCut (insert (.imp φ ψ) Γ) φ → PosSeqDeriv L hasCut Γ φ

/-- Sequent provability `L ⊢ Γ ⇒ γ` in `PosSeqSystem`. -/
@[expose] def PosSeqProves {α : Type u} [DecidableEq α] (L : PosSeqSystem)
    (Γ : Finset (PosFormula α)) (γ : PosFormula α) : Prop :=
  Nonempty (PosSeqDeriv L true Γ γ)

/-- Cut-free sequent provability `L - (cut) ⊢ Γ ⇒ γ` in `PosSeqSystem`. -/
@[expose] def PosSeqCutFreeProves {α : Type u} [DecidableEq α] (L : PosSeqSystem)
    (Γ : Finset (PosFormula α)) (γ : PosFormula α) : Prop :=
  Nonempty (PosSeqDeriv L false Γ γ)

lemma posSeqProves_def {α : Type u} [DecidableEq α] (L : PosSeqSystem)
    (Γ : Finset (PosFormula α)) (γ : PosFormula α) :
    PosSeqProves L Γ γ = Nonempty (PosSeqDeriv L true Γ γ) := rfl

lemma posSeqCutFreeProves_def {α : Type u} [DecidableEq α] (L : PosSeqSystem)
    (Γ : Finset (PosFormula α)) (γ : PosFormula α) :
    PosSeqCutFreeProves L Γ γ = Nonempty (PosSeqDeriv L false Γ γ) := rfl

@[simp, grind =] theorem posSeqProves_iff {α : Type u} [DecidableEq α] (L : PosSeqSystem)
    (Γ : Finset (PosFormula α)) (γ : PosFormula α) :
    PosSeqProves L Γ γ ↔ Nonempty (PosSeqDeriv L true Γ γ) := Iff.rfl

@[simp, grind =] theorem posSeqCutFreeProves_iff {α : Type u} [DecidableEq α] (L : PosSeqSystem)
    (Γ : Finset (PosFormula α)) (γ : PosFormula α) :
    PosSeqCutFreeProves L Γ γ ↔ Nonempty (PosSeqDeriv L false Γ γ) := Iff.rfl

/-- Gentzen-style sequent calculi over Wansing's connexive logic `C`. -/
inductive SeqSystem : Type
  /-- Basic connexive sequent calculus $\mathrm{sC}$. -/
  | sC
  /-- Connexive calculus $\mathrm{sC3} = \mathrm{sC} + (\mathrm{ex\text{-}middle})$. -/
  | sC3
  /-- Material connexive calculus $\mathrm{sMC} = \mathrm{sC} + (\mathrm{Peirce})$. -/
  | sMC
  /-- Cantwell's connexive calculus $\mathrm{sCN} = \mathrm{sC3} + (\mathrm{Peirce})$. -/
  | sCN
  /-- Alternative material calculus
  $\mathrm{sMC}^* = \mathrm{sC} + (\mathrm{g\text{-}ex\text{-}middle})$. -/
  | sMCStar
  /-- Alternative Cantwell calculus
  $\mathrm{sCN}^* = \mathrm{sC3} + (\mathrm{g\text{-}ex\text{-}middle})$. -/
  | sCNStar
  deriving DecidableEq, Repr

namespace SeqSystem

/-- Whether the excluded middle rule `(ex-middle)` belongs to `L`. -/
@[expose] def hasExMiddle : SeqSystem → Bool
  | sC3 | sCN | sCNStar => true
  | sC | sMC | sMCStar => false

/-- Whether the Peirce rule `(Peirce)` belongs to `L`. -/
@[expose] def hasPeirce : SeqSystem → Bool
  | sMC | sCN => true
  | sC | sC3 | sMCStar | sCNStar => false

/-- Whether the generalized excluded middle rule `(g-ex-middle)` belongs to `L`. -/
@[expose] def hasGExMiddle : SeqSystem → Bool
  | sMCStar | sCNStar => true
  | sC | sC3 | sMC | sCN => false

@[simp] lemma hasExMiddle_sC : sC.hasExMiddle = false := rfl
@[simp] lemma hasExMiddle_sC3 : sC3.hasExMiddle = true := rfl
@[simp] lemma hasExMiddle_sMC : sMC.hasExMiddle = false := rfl
@[simp] lemma hasExMiddle_sCN : sCN.hasExMiddle = true := rfl
@[simp] lemma hasExMiddle_sMCStar : sMCStar.hasExMiddle = false := rfl
@[simp] lemma hasExMiddle_sCNStar : sCNStar.hasExMiddle = true := rfl
@[simp] lemma hasPeirce_sC : sC.hasPeirce = false := rfl
@[simp] lemma hasPeirce_sC3 : sC3.hasPeirce = false := rfl
@[simp] lemma hasPeirce_sMC : sMC.hasPeirce = true := rfl
@[simp] lemma hasPeirce_sCN : sCN.hasPeirce = true := rfl
@[simp] lemma hasPeirce_sMCStar : sMCStar.hasPeirce = false := rfl
@[simp] lemma hasPeirce_sCNStar : sCNStar.hasPeirce = false := rfl
@[simp] lemma hasGExMiddle_sC : sC.hasGExMiddle = false := rfl
@[simp] lemma hasGExMiddle_sC3 : sC3.hasGExMiddle = false := rfl
@[simp] lemma hasGExMiddle_sMC : sMC.hasGExMiddle = false := rfl
@[simp] lemma hasGExMiddle_sCN : sCN.hasGExMiddle = false := rfl
@[simp] lemma hasGExMiddle_sMCStar : sMCStar.hasGExMiddle = true := rfl
@[simp] lemma hasGExMiddle_sCNStar : sCNStar.hasGExMiddle = true := rfl

end SeqSystem

/-- Gentzen derivations in the connexive sequent calculus `L : SeqSystem` over finite-set
antecedents `Γ : Finset (Formula α)`. When `hasCut = false`, the `(cut)` rule is excluded. -/
inductive SeqDeriv {α : Type u} [DecidableEq α] (L : SeqSystem) (hasCut : Bool) :
    Finset (Formula α) → Formula α → Type u
  /-- Initial sequent `(init1)`: `p, Γ ⇒ p`. -/
  | init1 (p : α) (Γ : Finset (Formula α)) :
      SeqDeriv L hasCut (insert (.var p) Γ) (.var p)
  /-- Negated initial sequent `(init2)`: `∼p, Γ ⇒ ∼p`. -/
  | init2 (p : α) (Γ : Finset (Formula α)) :
      SeqDeriv L hasCut (insert (.cneg (.var p)) Γ) (.cneg (.var p))
  /-- Cut rule `(cut)`, available when `hasCut = true`. -/
  | cut (hCut : hasCut = true) (φ : Formula α) {Γ Ξ : Finset (Formula α)} {γ : Formula α} :
      SeqDeriv L hasCut Γ φ → SeqDeriv L hasCut (insert φ Ξ) γ → SeqDeriv L hasCut (Γ ∪ Ξ) γ
  /-- Left implication rule `(→ left)`. -/
  | impL (φ ψ : Formula α) {Γ Δ : Finset (Formula α)} {γ : Formula α} :
      SeqDeriv L hasCut Γ φ → SeqDeriv L hasCut (insert ψ Δ) γ →
      SeqDeriv L hasCut (insert (.imp φ ψ) (Γ ∪ Δ)) γ
  /-- Right implication rule `(→ right)`. -/
  | impR (φ ψ : Formula α) {Γ : Finset (Formula α)} :
      SeqDeriv L hasCut (insert φ Γ) ψ → SeqDeriv L hasCut Γ (.imp φ ψ)
  /-- Left conjunction rule `(∧ left)`. -/
  | andL (φ ψ : Formula α) {Γ : Finset (Formula α)} {γ : Formula α} :
      SeqDeriv L hasCut (insert φ (insert ψ Γ)) γ → SeqDeriv L hasCut (insert (.and φ ψ) Γ) γ
  /-- Right conjunction rule `(∧ right)`. -/
  | andR (φ ψ : Formula α) {Γ : Finset (Formula α)} :
      SeqDeriv L hasCut Γ φ → SeqDeriv L hasCut Γ ψ → SeqDeriv L hasCut Γ (.and φ ψ)
  /-- Left disjunction rule `(∨ left)`. -/
  | orL (φ ψ : Formula α) {Γ : Finset (Formula α)} {γ : Formula α} :
      SeqDeriv L hasCut (insert φ Γ) γ → SeqDeriv L hasCut (insert ψ Γ) γ →
      SeqDeriv L hasCut (insert (.or φ ψ) Γ) γ
  /-- First right disjunction rule `(∨ right1)`. -/
  | orR1 (φ ψ : Formula α) {Γ : Finset (Formula α)} :
      SeqDeriv L hasCut Γ φ → SeqDeriv L hasCut Γ (.or φ ψ)
  /-- Second right disjunction rule `(∨ right2)`. -/
  | orR2 (φ ψ : Formula α) {Γ : Finset (Formula α)} :
      SeqDeriv L hasCut Γ ψ → SeqDeriv L hasCut Γ (.or φ ψ)
  /-- Left double-negation rule `(∼∼ left)`. -/
  | cnegCnegL (φ : Formula α) {Γ : Finset (Formula α)} {γ : Formula α} :
      SeqDeriv L hasCut (insert φ Γ) γ → SeqDeriv L hasCut (insert (.cneg (.cneg φ)) Γ) γ
  /-- Right double-negation rule `(∼∼ right)`. -/
  | cnegCnegR (φ : Formula α) {Γ : Finset (Formula α)} :
      SeqDeriv L hasCut Γ φ → SeqDeriv L hasCut Γ (.cneg (.cneg φ))
  /-- Left negated implication rule `(∼→ left)`. -/
  | cnegImpL (φ ψ : Formula α) {Γ Δ : Finset (Formula α)} {γ : Formula α} :
      SeqDeriv L hasCut Γ φ → SeqDeriv L hasCut (insert (.cneg ψ) Δ) γ →
      SeqDeriv L hasCut (insert (.cneg (.imp φ ψ)) (Γ ∪ Δ)) γ
  /-- Right negated implication rule `(∼→ right)`. -/
  | cnegImpR (φ ψ : Formula α) {Γ : Finset (Formula α)} :
      SeqDeriv L hasCut (insert φ Γ) (.cneg ψ) → SeqDeriv L hasCut Γ (.cneg (.imp φ ψ))
  /-- Left negated conjunction rule `(∼∧ left)`. -/
  | cnegAndL (φ ψ : Formula α) {Γ : Finset (Formula α)} {γ : Formula α} :
      SeqDeriv L hasCut (insert (.cneg φ) Γ) γ → SeqDeriv L hasCut (insert (.cneg ψ) Γ) γ →
      SeqDeriv L hasCut (insert (.cneg (.and φ ψ)) Γ) γ
  /-- First right negated conjunction rule `(∼∧ right1)`. -/
  | cnegAndR1 (φ ψ : Formula α) {Γ : Finset (Formula α)} :
      SeqDeriv L hasCut Γ (.cneg φ) → SeqDeriv L hasCut Γ (.cneg (.and φ ψ))
  /-- Second right negated conjunction rule `(∼∧ right2)`. -/
  | cnegAndR2 (φ ψ : Formula α) {Γ : Finset (Formula α)} :
      SeqDeriv L hasCut Γ (.cneg ψ) → SeqDeriv L hasCut Γ (.cneg (.and φ ψ))
  /-- Left negated disjunction rule `(∼∨ left)`. -/
  | cnegOrL (φ ψ : Formula α) {Γ : Finset (Formula α)} {γ : Formula α} :
      SeqDeriv L hasCut (insert (.cneg φ) (insert (.cneg ψ) Γ)) γ →
      SeqDeriv L hasCut (insert (.cneg (.or φ ψ)) Γ) γ
  /-- Right negated disjunction rule `(∼∨ right)`. -/
  | cnegOrR (φ ψ : Formula α) {Γ : Finset (Formula α)} :
      SeqDeriv L hasCut Γ (.cneg φ) → SeqDeriv L hasCut Γ (.cneg ψ) →
      SeqDeriv L hasCut Γ (.cneg (.or φ ψ))
  /-- Excluded middle rule `(ex-middle)`. -/
  | exMiddle (hEM : L.hasExMiddle = true) (φ : Formula α) {Γ : Finset (Formula α)}
      {γ : Formula α} :
      SeqDeriv L hasCut (insert (.cneg φ) Γ) γ → SeqDeriv L hasCut (insert φ Γ) γ →
      SeqDeriv L hasCut Γ γ
  /-- Peirce rule `(Peirce)`. -/
  | peirce (hP : L.hasPeirce = true) (φ ψ : Formula α) {Γ : Finset (Formula α)} :
      SeqDeriv L hasCut (insert (.imp φ ψ) Γ) φ → SeqDeriv L hasCut Γ φ
  /-- Generalized excluded middle rule `(g-ex-middle)`. -/
  | gExMiddle (hGEM : L.hasGExMiddle = true) (φ ψ : Formula α) {Γ : Finset (Formula α)}
      {γ : Formula α} :
      SeqDeriv L hasCut (insert (.imp φ ψ) Γ) γ → SeqDeriv L hasCut (insert φ Γ) γ →
      SeqDeriv L hasCut Γ γ

/-- Sequent provability `L ⊢ Γ ⇒ γ` in the connexive sequent calculus `L`. -/
@[expose] def SeqProves {α : Type u} [DecidableEq α] (L : SeqSystem)
    (Γ : Finset (Formula α)) (γ : Formula α) : Prop :=
  Nonempty (SeqDeriv L true Γ γ)

/-- Cut-free sequent provability `L - (cut) ⊢ Γ ⇒ γ` in the connexive sequent calculus `L`. -/
@[expose] def SeqCutFreeProves {α : Type u} [DecidableEq α] (L : SeqSystem)
    (Γ : Finset (Formula α)) (γ : Formula α) : Prop :=
  Nonempty (SeqDeriv L false Γ γ)

lemma seqProves_def {α : Type u} [DecidableEq α] (L : SeqSystem)
    (Γ : Finset (Formula α)) (γ : Formula α) :
    SeqProves L Γ γ = Nonempty (SeqDeriv L true Γ γ) := rfl

lemma seqCutFreeProves_def {α : Type u} [DecidableEq α] (L : SeqSystem)
    (Γ : Finset (Formula α)) (γ : Formula α) :
    SeqCutFreeProves L Γ γ = Nonempty (SeqDeriv L false Γ γ) := rfl

@[simp, grind =] theorem seqProves_iff {α : Type u} [DecidableEq α] (L : SeqSystem)
    (Γ : Finset (Formula α)) (γ : Formula α) :
    SeqProves L Γ γ ↔ Nonempty (SeqDeriv L true Γ γ) := Iff.rfl

@[simp, grind =] theorem seqCutFreeProves_iff {α : Type u} [DecidableEq α] (L : SeqSystem)
    (Γ : Finset (Formula α)) (γ : Formula α) :
    SeqCutFreeProves L Γ γ ↔ Nonempty (SeqDeriv L false Γ γ) := Iff.rfl

/-! ### Generalized Initial Sequents and Admissibility of Weakening -/

namespace PosSeqDeriv

variable {α : Type u} [DecidableEq α]

/-- Every cut-free positive derivation injects into full derivations with `(cut)`. -/
def toWithCut {L : PosSeqSystem} {Γ : Finset (PosFormula α)} {γ : PosFormula α} :
    PosSeqDeriv L false Γ γ → PosSeqDeriv L true Γ γ
  | .init1 p Γ => .init1 p Γ
  | .cut h _ _ _ => absurd h Bool.false_ne_true
  | .impL φ ψ d₁ d₂ => .impL φ ψ d₁.toWithCut d₂.toWithCut
  | .impR φ ψ d => .impR φ ψ d.toWithCut
  | .andL φ ψ d => .andL φ ψ d.toWithCut
  | .andR φ ψ d₁ d₂ => .andR φ ψ d₁.toWithCut d₂.toWithCut
  | .orL φ ψ d₁ d₂ => .orL φ ψ d₁.toWithCut d₂.toWithCut
  | .orR1 φ ψ d => .orR1 φ ψ d.toWithCut
  | .orR2 φ ψ d => .orR2 φ ψ d.toWithCut
  | .peirce h φ ψ d => .peirce h φ ψ d.toWithCut

/-- Monotonicity of positive derivations across systems `LJ^+ ⊆ LJ^+ + (Peirce)`. -/
def liftPeirce {hasCut : Bool} {Γ : Finset (PosFormula α)} {γ : PosFormula α} :
    PosSeqDeriv .ljPlus hasCut Γ γ → PosSeqDeriv .ljPlusPeirce hasCut Γ γ
  | .init1 p Γ => .init1 p Γ
  | .cut h φ d₁ d₂ => .cut h φ d₁.liftPeirce d₂.liftPeirce
  | .impL φ ψ d₁ d₂ => .impL φ ψ d₁.liftPeirce d₂.liftPeirce
  | .impR φ ψ d => .impR φ ψ d.liftPeirce
  | .andL φ ψ d => .andL φ ψ d.liftPeirce
  | .andR φ ψ d₁ d₂ => .andR φ ψ d₁.liftPeirce d₂.liftPeirce
  | .orL φ ψ d₁ d₂ => .orL φ ψ d₁.liftPeirce d₂.liftPeirce
  | .orR1 φ ψ d => .orR1 φ ψ d.liftPeirce
  | .orR2 φ ψ d => .orR2 φ ψ d.liftPeirce
  | .peirce h _ _ _ => absurd h Bool.false_ne_true

/-- Equality transport on the antecedent of `PosSeqDeriv`. -/
def castAnt {L : PosSeqSystem} {hasCut : Bool} {Γ₁ Γ₂ : Finset (PosFormula α)}
    {γ : PosFormula α} (h : Γ₁ = Γ₂) (d : PosSeqDeriv L hasCut Γ₁ γ) :
    PosSeqDeriv L hasCut Γ₂ γ :=
  h ▸ d

/-- Generalized initial sequent `φ, Γ ⇒ φ` in `PosSeqDeriv`. -/
def initFormula (L : PosSeqSystem) (hasCut : Bool) :
    ∀ (φ : PosFormula α) (Γ : Finset (PosFormula α)),
      PosSeqDeriv L hasCut (insert φ Γ) φ
  | .var p, Γ => .init1 p Γ
  | .and φ ψ, Γ =>
      .andR φ ψ
        (.andL φ ψ (initFormula L hasCut φ (insert ψ Γ)))
        (.andL φ ψ (castAnt (Finset.insert_comm ψ φ Γ)
          (initFormula L hasCut ψ (insert φ Γ))))
  | .or φ ψ, Γ =>
      .orL φ ψ
        (.orR1 φ ψ (initFormula L hasCut φ Γ))
        (.orR2 φ ψ (initFormula L hasCut ψ Γ))
  | .imp φ ψ, Γ =>
      .impR φ ψ
        (castAnt (by rw [Finset.union_self, Finset.insert_comm])
          (.impL φ ψ
            (initFormula L hasCut φ Γ)
            (initFormula L hasCut ψ (insert φ Γ))))

/-- Generalized initial sequent `Γ ⇒ φ` whenever `φ ∈ Γ`. -/
def initMem {L : PosSeqSystem} {hasCut : Bool} {φ : PosFormula α}
    {Γ : Finset (PosFormula α)} (h : φ ∈ Γ) : PosSeqDeriv L hasCut Γ φ :=
  castAnt (Finset.insert_eq_self.mpr h) (initFormula L hasCut φ Γ)

/-- Admissibility of weakening `(we)` by one formula `θ` in `PosSeqDeriv` (both cut-free and
with cut). -/
def weakenOne {L : PosSeqSystem} {hasCut : Bool} (θ : PosFormula α) :
    ∀ {Γ : Finset (PosFormula α)} {γ : PosFormula α},
      PosSeqDeriv L hasCut Γ γ → PosSeqDeriv L hasCut (insert θ Γ) γ
  | _, _, .init1 p Γ =>
      castAnt (Finset.insert_comm (.var p) θ Γ) (.init1 p (insert θ Γ))
  | _, _, .cut h φ d₁ d₂ =>
      castAnt (Finset.insert_union θ _ _)
        (.cut h φ (d₁.weakenOne θ) d₂)
  | _, _, .impL φ ψ d₁ d₂ =>
      castAnt (by rw [Finset.insert_union, Finset.insert_comm])
        (.impL φ ψ (d₁.weakenOne θ) d₂)
  | _, _, .impR φ ψ d =>
      .impR φ ψ (castAnt (Finset.insert_comm θ φ _) (d.weakenOne θ))
  | _, _, .andL (Γ := Γ) φ ψ d =>
      castAnt (Finset.insert_comm (.and φ ψ) θ Γ)
        (.andL φ ψ (castAnt (by rw [Finset.insert_comm θ φ, Finset.insert_comm θ ψ])
          (d.weakenOne θ)))
  | _, _, .andR φ ψ d₁ d₂ =>
      .andR φ ψ (d₁.weakenOne θ) (d₂.weakenOne θ)
  | _, _, .orL (Γ := Γ) φ ψ d₁ d₂ =>
      castAnt (Finset.insert_comm (.or φ ψ) θ Γ)
        (.orL φ ψ
          (castAnt (Finset.insert_comm θ φ Γ) (d₁.weakenOne θ))
          (castAnt (Finset.insert_comm θ ψ Γ) (d₂.weakenOne θ)))
  | _, _, .orR1 φ ψ d => .orR1 φ ψ (d.weakenOne θ)
  | _, _, .orR2 φ ψ d => .orR2 φ ψ (d.weakenOne θ)
  | _, _, .peirce h φ ψ d =>
      .peirce h φ ψ (castAnt (Finset.insert_comm θ (.imp φ ψ) _) (d.weakenOne θ))

/-- Weakening by a finite list of formulas in `PosSeqDeriv`. -/
def weakenList {L : PosSeqSystem} {hasCut : Bool} :
    ∀ (xs : List (PosFormula α)) {Γ : Finset (PosFormula α)} {γ : PosFormula α},
      PosSeqDeriv L hasCut Γ γ → PosSeqDeriv L hasCut (xs.toFinset ∪ Γ) γ
  | [], _, _, d => castAnt (by simp) d
  | x :: xs, _, _, d =>
      castAnt (by rw [List.toFinset_cons, Finset.insert_union])
        ((weakenList xs d).weakenOne x)

/-- Admissibility of arbitrary superset weakening `Γ ⊆ Γ'` in `PosSeqDeriv` (both cut-free and
with cut). -/
noncomputable def weaken {L : PosSeqSystem} {hasCut : Bool} {Γ Γ' : Finset (PosFormula α)}
    {γ : PosFormula α} (hsub : Γ ⊆ Γ') (d : PosSeqDeriv L hasCut Γ γ) :
    PosSeqDeriv L hasCut Γ' γ :=
  castAnt (by ext x; simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_toList]; exact
    ⟨fun h ↦ h.elim id (fun hΓ ↦ hsub hΓ), Or.inl⟩)
    (weakenList Γ'.toList d)

/-- Provable weakening `(we)` in cut-free `PosSeqSystem`. -/
theorem weaken_cutFree {L : PosSeqSystem} {Γ : Finset (PosFormula α)} {φ γ : PosFormula α}
    (h : PosSeqCutFreeProves L Γ γ) : PosSeqCutFreeProves L (insert φ Γ) γ :=
  ⟨h.some.weakenOne φ⟩

/-- Initial sequents `α, Γ ⇒ α` are provable in every `PosSeqSystem`. -/
theorem pos_initial_sequent (L : PosSeqSystem) (φ : PosFormula α)
    (Γ : Finset (PosFormula α)) : PosSeqProves L (insert φ Γ) φ :=
  ⟨initFormula L true φ Γ⟩

/-- Initial sequents `α, Γ ⇒ α` are cut-free provable in every `PosSeqSystem`. -/
theorem pos_initial_sequent_cutFree (L : PosSeqSystem) (φ : PosFormula α)
    (Γ : Finset (PosFormula α)) : PosSeqCutFreeProves L (insert φ Γ) φ :=
  ⟨initFormula L false φ Γ⟩

end PosSeqDeriv

namespace SeqDeriv

variable {α : Type u} [DecidableEq α]

/-- Every cut-free connexive derivation injects into full derivations with `(cut)`. -/
def toWithCut {L : SeqSystem} {Γ : Finset (Formula α)} {γ : Formula α} :
    SeqDeriv L false Γ γ → SeqDeriv L true Γ γ
  | .init1 p Γ => .init1 p Γ
  | .init2 p Γ => .init2 p Γ
  | .cut h _ _ _ => absurd h Bool.false_ne_true
  | .impL φ ψ d₁ d₂ => .impL φ ψ d₁.toWithCut d₂.toWithCut
  | .impR φ ψ d => .impR φ ψ d.toWithCut
  | .andL φ ψ d => .andL φ ψ d.toWithCut
  | .andR φ ψ d₁ d₂ => .andR φ ψ d₁.toWithCut d₂.toWithCut
  | .orL φ ψ d₁ d₂ => .orL φ ψ d₁.toWithCut d₂.toWithCut
  | .orR1 φ ψ d => .orR1 φ ψ d.toWithCut
  | .orR2 φ ψ d => .orR2 φ ψ d.toWithCut
  | .cnegCnegL φ d => .cnegCnegL φ d.toWithCut
  | .cnegCnegR φ d => .cnegCnegR φ d.toWithCut
  | .cnegImpL φ ψ d₁ d₂ => .cnegImpL φ ψ d₁.toWithCut d₂.toWithCut
  | .cnegImpR φ ψ d => .cnegImpR φ ψ d.toWithCut
  | .cnegAndL φ ψ d₁ d₂ => .cnegAndL φ ψ d₁.toWithCut d₂.toWithCut
  | .cnegAndR1 φ ψ d => .cnegAndR1 φ ψ d.toWithCut
  | .cnegAndR2 φ ψ d => .cnegAndR2 φ ψ d.toWithCut
  | .cnegOrL φ ψ d => .cnegOrL φ ψ d.toWithCut
  | .cnegOrR φ ψ d₁ d₂ => .cnegOrR φ ψ d₁.toWithCut d₂.toWithCut
  | .exMiddle h φ d₁ d₂ => .exMiddle h φ d₁.toWithCut d₂.toWithCut
  | .peirce h φ ψ d => .peirce h φ ψ d.toWithCut
  | .gExMiddle h φ ψ d₁ d₂ => .gExMiddle h φ ψ d₁.toWithCut d₂.toWithCut

/-- Lift a connexive derivation from `L₁` to `L₂` whenever `L₂` enables all extra rules of `L₁`.
-/
def lift {L₁ L₂ : SeqSystem} (hEM : L₁.hasExMiddle = true → L₂.hasExMiddle = true)
    (hP : L₁.hasPeirce = true → L₂.hasPeirce = true)
    (hGEM : L₁.hasGExMiddle = true → L₂.hasGExMiddle = true)
    {hasCut : Bool} {Γ : Finset (Formula α)} {γ : Formula α} :
    SeqDeriv L₁ hasCut Γ γ → SeqDeriv L₂ hasCut Γ γ
  | .init1 p Γ => .init1 p Γ
  | .init2 p Γ => .init2 p Γ
  | .cut h φ d₁ d₂ => .cut h φ (d₁.lift hEM hP hGEM) (d₂.lift hEM hP hGEM)
  | .impL φ ψ d₁ d₂ => .impL φ ψ (d₁.lift hEM hP hGEM) (d₂.lift hEM hP hGEM)
  | .impR φ ψ d => .impR φ ψ (d.lift hEM hP hGEM)
  | .andL φ ψ d => .andL φ ψ (d.lift hEM hP hGEM)
  | .andR φ ψ d₁ d₂ => .andR φ ψ (d₁.lift hEM hP hGEM) (d₂.lift hEM hP hGEM)
  | .orL φ ψ d₁ d₂ => .orL φ ψ (d₁.lift hEM hP hGEM) (d₂.lift hEM hP hGEM)
  | .orR1 φ ψ d => .orR1 φ ψ (d.lift hEM hP hGEM)
  | .orR2 φ ψ d => .orR2 φ ψ (d.lift hEM hP hGEM)
  | .cnegCnegL φ d => .cnegCnegL φ (d.lift hEM hP hGEM)
  | .cnegCnegR φ d => .cnegCnegR φ (d.lift hEM hP hGEM)
  | .cnegImpL φ ψ d₁ d₂ => .cnegImpL φ ψ (d₁.lift hEM hP hGEM) (d₂.lift hEM hP hGEM)
  | .cnegImpR φ ψ d => .cnegImpR φ ψ (d.lift hEM hP hGEM)
  | .cnegAndL φ ψ d₁ d₂ => .cnegAndL φ ψ (d₁.lift hEM hP hGEM) (d₂.lift hEM hP hGEM)
  | .cnegAndR1 φ ψ d => .cnegAndR1 φ ψ (d.lift hEM hP hGEM)
  | .cnegAndR2 φ ψ d => .cnegAndR2 φ ψ (d.lift hEM hP hGEM)
  | .cnegOrL φ ψ d => .cnegOrL φ ψ (d.lift hEM hP hGEM)
  | .cnegOrR φ ψ d₁ d₂ => .cnegOrR φ ψ (d₁.lift hEM hP hGEM) (d₂.lift hEM hP hGEM)
  | .exMiddle h φ d₁ d₂ => .exMiddle (hEM h) φ (d₁.lift hEM hP hGEM) (d₂.lift hEM hP hGEM)
  | .peirce h φ ψ d => .peirce (hP h) φ ψ (d.lift hEM hP hGEM)
  | .gExMiddle h φ ψ d₁ d₂ => .gExMiddle (hGEM h) φ ψ (d₁.lift hEM hP hGEM) (d₂.lift hEM hP hGEM)

/-- Equality transport on the antecedent of `SeqDeriv`. -/
def castAnt {L : SeqSystem} {hasCut : Bool} {Γ₁ Γ₂ : Finset (Formula α)} {γ : Formula α}
    (h : Γ₁ = Γ₂) (d : SeqDeriv L hasCut Γ₁ γ) : SeqDeriv L hasCut Γ₂ γ :=
  h ▸ d

/-- Mutual helper constructing generalized initial sequents `φ, Γ ⇒ φ` and negated initial
sequents `∼φ, Γ ⇒ ∼φ` in `SeqDeriv`. -/
def initPair (L : SeqSystem) (hasCut : Bool) :
    ∀ (φ : Formula α) (Γ : Finset (Formula α)),
      SeqDeriv L hasCut (insert φ Γ) φ × SeqDeriv L hasCut (insert (.cneg φ) Γ) (.cneg φ)
  | .var p, Γ => (.init1 p Γ, .init2 p Γ)
  | .and φ ψ, Γ =>
      let iφ := initPair L hasCut φ
      let iψ := initPair L hasCut ψ
      ( .andR φ ψ
          (.andL φ ψ (iφ (insert ψ Γ)).1)
          (.andL φ ψ (castAnt (Finset.insert_comm ψ φ Γ) (iψ (insert φ Γ)).1)),
        .cnegAndL φ ψ
          (.cnegAndR1 φ ψ (iφ Γ).2)
          (.cnegAndR2 φ ψ (iψ Γ).2) )
  | .or φ ψ, Γ =>
      let iφ := initPair L hasCut φ
      let iψ := initPair L hasCut ψ
      ( .orL φ ψ
          (.orR1 φ ψ (iφ Γ).1)
          (.orR2 φ ψ (iψ Γ).1),
        .cnegOrR φ ψ
          (.cnegOrL φ ψ (iφ (insert (.cneg ψ) Γ)).2)
          (.cnegOrL φ ψ (castAnt (Finset.insert_comm (.cneg ψ) (.cneg φ) Γ)
            (iψ (insert (.cneg φ) Γ)).2)) )
  | .imp φ ψ, Γ =>
      let iφ := initPair L hasCut φ
      let iψ := initPair L hasCut ψ
      ( .impR φ ψ
          (castAnt (by rw [Finset.union_self, Finset.insert_comm])
            (.impL φ ψ (iφ Γ).1 (iψ (insert φ Γ)).1)),
        .cnegImpR φ ψ
          (castAnt (by rw [Finset.union_self, Finset.insert_comm])
            (.cnegImpL φ ψ (iφ Γ).1 (iψ (insert φ Γ)).2)) )
  | .cneg φ, Γ =>
      let iφ := initPair L hasCut φ
      ( (iφ Γ).2,
        .cnegCnegR φ (.cnegCnegL φ (iφ Γ).1) )

/-- Generalized initial sequent `φ, Γ ⇒ φ` in `SeqDeriv` (both cut-free and with cut). -/
def initFormula (L : SeqSystem) (hasCut : Bool) (φ : Formula α) (Γ : Finset (Formula α)) :
    SeqDeriv L hasCut (insert φ Γ) φ :=
  (initPair L hasCut φ Γ).1

/-- Generalized initial sequent `Γ ⇒ φ` whenever `φ ∈ Γ`. -/
def initMem {L : SeqSystem} {hasCut : Bool} {φ : Formula α} {Γ : Finset (Formula α)}
    (h : φ ∈ Γ) : SeqDeriv L hasCut Γ φ :=
  castAnt (Finset.insert_eq_self.mpr h) (initFormula L hasCut φ Γ)

/-- Admissibility of weakening `(we)` by one formula `θ` in `SeqDeriv` (both cut-free and with
cut). -/
def weakenOne {L : SeqSystem} {hasCut : Bool} (θ : Formula α) :
    ∀ {Γ : Finset (Formula α)} {γ : Formula α},
      SeqDeriv L hasCut Γ γ → SeqDeriv L hasCut (insert θ Γ) γ
  | _, _, .init1 p Γ =>
      castAnt (Finset.insert_comm (.var p) θ Γ) (.init1 p (insert θ Γ))
  | _, _, .init2 p Γ =>
      castAnt (Finset.insert_comm (.cneg (.var p)) θ Γ) (.init2 p (insert θ Γ))
  | _, _, .cut h φ d₁ d₂ =>
      castAnt (Finset.insert_union θ _ _) (.cut h φ (d₁.weakenOne θ) d₂)
  | _, _, .impL φ ψ d₁ d₂ =>
      castAnt (by rw [Finset.insert_union, Finset.insert_comm]) (.impL φ ψ (d₁.weakenOne θ) d₂)
  | _, _, .impR φ ψ d =>
      .impR φ ψ (castAnt (Finset.insert_comm θ φ _) (d.weakenOne θ))
  | _, _, .andL (Γ := Γ) φ ψ d =>
      castAnt (Finset.insert_comm (.and φ ψ) θ Γ)
        (.andL φ ψ (castAnt (by rw [Finset.insert_comm θ φ, Finset.insert_comm θ ψ])
          (d.weakenOne θ)))
  | _, _, .andR φ ψ d₁ d₂ => .andR φ ψ (d₁.weakenOne θ) (d₂.weakenOne θ)
  | _, _, .orL (Γ := Γ) φ ψ d₁ d₂ =>
      castAnt (Finset.insert_comm (.or φ ψ) θ Γ)
        (.orL φ ψ
          (castAnt (Finset.insert_comm θ φ Γ) (d₁.weakenOne θ))
          (castAnt (Finset.insert_comm θ ψ Γ) (d₂.weakenOne θ)))
  | _, _, .orR1 φ ψ d => .orR1 φ ψ (d.weakenOne θ)
  | _, _, .orR2 φ ψ d => .orR2 φ ψ (d.weakenOne θ)
  | _, _, .cnegCnegL (Γ := Γ) φ d =>
      castAnt (Finset.insert_comm (.cneg (.cneg φ)) θ Γ)
        (.cnegCnegL φ (castAnt (Finset.insert_comm θ φ Γ) (d.weakenOne θ)))
  | _, _, .cnegCnegR φ d => .cnegCnegR φ (d.weakenOne θ)
  | _, _, .cnegImpL φ ψ d₁ d₂ =>
      castAnt (by rw [Finset.insert_union, Finset.insert_comm])
        (.cnegImpL φ ψ (d₁.weakenOne θ) d₂)
  | _, _, .cnegImpR φ ψ d =>
      .cnegImpR φ ψ (castAnt (Finset.insert_comm θ φ _) (d.weakenOne θ))
  | _, _, .cnegAndL (Γ := Γ) φ ψ d₁ d₂ =>
      castAnt (Finset.insert_comm (.cneg (.and φ ψ)) θ Γ)
        (.cnegAndL φ ψ
          (castAnt (Finset.insert_comm θ (.cneg φ) Γ) (d₁.weakenOne θ))
          (castAnt (Finset.insert_comm θ (.cneg ψ) Γ) (d₂.weakenOne θ)))
  | _, _, .cnegAndR1 φ ψ d => .cnegAndR1 φ ψ (d.weakenOne θ)
  | _, _, .cnegAndR2 φ ψ d => .cnegAndR2 φ ψ (d.weakenOne θ)
  | _, _, .cnegOrL (Γ := Γ) φ ψ d =>
      castAnt (Finset.insert_comm (.cneg (.or φ ψ)) θ Γ)
        (.cnegOrL φ ψ
          (castAnt (by rw [Finset.insert_comm θ (.cneg φ), Finset.insert_comm θ (.cneg ψ)])
            (d.weakenOne θ)))
  | _, _, .cnegOrR φ ψ d₁ d₂ => .cnegOrR φ ψ (d₁.weakenOne θ) (d₂.weakenOne θ)
  | _, _, .exMiddle h φ d₁ d₂ =>
      .exMiddle h φ
        (castAnt (Finset.insert_comm θ (.cneg φ) _) (d₁.weakenOne θ))
        (castAnt (Finset.insert_comm θ φ _) (d₂.weakenOne θ))
  | _, _, .peirce h φ ψ d =>
      .peirce h φ ψ (castAnt (Finset.insert_comm θ (.imp φ ψ) _) (d.weakenOne θ))
  | _, _, .gExMiddle h φ ψ d₁ d₂ =>
      .gExMiddle h φ ψ
        (castAnt (Finset.insert_comm θ (.imp φ ψ) _) (d₁.weakenOne θ))
        (castAnt (Finset.insert_comm θ φ _) (d₂.weakenOne θ))

/-- Weakening by a finite list of formulas in `SeqDeriv`. -/
def weakenList {L : SeqSystem} {hasCut : Bool} :
    ∀ (xs : List (Formula α)) {Γ : Finset (Formula α)} {γ : Formula α},
      SeqDeriv L hasCut Γ γ → SeqDeriv L hasCut (xs.toFinset ∪ Γ) γ
  | [], _, _, d => castAnt (by simp) d
  | x :: xs, _, _, d =>
      castAnt (by rw [List.toFinset_cons, Finset.insert_union])
        ((weakenList xs d).weakenOne x)

/-- Admissibility of arbitrary superset weakening `Γ ⊆ Γ'` in `SeqDeriv` (both cut-free and with
cut). -/
noncomputable def weaken {L : SeqSystem} {hasCut : Bool} {Γ Γ' : Finset (Formula α)}
    {γ : Formula α} (hsub : Γ ⊆ Γ') (d : SeqDeriv L hasCut Γ γ) : SeqDeriv L hasCut Γ' γ :=
  castAnt (by ext x; simp only [Finset.mem_union, List.mem_toFinset, Finset.mem_toList]; exact
    ⟨fun h ↦ h.elim id (fun hΓ ↦ hsub hΓ), Or.inl⟩)
    (weakenList Γ'.toList d)

/-- Initial sequents `α, Γ ⇒ α` are provable in every `SeqSystem` (`sC`, `sC3`, `sMC`, `sCN`,
`sMC^*`, `sCN^*`). -/
theorem initial_sequent (L : SeqSystem) (φ : Formula α) (Γ : Finset (Formula α)) :
    SeqProves L (insert φ Γ) φ :=
  ⟨initFormula L true φ Γ⟩

/-- Initial sequents `α, Γ ⇒ α` are cut-free provable in every `SeqSystem`. -/
theorem initial_sequent_cutFree (L : SeqSystem) (φ : Formula α) (Γ : Finset (Formula α)) :
    SeqCutFreeProves L (insert φ Γ) φ :=
  ⟨initFormula L false φ Γ⟩

/-- Weakening `(we)` is admissible in cut-free `SeqSystem` (`sC`, `sC3`, `sMC`, `sCN`, `sMC^*`,
`sCN^*`). -/
theorem weaken_cutFree {L : SeqSystem} {Γ : Finset (Formula α)} {φ γ : Formula α}
    (h : SeqCutFreeProves L Γ γ) : SeqCutFreeProves L (insert φ Γ) γ :=
  ⟨h.some.weakenOne φ⟩

/-- Weakening `(we)` is admissible in full `SeqSystem`. -/
theorem weaken_proves {L : SeqSystem} {Γ : Finset (Formula α)} {φ γ : Formula α}
    (h : SeqProves L Γ γ) : SeqProves L (insert φ Γ) γ :=
  ⟨h.some.weakenOne φ⟩

end SeqDeriv

end Papers.arxiv_2501_00498
