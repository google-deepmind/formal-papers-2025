module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Guram Bezhanishvili and Mashiath Khan, "Finite axiomatization of GL x S5 and Grz x S5",
arXiv:2512.09381 (v4), https://arxiv.org/abs/2512.09381v4. Original paper copyright (c) 2025
Guram Bezhanishvili and Mashiath Khan, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Mathlib.Data.Finset.Image
public import Papers.arxiv_2512_09381.Semantics

import PaperLib.Logic.ProofTheory.HilbertCompleteness

/-!
# Predicate Modal Logic, Kripke Bundles, and One-Variable Fragments (`arXiv:2512.09381`)

Full first-order modal syntax (`PredicateFormula`), Hilbert deduction (`PredicateDerives`),
predicate modal logics (`QBarcanLogic`, `QPlusGrzB`, `QGLB`, `QPlusGrzBDepth`, `QGLBDepth`),
the Wajsberg translation `wajsbergTrans` from the bimodal monadic language
$\mathcal{L}_{\Diamond\exists}$ into the one-variable fragment, Kripke bundle semantics and the
translation validity equivalence `(*)`, constant-domain predicate
Kripke semantics with soundness (including a direct Noetherian-induction proof of the Gödel
translation of the Casari formula), and the one-variable fragment axiomatization criterion
(Theorem 5.7).

## Main declarations

- `PredicateFormula`, `PredicateFormula.neg`, `PredicateFormula.top`, `PredicateFormula.or`,
  `PredicateFormula.and`, `PredicateFormula.iff`, `PredicateFormula.dia`, `PredicateFormula.ex`,
  `PredicateFormula.freeVars`, `PredicateFormula.IsFreeFor`, `PredicateFormula.substVar`,
  `liftUnimodal`: full first-order modal syntax with arbitrary-arity predicate symbols.
- `PredicateDerives`, `PredicateLogic`, `predInstances`, `predBarcanSchema`, `predCasariSchema`,
  `QBarcanLogic`, `QPlusGrzB`, `QGLB`, `QPlusGrzBDepth`, `QGLBDepth`: first-order modal Hilbert
  calculus and target predicate modal logics.
- `wajsbergTrans`, `AxiomatizesOneVarFragment`, `wajsbergTrans_mem_qBarcan_of_derives`,
  `wajsbergTrans_mem_qPlusGrzB_of_derives`, `wajsbergTrans_mem_qGLB_of_derives`,
  `wajsbergTrans_mem_qPlusGrzBDepth_of_derives`, `wajsbergTrans_mem_qGLBDepth_of_derives`:
  Wajsberg translation and syntactic preservation into the predicate modal logics.
- `BundleValuation`, `SatisfiesBundle`, `ValidOnBundle`,
  `validOnFrame_iff_validOnBundle_wajsbergTrans`: Kripke bundle semantics and Equation `(*)`.
- `ConstDomainVal`, `SatisfiesConstDomain`, `ValidOnConstDomain`,
  `validOnBundle_prod_iff_validOnConstDomain`, `PredicateDerives.validOnConstDomain`,
  `validOnConstDomain_predInstances`, `validOnConstDomain_predBarcan`,
  `validOnConstDomain_predCasari_of_isGrzFrame`, `sound_qPlusGrzB_prodBundle`,
  `sound_qGLB_prodBundle`, `sound_qPlusGrzBDepth_prodBundle`, `sound_qGLBDepth_prodBundle`:
  constant-domain predicate Kripke semantics and bundle soundness.
- `exists_prod_totalS5_refuting_of_not_mem_productLogic`,
  `axiomatizesOneVarFragment_of_criterion`, `not_mem_qPlusGrzB_atom0`, `not_mem_qGLB_atom0`:
  cluster restriction, Theorem 5.7, and non-triviality checks.

## Source correspondence

Corresponds to `Product_Logics/Product_Logics.tex`, Section 5
(lines 2191–2263): Wajsberg translation $\varphi^t$, one-variable fragment definition, Kripke
bundle translation equivalence `(*)`, constant-domain
identification of $\mathscr{B}(\mathfrak{F} \times (D, D^2))$ with $(\mathfrak{F}, D)$,
soundness of $\mathbf{Q}^+\mathbf{GrzB}$, $\mathbf{QGLB}$, $\mathbf{Q}^+\mathbf{GrzB}[n]$, and
$\mathbf{QGLB}[n]$, and Theorem 5.7.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2512_09381

universe u v

/-! ### Full First-Order Modal Language `PredicateFormula` -/

/-- Formulas of the full first-order modal language with arbitrary-arity predicate letters
`P : ℕ` of arity `k : ℕ`, classical connectives, modal necessity `box`, and universal
quantification `all`. -/
inductive PredicateFormula : Type
  | atom {k : ℕ} (P : ℕ) (args : Fin k → ℕ) : PredicateFormula
  | bot : PredicateFormula
  | imp (φ ψ : PredicateFormula) : PredicateFormula
  | box (φ : PredicateFormula) : PredicateFormula
  | all (x : ℕ) (φ : PredicateFormula) : PredicateFormula

namespace PredicateFormula

/-- `PredicateFormula` is inhabited by falsum `PredicateFormula.bot`. -/
instance instInhabited : Inhabited PredicateFormula := ⟨.bot⟩

/-- `PredicateFormula` is nontrivial (`box bot ≠ bot`). -/
instance instNontrivial : Nontrivial PredicateFormula := ⟨⟨.box .bot, .bot, by rintro ⟨⟩⟩⟩

/-- Negation $\neg \varphi \coloneqq \varphi \to \bot$. -/
def neg (φ : PredicateFormula) : PredicateFormula := φ.imp .bot
/-- Definitional expansion of `PredicateFormula.neg`. -/
lemma neg_def (φ : PredicateFormula) : φ.neg = φ.imp .bot := rfl
@[simp, grind =] lemma neg_inj {φ ψ : PredicateFormula} : φ.neg = ψ.neg ↔ φ = ψ := by
  simp [neg_def]

/-- Verum $\top \coloneqq \neg \bot$. -/
def top : PredicateFormula := PredicateFormula.bot.neg
/-- Definitional expansion of `PredicateFormula.top`. -/
lemma top_def : top = PredicateFormula.bot.neg := rfl

/-- Disjunction $\varphi \lor \psi \coloneqq (\neg \varphi) \to \psi$. -/
def or (φ ψ : PredicateFormula) : PredicateFormula := φ.neg.imp ψ
/-- Definitional expansion of `PredicateFormula.or`. -/
lemma or_def (φ ψ : PredicateFormula) : φ.or ψ = φ.neg.imp ψ := rfl
@[simp, grind =] lemma or_inj {φ₁ ψ₁ φ₂ ψ₂ : PredicateFormula} :
    φ₁.or ψ₁ = φ₂.or ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ := by simp [or_def]

/-- Conjunction $\varphi \land \psi \coloneqq \neg(\varphi \to \neg \psi)$. -/
def and (φ ψ : PredicateFormula) : PredicateFormula := (φ.imp ψ.neg).neg
/-- Definitional expansion of `PredicateFormula.and`. -/
lemma and_def (φ ψ : PredicateFormula) : φ.and ψ = (φ.imp ψ.neg).neg := rfl
@[simp, grind =] lemma and_inj {φ₁ ψ₁ φ₂ ψ₂ : PredicateFormula} :
    φ₁.and ψ₁ = φ₂.and ψ₂ ↔ φ₁ = φ₂ ∧ ψ₁ = ψ₂ := by simp [and_def]

/-- Biconditional $\varphi \leftrightarrow \psi$. -/
def iff (φ ψ : PredicateFormula) : PredicateFormula := (φ.imp ψ).and (ψ.imp φ)
/-- Definitional expansion of `PredicateFormula.iff`. -/
lemma iff_def (φ ψ : PredicateFormula) : φ.iff ψ = (φ.imp ψ).and (ψ.imp φ) := rfl

/-- Modal possibility $\Diamond \varphi \coloneqq \neg \Box \neg \varphi$. -/
def dia (φ : PredicateFormula) : PredicateFormula := (PredicateFormula.box φ.neg).neg
/-- Definitional expansion of `PredicateFormula.dia`. -/
lemma dia_def (φ : PredicateFormula) : φ.dia = (PredicateFormula.box φ.neg).neg := rfl
@[simp, grind =] lemma dia_inj {φ ψ : PredicateFormula} : φ.dia = ψ.dia ↔ φ = ψ := by
  simp [dia_def]

/-- Existential quantification $\exists x\, \varphi \coloneqq \neg \forall x\, \neg \varphi$. -/
def ex (x : ℕ) (φ : PredicateFormula) : PredicateFormula := (PredicateFormula.all x φ.neg).neg
/-- Definitional expansion of `PredicateFormula.ex`. -/
lemma ex_def (x : ℕ) (φ : PredicateFormula) : φ.ex x = (PredicateFormula.all x φ.neg).neg := rfl
@[simp, grind =] lemma ex_inj {x y : ℕ} {φ ψ : PredicateFormula} :
    φ.ex x = ψ.ex y ↔ x = y ∧ φ = ψ := by simp [ex_def]

/-- Set of free individual variables of a first-order modal formula. -/
def freeVars : PredicateFormula → Finset ℕ
  | .atom _ args => Finset.univ.image args
  | .bot => ∅
  | .imp φ ψ => φ.freeVars ∪ ψ.freeVars
  | .box φ => φ.freeVars
  | .all x φ => φ.freeVars.erase x

/-- Definitional expansion of `PredicateFormula.freeVars`. -/
lemma freeVars_def (φ : PredicateFormula) : φ.freeVars = match φ with
    | .atom _ args => Finset.univ.image args
    | .bot => ∅
    | .imp ψ χ => ψ.freeVars ∪ χ.freeVars
    | .box ψ => ψ.freeVars
    | .all x ψ => ψ.freeVars.erase x := by cases φ <;> rfl

@[simp, grind =] lemma freeVars_atom {k : ℕ} (P : ℕ) (args : Fin k → ℕ) :
    (atom P args).freeVars = Finset.univ.image args := rfl
@[simp, grind =] lemma freeVars_bot : bot.freeVars = ∅ := rfl
@[simp, grind =] lemma freeVars_imp (φ ψ : PredicateFormula) :
    (φ.imp ψ).freeVars = φ.freeVars ∪ ψ.freeVars := rfl
@[simp, grind =] lemma freeVars_box (φ : PredicateFormula) : (box φ).freeVars = φ.freeVars := rfl
@[simp, grind =] lemma freeVars_all (x : ℕ) (φ : PredicateFormula) :
    (all x φ).freeVars = φ.freeVars.erase x := rfl
@[simp, grind =] lemma freeVars_neg (φ : PredicateFormula) : φ.neg.freeVars = φ.freeVars := by
  simp [neg_def]
@[simp, grind =] lemma freeVars_top : top.freeVars = ∅ := by simp [top_def]
@[simp, grind =] lemma freeVars_or (φ ψ : PredicateFormula) :
    (φ.or ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by simp [or_def]
@[simp, grind =] lemma freeVars_and (φ ψ : PredicateFormula) :
    (φ.and ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by simp [and_def]
@[simp, grind =] lemma freeVars_iff (φ ψ : PredicateFormula) :
    (φ.iff ψ).freeVars = φ.freeVars ∪ ψ.freeVars := by
  rw [iff_def, freeVars_and, freeVars_imp, freeVars_imp, Finset.union_comm ψ.freeVars,
    Finset.union_idempotent]
@[simp, grind =] lemma freeVars_dia (φ : PredicateFormula) : φ.dia.freeVars = φ.freeVars := by
  simp [dia_def]
@[simp, grind =] lemma freeVars_ex (x : ℕ) (φ : PredicateFormula) :
    (φ.ex x).freeVars = φ.freeVars.erase x := by simp [ex_def]

/-- Variable `y` is free for `x` in `φ`: no free occurrence of `x` lies in the scope of a binder
`∀y`. -/
def IsFreeFor (y x : ℕ) : PredicateFormula → Prop
  | .atom _ _ => True
  | .bot => True
  | .imp φ ψ => IsFreeFor y x φ ∧ IsFreeFor y x ψ
  | .box φ => IsFreeFor y x φ
  | .all z φ => z = x ∨ ((z = y → x ∉ φ.freeVars) ∧ IsFreeFor y x φ)

/-- Definitional expansion of `PredicateFormula.IsFreeFor`. -/
lemma isFreeFor_def (y x : ℕ) (φ : PredicateFormula) : IsFreeFor y x φ = match φ with
    | .atom _ _ => True
    | .bot => True
    | .imp ψ χ => IsFreeFor y x ψ ∧ IsFreeFor y x χ
    | .box ψ => IsFreeFor y x ψ
    | .all z ψ => z = x ∨ ((z = y → x ∉ ψ.freeVars) ∧ IsFreeFor y x ψ) := by cases φ <;> rfl

@[simp, grind =] lemma isFreeFor_atom {k : ℕ} (y x P : ℕ) (args : Fin k → ℕ) :
    IsFreeFor y x (atom P args) ↔ True := Iff.rfl
@[simp, grind =] lemma isFreeFor_bot (y x : ℕ) : IsFreeFor y x bot ↔ True := Iff.rfl
@[simp, grind =] lemma isFreeFor_imp (y x : ℕ) (φ ψ : PredicateFormula) :
    IsFreeFor y x (φ.imp ψ) ↔ IsFreeFor y x φ ∧ IsFreeFor y x ψ := Iff.rfl
@[simp, grind =] lemma isFreeFor_box (y x : ℕ) (φ : PredicateFormula) :
    IsFreeFor y x (box φ) ↔ IsFreeFor y x φ := Iff.rfl
@[simp, grind =] lemma isFreeFor_all (y x z : ℕ) (φ : PredicateFormula) :
    IsFreeFor y x (all z φ) ↔ z = x ∨ ((z = y → x ∉ φ.freeVars) ∧ IsFreeFor y x φ) := Iff.rfl

/-- Every variable `x` is free for itself in any formula `φ`. -/
theorem isFreeFor_self (x : ℕ) (φ : PredicateFormula) : IsFreeFor x x φ := by
  induction φ with
  | atom _ _ | bot => trivial
  | imp _ _ ih₁ ih₂ => exact ⟨ih₁, ih₂⟩
  | box _ ih => exact ih
  | all z _ ih =>
    by_cases hzx : z = x
    · exact Or.inl hzx
    · exact Or.inr ⟨fun h ↦ absurd h hzx, ih⟩

/-- Capture-avoiding variable substitution replacing free occurrences of `x` by `y`. -/
def substVar (x y : ℕ) : PredicateFormula → PredicateFormula
  | .atom P args => .atom P (fun i ↦ if args i = x then y else args i)
  | .bot => .bot
  | .imp φ ψ => .imp (φ.substVar x y) (ψ.substVar x y)
  | .box φ => .box (φ.substVar x y)
  | .all z φ => if z = x then .all z φ else .all z (φ.substVar x y)

/-- Definitional expansion of `PredicateFormula.substVar`. -/
lemma substVar_def (x y : ℕ) (φ : PredicateFormula) : φ.substVar x y = match φ with
    | .atom P args => .atom P (fun i ↦ if args i = x then y else args i)
    | .bot => .bot
    | .imp ψ χ => .imp (ψ.substVar x y) (χ.substVar x y)
    | .box ψ => .box (ψ.substVar x y)
    | .all z ψ => if z = x then .all z ψ else .all z (ψ.substVar x y) := by cases φ <;> rfl

@[simp, grind =] lemma substVar_atom {k : ℕ} (x y P : ℕ) (args : Fin k → ℕ) :
    (atom P args).substVar x y = atom P (fun i ↦ if args i = x then y else args i) := rfl
@[simp, grind =] lemma substVar_bot (x y : ℕ) : bot.substVar x y = bot := rfl
@[simp, grind =] lemma substVar_imp (x y : ℕ) (φ ψ : PredicateFormula) :
    (φ.imp ψ).substVar x y = (φ.substVar x y).imp (ψ.substVar x y) := rfl
@[simp, grind =] lemma substVar_box (x y : ℕ) (φ : PredicateFormula) :
    (box φ).substVar x y = box (φ.substVar x y) := rfl
@[simp, grind =] lemma substVar_all (x y z : ℕ) (φ : PredicateFormula) :
    (all z φ).substVar x y = if z = x then all z φ else all z (φ.substVar x y) := rfl

/-- Substituting `x` for itself leaves every formula unchanged. -/
@[simp, grind =] theorem substVar_self (x : ℕ) (φ : PredicateFormula) :
    φ.substVar x x = φ := by
  induction φ with
  | atom P args =>
    simp only [substVar_atom]
    congr 1
    funext i
    split_ifs with h
    · exact h.symm
    · rfl
  | bot => rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ ih => simp [ih]
  | all z _ ih =>
    simp only [substVar_all]
    split_ifs
    · rfl
    · rw [ih]

end PredicateFormula

/-- Uniform instantiation of a propositional unimodal formula `UnimodalFormula ℕ` into
`PredicateFormula` along `σ : ℕ → PredicateFormula`. -/
def liftUnimodal (σ : ℕ → PredicateFormula) : UnimodalFormula ℕ → PredicateFormula
  | .var p => σ p
  | .bot => .bot
  | .imp φ ψ => (liftUnimodal σ φ).imp (liftUnimodal σ ψ)
  | .box φ => (liftUnimodal σ φ).box

/-- Definitional expansion of `liftUnimodal`. -/
lemma liftUnimodal_def (σ : ℕ → PredicateFormula) (φ : UnimodalFormula ℕ) :
    liftUnimodal σ φ = match φ with
      | .var p => σ p | .bot => .bot
      | .imp ψ χ => (liftUnimodal σ ψ).imp (liftUnimodal σ χ)
      | .box ψ => (liftUnimodal σ ψ).box := by cases φ <;> rfl

@[simp, grind =] lemma liftUnimodal_var (σ : ℕ → PredicateFormula) (p : ℕ) :
    liftUnimodal σ (.var p) = σ p := rfl
@[simp, grind =] lemma liftUnimodal_bot (σ : ℕ → PredicateFormula) :
    liftUnimodal σ .bot = .bot := rfl
@[simp, grind =] lemma liftUnimodal_imp (σ : ℕ → PredicateFormula) (φ ψ : UnimodalFormula ℕ) :
    liftUnimodal σ (.imp φ ψ) = (liftUnimodal σ φ).imp (liftUnimodal σ ψ) := rfl
@[simp, grind =] lemma liftUnimodal_box (σ : ℕ → PredicateFormula) (φ : UnimodalFormula ℕ) :
    liftUnimodal σ (.box φ) = (liftUnimodal σ φ).box := rfl
@[simp, grind =] lemma liftUnimodal_neg (σ : ℕ → PredicateFormula) (φ : UnimodalFormula ℕ) :
    liftUnimodal σ φ.neg = (liftUnimodal σ φ).neg := by
  rw [UnimodalFormula.neg_def, PredicateFormula.neg_def, liftUnimodal_imp, liftUnimodal_bot]
@[simp, grind =] lemma liftUnimodal_top (σ : ℕ → PredicateFormula) :
    liftUnimodal σ .top = PredicateFormula.top := by
  rw [UnimodalFormula.top_def, PredicateFormula.top_def, liftUnimodal_neg, liftUnimodal_bot]
@[simp, grind =] lemma liftUnimodal_or (σ : ℕ → PredicateFormula) (φ ψ : UnimodalFormula ℕ) :
    liftUnimodal σ (φ.or ψ) = (liftUnimodal σ φ).or (liftUnimodal σ ψ) := by
  rw [UnimodalFormula.or_def, PredicateFormula.or_def, liftUnimodal_imp, liftUnimodal_neg]
@[simp, grind =] lemma liftUnimodal_and (σ : ℕ → PredicateFormula) (φ ψ : UnimodalFormula ℕ) :
    liftUnimodal σ (φ.and ψ) = (liftUnimodal σ φ).and (liftUnimodal σ ψ) := by
  rw [UnimodalFormula.and_def, PredicateFormula.and_def, liftUnimodal_neg, liftUnimodal_imp,
    liftUnimodal_neg]
@[simp, grind =] lemma liftUnimodal_diamond (σ : ℕ → PredicateFormula) (φ : UnimodalFormula ℕ) :
    liftUnimodal σ φ.diamond = (liftUnimodal σ φ).dia := by
  rw [UnimodalFormula.diamond_def, PredicateFormula.dia_def, liftUnimodal_neg, liftUnimodal_box,
    liftUnimodal_neg]
@[simp, grind =] lemma liftUnimodal_subst (σ : ℕ → PredicateFormula)
    (τ : ℕ → UnimodalFormula ℕ) (φ : UnimodalFormula ℕ) :
    liftUnimodal σ (unimodalSubst τ φ) = liftUnimodal (fun p ↦ liftUnimodal σ (τ p)) φ := by
  induction φ <;> simp [*]

/-! ### First-Order Modal Hilbert Calculus and Predicate Modal Logics -/

/-- First-order normal modal Hilbert calculus `PredicateDerives Q φ` over extra axiom set
`Q : Set PredicateFormula`. -/
inductive PredicateDerives (Q : Set PredicateFormula) : PredicateFormula → Prop
  | ax {φ : PredicateFormula} (h : φ ∈ Q) : PredicateDerives Q φ
  | k (φ ψ : PredicateFormula) : PredicateDerives Q (φ.imp (ψ.imp φ))
  | s (φ ψ χ : PredicateFormula) :
      PredicateDerives Q ((φ.imp (ψ.imp χ)).imp ((φ.imp ψ).imp (φ.imp χ)))
  | dne (φ : PredicateFormula) : PredicateDerives Q (φ.neg.neg.imp φ)
  | modalK (φ ψ : PredicateFormula) :
      PredicateDerives Q ((PredicateFormula.box (φ.imp ψ)).imp
        ((PredicateFormula.box φ).imp (PredicateFormula.box ψ)))
  | allDist (x : ℕ) (φ ψ : PredicateFormula) :
      PredicateDerives Q ((PredicateFormula.all x (φ.imp ψ)).imp
        ((PredicateFormula.all x φ).imp (PredicateFormula.all x ψ)))
  | allVac (x : ℕ) (φ : PredicateFormula) (hx : x ∉ φ.freeVars) :
      PredicateDerives Q (φ.imp (PredicateFormula.all x φ))
  | allInst (x y : ℕ) (φ : PredicateFormula) (hfree : PredicateFormula.IsFreeFor y x φ) :
      PredicateDerives Q ((PredicateFormula.all x φ).imp (φ.substVar x y))
  | mp {φ ψ : PredicateFormula} :
      PredicateDerives Q (φ.imp ψ) → PredicateDerives Q φ → PredicateDerives Q ψ
  | nec {φ : PredicateFormula} : PredicateDerives Q φ → PredicateDerives Q (PredicateFormula.box φ)
  | gen (x : ℕ) {φ : PredicateFormula} :
      PredicateDerives Q φ → PredicateDerives Q (PredicateFormula.all x φ)

/-- The predicate modal logic generated by an axiom set `Q : Set PredicateFormula`. -/
def PredicateLogic (Q : Set PredicateFormula) : Set PredicateFormula := {φ | PredicateDerives Q φ}
/-- Definitional expansion of `PredicateLogic`. -/
lemma predicateLogic_def (Q : Set PredicateFormula) :
    PredicateLogic Q = {φ | PredicateDerives Q φ} := rfl
@[simp, grind =] lemma mem_predicateLogic_iff {Q : Set PredicateFormula} {φ : PredicateFormula} :
    φ ∈ PredicateLogic Q ↔ PredicateDerives Q φ := Iff.rfl

/-- All first-order substitution instances of a propositional unimodal logic `L`. -/
def predInstances (L : Set (UnimodalFormula ℕ)) : Set PredicateFormula :=
  {ψ | ∃ α ∈ L, ∃ σ : ℕ → PredicateFormula, ψ = liftUnimodal σ α}
/-- Definitional expansion of `predInstances`. -/
lemma predInstances_def (L : Set (UnimodalFormula ℕ)) :
    predInstances L = {ψ | ∃ α ∈ L, ∃ σ : ℕ → PredicateFormula, ψ = liftUnimodal σ α} := rfl
@[simp, grind =] lemma mem_predInstances_iff {L : Set (UnimodalFormula ℕ)} {ψ : PredicateFormula} :
    ψ ∈ predInstances L ↔ ∃ α ∈ L, ∃ σ : ℕ → PredicateFormula, ψ = liftUnimodal σ α := Iff.rfl

/-- First-order Barcan axiom schema $\forall x\, \Box \varphi \to \Box \forall x\, \varphi$. -/
def predBarcanSchema : Set PredicateFormula :=
  {ψ | ∃ (x : ℕ) (φ : PredicateFormula),
    ψ = (PredicateFormula.all x φ.box).imp (PredicateFormula.all x φ).box}
/-- Definitional expansion of `predBarcanSchema`. -/
lemma predBarcanSchema_def :
    predBarcanSchema = {ψ | ∃ (x : ℕ) (φ : PredicateFormula),
      ψ = (PredicateFormula.all x φ.box).imp (PredicateFormula.all x φ).box} := rfl
@[simp, grind =] lemma mem_predBarcanSchema_iff {ψ : PredicateFormula} :
    ψ ∈ predBarcanSchema ↔ ∃ (x : ℕ) (φ : PredicateFormula),
      ψ = (PredicateFormula.all x φ.box).imp (PredicateFormula.all x φ).box := Iff.rfl

/-- Gödel translation of the predicate Casari schema:
$\Box \forall x\,(\Box(\Box \varphi \to \Box \forall x\, \varphi) \to \Box \forall x\, \varphi)
  \to \Box \forall x\, \varphi$. -/
def predCasariSchema : Set PredicateFormula :=
  {ψ | ∃ (x : ℕ) (φ : PredicateFormula),
    ψ = (PredicateFormula.box (PredicateFormula.all x
      ((PredicateFormula.box ((PredicateFormula.box φ).imp
        (PredicateFormula.box (PredicateFormula.all x φ)))).imp
      (PredicateFormula.box (PredicateFormula.all x φ))))).imp
      (PredicateFormula.box (PredicateFormula.all x φ))}
/-- Definitional expansion of `predCasariSchema`. -/
lemma predCasariSchema_def :
    predCasariSchema = {ψ | ∃ (x : ℕ) (φ : PredicateFormula),
      ψ = (PredicateFormula.box (PredicateFormula.all x
        ((PredicateFormula.box ((PredicateFormula.box φ).imp
          (PredicateFormula.box (PredicateFormula.all x φ)))).imp
        (PredicateFormula.box (PredicateFormula.all x φ))))).imp
        (PredicateFormula.box (PredicateFormula.all x φ))} := rfl
@[simp, grind =] lemma mem_predCasariSchema_iff {ψ : PredicateFormula} :
    ψ ∈ predCasariSchema ↔ ∃ (x : ℕ) (φ : PredicateFormula),
      ψ = (PredicateFormula.box (PredicateFormula.all x
        ((PredicateFormula.box ((PredicateFormula.box φ).imp
          (PredicateFormula.box (PredicateFormula.all x φ)))).imp
        (PredicateFormula.box (PredicateFormula.all x φ))))).imp
        (PredicateFormula.box (PredicateFormula.all x φ)) := Iff.rfl

/-- Minimal Barcan predicate modal extension $\mathbf{QLB}$ of a unimodal logic `L`. -/
def QBarcanLogic (L : Set (UnimodalFormula ℕ)) : Set PredicateFormula :=
  PredicateLogic (predInstances L ∪ predBarcanSchema)
/-- Definitional expansion of `QBarcanLogic`. -/
lemma qBarcanLogic_def (L : Set (UnimodalFormula ℕ)) :
    QBarcanLogic L = PredicateLogic (predInstances L ∪ predBarcanSchema) := rfl

/-- Predicate logic $\mathbf{Q}^+\mathbf{GrzB} = \mathbf{QGrzB} + \text{Casari}$. -/
def QPlusGrzB : Set PredicateFormula :=
  PredicateLogic (predInstances (UnimodalLogic GrzAxioms) ∪ predBarcanSchema ∪ predCasariSchema)
/-- Definitional expansion of `QPlusGrzB`. -/
lemma qPlusGrzB_def : QPlusGrzB =
    PredicateLogic (predInstances (UnimodalLogic GrzAxioms) ∪
      predBarcanSchema ∪ predCasariSchema) := rfl

/-- Predicate logic $\mathbf{QGLB}$. -/
def QGLB : Set PredicateFormula := QBarcanLogic (UnimodalLogic GLAxioms)
/-- Definitional expansion of `QGLB`. -/
lemma qGLB_def : QGLB = QBarcanLogic (UnimodalLogic GLAxioms) := rfl

/-- Bounded-depth predicate logic $\mathbf{Q}^+\mathbf{GrzB}[n]$. -/
def QPlusGrzBDepth (n : ℕ) : Set PredicateFormula :=
  PredicateLogic (predInstances (UnimodalLogic (unimodalWithDepth GrzAxioms n)) ∪
    predBarcanSchema ∪ predCasariSchema)
/-- Definitional expansion of `QPlusGrzBDepth`. -/
lemma qPlusGrzBDepth_def (n : ℕ) : QPlusGrzBDepth n =
    PredicateLogic (predInstances (UnimodalLogic (unimodalWithDepth GrzAxioms n)) ∪
      predBarcanSchema ∪ predCasariSchema) := rfl

/-- Bounded-depth predicate logic $\mathbf{QGLB}[n]$. -/
def QGLBDepth (n : ℕ) : Set PredicateFormula :=
  QBarcanLogic (UnimodalLogic (unimodalWithDepth GLAxioms n))
/-- Definitional expansion of `QGLBDepth`. -/
lemma qGLBDepth_def (n : ℕ) :
    QGLBDepth n = QBarcanLogic (UnimodalLogic (unimodalWithDepth GLAxioms n)) := rfl

/-! ### Derived Rules in `PredicateDerives` -/

section PredicateDerivedRules

private def pEnv2 {α : Type*} (x y : α) : Fin 2 → α | 0 => x | 1 => y

private def propToPred {α : Type*} (env : α → PredicateFormula) : PropForm α → PredicateFormula
  | .var a => env a
  | .bot => .bot
  | .imp φ ψ => (propToPred env φ).imp (propToPred env ψ)

private lemma propToPred_neg {α : Type*} (env : α → PredicateFormula) (φ : PropForm α) :
    propToPred env φ.neg = (propToPred env φ).neg := by
  rw [PropForm.neg_def, PredicateFormula.neg_def]; rfl

private lemma predDerives_propToPred {Q : Set PredicateFormula} {α : Type*}
    (env : α → PredicateFormula) {p : PropForm α} (d : HilbertDeriv ∅ p) :
    PredicateDerives Q (propToPred env p) := by
  induction d with
  | ax h => exact False.elim h
  | k _ _ => exact .k _ _
  | s _ _ _ => exact .s _ _ _
  | dne _ => exact .dne _
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂

private lemma pred_taut2 {Q : Set PredicateFormula} (φ ψ : PredicateFormula)
    (p : PropForm (Fin 2)) (h : ∀ a b : Bool, p.eval (pEnv2 a b) = true) :
    PredicateDerives Q (propToPred (pEnv2 φ ψ) p) := by
  have hall : ∀ v : Fin 2 → Bool, p.eval v = true := fun v ↦ by
    rw [show v = pEnv2 (v 0) (v 1) from funext fun | 0 => rfl | 1 => rfl]
    exact h (v 0) (v 1)
  obtain ⟨d⟩ := (PropForm.hilbertProves_iff_semanticEntails ∅ p).mpr
    (PropForm.semanticEntails_iff.mpr fun v _ ↦ hall v)
  exact predDerives_propToPred (pEnv2 φ ψ) d

namespace PredicateDerives

/-- Replacing axioms by derivable formulas is admissible in `PredicateDerives`. -/
theorem of_ax_derives {Q₁ Q₂ : Set PredicateFormula} (h : ∀ ψ ∈ Q₁, PredicateDerives Q₂ ψ)
    {φ : PredicateFormula} (hd : PredicateDerives Q₁ φ) : PredicateDerives Q₂ φ := by
  induction hd with
  | ax ha => exact h _ ha
  | k φ ψ => exact .k φ ψ
  | s φ ψ χ => exact .s φ ψ χ
  | dne φ => exact .dne φ
  | modalK φ ψ => exact .modalK φ ψ
  | allDist x φ ψ => exact .allDist x φ ψ
  | allVac x φ hx => exact .allVac x φ hx
  | allInst x y φ hf => exact .allInst x y φ hf
  | mp _ _ ih₁ ih₂ => exact .mp ih₁ ih₂
  | nec _ ih => exact .nec ih
  | gen x _ ih => exact .gen x ih

/-- Monotonicity of `PredicateDerives` under inclusion of axiom sets. -/
theorem mono {Q₁ Q₂ : Set PredicateFormula} (h : Q₁ ⊆ Q₂) {φ : PredicateFormula}
    (hd : PredicateDerives Q₁ φ) : PredicateDerives Q₂ φ :=
  of_ax_derives (fun _ ha ↦ .ax (h ha)) hd

/-- Transitivity of implication in `PredicateDerives`. -/
theorem imp_trans {Q : Set PredicateFormula} {φ ψ χ : PredicateFormula}
    (h₁ : PredicateDerives Q (φ.imp ψ)) (h₂ : PredicateDerives Q (ψ.imp χ)) :
    PredicateDerives Q (φ.imp χ) :=
  .mp (.mp (.s φ ψ χ) (.mp (.k (ψ.imp χ) φ) h₂)) h₁

/-- Contraposition rule in `PredicateDerives`. -/
theorem contrapose {Q : Set PredicateFormula} {φ ψ : PredicateFormula}
    (h : PredicateDerives Q (φ.imp ψ)) : PredicateDerives Q (ψ.neg.imp φ.neg) :=
  .mp (by
    simpa [pEnv2, propToPred, propToPred_neg] using
      pred_taut2 (Q := Q) φ ψ
        (((PropForm.var (0 : Fin 2)).imp (PropForm.var 1)).imp
          ((PropForm.var 1).neg.imp (PropForm.var 0).neg))
        (by decide)) h

/-- Double-negation introduction in `PredicateDerives`. -/
theorem dni {Q : Set PredicateFormula} (φ : PredicateFormula) :
    PredicateDerives Q (φ.imp φ.neg.neg) := by
  simpa [pEnv2, propToPred, propToPred_neg] using
    pred_taut2 (Q := Q) φ φ ((PropForm.var (0 : Fin 2)).imp (PropForm.var 0).neg.neg) (by decide)

/-- Monotonicity of `box` in `PredicateDerives`. -/
theorem box_mono {Q : Set PredicateFormula} {φ ψ : PredicateFormula}
    (h : PredicateDerives Q (φ.imp ψ)) : PredicateDerives Q (φ.box.imp ψ.box) :=
  .mp (.modalK φ ψ) (.nec h)

/-- Monotonicity of `all x` in `PredicateDerives`. -/
theorem all_mono {Q : Set PredicateFormula} (x : ℕ) {φ ψ : PredicateFormula}
    (h : PredicateDerives Q (φ.imp ψ)) :
    PredicateDerives Q ((PredicateFormula.all x φ).imp (PredicateFormula.all x ψ)) :=
  .mp (.allDist x φ ψ) (.gen x h)

/-- Self-instantiation $\forall x\, \varphi \to \varphi$ in `PredicateDerives`. -/
theorem all_inst_self {Q : Set PredicateFormula} (x : ℕ) (φ : PredicateFormula) :
    PredicateDerives Q ((PredicateFormula.all x φ).imp φ) := by
  simpa [PredicateFormula.substVar_self] using
    (PredicateDerives.allInst (Q := Q) x x φ (PredicateFormula.isFreeFor_self x φ))

/-- Converse Barcan formula $\Box \forall x\, \varphi \to \forall x\, \Box \varphi$ is provable
in minimal first-order modal logic. -/
theorem converse_barcan {Q : Set PredicateFormula} (x : ℕ) (φ : PredicateFormula) :
    PredicateDerives Q ((PredicateFormula.all x φ).box.imp (PredicateFormula.all x φ.box)) := by
  have h1 : PredicateDerives Q ((PredicateFormula.all x φ).box.imp φ.box) :=
    box_mono (all_inst_self x φ)
  have h2 : PredicateDerives Q ((PredicateFormula.all x (PredicateFormula.all x φ).box).imp
      (PredicateFormula.all x φ.box)) := all_mono x h1
  have hx : x ∉ (PredicateFormula.all x φ).box.freeVars := by simp
  exact imp_trans (.allVac x _ hx) h2

/-- Existential-diamond form of converse Barcan:
$\exists x\, \Diamond \varphi \to \Diamond \exists x\, \varphi$. -/
theorem ex_dia_imp_dia_ex {Q : Set PredicateFormula} (x : ℕ) (φ : PredicateFormula) :
    PredicateDerives Q ((φ.dia.ex x).imp ((φ.ex x).dia)) := by
  rw [PredicateFormula.ex_def, PredicateFormula.dia_def, PredicateFormula.ex_def,
    PredicateFormula.dia_def]
  have h1 : PredicateDerives Q ((PredicateFormula.all x φ.neg).box.imp
      (PredicateFormula.all x φ.neg.box)) := converse_barcan x φ.neg
  have h2 : PredicateDerives Q ((PredicateFormula.all x φ.neg).neg.neg.box.imp
      (PredicateFormula.all x φ.neg).box) := box_mono (.dne _)
  have h3 : PredicateDerives Q ((PredicateFormula.all x φ.neg.box).imp
      (PredicateFormula.all x φ.neg.box.neg.neg)) := all_mono x (dni _)
  exact contrapose (imp_trans (imp_trans h2 h1) h3)

/-- Existential-diamond form of Barcan:
$\Diamond \exists x\, \varphi \to \exists x\, \Diamond \varphi$, derived from `predBarcanSchema`. -/
theorem dia_ex_imp_ex_dia {Q : Set PredicateFormula} (hB : predBarcanSchema ⊆ Q)
    (x : ℕ) (φ : PredicateFormula) :
    PredicateDerives Q (((φ.ex x).dia).imp (φ.dia.ex x)) := by
  rw [PredicateFormula.ex_def, PredicateFormula.dia_def, PredicateFormula.ex_def,
    PredicateFormula.dia_def]
  have hbarc : PredicateDerives Q
      ((PredicateFormula.all x φ.neg.box).imp (PredicateFormula.all x φ.neg).box) :=
    .ax (hB ⟨x, φ.neg, rfl⟩)
  have h1 : PredicateDerives Q ((PredicateFormula.all x φ.neg.box.neg.neg).imp
      (PredicateFormula.all x φ.neg.box)) := all_mono x (.dne _)
  have h2 : PredicateDerives Q ((PredicateFormula.all x φ.neg).box.imp
      (PredicateFormula.all x φ.neg).neg.neg.box) := box_mono (dni _)
  exact contrapose (imp_trans (imp_trans h1 hbarc) h2)

end PredicateDerives

end PredicateDerivedRules

/-! ### Wajsberg Translation and One-Variable Fragment -/

/-- Wajsberg translation sending a bimodal monadic formula in $\mathcal{L}_{\Diamond\exists}$ to
a one-variable first-order modal formula with free variable `0` and unary predicates `P_p(v_0)`. -/
def wajsbergTrans : Formula ℕ → PredicateFormula
  | .var p => .atom (k := 1) p (fun _ ↦ 0)
  | .bot => .bot
  | .imp φ ψ => (wajsbergTrans φ).imp (wajsbergTrans ψ)
  | .box φ => (wajsbergTrans φ).box
  | .all φ => PredicateFormula.all 0 (wajsbergTrans φ)

/-- Definitional expansion of `wajsbergTrans`. -/
lemma wajsbergTrans_def (φ : Formula ℕ) : wajsbergTrans φ = match φ with
    | .var p => .atom (k := 1) p (fun _ ↦ 0)
    | .bot => .bot
    | .imp ψ χ => (wajsbergTrans ψ).imp (wajsbergTrans χ)
    | .box ψ => (wajsbergTrans ψ).box
    | .all ψ => PredicateFormula.all 0 (wajsbergTrans ψ) := by cases φ <;> rfl

@[simp, grind =] lemma wajsbergTrans_var (p : ℕ) :
    wajsbergTrans (.var p) = .atom (k := 1) p (fun _ ↦ 0) := rfl
@[simp, grind =] lemma wajsbergTrans_bot : wajsbergTrans .bot = .bot := rfl
@[simp, grind =] lemma wajsbergTrans_imp (φ ψ : Formula ℕ) :
    wajsbergTrans (φ.imp ψ) = (wajsbergTrans φ).imp (wajsbergTrans ψ) := rfl
@[simp, grind =] lemma wajsbergTrans_box (φ : Formula ℕ) :
    wajsbergTrans φ.box = (wajsbergTrans φ).box := rfl
@[simp, grind =] lemma wajsbergTrans_all (φ : Formula ℕ) :
    wajsbergTrans φ.all = PredicateFormula.all 0 (wajsbergTrans φ) := rfl
@[simp, grind =] lemma wajsbergTrans_neg (φ : Formula ℕ) :
    wajsbergTrans φ.neg = (wajsbergTrans φ).neg := rfl
@[simp, grind =] lemma wajsbergTrans_top : wajsbergTrans Formula.top = PredicateFormula.top := rfl
@[simp, grind =] lemma wajsbergTrans_or (φ ψ : Formula ℕ) :
    wajsbergTrans (φ.or ψ) = (wajsbergTrans φ).or (wajsbergTrans ψ) := rfl
@[simp, grind =] lemma wajsbergTrans_and (φ ψ : Formula ℕ) :
    wajsbergTrans (φ.and ψ) = (wajsbergTrans φ).and (wajsbergTrans ψ) := rfl
@[simp, grind =] lemma wajsbergTrans_iff (φ ψ : Formula ℕ) :
    wajsbergTrans (φ.iff ψ) = (wajsbergTrans φ).iff (wajsbergTrans ψ) := rfl
@[simp, grind =] lemma wajsbergTrans_dia (φ : Formula ℕ) :
    wajsbergTrans φ.dia = (wajsbergTrans φ).dia := rfl
@[simp, grind =] lemma wajsbergTrans_ex (φ : Formula ℕ) :
    wajsbergTrans φ.ex = (wajsbergTrans φ).ex 0 := rfl

/-- Every Wajsberg-translated formula has free variables contained in `{0}`. -/
theorem freeVars_wajsbergTrans_subset (φ : Formula ℕ) : (wajsbergTrans φ).freeVars ⊆ {0} := by
  induction φ with
  | var p =>
    intro x hx
    simp only [wajsbergTrans_var, PredicateFormula.freeVars_atom, Finset.mem_image,
      Finset.mem_univ, true_and] at hx
    obtain ⟨_, rfl⟩ := hx
    simp
  | bot => simp
  | imp _ _ ih₁ ih₂ =>
    simp only [wajsbergTrans_imp, PredicateFormula.freeVars_imp, Finset.union_subset_iff]
    exact ⟨ih₁, ih₂⟩
  | box _ ih => simpa using ih
  | all _ ih =>
    intro x hx
    simp only [wajsbergTrans_all, PredicateFormula.freeVars_all, Finset.mem_erase] at hx
    exact ih hx.2

/-- Translating a substituted `toMonadicBox` formula yields a `liftUnimodal` instance. -/
theorem wajsbergTrans_subst_toMonadicBox (σ : ℕ → Formula ℕ) (α : UnimodalFormula ℕ) :
    wajsbergTrans ((toMonadicBox α).subst σ) = liftUnimodal (fun p ↦ wajsbergTrans (σ p)) α := by
  induction α with
  | var p => rfl
  | bot => rfl
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
  | box _ ih => simp [ih]

/-- General preservation theorem: if `Q` contains `predBarcanSchema` and the Wajsberg translations
of all substitution instances of `A` are derivable from `Q`, then `wajsbergTrans` maps every
`Derives A`-theorem into `PredicateLogic Q`. -/
theorem wajsbergTrans_mem_qBarcan_of_derives {A : Set (Formula ℕ)} {Q : Set PredicateFormula}
    (hAx : ∀ α ∈ A, ∀ σ : ℕ → Formula ℕ, PredicateDerives Q (wajsbergTrans (α.subst σ)))
    {φ : Formula ℕ} (hd : Derives A φ) :
    ∀ σ : ℕ → Formula ℕ, PredicateDerives Q (wajsbergTrans (φ.subst σ)) := by
  induction hd with
  | ax ha => exact hAx _ ha
  | k _ _ => intro _; exact .k _ _
  | s _ _ _ => intro _; exact .s _ _ _
  | dne _ => intro _; exact .dne _
  | boxK _ _ => intro _; exact .modalK _ _
  | allK _ _ => intro _; exact .allDist 0 _ _
  | mp _ _ ih₁ ih₂ => intro σ; exact .mp (ih₁ σ) (ih₂ σ)
  | subst τ _ ih =>
    intro σ
    simpa [Formula.subst_comp] using ih (fun p ↦ (τ p).subst σ)
  | necBox _ ih => intro σ; exact .nec (ih σ)
  | necAll _ ih => intro σ; exact .gen 0 (ih σ)

private lemma wajsbergTrans_mkbAxioms_derives {Q : Set PredicateFormula}
    (hB : predBarcanSchema ⊆ Q) {α : Formula ℕ} (hα : α ∈ MKBAxioms) (σ : ℕ → Formula ℕ) :
    PredicateDerives Q (wajsbergTrans (α.subst σ)) := by
  simp only [MKBAxioms_def, MKAxioms_def, S5AllAxioms_def, Set.mem_union, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hα
  rcases hα with ((rfl | rfl | rfl) | rfl) | rfl
  · rw [axS5T_def]
    exact PredicateDerives.all_inst_self 0 (wajsbergTrans (σ 0))
  · rw [axS54_def]
    exact .allVac 0 (PredicateFormula.all 0 (wajsbergTrans (σ 0))) (by simp)
  · rw [axS55_def]
    exact .allVac 0 ((wajsbergTrans (σ 0)).ex 0) (by simp)
  · rw [comL_def]
    exact PredicateDerives.ex_dia_imp_dia_ex 0 (wajsbergTrans (σ 0))
  · rw [comR_def]
    exact PredicateDerives.dia_ex_imp_ex_dia hB 0 (wajsbergTrans (σ 0))

/-- Wajsberg translation maps every theorem of $\mathbf{M}^+\mathbf{GrzB}$ into
$\mathbf{Q}^+\mathbf{GrzB}$. -/
theorem wajsbergTrans_mem_qPlusGrzB_of_derives {φ : Formula ℕ}
    (h : Derives MPlusGrzBAxioms φ) : wajsbergTrans φ ∈ QPlusGrzB := by
  rw [qPlusGrzB_def, mem_predicateLogic_iff]
  have hSubst := wajsbergTrans_mem_qBarcan_of_derives (A := MPlusGrzBAxioms)
    (Q := predInstances (UnimodalLogic GrzAxioms) ∪ predBarcanSchema ∪ predCasariSchema)
    (fun α hα σ ↦ ?_) h Formula.var
  · simpa [Formula.subst_var_id] using hSubst
  · rcases hα with rfl | (rfl | hMKB)
    · rw [casariFormula_def]
      exact .ax (Or.inr ⟨0, wajsbergTrans (σ 0), rfl⟩)
    · rw [← toMonadicBox_uAxGrz, wajsbergTrans_subst_toMonadicBox]
      exact .ax (Or.inl (Or.inl ⟨uAxGrz 0, .ax (by simp [GrzAxioms_def]),
        fun p ↦ wajsbergTrans (σ p), rfl⟩))
    · exact wajsbergTrans_mkbAxioms_derives
        (Set.subset_union_right.trans Set.subset_union_left) hMKB σ

/-- Wajsberg translation maps every theorem of $\mathbf{MGLB}$ into $\mathbf{QGLB}$. -/
theorem wajsbergTrans_mem_qGLB_of_derives {φ : Formula ℕ}
    (h : Derives MGLBAxioms φ) : wajsbergTrans φ ∈ QGLB := by
  rw [qGLB_def, qBarcanLogic_def, mem_predicateLogic_iff]
  have hSubst := wajsbergTrans_mem_qBarcan_of_derives (A := MGLBAxioms)
    (Q := predInstances (UnimodalLogic GLAxioms) ∪ predBarcanSchema)
    (fun α hα σ ↦ ?_) h Formula.var
  · simpa [Formula.subst_var_id] using hSubst
  · rcases hα with rfl | hMKB
    · rw [← toMonadicBox_uAxGL, wajsbergTrans_subst_toMonadicBox]
      exact .ax (Or.inl ⟨uAxGL 0, .ax (by simp [GLAxioms_def]),
        fun p ↦ wajsbergTrans (σ p), rfl⟩)
    · exact wajsbergTrans_mkbAxioms_derives Set.subset_union_right hMKB σ

/-- Wajsberg translation maps every theorem of $\mathbf{M}^+\mathbf{GrzB}[n]$ into
$\mathbf{Q}^+\mathbf{GrzB}[n]$. -/
theorem wajsbergTrans_mem_qPlusGrzBDepth_of_derives {n : ℕ} {φ : Formula ℕ}
    (h : Derives (withDepth MPlusGrzBAxioms n) φ) : wajsbergTrans φ ∈ QPlusGrzBDepth n := by
  rw [qPlusGrzBDepth_def, mem_predicateLogic_iff]
  have hSubst := wajsbergTrans_mem_qBarcan_of_derives (A := withDepth MPlusGrzBAxioms n)
    (Q := predInstances (UnimodalLogic (unimodalWithDepth GrzAxioms n)) ∪
      predBarcanSchema ∪ predCasariSchema)
    (fun α hα σ ↦ ?_) h Formula.var
  · simpa [Formula.subst_var_id] using hSubst
  · rcases hα with (rfl | (rfl | hMKB)) | rfl
    · rw [casariFormula_def]
      exact .ax (Or.inr ⟨0, wajsbergTrans (σ 0), rfl⟩)
    · rw [← toMonadicBox_uAxGrz, wajsbergTrans_subst_toMonadicBox]
      exact .ax (Or.inl (Or.inl ⟨uAxGrz 0, .ax (Or.inl (by simp [GrzAxioms_def])),
        fun p ↦ wajsbergTrans (σ p), rfl⟩))
    · exact wajsbergTrans_mkbAxioms_derives
        (Set.subset_union_right.trans Set.subset_union_left) hMKB σ
    · rw [← toMonadicBox_unimodalBd, wajsbergTrans_subst_toMonadicBox]
      exact .ax (Or.inl (Or.inl ⟨unimodalBd n, .ax (Or.inr rfl),
        fun p ↦ wajsbergTrans (σ p), rfl⟩))

/-- Wajsberg translation maps every theorem of $\mathbf{MGLB}[n]$ into $\mathbf{QGLB}[n]$. -/
theorem wajsbergTrans_mem_qGLBDepth_of_derives {n : ℕ} {φ : Formula ℕ}
    (h : Derives (withDepth MGLBAxioms n) φ) : wajsbergTrans φ ∈ QGLBDepth n := by
  rw [qGLBDepth_def, qBarcanLogic_def, mem_predicateLogic_iff]
  have hSubst := wajsbergTrans_mem_qBarcan_of_derives (A := withDepth MGLBAxioms n)
    (Q := predInstances (UnimodalLogic (unimodalWithDepth GLAxioms n)) ∪ predBarcanSchema)
    (fun α hα σ ↦ ?_) h Formula.var
  · simpa [Formula.subst_var_id] using hSubst
  · rcases hα with (rfl | hMKB) | rfl
    · rw [← toMonadicBox_uAxGL, wajsbergTrans_subst_toMonadicBox]
      exact .ax (Or.inl ⟨uAxGL 0, .ax (Or.inl (by simp [GLAxioms_def])),
        fun p ↦ wajsbergTrans (σ p), rfl⟩)
    · exact wajsbergTrans_mkbAxioms_derives Set.subset_union_right hMKB σ
    · rw [← toMonadicBox_unimodalBd, wajsbergTrans_subst_toMonadicBox]
      exact .ax (Or.inl ⟨unimodalBd n, .ax (Or.inr rfl),
        fun p ↦ wajsbergTrans (σ p), rfl⟩)

/-- A monadic modal logic `M` axiomatizes the one-variable fragment of a predicate modal logic `Q`
if $\varphi \in M \iff \varphi^t \in Q$ for every $\mathcal{L}_{\Diamond\exists}$-formula $\varphi$.
-/
def AxiomatizesOneVarFragment (M : Set (Formula ℕ)) (Q : Set PredicateFormula) : Prop :=
  ∀ φ : Formula ℕ, φ ∈ M ↔ wajsbergTrans φ ∈ Q
/-- Definitional expansion of `AxiomatizesOneVarFragment`. -/
lemma axiomatizesOneVarFragment_def (M : Set (Formula ℕ)) (Q : Set PredicateFormula) :
    AxiomatizesOneVarFragment M Q = ∀ φ : Formula ℕ, φ ∈ M ↔ wajsbergTrans φ ∈ Q := rfl
/-- Unfolding characterization of `AxiomatizesOneVarFragment`. -/
theorem axiomatizesOneVarFragment_iff {M : Set (Formula ℕ)} {Q : Set PredicateFormula} :
    AxiomatizesOneVarFragment M Q ↔ ∀ φ : Formula ℕ, φ ∈ M ↔ wajsbergTrans φ ∈ Q := Iff.rfl

/-! ### Kripke Bundle Semantics and Equation `(*)` -/

/-- Interpretation of predicate symbols of all arities `k` over fibers of a Kripke bundle `B`. -/
def BundleValuation (B : KripkeBundle.{u, v}) : Type (max u v) :=
  ∀ (k : ℕ) (_P : ℕ) (w : B.base.World), (Fin k → {a : B.total.World // B.proj a = w}) → Prop

/-- Satisfaction of a first-order modal formula at a base world `w` and fiber assignment `ρ`
in a Kripke bundle `(B, V)`. -/
def SatisfiesBundle (B : KripkeBundle.{u, v}) (V : BundleValuation B) :
    ∀ (w : B.base.World), (ℕ → {a : B.total.World // B.proj a = w}) → PredicateFormula → Prop
  | w, ρ, .atom P args => V _ P w (fun i ↦ ρ (args i))
  | _, _, .bot => False
  | w, ρ, .imp φ ψ => SatisfiesBundle B V w ρ φ → SatisfiesBundle B V w ρ ψ
  | w, ρ, .all x φ =>
      ∀ d : {a : B.total.World // B.proj a = w}, SatisfiesBundle B V w (Function.update ρ x d) φ
  | w, ρ, .box φ =>
      ∀ (w' : B.base.World), B.base.rel w w' →
        ∀ (ρ' : ℕ → {a : B.total.World // B.proj a = w'}),
          (∀ i : ℕ, B.total.rel (ρ i).1 (ρ' i).1) → SatisfiesBundle B V w' ρ' φ

/-- Definitional case-split equation for `SatisfiesBundle`. -/
lemma satisfiesBundle_def (B : KripkeBundle.{u, v}) (V : BundleValuation B) (w : B.base.World)
    (ρ : ℕ → {a : B.total.World // B.proj a = w}) (φ : PredicateFormula) :
    SatisfiesBundle B V w ρ φ = match φ with
      | .atom P args => V _ P w (fun i ↦ ρ (args i))
      | .bot => False
      | .imp ψ χ => SatisfiesBundle B V w ρ ψ → SatisfiesBundle B V w ρ χ
      | .all x ψ =>
          ∀ d : {a : B.total.World // B.proj a = w},
            SatisfiesBundle B V w (Function.update ρ x d) ψ
      | .box ψ =>
          ∀ (w' : B.base.World), B.base.rel w w' →
            ∀ (ρ' : ℕ → {a : B.total.World // B.proj a = w'}),
              (∀ i : ℕ, B.total.rel (ρ i).1 (ρ' i).1) → SatisfiesBundle B V w' ρ' ψ := by
  cases φ <;> rfl

@[simp, grind =] lemma satisfiesBundle_atom {k : ℕ} (B : KripkeBundle.{u, v})
    (V : BundleValuation B) (w : B.base.World) (ρ : ℕ → {a : B.total.World // B.proj a = w})
    (P : ℕ) (args : Fin k → ℕ) :
    SatisfiesBundle B V w ρ (.atom P args) ↔ V k P w (fun i ↦ ρ (args i)) := Iff.rfl
@[simp] lemma satisfiesBundle_bot (B : KripkeBundle.{u, v}) (V : BundleValuation B)
    (w : B.base.World) (ρ : ℕ → {a : B.total.World // B.proj a = w}) :
    ¬ SatisfiesBundle B V w ρ .bot := id
@[simp, grind =] lemma satisfiesBundle_imp (B : KripkeBundle.{u, v}) (V : BundleValuation B)
    (w : B.base.World) (ρ : ℕ → {a : B.total.World // B.proj a = w}) (φ ψ : PredicateFormula) :
    SatisfiesBundle B V w ρ (φ.imp ψ) ↔
      (SatisfiesBundle B V w ρ φ → SatisfiesBundle B V w ρ ψ) := Iff.rfl
@[simp, grind =] lemma satisfiesBundle_all (B : KripkeBundle.{u, v}) (V : BundleValuation B)
    (w : B.base.World) (ρ : ℕ → {a : B.total.World // B.proj a = w}) (x : ℕ)
    (φ : PredicateFormula) :
    SatisfiesBundle B V w ρ (.all x φ) ↔
      ∀ d : {a : B.total.World // B.proj a = w},
        SatisfiesBundle B V w (Function.update ρ x d) φ := Iff.rfl
@[simp, grind =] lemma satisfiesBundle_box (B : KripkeBundle.{u, v}) (V : BundleValuation B)
    (w : B.base.World) (ρ : ℕ → {a : B.total.World // B.proj a = w}) (φ : PredicateFormula) :
    SatisfiesBundle B V w ρ (.box φ) ↔
      ∀ (w' : B.base.World), B.base.rel w w' →
        ∀ (ρ' : ℕ → {a : B.total.World // B.proj a = w'}),
          (∀ i : ℕ, B.total.rel (ρ i).1 (ρ' i).1) → SatisfiesBundle B V w' ρ' φ := Iff.rfl

/-- Validity of a first-order modal formula on a Kripke bundle `B`. -/
def ValidOnBundle (B : KripkeBundle.{u, v}) (φ : PredicateFormula) : Prop :=
  ∀ (V : BundleValuation B) (w : B.base.World)
    (ρ : ℕ → {a : B.total.World // B.proj a = w}), SatisfiesBundle B V w ρ φ
/-- Definitional expansion of `ValidOnBundle`. -/
lemma validOnBundle_def (B : KripkeBundle.{u, v}) (φ : PredicateFormula) :
    ValidOnBundle B φ = ∀ (V : BundleValuation B) (w : B.base.World)
      (ρ : ℕ → {a : B.total.World // B.proj a = w}), SatisfiesBundle B V w ρ φ := rfl
@[simp, grind =] theorem validOnBundle_iff {B : KripkeBundle.{u, v}} {φ : PredicateFormula} :
    ValidOnBundle B φ ↔ ∀ (V : BundleValuation B) (w : B.base.World)
      (ρ : ℕ → {a : B.total.World // B.proj a = w}), SatisfiesBundle B V w ρ φ := Iff.rfl

/-- Dot-notation alias for `ValidOnBundle B φ`. -/
abbrev PredicateFormula.ValidOnBundle (φ : PredicateFormula) (B : KripkeBundle.{u, v}) : Prop :=
  Papers.arxiv_2512_09381.ValidOnBundle B φ

private theorem satisfiesBundle_wajsbergTrans_iff (F : TwoFrame.{u}) (hLC : F.LeftComm)
    (V : BundleValuation (F.toBundle hLC)) (w : (F.toBundle hLC).base.World)
    (ρ : ℕ → {a : (F.toBundle hLC).total.World // (F.toBundle hLC).proj a = w})
    (φ : Formula ℕ) :
    SatisfiesBundle (F.toBundle hLC) V w ρ (wajsbergTrans φ) ↔
      φ.Satisfies F (fun p ↦ {a : F.World | V 1 p (F.skeletonProj a) (fun _ ↦ ⟨a, rfl⟩)})
        (ρ 0).1 := by
  induction φ generalizing w ρ with
  | var p =>
    rcases hρ0 : ρ 0 with ⟨a, ha⟩
    subst ha
    have hfun : (fun _ : Fin 1 ↦ ρ 0) = (fun _ : Fin 1 ↦ ⟨a, rfl⟩) := by
      funext _; exact hρ0
    change V 1 p (F.skeletonProj a) (fun _ ↦ ρ 0) ↔ V 1 p (F.skeletonProj a) (fun _ ↦ ⟨a, rfl⟩)
    rw [hfun]
    exact Iff.rfl
  | bot => rfl
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ w ρ) (ih₂ w ρ)
  | all _ ih =>
    simp only [wajsbergTrans_all, satisfiesBundle_all]
    constructor
    · intro h b hab
      have hbproj : (F.toBundle hLC).proj b = w := by
        calc (F.toBundle hLC).proj b = (F.toBundle hLC).proj (ρ 0).1 :=
              Quotient.sound (F.E_symm hab)
          _ = w := (ρ 0).2
      have h' := (ih w (Function.update ρ 0 ⟨b, hbproj⟩)).mp (h ⟨b, hbproj⟩)
      rw [Function.update_self] at h'
      exact h'
    · intro h d
      have hE : F.E (ρ 0).1 d.1 := Quotient.exact ((ρ 0).2.trans d.2.symm)
      have h' := h d.1 hE
      refine (ih w (Function.update ρ 0 d)).mpr ?_
      rw [Function.update_self]
      exact h'
  | box _ ih =>
    simp only [wajsbergTrans_box, satisfiesBundle_box]
    constructor
    · intro h b hab
      let w' : (F.toBundle hLC).base.World := (F.toBundle hLC).proj b
      have hww' : (F.toBundle hLC).base.rel w w' := by
        rw [← (ρ 0).2]
        exact (F.toBundle hLC).isPMorphism.forth hab
      have hlift : ∀ i : ℕ, ∃ c : {a : (F.toBundle hLC).total.World //
          (F.toBundle hLC).proj a = w'}, (F.toBundle hLC).total.rel (ρ i).1 c.1 := by
        intro i
        have hi : (F.toBundle hLC).base.rel ((F.toBundle hLC).proj (ρ i).1) w' :=
          (ρ i).2.symm ▸ hww'
        obtain ⟨c, hic, hc⟩ := (F.toBundle hLC).isPMorphism.back hi
        exact ⟨⟨c, hc⟩, hic⟩
      classical
      let ρ' : ℕ → {a : (F.toBundle hLC).total.World // (F.toBundle hLC).proj a = w'} :=
        fun i ↦ if i = 0 then ⟨b, rfl⟩ else (hlift i).choose
      have hrel : ∀ i : ℕ, (F.toBundle hLC).total.rel (ρ i).1 (ρ' i).1 := by
        intro i
        dsimp only [ρ']
        split_ifs with hi
        · subst hi; exact hab
        · exact (hlift i).choose_spec
      have h' := (ih w' ρ').mp (h w' hww' ρ' hrel)
      simpa [ρ'] using h'
    · intro h w' _ ρ' hrel
      exact (ih w' ρ').mpr (h (ρ' 0).1 (hrel 0))

/-- Equation `(*)`: validity of a monadic formula `φ` on an
`MK`-frame `F` coincides with bundle validity of its Wajsberg translation `wajsbergTrans φ` on
`F.toBundle hLC`. -/
theorem validOnFrame_iff_validOnBundle_wajsbergTrans (F : TwoFrame.{u}) (hLC : F.LeftComm)
    (φ : Formula ℕ) :
    φ.ValidOnFrame F ↔ (wajsbergTrans φ).ValidOnBundle (F.toBundle hLC) := by
  constructor
  · intro hF V w ρ
    exact (satisfiesBundle_wajsbergTrans_iff F hLC V w ρ φ).mpr (hF _ (ρ 0).1)
  · intro hB v x
    let V : BundleValuation (F.toBundle hLC) :=
      fun k P _ args ↦ match k with
        | 1 => (args 0).1 ∈ v P
        | _ => False
    have hsat := hB V (F.skeletonProj x) (fun _ ↦ ⟨x, rfl⟩)
    exact (satisfiesBundle_wajsbergTrans_iff F hLC V (F.skeletonProj x)
      (fun _ ↦ ⟨x, rfl⟩) φ).mp hsat

/-! ### Constant-Domain Semantics, Product Bundle Equivalence, and Soundness -/

/-- Constant-domain predicate valuation on a Kripke frame `F` and domain `D`. -/
def ConstDomainVal (F : KripkeFrame.{u}) (D : Type v) : Type (max u v) :=
  ∀ (k : ℕ) (_P : ℕ) (_w : F.World), (Fin k → D) → Prop

/-- Satisfaction of a first-order modal formula at world `w` and assignment `g : ℕ → D` in a
constant-domain Kripke model `(F, D, I)`. -/
def SatisfiesConstDomain (F : KripkeFrame.{u}) (D : Type v) (I : ConstDomainVal F D) :
    F.World → (ℕ → D) → PredicateFormula → Prop
  | w, g, .atom P args => I _ P w (fun i ↦ g (args i))
  | _, _, .bot => False
  | w, g, .imp φ ψ => SatisfiesConstDomain F D I w g φ → SatisfiesConstDomain F D I w g ψ
  | w, g, .box φ => ∀ w' : F.World, F.rel w w' → SatisfiesConstDomain F D I w' g φ
  | w, g, .all x φ => ∀ d : D, SatisfiesConstDomain F D I w (Function.update g x d) φ

/-- Definitional case-split equation for `SatisfiesConstDomain`. -/
lemma satisfiesConstDomain_def (F : KripkeFrame.{u}) (D : Type v) (I : ConstDomainVal F D)
    (w : F.World) (g : ℕ → D) (φ : PredicateFormula) :
    SatisfiesConstDomain F D I w g φ = match φ with
      | .atom P args => I _ P w (fun i ↦ g (args i))
      | .bot => False
      | .imp ψ χ => SatisfiesConstDomain F D I w g ψ → SatisfiesConstDomain F D I w g χ
      | .box ψ => ∀ w' : F.World, F.rel w w' → SatisfiesConstDomain F D I w' g ψ
      | .all x ψ => ∀ d : D, SatisfiesConstDomain F D I w (Function.update g x d) ψ := by
  cases φ <;> rfl

@[simp, grind =] lemma satisfiesConstDomain_atom {k : ℕ} (F : KripkeFrame.{u}) (D : Type v)
    (I : ConstDomainVal F D) (w : F.World) (g : ℕ → D) (P : ℕ) (args : Fin k → ℕ) :
    SatisfiesConstDomain F D I w g (.atom P args) ↔ I k P w (fun i ↦ g (args i)) := Iff.rfl
@[simp] lemma satisfiesConstDomain_bot (F : KripkeFrame.{u}) (D : Type v)
    (I : ConstDomainVal F D) (w : F.World) (g : ℕ → D) :
    ¬ SatisfiesConstDomain F D I w g .bot := id
@[simp, grind =] lemma satisfiesConstDomain_imp (F : KripkeFrame.{u}) (D : Type v)
    (I : ConstDomainVal F D) (w : F.World) (g : ℕ → D) (φ ψ : PredicateFormula) :
    SatisfiesConstDomain F D I w g (φ.imp ψ) ↔
      (SatisfiesConstDomain F D I w g φ → SatisfiesConstDomain F D I w g ψ) := Iff.rfl
@[simp, grind =] lemma satisfiesConstDomain_box (F : KripkeFrame.{u}) (D : Type v)
    (I : ConstDomainVal F D) (w : F.World) (g : ℕ → D) (φ : PredicateFormula) :
    SatisfiesConstDomain F D I w g (.box φ) ↔
      ∀ w' : F.World, F.rel w w' → SatisfiesConstDomain F D I w' g φ := Iff.rfl
@[simp, grind =] lemma satisfiesConstDomain_all (F : KripkeFrame.{u}) (D : Type v)
    (I : ConstDomainVal F D) (w : F.World) (g : ℕ → D) (x : ℕ) (φ : PredicateFormula) :
    SatisfiesConstDomain F D I w g (.all x φ) ↔
      ∀ d : D, SatisfiesConstDomain F D I w (Function.update g x d) φ := Iff.rfl
@[simp, grind =] lemma satisfiesConstDomain_neg (F : KripkeFrame.{u}) (D : Type v)
    (I : ConstDomainVal F D) (w : F.World) (g : ℕ → D) (φ : PredicateFormula) :
    SatisfiesConstDomain F D I w g φ.neg ↔ ¬ SatisfiesConstDomain F D I w g φ := Iff.rfl

/-- Validity of a first-order modal formula on a constant-domain frame `(F, D)`. -/
def ValidOnConstDomain (F : KripkeFrame.{u}) (D : Type v) (φ : PredicateFormula) : Prop :=
  ∀ (I : ConstDomainVal F D) (w : F.World) (g : ℕ → D), SatisfiesConstDomain F D I w g φ
/-- Definitional expansion of `ValidOnConstDomain`. -/
lemma validOnConstDomain_def (F : KripkeFrame.{u}) (D : Type v) (φ : PredicateFormula) :
    ValidOnConstDomain F D φ =
      ∀ (I : ConstDomainVal F D) (w : F.World) (g : ℕ → D), SatisfiesConstDomain F D I w g φ := rfl
@[simp, grind =] theorem validOnConstDomain_iff {F : KripkeFrame.{u}} {D : Type v}
    {φ : PredicateFormula} :
    ValidOnConstDomain F D φ ↔
      ∀ (I : ConstDomainVal F D) (w : F.World) (g : ℕ → D), SatisfiesConstDomain F D I w g φ :=
  Iff.rfl

/-- Dot-notation alias for `ValidOnConstDomain F D φ`. -/
abbrev PredicateFormula.ValidOnConstDomain (φ : PredicateFormula) (F : KripkeFrame.{u})
    (D : Type v) : Prop :=
  Papers.arxiv_2512_09381.ValidOnConstDomain F D φ

private lemma prodTotalS5_fiber_fst_eq {F : KripkeFrame.{u}} {D : Type v} [Nonempty D]
    {q : (((F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).toBundle
      (F.prod_leftComm (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5)).base).World}
    (a : {p : ((F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).toBundle
      (F.prod_leftComm (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5)).total.World //
      ((F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).toBundle
        (F.prod_leftComm (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5)).proj p = q}) :
    a.1.1 = F.prodTotalS5SkeletonEquiv D q := by
  have h1 : F.prodTotalS5SkeletonEquiv D
      ((F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).skeletonProj a.1) =
      a.1.1 :=
    F.prodTotalS5SkeletonEquiv_skeletonProj D a.1
  have h2 : (F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).skeletonProj a.1 = q :=
    a.2
  rw [← h1, h2]

private lemma satisfiesBundle_prod_iff_satisfiesConstDomain (F : KripkeFrame.{u}) (D : Type v)
    [Nonempty D]
    (V : BundleValuation ((F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).toBundle
      (F.prod_leftComm _ _)))
    (q : (((F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).toBundle
      (F.prod_leftComm _ _)).base).World)
    (ρ : ℕ → {p : ((F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).toBundle
      (F.prod_leftComm _ _)).total.World //
      ((F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).toBundle
        (F.prod_leftComm _ _)).proj p = q})
    (ψ : PredicateFormula) :
    SatisfiesBundle
      ((F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).toBundle
        (F.prod_leftComm _ _)) V q ρ ψ ↔
      SatisfiesConstDomain F D
        (fun k P w args ↦ V k P ((F.prodTotalS5SkeletonEquiv D).symm w)
          (fun i ↦ ⟨(w, args i), (F.prodTotalS5SkeletonEquiv_symm_apply_eq D w (args i)).symm⟩))
        (F.prodTotalS5SkeletonEquiv D q) (fun i ↦ (ρ i).1.2) ψ := by
  let P := F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5
  let hLC := F.prod_leftComm (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5
  induction ψ generalizing q ρ with
  | atom pred args =>
    change V _ pred q (fun i ↦ ρ (args i)) ↔
      V _ pred ((F.prodTotalS5SkeletonEquiv D).symm (F.prodTotalS5SkeletonEquiv D q))
        (fun i ↦ ⟨(F.prodTotalS5SkeletonEquiv D q, (ρ (args i)).1.2), _⟩)
    have hq : q = (F.prodTotalS5SkeletonEquiv D).symm (F.prodTotalS5SkeletonEquiv D q) :=
      (Equiv.symm_apply_apply _ q).symm
    generalize hw : F.prodTotalS5SkeletonEquiv D q = w at hq ⊢
    subst hq
    have hargs : (fun i ↦ ρ (args i)) =
        (fun i ↦ ⟨(w, (ρ (args i)).1.2),
          (F.prodTotalS5SkeletonEquiv_symm_apply_eq D w (ρ (args i)).1.2).symm⟩) := by
      funext i
      apply Subtype.ext
      apply Prod.ext
      · exact (prodTotalS5_fiber_fst_eq (ρ (args i))).trans (by simp)
      · rfl
    rw [hargs]
  | bot => rfl
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ q ρ) (ih₂ q ρ)
  | all x _ ih =>
    change (∀ a : {p : (P.toBundle hLC).total.World // (P.toBundle hLC).proj p = q},
        SatisfiesBundle (P.toBundle hLC) V q (Function.update ρ x a) _) ↔
      ∀ d : D, SatisfiesConstDomain F D _ (F.prodTotalS5SkeletonEquiv D q)
        (Function.update (fun i ↦ (ρ i).1.2) x d) _
    constructor
    · intro h d
      let w := F.prodTotalS5SkeletonEquiv D q
      have hproj : (P.toBundle hLC).proj (w, d) = q := by
        change Quotient.mk P.setoid (w, d) = q
        rw [← F.prodTotalS5SkeletonEquiv_symm_apply_eq D w d]
        exact Equiv.symm_apply_apply _ q
      have hupd : (fun i ↦ (Function.update ρ x ⟨(w, d), hproj⟩ i).1.2) =
          Function.update (fun i ↦ (ρ i).1.2) x d := by
        funext i
        by_cases hix : i = x
        · subst hix
          exact congrArg (fun p : F.World × D ↦ p.2)
            (congrArg Subtype.val (Function.update_self i ⟨(w, d), hproj⟩ ρ)) |>.trans
            (Function.update_self i d (fun j ↦ (ρ j).1.2)).symm
        · exact congrArg (fun p : F.World × D ↦ p.2)
            (congrArg Subtype.val (Function.update_of_ne hix ⟨(w, d), hproj⟩ ρ)) |>.trans
            (Function.update_of_ne hix d (fun j ↦ (ρ j).1.2)).symm
      have h' := (ih q (Function.update ρ x ⟨(w, d), hproj⟩)).mp (h ⟨(w, d), hproj⟩)
      rwa [hupd] at h'
    · intro h a
      have hupd : (fun i ↦ (Function.update ρ x a i).1.2) =
          Function.update (fun i ↦ (ρ i).1.2) x a.1.2 := by
        funext i
        by_cases hix : i = x
        · subst hix
          exact congrArg (fun p : F.World × D ↦ p.2)
            (congrArg Subtype.val (Function.update_self i a ρ)) |>.trans
            (Function.update_self i a.1.2 (fun j ↦ (ρ j).1.2)).symm
        · exact congrArg (fun p : F.World × D ↦ p.2)
            (congrArg Subtype.val (Function.update_of_ne hix a ρ)) |>.trans
            (Function.update_of_ne hix a.1.2 (fun j ↦ (ρ j).1.2)).symm
      refine (ih q (Function.update ρ x a)).mpr ?_
      rw [hupd]
      exact h a.1.2
  | box _ ih =>
    change (∀ (q' : (P.toBundle hLC).base.World), (P.toBundle hLC).base.rel q q' →
        ∀ (ρ' : ℕ → {p : (P.toBundle hLC).total.World // (P.toBundle hLC).proj p = q'}),
          (∀ i, (P.toBundle hLC).total.rel (ρ i).1 (ρ' i).1) →
          SatisfiesBundle (P.toBundle hLC) V q' ρ' _) ↔
      ∀ w' : F.World, F.rel (F.prodTotalS5SkeletonEquiv D q) w' →
        SatisfiesConstDomain F D _ w' (fun i ↦ (ρ i).1.2) _
    constructor
    · intro h w' hww'
      let q' : (P.toBundle hLC).base.World := (F.prodTotalS5SkeletonEquiv D).symm w'
      have hqq' : (P.toBundle hLC).base.rel q q' := by
        change (P.skeleton hLC).rel q q'
        rw [F.prodTotalS5SkeletonEquiv_rel_iff D q q', Equiv.apply_symm_apply]
        exact hww'
      let ρ' : ℕ → {p : (P.toBundle hLC).total.World // (P.toBundle hLC).proj p = q'} :=
        fun i ↦ ⟨(w', (ρ i).1.2),
          (F.prodTotalS5SkeletonEquiv_symm_apply_eq D w' (ρ i).1.2).symm⟩
      have hrel : ∀ i : ℕ, (P.toBundle hLC).total.rel (ρ i).1 (ρ' i).1 := by
        intro i
        refine ⟨?_, rfl⟩
        rw [prodTotalS5_fiber_fst_eq (ρ i)]
        exact hww'
      have h' := (ih q' ρ').mp (h q' hqq' ρ' hrel)
      simpa [q', ρ'] using h'
    · intro h q' hqq' ρ' hrel
      have hww' : F.rel (F.prodTotalS5SkeletonEquiv D q) (F.prodTotalS5SkeletonEquiv D q') :=
        (F.prodTotalS5SkeletonEquiv_rel_iff D q q').mp hqq'
      have hEq : (fun i ↦ (ρ' i).1.2) = (fun i ↦ (ρ i).1.2) := by
        funext i
        exact (hrel i).2.symm
      refine (ih q' ρ').mpr ?_
      rw [hEq]
      exact h (F.prodTotalS5SkeletonEquiv D q') hww'

/-- Bundle validity on $\mathscr{B}(\mathfrak{F} \times (D, D^2))$ (with `Nonempty D`) coincides
with constant-domain predicate Kripke validity on $(\mathfrak{F}, D)$. -/
theorem validOnBundle_prod_iff_validOnConstDomain (F : KripkeFrame.{u}) (D : Type v) [Nonempty D]
    (ψ : PredicateFormula) :
    ψ.ValidOnBundle ((F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).toBundle
      (F.prod_leftComm _ _)) ↔ ψ.ValidOnConstDomain F D := by
  let P := F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5
  let hLC := F.prod_leftComm (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5
  constructor
  · intro hB I w g
    let V : BundleValuation (P.toBundle hLC) :=
      fun k pred q args ↦ I k pred (F.prodTotalS5SkeletonEquiv D q) (fun i ↦ (args i).1.2)
    let q : (P.toBundle hLC).base.World := (F.prodTotalS5SkeletonEquiv D).symm w
    let ρ : ℕ → {p : (P.toBundle hLC).total.World // (P.toBundle hLC).proj p = q} :=
      fun i ↦ ⟨(w, g i), (F.prodTotalS5SkeletonEquiv_symm_apply_eq D w (g i)).symm⟩
    have hsat := (satisfiesBundle_prod_iff_satisfiesConstDomain F D V q ρ ψ).mp (hB V q ρ)
    have hIEq : (fun k pred w' (args : Fin k → D) ↦
        V k pred ((F.prodTotalS5SkeletonEquiv D).symm w')
          (fun i ↦ ⟨(w', args i),
            (F.prodTotalS5SkeletonEquiv_symm_apply_eq D w' (args i)).symm⟩)) = I := by
      funext k pred w' args
      dsimp only [V]
      rw [Equiv.apply_symm_apply]
    rw [hIEq] at hsat
    simpa [q, ρ] using hsat
  · intro hC V q ρ
    exact (satisfiesBundle_prod_iff_satisfiesConstDomain F D V q ρ ψ).mpr
      (hC _ (F.prodTotalS5SkeletonEquiv D q) (fun i ↦ (ρ i).1.2))

/-- Coincidence lemma: constant-domain satisfaction depends only on free variables of `φ`. -/
theorem satisfiesConstDomain_congr_freeVars (F : KripkeFrame.{u}) (D : Type v)
    (I : ConstDomainVal F D) {g₁ g₂ : ℕ → D} {φ : PredicateFormula}
    (h : ∀ v ∈ φ.freeVars, g₁ v = g₂ v) (w : F.World) :
    SatisfiesConstDomain F D I w g₁ φ ↔ SatisfiesConstDomain F D I w g₂ φ := by
  induction φ generalizing w g₁ g₂ with
  | atom P args =>
    simp only [satisfiesConstDomain_atom]
    have hEq : (fun i ↦ g₁ (args i)) = (fun i ↦ g₂ (args i)) := by
      funext i
      exact h (args i) (by simp)
    rw [hEq]
  | bot => rfl
  | imp _ _ ih₁ ih₂ =>
    exact imp_congr
      (ih₁ (fun v hv ↦ h v (by simp [hv])) w)
      (ih₂ (fun v hv ↦ h v (by simp [hv])) w)
  | box _ ih =>
    exact forall₂_congr fun w' _ ↦ ih h w'
  | all x _ ih =>
    refine forall_congr' fun d ↦ ih (fun v hv ↦ ?_) w
    by_cases hvx : v = x
    · subst hvx; simp
    · simp [hvx, h v (by simp [hv, hvx])]

/-- Semantic substitution lemma for `substVar` under `IsFreeFor` in constant-domain models. -/
theorem satisfiesConstDomain_substVar (F : KripkeFrame.{u}) (D : Type v)
    (I : ConstDomainVal F D) (x y : ℕ) {φ : PredicateFormula}
    (hfree : PredicateFormula.IsFreeFor y x φ) (w : F.World) (g : ℕ → D) :
    SatisfiesConstDomain F D I w g (φ.substVar x y) ↔
      SatisfiesConstDomain F D I w (Function.update g x (g y)) φ := by
  induction φ generalizing w g with
  | atom P args =>
    simp only [PredicateFormula.substVar_atom, satisfiesConstDomain_atom]
    have hEq : (fun i ↦ g (if args i = x then y else args i)) =
        (fun i ↦ Function.update g x (g y) (args i)) := by
      funext i
      by_cases hi : args i = x
      · simp [hi]
      · simp [hi]
    rw [hEq]
  | bot => rfl
  | imp _ _ ih₁ ih₂ =>
    exact imp_congr (ih₁ hfree.1 w g) (ih₂ hfree.2 w g)
  | box _ ih =>
    exact forall₂_congr fun w' _ ↦ ih hfree w' g
  | all z ψ ih =>
    simp only [PredicateFormula.substVar_all, PredicateFormula.isFreeFor_all] at hfree ⊢
    by_cases hzx : z = x
    · subst hzx
      simp only [ite_true, satisfiesConstDomain_all]
      exact forall_congr' fun d ↦ by simp
    · simp only [hzx, ite_false, satisfiesConstDomain_all]
      rcases hfree with hEq | ⟨hzy, hfreeψ⟩
      · exact absurd hEq hzx
      · refine forall_congr' fun d ↦ ?_
        rw [ih hfreeψ w (Function.update g z d)]
        by_cases hzy' : z = y
        · have hxNot : x ∉ ψ.freeVars := hzy hzy'
          refine satisfiesConstDomain_congr_freeVars F D I (fun v hv ↦ ?_) w
          have hvx : v ≠ x := fun h ↦ hxNot (h ▸ hv)
          by_cases hvz : v = z
          · subst hvz; simp [hvx]
          · simp [hvx, hvz]
        · have hupd : Function.update (Function.update g z d) x (Function.update g z d y) =
              Function.update (Function.update g x (g y)) z d := by
            funext v
            by_cases hvz : v = z
            · subst hvz; simp [hzx]
            · by_cases hvx : v = x
              · subst hvx; simp [hvz, Ne.symm hzy']
              · simp [hvz, hvx]
          rw [hupd]

/-- Soundness of `PredicateDerives` on any constant-domain frame `(F, D)`. -/
theorem PredicateDerives.validOnConstDomain {F : KripkeFrame.{u}} {D : Type v}
    {Q : Set PredicateFormula} (hQ : ∀ ψ ∈ Q, ψ.ValidOnConstDomain F D)
    {φ : PredicateFormula} (hd : PredicateDerives Q φ) : φ.ValidOnConstDomain F D := by
  induction hd with
  | ax h => exact hQ _ h
  | k _ _ => exact fun _ _ _ hφ _ ↦ hφ
  | s _ _ _ => exact fun _ _ _ h₁ h₂ hφ ↦ h₁ hφ (h₂ hφ)
  | dne _ =>
    intro I w g h
    classical
    by_contra hnot
    exact h hnot
  | modalK _ _ => exact fun _ _ _ h₁ h₂ w' hww' ↦ h₁ w' hww' (h₂ w' hww')
  | allDist _ _ _ => exact fun _ _ _ h₁ h₂ d ↦ h₁ d (h₂ d)
  | allVac x φ hx =>
    intro I w g hφ d
    exact (satisfiesConstDomain_congr_freeVars F D I (fun v hv ↦ by
      have hvx : v ≠ x := fun h ↦ hx (h ▸ hv)
      simp [hvx]) w).mp hφ
  | allInst x y φ hfree =>
    intro I w g hall
    exact (satisfiesConstDomain_substVar F D I x y hfree w g).mpr (hall (g y))
  | mp _ _ ih₁ ih₂ => exact fun I w g ↦ ih₁ I w g (ih₂ I w g)
  | nec _ ih => exact fun I _ g w' _ ↦ ih I w' g
  | gen _ _ ih => exact fun I w g d ↦ ih I w (Function.update g _ d)

private lemma satisfiesConstDomain_liftUnimodal_iff (F : KripkeFrame.{u}) (D : Type v)
    (I : ConstDomainVal F D) (σ : ℕ → PredicateFormula) (w : F.World) (g : ℕ → D)
    (α : UnimodalFormula ℕ) :
    SatisfiesConstDomain F D I w g (liftUnimodal σ α) ↔
      UnimodalFormula.satisfies F.rel (fun p ↦ {u | SatisfiesConstDomain F D I u g (σ p)}) w α := by
  induction α generalizing w with
  | var _ | bot => rfl
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ w) (ih₂ w)
  | box _ ih => exact forall₂_congr fun w' _ ↦ ih w'

/-- Every first-order substitution instance of a unimodal logic `L` is valid on `(F, D)` whenever
`F` validates `L`. -/
theorem validOnConstDomain_predInstances {F : KripkeFrame.{u}} (D : Type v)
    {L : Set (UnimodalFormula ℕ)} (hF : F.Validates L) {ψ : PredicateFormula}
    (hψ : ψ ∈ predInstances L) : ψ.ValidOnConstDomain F D := by
  rcases hψ with ⟨α, hα, σ, rfl⟩
  intro I w g
  exact (satisfiesConstDomain_liftUnimodal_iff F D I σ w g α).mpr (hF α hα _ w)

/-- Every instance of the Barcan schema is valid on every constant-domain frame `(F, D)`. -/
theorem validOnConstDomain_predBarcan (F : KripkeFrame.{u}) (D : Type v)
    {ψ : PredicateFormula} (hψ : ψ ∈ predBarcanSchema) : ψ.ValidOnConstDomain F D := by
  rcases hψ with ⟨x, φ, rfl⟩
  exact fun _ _ _ h w' hww' d ↦ h d w' hww'

/-- Direct Noetherian-induction proof that the Gödel translation of the predicate Casari schema is
valid on every constant-domain frame `(F, D)` over a `Grz`-frame `F`. -/
theorem validOnConstDomain_predCasari_of_isGrzFrame {F : KripkeFrame.{u}} (hGrz : F.IsGrzFrame)
    (D : Type v) {ψ : PredicateFormula} (hψ : ψ ∈ predCasariSchema) :
    ψ.ValidOnConstDomain F D := by
  rcases hψ with ⟨x, φ, rfl⟩
  obtain ⟨hRefl, hTrans, _, hWf⟩ := hGrz
  intro I w g hPrem
  classical
  by_contra hNot
  simp only [satisfiesConstDomain_box, satisfiesConstDomain_all] at hNot
  push Not at hNot
  obtain ⟨a₀, hwa₀, d₀, hd₀Not⟩ := hNot
  rw [WellFounded.wellFounded_iff_has_min] at hWf
  let T : Set F.World :=
    {u : F.World | F.rel w u ∧ ¬ SatisfiesConstDomain F D I u g (PredicateFormula.all x φ).box}
  have ha₀T : a₀ ∈ T := ⟨hwa₀, fun h ↦ hd₀Not (h a₀ (hRefl a₀) d₀)⟩
  obtain ⟨a, ⟨hwa, haNotBoxAll⟩, haMax⟩ := hWf T ⟨a₀, ha₀T⟩
  have haNotAll : ¬ SatisfiesConstDomain F D I a g (PredicateFormula.all x φ) := by
    intro haAll
    apply haNotBoxAll
    intro u hau
    by_cases hua : u = a
    · subst hua; exact haAll
    · by_contra huNotAll
      have huT : u ∈ T := ⟨hTrans.trans hwa hau, fun h ↦ huNotAll (h u (hRefl u))⟩
      exact haMax u huT ⟨hau, Ne.symm hua⟩
  simp only [satisfiesConstDomain_all] at haNotAll
  push Not at haNotAll
  obtain ⟨d, hdNot⟩ := haNotAll
  have hImp := hPrem a hwa d
  have hBox : SatisfiesConstDomain F D I a (Function.update g x d)
      ((φ.box.imp (PredicateFormula.all x φ).box).box) := by
    intro z haz hzBoxφ
    by_cases hza : z = a
    · subst hza
      exact False.elim (hdNot (hzBoxφ z (hRefl z)))
    · have hzBoxAll : SatisfiesConstDomain F D I z g (PredicateFormula.all x φ).box := by
        by_contra hzNot
        exact haMax z ⟨hTrans.trans hwa haz, hzNot⟩ ⟨haz, Ne.symm hza⟩
      have hFree : ∀ v ∈ (PredicateFormula.all x φ).box.freeVars,
          Function.update g x d v = g v := by
        intro v hv
        have hvx : v ≠ x := by
          simp only [PredicateFormula.freeVars_box, PredicateFormula.freeVars_all,
            Finset.mem_erase] at hv
          exact hv.1
        simp [hvx]
      exact (satisfiesConstDomain_congr_freeVars F D I hFree z).mpr hzBoxAll
  have hConc := hImp hBox a (hRefl a) d
  have hupd : Function.update (Function.update g x d) x d = Function.update g x d := by
    funext v; by_cases hvx : v = x <;> simp [hvx]
  exact hdNot (by simpa [hupd] using hConc)

/-- Soundness of $\mathbf{Q}^+\mathbf{GrzB}$ on product bundles over $\mathbf{Grz}$-frames. -/
theorem sound_qPlusGrzB_prodBundle (F : KripkeFrame.{u}) (D : Type v) [Nonempty D]
    (hF : F.Validates (UnimodalLogic GrzAxioms)) {ψ : PredicateFormula} (hψ : ψ ∈ QPlusGrzB) :
    ψ.ValidOnBundle ((F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).toBundle
      (F.prod_leftComm _ _)) := by
  rw [validOnBundle_prod_iff_validOnConstDomain]
  refine hψ.validOnConstDomain fun χ hχ ↦ ?_
  rcases hχ with (hInst | hBarc) | hCas
  · exact validOnConstDomain_predInstances D hF hInst
  · exact validOnConstDomain_predBarcan F D hBarc
  · exact validOnConstDomain_predCasari_of_isGrzFrame
      ((kripkeFrame_validates_grz_iff F).mp hF) D hCas

/-- Soundness of $\mathbf{QGLB}$ on product bundles over $\mathbf{GL}$-frames. -/
theorem sound_qGLB_prodBundle (F : KripkeFrame.{u}) (D : Type v) [Nonempty D]
    (hF : F.Validates (UnimodalLogic GLAxioms)) {ψ : PredicateFormula} (hψ : ψ ∈ QGLB) :
    ψ.ValidOnBundle ((F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).toBundle
      (F.prod_leftComm _ _)) := by
  rw [validOnBundle_prod_iff_validOnConstDomain]
  refine hψ.validOnConstDomain fun χ hχ ↦ ?_
  rcases hχ with hInst | hBarc
  · exact validOnConstDomain_predInstances D hF hInst
  · exact validOnConstDomain_predBarcan F D hBarc

/-- Soundness of $\mathbf{Q}^+\mathbf{GrzB}[n]$ on product bundles over $\mathbf{Grz}[n]$-frames.
-/
theorem sound_qPlusGrzBDepth_prodBundle (n : ℕ) (F : KripkeFrame.{u}) (D : Type v) [Nonempty D]
    (hF : F.Validates (UnimodalLogic (unimodalWithDepth GrzAxioms n))) {ψ : PredicateFormula}
    (hψ : ψ ∈ QPlusGrzBDepth n) :
    ψ.ValidOnBundle ((F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).toBundle
      (F.prod_leftComm _ _)) := by
  rw [validOnBundle_prod_iff_validOnConstDomain]
  refine hψ.validOnConstDomain fun χ hχ ↦ ?_
  rcases hχ with (hInst | hBarc) | hCas
  · exact validOnConstDomain_predInstances D hF hInst
  · exact validOnConstDomain_predBarcan F D hBarc
  · have hGrz : F.IsGrzFrame := ((kripkeFrame_validates_Grz_withDepth_iff F n).mp hF).1
    exact validOnConstDomain_predCasari_of_isGrzFrame hGrz D hCas

/-- Soundness of $\mathbf{QGLB}[n]$ on product bundles over $\mathbf{GL}[n]$-frames. -/
theorem sound_qGLBDepth_prodBundle (n : ℕ) (F : KripkeFrame.{u}) (D : Type v) [Nonempty D]
    (hF : F.Validates (UnimodalLogic (unimodalWithDepth GLAxioms n))) {ψ : PredicateFormula}
    (hψ : ψ ∈ QGLBDepth n) :
    ψ.ValidOnBundle ((F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).toBundle
      (F.prod_leftComm _ _)) := by
  rw [validOnBundle_prod_iff_validOnConstDomain]
  refine hψ.validOnConstDomain fun χ hχ ↦ ?_
  rcases hχ with hInst | hBarc
  · exact validOnConstDomain_predInstances D hF hInst
  · exact validOnConstDomain_predBarcan F D hBarc

/-! ### Cluster Restriction and Theorem 5.7 -/

private lemma satisfies_prod_cluster_iff {F G : KripkeFrame.{u}} (hE : Equivalence G.rel)
    (y₀ : G.World) (v : ℕ → Set (F.prod G hE).World) (x : F.World)
    (y : {d : G.World // G.rel y₀ d}) (φ : Formula ℕ) :
    φ.Satisfies (F.prod (KripkeFrame.totalS5 {d : G.World // G.rel y₀ d})
        KripkeFrame.equivalence_totalS5)
      (fun p ↦ {q | (q.1, q.2.1) ∈ v p}) (x, y) ↔
      φ.Satisfies (F.prod G hE) v (x, y.1) := by
  induction φ generalizing x y with
  | var _ | bot => rfl
  | imp _ _ ih₁ ih₂ => exact imp_congr (ih₁ x y) (ih₂ x y)
  | box _ ih =>
    constructor
    · rintro h ⟨x', y'⟩ ⟨hxx', hyy'⟩
      dsimp only at hxx' hyy'
      subst hyy'
      exact (ih x' y).mp (h (x', y) ⟨hxx', rfl⟩)
    · rintro h ⟨x', y'⟩ ⟨hxx', hyy'⟩
      dsimp only at hxx' hyy'
      subst hyy'
      exact (ih x' y).mpr (h (x', y.1) ⟨hxx', rfl⟩)
  | all _ ih =>
    constructor
    · rintro h ⟨x', y'⟩ ⟨hxx', hyy'⟩
      dsimp only at hxx' hyy'
      subst hxx'
      let y'' : {d : G.World // G.rel y₀ d} := ⟨y', hE.trans y.2 hyy'⟩
      exact (ih x y'').mp (h (x, y'') ⟨rfl, trivial⟩)
    · rintro h ⟨x', y'⟩ ⟨hxx', _⟩
      dsimp only at hxx'
      subst hxx'
      exact (ih x y').mpr (h (x, y'.1) ⟨rfl, hE.trans (hE.symm y.2) y'.2⟩)

/-- Cluster restriction: any formula outside `productLogic.{u} L` is refuted on a product frame
`F × (D, D × D)` with `F.Validates L` and `Nonempty D`. -/
theorem exists_prod_totalS5_refuting_of_not_mem_productLogic {L : Set (UnimodalFormula ℕ)}
    {φ : Formula ℕ} (hnot : φ ∉ productLogic.{u} L) :
    ∃ (F : KripkeFrame.{u}) (D : Type u), Nonempty D ∧ F.Validates L ∧
      ¬ φ.ValidOnFrame (F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5) := by
  rw [mem_productLogic_iff] at hnot
  push Not at hnot
  obtain ⟨F, G, hE, hF, hRefute⟩ := hnot
  rw [Formula.validOnFrame_iff] at hRefute
  push Not at hRefute
  obtain ⟨v, ⟨x₀, y₀⟩, hNotSat⟩ := hRefute
  let D : Type u := {d : G.World // G.rel y₀ d}
  refine ⟨F, D, ⟨⟨y₀, hE.refl y₀⟩⟩, hF, fun hVal ↦ hNotSat ?_⟩
  exact (satisfies_prod_cluster_iff hE y₀ v x₀ ⟨y₀, hE.refl y₀⟩ φ).mp
    (hVal (fun p ↦ {q | (q.1, q.2.1) ∈ v p}) (x₀, ⟨y₀, hE.refl y₀⟩))

/-- Theorem 5.7: `productLogic.{u} L` axiomatizes the one-variable fragment
of a predicate modal logic `Q` whenever `wajsbergTrans` sends `productLogic.{u} L` into `Q` and
`Q` is sound for all Kripke bundles $\mathscr{B}(\mathfrak{F} \times (D, D^2))$ with
$\mathfrak{F} \models L$ and $D \ne \emptyset$. -/
theorem axiomatizesOneVarFragment_of_criterion {L : Set (UnimodalFormula ℕ)}
    {Q : Set PredicateFormula}
    (hTrans : ∀ φ : Formula ℕ, φ ∈ productLogic.{u} L → wajsbergTrans φ ∈ Q)
    (hSound : ∀ (F : KripkeFrame.{u}) (D : Type u) [Nonempty D],
      F.Validates L → ∀ ψ ∈ Q,
        ψ.ValidOnBundle ((F.prod (KripkeFrame.totalS5 D)
          KripkeFrame.equivalence_totalS5).toBundle (F.prod_leftComm _ _))) :
    AxiomatizesOneVarFragment (productLogic.{u} L) Q := by
  intro φ
  refine ⟨hTrans φ, fun hQ ↦ ?_⟩
  by_contra hNot
  obtain ⟨F, D, hNonempty, hF, hRefute⟩ :=
    exists_prod_totalS5_refuting_of_not_mem_productLogic hNot
  have hBundleVal : (wajsbergTrans φ).ValidOnBundle
      ((F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5).toBundle
        (F.prod_leftComm _ _)) :=
    @hSound F D hNonempty hF (wajsbergTrans φ) hQ
  exact hRefute ((validOnFrame_iff_validOnBundle_wajsbergTrans
    (F.prod (KripkeFrame.totalS5 D) KripkeFrame.equivalence_totalS5)
    (F.prod_leftComm _ _) φ).mpr hBundleVal)

/-! ### Non-Vacuity and Consistency Witnesses -/

/-- Non-triviality check: the unary atom $P_0(v_0)$ is not in $\mathbf{Q}^+\mathbf{GrzB}$. -/
theorem not_mem_qPlusGrzB_atom0 :
    PredicateFormula.atom (k := 1) 0 (fun _ ↦ 0) ∉ QPlusGrzB := by
  intro hMem
  let F : KripkeFrame.{0} := ⟨Unit, fun _ _ ↦ True⟩
  have hGrz : F.IsGrzFrame := by
    refine ⟨fun _ ↦ trivial, fun _ _ _ _ _ ↦ trivial, fun _ _ _ _ ↦ rfl, ?_⟩
    exact ⟨fun x ↦ Acc.intro x fun _ ⟨_, hne⟩ ↦ False.elim (hne rfl)⟩
  have hVal : (PredicateFormula.atom (k := 1) 0 (fun _ ↦ 0)).ValidOnConstDomain F Unit :=
    (validOnBundle_prod_iff_validOnConstDomain F Unit _).mp
      (sound_qPlusGrzB_prodBundle F Unit ((kripkeFrame_validates_grz_iff F).mpr hGrz) hMem)
  exact hVal (fun _ _ _ _ ↦ False) () (fun _ ↦ ())

/-- Non-triviality check: the unary atom $P_0(v_0)$ is not in $\mathbf{QGLB}$. -/
theorem not_mem_qGLB_atom0 :
    PredicateFormula.atom (k := 1) 0 (fun _ ↦ 0) ∉ QGLB := by
  intro hMem
  let F : KripkeFrame.{0} := ⟨Unit, fun _ _ ↦ False⟩
  have hGL : F.IsGLFrame :=
    ⟨fun _ _ _ h ↦ False.elim h, ⟨fun x ↦ Acc.intro x fun _ h ↦ False.elim h⟩⟩
  have hVal : (PredicateFormula.atom (k := 1) 0 (fun _ ↦ 0)).ValidOnConstDomain F Unit :=
    (validOnBundle_prod_iff_validOnConstDomain F Unit _).mp
      (sound_qGLB_prodBundle F Unit ((kripkeFrame_validates_gl_iff F).mpr hGL) hMem)
  exact hVal (fun _ _ _ _ ↦ False) () (fun _ ↦ ())

end Papers.arxiv_2512_09381
