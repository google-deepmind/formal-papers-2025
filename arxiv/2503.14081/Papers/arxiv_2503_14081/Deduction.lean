module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lei Cai, Yingying Jiang, Wenjuan Chen, "The
   logic of quasi MV star algebras", arXiv:2503.14081, https://arxiv.org/abs/2503.14081v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Lei Cai, Yingying Jiang, and Wenjuan Chen,
"The logic of quasi-MV* algebras", arXiv:2503.14081 (v1), https://arxiv.org/abs/2503.14081v1.
Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md.
-/

public import PaperLib.Algebra.MVStarAlgebra.QuasiWajsbergStar
public import Papers.arxiv_2503_14081.Prerequisites.Logic.ManyValued.ChangStarLogic

/-!
# Deductive Calculus of the Logic $\mathrm{q}\mathcal{L}^*$

This module formalizes the free formula algebra and Hilbert-style deductive calculus of the logic
$\mathrm{q}\mathcal{L}^*$ associated with quasi-MV\* algebras in Section 5 of
Lei Cai, Yingying Jiang, and Wenjuan Chen, *"The logic of quasi-MV\* algebras"*
(`arXiv:2503.14081v1`), under standard Lean axioms, building on `QuasiWajsbergStarTerm`,
`WajsbergStarTerm`, and `ChangStarLogic`.

## Main declarations

- **Free formula algebra `F(V)` and formula translations**: `qwsTerm_zero_def`, `qwsTerm_sup_def`,
  `qwsTerm_bind_zero`, `qwsTerm_bind_sup`, `evalOps_unique`, `existsUnique_evalOps`,
  `eq_eval_of_map_ops`, `qwsTerm_hom_ext`, `toWajsbergStarTerm`, `eval_toWajsbergStarTerm`,
  `toQuasiWajsbergStarTerm`, `toWajsbergStarTerm_toQuasiWajsbergStarTerm`.
- **Hilbert system $\mathrm{q}\mathcal{L}^*$, proof sequences, and theories**:
  `QuasiMVStarLogic.IsAxiom`, `QuasiMVStarLogic.Derivable`, `QuasiMVStarLogic.IsRuleStep`,
  `QuasiMVStarLogic.IsProofSeq`, `QuasiMVStarLogic.ExistsProofSeq`,
  `QuasiMVStarLogic.existsProofSeq_iff_derivable`, `QuasiMVStarLogic.IsTheorem`,
  `QuasiMVStarLogic.theoremSet`, `QuasiMVStarLogic.dedClosure`, `QuasiMVStarLogic.IsTheory`,
  `QuasiMVStarLogic.ProvablyEquiv`.

## Source correspondence

Corresponds to the syntactic calculus of Section 5 (`\label{Sec-L}`, `main.tex` lines 1290–1359) of
`arXiv:2503.14081v1`:
- Free formula algebra `F(V)` (`main.tex` lines 1290–1292): `evalOps_unique`,
  `existsUnique_evalOps`, `eq_eval_of_map_ops`, `qwsTerm_hom_ext`, `toWajsbergStarTerm`,
  `toQuasiWajsbergStarTerm`.
- Axiom schemas `(Q1)`–`(Q11)`, deduction rules `(R1)`–`(R3)`, and Definitions 5.1–5.3
  (`main.tex` lines 1296–1359): `QuasiMVStarLogic.IsAxiom`, `QuasiMVStarLogic.Derivable`,
  `QuasiMVStarLogic.IsRuleStep`, `QuasiMVStarLogic.IsProofSeq`,
  `QuasiMVStarLogic.ExistsProofSeq`, `QuasiMVStarLogic.existsProofSeq_iff_derivable`,
  `QuasiMVStarLogic.IsTheorem`, `QuasiMVStarLogic.theoremSet`, `QuasiMVStarLogic.dedClosure`,
  `QuasiMVStarLogic.IsTheory`, `QuasiMVStarLogic.ProvablyEquiv`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2503_14081

/-! ### Formulas `F(V)` as the Free Algebra of Type `⟨2, 1, 1, 1, 0⟩` and Translations -/

section FreeAlgebra
variable {V U : Type*}

/-- Syntactic unfolding of the derived zero constant `0 = 1 → 1` in `QuasiWajsbergStarTerm V`. -/
theorem qwsTerm_zero_def :
    (QuasiWajsbergStarTerm.zero : QuasiWajsbergStarTerm V) = .imp .one .one := rfl
/-- Syntactic unfolding of the derived join `p ∨ q` in `QuasiWajsbergStarTerm V`. -/
theorem qwsTerm_sup_def (p q : QuasiWajsbergStarTerm V) :
    p.sup q = .imp (.imp (.posPart (.imp p.posPart q.posPart)) p.neg.negPart)
      (.imp (.negPart (.imp q.negPart p.negPart)) p.negPart) := rfl
/-- Simultaneous substitution fixes the derived syntactic zero `1 → 1`. -/
theorem qwsTerm_bind_zero (σ : V → QuasiWajsbergStarTerm U) :
    QuasiWajsbergStarTerm.bind σ (QuasiWajsbergStarTerm.zero : QuasiWajsbergStarTerm V) =
      QuasiWajsbergStarTerm.zero := rfl
/-- Simultaneous substitution commutes with the derived syntactic join `p ∨ q`. -/
theorem qwsTerm_bind_sup (σ : V → QuasiWajsbergStarTerm U) (p q : QuasiWajsbergStarTerm V) :
    QuasiWajsbergStarTerm.bind σ (p.sup q) =
      (QuasiWajsbergStarTerm.bind σ p).sup (QuasiWajsbergStarTerm.bind σ q) := rfl

/-- Uniqueness of homomorphic extension from variables `V` on `QuasiWajsbergStarTerm V` into any
carrier `α` equipped with operations `(i, n, p, np, o)` of type `⟨2, 1, 1, 1, 0⟩`. -/
theorem evalOps_unique {α : Type*} (i : α → α → α) (n p np : α → α) (o : α) (v : V → α)
    (g : QuasiWajsbergStarTerm V → α) (hvar : ∀ x, g (.var x) = v x) (hone : g .one = o)
    (hneg : ∀ t, g t.neg = n (g t)) (hpos : ∀ t, g t.posPart = p (g t))
    (hnp : ∀ t, g t.negPart = np (g t)) (himp : ∀ t₁ t₂, g (t₁.imp t₂) = i (g t₁) (g t₂)) :
    g = QuasiWajsbergStarTerm.evalOps i n p np o v := by
  funext t; induction t with
  | var x => exact hvar x | one => exact hone
  | neg _ ih => rw [hneg, ih, QuasiWajsbergStarTerm.evalOps_neg]
  | posPart _ ih => rw [hpos, ih, QuasiWajsbergStarTerm.evalOps_posPart]
  | negPart _ ih => rw [hnp, ih, QuasiWajsbergStarTerm.evalOps_negPart]
  | imp _ _ ih₁ ih₂ => rw [himp, ih₁, ih₂, QuasiWajsbergStarTerm.evalOps_imp]

/-- Universal property of `QuasiWajsbergStarTerm V` as the free algebra of type `⟨2, 1, 1, 1, 0⟩`
generated by `V`: every assignment `v : V → α` extends uniquely to an operation-preserving map. -/
theorem existsUnique_evalOps {α : Type*} (i : α → α → α) (n p np : α → α) (o : α) (v : V → α) :
    ∃! g : QuasiWajsbergStarTerm V → α,
      (∀ x, g (.var x) = v x) ∧ g .one = o ∧ (∀ t, g t.neg = n (g t)) ∧
      (∀ t, g t.posPart = p (g t)) ∧ (∀ t, g t.negPart = np (g t)) ∧
      (∀ t₁ t₂, g (t₁.imp t₂) = i (g t₁) (g t₂)) :=
  ⟨QuasiWajsbergStarTerm.evalOps i n p np o v,
    ⟨fun _ ↦ rfl, rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ ↦ rfl, fun _ _ ↦ rfl⟩,
    fun g ⟨hvar, hone, hneg, hpos, hnp, himp⟩ ↦
      evalOps_unique i n p np o v g hvar hone hneg hpos hnp himp⟩

/-- Any map from `QuasiWajsbergStarTerm V` into a `QuasiWajsbergStarAlgebra W` preserving the five
primitive operations coincides with `QuasiWajsbergStarTerm.eval` on its variable restriction. -/
theorem eq_eval_of_map_ops {W : Type*} [QuasiWajsbergStarAlgebra W]
    (g : QuasiWajsbergStarTerm V → W) (hone : g .one = QuasiWajsbergStarAlgebra.qwsOne)
    (hneg : ∀ t, g t.neg = QuasiWajsbergStarAlgebra.qwsNeg (g t))
    (hpos : ∀ t, g t.posPart = QuasiWajsbergStarAlgebra.qwsPos (g t))
    (hnp : ∀ t, g t.negPart = QuasiWajsbergStarAlgebra.qwsNegPart (g t))
    (himp : ∀ t₁ t₂, g (t₁.imp t₂) = QuasiWajsbergStarAlgebra.qwsImp (g t₁) (g t₂)) :
    g = QuasiWajsbergStarTerm.eval (fun x ↦ g (.var x)) :=
  evalOps_unique _ _ _ _ _ _ g (fun _ ↦ rfl) hone hneg hpos hnp himp

/-- Extensionality for operation-preserving maps out of `QuasiWajsbergStarTerm V` into any
`QuasiWajsbergStarAlgebra W`: agreement on propositional variables implies equality everywhere. -/
theorem qwsTerm_hom_ext {W : Type*} [QuasiWajsbergStarAlgebra W]
    {g₁ g₂ : QuasiWajsbergStarTerm V → W}
    (h₁one : g₁ .one = QuasiWajsbergStarAlgebra.qwsOne)
    (h₁neg : ∀ t, g₁ t.neg = QuasiWajsbergStarAlgebra.qwsNeg (g₁ t))
    (h₁pos : ∀ t, g₁ t.posPart = QuasiWajsbergStarAlgebra.qwsPos (g₁ t))
    (h₁np : ∀ t, g₁ t.negPart = QuasiWajsbergStarAlgebra.qwsNegPart (g₁ t))
    (h₁imp : ∀ t₁ t₂, g₁ (t₁.imp t₂) = QuasiWajsbergStarAlgebra.qwsImp (g₁ t₁) (g₁ t₂))
    (h₂one : g₂ .one = QuasiWajsbergStarAlgebra.qwsOne)
    (h₂neg : ∀ t, g₂ t.neg = QuasiWajsbergStarAlgebra.qwsNeg (g₂ t))
    (h₂pos : ∀ t, g₂ t.posPart = QuasiWajsbergStarAlgebra.qwsPos (g₂ t))
    (h₂np : ∀ t, g₂ t.negPart = QuasiWajsbergStarAlgebra.qwsNegPart (g₂ t))
    (h₂imp : ∀ t₁ t₂, g₂ (t₁.imp t₂) = QuasiWajsbergStarAlgebra.qwsImp (g₂ t₁) (g₂ t₂))
    (hvar : ∀ x, g₁ (.var x) = g₂ (.var x)) : g₁ = g₂ := by
  rw [eq_eval_of_map_ops g₁ h₁one h₁neg h₁pos h₁np h₁imp,
    eq_eval_of_map_ops g₂ h₂one h₂neg h₂pos h₂np h₂imp, funext hvar]

/-- Canonical formula translation from `QuasiWajsbergStarTerm V` to Chang's `WajsbergStarTerm V`
expanding `p⁺` to `(p → 1) → 1` and `p⁻` to `(p → ¬1) → ¬1`. -/
def toWajsbergStarTerm : QuasiWajsbergStarTerm V → WajsbergStarTerm V
  | .var x => .var x | .one => .one | .neg p => (toWajsbergStarTerm p).neg
  | .posPart p => (toWajsbergStarTerm p).posPart | .negPart p => (toWajsbergStarTerm p).negPart
  | .imp p q => (toWajsbergStarTerm p).imp (toWajsbergStarTerm q)

/-- Unapplied characterization of `toWajsbergStarTerm` via `QuasiWajsbergStarTerm.evalOps`. -/
theorem toWajsbergStarTerm_def :
    (toWajsbergStarTerm : QuasiWajsbergStarTerm V → WajsbergStarTerm V) =
      QuasiWajsbergStarTerm.evalOps .imp .neg .posPart .negPart .one .var :=
  evalOps_unique _ _ _ _ _ _ _ (fun _ ↦ rfl) rfl (fun _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl)

section ToWajsbergStarTermSimp
variable (p q : QuasiWajsbergStarTerm V)
@[simp, grind =] theorem toWajsbergStarTerm_var (x : V) :
    toWajsbergStarTerm (.var x : QuasiWajsbergStarTerm V) = .var x := by rfl
@[simp, grind =] theorem toWajsbergStarTerm_one :
    toWajsbergStarTerm (.one : QuasiWajsbergStarTerm V) = .one := by rfl
@[simp, grind =] theorem toWajsbergStarTerm_neg :
    toWajsbergStarTerm p.neg = (toWajsbergStarTerm p).neg := by rfl
@[simp, grind =] theorem toWajsbergStarTerm_posPart :
    toWajsbergStarTerm p.posPart = (toWajsbergStarTerm p).posPart := by rfl
@[simp, grind =] theorem toWajsbergStarTerm_negPart :
    toWajsbergStarTerm p.negPart = (toWajsbergStarTerm p).negPart := by rfl
@[simp, grind =] theorem toWajsbergStarTerm_imp :
    toWajsbergStarTerm (p.imp q) = (toWajsbergStarTerm p).imp (toWajsbergStarTerm q) := by rfl
@[simp, grind =] theorem toWajsbergStarTerm_zero :
    toWajsbergStarTerm (.zero : QuasiWajsbergStarTerm V) = WajsbergStarTerm.zero := by rfl
@[simp, grind =] theorem toWajsbergStarTerm_sup :
    toWajsbergStarTerm (p.sup q) = (toWajsbergStarTerm p).sup (toWajsbergStarTerm q) := by rfl
end ToWajsbergStarTermSimp

/-- Evaluating `toWajsbergStarTerm p` in any `WajsbergStarAlgebra M` agrees with evaluating `p` in
`M` viewed as a `QuasiWajsbergStarAlgebra`. -/
@[simp, grind =] theorem eval_toWajsbergStarTerm {M : Type*} [WajsbergStarAlgebra M] (v : V → M)
    (p : QuasiWajsbergStarTerm V) :
    WajsbergStarTerm.eval v (toWajsbergStarTerm p) = QuasiWajsbergStarTerm.eval v p := by
  induction p with
  | var _ | one => rfl
  | neg _ ih | posPart _ ih | negPart _ ih => simp [ih]
  | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]

/-- Canonical inclusion of `(→, ¬, 1)`-formulas `WajsbergStarTerm V` into
`QuasiWajsbergStarTerm V`. -/
def toQuasiWajsbergStarTerm : WajsbergStarTerm V → QuasiWajsbergStarTerm V
  | .var x => .var x | .one => .one | .neg r => (toQuasiWajsbergStarTerm r).neg
  | .imp r s => (toQuasiWajsbergStarTerm r).imp (toQuasiWajsbergStarTerm s)

/-- Unapplied characterization of `toQuasiWajsbergStarTerm` via `WajsbergStarTerm.evalOps`. -/
theorem toQuasiWajsbergStarTerm_def :
    (toQuasiWajsbergStarTerm : WajsbergStarTerm V → QuasiWajsbergStarTerm V) =
      WajsbergStarTerm.evalOps .imp .neg .one .var := by
  funext p; induction p with
  | var _ | one => rfl | neg _ ih => simp [toQuasiWajsbergStarTerm, ih]
  | imp _ _ ih₁ ih₂ => simp [toQuasiWajsbergStarTerm, ih₁, ih₂]

section ToQuasiWajsbergStarTermSimp
variable (p q : WajsbergStarTerm V)
@[simp, grind =] theorem toQuasiWajsbergStarTerm_var (x : V) :
    toQuasiWajsbergStarTerm (.var x : WajsbergStarTerm V) = .var x := by rfl
@[simp, grind =] theorem toQuasiWajsbergStarTerm_one :
    toQuasiWajsbergStarTerm (.one : WajsbergStarTerm V) = .one := by rfl
@[simp, grind =] theorem toQuasiWajsbergStarTerm_neg :
    toQuasiWajsbergStarTerm p.neg = (toQuasiWajsbergStarTerm p).neg := by rfl
@[simp, grind =] theorem toQuasiWajsbergStarTerm_imp :
    toQuasiWajsbergStarTerm (p.imp q) =
      (toQuasiWajsbergStarTerm p).imp (toQuasiWajsbergStarTerm q) := by rfl
/-- Left-inverse round-trip identity for `toQuasiWajsbergStarTerm` and `toWajsbergStarTerm`. -/
@[simp, grind =] theorem toWajsbergStarTerm_toQuasiWajsbergStarTerm :
    toWajsbergStarTerm (toQuasiWajsbergStarTerm p) = p := by
  induction p with
  | var _ | one => rfl | neg _ ih => simp [ih] | imp _ _ ih₁ ih₂ => simp [ih₁, ih₂]
end ToQuasiWajsbergStarTermSimp

end FreeAlgebra

/-! ### Axiom Schemas `(Q1)`–`(Q11)`, Rules `(R1)`–`(R3)`, Proof Sequences, and Theories -/

namespace QuasiMVStarLogic

/-- Hilbert-style axiom schemas `(Q1)`–`(Q11)` of $\mathrm{q}\mathcal{L}^*$. Each bidirectional
schema `a ↔ b` contributes directional implication constructors `*_lr` (`a → b`) and `*_rl`
(`b → a`). -/
inductive IsAxiom {V : Type*} : QuasiWajsbergStarTerm V → Prop
  /-- `(Q1)` left-to-right: `(p → q) → (¬q → ¬p)`. -/
  | q1_lr (p q : QuasiWajsbergStarTerm V) : IsAxiom ((p.imp q).imp (q.neg.imp p.neg))
  /-- `(Q1)` right-to-left: `(¬q → ¬p) → (p → q)`. -/
  | q1_rl (p q : QuasiWajsbergStarTerm V) : IsAxiom ((q.neg.imp p.neg).imp (p.imp q))
  /-- `(Q2)` left-to-right: `1 → ((1 → p) → 1)`. -/
  | q2_lr (p : QuasiWajsbergStarTerm V) :
      IsAxiom (QuasiWajsbergStarTerm.imp .one ((QuasiWajsbergStarTerm.imp .one p).imp .one))
  /-- `(Q2)` right-to-left: `((1 → p) → 1) → 1`. -/
  | q2_rl (p : QuasiWajsbergStarTerm V) :
      IsAxiom (((QuasiWajsbergStarTerm.imp .one p).imp .one).imp .one)
  /-- `(Q3)` left-to-right: `p → ((q → q) → p)`. -/
  | q3_lr (p q : QuasiWajsbergStarTerm V) : IsAxiom (p.imp ((q.imp q).imp p))
  /-- `(Q3)` right-to-left: `((q → q) → p) → p`. -/
  | q3_rl (p q : QuasiWajsbergStarTerm V) : IsAxiom (((q.imp q).imp p).imp p)
  /-- `(Q4)` left-to-right: `(p → q) → ((q⁺ → p⁻) → (p⁺ → q⁻))`. -/
  | q4_lr (p q : QuasiWajsbergStarTerm V) :
      IsAxiom ((p.imp q).imp ((q.posPart.imp p.negPart).imp (p.posPart.imp q.negPart)))
  /-- `(Q4)` right-to-left: `((q⁺ → p⁻) → (p⁺ → q⁻)) → (p → q)`. -/
  | q4_rl (p q : QuasiWajsbergStarTerm V) :
      IsAxiom (((q.posPart.imp p.negPart).imp (p.posPart.imp q.negPart)).imp (p.imp q))
  /-- `(Q5)` left-to-right: `¬(p → q) → (q → p)`. -/
  | q5_lr (p q : QuasiWajsbergStarTerm V) : IsAxiom ((p.imp q).neg.imp (q.imp p))
  /-- `(Q5)` right-to-left: `(q → p) → ¬(p → q)`. -/
  | q5_rl (p q : QuasiWajsbergStarTerm V) : IsAxiom ((q.imp p).imp (p.imp q).neg)
  /-- `(Q6)` left-to-right: `(p → (¬p → q))⁺ → (p⁺ → (¬p⁺ → q⁺))`. -/
  | q6_lr (p q : QuasiWajsbergStarTerm V) :
      IsAxiom ((p.imp (p.neg.imp q)).posPart.imp (p.posPart.imp (p.posPart.neg.imp q.posPart)))
  /-- `(Q6)` right-to-left: `(p⁺ → (¬p⁺ → q⁺)) → (p → (¬p → q))⁺`. -/
  | q6_rl (p q : QuasiWajsbergStarTerm V) :
      IsAxiom ((p.posPart.imp (p.posPart.neg.imp q.posPart)).imp (p.imp (p.neg.imp q)).posPart)
  /-- `(Q7)` left-to-right: `(p → (q ∨ r)) → ((p → r) ∨ (p → q))`. -/
  | q7_lr (p q r : QuasiWajsbergStarTerm V) :
      IsAxiom ((p.imp (q.sup r)).imp ((p.imp r).sup (p.imp q)))
  /-- `(Q7)` right-to-left: `((p → r) ∨ (p → q)) → (p → (q ∨ r))`. -/
  | q7_rl (p q r : QuasiWajsbergStarTerm V) :
      IsAxiom (((p.imp r).sup (p.imp q)).imp (p.imp (q.sup r)))
  /-- `(Q8)` left-to-right: `(p ∨ (q ∨ r)) → ((p ∨ q) ∨ r)`. -/
  | q8_lr (p q r : QuasiWajsbergStarTerm V) : IsAxiom ((p.sup (q.sup r)).imp ((p.sup q).sup r))
  /-- `(Q8)` right-to-left: `((p ∨ q) ∨ r) → (p ∨ (q ∨ r))`. -/
  | q8_rl (p q r : QuasiWajsbergStarTerm V) : IsAxiom (((p.sup q).sup r).imp (p.sup (q.sup r)))
  /-- `(Q9)`: `((p → 1) → ((q → 1) → r)) → ((q → 1) → ((p → 1) → r))`. -/
  | q9 (p q r : QuasiWajsbergStarTerm V) :
      IsAxiom (((p.imp .one).imp ((q.imp .one).imp r)).imp
        ((q.imp .one).imp ((p.imp .one).imp r)))
  /-- `(Q10)`: `p → 1`. -/
  | q10 (p : QuasiWajsbergStarTerm V) : IsAxiom (p.imp .one)
  /-- `(Q11)` positive part, left-to-right: `((1 → 1) → p⁺) → ((p → 1) → 1)`. -/
  | q11_pos_lr (p : QuasiWajsbergStarTerm V) :
      IsAxiom (((QuasiWajsbergStarTerm.imp .one .one).imp p.posPart).imp ((p.imp .one).imp .one))
  /-- `(Q11)` positive part, right-to-left: `((p → 1) → 1) → ((1 → 1) → p⁺)`. -/
  | q11_pos_rl (p : QuasiWajsbergStarTerm V) :
      IsAxiom (((p.imp .one).imp .one).imp ((QuasiWajsbergStarTerm.imp .one .one).imp p.posPart))
  /-- `(Q11)` negative part, left-to-right: `((1 → 1) → p⁻) → ((p → ¬1) → ¬1)`. -/
  | q11_neg_lr (p : QuasiWajsbergStarTerm V) :
      IsAxiom (((QuasiWajsbergStarTerm.imp .one .one).imp p.negPart).imp
        ((p.imp (.neg .one)).imp (.neg .one)))
  /-- `(Q11)` negative part, right-to-left: `((p → ¬1) → ¬1) → ((1 → 1) → p⁻)`. -/
  | q11_neg_rl (p : QuasiWajsbergStarTerm V) :
      IsAxiom (((p.imp (.neg .one)).imp (.neg .one)).imp
        ((QuasiWajsbergStarTerm.imp .one .one).imp p.negPart))

section AxiomApi
variable {V W : Type*} {φ : QuasiWajsbergStarTerm V}
/-- Axiom schemas of $\mathrm{q}\mathcal{L}^*$ are closed under simultaneous substitution. -/
theorem IsAxiom.bind (σ : V → QuasiWajsbergStarTerm W) (h : IsAxiom φ) : IsAxiom (φ.bind σ) := by
  cases h with
  | q1_lr p q => exact .q1_lr (p.bind σ) (q.bind σ)
  | q1_rl p q => exact .q1_rl (p.bind σ) (q.bind σ)
  | q2_lr p => exact .q2_lr (p.bind σ) | q2_rl p => exact .q2_rl (p.bind σ)
  | q3_lr p q => exact .q3_lr (p.bind σ) (q.bind σ)
  | q3_rl p q => exact .q3_rl (p.bind σ) (q.bind σ)
  | q4_lr p q => exact .q4_lr (p.bind σ) (q.bind σ)
  | q4_rl p q => exact .q4_rl (p.bind σ) (q.bind σ)
  | q5_lr p q => exact .q5_lr (p.bind σ) (q.bind σ)
  | q5_rl p q => exact .q5_rl (p.bind σ) (q.bind σ)
  | q6_lr p q => exact .q6_lr (p.bind σ) (q.bind σ)
  | q6_rl p q => exact .q6_rl (p.bind σ) (q.bind σ)
  | q7_lr p q r => exact .q7_lr (p.bind σ) (q.bind σ) (r.bind σ)
  | q7_rl p q r => exact .q7_rl (p.bind σ) (q.bind σ) (r.bind σ)
  | q8_lr p q r => exact .q8_lr (p.bind σ) (q.bind σ) (r.bind σ)
  | q8_rl p q r => exact .q8_rl (p.bind σ) (q.bind σ) (r.bind σ)
  | q9 p q r => exact .q9 (p.bind σ) (q.bind σ) (r.bind σ) | q10 p => exact .q10 (p.bind σ)
  | q11_pos_lr p => exact .q11_pos_lr (p.bind σ) | q11_pos_rl p => exact .q11_pos_rl (p.bind σ)
  | q11_neg_lr p => exact .q11_neg_lr (p.bind σ) | q11_neg_rl p => exact .q11_neg_rl (p.bind σ)
/-- Axiom schemas of $\mathrm{q}\mathcal{L}^*$ are closed under variable renaming. -/
theorem IsAxiom.map (f : V → W) (h : IsAxiom φ) : IsAxiom (φ.map f) :=
  h.bind (fun x ↦ .var (f x))
/-- Every axiom instance of $\mathrm{q}\mathcal{L}^*$ has implication as its outermost
connective. -/
theorem IsAxiom.exists_imp (h : IsAxiom φ) : ∃ a b : QuasiWajsbergStarTerm V, φ = a.imp b := by
  cases h <;> exact ⟨_, _, rfl⟩
/-- Negative witness: `1` is not an axiom schema instance of $\mathrm{q}\mathcal{L}^*$. -/
theorem not_isAxiom_one : ¬ IsAxiom (.one : QuasiWajsbergStarTerm V) := fun h ↦ by cases h
/-- Negative witness: `¬1` is not an axiom schema instance of $\mathrm{q}\mathcal{L}^*$. -/
theorem not_isAxiom_neg_one : ¬ IsAxiom (.neg (.one : QuasiWajsbergStarTerm V)) :=
  fun h ↦ by cases h
/-- Negative witness: no propositional variable is an axiom schema instance. -/
theorem not_isAxiom_var (x : V) : ¬ IsAxiom (.var x : QuasiWajsbergStarTerm V) :=
  fun h ↦ by cases h
end AxiomApi

/-- Syntactic derivability `Γ ⊢_{qL*} φ` in $\mathrm{q}\mathcal{L}^*$ from premise set `Γ`, axiom
schemas `(Q1)`–`(Q11)`, and deduction rules `(R1)`–`(R3)`. -/
inductive Derivable {V : Type*} (Γ : Set (QuasiWajsbergStarTerm V)) :
    QuasiWajsbergStarTerm V → Prop
  /-- Axiom rule: every instance of `(Q1)`–`(Q11)` is derivable. -/
  | ax {φ : QuasiWajsbergStarTerm V} (h : IsAxiom φ) : Derivable Γ φ
  /-- Premise rule: every member of `Γ` is derivable from `Γ`. -/
  | hyp {φ : QuasiWajsbergStarTerm V} (h : φ ∈ Γ) : Derivable Γ φ
  /-- `(R1)` Guarded modus ponens: `p, p → q ⊢ (r → r) → q`. -/
  | r1 {p q r : QuasiWajsbergStarTerm V} (hp : Derivable Γ p)
      (hpq : Derivable Γ (p.imp q)) : Derivable Γ ((r.imp r).imp q)
  /-- `(R2)` Self-implication elimination on implications: `(r → r) → (p → q) ⊢ p → q`. -/
  | r2 {p q r : QuasiWajsbergStarTerm V}
      (h : Derivable Γ ((r.imp r).imp (p.imp q))) : Derivable Γ (p.imp q)
  /-- `(R3)` Implicational transitivity rule: `p → q, r → t ⊢ (q → r) → (p → t)`. -/
  | r3 {p q r t : QuasiWajsbergStarTerm V} (hpq : Derivable Γ (p.imp q))
      (hrt : Derivable Γ (r.imp t)) : Derivable Γ ((q.imp r).imp (p.imp t))

section ProofSeq
variable {V : Type*} (Γ : Set (QuasiWajsbergStarTerm V))

/-- Single deduction step by `(R1)`, `(R2)`, or `(R3)` from formulas `ψ₁` and `ψ₂` to `φ`
(where single-premise rule `(R2)` uses `ψ₁`, allowing `ψ₂ = ψ₁`). -/
def IsRuleStep (ψ₁ ψ₂ φ : QuasiWajsbergStarTerm V) : Prop :=
  (∃ p q r : QuasiWajsbergStarTerm V, ψ₁ = p ∧ ψ₂ = p.imp q ∧ φ = (r.imp r).imp q) ∨
  (∃ p q r : QuasiWajsbergStarTerm V, ψ₁ = (r.imp r).imp (p.imp q) ∧ φ = p.imp q) ∨
  (∃ p q r t : QuasiWajsbergStarTerm V,
    ψ₁ = p.imp q ∧ ψ₂ = r.imp t ∧ φ = (q.imp r).imp (p.imp t))
theorem isRuleStep_def (ψ₁ ψ₂ φ : QuasiWajsbergStarTerm V) :
    IsRuleStep ψ₁ ψ₂ φ =
      ((∃ p q r : QuasiWajsbergStarTerm V, ψ₁ = p ∧ ψ₂ = p.imp q ∧ φ = (r.imp r).imp q) ∨
      (∃ p q r : QuasiWajsbergStarTerm V, ψ₁ = (r.imp r).imp (p.imp q) ∧ φ = p.imp q) ∨
      (∃ p q r t : QuasiWajsbergStarTerm V,
        ψ₁ = p.imp q ∧ ψ₂ = r.imp t ∧ φ = (q.imp r).imp (p.imp t))) := by rfl
@[simp, grind =] theorem isRuleStep_iff (ψ₁ ψ₂ φ : QuasiWajsbergStarTerm V) :
    IsRuleStep ψ₁ ψ₂ φ ↔
      (∃ p q r : QuasiWajsbergStarTerm V, ψ₁ = p ∧ ψ₂ = p.imp q ∧ φ = (r.imp r).imp q) ∨
      (∃ p q r : QuasiWajsbergStarTerm V, ψ₁ = (r.imp r).imp (p.imp q) ∧ φ = p.imp q) ∨
      (∃ p q r t : QuasiWajsbergStarTerm V,
        ψ₁ = p.imp q ∧ ψ₂ = r.imp t ∧ φ = (q.imp r).imp (p.imp t)) := by rfl

/-- A finite sequence `seq : Fin n → QuasiWajsbergStarTerm V` of length `n ≥ 1` is a Hilbert proof
from `Γ` to `φ` if its final formula is `φ` and each entry `seq i` is an axiom, belongs to `Γ`, or
is obtained from strictly earlier entries `seq j`, `seq k` (`j, k < i`) via `(R1)`–`(R3)`. -/
def IsProofSeq {n : ℕ} (hn : 1 ≤ n) (seq : Fin n → QuasiWajsbergStarTerm V)
    (φ : QuasiWajsbergStarTerm V) : Prop :=
  seq ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = φ ∧
    ∀ i : Fin n, IsAxiom (seq i) ∨ seq i ∈ Γ ∨
      ∃ j k : Fin n, j < i ∧ k < i ∧ IsRuleStep (seq j) (seq k) (seq i)
theorem isProofSeq_def {n : ℕ} (hn : 1 ≤ n) (seq : Fin n → QuasiWajsbergStarTerm V)
    (φ : QuasiWajsbergStarTerm V) :
    IsProofSeq Γ hn seq φ = (seq ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = φ ∧
      ∀ i : Fin n, IsAxiom (seq i) ∨ seq i ∈ Γ ∨
        ∃ j k : Fin n, j < i ∧ k < i ∧ IsRuleStep (seq j) (seq k) (seq i)) := by rfl
@[simp] theorem isProofSeq_iff {n : ℕ} (hn : 1 ≤ n) (seq : Fin n → QuasiWajsbergStarTerm V)
    (φ : QuasiWajsbergStarTerm V) :
    IsProofSeq Γ hn seq φ ↔ seq ⟨n - 1, Nat.sub_lt hn Nat.zero_lt_one⟩ = φ ∧
      ∀ i : Fin n, IsAxiom (seq i) ∨ seq i ∈ Γ ∨
        ∃ j k : Fin n, j < i ∧ k < i ∧ IsRuleStep (seq j) (seq k) (seq i) := by rfl

/-- Existence of a finite Hilbert proof sequence $q_1, \dots, q_n$ ($n \ge 1$) from `Γ` to `φ`. -/
def ExistsProofSeq (φ : QuasiWajsbergStarTerm V) : Prop :=
  ∃ (n : ℕ) (hn : 1 ≤ n) (seq : Fin n → QuasiWajsbergStarTerm V), IsProofSeq Γ hn seq φ
theorem existsProofSeq_def (φ : QuasiWajsbergStarTerm V) :
    ExistsProofSeq Γ φ =
      (∃ (n : ℕ) (hn : 1 ≤ n) (seq : Fin n → QuasiWajsbergStarTerm V),
        IsProofSeq Γ hn seq φ) := by rfl
@[simp] theorem existsProofSeq_iff (φ : QuasiWajsbergStarTerm V) :
    ExistsProofSeq Γ φ ↔
      ∃ (n : ℕ) (hn : 1 ≤ n) (seq : Fin n → QuasiWajsbergStarTerm V), IsProofSeq Γ hn seq φ := by
  rfl
end ProofSeq

private lemma existsProofSeq_of_ruleStep {V : Type*} {Γ : Set (QuasiWajsbergStarTerm V)}
    {ψ₁ ψ₂ φ : QuasiWajsbergStarTerm V} (h₁ : ExistsProofSeq Γ ψ₁) (h₂ : ExistsProofSeq Γ ψ₂)
    (hrule : IsRuleStep ψ₁ ψ₂ φ) : ExistsProofSeq Γ φ := by
  rcases h₁ with ⟨n₁, hn₁, s₁, hl₁, hs₁⟩; rcases h₂ with ⟨n₂, hn₂, s₂, hl₂, hs₂⟩
  let seq : Fin (n₁ + n₂ + 1) → QuasiWajsbergStarTerm V := fun i ↦
    if hi₁ : i.1 < n₁ then s₁ ⟨i.1, hi₁⟩
    else if hi₂ : i.1 < n₁ + n₂ then s₂ ⟨i.1 - n₁, by omega⟩ else φ
  have hAt₁ : ∀ m (hm : m < n₁) (hmn : m < n₁ + n₂ + 1), seq ⟨m, hmn⟩ = s₁ ⟨m, hm⟩ :=
    fun m hm _ ↦ by simp only [seq, hm, ↓reduceDIte]
  have hAt₂ : ∀ m (hm : m < n₂) (hmn : n₁ + m < n₁ + n₂ + 1), seq ⟨n₁ + m, hmn⟩ = s₂ ⟨m, hm⟩ :=
    fun m hm _ ↦ by simp only [seq, show ¬(n₁ + m < n₁) by omega, show n₁ + m < n₁ + n₂ by omega,
      ↓reduceDIte, Nat.add_sub_cancel_left]
  refine ⟨n₁ + n₂ + 1, by omega, seq, ?_, fun i ↦ ?_⟩
  · simp only [seq, show ¬(n₁ + n₂ + 1 - 1 < n₁) by omega,
      show ¬(n₁ + n₂ + 1 - 1 < n₁ + n₂) by omega, ↓reduceDIte]
  · by_cases hi₁ : i.1 < n₁
    · have hseq : seq i = s₁ ⟨i.1, hi₁⟩ := hAt₁ i.1 hi₁ i.2
      rcases hs₁ ⟨i.1, hi₁⟩ with hax | hmem | ⟨j, k, hj, hk, hr⟩
      · exact Or.inl (hseq ▸ hax)
      · exact Or.inr (Or.inl (hseq ▸ hmem))
      · have hj' : j.1 < i.1 := Fin.lt_def.mp hj; have hk' : k.1 < i.1 := Fin.lt_def.mp hk
        refine Or.inr (Or.inr ⟨⟨j.1, by omega⟩, ⟨k.1, by omega⟩,
          Fin.lt_def.mpr hj', Fin.lt_def.mpr hk', ?_⟩)
        rw [hAt₁ j.1 j.2, hAt₁ k.1 k.2, hseq]; exact hr
    · by_cases hi₂ : i.1 < n₁ + n₂
      · have hsub : i.1 - n₁ < n₂ := by omega
        have hseq : seq i = s₂ ⟨i.1 - n₁, hsub⟩ := by
          simpa only [show n₁ + (i.1 - n₁) = i.1 by omega] using hAt₂ (i.1 - n₁) hsub (by omega)
        rcases hs₂ ⟨i.1 - n₁, hsub⟩ with hax | hmem | ⟨j, k, hj, hk, hr⟩
        · exact Or.inl (hseq ▸ hax)
        · exact Or.inr (Or.inl (hseq ▸ hmem))
        · have hj' : j.1 < i.1 - n₁ := Fin.lt_def.mp hj
          have hk' : k.1 < i.1 - n₁ := Fin.lt_def.mp hk
          refine Or.inr (Or.inr ⟨⟨n₁ + j.1, by omega⟩, ⟨n₁ + k.1, by omega⟩,
            Fin.lt_def.mpr (show n₁ + j.1 < i.1 by omega),
            Fin.lt_def.mpr (show n₁ + k.1 < i.1 by omega), ?_⟩)
          rw [hAt₂ j.1 j.2, hAt₂ k.1 k.2, hseq]; exact hr
      · have hseq : seq i = φ := by simp only [seq, hi₁, hi₂, ↓reduceDIte]
        refine Or.inr (Or.inr ⟨⟨n₁ - 1, by omega⟩, ⟨n₁ + (n₂ - 1), by omega⟩,
          Fin.lt_def.mpr (show n₁ - 1 < i.1 by omega),
          Fin.lt_def.mpr (show n₁ + (n₂ - 1) < i.1 by omega), ?_⟩)
        rw [hAt₁ (n₁ - 1) (by omega), hAt₂ (n₂ - 1) (by omega), hl₁, hl₂, hseq]; exact hrule

/-- Equivalence between finite sequence-based Hilbert proofs and inductive derivability in
$\mathrm{q}\mathcal{L}^*$. -/
theorem existsProofSeq_iff_derivable {V : Type*} {Γ : Set (QuasiWajsbergStarTerm V)}
    {φ : QuasiWajsbergStarTerm V} : ExistsProofSeq Γ φ ↔ Derivable Γ φ := by
  constructor
  · rintro ⟨n, hn, seq, hlast, hstep⟩
    have hall : ∀ m (hm : m < n), Derivable Γ (seq ⟨m, hm⟩) := fun m ↦ by
      induction m using Nat.strong_induction_on with
      | ind m ih =>
        intro hm; rcases hstep ⟨m, hm⟩ with hax | hmem | ⟨j, k, hj, hk, hrule⟩
        · exact .ax hax
        · exact .hyp hmem
        · have dj := ih j.1 (Fin.lt_def.mp hj) j.2; have dk := ih k.1 (Fin.lt_def.mp hk) k.2
          rcases hrule with ⟨p, q, r, rfl, hpq, hφ⟩ | ⟨p, q, r, h1, hφ⟩ | ⟨p, q, r, t, h1, h2, hφ⟩
          · rw [hφ]; exact .r1 dj (hpq ▸ dk)
          · rw [hφ]; exact .r2 (h1 ▸ dj)
          · rw [hφ]; exact .r3 (h1 ▸ dj) (h2 ▸ dk)
    exact hlast ▸ hall (n - 1) (Nat.sub_lt hn Nat.zero_lt_one)
  · intro h; induction h with
    | ax hax => exact ⟨1, le_rfl, fun _ ↦ _, rfl, fun _ ↦ Or.inl hax⟩
    | hyp hmem => exact ⟨1, le_rfl, fun _ ↦ _, rfl, fun _ ↦ Or.inr (Or.inl hmem)⟩
    | @r1 p q r _ _ ih₁ ih₂ =>
      exact existsProofSeq_of_ruleStep ih₁ ih₂ (Or.inl ⟨p, q, r, rfl, rfl, rfl⟩)
    | @r2 p q r _ ih =>
      exact existsProofSeq_of_ruleStep ih ih (Or.inr (Or.inl ⟨p, q, r, rfl, rfl⟩))
    | @r3 p q r t _ _ ih₁ ih₂ =>
      exact existsProofSeq_of_ruleStep ih₁ ih₂ (Or.inr (Or.inr ⟨p, q, r, t, rfl, rfl, rfl⟩))

/-- Predicate `IsTheorem φ` (`⊢_{qL*} φ`) asserting `∅ ⊢_{qL*} φ` in $\mathrm{q}\mathcal{L}^*$. -/
def IsTheorem {V : Type*} : QuasiWajsbergStarTerm V → Prop := Derivable ∅
theorem isTheorem_def {V : Type*} (φ : QuasiWajsbergStarTerm V) :
    IsTheorem φ = Derivable ∅ φ := by rfl
@[simp, grind =] theorem isTheorem_iff {V : Type*} (φ : QuasiWajsbergStarTerm V) :
    IsTheorem φ ↔ Derivable ∅ φ := by rfl
/-- Equivalence between premise-free Hilbert proof sequences and `IsTheorem`. -/
theorem existsProofSeq_empty_iff_isTheorem {V : Type*} (φ : QuasiWajsbergStarTerm V) :
    ExistsProofSeq ∅ φ ↔ IsTheorem φ := existsProofSeq_iff_derivable

/-- The set `Theor_{qL*}` of all theorems of $\mathrm{q}\mathcal{L}^*$ over variables `V`. -/
def theoremSet (V : Type*) : Set (QuasiWajsbergStarTerm V) := {φ | IsTheorem φ}
theorem theoremSet_def (V : Type*) : theoremSet V = {φ | IsTheorem φ} := by rfl
@[simp, grind =] theorem mem_theoremSet_iff {V : Type*} (φ : QuasiWajsbergStarTerm V) :
    φ ∈ theoremSet V ↔ IsTheorem φ := by rfl

/-- Deductive closure `Γ^⊢ = {φ ∈ F(V) | Γ ⊢ φ}` of a formula set `Γ`. -/
def dedClosure {V : Type*} (Γ : Set (QuasiWajsbergStarTerm V)) :
    Set (QuasiWajsbergStarTerm V) := {φ | Derivable Γ φ}
theorem dedClosure_def {V : Type*} (Γ : Set (QuasiWajsbergStarTerm V)) :
    dedClosure Γ = {φ | Derivable Γ φ} := by rfl
@[simp, grind =] theorem mem_dedClosure_iff {V : Type*} {Γ : Set (QuasiWajsbergStarTerm V)}
    (φ : QuasiWajsbergStarTerm V) : φ ∈ dedClosure Γ ↔ Derivable Γ φ := by rfl

/-- A subset `Θ ⊆ F(V)` is a *$\mathrm{q}\mathcal{L}^*$-theory* if `Θ^⊢ = Θ`. -/
def IsTheory {V : Type*} (Θ : Set (QuasiWajsbergStarTerm V)) : Prop := dedClosure Θ = Θ
theorem isTheory_def {V : Type*} (Θ : Set (QuasiWajsbergStarTerm V)) :
    IsTheory Θ = (dedClosure Θ = Θ) := by rfl
@[simp, grind =] theorem isTheory_iff {V : Type*} (Θ : Set (QuasiWajsbergStarTerm V)) :
    IsTheory Θ ↔ dedClosure Θ = Θ := by rfl

/-- Bidirectional provable equivalence `⊢ p ↔ q` in $\mathrm{q}\mathcal{L}^*$: both `p → q` and
`q → p` are theorems. -/
def ProvablyEquiv {V : Type*} (p q : QuasiWajsbergStarTerm V) : Prop :=
  IsTheorem (p.imp q) ∧ IsTheorem (q.imp p)
theorem provablyEquiv_def {V : Type*} (p q : QuasiWajsbergStarTerm V) :
    ProvablyEquiv p q = (IsTheorem (p.imp q) ∧ IsTheorem (q.imp p)) := by rfl
@[simp, grind =] theorem provablyEquiv_iff {V : Type*} (p q : QuasiWajsbergStarTerm V) :
    ProvablyEquiv p q ↔ IsTheorem (p.imp q) ∧ IsTheorem (q.imp p) := by rfl

section DerivableAndTheoryApi
variable {V W : Type*} {Γ Δ Θ : Set (QuasiWajsbergStarTerm V)} {φ p q : QuasiWajsbergStarTerm V}
/-- Monotonicity (weakening) of `Derivable` with respect to premise inclusion. -/
theorem Derivable.mono (hsub : Γ ⊆ Δ) (h : Derivable Γ φ) : Derivable Δ φ := by
  induction h with
  | ax hax => exact .ax hax | hyp hmem => exact .hyp (hsub hmem)
  | r1 _ _ ih₁ ih₂ => exact .r1 ih₁ ih₂ | r2 _ ih => exact .r2 ih
  | r3 _ _ ih₁ ih₂ => exact .r3 ih₁ ih₂
/-- Cut (transitivity) rule for `Derivable`. -/
theorem Derivable.cut (hΔ : ∀ ψ ∈ Δ, Derivable Γ ψ) (hφ : Derivable Δ φ) : Derivable Γ φ := by
  induction hφ with
  | ax hax => exact .ax hax | hyp hmem => exact hΔ _ hmem
  | r1 _ _ ih₁ ih₂ => exact .r1 ih₁ ih₂ | r2 _ ih => exact .r2 ih
  | r3 _ _ ih₁ ih₂ => exact .r3 ih₁ ih₂
/-- Structurality (simultaneous substitution invariance) of `Derivable`. -/
theorem Derivable.bind (σ : V → QuasiWajsbergStarTerm W) (h : Derivable Γ φ) :
    Derivable (QuasiWajsbergStarTerm.bind σ '' Γ) (φ.bind σ) := by
  induction h with
  | ax hax => exact .ax (hax.bind σ) | hyp hmem => exact .hyp ⟨_, hmem, rfl⟩
  | r1 _ _ ih₁ ih₂ => exact .r1 ih₁ ih₂ | r2 _ ih => exact .r2 ih
  | r3 _ _ ih₁ ih₂ => exact .r3 ih₁ ih₂
/-- Variable-renaming invariance of `Derivable`. -/
theorem Derivable.map (f : V → W) (h : Derivable Γ φ) :
    Derivable (QuasiWajsbergStarTerm.map f '' Γ) (φ.map f) := h.bind (fun x ↦ .var (f x))
/-- Whenever every premise in `Γ` is an implication, every formula derivable from `Γ` is also an
implication. -/
theorem Derivable.exists_imp_of_forall_imp
    (hΓ : ∀ ψ ∈ Γ, ∃ a b : QuasiWajsbergStarTerm V, ψ = a.imp b) (h : Derivable Γ φ) :
    ∃ a b : QuasiWajsbergStarTerm V, φ = a.imp b := by
  induction h with
  | ax hax => exact hax.exists_imp | hyp hmem => exact hΓ _ hmem
  | r1 _ _ _ _ | r2 _ _ | r3 _ _ _ _ => exact ⟨_, _, rfl⟩
/-- Every axiom instance of $\mathrm{q}\mathcal{L}^*$ is a theorem. -/
theorem IsAxiom.isTheorem (h : IsAxiom φ) : IsTheorem φ := .ax h
/-- Every theorem of $\mathrm{q}\mathcal{L}^*$ is an implication `a → b`. -/
theorem IsTheorem.exists_imp (h : IsTheorem φ) : ∃ a b : QuasiWajsbergStarTerm V, φ = a.imp b :=
  Derivable.exists_imp_of_forall_imp (fun _ hm ↦ False.elim hm) h
/-- Theorems of $\mathrm{q}\mathcal{L}^*$ are closed under simultaneous substitution. -/
theorem IsTheorem.bind (σ : V → QuasiWajsbergStarTerm W) (h : IsTheorem φ) :
    IsTheorem (φ.bind σ) := by have hb := Derivable.bind σ h; rwa [Set.image_empty] at hb
/-- Theorems of $\mathrm{q}\mathcal{L}^*$ are closed under variable renaming. -/
theorem IsTheorem.map (f : V → W) (h : IsTheorem φ) : IsTheorem (φ.map f) :=
  h.bind (fun x ↦ .var (f x))
/-- Every theorem is derivable from an arbitrary premise set `Γ`. -/
theorem IsTheorem.derivable (h : IsTheorem φ) : Derivable Γ φ :=
  Derivable.mono (Set.empty_subset Γ) h
/-- Extensive property of deductive closure: `Γ ⊆ Γ^⊢`. -/
theorem subset_dedClosure (Γ : Set (QuasiWajsbergStarTerm V)) : Γ ⊆ dedClosure Γ :=
  fun _ hmem ↦ .hyp hmem
/-- Monotonicity of deductive closure: `Γ ⊆ Δ → Γ^⊢ ⊆ Δ^⊢`. -/
theorem dedClosure_mono (hsub : Γ ⊆ Δ) : dedClosure Γ ⊆ dedClosure Δ := fun _ h ↦ h.mono hsub
/-- Idempotence of deductive closure: `(Γ^⊢)^⊢ = Γ^⊢`. -/
@[simp, grind =] theorem dedClosure_idem (Γ : Set (QuasiWajsbergStarTerm V)) :
    dedClosure (dedClosure Γ) = dedClosure Γ :=
  Set.Subset.antisymm (fun _ h ↦ h.cut fun _ hψ ↦ hψ) (subset_dedClosure _)
/-- Characterization of $\mathrm{q}\mathcal{L}^*$-theories via closure under `Derivable`. -/
theorem isTheory_iff_forall_derivable : IsTheory Θ ↔ ∀ ψ, Derivable Θ ψ → ψ ∈ Θ :=
  ⟨fun h _ hψ ↦ h ▸ hψ, fun h ↦ Set.Subset.antisymm (fun ψ hψ ↦ h ψ hψ) (subset_dedClosure Θ)⟩
/-- Any formula derivable from a $\mathrm{q}\mathcal{L}^*$-theory `Θ` belongs to `Θ`. -/
theorem IsTheory.mem_of_derivable (hΘ : IsTheory Θ) (h : Derivable Θ φ) : φ ∈ Θ :=
  (isTheory_iff_forall_derivable.mp hΘ) φ h
/-- Every theorem of $\mathrm{q}\mathcal{L}^*$ belongs to any $\mathrm{q}\mathcal{L}^*$-theory. -/
theorem IsTheory.mem_of_isTheorem (hΘ : IsTheory Θ) (h : IsTheorem φ) : φ ∈ Θ :=
  hΘ.mem_of_derivable h.derivable
/-- Every deductive closure `Γ^⊢` is a $\mathrm{q}\mathcal{L}^*$-theory. -/
theorem isTheory_dedClosure (Γ : Set (QuasiWajsbergStarTerm V)) : IsTheory (dedClosure Γ) :=
  dedClosure_idem Γ
/-- The set `Theor_{qL*}` of all theorems is a $\mathrm{q}\mathcal{L}^*$-theory (`∅^⊢`). -/
theorem isTheory_theoremSet (V : Type*) : IsTheory (theoremSet V) := isTheory_dedClosure ∅
/-- Forward implication extracted from `ProvablyEquiv p q`. -/
theorem ProvablyEquiv.imp_left (h : ProvablyEquiv p q) : IsTheorem (p.imp q) := h.1
/-- Reverse implication extracted from `ProvablyEquiv p q`. -/
theorem ProvablyEquiv.imp_right (h : ProvablyEquiv p q) : IsTheorem (q.imp p) := h.2
/-- Constructor for `ProvablyEquiv p q` from bidirectional axiom instances. -/
theorem ProvablyEquiv.of_isAxiom (hlr : IsAxiom (p.imp q)) (hrl : IsAxiom (q.imp p)) :
    ProvablyEquiv p q := ⟨.ax hlr, .ax hrl⟩
/-- Symmetry of `ProvablyEquiv`. -/
theorem ProvablyEquiv.symm (h : ProvablyEquiv p q) : ProvablyEquiv q p := ⟨h.2, h.1⟩
/-- Standalone symmetry lemma for `ProvablyEquiv`. -/
theorem provablyEquiv_symm (h : ProvablyEquiv p q) : ProvablyEquiv q p := h.symm
/-- Simultaneous substitution preserves `ProvablyEquiv`. -/
theorem ProvablyEquiv.bind (σ : V → QuasiWajsbergStarTerm W) (h : ProvablyEquiv p q) :
    ProvablyEquiv (p.bind σ) (q.bind σ) := ⟨h.1.bind σ, h.2.bind σ⟩
end DerivableAndTheoryApi

end QuasiMVStarLogic

end Papers.arxiv_2503_14081
