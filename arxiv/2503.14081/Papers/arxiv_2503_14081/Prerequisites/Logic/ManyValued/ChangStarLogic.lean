module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization; shared prerequisite from arXiv:2503.13887
   imported by arxiv:2503.14081) from: Lei Cai, Wenjuan Chen, "Strong quasi-MV* algebras and
   their logics", arXiv:2503.13887, https://arxiv.org/abs/2503.13887v1.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties.
   Modifications: mathematical statements and proofs formalized in Lean 4; no endorsement by
   the original authors is implied. See README.md.
-/

public import PaperLib.Algebra.MVStarAlgebra.WajsbergStar
public import Mathlib.Data.Set.Finite.Basic

/-!
# Chang's Paraconsistent Many-Valued Logic $\mathcal{L}^*$

This module develops Chang's paraconsistent many-valued propositional logic $\mathcal{L}^*$ over the
Wajsberg* signature `(→, ¬, 1)` (`WajsbergStarTerm V`), together with the order-designation bridge
on `WajsbergStarAlgebra`, the Hilbert-style axiom schemas `(P1)`–`(P10)` (`IsAxiom`), the deduction
rules `(R1)`–`(R3)` (`Derivable`), the Lindenbaum–Tarski quotient algebra (`LindenbaumAlgebra`),
soundness and strong completeness with respect to `WajsbergStarAlgebra`, compactness, and
paraconsistency / non-deduction-theorem witnesses.

## Main declarations

- `WajsbergStarAlgebra.negPart_posPart`, `WajsbergStarAlgebra.posPart_negPart`,
  `WajsbergStarAlgebra.posPart_posPart`, `WajsbergStarAlgebra.negPart_negPart`,
  `WajsbergStarAlgebra.isDesignated_wsImp_one`, `WajsbergStarAlgebra.isDesignated_iff_posPart_eq`,
  `WajsbergStarAlgebra.posPart_wsImp_self`, `WajsbergStarAlgebra.wsImp_posPart_self`,
  `WajsbergStarAlgebra.wsSup_wsZero_left`, `WajsbergStarAlgebra.isDesignated_iff_wsLe_zero`,
  `WajsbergStarAlgebra.wsLe_iff_isDesignated_wsImp`, `WajsbergStarAlgebra.wsLe_wsNeg_iff`,
  `WajsbergStarAlgebra.wsLe_wsImp_left`, `WajsbergStarAlgebra.wsLe_wsOne`,
  `WajsbergStarAlgebra.wsNeg_wsOne_wsLe`, `WajsbergStarAlgebra.IsDesignated.mp`,
  `WajsbergStarAlgebra.IsDesignated.trans`, `WajsbergStarAlgebra.IsDesignated.negPart`:
  equational order and designation calculus on `WajsbergStarAlgebra`.
- `ChangStarLogic.IsAxiom`, `ChangStarLogic.IsAxiom.bind`, `ChangStarLogic.IsAxiom.map`,
  `ChangStarLogic.not_isAxiom_one`, `ChangStarLogic.not_isAxiom_bot`,
  `ChangStarLogic.not_isAxiom_var`, `ChangStarLogic.IsAxiom.isDesignated`: the ten Hilbert axiom
  schemas `(P1)`–`(P10)` of $\mathcal{L}^*$, substitution closure, negative witnesses, and validity.
- `ChangStarLogic.Derivable`, `ChangStarLogic.IsTheorem`, `ChangStarLogic.Derivable.mono`,
  `ChangStarLogic.Derivable.cut`, `ChangStarLogic.Derivable.bind`, `ChangStarLogic.Derivable.map`,
  `ChangStarLogic.derivable_iff_exists_finite`: syntactic derivability under `(R1)`–`(R3)`,
  structurality, cut, and finiteness.
- `ChangStarLogic.ProvablyEquiv`, `ChangStarLogic.lindenbaumSetoid`,
  `ChangStarLogic.LindenbaumAlgebra`, `ChangStarLogic.LindenbaumAlgebra.mk`,
  `ChangStarLogic.LindenbaumAlgebra.instWajsbergStarAlgebra`, `ChangStarLogic.canonVal`,
  `ChangStarLogic.isDesignated_mk_iff`, `ChangStarLogic.wsLe_mk_iff`: the Lindenbaum–Tarski
  congruence, its `WajsbergStarAlgebra` structure, and the fundamental designation equivalence
  `IsDesignated (mk Γ φ) ↔ Derivable Γ φ`.
- `ChangStarLogic.Derivable.semConsequence`, `ChangStarLogic.derivable_of_semConsequence`,
  `ChangStarLogic.derivable_iff_semConsequence`, `ChangStarLogic.derivable_iff_semConsequence_univ`,
  `ChangStarLogic.isTheorem_iff_semConsequence`,
  `ChangStarLogic.isTheorem_iff_forall_isDesignated`,
  `ChangStarLogic.isTheorem_imp_iff_forall_wsLe`,
  `ChangStarLogic.provablyEquiv_empty_iff_forall_eval_eq`,
  `ChangStarLogic.semConsequence_iff_exists_finite`: soundness, strong completeness across
  universes, equational completeness, and semantic compactness.
- `ChangStarLogic.derivable_imp_iff_derivable_of_empty`,
  `ChangStarLogic.not_derivable_empty_var`, `ChangStarLogic.not_derivable_empty_bot`,
  `ChangStarLogic.not_derivable_pair_var_neg_bot`,
  `ChangStarLogic.not_derivable_empty_var_imp_negPart`,
  `ChangStarLogic.lindenbaumAlgebra_nontrivial`: consistency, paraconsistency (failure of explosion
  `{x, ¬x} ⊬ ¬1`), failure of the classical deduction theorem, and nontrivial witnesses.
-/

@[expose] public section

/-! ### Order and Designation Calculus on `WajsbergStarAlgebra` -/

namespace WajsbergStarAlgebra
section OrderDesignation
variable {M : Type*} [WajsbergStarAlgebra M]

/-- In any Wajsberg* algebra, `(x → 1) → ¬1 = ¬1`. -/
@[simp, grind =] theorem wsImp_wsOne_wsImp_neg_one (x : M) :
    wsImp (wsImp x wsOne) (wsNeg wsOne) = wsNeg wsOne := by
  calc wsImp (wsImp x wsOne) (wsNeg wsOne)
      = wsImp (wsNeg (wsNeg wsOne)) (wsNeg (wsImp x wsOne)) := wsImp_contrapose _ _
    _ = wsImp wsOne (wsImp wsOne x) := by rw [wsNeg_wsNeg, wsNeg_wsImp]
    _ = wsNeg (wsImp (wsImp wsOne x) wsOne) := (wsNeg_wsImp _ _).symm
    _ = wsNeg wsOne := by rw [wsImp_wsOne_left]

/-- The negative part of `x → 1` is `0`. -/
@[simp, grind =] theorem negPart_wsImp_wsOne (x : M) : negPart (wsImp x wsOne) = wsZero := by
  rw [negPart_def, wsImp_wsOne_wsImp_neg_one, wsImp_self]

/-- The negative part of any positive part is `0`: `(x⁺)⁻ = 0`. -/
@[simp, grind =] theorem negPart_posPart (x : M) : negPart (posPart x) = wsZero := by
  rw [posPart_def, negPart_wsImp_wsOne]

/-- The positive part of any negative part is `0`: `(x⁻)⁺ = 0`. -/
@[simp, grind =] theorem posPart_negPart (x : M) : posPart (negPart x) = wsZero := by
  have h := congrArg wsNeg (negPart_posPart (wsNeg x))
  rw [wsNeg_negPart, wsNeg_posPart, wsNeg_wsNeg, wsNeg_wsZero] at h; exact h

/-- Every element `x → 1` is fixed by `posPart`: `(x → 1)⁺ = x → 1`. -/
@[simp, grind =] theorem posPart_wsImp_wsOne (x : M) :
    posPart (wsImp x wsOne) = wsImp x wsOne := by
  have h := wsImp_wsNeg_posPart_negPart (wsImp x wsOne)
  rw [negPart_wsImp_wsOne, wsImp_wsZero, wsNeg_wsNeg] at h; exact h

/-- Every element `x → 1` is designated in any `WajsbergStarAlgebra`. -/
@[simp] theorem isDesignated_wsImp_one (x : M) : IsDesignated (wsImp x wsOne) :=
  ⟨wsImp x wsOne, (posPart_wsImp_wsOne x).symm⟩

/-- Idempotence of the positive part: `(x⁺)⁺ = x⁺`. -/
@[simp, grind =] theorem posPart_posPart (x : M) : posPart (posPart x) = posPart x := by
  rw [posPart_def x, posPart_wsImp_wsOne]

/-- Idempotence of the negative part: `(x⁻)⁻ = x⁻`. -/
@[simp, grind =] theorem negPart_negPart (x : M) : negPart (negPart x) = negPart x := by
  have h := congrArg wsNeg (posPart_posPart (wsNeg x))
  rw [wsNeg_posPart, wsNeg_posPart, wsNeg_wsNeg] at h; exact h

/-- An element is designated iff it equals its own positive part. -/
theorem isDesignated_iff_posPart_eq (x : M) : IsDesignated x ↔ posPart x = x :=
  ⟨fun ⟨c, hc⟩ ↦ by rw [hc, posPart_posPart], fun h ↦ ⟨x, h.symm⟩⟩

/-- `x⁺ = 0` iff `x⁻ = x`. -/
theorem posPart_eq_zero_iff_negPart_eq (x : M) : posPart x = wsZero ↔ negPart x = x := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← h, posPart_negPart]⟩
  have h1 := wsImp_wsNeg_posPart_negPart x; rwa [h, wsNeg_wsZero, wsZero_wsImp] at h1

/-- `x⁻ = 0` iff `x⁺ = x`. -/
theorem negPart_eq_zero_iff_posPart_eq (x : M) : negPart x = wsZero ↔ posPart x = x := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [← h, negPart_posPart]⟩
  have h1 := wsImp_wsNeg_posPart_negPart x; rwa [h, wsImp_wsZero, wsNeg_wsNeg] at h1

private lemma wsImp_posPart_self_cancel (a b : M) :
    wsImp (posPart a) (wsImp (posPart b) (posPart a)) = wsNeg (posPart b) := by
  calc wsImp (posPart a) (wsImp (posPart b) (posPart a))
      = wsImp (posPart b) (wsImp (posPart a) (posPart a)) := by
        simpa only [posPart_def] using
          wsImp_wsOne_swap (wsImp a wsOne) (wsImp b wsOne) (posPart a)
    _ = wsImp (posPart b) wsZero := by rw [wsImp_self]
    _ = wsNeg (posPart b) := wsImp_wsZero _

/-- In any Wajsberg* algebra, `x⁺ → x = x⁻`. -/
theorem posPart_wsImp_self (x : M) : wsImp (posPart x) x = negPart x := by
  calc wsImp (posPart x) x
      = wsImp (posPart x) (wsImp (wsNeg (posPart x)) (negPart x)) := by
        rw [wsImp_wsNeg_posPart_negPart]
    _ = wsImp (posPart x) (wsImp (wsNeg (negPart x)) (wsNeg (wsNeg (posPart x)))) := by
        rw [wsImp_contrapose (wsNeg (posPart x)) (negPart x)]
    _ = wsImp (posPart x) (wsImp (posPart (wsNeg x)) (posPart x)) := by
        rw [wsNeg_negPart, wsNeg_wsNeg]
    _ = wsNeg (posPart (wsNeg x)) := wsImp_posPart_self_cancel x (wsNeg x)
    _ = negPart x := by rw [wsNeg_posPart, wsNeg_wsNeg]

/-- In any Wajsberg* algebra, `x → x⁺ = (¬x)⁺`. -/
theorem wsImp_posPart_self (x : M) : wsImp x (posPart x) = posPart (wsNeg x) := by
  rw [← wsNeg_wsImp, posPart_wsImp_self, wsNeg_negPart]

/-- Joining with `0` on the left yields the positive part: `0 ∨ x = x⁺`. -/
@[simp, grind =] theorem wsSup_wsZero_left (x : M) : wsSup wsZero x = posPart x := by
  rw [wsSup_def, posPart_zero, negPart_zero, wsNeg_wsZero, negPart_zero, wsZero_wsImp,
    posPart_posPart]
  have h1 : negPart (wsImp (negPart x) wsZero) = wsZero := by
    rw [wsImp_wsZero, wsNeg_negPart, negPart_posPart]
  rw [h1, wsImp_self, wsImp_wsZero, wsImp_wsZero, wsNeg_wsNeg]

/-- Joining with `0` on the right yields the positive part: `x ∨ 0 = x⁺`. -/
@[simp, grind =] theorem wsSup_wsZero_right (x : M) : wsSup x wsZero = posPart x := by
  rw [wsSup_comm, wsSup_wsZero_left]

/-- An element is designated iff `0 ≤ x` in the Wajsberg* partial order. -/
theorem isDesignated_iff_wsLe_zero (x : M) : IsDesignated x ↔ wsLe wsZero x := by
  rw [isDesignated_iff_posPart_eq, wsLe_def, wsSup_wsZero_left]

/-- `x ≤ 0` iff `x⁺ = 0`. -/
theorem wsLe_wsZero_iff_posPart_eq_zero (x : M) : wsLe x wsZero ↔ posPart x = wsZero := by
  rw [wsLe_def, wsSup_wsZero_right]

/-- `x ≤ 0` iff `¬x` is designated. -/
theorem wsLe_wsZero_iff_isDesignated_wsNeg (x : M) : wsLe x wsZero ↔ IsDesignated (wsNeg x) := by
  rw [wsLe_wsZero_iff_posPart_eq_zero, isDesignated_iff_posPart_eq,
    ← negPart_eq_zero_iff_posPart_eq, ← wsNeg_posPart]
  exact ⟨fun h ↦ by rw [h, wsNeg_wsZero], fun h ↦ by
    have h1 := congrArg wsNeg h; rw [wsNeg_wsNeg, wsNeg_wsZero] at h1; exact h1⟩

/-- Implication into a positive part distributes over join: `x → y⁺ = (¬x) ∨ (x → y)`. -/
theorem wsImp_posPart_eq_wsSup (x y : M) :
    wsImp x (posPart y) = wsSup (wsNeg x) (wsImp x y) := by
  rw [← wsSup_wsZero_left y, wsImp_wsSup, wsImp_wsZero]

private lemma wsImp_posPart_wsImp_negPart_wsNeg (x y : M) :
    wsImp (wsImp (posPart x) (posPart y)) (negPart (wsNeg x)) = negPart (wsNeg y) := by
  calc wsImp (wsImp (posPart x) (posPart y)) (negPart (wsNeg x))
      = wsImp (wsImp (posPart x) (posPart y)) (wsNeg (posPart x)) := by rw [wsNeg_posPart]
    _ = wsImp (wsNeg (wsNeg (posPart x))) (wsNeg (wsImp (posPart x) (posPart y))) :=
        wsImp_contrapose _ _
    _ = wsImp (posPart x) (wsImp (posPart y) (posPart x)) := by rw [wsNeg_wsNeg, wsNeg_wsImp]
    _ = wsNeg (posPart y) := wsImp_posPart_self_cancel x y
    _ = negPart (wsNeg y) := wsNeg_posPart y

private lemma wsImp_negPart_wsImp_negPart (x y : M) :
    wsImp (wsImp (negPart y) (negPart x)) (negPart x) = negPart y := by
  calc wsImp (wsImp (negPart y) (negPart x)) (negPart x)
      = wsImp (wsNeg (negPart x)) (wsNeg (wsImp (negPart y) (negPart x))) := wsImp_contrapose _ _
    _ = wsImp (posPart (wsNeg x)) (wsImp (negPart x) (negPart y)) := by
        rw [wsNeg_negPart, wsNeg_wsImp]
    _ = wsImp (posPart (wsNeg x)) (wsImp (wsNeg (negPart y)) (wsNeg (negPart x))) := by
        rw [wsImp_contrapose (negPart x) (negPart y)]
    _ = wsImp (posPart (wsNeg x)) (wsImp (posPart (wsNeg y)) (posPart (wsNeg x))) := by
        rw [wsNeg_negPart, wsNeg_negPart]
    _ = wsNeg (posPart (wsNeg y)) := wsImp_posPart_self_cancel (wsNeg x) (wsNeg y)
    _ = negPart y := by rw [wsNeg_posPart, wsNeg_wsNeg]

private lemma isDesignated_posPart_wsImp_of_isDesignated {x y : M}
    (h : IsDesignated (wsImp x y)) : IsDesignated (wsImp (posPart x) (posPart y)) := by
  have h0xy : wsLe wsZero (wsImp x y) := (isDesignated_iff_wsLe_zero _).mp h
  have hle : wsLe (wsImp x y) (wsImp x (posPart y)) := by
    rw [wsImp_posPart_eq_wsSup]; exact wsLe_wsSup_right _ _
  have h1 : IsDesignated (wsImp x (posPart y)) :=
    (isDesignated_iff_wsLe_zero _).mpr (wsLe_trans h0xy hle)
  have h2 : wsLe (wsImp (posPart y) x) wsZero := by
    rw [wsLe_wsZero_iff_isDesignated_wsNeg, wsNeg_wsImp]; exact h1
  have h3 : wsLe (wsNeg (posPart y)) wsZero := by
    rw [wsLe_wsZero_iff_isDesignated_wsNeg, wsNeg_wsNeg]; exact isDesignated_posPart y
  have h4 : wsLe (wsImp (posPart y) (posPart x)) wsZero := by
    rw [wsImp_posPart_eq_wsSup]; exact wsSup_le h3 h2
  rwa [wsLe_wsZero_iff_isDesignated_wsNeg, wsNeg_wsImp] at h4

/-- Order-designation characterization: `x ≤ y` iff `x → y` is designated. -/
theorem wsLe_iff_isDesignated_wsImp (x y : M) : wsLe x y ↔ IsDesignated (wsImp x y) := by
  refine ⟨fun h ↦ by rw [isDesignated_iff_wsLe_zero, ← wsImp_self x]; exact wsLe_wsImp_right h,
    fun h ↦ ?_⟩
  have hpos : posPart (wsImp (posPart x) (posPart y)) = wsImp (posPart x) (posPart y) :=
    (isDesignated_iff_posPart_eq _).mp (isDesignated_posPart_wsImp_of_isDesignated h)
  have h' : IsDesignated (wsImp (wsNeg y) (wsNeg x)) := by rwa [wsNeg_wsImp_wsNeg]
  have hneg_des : IsDesignated (wsImp (negPart x) (negPart y)) := by
    have h'p := isDesignated_posPart_wsImp_of_isDesignated h'
    rwa [← wsNeg_negPart y, ← wsNeg_negPart x, wsNeg_wsImp_wsNeg] at h'p
  have hneg : negPart (wsImp (negPart y) (negPart x)) = wsImp (negPart y) (negPart x) := by
    rw [← posPart_eq_zero_iff_negPart_eq, ← wsLe_wsZero_iff_posPart_eq_zero,
      wsLe_wsZero_iff_isDesignated_wsNeg, wsNeg_wsImp]
    exact hneg_des
  rw [wsLe_def, wsSup_def, hpos, hneg, wsImp_posPart_wsImp_negPart_wsNeg,
    wsImp_negPart_wsImp_negPart, ← wsNeg_posPart, wsImp_wsNeg_posPart_negPart]

/-- Negation reverses the Wajsberg* partial order: `¬y ≤ ¬x ↔ x ≤ y`. -/
theorem wsLe_wsNeg_iff (x y : M) : wsLe (wsNeg y) (wsNeg x) ↔ wsLe x y := by
  rw [wsLe_iff_isDesignated_wsImp, wsLe_iff_isDesignated_wsImp, wsNeg_wsImp_wsNeg]

/-- Antitonicity of `wsImp` in its first argument: `x ≤ y → (y → z) ≤ (x → z)`. -/
theorem wsLe_wsImp_left {x y z : M} (h : wsLe x y) : wsLe (wsImp y z) (wsImp x z) := by
  rw [wsImp_contrapose y z, wsImp_contrapose x z]
  exact wsLe_wsImp_right ((wsLe_wsNeg_iff x y).mpr h)

/-- Top bound: `x ≤ 1` for every element `x`. -/
@[simp] theorem wsLe_wsOne (x : M) : wsLe x wsOne :=
  (wsLe_iff_isDesignated_wsImp x wsOne).mpr (isDesignated_wsImp_one x)

/-- Bottom bound: `¬1 ≤ x` for every element `x`. -/
@[simp] theorem wsNeg_wsOne_wsLe (x : M) : wsLe (wsNeg wsOne) x := by
  have h := wsLe_wsOne (wsNeg x); rwa [← wsLe_wsNeg_iff, wsNeg_wsNeg] at h

/-- Semantic modus ponens `(R1)`: if `x` and `x → y` are designated, then `y` is designated. -/
theorem IsDesignated.mp {x y : M} (hx : IsDesignated x) (hxy : IsDesignated (wsImp x y)) :
    IsDesignated y := by
  rw [isDesignated_iff_wsLe_zero] at hx ⊢; rw [← wsLe_iff_isDesignated_wsImp] at hxy
  exact wsLe_trans hx hxy

/-- Semantic transitivity `(R2)`: if `x → y` and `z → w` are designated, then
`(y → z) → (x → w)` is designated. -/
theorem IsDesignated.trans {x y z w : M} (hxy : IsDesignated (wsImp x y))
    (hzw : IsDesignated (wsImp z w)) : IsDesignated (wsImp (wsImp y z) (wsImp x w)) := by
  rw [← wsLe_iff_isDesignated_wsImp] at hxy hzw ⊢
  exact wsLe_trans (wsLe_wsImp_left hxy) (wsLe_wsImp_right hzw)

/-- Semantic negative-part rule `(R3)`: if `x` is designated, then `x⁻` is designated (`0`). -/
theorem IsDesignated.negPart {x : M} (hx : IsDesignated x) : IsDesignated (negPart x) := by
  rcases hx with ⟨c, rfl⟩; rw [negPart_posPart]; exact isDesignated_zero
end OrderDesignation
end WajsbergStarAlgebra

/-! ### Chang's Logic $\mathcal{L}^*$: Axiom Schemas and Deduction System -/

namespace ChangStarLogic
open WajsbergStarAlgebra (wsImp wsNeg wsOne wsZero wsSup wsLe IsDesignated isDesignated_zero
  isDesignated_one isDesignated_wsImp_one wsImp_self)

/-- Hilbert-style axiom schemas `(P1)`–`(P10)` of Chang's paraconsistent logic $\mathcal{L}^*$.
Each bi-implication schema `a ↔ b` contributes both directional implications `*_lr` (`a → b`) and
`*_rl` (`b → a`). Note `(P9)` reverses the join arguments on the right-hand side as in Chang's
axiomatization: `(p → (q ∨ r)) ↔ ((p → r) ∨ (p → q))`. -/
inductive IsAxiom {V : Type*} : WajsbergStarTerm V → Prop
  /-- `(P1)` left-to-right: `(p → q) → (¬q → ¬p)`. -/
  | p1_lr (p q : WajsbergStarTerm V) : IsAxiom ((p.imp q).imp (q.neg.imp p.neg))
  /-- `(P1)` right-to-left: `(¬q → ¬p) → (p → q)`. -/
  | p1_rl (p q : WajsbergStarTerm V) : IsAxiom ((q.neg.imp p.neg).imp (p.imp q))
  /-- `(P2)` left-to-right: `p → ((q → q) → p)`. -/
  | p2_lr (p q : WajsbergStarTerm V) : IsAxiom (p.imp ((q.imp q).imp p))
  /-- `(P2)` right-to-left: `((q → q) → p) → p`. -/
  | p2_rl (p q : WajsbergStarTerm V) : IsAxiom (((q.imp q).imp p).imp p)
  /-- `(P3)` left-to-right: `¬(p → q) → (q → p)`. -/
  | p3_lr (p q : WajsbergStarTerm V) : IsAxiom ((p.imp q).neg.imp (q.imp p))
  /-- `(P3)` right-to-left: `(q → p) → ¬(p → q)`. -/
  | p3_rl (p q : WajsbergStarTerm V) : IsAxiom ((q.imp p).imp (p.imp q).neg)
  /-- `(P4)`: `p → 1`. -/
  | p4 (p : WajsbergStarTerm V) : IsAxiom (p.imp .one)
  /-- `(P5)` left-to-right: `1 → ((1 → p) → 1)`. -/
  | p5_lr (p : WajsbergStarTerm V) :
      IsAxiom (WajsbergStarTerm.imp .one ((WajsbergStarTerm.imp .one p).imp .one))
  /-- `(P5)` right-to-left: `((1 → p) → 1) → 1`. -/
  | p5_rl (p : WajsbergStarTerm V) :
      IsAxiom (((WajsbergStarTerm.imp .one p).imp .one).imp .one)
  /-- `(P6)`: `((p → 1) → ((q → 1) → r)) → ((q → 1) → ((p → 1) → r))`. -/
  | p6 (p q r : WajsbergStarTerm V) :
      IsAxiom (((p.imp .one).imp ((q.imp .one).imp r)).imp
        ((q.imp .one).imp ((p.imp .one).imp r)))
  /-- `(P7)` left-to-right: `(p → q) → ((q⁺ → p⁻) → (p⁺ → q⁻))`. -/
  | p7_lr (p q : WajsbergStarTerm V) :
      IsAxiom ((p.imp q).imp ((q.posPart.imp p.negPart).imp (p.posPart.imp q.negPart)))
  /-- `(P7)` right-to-left: `((q⁺ → p⁻) → (p⁺ → q⁻)) → (p → q)`. -/
  | p7_rl (p q : WajsbergStarTerm V) :
      IsAxiom (((q.posPart.imp p.negPart).imp (p.posPart.imp q.negPart)).imp (p.imp q))
  /-- `(P8)` left-to-right: `(p → (¬p → q))⁺ → (p⁺ → (¬p⁺ → q⁺))`. -/
  | p8_lr (p q : WajsbergStarTerm V) :
      IsAxiom ((p.imp (p.neg.imp q)).posPart.imp (p.posPart.imp (p.posPart.neg.imp q.posPart)))
  /-- `(P8)` right-to-left: `(p⁺ → (¬p⁺ → q⁺)) → (p → (¬p → q))⁺`. -/
  | p8_rl (p q : WajsbergStarTerm V) :
      IsAxiom ((p.posPart.imp (p.posPart.neg.imp q.posPart)).imp (p.imp (p.neg.imp q)).posPart)
  /-- `(P9)` left-to-right: `(p → (q ∨ r)) → ((p → r) ∨ (p → q))`. -/
  | p9_lr (p q r : WajsbergStarTerm V) :
      IsAxiom ((p.imp (q.sup r)).imp ((p.imp r).sup (p.imp q)))
  /-- `(P9)` right-to-left: `((p → r) ∨ (p → q)) → (p → (q ∨ r))`. -/
  | p9_rl (p q r : WajsbergStarTerm V) :
      IsAxiom (((p.imp r).sup (p.imp q)).imp (p.imp (q.sup r)))
  /-- `(P10)` left-to-right: `(p ∨ (q ∨ r)) → ((p ∨ q) ∨ r)`. -/
  | p10_lr (p q r : WajsbergStarTerm V) :
      IsAxiom ((p.sup (q.sup r)).imp ((p.sup q).sup r))
  /-- `(P10)` right-to-left: `((p ∨ q) ∨ r) → (p ∨ (q ∨ r))`. -/
  | p10_rl (p q r : WajsbergStarTerm V) :
      IsAxiom (((p.sup q).sup r).imp (p.sup (q.sup r)))

section AxiomApi
variable {V W : Type*}

/-- Axiom schemas are closed under simultaneous substitution `WajsbergStarTerm.bind`. -/
theorem IsAxiom.bind (σ : V → WajsbergStarTerm W) {φ : WajsbergStarTerm V} (h : IsAxiom φ) :
    IsAxiom (φ.bind σ) := by
  cases h with
  | p1_lr p q => exact .p1_lr (p.bind σ) (q.bind σ)
  | p1_rl p q => exact .p1_rl (p.bind σ) (q.bind σ)
  | p2_lr p q => exact .p2_lr (p.bind σ) (q.bind σ)
  | p2_rl p q => exact .p2_rl (p.bind σ) (q.bind σ)
  | p3_lr p q => exact .p3_lr (p.bind σ) (q.bind σ)
  | p3_rl p q => exact .p3_rl (p.bind σ) (q.bind σ)
  | p4 p => exact .p4 (p.bind σ)
  | p5_lr p => exact .p5_lr (p.bind σ)
  | p5_rl p => exact .p5_rl (p.bind σ)
  | p6 p q r => exact .p6 (p.bind σ) (q.bind σ) (r.bind σ)
  | p7_lr p q => exact .p7_lr (p.bind σ) (q.bind σ)
  | p7_rl p q => exact .p7_rl (p.bind σ) (q.bind σ)
  | p8_lr p q => exact .p8_lr (p.bind σ) (q.bind σ)
  | p8_rl p q => exact .p8_rl (p.bind σ) (q.bind σ)
  | p9_lr p q r => exact .p9_lr (p.bind σ) (q.bind σ) (r.bind σ)
  | p9_rl p q r => exact .p9_rl (p.bind σ) (q.bind σ) (r.bind σ)
  | p10_lr p q r => exact .p10_lr (p.bind σ) (q.bind σ) (r.bind σ)
  | p10_rl p q r => exact .p10_rl (p.bind σ) (q.bind σ) (r.bind σ)

/-- Axiom schemas are closed under variable renaming `WajsbergStarTerm.map`. -/
theorem IsAxiom.map (f : V → W) {φ : WajsbergStarTerm V} (h : IsAxiom φ) :
    IsAxiom (φ.map f) := by rw [WajsbergStarTerm.map_def]; exact h.bind _

/-- Negative witness: the constant `1` is not an axiom schema instance. -/
theorem not_isAxiom_one : ¬ IsAxiom (.one : WajsbergStarTerm V) := fun h ↦ by cases h

/-- Negative witness: `⊥ = ¬1` is not an axiom schema instance. -/
theorem not_isAxiom_bot : ¬ IsAxiom (WajsbergStarTerm.bot : WajsbergStarTerm V) := fun h ↦ by
  rw [WajsbergStarTerm.bot_def] at h; cases h

/-- Negative witness: no bare propositional variable is an axiom schema instance. -/
theorem not_isAxiom_var (x : V) : ¬ IsAxiom (.var x : WajsbergStarTerm V) := fun h ↦ by cases h

/-- Every axiom schema instance evaluates to a designated element in every `WajsbergStarAlgebra`. -/
theorem IsAxiom.isDesignated {φ : WajsbergStarTerm V} (h : IsAxiom φ)
    {M : Type*} [WajsbergStarAlgebra M] (v : V → M) :
    IsDesignated (WajsbergStarTerm.eval v φ) := by
  have hself : ∀ {a b : M}, a = b → IsDesignated (wsImp a b) := fun hab ↦ by
    rw [hab, wsImp_self]; exact isDesignated_zero
  cases h with
  | p1_lr _ _ => exact hself (WajsbergStarAlgebra.wsImp_contrapose _ _)
  | p1_rl _ _ => exact hself (WajsbergStarAlgebra.wsImp_contrapose _ _).symm
  | p2_lr _ _ => exact hself (WajsbergStarAlgebra.wsImp_self_wsImp _ _).symm
  | p2_rl _ _ => exact hself (WajsbergStarAlgebra.wsImp_self_wsImp _ _)
  | p3_lr _ _ => exact hself (WajsbergStarAlgebra.wsNeg_wsImp _ _)
  | p3_rl _ _ => exact hself (WajsbergStarAlgebra.wsNeg_wsImp _ _).symm
  | p4 _ => exact isDesignated_wsImp_one _
  | p5_lr _ => exact hself (WajsbergStarAlgebra.wsImp_wsOne_left _).symm
  | p5_rl _ => exact hself (WajsbergStarAlgebra.wsImp_wsOne_left _)
  | p6 _ _ _ => exact hself (WajsbergStarAlgebra.wsImp_wsOne_swap _ _ _)
  | p7_lr _ _ => exact hself (WajsbergStarAlgebra.wsImp_decomp _ _)
  | p7_rl _ _ => exact hself (WajsbergStarAlgebra.wsImp_decomp _ _).symm
  | p8_lr _ _ => exact hself (WajsbergStarAlgebra.posPart_wsImp_wsNeg _ _)
  | p8_rl _ _ => exact hself (WajsbergStarAlgebra.posPart_wsImp_wsNeg _ _).symm
  | p9_lr _ _ _ =>
      exact hself ((WajsbergStarAlgebra.wsImp_wsSup _ _ _).trans
        (WajsbergStarAlgebra.wsSup_comm _ _))
  | p9_rl _ _ _ =>
      exact hself ((WajsbergStarAlgebra.wsSup_comm _ _).trans
        (WajsbergStarAlgebra.wsImp_wsSup _ _ _).symm)
  | p10_lr _ _ _ => exact hself (WajsbergStarAlgebra.wsSup_assoc _ _ _)
  | p10_rl _ _ _ => exact hself (WajsbergStarAlgebra.wsSup_assoc _ _ _).symm
end AxiomApi

/-- Syntactic derivability `Γ ⊢_{L*} φ` in Chang's paraconsistent logic $\mathcal{L}^*$ from
premise set `Γ`, axiom schemas `(P1)`–`(P10)`, and deduction rules `(R1)`–`(R3)`. -/
inductive Derivable {V : Type*} (Γ : Set (WajsbergStarTerm V)) : WajsbergStarTerm V → Prop
  /-- Premise rule: any formula `φ ∈ Γ` is derivable from `Γ`. -/
  | hyp {φ : WajsbergStarTerm V} (h : φ ∈ Γ) : Derivable Γ φ
  /-- Axiom rule: any instance of `(P1)`–`(P10)` is derivable. -/
  | ax {φ : WajsbergStarTerm V} (h : IsAxiom φ) : Derivable Γ φ
  /-- `(R1)` Modus ponens: `p, p → q ⊢ q`. -/
  | mp {p q : WajsbergStarTerm V} (hp : Derivable Γ p) (hpq : Derivable Γ (p.imp q)) :
      Derivable Γ q
  /-- `(R2)` Transitivity / congruence rule: `p → q, r → t ⊢ (q → r) → (p → t)`. -/
  | trans {p q r t : WajsbergStarTerm V} (hpq : Derivable Γ (p.imp q))
      (hrt : Derivable Γ (r.imp t)) : Derivable Γ ((q.imp r).imp (p.imp t))
  /-- `(R3)` Negative-part rule: `p ⊢ p⁻`. -/
  | negPart {p : WajsbergStarTerm V} (hp : Derivable Γ p) : Derivable Γ p.negPart

/-- A formula `φ` is a *theorem* of $\mathcal{L}^*$ (`⊢_{L*} φ`) if it is derivable from `∅`. -/
def IsTheorem {V : Type*} (φ : WajsbergStarTerm V) : Prop := Derivable ∅ φ

theorem isTheorem_def {V : Type*} (φ : WajsbergStarTerm V) : IsTheorem φ = Derivable ∅ φ := rfl

theorem isTheorem_iff {V : Type*} (φ : WajsbergStarTerm V) : IsTheorem φ ↔ Derivable ∅ φ := Iff.rfl

section DerivableApi
variable {V W : Type*} {Γ Δ : Set (WajsbergStarTerm V)}

/-- Weakening (monotonicity) of derivability with respect to premise sets. -/
theorem Derivable.mono (hsub : Γ ⊆ Δ) {φ : WajsbergStarTerm V} (h : Derivable Γ φ) :
    Derivable Δ φ := by
  induction h with
  | hyp hmem => exact .hyp (hsub hmem)
  | ax hax => exact .ax hax
  | mp _ _ ihp ihpq => exact .mp ihp ihpq
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | negPart _ ih => exact .negPart ih

/-- Cut (transitivity) rule for derivability: if `Γ ⊢ ψ` for all `ψ ∈ Δ` and `Δ ⊢ φ`, then
`Γ ⊢ φ`. -/
theorem Derivable.cut (hΔ : ∀ ψ ∈ Δ, Derivable Γ ψ) {φ : WajsbergStarTerm V}
    (hφ : Derivable Δ φ) : Derivable Γ φ := by
  induction hφ with
  | hyp hmem => exact hΔ _ hmem
  | ax hax => exact .ax hax
  | mp _ _ ihp ihpq => exact .mp ihp ihpq
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | negPart _ ih => exact .negPart ih

/-- Structurality (substitution invariance) of derivability under `WajsbergStarTerm.bind`. -/
theorem Derivable.bind (σ : V → WajsbergStarTerm W) {φ : WajsbergStarTerm V}
    (h : Derivable Γ φ) : Derivable (WajsbergStarTerm.bind σ '' Γ) (φ.bind σ) := by
  induction h with
  | hyp hmem => exact .hyp ⟨_, hmem, rfl⟩
  | ax hax => exact .ax (hax.bind σ)
  | mp _ _ ihp ihpq => exact .mp ihp ihpq
  | trans _ _ ih1 ih2 => exact .trans ih1 ih2
  | negPart _ ih => exact .negPart ih

/-- Functoriality (variable renaming invariance) of derivability under `WajsbergStarTerm.map`. -/
theorem Derivable.map (f : V → W) {φ : WajsbergStarTerm V} (h : Derivable Γ φ) :
    Derivable (WajsbergStarTerm.map f '' Γ) (φ.map f) := by
  have heq : WajsbergStarTerm.map f = WajsbergStarTerm.bind (fun x ↦ .var (f x)) :=
    funext fun t ↦ WajsbergStarTerm.map_def f t
  rw [heq]; exact h.bind _

/-- Theorems are closed under simultaneous substitution. -/
theorem IsTheorem.bind (σ : V → WajsbergStarTerm W) {φ : WajsbergStarTerm V} (h : IsTheorem φ) :
    IsTheorem (φ.bind σ) := by
  rw [isTheorem_iff] at h ⊢
  have h1 := h.bind σ
  rwa [Set.image_empty] at h1

/-- Theorems are closed under variable renaming. -/
theorem IsTheorem.map (f : V → W) {φ : WajsbergStarTerm V} (h : IsTheorem φ) :
    IsTheorem (φ.map f) := by rw [WajsbergStarTerm.map_def]; exact h.bind _

/-- Every theorem is derivable from any premise set `Γ`. -/
theorem IsTheorem.derivable {φ : WajsbergStarTerm V} (h : IsTheorem φ) : Derivable Γ φ :=
  h.mono (Set.empty_subset Γ)

/-- Finiteness (syntactic compactness): `Γ ⊢ φ` iff `Δ ⊢ φ` for some finite `Δ ⊆ Γ`. -/
theorem derivable_iff_exists_finite {φ : WajsbergStarTerm V} :
    Derivable Γ φ ↔ ∃ Δ : Set (WajsbergStarTerm V), Δ.Finite ∧ Δ ⊆ Γ ∧ Derivable Δ φ := by
  refine ⟨fun h ↦ ?_, fun ⟨Δ, _, hsub, hder⟩ ↦ hder.mono hsub⟩
  induction h with
  | hyp hmem =>
      exact ⟨{ _ }, Set.finite_singleton _, Set.singleton_subset_iff.mpr hmem,
        .hyp (Set.mem_singleton _)⟩
  | ax hax => exact ⟨∅, Set.finite_empty, Set.empty_subset _, .ax hax⟩
  | mp _ _ ihp ihpq =>
      rcases ihp with ⟨Δ₁, hf₁, hs₁, hd₁⟩; rcases ihpq with ⟨Δ₂, hf₂, hs₂, hd₂⟩
      exact ⟨Δ₁ ∪ Δ₂, hf₁.union hf₂, Set.union_subset hs₁ hs₂,
        .mp (hd₁.mono Set.subset_union_left) (hd₂.mono Set.subset_union_right)⟩
  | trans _ _ ih1 ih2 =>
      rcases ih1 with ⟨Δ₁, hf₁, hs₁, hd₁⟩; rcases ih2 with ⟨Δ₂, hf₂, hs₂, hd₂⟩
      exact ⟨Δ₁ ∪ Δ₂, hf₁.union hf₂, Set.union_subset hs₁ hs₂,
        .trans (hd₁.mono Set.subset_union_left) (hd₂.mono Set.subset_union_right)⟩
  | negPart _ ih =>
      rcases ih with ⟨Δ₁, hf₁, hs₁, hd₁⟩; exact ⟨Δ₁, hf₁, hs₁, .negPart hd₁⟩

/-- Hypothetical syllogism: `Γ ⊢ p → q` and `Γ ⊢ q → r` imply `Γ ⊢ p → r`. -/
theorem derivable_imp_trans {p q r : WajsbergStarTerm V}
    (hpq : Derivable Γ (p.imp q)) (hqr : Derivable Γ (q.imp r)) : Derivable Γ (p.imp r) :=
  .mp (.trans hpq hqr) (.ax (.p2_rl (p.imp r) q))

/-- Reflexivity of implication: `Γ ⊢ p → p`. -/
theorem derivable_imp_refl (p : WajsbergStarTerm V) : Derivable Γ (p.imp p) :=
  derivable_imp_trans (.ax (.p2_lr p p)) (.ax (.p2_rl p p))

/-- Syntactic positive part `p⁺ = (p → 1) → 1` is always derivable (instance of `(P4)`). -/
theorem derivable_posPart (p : WajsbergStarTerm V) : Derivable Γ p.posPart := by
  rw [WajsbergStarTerm.posPart_def]; exact .ax (.p4 (p.imp .one))

/-- Top constant `1` is always derivable. -/
theorem derivable_one : Derivable Γ (.one : WajsbergStarTerm V) :=
  .mp (.ax (.p4 (WajsbergStarTerm.imp .one .one))) (.ax (.p2_rl .one .one))

/-- Zero constant `0 = 1 → 1` is always derivable. -/
theorem derivable_zero : Derivable Γ (WajsbergStarTerm.zero : WajsbergStarTerm V) := by
  rw [WajsbergStarTerm.zero_def]; exact derivable_imp_refl .one

/-- Eliminating or introducing a leading self-implication: `Γ ⊢ (p → p) → q ↔ Γ ⊢ q`. -/
theorem derivable_self_imp_imp_iff (p q : WajsbergStarTerm V) :
    Derivable Γ ((p.imp p).imp q) ↔ Derivable Γ q :=
  ⟨fun h ↦ .mp h (.ax (.p2_rl q p)), fun h ↦ .mp h (.ax (.p2_lr q p))⟩

/-- Eliminating or introducing a leading zero antecedent: `Γ ⊢ 0 → q ↔ Γ ⊢ q`. -/
theorem derivable_zero_imp_iff (q : WajsbergStarTerm V) :
    Derivable Γ (WajsbergStarTerm.zero.imp q) ↔ Derivable Γ q := by
  rw [WajsbergStarTerm.zero_def]; exact derivable_self_imp_imp_iff .one q

/-- Specialized to empty premises: `∅ ⊢ (p → p) → q ↔ ∅ ⊢ q`. -/
theorem derivable_imp_iff_derivable_of_empty (p q : WajsbergStarTerm V) :
    Derivable (∅ : Set (WajsbergStarTerm V)) ((p.imp p).imp q) ↔
      Derivable (∅ : Set (WajsbergStarTerm V)) q :=
  derivable_self_imp_imp_iff p q
end DerivableApi

/-! ### Lindenbaum–Tarski Congruence and Algebra -/

/-- Provable equivalence modulo `Γ`: `p ≡_Γ q` iff `Γ ⊢ p → q` and `Γ ⊢ q → p`. -/
def ProvablyEquiv {V : Type*} (Γ : Set (WajsbergStarTerm V))
    (p q : WajsbergStarTerm V) : Prop :=
  Derivable Γ (p.imp q) ∧ Derivable Γ (q.imp p)

theorem provablyEquiv_def {V : Type*} (Γ : Set (WajsbergStarTerm V)) (p q : WajsbergStarTerm V) :
    ProvablyEquiv Γ p q = (Derivable Γ (p.imp q) ∧ Derivable Γ (q.imp p)) := rfl

theorem provablyEquiv_iff {V : Type*} (Γ : Set (WajsbergStarTerm V)) (p q : WajsbergStarTerm V) :
    ProvablyEquiv Γ p q ↔ Derivable Γ (p.imp q) ∧ Derivable Γ (q.imp p) := Iff.rfl

section Lindenbaum
universe v
variable {V : Type v} {Γ : Set (WajsbergStarTerm V)}

namespace ProvablyEquiv
/-- Reflexivity of provable equivalence. -/
theorem refl (p : WajsbergStarTerm V) : ProvablyEquiv Γ p p :=
  ⟨derivable_imp_refl p, derivable_imp_refl p⟩

/-- Symmetry of provable equivalence. -/
theorem symm {p q : WajsbergStarTerm V} (h : ProvablyEquiv Γ p q) : ProvablyEquiv Γ q p :=
  ⟨h.2, h.1⟩

/-- Transitivity of provable equivalence. -/
theorem trans {p q r : WajsbergStarTerm V} (h1 : ProvablyEquiv Γ p q)
    (h2 : ProvablyEquiv Γ q r) : ProvablyEquiv Γ p r :=
  ⟨derivable_imp_trans h1.1 h2.1, derivable_imp_trans h2.2 h1.2⟩

/-- Congruence of provable equivalence under negation via `(P1)` and `(R1)`. -/
theorem neg {p q : WajsbergStarTerm V} (h : ProvablyEquiv Γ p q) :
    ProvablyEquiv Γ p.neg q.neg :=
  ⟨.mp h.2 (.ax (.p1_lr q p)), .mp h.1 (.ax (.p1_lr p q))⟩

/-- Congruence of provable equivalence under implication via `(R2)`. -/
theorem imp {p₁ p₂ q₁ q₂ : WajsbergStarTerm V} (hp : ProvablyEquiv Γ p₁ p₂)
    (hq : ProvablyEquiv Γ q₁ q₂) : ProvablyEquiv Γ (p₁.imp q₁) (p₂.imp q₂) :=
  ⟨.trans hp.2 hq.1, .trans hp.1 hq.2⟩

/-- Provably equivalent formulas have the same derivability status. -/
theorem derivable_iff {p q : WajsbergStarTerm V} (h : ProvablyEquiv Γ p q) :
    Derivable Γ p ↔ Derivable Γ q :=
  ⟨fun hp ↦ .mp hp h.1, fun hq ↦ .mp hq h.2⟩

/-- Congruence of provable equivalence under `posPart`. -/
theorem posPart {p q : WajsbergStarTerm V} (h : ProvablyEquiv Γ p q) :
    ProvablyEquiv Γ p.posPart q.posPart := (h.imp (.refl _)).imp (.refl _)

/-- Congruence of provable equivalence under `negPart`. -/
theorem negPart {p q : WajsbergStarTerm V} (h : ProvablyEquiv Γ p q) :
    ProvablyEquiv Γ p.negPart q.negPart := (h.imp (.refl _)).imp (.refl _)

/-- Congruence of provable equivalence under `sup`. -/
theorem sup {p₁ p₂ q₁ q₂ : WajsbergStarTerm V} (hp : ProvablyEquiv Γ p₁ p₂)
    (hq : ProvablyEquiv Γ q₁ q₂) : ProvablyEquiv Γ (p₁.sup q₁) (p₂.sup q₂) :=
  ((hp.posPart.imp hq.posPart).posPart.imp hp.neg.negPart).imp
    ((hq.negPart.imp hp.negPart).negPart.imp hp.negPart)

/-- Double negation involution: `¬¬p ≡_Γ p`. -/
theorem neg_neg (p : WajsbergStarTerm V) : ProvablyEquiv Γ p.neg.neg p := by
  let z : WajsbergStarTerm V := .imp .one .one
  have hw1 : ∀ a b : WajsbergStarTerm V, ProvablyEquiv Γ (a.imp b) (b.neg.imp a.neg) :=
    fun a b ↦ ⟨.ax (.p1_lr a b), .ax (.p1_rl a b)⟩
  have hw4 : ∀ a : WajsbergStarTerm V, ProvablyEquiv Γ (z.imp a) a :=
    fun a ↦ ⟨.ax (.p2_rl a .one), .ax (.p2_lr a .one)⟩
  have hz : ProvablyEquiv Γ z.neg z := ⟨.ax (.p3_lr .one .one), .ax (.p3_rl .one .one)⟩
  exact (((hw4 p.neg.neg).symm.trans ((hz.neg.trans hz).symm.imp (.refl _))).trans
    ((hw1 p.neg z.neg).symm.trans (hw1 z p).symm)).trans (hw4 p)

/-- Commutativity of syntactic join: `p ∨ q ≡_Γ q ∨ p`. -/
theorem sup_comm (p q : WajsbergStarTerm V) : ProvablyEquiv Γ (p.sup q) (q.sup p) := by
  let z : WajsbergStarTerm V := .imp .one .one
  have hw4 : ∀ a : WajsbergStarTerm V, ProvablyEquiv Γ (z.imp a) a :=
    fun a ↦ ⟨.ax (.p2_rl a .one), .ax (.p2_lr a .one)⟩
  exact ((hw4 (p.sup q)).symm.trans ⟨.ax (.p9_lr z p q), .ax (.p9_rl z p q)⟩).trans
    ((hw4 q).sup (hw4 p))
end ProvablyEquiv

/-- Setoid of formulas over `V` modulo `ProvablyEquiv Γ`. -/
def lindenbaumSetoid (Γ : Set (WajsbergStarTerm V)) : Setoid (WajsbergStarTerm V) where
  r := ProvablyEquiv Γ
  iseqv := ⟨ProvablyEquiv.refl, fun h ↦ h.symm, fun h1 h2 ↦ h1.trans h2⟩

theorem lindenbaumSetoid_rel (Γ : Set (WajsbergStarTerm V)) (p q : WajsbergStarTerm V) :
    (lindenbaumSetoid Γ).r p q ↔ ProvablyEquiv Γ p q := Iff.rfl

/-- The Lindenbaum–Tarski quotient algebra of $\mathcal{L}^*$ modulo premise set `Γ`. -/
def LindenbaumAlgebra (Γ : Set (WajsbergStarTerm V)) : Type v := Quotient (lindenbaumSetoid Γ)

namespace LindenbaumAlgebra
/-- Quotient projection `φ ↦ ⟦φ⟧` into `LindenbaumAlgebra Γ`. -/
def mk (Γ : Set (WajsbergStarTerm V)) (φ : WajsbergStarTerm V) : LindenbaumAlgebra Γ :=
  Quotient.mk (lindenbaumSetoid Γ) φ

theorem mk_def (Γ : Set (WajsbergStarTerm V)) (φ : WajsbergStarTerm V) :
    mk Γ φ = Quotient.mk (lindenbaumSetoid Γ) φ := rfl

/-- Equality in `LindenbaumAlgebra Γ` is equivalent to `ProvablyEquiv Γ`. -/
theorem mk_eq_iff (p q : WajsbergStarTerm V) : mk Γ p = mk Γ q ↔ ProvablyEquiv Γ p q :=
  ⟨fun h ↦ Quotient.exact h, fun h ↦ Quotient.sound h⟩

/-- Induction principle on `LindenbaumAlgebra Γ`. -/
theorem ind {P : LindenbaumAlgebra Γ → Prop} (h : ∀ φ, P (mk Γ φ)) : ∀ x, P x := Quotient.ind h

/-- Canonical `WajsbergStarAlgebra` instance on `LindenbaumAlgebra Γ` verifying all 11 axioms
`(W*1)`–`(W*11)` from `(P1)`–`(P10)` and `(R1)`–`(R2)`. -/
instance instWajsbergStarAlgebra (Γ : Set (WajsbergStarTerm V)) :
    WajsbergStarAlgebra (LindenbaumAlgebra Γ) where
  wsImp := Quotient.lift₂ (fun p q ↦ mk Γ (p.imp q))
    (fun _ _ _ _ hp hq ↦ Quotient.sound (ProvablyEquiv.imp hp hq))
  wsNeg := Quotient.lift (fun p ↦ mk Γ p.neg)
    (fun _ _ hp ↦ Quotient.sound (ProvablyEquiv.neg hp))
  wsOne := mk Γ .one
  wsImp_contrapose x y := by
    induction x using ind with | h p => induction y using ind with | h q =>
    exact Quotient.sound ⟨.ax (.p1_lr p q), .ax (.p1_rl p q)⟩
  wsImp_wsOne_swap x y z := by
    induction x using ind with | h p => induction y using ind with | h q =>
    induction z using ind with | h r =>
    exact Quotient.sound ⟨.ax (.p6 p q r), .ax (.p6 q p r)⟩
  wsImp_wsOne_left x := by
    induction x using ind with | h p => exact Quotient.sound ⟨.ax (.p5_rl p), .ax (.p5_lr p)⟩
  wsImp_self_wsImp x y := by
    induction x using ind with | h p => induction y using ind with | h q =>
    exact Quotient.sound ⟨.ax (.p2_rl p q), .ax (.p2_lr p q)⟩
  wsImp_decomp' x y := by
    induction x using ind with | h p => induction y using ind with | h q =>
    exact Quotient.sound ⟨.ax (.p7_lr p q), .ax (.p7_rl p q)⟩
  wsNeg_wsImp x y := by
    induction x using ind with | h p => induction y using ind with | h q =>
    exact Quotient.sound ⟨.ax (.p3_lr p q), .ax (.p3_rl p q)⟩
  wsNeg_wsNeg x := by
    induction x using ind with | h p => exact Quotient.sound (ProvablyEquiv.neg_neg p)
  posPart_wsImp_wsNeg' x y := by
    induction x using ind with | h p => induction y using ind with | h q =>
    exact Quotient.sound ⟨.ax (.p8_lr p q), .ax (.p8_rl p q)⟩
  wsSup_comm' x y := by
    induction x using ind with | h p => induction y using ind with | h q =>
    exact Quotient.sound (ProvablyEquiv.sup_comm p q)
  wsSup_assoc' x y z := by
    induction x using ind with | h p => induction y using ind with | h q =>
    induction z using ind with | h r =>
    exact Quotient.sound ⟨.ax (.p10_lr p q r), .ax (.p10_rl p q r)⟩
  wsImp_wsSup' x y z := by
    induction x using ind with | h p => induction y using ind with | h q =>
    induction z using ind with | h r =>
    exact Quotient.sound
      (ProvablyEquiv.trans ⟨.ax (.p9_lr p q r), .ax (.p9_rl p q r)⟩
        (ProvablyEquiv.sup_comm (p.imp r) (p.imp q)))

section SimpLemmas
variable (p q : WajsbergStarTerm V)
@[simp, grind =] theorem wsImp_mk : wsImp (mk Γ p) (mk Γ q) = mk Γ (p.imp q) := rfl

@[simp, grind =] theorem wsNeg_mk : wsNeg (mk Γ p) = mk Γ p.neg := rfl

@[simp] theorem wsOne_eq_mk : (wsOne : LindenbaumAlgebra Γ) = mk Γ .one := rfl

@[simp] theorem wsZero_eq_mk : (wsZero : LindenbaumAlgebra Γ) = mk Γ .zero := rfl

@[simp, grind =] theorem posPart_mk : WajsbergStarAlgebra.posPart (mk Γ p) = mk Γ p.posPart := rfl

@[simp, grind =] theorem negPart_mk : WajsbergStarAlgebra.negPart (mk Γ p) = mk Γ p.negPart := rfl

@[simp, grind =] theorem wsSup_mk : wsSup (mk Γ p) (mk Γ q) = mk Γ (p.sup q) := rfl
end SimpLemmas
end LindenbaumAlgebra

/-- Canonical valuation sending each propositional variable `x` to its equivalence class `⟦x⟧` in
`LindenbaumAlgebra Γ`. -/
def canonVal (Γ : Set (WajsbergStarTerm V)) (x : V) : LindenbaumAlgebra Γ :=
  LindenbaumAlgebra.mk Γ (.var x)

theorem canonVal_def (Γ : Set (WajsbergStarTerm V)) (x : V) :
    canonVal Γ x = LindenbaumAlgebra.mk Γ (.var x) := rfl

/-- Evaluating any term under `canonVal Γ` recovers its own equivalence class `⟦φ⟧`. -/
@[simp, grind =] theorem eval_canonVal (Γ : Set (WajsbergStarTerm V)) (φ : WajsbergStarTerm V) :
    WajsbergStarTerm.eval (canonVal Γ) φ = LindenbaumAlgebra.mk Γ φ := by
  induction φ with
  | var _ | one => rfl
  | neg _ ih => rw [WajsbergStarTerm.eval_neg, ih, LindenbaumAlgebra.wsNeg_mk]
  | imp _ _ ih1 ih2 => rw [WajsbergStarTerm.eval_imp, ih1, ih2, LindenbaumAlgebra.wsImp_mk]

/-- Fundamental Lindenbaum designation equivalence: an equivalence class `⟦φ⟧` in
`LindenbaumAlgebra Γ` is designated iff `Γ ⊢_{L*} φ`. -/
theorem isDesignated_mk_iff (Γ : Set (WajsbergStarTerm V)) (φ : WajsbergStarTerm V) :
    IsDesignated (LindenbaumAlgebra.mk Γ φ) ↔ Derivable Γ φ := by
  constructor
  · rintro ⟨c, hc⟩
    induction c using LindenbaumAlgebra.ind with | h ψ =>
    rw [LindenbaumAlgebra.posPart_mk, LindenbaumAlgebra.mk_eq_iff] at hc
    exact .mp (derivable_posPart ψ) hc.2
  · intro h
    refine ⟨LindenbaumAlgebra.mk Γ φ, ?_⟩
    rw [LindenbaumAlgebra.posPart_mk, LindenbaumAlgebra.mk_eq_iff]
    constructor
    · have heq : LindenbaumAlgebra.mk Γ (φ.imp φ.posPart) =
          LindenbaumAlgebra.mk Γ φ.neg.posPart := by
        simpa only [LindenbaumAlgebra.wsImp_mk, LindenbaumAlgebra.posPart_mk,
          LindenbaumAlgebra.wsNeg_mk] using
          WajsbergStarAlgebra.wsImp_posPart_self (LindenbaumAlgebra.mk Γ φ)
      rw [LindenbaumAlgebra.mk_eq_iff] at heq
      exact .mp (derivable_posPart φ.neg) heq.2
    · have heq : LindenbaumAlgebra.mk Γ (φ.posPart.imp φ) =
          LindenbaumAlgebra.mk Γ φ.negPart := by
        simpa only [LindenbaumAlgebra.wsImp_mk, LindenbaumAlgebra.posPart_mk,
          LindenbaumAlgebra.negPart_mk] using
          WajsbergStarAlgebra.posPart_wsImp_self (LindenbaumAlgebra.mk Γ φ)
      rw [LindenbaumAlgebra.mk_eq_iff] at heq
      exact .mp (.negPart h) heq.2

/-- Induced partial order in `LindenbaumAlgebra Γ` characterizes derivable implications:
`⟦p⟧ ≤ ⟦q⟧ ↔ Γ ⊢_{L*} p → q`. -/
theorem wsLe_mk_iff (Γ : Set (WajsbergStarTerm V)) (p q : WajsbergStarTerm V) :
    wsLe (LindenbaumAlgebra.mk Γ p) (LindenbaumAlgebra.mk Γ q) ↔ Derivable Γ (p.imp q) := by
  rw [WajsbergStarAlgebra.wsLe_iff_isDesignated_wsImp, LindenbaumAlgebra.wsImp_mk,
    isDesignated_mk_iff]
end Lindenbaum

/-! ### Soundness, Strong Completeness, and Compactness -/

section SoundnessCompleteness

/-- **Soundness** of Chang's logic $\mathcal{L}^*$: if `Γ ⊢_{L*} φ`, then `Γ ⊨_{𝕎*} φ` across
all `WajsbergStarAlgebra` models in any universe `u`. -/
theorem Derivable.semConsequence.{u, v} {V : Type v} {Γ : Set (WajsbergStarTerm V)}
    {φ : WajsbergStarTerm V} (h : Derivable Γ φ) :
    WajsbergStarTerm.SemConsequence.{u, v} Γ φ := by
  intro M _ val hval
  induction h with
  | hyp hmem => exact hval _ hmem
  | ax hax => exact hax.isDesignated val
  | mp _ _ ihp ihpq => exact ihp.mp ihpq
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | negPart _ ih => exact ih.negPart

/-- **Strong completeness** of Chang's logic $\mathcal{L}^*$: if `Γ ⊨_{𝕎*} φ` over models of
universe `v` (matching the variable universe `V : Type v`), then `Γ ⊢_{L*} φ`. -/
theorem derivable_of_semConsequence.{v} {V : Type v} {Γ : Set (WajsbergStarTerm V)}
    {φ : WajsbergStarTerm V} (h : WajsbergStarTerm.SemConsequence.{v, v} Γ φ) :
    Derivable Γ φ := by
  have hdes : IsDesignated (WajsbergStarTerm.eval (canonVal Γ) φ) :=
    h (LindenbaumAlgebra Γ) (canonVal Γ) fun ψ hψ ↦ by
      rw [eval_canonVal, isDesignated_mk_iff]; exact .hyp hψ
  rwa [eval_canonVal, isDesignated_mk_iff] at hdes

/-- **Soundness and strong completeness** of $\mathcal{L}^*$ at matching universe `v`:
`Γ ⊢_{L*} φ ↔ Γ ⊨_{𝕎*} φ`. -/
theorem derivable_iff_semConsequence.{v} {V : Type v} {Γ : Set (WajsbergStarTerm V)}
    {φ : WajsbergStarTerm V} :
    Derivable Γ φ ↔ WajsbergStarTerm.SemConsequence.{v, v} Γ φ :=
  ⟨Derivable.semConsequence.{v, v}, derivable_of_semConsequence.{v}⟩

/-- **Universe-polymorphic soundness and strong completeness**: for any universe `u`,
`Γ ⊢_{L*} φ ↔ SemConsequence.{max u v, v} Γ φ`. -/
theorem derivable_iff_semConsequence_univ.{u, v} {V : Type v} {Γ : Set (WajsbergStarTerm V)}
    {φ : WajsbergStarTerm V} :
    Derivable Γ φ ↔ WajsbergStarTerm.SemConsequence.{max u v, v} Γ φ :=
  ⟨Derivable.semConsequence.{max u v, v}, fun h ↦
    derivable_of_semConsequence.{v} (WajsbergStarTerm.SemConsequence.down.{v, v, u} h)⟩

/-- Weak soundness and completeness for theorems: `⊢_{L*} φ ↔ ∅ ⊨_{𝕎*} φ`. -/
theorem isTheorem_iff_semConsequence.{v} {V : Type v} {φ : WajsbergStarTerm V} :
    IsTheorem φ ↔ WajsbergStarTerm.SemConsequence.{v, v} ∅ φ :=
  derivable_iff_semConsequence.{v}

/-- A formula `φ` is a theorem of $\mathcal{L}^*$ iff it evaluates to a designated element in
every `WajsbergStarAlgebra` of universe `v`. -/
theorem isTheorem_iff_forall_isDesignated.{v} {V : Type v} {φ : WajsbergStarTerm V} :
    IsTheorem φ ↔
      ∀ (M : Type v) [WajsbergStarAlgebra M] (val : V → M),
        IsDesignated (WajsbergStarTerm.eval val φ) := by
  rw [isTheorem_iff_semConsequence.{v}, WajsbergStarTerm.semConsequence_def]
  exact ⟨fun h M _ val ↦ h M val fun _ hm ↦ False.elim hm, fun h M _ val _ ↦ h M val⟩

/-- Order-theoretic completeness: `⊢_{L*} p → q` iff `p ≤ q` holds in every `WajsbergStarAlgebra`
of universe `v`. -/
theorem isTheorem_imp_iff_forall_wsLe.{v} {V : Type v} {p q : WajsbergStarTerm V} :
    IsTheorem (p.imp q) ↔
      ∀ (M : Type v) [WajsbergStarAlgebra M] (val : V → M),
        wsLe (WajsbergStarTerm.eval val p) (WajsbergStarTerm.eval val q) := by
  rw [isTheorem_iff_forall_isDesignated.{v}]
  simp only [WajsbergStarTerm.eval_imp, ← WajsbergStarAlgebra.wsLe_iff_isDesignated_wsImp]

/-- Equational completeness: `p` and `q` are provably equivalent from `∅` iff the identity `p ≈ q`
holds in every `WajsbergStarAlgebra` of universe `v`. -/
theorem provablyEquiv_empty_iff_forall_eval_eq.{v} {V : Type v} {p q : WajsbergStarTerm V} :
    ProvablyEquiv ∅ p q ↔
      ∀ (M : Type v) [WajsbergStarAlgebra M] (val : V → M),
        WajsbergStarTerm.eval val p = WajsbergStarTerm.eval val q := by
  rw [provablyEquiv_iff]
  refine ⟨fun ⟨hpq, hqp⟩ M _ val ↦ WajsbergStarAlgebra.wsLe_antisymm
    ((isTheorem_imp_iff_forall_wsLe.{v}.mp hpq) M val)
    ((isTheorem_imp_iff_forall_wsLe.{v}.mp hqp) M val), fun h ↦ ?_⟩
  exact ⟨isTheorem_imp_iff_forall_wsLe.{v}.mpr fun M _ val ↦ by
      rw [h M val]; exact WajsbergStarAlgebra.wsLe_refl _,
    isTheorem_imp_iff_forall_wsLe.{v}.mpr fun M _ val ↦ by
      rw [h M val]; exact WajsbergStarAlgebra.wsLe_refl _⟩

/-- **Semantic compactness** of `WajsbergStarTerm.SemConsequence`: `Γ ⊨_{𝕎*} φ` iff `Δ ⊨_{𝕎*} φ`
for some finite subset `Δ ⊆ Γ`. -/
theorem semConsequence_iff_exists_finite.{v} {V : Type v} {Γ : Set (WajsbergStarTerm V)}
    {φ : WajsbergStarTerm V} :
    WajsbergStarTerm.SemConsequence.{v, v} Γ φ ↔
      ∃ Δ : Set (WajsbergStarTerm V),
        Δ.Finite ∧ Δ ⊆ Γ ∧ WajsbergStarTerm.SemConsequence.{v, v} Δ φ := by
  rw [← derivable_iff_semConsequence.{v}, derivable_iff_exists_finite]
  simp only [derivable_iff_semConsequence.{v}]
end SoundnessCompleteness

/-! ### Consistency, Paraconsistency, and Non-Vacuity Witnesses -/

section Witnesses
variable {V : Type*}

/-- Consistency: `⊥ = ¬1` is not derivable from empty premises (`⊬_{L*} ¬1`). -/
theorem not_derivable_empty_bot : ¬ Derivable (∅ : Set (WajsbergStarTerm V)) .bot := fun h ↦
  WajsbergStarTerm.SemConsequence.not_empty_bot.{0} (Derivable.semConsequence.{0} h)

/-- No bare propositional variable is derivable from empty premises (`⊬_{L*} x`). -/
theorem not_derivable_empty_var (x : V) : ¬ Derivable (∅ : Set (WajsbergStarTerm V)) (.var x) :=
  fun h ↦ WajsbergStarTerm.SemConsequence.not_empty_var.{0} x (Derivable.semConsequence.{0} h)

/-- **Paraconsistency witness**: the explosive principle `{x, ¬x} ⊢ ¬1` fails in $\mathcal{L}^*$.
In `StandardWajsbergStar`, assigning `0` makes both `x` and `¬x` designated (`0 ≥ 0`), while
`⊥ = ¬1` evaluates to `-1 < 0`. -/
theorem not_derivable_pair_var_neg_bot (x : V) :
    ¬ Derivable ({WajsbergStarTerm.var x, (WajsbergStarTerm.var x).neg} :
        Set (WajsbergStarTerm V)) .bot := by
  intro h
  have hsem := Derivable.semConsequence.{0} h StandardWajsbergStar (fun _ ↦ wsZero)
  have hprem : ∀ ψ ∈ ({WajsbergStarTerm.var x, (WajsbergStarTerm.var x).neg} :
      Set (WajsbergStarTerm V)),
      IsDesignated (WajsbergStarTerm.eval (fun _ : V ↦ (wsZero : StandardWajsbergStar)) ψ) := by
    intro ψ hψ; rcases hψ with rfl | rfl
    · exact isDesignated_zero
    · simp only [WajsbergStarTerm.eval_neg, WajsbergStarTerm.eval_var,
        WajsbergStarAlgebra.wsNeg_wsZero]
      exact isDesignated_zero
  exact StandardWajsbergStar.not_isDesignated_neg_one (hsem hprem)

/-- **Failure of the classical deduction theorem**: `{x} ⊢_{L*} x⁻` holds by `(R3)`, yet
`⊬_{L*} x → x⁻` (counterexample in `StandardWajsbergStar`: assign `x := 1`, giving `1 → 0 = -1`). -/
theorem not_derivable_empty_var_imp_negPart (x : V) :
    Derivable ({WajsbergStarTerm.var x} : Set (WajsbergStarTerm V))
        (WajsbergStarTerm.var x).negPart ∧
      ¬ Derivable (∅ : Set (WajsbergStarTerm V))
        ((WajsbergStarTerm.var x).imp (WajsbergStarTerm.var x).negPart) := by
  refine ⟨.negPart (.hyp (Set.mem_singleton _)), fun h ↦ ?_⟩
  have hsem := Derivable.semConsequence.{0} h StandardWajsbergStar (fun _ ↦ wsOne)
    (fun _ hm ↦ False.elim hm)
  simp only [WajsbergStarTerm.eval_imp, WajsbergStarTerm.eval_var, WajsbergStarTerm.eval_negPart,
    WajsbergStarAlgebra.negPart_one, WajsbergStarAlgebra.wsImp_wsZero] at hsem
  exact StandardWajsbergStar.not_isDesignated_neg_one hsem

/-- The free Lindenbaum–Tarski algebra over any variable set `V` is nontrivial (`⟦1⟧ ≠ ⟦¬1⟧`). -/
theorem lindenbaumAlgebra_nontrivial :
    Nontrivial (LindenbaumAlgebra (∅ : Set (WajsbergStarTerm V))) := by
  refine ⟨⟨LindenbaumAlgebra.mk ∅ .one, LindenbaumAlgebra.mk ∅ .bot, fun h ↦ ?_⟩⟩
  have hdes : IsDesignated (LindenbaumAlgebra.mk (∅ : Set (WajsbergStarTerm V)) .bot) := by
    rw [← h, ← LindenbaumAlgebra.wsOne_eq_mk]; exact isDesignated_one
  exact not_derivable_empty_bot ((isDesignated_mk_iff ∅ .bot).mp hdes)

/-- Non-vacuity witness on a nontrivial variable type (`ℕ`): `IsAxiom` holds for `1 → 1` and fails
for `1`, `IsTheorem` holds for `1` and fails for `⊥`, and `{0, ¬0} ⊬ ⊥`. -/
theorem exists_nontrivial_witness :
    ∃ (V : Type) (_ : Nontrivial V) (a b p q : WajsbergStarTerm V) (x : V),
      IsAxiom a ∧ ¬ IsAxiom b ∧ IsTheorem p ∧ ¬ IsTheorem q ∧
        ¬ Derivable ({WajsbergStarTerm.var x, (WajsbergStarTerm.var x).neg} :
            Set (WajsbergStarTerm V)) .bot :=
  ⟨ℕ, inferInstance, .imp .one .one, .one, .one, .bot, 0, .p4 .one, not_isAxiom_one,
    derivable_one, not_derivable_empty_bot, not_derivable_pair_var_neg_bot 0⟩
end Witnesses

end ChangStarLogic
