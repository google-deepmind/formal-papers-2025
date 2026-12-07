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
public import «Papers».arxiv_2505_09302.Semantics

/-!
# Bidirectional Bridge Between Two-Node Kripke Models and Rough Interpretations (Section 5)

This module formalizes the bidirectional semantic translations and main equivalence theorem of
Section 5 of Castiglioni and Ertola-Biraben (`arXiv:2505.09302v2`):

- **Definition 10 (`RoughInterpretation.toKripkeModel`, Section 5, lines 837–849)**:
  Associates to every rough interpretation $\mathcal{I} = (U, \theta, \sigma, f)$ the two-node
  Kripke model $K_{\mathcal{I}} = (\{1 < \frac{1}{2}\}, U/\theta, \rho, e)$ with $e(x) = [f(x)]$,
  $R^\rho_1 = \text{quotientLowerRel}(R^\sigma)$, and
  $R^\rho_{1/2} = \text{quotientUpperRel}(R^\sigma)$.
- **Proposition 3 (`prop_ItoK`, Section 5, lines 855–904)**:
  For every formula $\alpha$, $v_{\mathcal{I}}(\alpha) = 1 \iff 1 \Vdash_{K_{\mathcal{I}}} \alpha$
  and $\frac{1}{2} \le v_{\mathcal{I}}(\alpha) \iff \frac{1}{2} \Vdash_{K_{\mathcal{I}}} \alpha$.
- **Definition 11 (`TwoNodeKripkeModel.toRoughInterpretation`, Section 5, lines 910–929)**:
  Associates to every two-node Kripke model $\mathbf{K} = (\{1 < \frac{1}{2}\}, U, \rho, e)$ the
  rough interpretation $\mathcal{I}_{\mathbf{K}} = (U \times \mathrm{Bool}, \theta_{\mathrm{fst}},
  \sigma, f)$ with $f(x) = (e(x), \mathrm{false})$ and domain-wide lifted relations
  $R^\sigma = \mathrm{roughPairLift}(R^\rho_1, R^\rho_{1/2})$.
- **Proposition 4 (`prop_KtoI`, Section 5, lines 934–975)**:
  For every formula $\alpha$,
  $1 \Vdash_{\mathbf{K}} \alpha \iff v_{\mathcal{I}_{\mathbf{K}}}(\alpha) = 1$ and
  $\frac{1}{2} \Vdash_{\mathbf{K}} \alpha \iff
  \frac{1}{2} \le v_{\mathcal{I}_{\mathbf{K}}}(\alpha)$.
- **Theorem 2 (`thm_BT`, Section 5, lines 979–992)**:
  $\Gamma \Vdash \alpha \iff \Gamma \vDash \alpha$.
- **Counterexample witness (`literalAssociatedRoughInterpretation`, `errata_def6_counterexample`)**:
  Formal counterexample showing why Definition 11 (lines 919–926) requires domain-wide tuples
  $(u_1, \dots, u_n) \in R^\rho_{1/2}$ rather than assignment-image tuples
  $(e(x_1), \dots, e(x_n)) \in R^\rho_{1/2}$ when $e$ is not surjective and $\alpha$ contains
  quantifiers (see `README.md#formalization-notes`).
-/

public section

namespace Papers.arxiv_2505_09302

universe u v w

/-! ### Rough-set quotient and product-lift aliases (`PaperLib.Setoid`) -/

/-- Lower approximation relation on the quotient `Fin n → Quotient s`. -/
abbrev quotientLowerRel {U : Type w} (s : Setoid U) {n : ℕ} (R : Set (Fin n → U)) :
    Set (Fin n → Quotient s) :=
  PaperLib.Setoid.quotientLowerRel s R

/-- Upper approximation relation on the quotient `Fin n → Quotient s`. -/
abbrev quotientUpperRel {U : Type w} (s : Setoid U) {n : ℕ} (R : Set (Fin n → U)) :
    Set (Fin n → Quotient s) :=
  PaperLib.Setoid.quotientUpperRel s R

/-- First-coordinate equivalence relation `(u, ε) θ (v, ε') ↔ u = v` on `U × Bool`. -/
abbrev fstSetoid (U : Type w) : Setoid (U × Bool) :=
  PaperLib.Setoid.fstSetoid U

/-- Domain-wide rough-set lift of a pair `(R₁, Rhalf)` of `n`-ary relations on `U` to
`U × Bool`. -/
abbrev roughPairLift {U : Type w} {n : ℕ} (R₁ Rhalf : Set (Fin n → U)) :
    Set (Fin n → U × Bool) :=
  PaperLib.Setoid.roughPairLift R₁ Rhalf

/-! ### Associated Kripke model `K_I` of a rough interpretation `I` (Definition 10 & Prop. 3) -/

/-- The quotient Kripke structure `(K, ≤, U/θ, ρ)` associated to a rough $L$-structure
`(U, θ, σ)` (Section 5, Definition at lines 837–849). -/
@[expose] def RoughStructure.toKripkeStructure {Rel : ℕ+ → Type u}
    (S : RoughStructure.{u, w} Rel) : TwoNodeKripkeStructure.{u, w} Rel where
  U := Quotient S.setoid
  nonemptyU := ⟨Quotient.mk S.setoid (Classical.arbitrary S.U)⟩
  rel n r k := match k with
    | .one => quotientLowerRel S.setoid (S.interp n r)
    | .half => quotientUpperRel S.setoid (S.interp n r)
  mono n r k k' hkk' := by
    cases k <;> cases k'
    · exact Set.Subset.rfl
    · exact PaperLib.Setoid.quotientLowerRel_subset_quotientUpperRel S.setoid (S.interp n r)
    · exact absurd hkk' TwoNode.not_half_le_one
    · exact Set.Subset.rfl

/-- The Kripke model `K_I = (K, ≤, U_I, ρ, e)` associated to a rough interpretation
`I = (U, θ, σ, f)` with `U_I = U/θ` and `e(x) = [f(x)]` (Section 5, Definition at line 839). -/
@[expose] def RoughInterpretation.toKripkeModel {Rel : ℕ+ → Type u} {Var : Type v}
    (I : RoughInterpretation.{u, v, w} Rel Var) : TwoNodeKripkeModel.{u, v, w} Rel Var where
  toTwoNodeKripkeStructure := I.toRoughStructure.toKripkeStructure
  assign x := Quotient.mk I.setoid (I.assign x)

/-- Condition `(A1)` of Definition 10 (line 846):
`(e(x₁), …, e(xₙ)) ∈ R^ρ_1 ↔ (f(x₁), …, f(xₙ)) ∈ lowerApprox(R^σ)`. -/
theorem RoughInterpretation.toKripkeModel_rel_one_iff {Rel : ℕ+ → Type u} {Var : Type v}
    (I : RoughInterpretation.{u, v, w} Rel Var) (n : ℕ+) (r : Rel n) (args : Fin n → Var) :
    (fun i ↦ I.toKripkeModel.assign (args i)) ∈ I.toKripkeModel.rel n r .one ↔
      (fun i ↦ I.assign (args i)) ∈ setoidLowerApprox (powSetoid I.setoid n) (I.interp n r) :=
  PaperLib.Setoid.mk_mem_quotientLowerRel_iff

/-- Condition `(A1/2)` of Definition 10 (line 847):
`(e(x₁), …, e(xₙ)) ∈ R^ρ_{1/2} ↔ (f(x₁), …, f(xₙ)) ∈ upperApprox(R^σ)`. -/
theorem RoughInterpretation.toKripkeModel_rel_half_iff {Rel : ℕ+ → Type u} {Var : Type v}
    (I : RoughInterpretation.{u, v, w} Rel Var) (n : ℕ+) (r : Rel n) (args : Fin n → Var) :
    (fun i ↦ I.toKripkeModel.assign (args i)) ∈ I.toKripkeModel.rel n r .half ↔
      (fun i ↦ I.assign (args i)) ∈ setoidUpperApprox (powSetoid I.setoid n) (I.interp n r) :=
  PaperLib.Setoid.mk_mem_quotientUpperRel_iff

/-- Updating a rough interpretation `I^{a/x}` corresponds to updating `K_I^{[a]/x}`. -/
theorem RoughInterpretation.toKripkeModel_update {Rel : ℕ+ → Type u} {Var : Type v}
    [DecidableEq Var] (I : RoughInterpretation.{u, v, w} Rel Var) (x : Var) (a : I.U) :
    (I.update x a).toKripkeModel = I.toKripkeModel.update x (Quotient.mk I.setoid a) := by
  rcases I with ⟨S, f⟩
  change TwoNodeKripkeModel.mk S.toKripkeStructure
      (fun y ↦ Quotient.mk S.setoid (Function.update f x a y)) =
    TwoNodeKripkeModel.mk S.toKripkeStructure
      (Function.update (fun y ↦ Quotient.mk S.setoid (f y)) x (Quotient.mk S.setoid a))
  congr 1
  funext y
  by_cases hyx : y = x
  · subst hyx
    rw [Function.update_self]
    exact (Function.update_self
      (f := fun z ↦ Quotient.mk S.setoid (f z)) y (Quotient.mk S.setoid a)).symm
  · rw [Function.update_of_ne hyx]
    exact (Function.update_of_ne hyx (Quotient.mk S.setoid a)
      (fun z ↦ Quotient.mk S.setoid (f z))).symm

/-- Proposition 3 (Section 5, lines 855–864): for every rough interpretation `I`,
associated Kripke model `K_I`, and formula `α`,
`v_I(α) = 1 ↔ 1 ⊩ α` and `1/2 ≤ v_I(α) ↔ 1/2 ⊩ α`. -/
theorem prop_ItoK {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (I : RoughInterpretation.{u, v, w} Rel Var) (α : Formula Rel Var) :
    (I.roughVal α = .one ↔ I.toKripkeModel.forces .one α) ∧
    (ThreeVal.half ≤ I.roughVal α ↔ I.toKripkeModel.forces .half α) := by
  induction α generalizing I with
  | bot => simp
  | rel n r args =>
    refine ⟨?_, ?_⟩
    · rw [RoughInterpretation.roughVal_rel_eq_one_iff, TwoNodeKripkeModel.forces_rel]
      exact (I.toKripkeModel_rel_one_iff n r args).symm
    · rw [RoughInterpretation.half_le_roughVal_rel_iff, TwoNodeKripkeModel.forces_rel]
      exact (I.toKripkeModel_rel_half_iff n r args).symm
  | and α β ih₁ ih₂ =>
    rcases ih₁ I with ⟨h1α, hhα⟩
    rcases ih₂ I with ⟨h1β, hhβ⟩
    refine ⟨?_, ?_⟩
    · simp only [RoughInterpretation.roughVal_and, TwoNodeKripkeModel.forces_and, ← h1α, ← h1β]
      cases I.roughVal α <;> cases I.roughVal β <;> decide
    · simp only [RoughInterpretation.roughVal_and, TwoNodeKripkeModel.forces_and, le_inf_iff,
        ← hhα, ← hhβ]
  | or α β ih₁ ih₂ =>
    rcases ih₁ I with ⟨h1α, hhα⟩
    rcases ih₂ I with ⟨h1β, hhβ⟩
    refine ⟨?_, ?_⟩
    · simp only [RoughInterpretation.roughVal_or, TwoNodeKripkeModel.forces_or, ← h1α, ← h1β]
      cases I.roughVal α <;> cases I.roughVal β <;> decide
    · simp only [RoughInterpretation.roughVal_or, TwoNodeKripkeModel.forces_or, le_sup_iff,
        ← hhα, ← hhβ]
  | neg α ih =>
    rcases ih I with ⟨_, hhα⟩
    have hneg_one : I.roughVal (.neg α) = .one ↔ ¬ (ThreeVal.half ≤ I.roughVal α) := by
      simp only [RoughInterpretation.roughVal_neg]
      cases I.roughVal α <;> decide
    have hneg_half : ThreeVal.half ≤ I.roughVal (.neg α) ↔ ¬ (ThreeVal.half ≤ I.roughVal α) := by
      simp only [RoughInterpretation.roughVal_neg]
      cases I.roughVal α <;> decide
    refine ⟨?_, ?_⟩
    · rw [hneg_one, hhα, TwoNodeKripkeModel.forces_neg]
      refine ⟨fun h k' _ hf ↦ h (TwoNodeKripkeModel.forces_mono (TwoNode.le_half k') hf),
        fun h ↦ h .half (TwoNode.one_le .half)⟩
    · rw [hneg_half, hhα, TwoNodeKripkeModel.forces_neg]
      refine ⟨fun h k' hk' hf ↦ h (le_antisymm (TwoNode.le_half k') hk' ▸ hf),
        fun h ↦ h .half le_rfl⟩
  | dualNeg α ih =>
    rcases ih I with ⟨h1α, _⟩
    have hd_one : I.roughVal (.dualNeg α) = .one ↔ I.roughVal α ≠ .one := by
      simp only [RoughInterpretation.roughVal_dualNeg]
      cases I.roughVal α <;> decide
    have hd_half : ThreeVal.half ≤ I.roughVal (.dualNeg α) ↔ I.roughVal α ≠ .one := by
      simp only [RoughInterpretation.roughVal_dualNeg]
      cases I.roughVal α <;> decide
    refine ⟨?_, ?_⟩
    · rw [hd_one, ne_eq, h1α, TwoNodeKripkeModel.forces_dualNeg]
      refine ⟨fun h ↦ ⟨.one, le_rfl, h⟩, ?_⟩
      rintro ⟨k', hk', hf⟩ h1
      have hk1 : k' = .one := le_antisymm hk' (TwoNode.one_le k')
      exact hf (hk1 ▸ h1)
    · rw [hd_half, ne_eq, h1α, TwoNodeKripkeModel.forces_dualNeg]
      refine ⟨fun h ↦ ⟨.one, TwoNode.one_le .half, h⟩, ?_⟩
      rintro ⟨k', _, hf⟩ h1
      exact hf (TwoNodeKripkeModel.forces_mono (TwoNode.one_le k') h1)
  | all x α ih =>
    refine ⟨?_, ?_⟩
    · rw [RoughInterpretation.roughVal_all, ThreeVal.iInfVal_eq_one_iff,
        TwoNodeKripkeModel.forces_all]
      refine ⟨fun h k' _ q ↦ ?_, fun h a ↦ ?_⟩
      · induction q using Quotient.ind with
        | _ a =>
          rw [← I.toKripkeModel_update x a]
          exact TwoNodeKripkeModel.forces_mono (TwoNode.one_le k') ((ih (I.update x a)).1.mp (h a))
      · rw [(ih (I.update x a)).1, I.toKripkeModel_update x a]
        exact h .one le_rfl (Quotient.mk I.setoid a)
    · rw [RoughInterpretation.roughVal_all, ThreeVal.half_le_iInfVal_iff,
        TwoNodeKripkeModel.forces_all]
      refine ⟨fun h k' hk' q ↦ ?_, fun h a ↦ ?_⟩
      · induction q using Quotient.ind with
        | _ a =>
          have hk'h : k' = .half := le_antisymm (TwoNode.le_half k') hk'
          subst hk'h
          rw [← I.toKripkeModel_update x a]
          exact (ih (I.update x a)).2.mp (h a)
      · rw [(ih (I.update x a)).2, I.toKripkeModel_update x a]
        exact h .half le_rfl (Quotient.mk I.setoid a)
  | ex x α ih =>
    refine ⟨?_, ?_⟩
    · rw [RoughInterpretation.roughVal_ex, ThreeVal.iSupVal_eq_one_iff,
        TwoNodeKripkeModel.forces_ex]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ha⟩
        refine ⟨Quotient.mk I.setoid a, ?_⟩
        rw [← I.toKripkeModel_update x a]
        exact (ih (I.update x a)).1.mp ha
      · rintro ⟨q, hq⟩
        induction q using Quotient.ind with
        | _ a =>
          rw [← I.toKripkeModel_update x a] at hq
          exact ⟨a, (ih (I.update x a)).1.mpr hq⟩
    · rw [RoughInterpretation.roughVal_ex, ThreeVal.half_le_iSupVal_iff,
        TwoNodeKripkeModel.forces_ex]
      refine ⟨?_, ?_⟩
      · rintro ⟨a, ha⟩
        refine ⟨Quotient.mk I.setoid a, ?_⟩
        rw [← I.toKripkeModel_update x a]
        exact (ih (I.update x a)).2.mp ha
      · rintro ⟨q, hq⟩
        induction q using Quotient.ind with
        | _ a =>
          rw [← I.toKripkeModel_update x a] at hq
          exact ⟨a, (ih (I.update x a)).2.mpr hq⟩

/-! ### Associated rough interpretation `I_K` of a Kripke model `K` (Definition 11 & Prop. 4) -/

/-- The rough $L$-structure `(U × Bool, θ_fst, σ)` associated to a two-node Kripke structure
`(K, ≤, U, ρ)` via `roughPairLift` (Section 5, Definition 11, lines 910–929). -/
@[expose] def TwoNodeKripkeStructure.toRoughStructure {Rel : ℕ+ → Type u}
    (S : TwoNodeKripkeStructure.{u, w} Rel) : RoughStructure.{u, w} Rel where
  U := S.U × Bool
  nonemptyU := inferInstanceAs (Nonempty (S.U × Bool))
  setoid := fstSetoid S.U
  interp n r := roughPairLift (S.rel n r .one) (S.rel n r .half)

/-- The rough interpretation `I_K = (U × Bool, θ_fst, σ, f)` associated to a two-node Kripke
model `K = (K, ≤, U, ρ, e)` with `f(x) = (e(x), false)` (Section 5, Definition 11, line 912). -/
@[expose] def TwoNodeKripkeModel.toRoughInterpretation {Rel : ℕ+ → Type u} {Var : Type v}
    (M : TwoNodeKripkeModel.{u, v, w} Rel Var) : RoughInterpretation.{u, v, w} Rel Var where
  toRoughStructure := M.toTwoNodeKripkeStructure.toRoughStructure
  assign x := (M.assign x, false)

private theorem prop_KtoI_general {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (S : TwoNodeKripkeStructure.{u, w} Rel) (g : Var → S.U × Bool)
    (α : Formula Rel Var) :
    (({ toTwoNodeKripkeStructure := S, assign := fun y ↦ (g y).1 } :
        TwoNodeKripkeModel Rel Var).forces .one α ↔
      ({ toRoughStructure := S.toRoughStructure, assign := g } :
        RoughInterpretation Rel Var).roughVal α = .one) ∧
    (({ toTwoNodeKripkeStructure := S, assign := fun y ↦ (g y).1 } :
        TwoNodeKripkeModel Rel Var).forces .half α ↔
      ThreeVal.half ≤ ({ toRoughStructure := S.toRoughStructure, assign := g } :
        RoughInterpretation Rel Var).roughVal α) := by
  induction α generalizing g with
  | bot => simp
  | rel n r args =>
    have hne : NeZero (n : ℕ) := ⟨Nat.ne_of_gt n.2⟩
    refine ⟨?_, ?_⟩
    · rw [TwoNodeKripkeModel.forces_rel, RoughInterpretation.roughVal_rel_eq_one_iff]
      exact (@PaperLib.Setoid.mem_lowerApprox_roughPairLift_iff S.U n hne
        (S.rel n r .one) (S.rel n r .half) (fun i ↦ g (args i))).symm
    · rw [TwoNodeKripkeModel.forces_rel, RoughInterpretation.half_le_roughVal_rel_iff]
      exact (PaperLib.Setoid.mem_upperApprox_roughPairLift_iff
        (S.mono n r (TwoNode.one_le .half)) (fun i ↦ g (args i))).symm
  | and α β ih₁ ih₂ =>
    rcases ih₁ g with ⟨h1α, hhα⟩
    rcases ih₂ g with ⟨h1β, hhβ⟩
    refine ⟨?_, ?_⟩
    · simp only [TwoNodeKripkeModel.forces_and, RoughInterpretation.roughVal_and, h1α, h1β]
      cases ({ toRoughStructure := S.toRoughStructure, assign := g } :
          RoughInterpretation Rel Var).roughVal α <;>
        cases ({ toRoughStructure := S.toRoughStructure, assign := g } :
          RoughInterpretation Rel Var).roughVal β <;> decide
    · simp only [TwoNodeKripkeModel.forces_and, RoughInterpretation.roughVal_and, le_inf_iff,
        hhα, hhβ]
  | or α β ih₁ ih₂ =>
    rcases ih₁ g with ⟨h1α, hhα⟩
    rcases ih₂ g with ⟨h1β, hhβ⟩
    refine ⟨?_, ?_⟩
    · simp only [TwoNodeKripkeModel.forces_or, RoughInterpretation.roughVal_or, h1α, h1β]
      cases ({ toRoughStructure := S.toRoughStructure, assign := g } :
          RoughInterpretation Rel Var).roughVal α <;>
        cases ({ toRoughStructure := S.toRoughStructure, assign := g } :
          RoughInterpretation Rel Var).roughVal β <;> decide
    · simp only [TwoNodeKripkeModel.forces_or, RoughInterpretation.roughVal_or, le_sup_iff,
        hhα, hhβ]
  | neg α ih =>
    rcases ih g with ⟨_, hhα⟩
    set I' : RoughInterpretation Rel Var := { toRoughStructure := S.toRoughStructure, assign := g }
    have hneg_one : I'.roughVal (.neg α) = .one ↔ ¬ (ThreeVal.half ≤ I'.roughVal α) := by
      simp only [RoughInterpretation.roughVal_neg]
      cases I'.roughVal α <;> decide
    have hneg_half : ThreeVal.half ≤ I'.roughVal (.neg α) ↔ ¬ (ThreeVal.half ≤ I'.roughVal α) := by
      simp only [RoughInterpretation.roughVal_neg]
      cases I'.roughVal α <;> decide
    refine ⟨?_, ?_⟩
    · rw [TwoNodeKripkeModel.forces_neg, hneg_one, ← hhα]
      refine ⟨fun h hf ↦ h .half (TwoNode.one_le .half) hf,
        fun h k' _ hf ↦ h (TwoNodeKripkeModel.forces_mono (TwoNode.le_half k') hf)⟩
    · rw [TwoNodeKripkeModel.forces_neg, hneg_half, ← hhα]
      refine ⟨fun h hf ↦ h .half le_rfl hf,
        fun h k' hk' hf ↦ h (le_antisymm (TwoNode.le_half k') hk' ▸ hf)⟩
  | dualNeg α ih =>
    rcases ih g with ⟨h1α, _⟩
    set I' : RoughInterpretation Rel Var := { toRoughStructure := S.toRoughStructure, assign := g }
    have hd_one : I'.roughVal (.dualNeg α) = .one ↔ I'.roughVal α ≠ .one := by
      simp only [RoughInterpretation.roughVal_dualNeg]
      cases I'.roughVal α <;> decide
    have hd_half : ThreeVal.half ≤ I'.roughVal (.dualNeg α) ↔ I'.roughVal α ≠ .one := by
      simp only [RoughInterpretation.roughVal_dualNeg]
      cases I'.roughVal α <;> decide
    refine ⟨?_, ?_⟩
    · rw [TwoNodeKripkeModel.forces_dualNeg, hd_one, ne_eq, ← h1α]
      refine ⟨?_, fun h ↦ ⟨.one, le_rfl, h⟩⟩
      rintro ⟨k', hk', hf⟩ h1
      have hk1 : k' = .one := le_antisymm hk' (TwoNode.one_le k')
      exact hf (hk1 ▸ h1)
    · rw [TwoNodeKripkeModel.forces_dualNeg, hd_half, ne_eq, ← h1α]
      refine ⟨?_, fun h ↦ ⟨.one, TwoNode.one_le .half, h⟩⟩
      rintro ⟨k', _, hf⟩ h1
      exact hf (TwoNodeKripkeModel.forces_mono (TwoNode.one_le k') h1)
  | all x α ih =>
    have hupd (p : S.U × Bool) :
        (fun y ↦ (Function.update g x p y).1) = Function.update (fun y ↦ (g y).1) x p.1 := by
      funext y
      by_cases hyx : y = x <;> simp [hyx]
    refine ⟨?_, ?_⟩
    · rw [TwoNodeKripkeModel.forces_all, RoughInterpretation.roughVal_all,
        ThreeVal.iInfVal_eq_one_iff]
      refine ⟨fun h p ↦ ?_, fun h k' _ u ↦ ?_⟩
      · have hstep := (ih (Function.update g x p)).1.mp
        have h1 := h .one le_rfl p.1
        dsimp only [TwoNodeKripkeModel.update] at h1
        rw [← hupd p] at h1
        exact hstep h1
      · have h1 := (ih (Function.update g x (u, false))).1.mpr (h (u, false))
        rw [hupd (u, false)] at h1
        exact TwoNodeKripkeModel.forces_mono (TwoNode.one_le k') h1
    · rw [TwoNodeKripkeModel.forces_all, RoughInterpretation.roughVal_all,
        ThreeVal.half_le_iInfVal_iff]
      refine ⟨fun h p ↦ ?_, fun h k' hk' u ↦ ?_⟩
      · have hstep := (ih (Function.update g x p)).2.mp
        have h1 := h .half le_rfl p.1
        dsimp only [TwoNodeKripkeModel.update] at h1
        rw [← hupd p] at h1
        exact hstep h1
      · have hk'h : k' = .half := le_antisymm (TwoNode.le_half k') hk'
        subst hk'h
        have h1 := (ih (Function.update g x (u, false))).2.mpr (h (u, false))
        rw [hupd (u, false)] at h1
        exact h1
  | ex x α ih =>
    have hupd (p : S.U × Bool) :
        (fun y ↦ (Function.update g x p y).1) = Function.update (fun y ↦ (g y).1) x p.1 := by
      funext y
      by_cases hyx : y = x <;> simp [hyx]
    refine ⟨?_, ?_⟩
    · rw [TwoNodeKripkeModel.forces_ex, RoughInterpretation.roughVal_ex,
        ThreeVal.iSupVal_eq_one_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, hu⟩
        refine ⟨(u, false), (ih (Function.update g x (u, false))).1.mp ?_⟩
        rw [hupd (u, false)]
        exact hu
      · rintro ⟨p, hp⟩
        refine ⟨p.1, ?_⟩
        have h1 := (ih (Function.update g x p)).1.mpr hp
        rw [hupd p] at h1
        exact h1
    · rw [TwoNodeKripkeModel.forces_ex, RoughInterpretation.roughVal_ex,
        ThreeVal.half_le_iSupVal_iff]
      refine ⟨?_, ?_⟩
      · rintro ⟨u, hu⟩
        refine ⟨(u, false), (ih (Function.update g x (u, false))).2.mp ?_⟩
        rw [hupd (u, false)]
        exact hu
      · rintro ⟨p, hp⟩
        refine ⟨p.1, ?_⟩
        have h1 := (ih (Function.update g x p)).2.mpr hp
        rw [hupd p] at h1
        exact h1

/-- Proposition 4 (Section 5, lines 934–942): for every two-node Kripke model `K`,
associated rough interpretation `I_K`, and formula `α`,
`1 ⊩ α ↔ v_{I_K}(α) = 1` and `1/2 ⊩ α ↔ 1/2 ≤ v_{I_K}(α)`. -/
theorem prop_KtoI {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (M : TwoNodeKripkeModel.{u, v, w} Rel Var) (α : Formula Rel Var) :
    (M.forces .one α ↔ M.toRoughInterpretation.roughVal α = .one) ∧
    (M.forces .half α ↔ ThreeVal.half ≤ M.toRoughInterpretation.roughVal α) :=
  prop_KtoI_general M.toTwoNodeKripkeStructure (fun y ↦ (M.assign y, false)) α

/-! ### Bridge Theorem (Theorem 2, Section 5, line 979) -/

/-- Theorem 2 (Section 5, lines 979–992): two-node Kripke semantic consequence and
rough-set semantic consequence coincide: `Γ ⊩ α ↔ Γ ⊨ α`. -/
theorem thm_BT {Rel : ℕ+ → Type u} {Var : Type v} [DecidableEq Var]
    (Γ : Set (Formula Rel Var)) (α : Formula Rel Var) :
    KripkeConsequence Γ α ↔ RoughConsequence Γ α := by
  rw [roughConsequence_iff]
  constructor
  · intro hK I
    refine ⟨fun h1 ↦ ?_, fun hhalf ↦ ?_⟩
    · exact (prop_ItoK I α).1.mpr
        (hK I.toKripkeModel .one fun γ hγ ↦ (prop_ItoK I γ).1.mp (h1 γ hγ))
    · exact (prop_ItoK I α).2.mpr
        (hK I.toKripkeModel .half fun γ hγ ↦ (prop_ItoK I γ).2.mp (hhalf γ hγ))
  · intro hR M k hΓ
    cases k
    · exact (prop_KtoI M α).1.mpr
        ((hR M.toRoughInterpretation).1 fun γ hγ ↦ (prop_KtoI M γ).1.mp (hΓ γ hγ))
    · exact (prop_KtoI M α).2.mpr
        ((hR M.toRoughInterpretation).2 fun γ hγ ↦ (prop_KtoI M γ).2.mp (hΓ γ hγ))

/-! ### Compiling Counterexample for Literal Definition 11 (`README.md#formalization-notes`) -/

/-- Literal image-restricted construction from Section 5, Definition 11 (lines 919–926), where
`R^σ` restricts tuples to the image of the assignment `e`. -/
@[expose] def literalAssociatedRoughInterpretation {Rel : ℕ+ → Type u} {Var : Type v}
    (M : TwoNodeKripkeModel.{u, v, w} Rel Var) : RoughInterpretation.{u, v, w} Rel Var where
  U := M.U × Bool
  nonemptyU := inferInstanceAs (Nonempty (M.U × Bool))
  setoid := fstSetoid M.U
  interp n r :=
    { w : Fin n → M.U × Bool |
      ∃ args : Fin n → Var,
        ((∀ i, w i = (M.assign (args i), false)) ∧
          (fun i ↦ M.assign (args i)) ∈ M.rel n r .half) ∨
        ((∀ i, (w i).1 = M.assign (args i)) ∧
          (fun i ↦ M.assign (args i)) ∈ M.rel n r .one) }
  assign x := (M.assign x, false)

/-- Explicit counterexample showing that the literal image-restricted Definition 11 (lines 919–926)
fails Proposition 4 whenever `e : Var → U` is non-surjective: on `U = Bool` with
constant assignment `e(x) = false` and unary predicate `R` having `R^ρ_1 = ∅` and
`R^ρ_{1/2} = {true}`, `1/2 ⊩ ∃ x R(x)` holds in `K`, whereas `v_{I_K^{lit}}(∃ x R(x)) = 0`. -/
theorem errata_def6_counterexample :
    ∃ (M : TwoNodeKripkeModel.{0, 0, 0} (fun _ ↦ Unit) ℕ)
      (α : Formula (fun _ ↦ Unit) ℕ),
      M.forces .half α ∧
      ¬ (ThreeVal.half ≤ (literalAssociatedRoughInterpretation M).roughVal α) := by
  let M : TwoNodeKripkeModel.{0, 0, 0} (fun _ ↦ Unit) ℕ :=
    { U := Bool
      rel := fun n _ k ↦ match k with
        | .one => ∅
        | .half => { u : Fin n → Bool | ∀ i, u i = true }
      mono := fun _ _ k k' hkk' u hu ↦ by
        cases k <;> cases k'
        · exact hu
        · exact False.elim hu
        · exact absurd hkk' TwoNode.not_half_le_one
        · exact hu
      assign := fun _ ↦ false }
  let n₁ : ℕ+ := ⟨1, Nat.succ_pos 0⟩
  let α : Formula (fun _ ↦ Unit) ℕ := .ex 0 (.rel n₁ () (fun _ ↦ 0))
  refine ⟨M, α, ?_, ?_⟩
  · refine ⟨true, ?_⟩
    intro i
    simp [M, TwoNodeKripkeModel.update]
  · rw [RoughInterpretation.roughVal_ex, ThreeVal.half_le_iSupVal_iff]
    rintro ⟨p, hp⟩
    rw [RoughInterpretation.half_le_roughVal_rel_iff] at hp
    rcases hp with ⟨w, ⟨args, hcase⟩, _⟩
    rcases hcase with ⟨_, hhalf⟩ | ⟨_, hone⟩
    · have h0 := hhalf ⟨0, Nat.succ_pos 0⟩
      simp [M] at h0
    · exact hone

end Papers.arxiv_2505_09302
