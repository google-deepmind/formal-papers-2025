module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Woojin Kim, James R. Luedtke, "On Integer
   Programming for the Binarized Neural Network Verification Problem", arXiv:2510.01525 (v1),
   https://arxiv.org/abs/2510.01525v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01525.Algorithms

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Full `VerifyBnn` Loop, Perturbation Selection Search, and Output-Margin Upper Bound

Formalization of the top-level two-phase `VerifyBnn` loop, tightened Single-IP equivalence, and
early-termination certificates (Section 3.3, Algorithm 1), the binary-search perturbation
selection algorithm (`PerturbationSelection`, Algorithm 6 in Section 4.1), and the natural
output-margin upper bound $\bar{z}_{\mathrm{UB}}$ used to normalize LP and optimality gaps
(Section 4.3) from `section3.tex` and
`section4.tex`, together with end-to-end algorithmic witnesses
on `witnessNet`, under standard Lean axioms.

## Main declarations

- **Top-level `VerifyBnn` loop & tightened Single-IP early termination (Algorithm 1)**:
  `phaseTwoOuter`, `verifyBnnPhaseTwo`, `verifyBnnPhaseTwo_sound`,
  `IsTightenedSingleIpFeasible`, `tightenedSingleIpObjSet`, `tightenedSingleIpObj`,
  `isTightenedSingleIpFeasible_iff_isSingleIpFeasible`,
  `isEpsVerified_iff_tightenedSingleIpObj_nonpos`, `verifyBnn_early_true_of_upper_bound`,
  `verifyBnn_early_false_of_lower_bound`.
- **Perturbation selection search (Algorithm 6)**: `pertSelStep`, `pertSelRun`,
  `pertSelRun_order`, `pertSelRun_lower_verified`, `pertSelStep_halves_width`.
- **Output-margin upper bound $\bar{z}_{\mathrm{UB}}$ (Section 4.3)**:
  `BinarizedNetwork.zUBSet`, `BinarizedNetwork.zUB`, `BinarizedNetwork.zUB_nonneg`,
  `BinarizedNetwork.verifObj_le_zUB`, `BinarizedNetwork.zUB_eq_sSup_abs_sum`.
- **End-to-end witness on `witnessNet`**: `witnessNet_phaseOneFixedCuts_layer1`,
  `witnessNet_verifyBnn_early_true_quarter`, `witnessNet_verifyBnnPhaseTwo_quarter`,
  `witnessNet_zUB_eq`, `witnessNet_pertSelRun_example`.

## Source correspondence

Corresponds to `section3.tex` (Section 3.3, Algorithm 1) and
`section4.tex` (Section 4.1 Algorithm 6 and Section 4.3
definition of $\bar{z}_{\mathrm{UB}}$) of `arXiv:2510.01525v1`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2510_01525

open Matrix
open scoped ENNReal

/-! ### Top-level `VerifyBnn` loop and tightened Single-IP early termination (Algorithm 1) -/

section VerifyBnnTop

/-- Layerwise outer approximation family `(X^0, X_out^1, ..., X_out^{L+1})` determined by
variable fixings `F` and two-variable inequalities `C`. -/
@[expose]
noncomputable def phaseTwoOuter {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (F : (ℓ : Fin (L + 1)) → Finset (Fin (net.width ℓ.succ.castSucc) × Bool))
    (C : (ℓ : Fin (L + 1)) →
      Finset (Fin (net.width ℓ.succ.castSucc) × Bool × Fin (net.width ℓ.succ.castSucc) × Bool)) :
    (m : Fin (L + 2)) → Set (Fin (net.width m.castSucc) → ℝ) :=
  Fin.cases (net.perturbedInputs q p xbar ε) fun ℓ ↦ hiddenOuterApprox _ (F ℓ) (C ℓ)

lemma phaseTwoOuter_def {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (F : (ℓ : Fin (L + 1)) → Finset (Fin (net.width ℓ.succ.castSucc) × Bool))
    (C : (ℓ : Fin (L + 1)) →
      Finset (Fin (net.width ℓ.succ.castSucc) × Bool × Fin (net.width ℓ.succ.castSucc) × Bool)) :
    phaseTwoOuter net q p xbar ε F C =
      Fin.cases (net.perturbedInputs q p xbar ε) fun ℓ ↦ hiddenOuterApprox _ (F ℓ) (C ℓ) :=
  rfl

@[simp]
lemma phaseTwoOuter_zero {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (F : (ℓ : Fin (L + 1)) → Finset (Fin (net.width ℓ.succ.castSucc) × Bool))
    (C : (ℓ : Fin (L + 1)) →
      Finset (Fin (net.width ℓ.succ.castSucc) × Bool × Fin (net.width ℓ.succ.castSucc) × Bool)) :
    phaseTwoOuter net q p xbar ε F C 0 = net.perturbedInputs q p xbar ε :=
  show phaseTwoOuter net q p xbar ε F C 0 = net.perturbedInputs q p xbar ε from Fin.cases_zero

@[simp]
lemma phaseTwoOuter_succ {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (F : (ℓ : Fin (L + 1)) → Finset (Fin (net.width ℓ.succ.castSucc) × Bool))
    (C : (ℓ : Fin (L + 1)) →
      Finset (Fin (net.width ℓ.succ.castSucc) × Bool × Fin (net.width ℓ.succ.castSucc) × Bool))
    (ℓ : Fin (L + 1)) :
    phaseTwoOuter net q p xbar ε F C ℓ.succ = hiddenOuterApprox _ (F ℓ) (C ℓ) :=
  show phaseTwoOuter net q p xbar ε F C ℓ.succ = hiddenOuterApprox _ (F ℓ) (C ℓ) from
    Fin.cases_succ ℓ

lemma phaseTwoOuter_finite {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ} (hq : 0 < q)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (F : (ℓ : Fin (L + 1)) → Finset (Fin (net.width ℓ.succ.castSucc) × Bool))
    (C : (ℓ : Fin (L + 1)) →
      Finset (Fin (net.width ℓ.succ.castSucc) × Bool × Fin (net.width ℓ.succ.castSucc) × Bool))
    (m : Fin (L + 2)) :
    (phaseTwoOuter net q p xbar ε F C m).Finite := by
  cases m using Fin.cases with
  | zero =>
    rw [phaseTwoOuter_zero]
    exact net.perturbedInputs_finite hq p xbar ε
  | succ k =>
    rw [phaseTwoOuter_succ]
    exact hiddenOuterApprox_finite _ _ _

private lemma phaseTwoOuter_update_F {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (F : (ℓ : Fin (L + 1)) → Finset (Fin (net.width ℓ.succ.castSucc) × Bool))
    (C : (ℓ : Fin (L + 1)) →
      Finset (Fin (net.width ℓ.succ.castSucc) × Bool × Fin (net.width ℓ.succ.castSucc) × Bool))
    (ℓ : Fin (L + 1)) (Fℓ : Finset (Fin (net.width ℓ.succ.castSucc) × Bool)) :
    Function.update (phaseTwoOuter net q p xbar ε F C) ℓ.succ
        (hiddenOuterApprox _ Fℓ (C ℓ)) =
      phaseTwoOuter net q p xbar ε (Function.update F ℓ Fℓ) C := by
  funext m
  cases m using Fin.cases with
  | zero =>
    have hne : (0 : Fin (L + 2)) ≠ ℓ.succ := (Fin.succ_ne_zero ℓ).symm
    simp [hne]
  | succ k =>
    by_cases hk : k = ℓ
    · subst hk; simp
    · have hne : k.succ ≠ ℓ.succ := fun h ↦ hk (Fin.succ_inj.mp h)
      simp [hne, hk]

private lemma phaseTwoOuter_update_C {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (F : (ℓ : Fin (L + 1)) → Finset (Fin (net.width ℓ.succ.castSucc) × Bool))
    (C : (ℓ : Fin (L + 1)) →
      Finset (Fin (net.width ℓ.succ.castSucc) × Bool × Fin (net.width ℓ.succ.castSucc) × Bool))
    (ℓ : Fin (L + 1))
    (Cℓ : Finset (Fin (net.width ℓ.succ.castSucc) × Bool ×
      Fin (net.width ℓ.succ.castSucc) × Bool)) :
    Function.update (phaseTwoOuter net q p xbar ε F C) ℓ.succ
        (hiddenOuterApprox _ (F ℓ) Cℓ) =
      phaseTwoOuter net q p xbar ε F (Function.update C ℓ Cℓ) := by
  funext m
  cases m using Fin.cases with
  | zero =>
    have hne : (0 : Fin (L + 2)) ≠ ℓ.succ := (Fin.succ_ne_zero ℓ).symm
    simp [hne]
  | succ k =>
    by_cases hk : k = ℓ
    · subst hk; simp
    · have hne : k.succ ≠ ℓ.succ := fun h ↦ hk (Fin.succ_inj.mp h)
      simp [hne, hk]

private lemma phaseTwoOuter_box_and_dom {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ)
    (F : (ℓ : Fin (L + 1)) → Finset (Fin (net.width ℓ.succ.castSucc) × Bool))
    (C : (ℓ : Fin (L + 1)) →
      Finset (Fin (net.width ℓ.succ.castSucc) × Bool × Fin (net.width ℓ.succ.castSucc) × Bool))
    (ℓ : Fin (L + 1)) :
    (∀ x ∈ phaseTwoOuter net q p xbar ε F C ℓ.castSucc, ∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
      (∀ x ∈ phaseTwoOuter net q p xbar ε F C ℓ.castSucc,
        (ℓ = 0 → ∀ j, ∃ k : ℕ, (k : ℝ) = (q : ℝ) * x j) ∧
        (ℓ ≠ 0 → ∀ j, Optimization.IsBinary (x j))) := by
  cases ℓ using Fin.cases with
  | zero =>
    rw [Fin.castSucc_zero, phaseTwoOuter_zero]
    exact ⟨fun _ hx ↦ hx.1.1, fun _ hx ↦ ⟨fun _ ↦ hx.1.2, fun h ↦ absurd rfl h⟩⟩
  | succ k =>
    change (∀ x ∈ hiddenOuterApprox _ (F k.castSucc) (C k.castSucc), ∀ j, 0 ≤ x j ∧ x j ≤ 1) ∧
      (∀ x ∈ hiddenOuterApprox _ (F k.castSucc) (C k.castSucc),
        (k.succ = 0 → ∀ j, ∃ m : ℕ, (m : ℝ) = (q : ℝ) * x j) ∧
        (k.succ ≠ 0 → ∀ j, Optimization.IsBinary (x j)))
    exact ⟨fun _ hx j ↦ (hx.1.1 j).mem_Icc,
      fun _ hx ↦ ⟨fun h ↦ absurd h (Fin.succ_ne_zero k), fun _ ↦ hx.1.1⟩⟩

/-- Multi-layer Phase 2 cut-generation loop: runs two-variable cut generation at layer 1
(`m = 0`), and variable fixing followed by two-variable cut generation at layers
`2, ..., L + 1`. -/
@[expose]
noncomputable def verifyBnnPhaseTwoAux {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ}
    (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) (maxFail : ℕ) :
    (m : ℕ) → m ≤ L + 1 →
      InApprox net ×
      ((ℓ : Fin (L + 1)) → Finset (Fin (net.width ℓ.succ.castSucc) × Bool)) ×
      ((ℓ : Fin (L + 1)) →
        Finset (Fin (net.width ℓ.succ.castSucc) × Bool × Fin (net.width ℓ.succ.castSucc) × Bool)) →
      InApprox net ×
      ((ℓ : Fin (L + 1)) → Finset (Fin (net.width ℓ.succ.castSucc) × Bool)) ×
      ((ℓ : Fin (L + 1)) →
        Finset (Fin (net.width ℓ.succ.castSucc) × Bool × Fin (net.width ℓ.succ.castSucc) × Bool))
  | 0, _, st => st
  | m + 1, hm, st =>
    let (Xin, F, C) := verifyBnnPhaseTwoAux net hq p xbar ε maxFail m (Nat.le_of_succ_le hm) st
    let ℓ : Fin (L + 1) := ⟨m, Nat.lt_of_succ_le hm⟩
    let hfin := phaseTwoOuter_finite net hq p xbar ε F C ℓ.castSucc
    if m = 0 then
      let res := genTwoVarIneq net q ℓ hfin maxFail Xin (F ℓ) (C ℓ)
      (res.1, F, Function.update C ℓ res.2)
    else
      let res1 := phaseTwoFixVar net q ℓ hfin Xin (F ℓ)
      let F' := Function.update F ℓ res1.2
      let res2 := genTwoVarIneq net q ℓ
        (phaseTwoOuter_finite net hq p xbar ε F' C ℓ.castSucc) maxFail res1.1 (F' ℓ) (C ℓ)
      (res2.1, F', Function.update C ℓ res2.2)

lemma verifyBnnPhaseTwoAux_def {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ}
    (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) (maxFail : ℕ)
    (m : ℕ) (hm : m ≤ L + 1)
    (st : InApprox net ×
      ((ℓ : Fin (L + 1)) → Finset (Fin (net.width ℓ.succ.castSucc) × Bool)) ×
      ((ℓ : Fin (L + 1)) →
        Finset (Fin (net.width ℓ.succ.castSucc) × Bool ×
          Fin (net.width ℓ.succ.castSucc) × Bool))) :
    verifyBnnPhaseTwoAux net hq p xbar ε maxFail m hm st =
      match m, hm with
      | 0, _ => st
      | m + 1, hm =>
        let (Xin, F, C) :=
          verifyBnnPhaseTwoAux net hq p xbar ε maxFail m (Nat.le_of_succ_le hm) st
        let ℓ : Fin (L + 1) := ⟨m, Nat.lt_of_succ_le hm⟩
        let hfin := phaseTwoOuter_finite net hq p xbar ε F C ℓ.castSucc
        if m = 0 then
          let res := genTwoVarIneq net q ℓ hfin maxFail Xin (F ℓ) (C ℓ)
          (res.1, F, Function.update C ℓ res.2)
        else
          let res1 := phaseTwoFixVar net q ℓ hfin Xin (F ℓ)
          let F' := Function.update F ℓ res1.2
          let res2 := genTwoVarIneq net q ℓ
            (phaseTwoOuter_finite net hq p xbar ε F' C ℓ.castSucc) maxFail res1.1 (F' ℓ) (C ℓ)
          (res2.1, F', Function.update C ℓ res2.2) := by
  cases m <;> rfl

/-- Complete Phase 2 cut-generation pass starting from Phase 1 variable fixings `phaseOneFixedCuts`
and an inner approximation `Xin`. -/
@[expose]
noncomputable def verifyBnnPhaseTwo {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ}
    (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) (maxFail : ℕ)
    (Xin : InApprox net) :=
  verifyBnnPhaseTwoAux net hq p xbar ε maxFail (L + 1) le_rfl
    (Xin, phaseOneFixedCuts net q p xbar ε, fun _ ↦ ∅)

lemma verifyBnnPhaseTwo_def {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ}
    (hq : 0 < q) (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) (maxFail : ℕ)
    (Xin : InApprox net) :
    verifyBnnPhaseTwo net hq p xbar ε maxFail Xin =
      verifyBnnPhaseTwoAux net hq p xbar ε maxFail (L + 1) le_rfl
        (Xin, phaseOneFixedCuts net q p xbar ε, fun _ ↦ ∅) :=
  rfl

/-- Full soundness of `verifyBnnPhaseTwo`: preserves `StepSoundOuter`, contains every reachable
layer `X^ℓ ⊆ X_out^ℓ`, and maintains the inner-approximation invariant `X_in^ℓ ⊆ X_out^ℓ`
across all layers `0 ≤ ℓ ≤ L + 1`. -/
theorem verifyBnnPhaseTwo_sound {L : ℕ} (net : BinarizedNetwork (L + 1)) {q : ℕ} (hq : 0 < q)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (ε : ℝ) (maxFail : ℕ)
    {Xin : InApprox net}
    (hXin : ∀ m : Fin (L + 2), (Xin m : Set _) ⊆ phaseOneOuter net q p xbar ε m) :
    let res := verifyBnnPhaseTwo net hq p xbar ε maxFail Xin
    let Xout := phaseTwoOuter net q p xbar ε res.2.1 res.2.2
    StepSoundOuter net Xout ∧
      (∀ m : Fin (L + 2), net.reachableLayer q p xbar ε m ⊆ Xout m) ∧
      (∀ m : Fin (L + 2), (res.1 m : Set _) ⊆ Xout m) := by
  have haux : ∀ (m : ℕ) (hm : m ≤ L + 1),
      let res := verifyBnnPhaseTwoAux net hq p xbar ε maxFail m hm
        (Xin, phaseOneFixedCuts net q p xbar ε, fun _ ↦ ∅)
      let Xout := phaseTwoOuter net q p xbar ε res.2.1 res.2.2
      StepSoundOuter net Xout ∧ ∀ ℓ : Fin (L + 2), (res.1 ℓ : Set _) ⊆ Xout ℓ := by
    intro m
    induction m with
    | zero =>
      intro _
      have heq : phaseTwoOuter net q p xbar ε (phaseOneFixedCuts net q p xbar ε) (fun _ ↦ ∅) =
          phaseOneOuter net q p xbar ε := by
        funext ℓ
        cases ℓ using Fin.cases with
        | zero => simp
        | succ k =>
          ext x
          rw [phaseTwoOuter_succ, phaseOneOuter_succ, hiddenOuterApprox_def, twoVarCutSet_def]
          simp
      dsimp only [verifyBnnPhaseTwoAux]
      rw [heq]
      exact ⟨phaseOneOuter_stepSound net hq p xbar ε, hXin⟩
    | succ m ih =>
      intro hm
      have ih_res := ih (Nat.le_of_succ_le hm)
      rcases hst_eq : verifyBnnPhaseTwoAux net hq p xbar ε maxFail m (Nat.le_of_succ_le hm)
        (Xin, phaseOneFixedCuts net q p xbar ε, fun _ ↦ ∅) with ⟨Xin_p, F_p, C_p⟩
      rw [hst_eq] at ih_res
      obtain ⟨hst_p, hxin_p⟩ := ih_res
      let ℓ : Fin (L + 1) := ⟨m, Nat.lt_of_succ_le hm⟩
      dsimp only [verifyBnnPhaseTwoAux]
      rw [hst_eq]
      dsimp only
      split_ifs with hm0
      · obtain ⟨hbox, hdom⟩ := phaseTwoOuter_box_and_dom net q p xbar ε F_p C_p ℓ
        have hgen := genTwoVarIneq_sound net hq ℓ hst_p
          (phaseTwoOuter_finite net hq p xbar ε F_p C_p ℓ.castSucc) hbox hdom maxFail
          (phaseTwoOuter_succ net q p xbar ε F_p C_p ℓ) hxin_p
        dsimp only at hgen
        rw [phaseTwoOuter_update_C] at hgen
        exact ⟨hgen.2.1, hgen.2.2⟩
      · obtain ⟨hbox1, hdom1⟩ := phaseTwoOuter_box_and_dom net q p xbar ε F_p C_p ℓ
        have hfix := phaseTwoFixVar_sound net hq ℓ hst_p
          (phaseTwoOuter_finite net hq p xbar ε F_p C_p ℓ.castSucc) hbox1 hdom1
          (phaseTwoOuter_succ net q p xbar ε F_p C_p ℓ) hxin_p
        dsimp only at hfix
        rw [phaseTwoOuter_update_F] at hfix
        let res1 := phaseTwoFixVar net q ℓ
          (phaseTwoOuter_finite net hq p xbar ε F_p C_p ℓ.castSucc) Xin_p (F_p ℓ)
        let F' := Function.update F_p ℓ res1.2
        obtain ⟨hbox2, hdom2⟩ := phaseTwoOuter_box_and_dom net q p xbar ε F' C_p ℓ
        have hgen := genTwoVarIneq_sound net hq ℓ hfix.2.1
          (phaseTwoOuter_finite net hq p xbar ε F' C_p ℓ.castSucc) hbox2 hdom2 maxFail
          (phaseTwoOuter_succ net q p xbar ε F' C_p ℓ) hfix.2.2
        dsimp only at hgen
        rw [phaseTwoOuter_update_C] at hgen
        exact ⟨hgen.2.1, hgen.2.2⟩
  obtain ⟨hst, hxin_f⟩ := haux (L + 1) le_rfl
  exact ⟨hst, net.reachableLayer_subset_of_stepSoundOuter q p xbar ε
    (by rw [phaseTwoOuter_zero]) hst, hxin_f⟩

/-- Feasibility predicate for the Single-IP formulation tightened with layerwise outer
approximations `Xout ℓ` for every hidden layer `ℓ : Fin (L + 1)`. -/
@[expose]
def IsTightenedSingleIpFeasible {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 2)))) (ε : ℝ)
    (Xout : (ℓ : Fin (L + 1)) → Set (Fin (net.width ℓ.succ.castSucc) → ℝ))
    (x : (ℓ : Fin (L + 2)) → Fin (net.width ℓ.castSucc) → ℝ)
    (y : Fin (net.width 0) → ℤ)
    (z : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} → ℝ)
    (v : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} →
      Fin (net.width (Fin.last (L + 1)).castSucc) → ℝ) : Prop :=
  IsSingleIpFeasible net q p xbar tbar ε x y z v ∧ ∀ ℓ : Fin (L + 1), x ℓ.succ ∈ Xout ℓ

lemma isTightenedSingleIpFeasible_def {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 2))))
    (ε : ℝ) (Xout : (ℓ : Fin (L + 1)) → Set (Fin (net.width ℓ.succ.castSucc) → ℝ))
    (x : (ℓ : Fin (L + 2)) → Fin (net.width ℓ.castSucc) → ℝ)
    (y : Fin (net.width 0) → ℤ)
    (z : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} → ℝ)
    (v : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} →
      Fin (net.width (Fin.last (L + 1)).castSucc) → ℝ) :
    IsTightenedSingleIpFeasible net q p xbar tbar ε Xout x y z v =
      (IsSingleIpFeasible net q p xbar tbar ε x y z v ∧ ∀ ℓ : Fin (L + 1), x ℓ.succ ∈ Xout ℓ) :=
  rfl

@[simp, grind =]
lemma isTightenedSingleIpFeasible_iff {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 2))))
    (ε : ℝ) (Xout : (ℓ : Fin (L + 1)) → Set (Fin (net.width ℓ.succ.castSucc) → ℝ))
    (x : (ℓ : Fin (L + 2)) → Fin (net.width ℓ.castSucc) → ℝ)
    (y : Fin (net.width 0) → ℤ)
    (z : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} → ℝ)
    (v : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} →
      Fin (net.width (Fin.last (L + 1)).castSucc) → ℝ) :
    IsTightenedSingleIpFeasible net q p xbar tbar ε Xout x y z v ↔
      IsSingleIpFeasible net q p xbar tbar ε x y z v ∧ ∀ ℓ : Fin (L + 1), x ℓ.succ ∈ Xout ℓ :=
  by rfl

/-- Objective image of the tightened Single-IP formulation. -/
@[expose]
noncomputable def tightenedSingleIpObjSet {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 2))))
    (ε : ℝ) (Xout : (ℓ : Fin (L + 1)) → Set (Fin (net.width ℓ.succ.castSucc) → ℝ)) : Set ℝ :=
  {r : ℝ | ∃ x y z v, IsTightenedSingleIpFeasible net q p xbar tbar ε Xout x y z v ∧
    r = singleIpObj net tbar z v}

lemma tightenedSingleIpObjSet_def {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 2))))
    (ε : ℝ) (Xout : (ℓ : Fin (L + 1)) → Set (Fin (net.width ℓ.succ.castSucc) → ℝ)) :
    tightenedSingleIpObjSet net q p xbar tbar ε Xout =
      {r : ℝ | ∃ x y z v, IsTightenedSingleIpFeasible net q p xbar tbar ε Xout x y z v ∧
        r = singleIpObj net tbar z v} :=
  rfl

/-- Optimal objective value of the tightened Single-IP formulation. -/
@[expose]
noncomputable def tightenedSingleIpObj {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 2))))
    (ε : ℝ) (Xout : (ℓ : Fin (L + 1)) → Set (Fin (net.width ℓ.succ.castSucc) → ℝ)) : ℝ :=
  sSup (tightenedSingleIpObjSet net q p xbar tbar ε Xout)

lemma tightenedSingleIpObj_def {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 2))))
    (ε : ℝ) (Xout : (ℓ : Fin (L + 1)) → Set (Fin (net.width ℓ.succ.castSucc) → ℝ)) :
    tightenedSingleIpObj net q p xbar tbar ε Xout =
      sSup (tightenedSingleIpObjSet net q p xbar tbar ε Xout) :=
  rfl

/-- Adding valid outer-approximation constraints `x^ℓ ∈ X_out^ℓ` preserves the exact feasible
set of the Single-IP formulation when `0 < q` and `X^ℓ ⊆ X_out^ℓ`. -/
theorem isTightenedSingleIpFeasible_iff_isSingleIpFeasible {L : ℕ}
    (net : BinarizedNetwork (L + 1)) {q : ℕ} (hq : 0 < q) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 2)))) (ε : ℝ)
    {Xout : (ℓ : Fin (L + 1)) → Set (Fin (net.width ℓ.succ.castSucc) → ℝ)}
    (hXout : ∀ ℓ : Fin (L + 1), net.reachableLayer q p xbar ε ℓ.succ ⊆ Xout ℓ)
    (x : (ℓ : Fin (L + 2)) → Fin (net.width ℓ.castSucc) → ℝ)
    (y : Fin (net.width 0) → ℤ)
    (z : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} → ℝ)
    (v : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} →
      Fin (net.width (Fin.last (L + 1)).castSucc) → ℝ) :
    IsTightenedSingleIpFeasible net q p xbar tbar ε Xout x y z v ↔
      IsSingleIpFeasible net q p xbar tbar ε x y z v := by
  refine ⟨fun h ↦ h.1, fun h ↦ ⟨h, fun ℓ ↦ hXout ℓ ?_⟩⟩
  obtain ⟨horig, _⟩ := singleIp_to_origIp net hq p xbar tbar ε h
  have hx_eval := (isOrigIpFeasible_iff_evalLayer net q p xbar ε x).mp horig
  rw [hx_eval.2]
  exact net.evalLayer_mem_reachableLayer q p xbar ε hx_eval.1 ℓ.succ

/-- Equivalence between `ε`-verification and non-positivity of the tightened Single-IP optimal
objective value. -/
theorem isEpsVerified_iff_tightenedSingleIpObj_nonpos {L : ℕ}
    (net : BinarizedNetwork (L + 1)) {q : ℕ} (hq : 0 < q) (p : ENNReal)
    {xbar : Fin (net.width 0) → ℝ} (hxbar : xbar ∈ quantizedBox (net.width 0) q)
    {tbar : Fin (net.width (Fin.last (L + 2)))} (ht : ∃ t, t ≠ tbar) {ε : ℝ} (hε : 0 ≤ ε)
    {Xout : (ℓ : Fin (L + 1)) → Set (Fin (net.width ℓ.succ.castSucc) → ℝ)}
    (hXout : ∀ ℓ : Fin (L + 1), net.reachableLayer q p xbar ε ℓ.succ ⊆ Xout ℓ) :
    net.IsEpsVerified q p xbar tbar ε ↔ tightenedSingleIpObj net q p xbar tbar ε Xout ≤ 0 := by
  have hset : tightenedSingleIpObjSet net q p xbar tbar ε Xout =
      singleIpObjSet net q p xbar tbar ε := by
    ext r
    simp only [tightenedSingleIpObjSet, singleIpObjSet_def, Set.mem_ofPred_eq,
      isTightenedSingleIpFeasible_iff_isSingleIpFeasible net hq p xbar tbar ε hXout]
  rw [tightenedSingleIpObj, hset, ← BinarizedNetwork.singleIpObj_def,
    isEpsVerified_iff_singleIpObj_nonpos net hq p hxbar ht hε]

/-- Early-termination `TRUE` certificate: any upper bound `zUBVal ≤ 0` on the tightened Single-IP
objective certifies `IsEpsVerified`. -/
theorem verifyBnn_early_true_of_upper_bound {L : ℕ}
    (net : BinarizedNetwork (L + 1)) {q : ℕ} (hq : 0 < q) (p : ENNReal)
    {xbar : Fin (net.width 0) → ℝ} (hxbar : xbar ∈ quantizedBox (net.width 0) q)
    {tbar : Fin (net.width (Fin.last (L + 2)))} (ht : ∃ t, t ≠ tbar) {ε : ℝ} (hε : 0 ≤ ε)
    {Xout : (ℓ : Fin (L + 1)) → Set (Fin (net.width ℓ.succ.castSucc) → ℝ)}
    (hXout : ∀ ℓ : Fin (L + 1), net.reachableLayer q p xbar ε ℓ.succ ⊆ Xout ℓ)
    {zUBVal : ℝ}
    (hub : ∀ r ∈ tightenedSingleIpObjSet net q p xbar tbar ε Xout, r ≤ zUBVal)
    (hle : zUBVal ≤ 0) :
    net.IsEpsVerified q p xbar tbar ε := by
  rw [isEpsVerified_iff_tightenedSingleIpObj_nonpos net hq p hxbar ht hε hXout,
    tightenedSingleIpObj]
  have hne : (tightenedSingleIpObjSet net q p xbar tbar ε Xout).Nonempty := by
    obtain ⟨t, hne_t⟩ := ht
    have horig : IsOrigIpFeasible net q p xbar ε (net.evalLayer xbar) :=
      (isOrigIpFeasible_iff_evalLayer net q p xbar ε (net.evalLayer xbar)).mpr
        ⟨net.mem_perturbedInputs_self p hxbar hε, rfl⟩
    obtain ⟨y, z, v, hfeas, _⟩ := origIp_to_singleIp net hq p xbar tbar ε horig hne_t
    exact ⟨singleIpObj net tbar z v, net.evalLayer xbar, y, z, v,
      (isTightenedSingleIpFeasible_iff_isSingleIpFeasible net hq p xbar tbar ε hXout _ _ _ _).mpr
        hfeas, rfl⟩
  exact le_trans (csSup_le hne hub) hle

/-- Early-termination `FALSE` certificate: any feasible tightened Single-IP solution with
positive objective `0 < zLBVal` refutes `IsEpsVerified`. -/
theorem verifyBnn_early_false_of_lower_bound {L : ℕ}
    (net : BinarizedNetwork (L + 1)) {q : ℕ} (hq : 0 < q) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 2)))) (ε : ℝ)
    {Xout : (ℓ : Fin (L + 1)) → Set (Fin (net.width ℓ.succ.castSucc) → ℝ)}
    {x : (ℓ : Fin (L + 2)) → Fin (net.width ℓ.castSucc) → ℝ}
    {y : Fin (net.width 0) → ℤ}
    {z : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} → ℝ}
    {v : {t : Fin (net.width (Fin.last (L + 2))) // t ≠ tbar} →
      Fin (net.width (Fin.last (L + 1)).castSucc) → ℝ}
    (hfeas : IsTightenedSingleIpFeasible net q p xbar tbar ε Xout x y z v)
    {zLBVal : ℝ} (hlb : zLBVal ≤ singleIpObj net tbar z v) (hpos : 0 < zLBVal) :
    ¬ net.IsEpsVerified q p xbar tbar ε := by
  intro hver
  obtain ⟨horig, t, hne_t, hobj⟩ := singleIp_to_origIp net hq p xbar tbar ε hfeas.1
  let x₀ : Fin (net.width 0) → ℝ := x 0
  have hx_eval : x₀ ∈ net.perturbedInputs q p xbar ε ∧ x = net.evalLayer x₀ :=
    (isOrigIpFeasible_iff_evalLayer net q p xbar ε x).mp horig
  have hle := hver x₀ hx_eval.1 t hne_t
  rw [origIpObj_def, hx_eval.2, ← BinarizedNetwork.eval_apply, ← BinarizedNetwork.eval_apply]
    at hobj
  linarith

end VerifyBnnTop

/-! ### Perturbation Selection (Algorithm 6) -/

section PerturbationSelection

/-- Single bisection/doubling iteration updating `(ε, ε_l, ε_u)` given best verification upper
bound `zBar`. -/
@[expose]
noncomputable def pertSelStep (state : ℝ × ℝ × Option ℝ) (zBar : ℝ) : ℝ × ℝ × Option ℝ :=
  let (ε, εl, εu) := state
  if zBar ≤ 0 then
    match εu with
    | none => (2 * ε, ε, none)
    | some u => ((ε + u) / 2, ε, some u)
  else
    ((ε + εl) / 2, εl, some ε)

lemma pertSelStep_def (state : ℝ × ℝ × Option ℝ) (zBar : ℝ) :
    pertSelStep state zBar =
      let (ε, εl, εu) := state
      if zBar ≤ 0 then
        match εu with
        | none => (2 * ε, ε, none)
        | some u => ((ε + u) / 2, ε, some u)
      else
        ((ε + εl) / 2, εl, some ε) :=
  rfl

/-- Perturbation-selection binary search starting from `(ε_init, 0, none)` over a sequence
`zBars` of upper bounds. -/
@[expose]
noncomputable def pertSelRun (ε_init : ℝ) (zBars : List ℝ) : ℝ × ℝ × Option ℝ :=
  zBars.foldl pertSelStep (ε_init, 0, none)

lemma pertSelRun_def (ε_init : ℝ) (zBars : List ℝ) :
    pertSelRun ε_init zBars = zBars.foldl pertSelStep (ε_init, 0, none) :=
  rfl

/-- Bracket and ordering invariants of `PerturbationSelection`: `0 ≤ ε_l < ε`, and whenever
`ε_u = some u`, `ε` is the exact midpoint `(u + ε_l) / 2` and `ε_l < ε < u`. -/
theorem pertSelRun_order {ε_init : ℝ} (hε : 0 < ε_init) (zBars : List ℝ) :
    let st := pertSelRun ε_init zBars
    0 ≤ st.2.1 ∧ st.2.1 < st.1 ∧
      ∀ u, st.2.2 = some u → st.1 < u ∧ st.1 = (u + st.2.1) / 2 := by
  have hfold : ∀ (zs : List ℝ) (st : ℝ × ℝ × Option ℝ),
      (0 ≤ st.2.1 ∧ st.2.1 < st.1 ∧
        ∀ u, st.2.2 = some u → st.1 < u ∧ st.1 = (u + st.2.1) / 2) →
      let res := zs.foldl pertSelStep st
      0 ≤ res.2.1 ∧ res.2.1 < res.1 ∧
        ∀ u, res.2.2 = some u → res.1 < u ∧ res.1 = (u + res.2.1) / 2 := by
    intro zs
    induction zs with
    | nil => intro st hst; exact hst
    | cons z rest ih =>
      intro st ⟨h0, hlt, hu⟩
      obtain ⟨ε, εl, εu⟩ := st
      dsimp only [List.foldl_cons, pertSelStep]
      split_ifs with hz
      · cases εu with
        | none =>
          refine ih (2 * ε, ε, none) ⟨le_trans h0 hlt.le, by linarith, fun _ h ↦ by simp at h⟩
        | some u =>
          obtain ⟨hlt_u, hmid⟩ := hu u rfl
          refine ih ((ε + u) / 2, ε, some u) ⟨le_trans h0 hlt.le, by linarith, ?_⟩
          intro u' hu'
          injection hu' with h_eq
          subst h_eq
          exact ⟨by linarith, by ring⟩
      · refine ih ((ε + εl) / 2, εl, some ε) ⟨h0, by linarith, ?_⟩
        intro u' hu'
        injection hu' with h_eq
        subst h_eq
        exact ⟨by linarith, by ring⟩
  exact hfold zBars (ε_init, 0, none) ⟨le_rfl, hε, fun _ h ↦ by simp at h⟩

/-- Soundness of the lower perturbation bound `ε_l` maintained by `PerturbationSelection`:
if `xbar` is `0`-verified and every `zBar ≤ 0` step is a valid verification certificate,
then `xbar` is `ε_l`-verified at termination. -/
theorem pertSelRun_lower_verified {L : ℕ} (net : BinarizedNetwork L) (q : ℕ) (p : ENNReal)
    (xbar : Fin (net.width 0) → ℝ) (tbar : Fin (net.width (Fin.last (L + 1))))
    (hver0 : net.IsEpsVerified q p xbar tbar 0) (ε_init : ℝ) (zBars : List ℝ)
    (hsound : ∀ k : ℕ, (hk : k < zBars.length) → zBars[k] ≤ 0 →
      net.IsEpsVerified q p xbar tbar (pertSelRun ε_init (zBars.take k)).1) :
    net.IsEpsVerified q p xbar tbar (pertSelRun ε_init zBars).2.1 := by
  induction zBars using List.reverseRecOn with
  | nil => simpa [pertSelRun] using hver0
  | append_singleton zs z ih =>
    have hsound_pre : ∀ k : ℕ, (hk : k < zs.length) → zs[k] ≤ 0 →
        net.IsEpsVerified q p xbar tbar (pertSelRun ε_init (zs.take k)).1 := by
      intro k hk hz
      have hk' : k < (zs ++ [z]).length := by simp; omega
      have htake : (zs ++ [z]).take k = zs.take k := List.take_append_of_le_length hk.le
      have hget : (zs ++ [z])[k]'hk' = zs[k]'hk := List.getElem_append_left hk
      simpa [pertSelRun, htake, hget] using hsound k hk' (by rwa [hget])
    have ih_ver := ih hsound_pre
    have hrun : pertSelRun ε_init (zs ++ [z]) = pertSelStep (pertSelRun ε_init zs) z := by
      simp [pertSelRun]
    rw [hrun]
    dsimp only [pertSelStep]
    split_ifs with hz
    · have hk_last : zs.length < (zs ++ [z]).length := by simp
      have htake_last : (zs ++ [z]).take zs.length = zs := by simp
      have hget_last : (zs ++ [z])[zs.length]'hk_last = z := by simp
      have hver_cur := hsound zs.length hk_last (by rwa [hget_last])
      rw [htake_last] at hver_cur
      cases hopt : (pertSelRun ε_init zs).2.2 <;> simpa [hopt] using hver_cur
    · exact ih_ver

/-- Bisection width halving: once `ε_u = some u` is established, every subsequent iteration
halves the bracket width `u - ε_l`. -/
theorem pertSelStep_halves_width {ε εl u zBar : ℝ} (hmid : ε = (u + εl) / 2) :
    let st' := pertSelStep (ε, εl, some u) zBar
    ∃ u', st'.2.2 = some u' ∧ u' - st'.2.1 = (u - εl) / 2 := by
  dsimp only [pertSelStep]
  split_ifs with hz
  · exact ⟨u, rfl, by linarith⟩
  · exact ⟨ε, rfl, by linarith⟩

end PerturbationSelection

/-! ### Output-margin upper bound $\bar{z}_{\mathrm{UB}}$ (Section 4.3) -/

section OutputMarginBound

namespace BinarizedNetwork

/-- Set of output-layer margins $a_t^{L+1}(x^L) - a_{\bar{t}}^{L+1}(x^L)$ over all
$x^L \in \{0, 1\}^{n^L}$ and $t \in N^{L+1}$. -/
@[expose]
noncomputable def zUBSet {L : ℕ} (net : BinarizedNetwork L)
    (tbar : Fin (net.width (Fin.last (L + 1)))) : Set ℝ :=
  {r : ℝ | ∃ xL : Fin (net.width (Fin.last L).castSucc) → ℝ,
    (∀ i, Optimization.IsBinary (xL i)) ∧
    ∃ t : Fin (net.width (Fin.last (L + 1))),
      r = net.layerAffine (Fin.last L) xL t - net.layerAffine (Fin.last L) xL tbar}

lemma zUBSet_def {L : ℕ} (net : BinarizedNetwork L)
    (tbar : Fin (net.width (Fin.last (L + 1)))) :
    net.zUBSet tbar =
      {r : ℝ | ∃ xL : Fin (net.width (Fin.last L).castSucc) → ℝ,
        (∀ i, Optimization.IsBinary (xL i)) ∧
        ∃ t : Fin (net.width (Fin.last (L + 1))),
          r = net.layerAffine (Fin.last L) xL t - net.layerAffine (Fin.last L) xL tbar} :=
  rfl

/-- Natural output-margin upper bound $\bar{z}_{\mathrm{UB}}$ used to normalize LP and optimality
gaps. -/
@[expose]
noncomputable def zUB {L : ℕ} (net : BinarizedNetwork L)
    (tbar : Fin (net.width (Fin.last (L + 1)))) : ℝ :=
  sSup (net.zUBSet tbar)

lemma zUB_def {L : ℕ} (net : BinarizedNetwork L)
    (tbar : Fin (net.width (Fin.last (L + 1)))) :
    net.zUB tbar = sSup (net.zUBSet tbar) :=
  rfl

theorem zUBSet_finite {L : ℕ} (net : BinarizedNetwork L)
    (tbar : Fin (net.width (Fin.last (L + 1)))) :
    (net.zUBSet tbar).Finite := by
  have hbin :
      {xL : Fin (net.width (Fin.last L).castSucc) → ℝ |
        ∀ i, Optimization.IsBinary (xL i)}.Finite := by
    have hsub :
        {xL : Fin (net.width (Fin.last L).castSucc) → ℝ |
          ∀ i, Optimization.IsBinary (xL i)} ⊆
        Set.range (fun f : Fin (net.width (Fin.last L).castSucc) → Bool ↦
          fun i ↦ if f i then (1 : ℝ) else 0) := by
      intro xL hx
      refine ⟨fun i ↦ decide (xL i = 1), funext fun i ↦ ?_⟩
      rcases hx i with h0 | h1
      · simp [h0]
      · simp [h1]
    exact (Set.finite_range _).subset hsub
  have hunion : (⋃ xL ∈ {xL | ∀ i, Optimization.IsBinary (xL i)},
      Set.range (fun t ↦ net.layerAffine (Fin.last L) xL t -
        net.layerAffine (Fin.last L) xL tbar)).Finite :=
    hbin.biUnion fun _ _ ↦ Set.finite_range _
  refine hunion.subset fun r hr ↦ ?_
  obtain ⟨xL, hxL, t, rfl⟩ := hr
  exact Set.mem_biUnion hxL ⟨t, rfl⟩

theorem zUBSet_nonempty {L : ℕ} (net : BinarizedNetwork L)
    (tbar : Fin (net.width (Fin.last (L + 1)))) :
    (net.zUBSet tbar).Nonempty :=
  ⟨0, fun _ ↦ 0, fun _ ↦ Or.inl rfl, tbar, by simp⟩

/-- $\bar{z}_{\mathrm{UB}}$ is always nonnegative (attained at $t = \bar{t}$). -/
theorem zUB_nonneg {L : ℕ} (net : BinarizedNetwork L)
    (tbar : Fin (net.width (Fin.last (L + 1)))) :
    0 ≤ net.zUB tbar := by
  rw [zUB_def]
  exact le_csSup (net.zUBSet_finite tbar).bddAbove
    ⟨fun _ ↦ 0, fun _ ↦ Or.inl rfl, tbar, by simp⟩

/-- For any network with at least one hidden layer (`L + 1`), `verifObj` is bounded above by
`zUB`. -/
theorem verifObj_le_zUB {L : ℕ} (net : BinarizedNetwork (L + 1)) (q : ℕ)
    (p : ENNReal) {xbar : Fin (net.width 0) → ℝ} (hxbar : xbar ∈ quantizedBox (net.width 0) q)
    {tbar : Fin (net.width (Fin.last (L + 2)))} (ht : ∃ t, t ≠ tbar) {ε : ℝ} (hε : 0 ≤ ε) :
    net.verifObj q p xbar tbar ε ≤ net.zUB tbar := by
  rw [verifObj_def, zUB_def]
  refine csSup_le (net.verifObjSet_nonempty q p hxbar ht hε) ?_
  rintro r ⟨x, _, t, _, rfl⟩
  refine le_csSup (net.zUBSet_finite tbar).bddAbove ?_
  exact ⟨net.evalLayer x (Fin.last (L + 1)), fun i ↦ net.evalLayer_isBinary_succ x (Fin.last L) i,
    t, rfl⟩

/-- Closed-form maximum over output classes $t \in N^{L+1}$ for $\bar{z}_{\mathrm{UB}}$:
$\max_t \big(\sum_i |W_{ti}^{L+1} - W_{\bar{t}i}^{L+1}| + (b_t^{L+1} - b_{\bar{t}}^{L+1})\big)$. -/
theorem zUB_eq_sSup_abs_sum {L : ℕ} (net : BinarizedNetwork L)
    (tbar : Fin (net.width (Fin.last (L + 1)))) :
    net.zUB tbar =
      sSup (Set.range fun t : Fin (net.width (Fin.last (L + 1))) ↦
        (∑ i, |((net.weight (Fin.last L) t i : ℤ) : ℝ) -
          ((net.weight (Fin.last L) tbar i : ℤ) : ℝ)|) +
          ((net.bias (Fin.last L) t : ℝ) - (net.bias (Fin.last L) tbar : ℝ))) := by
  let f : Fin (net.width (Fin.last (L + 1))) → ℝ := fun t ↦
    (∑ i, |((net.weight (Fin.last L) t i : ℤ) : ℝ) -
      ((net.weight (Fin.last L) tbar i : ℤ) : ℝ)|) +
      ((net.bias (Fin.last L) t : ℝ) - (net.bias (Fin.last L) tbar : ℝ))
  have hf_ne : (Set.range f).Nonempty := ⟨f tbar, tbar, rfl⟩
  have hf_bdd : BddAbove (Set.range f) := (Set.finite_range f).bddAbove
  rw [zUB_def]
  refine le_antisymm ?_ ?_
  · refine csSup_le (net.zUBSet_nonempty tbar) ?_
    rintro r ⟨xL, hxL, t, rfl⟩
    refine le_trans ?_ (le_csSup hf_bdd ⟨t, rfl⟩)
    rw [layerAffine_apply, layerAffine_apply]
    have hdiff :
        (∑ j, ((net.weight (Fin.last L) t j : ℤ) : ℝ) * (2 * xL j - 1) +
            (net.bias (Fin.last L) t : ℝ)) -
          (∑ j, ((net.weight (Fin.last L) tbar j : ℤ) : ℝ) * (2 * xL j - 1) +
            (net.bias (Fin.last L) tbar : ℝ)) =
        (∑ j, (((net.weight (Fin.last L) t j : ℤ) : ℝ) -
            ((net.weight (Fin.last L) tbar j : ℤ) : ℝ)) * (2 * xL j - 1)) +
          ((net.bias (Fin.last L) t : ℝ) - (net.bias (Fin.last L) tbar : ℝ)) := by
      rw [← sub_add_sub_comm, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdiff]
    have hsum_le :
        (∑ j, (((net.weight (Fin.last L) t j : ℤ) : ℝ) -
            ((net.weight (Fin.last L) tbar j : ℤ) : ℝ)) * (2 * xL j - 1)) ≤
          ∑ j, |((net.weight (Fin.last L) t j : ℤ) : ℝ) -
            ((net.weight (Fin.last L) tbar j : ℤ) : ℝ)| := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rcases hxL j with h0 | h1
      · rw [h0]
        have hmul : (((net.weight (Fin.last L) t j : ℤ) : ℝ) -
            ((net.weight (Fin.last L) tbar j : ℤ) : ℝ)) * (2 * 0 - 1) =
            -(((net.weight (Fin.last L) t j : ℤ) : ℝ) -
              ((net.weight (Fin.last L) tbar j : ℤ) : ℝ)) := by ring
        rw [hmul]
        exact neg_le_abs _
      · rw [h1]
        have hmul : (((net.weight (Fin.last L) t j : ℤ) : ℝ) -
            ((net.weight (Fin.last L) tbar j : ℤ) : ℝ)) * (2 * 1 - 1) =
            ((net.weight (Fin.last L) t j : ℤ) : ℝ) -
              ((net.weight (Fin.last L) tbar j : ℤ) : ℝ) := by ring
        rw [hmul]
        exact le_abs_self _
    linarith
  · refine csSup_le hf_ne ?_
    rintro _ ⟨t, rfl⟩
    refine le_csSup (net.zUBSet_finite tbar).bddAbove ?_
    let xStar : Fin (net.width (Fin.last L).castSucc) → ℝ := fun j ↦
      if ((net.weight (Fin.last L) tbar j : ℤ) : ℝ) ≤
        ((net.weight (Fin.last L) t j : ℤ) : ℝ) then 1 else 0
    refine ⟨xStar, fun j ↦ Optimization.isBinary_ite _, t, ?_⟩
    rw [layerAffine_apply, layerAffine_apply]
    have hsum :
        ∑ j, (((net.weight (Fin.last L) t j : ℤ) : ℝ) -
            ((net.weight (Fin.last L) tbar j : ℤ) : ℝ)) * (2 * xStar j - 1) =
          ∑ j, |((net.weight (Fin.last L) t j : ℤ) : ℝ) -
            ((net.weight (Fin.last L) tbar j : ℤ) : ℝ)| := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      dsimp only [xStar]
      split_ifs with hle
      · rw [abs_of_nonneg (sub_nonneg.mpr hle)]; ring
      · rw [abs_of_neg (sub_neg.mpr (lt_of_not_ge hle))]; ring
    rw [← sub_add_sub_comm, ← Finset.sum_sub_distrib]
    have hterm :
        (∑ j, (((net.weight (Fin.last L) t j : ℤ) : ℝ) * (2 * xStar j - 1) -
          ((net.weight (Fin.last L) tbar j : ℤ) : ℝ) * (2 * xStar j - 1))) =
        ∑ j, (((net.weight (Fin.last L) t j : ℤ) : ℝ) -
          ((net.weight (Fin.last L) tbar j : ℤ) : ℝ)) * (2 * xStar j - 1) := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hterm, hsum]

end BinarizedNetwork

end OutputMarginBound

/-! ### End-to-end algorithmic witness on `witnessNet` -/

section Witness

private lemma witnessNet_weight_last_00 :
    witnessNet.weight (Fin.last 2)
      ⟨0, show 0 < witnessNet.width (Fin.last (1 + 2)) by rw [witnessNet_width_val]; decide⟩
      ⟨0, show 0 < witnessNet.width (Fin.last 2).castSucc by rw [witnessNet_width_val]; decide⟩ =
      1 := by
  change witnessNet.weight 2 _ _ = 1
  rw [witnessNet_weight_2]
  rfl

private lemma witnessNet_weight_last_01 :
    witnessNet.weight (Fin.last 2)
      ⟨0, show 0 < witnessNet.width (Fin.last (1 + 2)) by rw [witnessNet_width_val]; decide⟩
      ⟨1, show 1 < witnessNet.width (Fin.last 2).castSucc by rw [witnessNet_width_val]; decide⟩ =
      -1 := by
  change witnessNet.weight 2 _ _ = -1
  rw [witnessNet_weight_2]
  rfl

private lemma witnessNet_weight_last_10 :
    witnessNet.weight (Fin.last 2)
      ⟨1, show 1 < witnessNet.width (Fin.last (1 + 2)) by rw [witnessNet_width_val]; decide⟩
      ⟨0, show 0 < witnessNet.width (Fin.last 2).castSucc by rw [witnessNet_width_val]; decide⟩ =
      -1 := by
  change witnessNet.weight 2 _ _ = -1
  rw [witnessNet_weight_2]
  rfl

private lemma witnessNet_weight_last_11 :
    witnessNet.weight (Fin.last 2)
      ⟨1, show 1 < witnessNet.width (Fin.last (1 + 2)) by rw [witnessNet_width_val]; decide⟩
      ⟨1, show 1 < witnessNet.width (Fin.last 2).castSucc by rw [witnessNet_width_val]; decide⟩ =
      1 := by
  change witnessNet.weight 2 _ _ = 1
  rw [witnessNet_weight_2]
  rfl

private lemma witnessNet_weight_last_20 :
    witnessNet.weight (Fin.last 2)
      ⟨2, show 2 < witnessNet.width (Fin.last (2 + 1)) by rw [witnessNet_width_val]; decide⟩
      ⟨0, show 0 < witnessNet.width (Fin.last 2).castSucc by rw [witnessNet_width_val]; decide⟩ =
      1 := by
  change witnessNet.weight 2 _ _ = 1
  rw [witnessNet_weight_2]
  rfl

private lemma witnessNet_weight_last_21 :
    witnessNet.weight (Fin.last 2)
      ⟨2, show 2 < witnessNet.width (Fin.last (2 + 1)) by rw [witnessNet_width_val]; decide⟩
      ⟨1, show 1 < witnessNet.width (Fin.last 2).castSucc by rw [witnessNet_width_val]; decide⟩ =
      1 := by
  change witnessNet.weight 2 _ _ = 1
  rw [witnessNet_weight_2]
  rfl

private lemma witnessNet_bias_last_0 :
    witnessNet.bias (Fin.last 2)
      ⟨0, show 0 < witnessNet.width (Fin.last (1 + 2)) by rw [witnessNet_width_val]; decide⟩ =
      2 := by
  change witnessNet.bias 2 _ = 2
  rw [witnessNet_bias_2]
  rfl

private lemma witnessNet_bias_last_1 :
    witnessNet.bias (Fin.last 2)
      ⟨1, show 1 < witnessNet.width (Fin.last (1 + 2)) by rw [witnessNet_width_val]; decide⟩ =
      1 := by
  change witnessNet.bias 2 _ = 1
  rw [witnessNet_bias_2]
  rfl

private lemma witnessNet_bias_last_2 :
    witnessNet.bias (Fin.last 2)
      ⟨2, show 2 < witnessNet.width (Fin.last (2 + 1)) by rw [witnessNet_width_val]; decide⟩ =
      -1 := by
  change witnessNet.bias 2 _ = -1
  rw [witnessNet_bias_2]
  rfl

private def algWc0 : Fin (witnessNet.width (Fin.last (1 + 2))) :=
  ⟨0, show 0 < witnessNet.width (Fin.last (1 + 2)) by rw [witnessNet_width_val]; decide⟩

private def algWc1 : Fin (witnessNet.width (Fin.last (1 + 2))) :=
  ⟨1, show 1 < witnessNet.width (Fin.last (1 + 2)) by rw [witnessNet_width_val]; decide⟩

private def algWc2 : Fin (witnessNet.width (Fin.last (2 + 1))) :=
  ⟨2, show 2 < witnessNet.width (Fin.last (2 + 1)) by rw [witnessNet_width_val]; decide⟩

private def algWl1_0 : Fin (witnessNet.width (0 : Fin (1 + 2)).succ) :=
  ⟨0, show 0 < witnessNet.width (0 : Fin (1 + 2)).succ by rw [witnessNet_width_val]; decide⟩

private def algWl1_1 : Fin (witnessNet.width (0 : Fin (1 + 2)).succ) :=
  ⟨1, show 1 < witnessNet.width (0 : Fin (1 + 2)).succ by rw [witnessNet_width_val]; decide⟩

/-- Layer-1 variable fixings on `witnessNet` at `ε = 1 / 4` are captured in `phaseOneFixedCuts`. -/
theorem witnessNet_phaseOneFixedCuts_layer1 :
    (⟨0, by decide⟩, true) ∈ phaseOneFixedCuts witnessNet 4 1 witnessInput (1 / 4) 0 ∧
      (⟨1, by decide⟩, false) ∈ phaseOneFixedCuts witnessNet 4 1 witnessInput (1 / 4) 0 := by
  have hx0_mem : witnessInput ∈ witnessNet.perturbedInputs 4 1 witnessInput (1 / 4) :=
    witnessNet.mem_perturbedInputs_self 1 witnessInput_mem_quantizedBox (by norm_num)
  have h1 := witnessNet_varFix_layer1_0
  have h2 := witnessNet_varFix_layer1_1
  constructor
  · rw [phaseOneFixedCuts_zero, phaseOneInputCuts_def, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Bool.not_true, signVal_false]
    refine (varFixOpt_le_iff _ (-1) ⟨witnessInput, hx0_mem⟩
      (bddAbove_varFixObjSet_of_quantizedBox _ _ fun _ hx ↦ hx.1) _).mpr fun x hx ↦ ?_
    have hfix := h1 (fun i ↦ binaryStep (witnessNet.layerAffine 0 x i))
      (by rw [BinarizedNetwork.reachableLayer_succ]; exact ⟨x, hx, rfl⟩)
    exact (witnessNet.input_propEqui (by norm_num) algWl1_0 (Or.inl rfl) hx.1).mpr hfix
  · rw [phaseOneFixedCuts_zero, phaseOneInputCuts_def, Finset.mem_filter]
    refine ⟨Finset.mem_univ _, ?_⟩
    simp only [Bool.not_false, signVal_true]
    refine (varFixOpt_le_iff _ 1 ⟨witnessInput, hx0_mem⟩
      (bddAbove_varFixObjSet_of_quantizedBox _ _ fun _ hx ↦ hx.1) _).mpr fun x hx ↦ ?_
    have hfix := h2 (fun i ↦ binaryStep (witnessNet.layerAffine 0 x i))
      (by rw [BinarizedNetwork.reachableLayer_succ]; exact ⟨x, hx, rfl⟩)
    exact (witnessNet.input_propEqui (by norm_num) algWl1_1 (Or.inr rfl) hx.1).mpr hfix

/-- End-to-end early-termination verification certificate on `witnessNet` at `ε = 1 / 4` using
`phaseOneOuter` and `verifyBnn_early_true_of_upper_bound`. -/
theorem witnessNet_verifyBnn_early_true_quarter :
    witnessNet.IsEpsVerified 4 1 witnessInput
      ⟨0, show 0 < witnessNet.width (Fin.last (1 + 2)) by rw [witnessNet_width_val]; decide⟩
      (1 / 4) := by
  let Xout : (ℓ : Fin 2) → Set (Fin (witnessNet.width ℓ.succ.castSucc) → ℝ) :=
    fun ℓ ↦ phaseOneOuter witnessNet 4 1 witnessInput (1 / 4) ℓ.succ
  have hXout :
      ∀ ℓ : Fin 2, witnessNet.reachableLayer 4 1 witnessInput (1 / 4) ℓ.succ ⊆ Xout ℓ :=
    fun ℓ ↦
      reachableLayer_subset_phaseOneOuter witnessNet (by norm_num) 1 witnessInput (1 / 4) ℓ.succ
  refine verifyBnn_early_true_of_upper_bound witnessNet (by norm_num) 1
    witnessInput_mem_quantizedBox ⟨algWc1, by decide⟩ (by norm_num) hXout (zUBVal := 0) ?_ le_rfl
  rintro r ⟨x, y, z, v, hfeas, rfl⟩
  obtain ⟨horig, t, hne_t, hobj⟩ := singleIp_to_origIp witnessNet (by norm_num) 1 witnessInput
    algWc0 (1 / 4) hfeas.1
  let x₀ : Fin (witnessNet.width 0) → ℝ := x 0
  have hx_eval : x₀ ∈ witnessNet.perturbedInputs 4 1 witnessInput (1 / 4) ∧
      x = witnessNet.evalLayer x₀ :=
    (isOrigIpFeasible_iff_evalLayer witnessNet 4 1 witnessInput (1 / 4) x).mp horig
  change singleIpObj witnessNet algWc0 z v ≤ 0
  rw [hobj, origIpObj_def, hx_eval.2, ← BinarizedNetwork.eval_apply, ← BinarizedNetwork.eval_apply]
  exact sub_nonpos.mpr (witnessNet_isEpsVerified_quarter x₀ hx_eval.1 t hne_t)

/-- End-to-end `verifyBnnPhaseTwo` soundness witness on `witnessNet` at `ε = 1 / 4` starting from
`Xin = {witnessInput}` at layer 0: preserves `StepSoundOuter`, contains every reachable layer
`X^ℓ ⊆ X_out^ℓ`, and maintains `X_in^ℓ ⊆ X_out^ℓ`. -/
theorem witnessNet_verifyBnnPhaseTwo_quarter :
    let Xin : InApprox witnessNet := fun m ↦ Fin.cases {witnessInput} (fun _ ↦ ∅) m
    let res := verifyBnnPhaseTwo witnessNet (q := 4) (by norm_num) 1 witnessInput (1 / 4) 5 Xin
    let Xout := phaseTwoOuter witnessNet 4 1 witnessInput (1 / 4) res.2.1 res.2.2
    StepSoundOuter witnessNet Xout ∧
      (∀ m : Fin (1 + 2), witnessNet.reachableLayer 4 1 witnessInput (1 / 4) m ⊆ Xout m) ∧
      (∀ m : Fin (1 + 2), (res.1 m : Set _) ⊆ Xout m) := by
  refine verifyBnnPhaseTwo_sound witnessNet (q := 4) (by norm_num) 1 witnessInput (1 / 4) 5 ?_
  intro m
  cases m using Fin.cases with
  | zero =>
    intro x hx
    simp only [Fin.cases_zero, Finset.coe_singleton, Set.mem_singleton_iff] at hx
    subst hx
    rw [phaseOneOuter_zero]
    exact witnessNet.mem_perturbedInputs_self 1 witnessInput_mem_quantizedBox (by norm_num)
  | succ k =>
    simp

/-- Exact output-margin upper bound $\bar{z}_{\mathrm{UB}} = 3$ on `witnessNet` for class `0`. -/
theorem witnessNet_zUB_eq :
    witnessNet.zUB
      ⟨0, show 0 < witnessNet.width (Fin.last (2 + 1)) by rw [witnessNet_width_val]; decide⟩ =
      3 := by
  change witnessNet.zUB algWc0 = 3
  rw [witnessNet.zUB_eq_sSup_abs_sum algWc0]
  let f : Fin (witnessNet.width (Fin.last (2 + 1))) → ℝ := fun t ↦
    (∑ i, |((witnessNet.weight (Fin.last 2) t i : ℤ) : ℝ) -
      ((witnessNet.weight (Fin.last 2) algWc0 i : ℤ) : ℝ)|) +
      ((witnessNet.bias (Fin.last 2) t : ℝ) - (witnessNet.bias (Fin.last 2) algWc0 : ℝ))
  have hf_sum : ∀ t, f t =
      (|((witnessNet.weight (Fin.last 2) t ⟨0, by decide⟩ : ℤ) : ℝ) -
        ((witnessNet.weight (Fin.last 2) algWc0 ⟨0, by decide⟩ : ℤ) : ℝ)| +
       |((witnessNet.weight (Fin.last 2) t ⟨1, by decide⟩ : ℤ) : ℝ) -
        ((witnessNet.weight (Fin.last 2) algWc0 ⟨1, by decide⟩ : ℤ) : ℝ)|) +
      ((witnessNet.bias (Fin.last 2) t : ℝ) - (witnessNet.bias (Fin.last 2) algWc0 : ℝ)) := by
    intro t
    dsimp only [f]
    congr 1
    let e : Fin (witnessNet.width (Fin.last 2).castSucc) ≃ Fin 2 :=
      finCongr (by rw [witnessNet_width_val]; rfl)
    rw [← Equiv.sum_comp e.symm _, Fin.sum_univ_two]
    rfl
  have hf0 : f algWc0 = 0 := by
    rw [hf_sum]
    dsimp only [algWc0]
    rw [witnessNet_weight_last_00, witnessNet_weight_last_01, witnessNet_bias_last_0]
    norm_num
  have hf1 : f algWc1 = 3 := by
    rw [hf_sum]
    dsimp only [algWc0, algWc1]
    rw [witnessNet_weight_last_10, witnessNet_weight_last_00, witnessNet_weight_last_11,
      witnessNet_weight_last_01, witnessNet_bias_last_1, witnessNet_bias_last_0]
    norm_num
  have hf2 : f algWc2 = -1 := by
    rw [hf_sum]
    dsimp only [algWc0, algWc2]
    rw [witnessNet_weight_last_20, witnessNet_weight_last_00, witnessNet_weight_last_21,
      witnessNet_weight_last_01, witnessNet_bias_last_2, witnessNet_bias_last_0]
    norm_num
  refine le_antisymm ?_ ?_
  · refine csSup_le ⟨f algWc0, algWc0, rfl⟩ ?_
    rintro _ ⟨t, rfl⟩
    fin_cases t
    · change f algWc0 ≤ 3; linarith
    · change f algWc1 ≤ 3; linarith
    · change f algWc2 ≤ 3; linarith
  · rw [← hf1]
    exact le_csSup (Set.finite_range f).bddAbove ⟨algWc1, rfl⟩

/-- Concrete `pertSelRun` bracket on `witnessNet` starting from `ε_init = 1 / 4` with verification
outcomes `[-5, 3]` (verified at `1 / 4`, unverified at `1 / 2`): returns midpoint `3 / 8` and
bracket `[1 / 4, 1 / 2]`. -/
theorem witnessNet_pertSelRun_example :
    pertSelRun (1 / 4) [-5, 3] = (3 / 8, 1 / 4, some (1 / 2)) := by
  simp only [pertSelRun, List.foldl_cons, List.foldl_nil, pertSelStep]
  norm_num

end Witness

end Papers.arxiv_2510_01525
