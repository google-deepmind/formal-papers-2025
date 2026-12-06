module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Filippo Zanetti, Jacek Gondzio, "A
   factorisation-based regularised interior point method using the augmented system",
   arXiv:2508.04370 (v1), https://arxiv.org/abs/2508.04370. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2508_04370.Formulation
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# User LP Slack Conversion and Inequality Multiplier Sign Recovery

This module formalizes under standard Lean axioms the conversion of user-facing mixed
equality/inequality linear programs into active-bound internal boxed linear programs and the
unconditional sign-preserving recovery of inequality slacks and Lagrange multipliers in the HiPO
interior-point solver:

1. **User LP primal feasibility and slack augmentation**: user-facing mixed equality (`Aeq *ᵥ x =
   beq`), `≤`-inequality (`(Ale *ᵥ x) i ≤ ble i`), and `≥`-inequality (`bge i ≤ (Age *ᵥ x) i`)
   feasibility (`IsUserPrimalFeasible`), explicit block-augmented constraint matrix
   (`slackAugmentedMatrix`), right-hand side (`slackAugmentedRhs`), zero-extended cost
   (`slackAugmentedCost`), and extended bounds (`slackLowerExt`, `slackUpperExt`) preserving
   extended `±∞` structural bounds (`WithBot ℝ`, `WithTop ℝ`) and placing nonnegative bounds
   $[0, +\infty)$ on `≤`-slacks and nonpositive bounds $(-\infty, 0]$ on `≥`-slacks.
2. **Active-bound equivalence and objective preservation**: proof that every structural and slack
   variable possesses at least one active bound whenever the user LP has no free variables
   (`hasNoFreeVars_slackActiveSets`), exact equivalence between `IsUserPrimalFeasible` and
   `IsActivePrimalFeasible` under canonical slack augmentation
   (`isActivePrimalFeasible_userToSlack_iff`,
   `isUserPrimalFeasible_iff_exists_activePrimalFeasible`), and exact preservation of the primal
   objective (`primalObj_slackAugmentedCost`).
3. **Inequality slack and Lagrange multiplier sign recovery**: unconditional sign guarantees for
   recovered slacks and multipliers from interior bound variables `(xl', xu', zl', zu')`
   (`leSlack_interior_signs`, `geSlack_interior_signs`), exact residual recovery equations
   explaining discrepancies with raw `(x', y)` entries (`leSlack_primal_recovery_eq`,
   `leSlack_dual_recovery_eq`, `geSlack_primal_recovery_eq`, `geSlack_dual_recovery_eq`), and
   explicit inexact interior iterates on a non-degenerate mixed LP exhibiting sign violations on
   raw `(x', y)` alongside valid sign-preserving slack recovery
   (`exists_leSlack_sign_violation_with_valid_recovery`,
   `exists_geSlack_sign_violation_with_valid_recovery`,
   `exists_proper_activeSet_userToSlack_witness`).

## Main declarations

- `Papers.arxiv_2508_04370.IsUserPrimalFeasible`,
  `Papers.arxiv_2508_04370.slackAugmentedMatrix`,
  `Papers.arxiv_2508_04370.slackAugmentedRhs`,
  `Papers.arxiv_2508_04370.slackAugmentedCost`,
  `Papers.arxiv_2508_04370.slackLowerExt`,
  `Papers.arxiv_2508_04370.slackUpperExt`,
  `Papers.arxiv_2508_04370.hasNoFreeVars_slackActiveSets`,
  `Papers.arxiv_2508_04370.isActivePrimalFeasible_userToSlack_iff`,
  `Papers.arxiv_2508_04370.isUserPrimalFeasible_iff_exists_activePrimalFeasible`.
- `Papers.arxiv_2508_04370.leSlack_interior_signs`,
  `Papers.arxiv_2508_04370.leSlack_primal_recovery_eq`,
  `Papers.arxiv_2508_04370.leSlack_dual_recovery_eq`,
  `Papers.arxiv_2508_04370.geSlack_interior_signs`,
  `Papers.arxiv_2508_04370.geSlack_primal_recovery_eq`,
  `Papers.arxiv_2508_04370.geSlack_dual_recovery_eq`,
  `Papers.arxiv_2508_04370.exists_leSlack_sign_violation_with_valid_recovery`,
  `Papers.arxiv_2508_04370.exists_geSlack_sign_violation_with_valid_recovery`,
  `Papers.arxiv_2508_04370.exists_proper_activeSet_userToSlack_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.04370v1`):
- Section 2 (`main.tex:114–147`, Eq. (3)): user-input linear program with
  equality, `≤`-inequality, and `≥`-inequality constraints, extended bounds `l : n → WithBot ℝ` and
  `u : n → WithTop ℝ`, slack-variable reformulation with $0 \le s^{\le} < +\infty$ and
  $-\infty < s^{\ge} \le 0$, and equivalence with the active-bound internal formulation.
- Subsection 2.1 (`main.tex:161–164`): recovery of inequality slack variables and
  Lagrange multipliers with guaranteed signs from $(x^l, x^u, z^l, z^u)$ rather than $(x, y)$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_04370

open scoped Matrix

/-! ### User LP slack conversion and sign recovery -/

section UserLP

/-- Primal feasibility for a user-input LP with equality rows `Aeq`, `≤`-inequality rows `Ale`,
`≥`-inequality rows `Age`, right-hand sides `beq`, `ble`, `bge`, and extended variable bounds
`l : n → WithBot ℝ` (`-∞` allowed via `⊥`) and `u : n → WithTop ℝ` (`+∞` allowed via `⊤`). -/
@[nolint defsWithUnderscore]
def IsUserPrimalFeasible {meq mle mge n : Type*} [Fintype n]
    (Aeq : Matrix meq n ℝ) (Ale : Matrix mle n ℝ) (Age : Matrix mge n ℝ)
    (beq : meq → ℝ) (ble : mle → ℝ) (bge : mge → ℝ)
    (l : n → WithBot ℝ) (u : n → WithTop ℝ) (x : n → ℝ) : Prop :=
  Aeq *ᵥ x = beq ∧
    (∀ i, (Ale *ᵥ x) i ≤ ble i) ∧
    (∀ i, bge i ≤ (Age *ᵥ x) i) ∧
    (∀ j, l j ≤ (x j : WithBot ℝ)) ∧
    (∀ j, (x j : WithTop ℝ) ≤ u j)

lemma isUserPrimalFeasible_def {meq mle mge n : Type*} [Fintype n]
    (Aeq : Matrix meq n ℝ) (Ale : Matrix mle n ℝ) (Age : Matrix mge n ℝ)
    (beq : meq → ℝ) (ble : mle → ℝ) (bge : mge → ℝ)
    (l : n → WithBot ℝ) (u : n → WithTop ℝ) (x : n → ℝ) :
    IsUserPrimalFeasible Aeq Ale Age beq ble bge l u x =
      (Aeq *ᵥ x = beq ∧
        (∀ i, (Ale *ᵥ x) i ≤ ble i) ∧
        (∀ i, bge i ≤ (Age *ᵥ x) i) ∧
        (∀ j, l j ≤ (x j : WithBot ℝ)) ∧
        (∀ j, (x j : WithTop ℝ) ≤ u j)) := by rfl

@[grind =]
lemma isUserPrimalFeasible_iff {meq mle mge n : Type*} [Fintype n]
    {Aeq : Matrix meq n ℝ} {Ale : Matrix mle n ℝ} {Age : Matrix mge n ℝ}
    {beq : meq → ℝ} {ble : mle → ℝ} {bge : mge → ℝ}
    {l : n → WithBot ℝ} {u : n → WithTop ℝ} {x : n → ℝ} :
    IsUserPrimalFeasible Aeq Ale Age beq ble bge l u x ↔
      Aeq *ᵥ x = beq ∧
        (∀ i, (Ale *ᵥ x) i ≤ ble i) ∧
        (∀ i, bge i ≤ (Age *ᵥ x) i) ∧
        (∀ j, l j ≤ (x j : WithBot ℝ)) ∧
        (∀ j, (x j : WithTop ℝ) ≤ u j) := .rfl

/-- Explicit slack-augmented constraint matrix adding one slack column per inequality constraint:
$(A_{\mathrm{le}} x)_i + s^{\le}_i = b_{\mathrm{le},i}$ with $0 \le s^{\le}_i < +\infty$ and
$(A_{\mathrm{ge}} x)_i + s^{\ge}_i = b_{\mathrm{ge},i}$ with $-\infty < s^{\ge}_i \le 0$. -/
@[nolint defsWithUnderscore]
def slackAugmentedMatrix {meq mle mge n : Type*} [DecidableEq mle] [DecidableEq mge]
    (Aeq : Matrix meq n ℝ) (Ale : Matrix mle n ℝ) (Age : Matrix mge n ℝ) :
    Matrix (meq ⊕ (mle ⊕ mge)) (n ⊕ (mle ⊕ mge)) ℝ :=
  Matrix.fromBlocks Aeq 0 (Matrix.of (Sum.elim Ale Age)) 1

lemma slackAugmentedMatrix_def {meq mle mge n : Type*} [DecidableEq mle] [DecidableEq mge]
    (Aeq : Matrix meq n ℝ) (Ale : Matrix mle n ℝ) (Age : Matrix mge n ℝ) :
    slackAugmentedMatrix Aeq Ale Age =
      Matrix.fromBlocks Aeq 0 (Matrix.of (Sum.elim Ale Age)) 1 := by rfl

/-- Slack-augmented right-hand side stacking `(beq, ble, bge)`. -/
@[nolint defsWithUnderscore]
def slackAugmentedRhs {meq mle mge : Type*}
    (beq : meq → ℝ) (ble : mle → ℝ) (bge : mge → ℝ) : meq ⊕ (mle ⊕ mge) → ℝ :=
  Sum.elim beq (Sum.elim ble bge)

lemma slackAugmentedRhs_def {meq mle mge : Type*}
    (beq : meq → ℝ) (ble : mle → ℝ) (bge : mge → ℝ) :
    slackAugmentedRhs beq ble bge = Sum.elim beq (Sum.elim ble bge) := by rfl

@[simp, grind =]
lemma slackAugmentedRhs_inl {meq mle mge : Type*}
    (beq : meq → ℝ) (ble : mle → ℝ) (bge : mge → ℝ) (i : meq) :
    slackAugmentedRhs beq ble bge (Sum.inl i) = beq i := by rfl

@[simp, grind =]
lemma slackAugmentedRhs_inr_inl {meq mle mge : Type*}
    (beq : meq → ℝ) (ble : mle → ℝ) (bge : mge → ℝ) (i : mle) :
    slackAugmentedRhs beq ble bge (Sum.inr (Sum.inl i)) = ble i := by rfl

@[simp, grind =]
lemma slackAugmentedRhs_inr_inr {meq mle mge : Type*}
    (beq : meq → ℝ) (ble : mle → ℝ) (bge : mge → ℝ) (i : mge) :
    slackAugmentedRhs beq ble bge (Sum.inr (Sum.inr i)) = bge i := by rfl

/-- Slack-augmented primal cost vector extending `c` by `0` on slack variables. -/
@[nolint defsWithUnderscore]
def slackAugmentedCost {mle mge n : Type*} (c : n → ℝ) : n ⊕ (mle ⊕ mge) → ℝ :=
  Sum.elim c 0

lemma slackAugmentedCost_def {mle mge n : Type*} (c : n → ℝ) :
    slackAugmentedCost (mle := mle) (mge := mge) c = Sum.elim c 0 := by rfl

@[simp, grind =]
lemma slackAugmentedCost_inl {mle mge n : Type*} (c : n → ℝ) (j : n) :
    slackAugmentedCost (mle := mle) (mge := mge) c (Sum.inl j) = c j := by rfl

@[simp, grind =]
lemma slackAugmentedCost_inr {mle mge n : Type*} (c : n → ℝ) (s : mle ⊕ mge) :
    slackAugmentedCost (mle := mle) (mge := mge) c (Sum.inr s) = 0 := by rfl

/-- Extended lower bounds for the slack-augmented LP: `l j : WithBot ℝ` on structural variables,
`0` on `≤`-slacks, and `⊥` (`-∞`) on `≥`-slacks. -/
@[nolint defsWithUnderscore]
def slackLowerExt {mle mge n : Type*} (l : n → WithBot ℝ) : n ⊕ (mle ⊕ mge) → WithBot ℝ :=
  Sum.elim l (Sum.elim (fun _ ↦ (0 : ℝ)) (fun _ ↦ ⊥))

/-- Extended upper bounds for the slack-augmented LP: `u j : WithTop ℝ` on structural variables,
`⊤` (`+∞`) on `≤`-slacks, and `0` on `≥`-slacks. -/
@[nolint defsWithUnderscore]
def slackUpperExt {mle mge n : Type*} (u : n → WithTop ℝ) : n ⊕ (mle ⊕ mge) → WithTop ℝ :=
  Sum.elim u (Sum.elim (fun _ ↦ ⊤) (fun _ ↦ (0 : ℝ)))

/-- Finite lower-bound representative vector for the slack-augmented LP (`(l j).unbotD 0` on
structural variables, `0` on slacks; values outside `lowerActiveSet` are unused). -/
@[nolint defsWithUnderscore]
def slackAugmentedLower {mle mge n : Type*} (l : n → WithBot ℝ) : n ⊕ (mle ⊕ mge) → ℝ :=
  Sum.elim (fun j ↦ (l j).unbotD 0) 0

/-- Finite upper-bound representative vector for the slack-augmented LP (`(u j).untopD 0` on
structural variables, `0` on slacks; values outside `upperActiveSet` are unused). -/
@[nolint defsWithUnderscore]
def slackAugmentedUpper {mle mge n : Type*} (u : n → WithTop ℝ) : n ⊕ (mle ⊕ mge) → ℝ :=
  Sum.elim (fun j ↦ (u j).untopD 0) 0

@[simp, grind =]
lemma slackAugmentedLower_inl {mle mge n : Type*} (l : n → WithBot ℝ) (j : n) :
    slackAugmentedLower (mle := mle) (mge := mge) l (Sum.inl j) = (l j).unbotD 0 := by rfl

@[simp, grind =]
lemma slackAugmentedLower_inr {mle mge n : Type*} (l : n → WithBot ℝ) (s : mle ⊕ mge) :
    slackAugmentedLower (mle := mle) (mge := mge) l (Sum.inr s) = 0 := by rfl

@[simp, grind =]
lemma slackAugmentedUpper_inl {mle mge n : Type*} (u : n → WithTop ℝ) (j : n) :
    slackAugmentedUpper (mle := mle) (mge := mge) u (Sum.inl j) = (u j).untopD 0 := by rfl

@[simp, grind =]
lemma slackAugmentedUpper_inr {mle mge n : Type*} (u : n → WithTop ℝ) (s : mle ⊕ mge) :
    slackAugmentedUpper (mle := mle) (mge := mge) u (Sum.inr s) = 0 := by rfl

@[grind =]
lemma mem_lowerActiveSet_slackLowerExt_inl {mle mge n : Type*}
    [Fintype mle] [Fintype mge] [Fintype n] (l : n → WithBot ℝ) (j : n) :
    Sum.inl j ∈ lowerActiveSet (slackLowerExt (mle := mle) (mge := mge) l) ↔
      j ∈ lowerActiveSet l := by
  simp [slackLowerExt]

lemma mem_lowerActiveSet_slackLowerExt_inr_inl {mle mge n : Type*}
    [Fintype mle] [Fintype mge] [Fintype n] (l : n → WithBot ℝ) (i : mle) :
    Sum.inr (Sum.inl i) ∈ lowerActiveSet (slackLowerExt (mle := mle) (mge := mge) l) := by
  simp [slackLowerExt]

lemma notMem_lowerActiveSet_slackLowerExt_inr_inr {mle mge n : Type*}
    [Fintype mle] [Fintype mge] [Fintype n] (l : n → WithBot ℝ) (i : mge) :
    Sum.inr (Sum.inr i) ∉ lowerActiveSet (slackLowerExt (mle := mle) (mge := mge) l) := by
  simp [slackLowerExt]

@[grind =]
lemma mem_upperActiveSet_slackUpperExt_inl {mle mge n : Type*}
    [Fintype mle] [Fintype mge] [Fintype n] (u : n → WithTop ℝ) (j : n) :
    Sum.inl j ∈ upperActiveSet (slackUpperExt (mle := mle) (mge := mge) u) ↔
      j ∈ upperActiveSet u := by
  simp [slackUpperExt]

lemma notMem_upperActiveSet_slackUpperExt_inr_inl {mle mge n : Type*}
    [Fintype mle] [Fintype mge] [Fintype n] (u : n → WithTop ℝ) (i : mle) :
    Sum.inr (Sum.inl i) ∉ upperActiveSet (slackUpperExt (mle := mle) (mge := mge) u) := by
  simp [slackUpperExt]

lemma mem_upperActiveSet_slackUpperExt_inr_inr {mle mge n : Type*}
    [Fintype mle] [Fintype mge] [Fintype n] (u : n → WithTop ℝ) (i : mge) :
    Sum.inr (Sum.inr i) ∈ upperActiveSet (slackUpperExt (mle := mle) (mge := mge) u) := by
  simp [slackUpperExt]

/-- Every structural and slack variable of the converted user LP has at least one active bound
whenever the structural variables satisfy `HasNoFreeVars`. -/
theorem hasNoFreeVars_slackActiveSets {mle mge n : Type*}
    [Fintype mle] [DecidableEq mle] [Fintype mge] [DecidableEq mge] [Fintype n] [DecidableEq n]
    {l : n → WithBot ℝ} {u : n → WithTop ℝ}
    (h : HasNoFreeVars (lowerActiveSet l) (upperActiveSet u)) :
    HasNoFreeVars (lowerActiveSet (slackLowerExt (mle := mle) (mge := mge) l))
      (upperActiveSet (slackUpperExt (mle := mle) (mge := mge) u)) := by
  rw [hasNoFreeVars_iff] at h ⊢
  rintro (j | (i | i))
  · rcases h j with hj | hj
    · exact Or.inl ((mem_lowerActiveSet_slackLowerExt_inl l j).mpr hj)
    · exact Or.inr ((mem_upperActiveSet_slackUpperExt_inl u j).mpr hj)
  · exact Or.inl (mem_lowerActiveSet_slackLowerExt_inr_inl l i)
  · exact Or.inr (mem_upperActiveSet_slackUpperExt_inr_inr u i)

/-- Specialization of `hasNoFreeVars_slackActiveSets` when every structural bound is finite. -/
theorem hasNoFreeVars_slackActiveSets_coe {mle mge n : Type*}
    [Fintype mle] [DecidableEq mle] [Fintype mge] [DecidableEq mge] [Fintype n] [DecidableEq n]
    (l u : n → ℝ) :
    HasNoFreeVars
        (lowerActiveSet (slackLowerExt (mle := mle) (mge := mge) (fun j ↦ (l j : WithBot ℝ))))
        (upperActiveSet (slackUpperExt (mle := mle) (mge := mge) (fun j ↦ (u j : WithTop ℝ)))) :=
  hasNoFreeVars_slackActiveSets (by simp [hasNoFreeVars_iff])

/-- Primal objective on any slack-augmented vector equals the user primal objective on structural
variables. -/
@[simp, grind =]
theorem primalObj_slackAugmentedCost {mle mge n : Type*}
    [Fintype mle] [Fintype mge] [Fintype n]
    (c : n → ℝ) (xAug : n ⊕ (mle ⊕ mge) → ℝ) :
    primalObj (slackAugmentedCost (mle := mle) (mge := mge) c) xAug =
      primalObj c (fun j ↦ xAug (Sum.inl j)) := by
  simp [primalObj_def, slackAugmentedCost, dotProduct]

/-- Canonical slack-augmented primal vector built from a user primal vector `x`. -/
@[nolint defsWithUnderscore]
def userToSlackPrimal {mle mge n : Type*} [Fintype n]
    (Ale : Matrix mle n ℝ) (Age : Matrix mge n ℝ)
    (ble : mle → ℝ) (bge : mge → ℝ) (x : n → ℝ) : n ⊕ (mle ⊕ mge) → ℝ :=
  Sum.elim x (Sum.elim (ble - Ale *ᵥ x) (bge - Age *ᵥ x))

/-- Canonical lower-slack vector `xl` built from a user primal vector `x`. -/
@[nolint defsWithUnderscore]
def userToSlackXl {mle mge n : Type*} [Fintype n]
    (Ale : Matrix mle n ℝ) (l : n → WithBot ℝ) (ble : mle → ℝ) (x : n → ℝ) :
    n ⊕ (mle ⊕ mge) → ℝ :=
  Sum.elim (fun j ↦ x j - (l j).unbotD 0) (Sum.elim (ble - Ale *ᵥ x) 0)

/-- Canonical upper-slack vector `xu` built from a user primal vector `x`. -/
@[nolint defsWithUnderscore]
def userToSlackXu {mle mge n : Type*} [Fintype n]
    (Age : Matrix mge n ℝ) (u : n → WithTop ℝ) (bge : mge → ℝ) (x : n → ℝ) :
    n ⊕ (mle ⊕ mge) → ℝ :=
  Sum.elim (fun j ↦ (u j).untopD 0 - x j) (Sum.elim 0 (Age *ᵥ x - bge))

/-- Matrix–vector action of `slackAugmentedMatrix` on `Sum.elim x (Sum.elim sle sge)`. -/
lemma slackAugmentedMatrix_mulVec {meq mle mge n : Type*}
    [Fintype mle] [DecidableEq mle] [Fintype mge] [DecidableEq mge] [Fintype n]
    (Aeq : Matrix meq n ℝ) (Ale : Matrix mle n ℝ) (Age : Matrix mge n ℝ)
    (x : n → ℝ) (sle : mle → ℝ) (sge : mge → ℝ) :
    slackAugmentedMatrix Aeq Ale Age *ᵥ Sum.elim x (Sum.elim sle sge) =
      Sum.elim (Aeq *ᵥ x) (Sum.elim (Ale *ᵥ x + sle) (Age *ᵥ x + sge)) := by
  rw [slackAugmentedMatrix, Matrix.fromBlocks_mulVec]
  ext (i | (i | i))
  · simp
  · simp [Matrix.mulVec, dotProduct]; rfl
  · simp [Matrix.mulVec, dotProduct]; rfl

/-- Exact equivalence between user LP primal feasibility (with extended `±∞` variable bounds) and
active-bound internal primal feasibility under canonical slack augmentation. -/
theorem isActivePrimalFeasible_userToSlack_iff {meq mle mge n : Type*}
    [Fintype mle] [DecidableEq mle] [Fintype mge] [DecidableEq mge] [Fintype n]
    (Aeq : Matrix meq n ℝ) (Ale : Matrix mle n ℝ) (Age : Matrix mge n ℝ)
    (beq : meq → ℝ) (ble : mle → ℝ) (bge : mge → ℝ)
    (l : n → WithBot ℝ) (u : n → WithTop ℝ) (x : n → ℝ) :
    IsActivePrimalFeasible
        (lowerActiveSet (slackLowerExt (mle := mle) (mge := mge) l))
        (upperActiveSet (slackUpperExt (mle := mle) (mge := mge) u))
        (slackAugmentedMatrix Aeq Ale Age)
        (slackAugmentedRhs beq ble bge)
        (slackAugmentedLower l) (slackAugmentedUpper u)
        (userToSlackPrimal Ale Age ble bge x)
        (userToSlackXl Ale l ble x)
        (userToSlackXu Age u bge x) ↔
      IsUserPrimalFeasible Aeq Ale Age beq ble bge l u x := by
  constructor
  · intro h
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i
      have hi := congr_fun h.mulVec_eq (Sum.inl i)
      simpa [userToSlackPrimal, slackAugmentedMatrix_mulVec] using hi
    · intro i
      have hi := h.xl_nonneg (mem_lowerActiveSet_slackLowerExt_inr_inl l i)
      simp only [userToSlackXl, Sum.elim_inr, Sum.elim_inl, Pi.sub_apply] at hi
      linarith
    · intro i
      have hi := h.xu_nonneg (mem_upperActiveSet_slackUpperExt_inr_inr u i)
      simp only [userToSlackXu, Sum.elim_inr, Pi.sub_apply] at hi
      linarith
    · intro j
      induction hj : l j using WithBot.recBotCoe with
      | bot => exact bot_le
      | coe r =>
        have hmem : Sum.inl j ∈ lowerActiveSet (slackLowerExt (mle := mle) (mge := mge) l) := by
          simp [slackLowerExt, hj]
        have hle := h.lower_le hmem
        simpa [userToSlackPrimal, slackAugmentedLower_inl, hj] using hle
    · intro j
      induction hj : u j using WithTop.recTopCoe with
      | top => exact le_top
      | coe r =>
        have hmem : Sum.inl j ∈ upperActiveSet (slackUpperExt (mle := mle) (mge := mge) u) := by
          simp [slackUpperExt, hj]
        have hle := h.le_upper hmem
        simpa [userToSlackPrimal, slackAugmentedUpper_inl, hj] using hle
  · rintro ⟨heq, hle, hge, hl, hu⟩
    rw [isActivePrimalFeasible_iff]
    refine ⟨?_, ?_, ?_⟩
    · rw [userToSlackPrimal, slackAugmentedMatrix_mulVec, heq]
      ext (i | (i | i)) <;> simp [slackAugmentedRhs]
    · rintro (j | (i | i)) hj
      · have hj' : l j ≠ ⊥ := by simpa [slackLowerExt] using hj
        obtain ⟨r, hr⟩ := WithBot.ne_bot_iff_exists.mp hj'
        have hrle : r ≤ x j := by
          have hlj := hl j
          rwa [← hr, WithBot.coe_le_coe] at hlj
        refine ⟨by simp [userToSlackPrimal, userToSlackXl], ?_⟩
        simp only [userToSlackXl, Sum.elim_inl, ← hr, WithBot.unbotD_coe]
        linarith
      · refine ⟨by simp [userToSlackPrimal, userToSlackXl], ?_⟩
        simp only [userToSlackXl, Sum.elim_inr, Sum.elim_inl, Pi.sub_apply]
        linarith [hle i]
      · exact False.elim (notMem_lowerActiveSet_slackLowerExt_inr_inr l i hj)
    · rintro (j | (i | i)) hj
      · have hj' : u j ≠ ⊤ := by simpa [slackUpperExt] using hj
        obtain ⟨r, hr⟩ := WithTop.ne_top_iff_exists.mp hj'
        have hler : x j ≤ r := by
          have huj := hu j
          rwa [← hr, WithTop.coe_le_coe] at huj
        refine ⟨by simp [userToSlackPrimal, userToSlackXu], ?_⟩
        simp only [userToSlackXu, Sum.elim_inl, ← hr, WithTop.untopD_coe]
        linarith
      · exact False.elim (notMem_upperActiveSet_slackUpperExt_inr_inl u i hj)
      · refine ⟨by simp [userToSlackPrimal, userToSlackXu], ?_⟩
        simp only [userToSlackXu, Sum.elim_inr, Pi.sub_apply]
        linarith [hge i]

/-- Existential slack equivalence between `IsUserPrimalFeasible` and active-bound internal primal
feasibility on `n ⊕ (mle ⊕ mge)`, preserving the primal objective value `primalObj c x`. -/
theorem isUserPrimalFeasible_iff_exists_activePrimalFeasible {meq mle mge n : Type*}
    [Fintype mle] [DecidableEq mle] [Fintype mge] [DecidableEq mge] [Fintype n]
    (Aeq : Matrix meq n ℝ) (Ale : Matrix mle n ℝ) (Age : Matrix mge n ℝ)
    (beq : meq → ℝ) (ble : mle → ℝ) (bge : mge → ℝ) (c : n → ℝ)
    (l : n → WithBot ℝ) (u : n → WithTop ℝ) (x : n → ℝ) :
    IsUserPrimalFeasible Aeq Ale Age beq ble bge l u x ↔
      ∃ (s : mle ⊕ mge → ℝ) (xlAug xuAug : n ⊕ (mle ⊕ mge) → ℝ),
        IsActivePrimalFeasible
          (lowerActiveSet (slackLowerExt (mle := mle) (mge := mge) l))
          (upperActiveSet (slackUpperExt (mle := mle) (mge := mge) u))
          (slackAugmentedMatrix Aeq Ale Age)
          (slackAugmentedRhs beq ble bge)
          (slackAugmentedLower l) (slackAugmentedUpper u)
          (Sum.elim x s) xlAug xuAug ∧
        primalObj (slackAugmentedCost (mle := mle) (mge := mge) c) (Sum.elim x s) =
          primalObj c x := by
  constructor
  · intro hx
    refine ⟨Sum.elim (ble - Ale *ᵥ x) (bge - Age *ᵥ x),
      userToSlackXl Ale l ble x, userToSlackXu Age u bge x, ?_, ?_⟩
    · exact (isActivePrimalFeasible_userToSlack_iff Aeq Ale Age beq ble bge l u x).mpr hx
    · simp
  · rintro ⟨s, xlAug, xuAug, hAct, _⟩
    have hmul : slackAugmentedMatrix Aeq Ale Age *ᵥ
        Sum.elim x (Sum.elim (s ∘ Sum.inl) (s ∘ Sum.inr)) = slackAugmentedRhs beq ble bge := by
      have hs : Sum.elim (s ∘ Sum.inl) (s ∘ Sum.inr) = s := by
        ext (i | i) <;> rfl
      simpa [hs] using hAct.mulVec_eq
    rw [slackAugmentedMatrix_mulVec] at hmul
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · ext i
      simpa [slackAugmentedRhs] using congr_fun hmul (Sum.inl i)
    · intro i
      have hrow : (Ale *ᵥ x) i + s (Sum.inl i) = ble i := by
        simpa [slackAugmentedRhs] using congr_fun hmul (Sum.inr (Sum.inl i))
      have hsl : 0 ≤ s (Sum.inl i) := by
        simpa using hAct.lower_le (mem_lowerActiveSet_slackLowerExt_inr_inl l i)
      linarith
    · intro i
      have hrow : (Age *ᵥ x) i + s (Sum.inr i) = bge i := by
        simpa [slackAugmentedRhs] using congr_fun hmul (Sum.inr (Sum.inr i))
      have hsu : s (Sum.inr i) ≤ 0 := by
        simpa using hAct.le_upper (mem_upperActiveSet_slackUpperExt_inr_inr u i)
      linarith
    · intro j
      induction hj : l j using WithBot.recBotCoe with
      | bot => exact bot_le
      | coe r =>
        have hmem : Sum.inl j ∈ lowerActiveSet (slackLowerExt (mle := mle) (mge := mge) l) := by
          simp [slackLowerExt, hj]
        simpa [slackAugmentedLower_inl, hj] using hAct.lower_le hmem
    · intro j
      induction hj : u j using WithTop.recTopCoe with
      | top => exact le_top
      | coe r =>
        have hmem : Sum.inl j ∈ upperActiveSet (slackUpperExt (mle := mle) (mge := mge) u) := by
          simp [slackUpperExt, hj]
        simpa [slackAugmentedUpper_inl, hj] using hAct.le_upper hmem

/-- Transpose matrix–vector entry on a `≤`-slack column $\iota = \mathrm{inr}(\mathrm{inl}\, i)$
equals the dual variable $y_{\mathrm{inr}(\mathrm{inl}\, i)}$. -/
@[simp, grind =]
theorem mulVec_transpose_slackAugmentedMatrix_inr_inl {meq mle mge n : Type*}
    [Fintype meq] [Fintype mle] [DecidableEq mle] [Fintype mge] [DecidableEq mge]
    (Aeq : Matrix meq n ℝ) (Ale : Matrix mle n ℝ) (Age : Matrix mge n ℝ)
    (y : meq ⊕ (mle ⊕ mge) → ℝ) (i : mle) :
    ((slackAugmentedMatrix Aeq Ale Age)ᵀ *ᵥ y) (Sum.inr (Sum.inl i)) =
      y (Sum.inr (Sum.inl i)) := by
  simp [slackAugmentedMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]

/-- Transpose matrix–vector entry on a `≥`-slack column $\iota = \mathrm{inr}(\mathrm{inr}\, i)$
equals the dual variable $y_{\mathrm{inr}(\mathrm{inr}\, i)}$. -/
@[simp, grind =]
theorem mulVec_transpose_slackAugmentedMatrix_inr_inr {meq mle mge n : Type*}
    [Fintype meq] [Fintype mle] [DecidableEq mle] [Fintype mge] [DecidableEq mge]
    (Aeq : Matrix meq n ℝ) (Ale : Matrix mle n ℝ) (Age : Matrix mge n ℝ)
    (y : meq ⊕ (mle ⊕ mge) → ℝ) (i : mge) :
    ((slackAugmentedMatrix Aeq Ale Age)ᵀ *ᵥ y) (Sum.inr (Sum.inr i)) =
      y (Sum.inr (Sum.inr i)) := by
  simp [slackAugmentedMatrix, Matrix.fromBlocks_transpose, Matrix.fromBlocks_mulVec]

/-- For any interior iterate (`0 < xl' ι`, `0 < zl' ι`) at a `≤`-slack column
`ι = Sum.inr (Sum.inl i)`, the recovered slack `xl' ι` is strictly positive and the recovered
Lagrange multiplier `-zl' ι` is strictly negative unconditionally, regardless of feasibility
residuals. -/
theorem leSlack_interior_signs {mle mge n : Type*}
    (xl' zl' : n ⊕ (mle ⊕ mge) → ℝ) (i : mle)
    (hxl : 0 < xl' (Sum.inr (Sum.inl i))) (hzl : 0 < zl' (Sum.inr (Sum.inl i))) :
    0 < xl' (Sum.inr (Sum.inl i)) ∧ -zl' (Sum.inr (Sum.inl i)) < 0 :=
  ⟨hxl, neg_lt_zero.mpr hzl⟩

/-- Exact primal residual identity for a `≤`-slack column `ι = Sum.inr (Sum.inl i)`:
`x' ι = xl' ι - r2 ι` where `r2 = l' - x' + xl'`. -/
theorem leSlack_primal_recovery_eq {mle mge n : Type*}
    (l : n → WithBot ℝ) (x' xl' : n ⊕ (mle ⊕ mge) → ℝ) (i : mle) :
    let ι : n ⊕ (mle ⊕ mge) := Sum.inr (Sum.inl i)
    let r2 := lowerBoundRes (slackAugmentedLower (mle := mle) (mge := mge) l) x' xl'
    x' ι = xl' ι - r2 ι := by
  dsimp only
  simp only [lowerBoundRes_apply, slackAugmentedLower_inr]
  ring

/-- Exact dual residual identity for a `≤`-slack column `ι = Sum.inr (Sum.inl i)` with
`zu' ι = 0`: `y (Sum.inr (Sum.inl i)) = -zl' ι - r4 ι` where `r4 = c' - A'ᵀ y - zl' + zu'`. -/
theorem leSlack_dual_recovery_eq {meq mle mge n : Type*}
    [Fintype meq] [Fintype mle] [DecidableEq mle] [Fintype mge] [DecidableEq mge]
    (Aeq : Matrix meq n ℝ) (Ale : Matrix mle n ℝ) (Age : Matrix mge n ℝ) (c : n → ℝ)
    (y : meq ⊕ (mle ⊕ mge) → ℝ) (zl' zu' : n ⊕ (mle ⊕ mge) → ℝ) (i : mle)
    (hzu : zu' (Sum.inr (Sum.inl i)) = 0) :
    let ι : n ⊕ (mle ⊕ mge) := Sum.inr (Sum.inl i)
    let r4 := dualRes (slackAugmentedMatrix Aeq Ale Age)
      (slackAugmentedCost (mle := mle) (mge := mge) c) y zl' zu'
    y (Sum.inr (Sum.inl i)) = -zl' ι - r4 ι := by
  dsimp only
  simp only [dualRes_apply, slackAugmentedCost_inr, mulVec_transpose_slackAugmentedMatrix_inr_inl,
    hzu]
  ring

/-- For any interior iterate (`0 < xu' ι`, `0 < zu' ι`) at a `≥`-slack column
`ι = Sum.inr (Sum.inr i)`, the recovered nonpositive slack `-xu' ι` is strictly negative and the
recovered Lagrange multiplier `zu' ι` is strictly positive unconditionally, regardless of
feasibility residuals. -/
theorem geSlack_interior_signs {mle mge n : Type*}
    (xu' zu' : n ⊕ (mle ⊕ mge) → ℝ) (i : mge)
    (hxu : 0 < xu' (Sum.inr (Sum.inr i))) (hzu : 0 < zu' (Sum.inr (Sum.inr i))) :
    -xu' (Sum.inr (Sum.inr i)) < 0 ∧ 0 < zu' (Sum.inr (Sum.inr i)) :=
  ⟨neg_lt_zero.mpr hxu, hzu⟩

/-- Exact primal residual identity for a `≥`-slack column `ι = Sum.inr (Sum.inr i)`:
`x' ι = -xu' ι - r3 ι` where `r3 = u' - x' - xu'`. -/
theorem geSlack_primal_recovery_eq {mle mge n : Type*}
    (u : n → WithTop ℝ) (x' xu' : n ⊕ (mle ⊕ mge) → ℝ) (i : mge) :
    let ι : n ⊕ (mle ⊕ mge) := Sum.inr (Sum.inr i)
    let r3 := upperBoundRes (slackAugmentedUpper (mle := mle) (mge := mge) u) x' xu'
    x' ι = -xu' ι - r3 ι := by
  dsimp only
  simp only [upperBoundRes_apply, slackAugmentedUpper_inr]
  ring

/-- Exact dual residual identity for a `≥`-slack column `ι = Sum.inr (Sum.inr i)` with
`zl' ι = 0`: `y (Sum.inr (Sum.inr i)) = zu' ι - r4 ι` where `r4 = c' - A'ᵀ y - zl' + zu'`. -/
theorem geSlack_dual_recovery_eq {meq mle mge n : Type*}
    [Fintype meq] [Fintype mle] [DecidableEq mle] [Fintype mge] [DecidableEq mge]
    (Aeq : Matrix meq n ℝ) (Ale : Matrix mle n ℝ) (Age : Matrix mge n ℝ) (c : n → ℝ)
    (y : meq ⊕ (mle ⊕ mge) → ℝ) (zl' zu' : n ⊕ (mle ⊕ mge) → ℝ) (i : mge)
    (hzl : zl' (Sum.inr (Sum.inr i)) = 0) :
    let ι : n ⊕ (mle ⊕ mge) := Sum.inr (Sum.inr i)
    let r4 := dualRes (slackAugmentedMatrix Aeq Ale Age)
      (slackAugmentedCost (mle := mle) (mge := mge) c) y zl' zu'
    y (Sum.inr (Sum.inr i)) = zu' ι - r4 ι := by
  dsimp only
  simp only [dualRes_apply, slackAugmentedCost_inr, mulVec_transpose_slackAugmentedMatrix_inr_inr,
    hzl]
  ring

private lemma mixedBenchmark_feasible_and_eqRes :
    let Aeq : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let Ale : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
    let Age : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then (1 : ℝ) else 0
    let l : Fin 2 → WithBot ℝ := ![(0 : ℝ), (0 : ℝ)]
    let u : Fin 2 → WithTop ℝ := ![(2 : ℝ), (2 : ℝ)]
    let x' : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) → ℝ :=
      Sum.elim ![76 / 100, 24 / 100] (Sum.elim ![-1 / 100] ![1 / 100])
    IsUserPrimalFeasible Aeq Ale Age ![1] ![3 / 4] ![1 / 4] l u ![1 / 2, 1 / 2] ∧
      primalEqRes (slackAugmentedMatrix Aeq Ale Age)
        (slackAugmentedRhs ![1] ![3 / 4] ![1 / 4]) x' = 0 := by
  dsimp only
  refine ⟨⟨?_, ?_, ?_, fun j ↦ ?_, fun j ↦ ?_⟩, ?_⟩
  · ext i; fin_cases i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  · intro i; fin_cases i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  · intro i; fin_cases i
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]; norm_num
  · fin_cases j <;> exact WithBot.coe_le_coe.mpr (by norm_num)
  · fin_cases j <;> exact WithTop.coe_le_coe.mpr (by norm_num)
  · ext (i | (i | i)) <;> fin_cases i <;>
    · rw [primalEqRes_apply, slackAugmentedMatrix_mulVec]
      simp only [slackAugmentedRhs, Sum.elim_inl, Sum.elim_inr, Pi.add_apply, Pi.zero_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero,
        Matrix.cons_val_one]; norm_num

/-- Non-vacuity witness for extended `±∞` structural variable bounds on a non-empty mixed LP
(`Fin 2` structural variables with one-sided bounds `l = ![0, ⊥]` and `u = ![⊤, 2]`): strictly
proper structural and slack-augmented active sets satisfy `HasNoFreeVars`, `IsUserPrimalFeasible`
holds at `x = ![1 / 2, 1 / 2]`, and canonical slack augmentation yields `IsActivePrimalFeasible`. -/
theorem exists_proper_activeSet_userToSlack_witness :
    let Aeq : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let Ale : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
    let Age : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then (1 : ℝ) else 0
    let beq : Fin 1 → ℝ := ![1]; let ble : Fin 1 → ℝ := ![3 / 4]; let bge : Fin 1 → ℝ := ![1 / 4]
    let l : Fin 2 → WithBot ℝ := ![(0 : ℝ), ⊥]
    let u : Fin 2 → WithTop ℝ := ![⊤, (2 : ℝ)]
    let x : Fin 2 → ℝ := ![1 / 2, 1 / 2]
    lowerActiveSet l ≠ Finset.univ ∧
      upperActiveSet u ≠ Finset.univ ∧
      HasNoFreeVars (lowerActiveSet l) (upperActiveSet u) ∧
      HasNoFreeVars (lowerActiveSet (slackLowerExt (mle := Fin 1) (mge := Fin 1) l))
        (upperActiveSet (slackUpperExt (mle := Fin 1) (mge := Fin 1) u)) ∧
      IsUserPrimalFeasible Aeq Ale Age beq ble bge l u x ∧
      IsActivePrimalFeasible
        (lowerActiveSet (slackLowerExt (mle := Fin 1) (mge := Fin 1) l))
        (upperActiveSet (slackUpperExt (mle := Fin 1) (mge := Fin 1) u))
        (slackAugmentedMatrix Aeq Ale Age)
        (slackAugmentedRhs beq ble bge)
        (slackAugmentedLower l) (slackAugmentedUpper u)
        (userToSlackPrimal Ale Age ble bge x)
        (userToSlackXl Ale l ble x)
        (userToSlackXu Age u bge x) := by
  dsimp only
  let l : Fin 2 → WithBot ℝ := ![(0 : ℝ), ⊥]
  let u : Fin 2 → WithTop ℝ := ![⊤, (2 : ℝ)]
  have hFree : HasNoFreeVars (lowerActiveSet l) (upperActiveSet u) := by
    rw [hasNoFreeVars_iff]
    intro j
    fin_cases j <;> simp [l, u]
  have hFeas : IsUserPrimalFeasible
      (Matrix.of fun (_ : Fin 1) (_ : Fin 2) ↦ (1 : ℝ))
      (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 0 then (1 : ℝ) else 0)
      (Matrix.of fun (_ : Fin 1) (j : Fin 2) ↦ if j = 1 then (1 : ℝ) else 0)
      ![1] ![3 / 4] ![1 / 4] l u ![1 / 2, 1 / 2] := by
    refine ⟨mixedBenchmark_feasible_and_eqRes.1.1, mixedBenchmark_feasible_and_eqRes.1.2.1,
      mixedBenchmark_feasible_and_eqRes.1.2.2.1, fun j ↦ ?_, fun j ↦ ?_⟩
    · fin_cases j
      · exact WithBot.coe_le_coe.mpr (by norm_num)
      · simp [l]
    · fin_cases j
      · simp [u]
      · exact WithTop.coe_le_coe.mpr (by norm_num)
  refine ⟨?_, ?_, hFree, hasNoFreeVars_slackActiveSets hFree, hFeas,
    (isActivePrimalFeasible_userToSlack_iff _ _ _ _ _ _ l u _).mpr hFeas⟩
  · intro h
    exact absurd (h ▸ Finset.mem_univ (1 : Fin 2)) (by simp)
  · intro h
    exact absurd (h ▸ Finset.mem_univ (0 : Fin 2)) (by simp)

/-- Concrete inexact interior iterate on a non-empty mixed equality/inequality LP (`Fin 2`
structural variables with equality, `≤`, and `≥` rows) where small nonzero residuals
(`|r2 ι| = 1 / 50`, `|r4 ι| = 1 / 50`, with exact primal equality `r1 = 0`) cause raw `≤`-slack
and multiplier entries to have the wrong signs (`x' ι < 0` and `0 < y_i`) while the
slack-recovered values `xl' ι > 0` and `-zl' ι < 0` preserve the user-expected signs. -/
theorem exists_leSlack_sign_violation_with_valid_recovery :
    let Aeq : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let Ale : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
    let Age : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then (1 : ℝ) else 0
    let beq : Fin 1 → ℝ := ![1]; let ble : Fin 1 → ℝ := ![3 / 4]; let bge : Fin 1 → ℝ := ![1 / 4]
    let c : Fin 2 → ℝ := ![-1, 0]
    let l : Fin 2 → WithBot ℝ := ![(0 : ℝ), (0 : ℝ)]
    let u : Fin 2 → WithTop ℝ := ![(2 : ℝ), (2 : ℝ)]
    let ι : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) := Sum.inr (Sum.inl 0)
    IsUserPrimalFeasible Aeq Ale Age beq ble bge l u ![1 / 2, 1 / 2] ∧
    ∃ (x' xl' zl' zu' : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) → ℝ) (y : Fin 1 ⊕ (Fin 1 ⊕ Fin 1) → ℝ),
      zu' ι = 0 ∧ 0 < xl' ι ∧ 0 < zl' ι ∧
      primalEqRes (slackAugmentedMatrix Aeq Ale Age) (slackAugmentedRhs beq ble bge) x' = 0 ∧
      |lowerBoundRes (slackAugmentedLower l) x' xl' ι| = 1 / 50 ∧
      |dualRes (slackAugmentedMatrix Aeq Ale Age) (slackAugmentedCost c) y zl' zu' ι| = 1 / 50 ∧
      x' ι < 0 ∧ 0 < y (Sum.inr (Sum.inl 0)) ∧ -zl' ι < 0 ∧
      x' ι = xl' ι - lowerBoundRes (slackAugmentedLower l) x' xl' ι ∧
      y (Sum.inr (Sum.inl 0)) =
        -zl' ι - dualRes (slackAugmentedMatrix Aeq Ale Age) (slackAugmentedCost c) y zl' zu' ι := by
  dsimp only
  let x' : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) → ℝ :=
    Sum.elim ![76 / 100, 24 / 100] (Sum.elim ![-1 / 100] ![1 / 100])
  let xl' : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) → ℝ := Sum.elim ![76 / 100, 24 / 100] (Sum.elim ![1 / 100] 0)
  let zl' : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) → ℝ := Sum.elim ![1 / 100, 102 / 100] (Sum.elim ![1 / 100] 0)
  let zu' : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) → ℝ := Sum.elim ![2 / 100, 1 / 100] (Sum.elim 0 ![1 / 100])
  let y : Fin 1 ⊕ (Fin 1 ⊕ Fin 1) → ℝ := Sum.elim ![-1] (Sum.elim ![1 / 100] ![-1 / 100])
  refine ⟨mixedBenchmark_feasible_and_eqRes.1, x', xl', zl', zu', y, rfl, by simp [xl'],
    by simp [zl'], mixedBenchmark_feasible_and_eqRes.2, ?_, ?_, by simp [x']; norm_num,
    by simp [y], by simp [zl'], leSlack_primal_recovery_eq ![(0 : ℝ), (0 : ℝ)] x' xl' 0,
    leSlack_dual_recovery_eq _ _ _ ![-1, 0] y zl' zu' 0 rfl⟩
  · simp [lowerBoundRes_apply, x', xl', slackAugmentedLower]; norm_num
  · simp [dualRes_apply, zl', zu', y]; norm_num

/-- Symmetric inexact interior iterate on the same non-empty mixed equality/inequality LP where
small nonzero residuals (`|r3 ι| = 1 / 50`, `|r4 ι| = 1 / 50`, with exact primal equality `r1 = 0`)
cause raw `≥`-slack and multiplier entries to have the wrong signs (`0 < x' ι` and `y_i < 0`)
while the slack-recovered values `-xu' ι < 0` and `zu' ι > 0` preserve the user-expected signs. -/
theorem exists_geSlack_sign_violation_with_valid_recovery :
    let Aeq : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ)
    let Ale : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
    let Age : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ j ↦ if j = 1 then (1 : ℝ) else 0
    let beq : Fin 1 → ℝ := ![1]; let ble : Fin 1 → ℝ := ![3 / 4]; let bge : Fin 1 → ℝ := ![1 / 4]
    let c : Fin 2 → ℝ := ![-1, 0]
    let l : Fin 2 → WithBot ℝ := ![(0 : ℝ), (0 : ℝ)]
    let u : Fin 2 → WithTop ℝ := ![(2 : ℝ), (2 : ℝ)]
    let ι : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) := Sum.inr (Sum.inr 0)
    IsUserPrimalFeasible Aeq Ale Age beq ble bge l u ![1 / 2, 1 / 2] ∧
    ∃ (x' xu' zl' zu' : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) → ℝ) (y : Fin 1 ⊕ (Fin 1 ⊕ Fin 1) → ℝ),
      zl' ι = 0 ∧ 0 < xu' ι ∧ 0 < zu' ι ∧
      primalEqRes (slackAugmentedMatrix Aeq Ale Age) (slackAugmentedRhs beq ble bge) x' = 0 ∧
      |upperBoundRes (slackAugmentedUpper u) x' xu' ι| = 1 / 50 ∧
      |dualRes (slackAugmentedMatrix Aeq Ale Age) (slackAugmentedCost c) y zl' zu' ι| = 1 / 50 ∧
      0 < x' ι ∧ y (Sum.inr (Sum.inr 0)) < 0 ∧ -xu' ι < 0 ∧ 0 < zu' ι ∧
      x' ι = -xu' ι - upperBoundRes (slackAugmentedUpper u) x' xu' ι ∧
      y (Sum.inr (Sum.inr 0)) =
        zu' ι - dualRes (slackAugmentedMatrix Aeq Ale Age) (slackAugmentedCost c) y zl' zu' ι := by
  dsimp only
  let x' : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) → ℝ :=
    Sum.elim ![76 / 100, 24 / 100] (Sum.elim ![-1 / 100] ![1 / 100])
  let xu' : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) → ℝ :=
    Sum.elim ![124 / 100, 176 / 100] (Sum.elim 0 ![1 / 100])
  let zl' : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) → ℝ := Sum.elim ![1 / 100, 102 / 100] (Sum.elim ![1 / 100] 0)
  let zu' : Fin 2 ⊕ (Fin 1 ⊕ Fin 1) → ℝ := Sum.elim ![2 / 100, 1 / 100] (Sum.elim 0 ![1 / 100])
  let y : Fin 1 ⊕ (Fin 1 ⊕ Fin 1) → ℝ := Sum.elim ![-1] (Sum.elim ![1 / 100] ![-1 / 100])
  refine ⟨mixedBenchmark_feasible_and_eqRes.1, x', xu', zl', zu', y, rfl, by simp [xu'],
    by simp [zu'], mixedBenchmark_feasible_and_eqRes.2, ?_, ?_, by simp [x'],
    by simp [y]; norm_num, by simp [xu'], by simp [zu'],
    geSlack_primal_recovery_eq ![(2 : ℝ), (2 : ℝ)] x' xu' 0,
    geSlack_dual_recovery_eq _ _ _ ![-1, 0] y zl' zu' 0 rfl⟩
  · simp [upperBoundRes_apply, x', xu', slackAugmentedUpper]; norm_num
  · simp [dualRes_apply, zl', zu', y]; norm_num

end UserLP

end Papers.arxiv_2508_04370
