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

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Order.WithBot
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Linear Programming Formulation and Active Bounds

This module formalizes under standard Lean axioms the internal linear programming formulations and
active bound conventions underlying the HiPO interior-point solver (user-facing LP slack conversion
and inequality multiplier sign recovery are formalized in
`Papers.«arxiv-2508.04370».SlackConversion`):

1. **Internal primal–dual boxed linear program**: primal and dual objectives (`primalObj`,
   `dualObj`), primal and dual residual vectors (`primalEqRes`, `lowerBoundRes`, `upperBoundRes`,
   `dualRes`), internal primal and dual feasibility and optimality (`IsInternalPrimalFeasible`,
   `IsInternalDualFeasible`, `IsInternalPrimalOptimal`, `IsInternalDualOptimal`), the exact
   inexact primal–dual gap identity (`primalObj_sub_dualObj_eq_inexact`) holding without
   feasibility assumptions, weak duality (`internal_weak_duality`), complementary slackness
   (`internal_complementary_slackness_iff`), and zero-gap simultaneous optimality
   (`isInternalPrimalOptimal_and_dualOptimal_of_eq`).
2. **Active bound sets and extended bounds**: active lower and upper index sets (`lowerActiveSet`,
   `upperActiveSet`) extracted from extended bounds in `WithBot ℝ` and `WithTop ℝ`, the
   no-free-variables condition (`HasNoFreeVars`, `card_pos_of_hasNoFreeVars`), active-bound primal
   and dual feasibility (`IsActivePrimalFeasible`, `IsActiveDualFeasible`), active dual objective
   (`activeDualObj`), active weak duality (`active_weak_duality`), complementary slackness
   (`active_complementary_slackness_iff`), and exact specialization to the finite boxed formulation
   when both active sets equal `Finset.univ`.

## Main declarations

- `Papers.«arxiv-2508.04370».primalObj`, `Papers.«arxiv-2508.04370».dualObj`,
  `Papers.«arxiv-2508.04370».IsInternalPrimalFeasible`,
  `Papers.«arxiv-2508.04370».IsInternalDualFeasible`,
  `Papers.«arxiv-2508.04370».IsInternalPrimalOptimal`,
  `Papers.«arxiv-2508.04370».IsInternalDualOptimal`,
  `Papers.«arxiv-2508.04370».primalObj_sub_dualObj_eq_inexact`,
  `Papers.«arxiv-2508.04370».primalObj_sub_dualObj_eq_of_feasible`,
  `Papers.«arxiv-2508.04370».internal_weak_duality`,
  `Papers.«arxiv-2508.04370».internal_complementary_slackness_iff`,
  `Papers.«arxiv-2508.04370».isInternalPrimalOptimal_and_dualOptimal_of_eq`.
- `Papers.«arxiv-2508.04370».lowerActiveSet`, `Papers.«arxiv-2508.04370».upperActiveSet`,
  `Papers.«arxiv-2508.04370».HasNoFreeVars`, `Papers.«arxiv-2508.04370».card_pos_of_hasNoFreeVars`,
  `Papers.«arxiv-2508.04370».IsActivePrimalFeasible`,
  `Papers.«arxiv-2508.04370».IsActiveDualFeasible`, `Papers.«arxiv-2508.04370».activeDualObj`,
  `Papers.«arxiv-2508.04370».active_weak_duality`,
  `Papers.«arxiv-2508.04370».exists_proper_activeSet_primal_dual_witness`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.04370v1`):
- Section 1.1 (Notation) and Section 2 (Linear programming formulation, lines 114–147): internal
  boxed primal and dual linear programs (Equations (1)–(2)), active bound sets
  $\mathcal{L}, \mathcal{U}$, and no-free-variables condition $\mathcal{L} \cup \mathcal{U} =
  \{1, \dots, n\}$.
- Section 3 (Equation (5), lines 166–197) and Subsection 3.1 (Termination, lines 244–260):
  primal–dual objective values $f_p, f_d$ and primal–dual residual vectors $r_1, r_2, r_3, r_4$.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2508_04370

open scoped Matrix

/-! ### Internal primal–dual boxed linear program -/

section InternalLP

/-- Primal objective value $c^\top x$ of an internal linear program. -/
@[nolint defsWithUnderscore]
def primalObj {n : Type*} [Fintype n] (c x : n → ℝ) : ℝ :=
  c ⬝ᵥ x

lemma primalObj_def {n : Type*} [Fintype n] (c x : n → ℝ) :
    primalObj c x = c ⬝ᵥ x := by rfl

@[simp, grind =]
lemma primalObj_zero_right {n : Type*} [Fintype n] (c : n → ℝ) :
    primalObj c 0 = 0 :=
  dotProduct_zero c

@[simp, grind =]
lemma primalObj_zero_left {n : Type*} [Fintype n] (x : n → ℝ) :
    primalObj 0 x = 0 :=
  zero_dotProduct x

@[simp, grind =]
lemma primalObj_add_right {n : Type*} [Fintype n] (c x₁ x₂ : n → ℝ) :
    primalObj c (x₁ + x₂) = primalObj c x₁ + primalObj c x₂ :=
  dotProduct_add c x₁ x₂

@[simp, grind =]
lemma primalObj_add_left {n : Type*} [Fintype n] (c₁ c₂ x : n → ℝ) :
    primalObj (c₁ + c₂) x = primalObj c₁ x + primalObj c₂ x :=
  add_dotProduct c₁ c₂ x

@[simp, grind =]
lemma primalObj_smul_right {n : Type*} [Fintype n] (c : n → ℝ) (a : ℝ) (x : n → ℝ) :
    primalObj c (a • x) = a * primalObj c x :=
  dotProduct_smul a c x

@[simp, grind =]
lemma primalObj_smul_left {n : Type*} [Fintype n] (a : ℝ) (c x : n → ℝ) :
    primalObj (a • c) x = a * primalObj c x :=
  smul_dotProduct a c x

/-- Dual objective value $b^\top y + l^\top z^l - u^\top z^u$ of an internal boxed LP. -/
@[nolint defsWithUnderscore]
def dualObj {m n : Type*} [Fintype m] [Fintype n]
    (b : m → ℝ) (l u : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) : ℝ :=
  b ⬝ᵥ y + l ⬝ᵥ zl - u ⬝ᵥ zu

lemma dualObj_def {m n : Type*} [Fintype m] [Fintype n]
    (b : m → ℝ) (l u : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    dualObj b l u y zl zu = b ⬝ᵥ y + l ⬝ᵥ zl - u ⬝ᵥ zu := by rfl

@[simp, grind =]
lemma dualObj_zero_vars {m n : Type*} [Fintype m] [Fintype n]
    (b : m → ℝ) (l u : n → ℝ) :
    dualObj b l u 0 0 0 = 0 := by
  simp [dualObj]

@[simp, grind =]
lemma dualObj_zero_data {m n : Type*} [Fintype m] [Fintype n]
    (y : m → ℝ) (zl zu : n → ℝ) :
    dualObj 0 0 0 y zl zu = 0 := by
  simp [dualObj]

@[simp, grind =]
lemma dualObj_add_vars {m n : Type*} [Fintype m] [Fintype n]
    (b : m → ℝ) (l u : n → ℝ) (y₁ y₂ : m → ℝ) (zl₁ zl₂ zu₁ zu₂ : n → ℝ) :
    dualObj b l u (y₁ + y₂) (zl₁ + zl₂) (zu₁ + zu₂) =
      dualObj b l u y₁ zl₁ zu₁ + dualObj b l u y₂ zl₂ zu₂ := by
  simp only [dualObj, dotProduct_add]
  ring

@[simp, grind =]
lemma dualObj_smul_vars {m n : Type*} [Fintype m] [Fintype n]
    (b : m → ℝ) (l u : n → ℝ) (a : ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    dualObj b l u (a • y) (a • zl) (a • zu) = a * dualObj b l u y zl zu := by
  simp only [dualObj, dotProduct_smul, smul_eq_mul]
  ring

/-- Equality-constraint residual $r_1 = b - A x$. -/
@[nolint defsWithUnderscore]
def primalEqRes {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) : m → ℝ :=
  b - A *ᵥ x

lemma primalEqRes_def {m n : Type*} [Fintype n] (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) :
    primalEqRes A b x = b - A *ᵥ x := by rfl

@[simp, grind =]
lemma primalEqRes_apply {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (x : n → ℝ) (i : m) :
    primalEqRes A b x i = b i - (A *ᵥ x) i := by rfl

/-- Lower-bound slack residual $r_2 = l - x + x^l$. -/
@[nolint defsWithUnderscore]
def lowerBoundRes {n : Type*} (l x xl : n → ℝ) : n → ℝ :=
  l - x + xl

lemma lowerBoundRes_def {n : Type*} (l x xl : n → ℝ) :
    lowerBoundRes l x xl = l - x + xl := by rfl

@[simp, grind =]
lemma lowerBoundRes_apply {n : Type*} (l x xl : n → ℝ) (j : n) :
    lowerBoundRes l x xl j = l j - x j + xl j := by rfl

/-- Upper-bound slack residual $r_3 = u - x - x^u$. -/
@[nolint defsWithUnderscore]
def upperBoundRes {n : Type*} (u x xu : n → ℝ) : n → ℝ :=
  u - x - xu

lemma upperBoundRes_def {n : Type*} (u x xu : n → ℝ) :
    upperBoundRes u x xu = u - x - xu := by rfl

@[simp, grind =]
lemma upperBoundRes_apply {n : Type*} (u x xu : n → ℝ) (j : n) :
    upperBoundRes u x xu j = u j - x j - xu j := by rfl

/-- Dual feasibility residual $r_4 = c - A^\top y - z^l + z^u$. -/
@[nolint defsWithUnderscore]
def dualRes {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) : n → ℝ :=
  c - Aᵀ *ᵥ y - zl + zu

lemma dualRes_def {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    dualRes A c y zl zu = c - Aᵀ *ᵥ y - zl + zu := by rfl

@[simp, grind =]
lemma dualRes_apply {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) (j : n) :
    dualRes A c y zl zu j = c j - (Aᵀ *ᵥ y) j - zl j + zu j := by rfl

/-- Primal feasibility for the internal boxed LP:
$A x = b$, $x - x^l = l$, $x + x^u = u$, and $x^l, x^u \ge 0$. -/
@[nolint defsWithUnderscore]
def IsInternalPrimalFeasible {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (l u x xl xu : n → ℝ) : Prop :=
  A *ᵥ x = b ∧ x - xl = l ∧ x + xu = u ∧ (∀ j, 0 ≤ xl j) ∧ (∀ j, 0 ≤ xu j)

lemma isInternalPrimalFeasible_def {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (l u x xl xu : n → ℝ) :
    IsInternalPrimalFeasible A b l u x xl xu =
      (A *ᵥ x = b ∧ x - xl = l ∧ x + xu = u ∧ (∀ j, 0 ≤ xl j) ∧ (∀ j, 0 ≤ xu j)) := by rfl

@[grind =]
lemma isInternalPrimalFeasible_iff {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ} :
    IsInternalPrimalFeasible A b l u x xl xu ↔
      A *ᵥ x = b ∧ x - xl = l ∧ x + xu = u ∧ (∀ j, 0 ≤ xl j) ∧ (∀ j, 0 ≤ xu j) := .rfl

/-- Primal feasible triples satisfy the linear equality constraints $A x = b$. -/
theorem IsInternalPrimalFeasible.mulVec_eq {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (h : IsInternalPrimalFeasible A b l u x xl xu) : A *ᵥ x = b :=
  h.1

/-- Primal feasible triples satisfy the lower-slack identity $x - x^l = l$. -/
theorem IsInternalPrimalFeasible.sub_eq {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (h : IsInternalPrimalFeasible A b l u x xl xu) : x - xl = l :=
  h.2.1

/-- Primal feasible triples satisfy the upper-slack identity $x + x^u = u$. -/
theorem IsInternalPrimalFeasible.add_eq {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (h : IsInternalPrimalFeasible A b l u x xl xu) : x + xu = u :=
  h.2.2.1

/-- Every coordinate of the lower primal slack $x^l$ is nonnegative. -/
theorem IsInternalPrimalFeasible.xl_nonneg {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (h : IsInternalPrimalFeasible A b l u x xl xu) (j : n) : 0 ≤ xl j :=
  h.2.2.2.1 j

/-- Every coordinate of the upper primal slack $x^u$ is nonnegative. -/
theorem IsInternalPrimalFeasible.xu_nonneg {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (h : IsInternalPrimalFeasible A b l u x xl xu) (j : n) : 0 ≤ xu j :=
  h.2.2.2.2 j

/-- Coordinatewise lower-slack relation $x_j - x^l_j = l_j$. -/
theorem IsInternalPrimalFeasible.sub_apply {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (h : IsInternalPrimalFeasible A b l u x xl xu) (j : n) : x j - xl j = l j :=
  congr_fun h.sub_eq j

/-- Coordinatewise upper-slack relation $x_j + x^u_j = u_j$. -/
theorem IsInternalPrimalFeasible.add_apply {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (h : IsInternalPrimalFeasible A b l u x xl xu) (j : n) : x j + xu j = u j :=
  congr_fun h.add_eq j

/-- Internal primal feasibility implies two-sided box bounds $l_j \le x_j \le u_j$. -/
theorem IsInternalPrimalFeasible.bounds {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (h : IsInternalPrimalFeasible A b l u x xl xu) (j : n) : l j ≤ x j ∧ x j ≤ u j := by
  have hsub := h.sub_apply j
  have hadd := h.add_apply j
  have hxl := h.xl_nonneg j
  have hxu := h.xu_nonneg j
  constructor <;> linarith

/-- Internal primal feasibility implies $l_j \le x_j$. -/
theorem IsInternalPrimalFeasible.lower_le {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (h : IsInternalPrimalFeasible A b l u x xl xu) (j : n) : l j ≤ x j :=
  (h.bounds j).1

/-- Internal primal feasibility implies $x_j \le u_j$. -/
theorem IsInternalPrimalFeasible.le_upper {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (h : IsInternalPrimalFeasible A b l u x xl xu) (j : n) : x j ≤ u j :=
  (h.bounds j).2

/-- Characterization of internal primal feasibility with canonical slacks $x - l$ and $u - x$. -/
theorem isInternalPrimalFeasible_canonical_iff {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (l u x : n → ℝ) :
    IsInternalPrimalFeasible A b l u x (x - l) (u - x) ↔
      A *ᵥ x = b ∧ (∀ j, l j ≤ x j) ∧ (∀ j, x j ≤ u j) := by
  constructor
  · intro h
    exact ⟨h.mulVec_eq, h.lower_le, h.le_upper⟩
  · rintro ⟨hAx, hl, hu⟩
    refine ⟨hAx, sub_sub_self x l, add_sub_cancel x u, ?_, ?_⟩
    · intro j; exact sub_nonneg.mpr (hl j)
    · intro j; exact sub_nonneg.mpr (hu j)

/-- Dual feasibility for the internal boxed LP:
$A^\top y + z^l - z^u = c$ and $z^l, z^u \ge 0$. -/
@[nolint defsWithUnderscore]
def IsInternalDualFeasible {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) : Prop :=
  Aᵀ *ᵥ y + zl - zu = c ∧ (∀ j, 0 ≤ zl j) ∧ (∀ j, 0 ≤ zu j)

lemma isInternalDualFeasible_def {m n : Type*} [Fintype m]
    (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    IsInternalDualFeasible A c y zl zu =
      (Aᵀ *ᵥ y + zl - zu = c ∧ (∀ j, 0 ≤ zl j) ∧ (∀ j, 0 ≤ zu j)) := by rfl

@[grind =]
lemma isInternalDualFeasible_iff {m n : Type*} [Fintype m]
    {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ} :
    IsInternalDualFeasible A c y zl zu ↔
      Aᵀ *ᵥ y + zl - zu = c ∧ (∀ j, 0 ≤ zl j) ∧ (∀ j, 0 ≤ zu j) := .rfl

/-- Dual feasible triples satisfy $A^\top y + z^l - z^u = c$. -/
theorem IsInternalDualFeasible.dual_eq {m n : Type*} [Fintype m]
    {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    (h : IsInternalDualFeasible A c y zl zu) : Aᵀ *ᵥ y + zl - zu = c :=
  h.1

/-- Coordinatewise dual equality $(A^\top y)_j + z^l_j - z^u_j = c_j$. -/
theorem IsInternalDualFeasible.dual_apply {m n : Type*} [Fintype m]
    {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    (h : IsInternalDualFeasible A c y zl zu) (j : n) :
    (Aᵀ *ᵥ y) j + zl j - zu j = c j :=
  congr_fun h.dual_eq j

/-- Every coordinate of the lower dual multiplier $z^l$ is nonnegative. -/
theorem IsInternalDualFeasible.zl_nonneg {m n : Type*} [Fintype m]
    {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    (h : IsInternalDualFeasible A c y zl zu) (j : n) : 0 ≤ zl j :=
  h.2.1 j

/-- Every coordinate of the upper dual multiplier $z^u$ is nonnegative. -/
theorem IsInternalDualFeasible.zu_nonneg {m n : Type*} [Fintype m]
    {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    (h : IsInternalDualFeasible A c y zl zu) (j : n) : 0 ≤ zu j :=
  h.2.2 j

/-- Primal optimality for the internal boxed LP. -/
@[nolint defsWithUnderscore]
def IsInternalPrimalOptimal {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c l u x xl xu : n → ℝ) : Prop :=
  IsInternalPrimalFeasible A b l u x xl xu ∧
    ∀ x' xl' xu', IsInternalPrimalFeasible A b l u x' xl' xu' →
      primalObj c x ≤ primalObj c x'

lemma isInternalPrimalOptimal_def {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c l u x xl xu : n → ℝ) :
    IsInternalPrimalOptimal A b c l u x xl xu =
      (IsInternalPrimalFeasible A b l u x xl xu ∧
        ∀ x' xl' xu', IsInternalPrimalFeasible A b l u x' xl' xu' →
          primalObj c x ≤ primalObj c x') := by rfl

@[grind =]
lemma isInternalPrimalOptimal_iff {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu : n → ℝ} :
    IsInternalPrimalOptimal A b c l u x xl xu ↔
      IsInternalPrimalFeasible A b l u x xl xu ∧
        ∀ x' xl' xu', IsInternalPrimalFeasible A b l u x' xl' xu' →
          primalObj c x ≤ primalObj c x' := .rfl

/-- An optimal primal triple is primal feasible. -/
theorem IsInternalPrimalOptimal.feasible {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu : n → ℝ}
    (h : IsInternalPrimalOptimal A b c l u x xl xu) :
    IsInternalPrimalFeasible A b l u x xl xu :=
  h.1

/-- An optimal primal triple minimizes `primalObj` among all primal feasible triples. -/
theorem IsInternalPrimalOptimal.le {m n : Type*} [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu x' xl' xu' : n → ℝ}
    (h : IsInternalPrimalOptimal A b c l u x xl xu)
    (h' : IsInternalPrimalFeasible A b l u x' xl' xu') :
    primalObj c x ≤ primalObj c x' :=
  h.2 x' xl' xu' h'

/-- Dual optimality for the internal boxed LP. -/
@[nolint defsWithUnderscore]
def IsInternalDualOptimal {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) : Prop :=
  IsInternalDualFeasible A c y zl zu ∧
    ∀ y' zl' zu', IsInternalDualFeasible A c y' zl' zu' →
      dualObj b l u y' zl' zu' ≤ dualObj b l u y zl zu

lemma isInternalDualOptimal_def {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c l u : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    IsInternalDualOptimal A b c l u y zl zu =
      (IsInternalDualFeasible A c y zl zu ∧
        ∀ y' zl' zu', IsInternalDualFeasible A c y' zl' zu' →
          dualObj b l u y' zl' zu' ≤ dualObj b l u y zl zu) := by rfl

@[grind =]
lemma isInternalDualOptimal_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ} :
    IsInternalDualOptimal A b c l u y zl zu ↔
      IsInternalDualFeasible A c y zl zu ∧
        ∀ y' zl' zu', IsInternalDualFeasible A c y' zl' zu' →
          dualObj b l u y' zl' zu' ≤ dualObj b l u y zl zu := .rfl

/-- An optimal dual triple is dual feasible. -/
theorem IsInternalDualOptimal.feasible {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    (h : IsInternalDualOptimal A b c l u y zl zu) :
    IsInternalDualFeasible A c y zl zu :=
  h.1

/-- An optimal dual triple maximizes `dualObj` among all dual feasible triples. -/
theorem IsInternalDualOptimal.le {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u : n → ℝ}
    {y y' : m → ℝ} {zl zu zl' zu' : n → ℝ}
    (h : IsInternalDualOptimal A b c l u y zl zu)
    (h' : IsInternalDualFeasible A c y' zl' zu') :
    dualObj b l u y' zl' zu' ≤ dualObj b l u y zl zu :=
  h.2 y' zl' zu' h'

/-- General inexact primal–dual gap decomposition holding for arbitrary primal–dual vectors without
any feasibility assumptions. -/
theorem primalObj_sub_dualObj_eq_inexact {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c l u x xl xu : n → ℝ)
    (y : m → ℝ) (zl zu : n → ℝ) :
    primalObj c x - dualObj b l u y zl zu =
      (xl ⬝ᵥ zl + xu ⬝ᵥ zu) +
        (c - Aᵀ *ᵥ y - zl + zu) ⬝ᵥ x -
        (b - A *ᵥ x) ⬝ᵥ y -
        (l - x + xl) ⬝ᵥ zl +
        (u - x - xu) ⬝ᵥ zu := by
  have hAy : (Aᵀ *ᵥ y) ⬝ᵥ x = (A *ᵥ x) ⬝ᵥ y := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
  simp only [primalObj, dualObj, add_dotProduct, sub_dotProduct, hAy]
  simp only [dotProduct_comm x zl, dotProduct_comm x zu]
  ring

/-- Inexact primal–dual gap decomposition expressed in terms of `primalEqRes`, `lowerBoundRes`,
`upperBoundRes`, and `dualRes`. -/
theorem primalObj_sub_dualObj_eq_residuals {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (c l u x xl xu : n → ℝ)
    (y : m → ℝ) (zl zu : n → ℝ) :
    primalObj c x - dualObj b l u y zl zu =
      (xl ⬝ᵥ zl + xu ⬝ᵥ zu) +
        dualRes A c y zl zu ⬝ᵥ x -
        primalEqRes A b x ⬝ᵥ y -
        lowerBoundRes l x xl ⬝ᵥ zl +
        upperBoundRes u x xu ⬝ᵥ zu :=
  primalObj_sub_dualObj_eq_inexact A b c l u x xl xu y zl zu

/-- For feasible primal and dual triples, the primal–dual objective gap equals total
complementarity $x^{l\top} z^l + x^{u\top} z^u$. -/
theorem primalObj_sub_dualObj_eq_of_feasible {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu : n → ℝ}
    {y : m → ℝ} {zl zu : n → ℝ}
    (hp : IsInternalPrimalFeasible A b l u x xl xu)
    (hd : IsInternalDualFeasible A c y zl zu) :
    primalObj c x - dualObj b l u y zl zu = xl ⬝ᵥ zl + xu ⬝ᵥ zu := by
  have hr1 : b - A *ᵥ x = 0 := sub_eq_zero.mpr hp.mulVec_eq.symm
  have hr2 : l - x + xl = 0 := by ext j; simp; linarith [hp.sub_apply j]
  have hr3 : u - x - xu = 0 := by ext j; simp; linarith [hp.add_apply j]
  have hr4 : c - Aᵀ *ᵥ y - zl + zu = 0 := by ext j; simp; linarith [hd.dual_apply j]
  rw [primalObj_sub_dualObj_eq_inexact A b c l u x xl xu y zl zu, hr1, hr2, hr3, hr4]
  simp

private lemma dotProduct_nonneg_of_nonneg {n : Type*} [Fintype n]
    {v w : n → ℝ} (hv : ∀ j, 0 ≤ v j) (hw : ∀ j, 0 ≤ w j) :
    0 ≤ v ⬝ᵥ w :=
  Finset.sum_nonneg fun j _ ↦ mul_nonneg (hv j) (hw j)

private lemma dotProduct_eq_zero_iff_of_nonneg {n : Type*} [Fintype n]
    {v w : n → ℝ} (hv : ∀ j, 0 ≤ v j) (hw : ∀ j, 0 ≤ w j) :
    v ⬝ᵥ w = 0 ↔ ∀ j, v j * w j = 0 := by
  simp only [dotProduct]
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ mul_nonneg (hv j) (hw j))]
  simp

/-- Weak duality for the internal boxed LP: every feasible dual objective value is bounded above by
every feasible primal objective value. -/
theorem internal_weak_duality {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu : n → ℝ}
    {y : m → ℝ} {zl zu : n → ℝ}
    (hp : IsInternalPrimalFeasible A b l u x xl xu)
    (hd : IsInternalDualFeasible A c y zl zu) :
    dualObj b l u y zl zu ≤ primalObj c x := by
  have hgap := primalObj_sub_dualObj_eq_of_feasible hp hd
  have hxl : 0 ≤ xl ⬝ᵥ zl := dotProduct_nonneg_of_nonneg hp.xl_nonneg hd.zl_nonneg
  have hxu : 0 ≤ xu ⬝ᵥ zu := dotProduct_nonneg_of_nonneg hp.xu_nonneg hd.zu_nonneg
  linarith

/-- Complementary slackness characterization of zero duality gap for feasible primal and dual
triples of the internal boxed LP. -/
theorem internal_complementary_slackness_iff {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu : n → ℝ}
    {y : m → ℝ} {zl zu : n → ℝ}
    (hp : IsInternalPrimalFeasible A b l u x xl xu)
    (hd : IsInternalDualFeasible A c y zl zu) :
    primalObj c x = dualObj b l u y zl zu ↔
      (∀ j, xl j * zl j = 0) ∧ (∀ j, xu j * zu j = 0) := by
  have hgap := primalObj_sub_dualObj_eq_of_feasible hp hd
  have hxl : 0 ≤ xl ⬝ᵥ zl := dotProduct_nonneg_of_nonneg hp.xl_nonneg hd.zl_nonneg
  have hxu : 0 ≤ xu ⬝ᵥ zu := dotProduct_nonneg_of_nonneg hp.xu_nonneg hd.zu_nonneg
  rw [← sub_eq_zero, hgap]
  constructor
  · intro hsum
    have h1 : xl ⬝ᵥ zl = 0 := by linarith
    have h2 : xu ⬝ᵥ zu = 0 := by linarith
    exact ⟨(dotProduct_eq_zero_iff_of_nonneg hp.xl_nonneg hd.zl_nonneg).mp h1,
      (dotProduct_eq_zero_iff_of_nonneg hp.xu_nonneg hd.zu_nonneg).mp h2⟩
  · rintro ⟨h1, h2⟩
    rw [(dotProduct_eq_zero_iff_of_nonneg hp.xl_nonneg hd.zl_nonneg).mpr h1,
      (dotProduct_eq_zero_iff_of_nonneg hp.xu_nonneg hd.zu_nonneg).mpr h2, add_zero]

/-- Zero duality gap certifies simultaneous primal and dual optimality in the internal boxed LP. -/
theorem isInternalPrimalOptimal_and_dualOptimal_of_eq {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu : n → ℝ}
    {y : m → ℝ} {zl zu : n → ℝ}
    (hp : IsInternalPrimalFeasible A b l u x xl xu)
    (hd : IsInternalDualFeasible A c y zl zu)
    (heq : primalObj c x = dualObj b l u y zl zu) :
    IsInternalPrimalOptimal A b c l u x xl xu ∧
      IsInternalDualOptimal A b c l u y zl zu := by
  refine ⟨⟨hp, fun x' xl' xu' hp' ↦ ?_⟩, ⟨hd, fun y' zl' zu' hd' ↦ ?_⟩⟩
  · rw [heq]
    exact internal_weak_duality hp' hd
  · rw [← heq]
    exact internal_weak_duality hp hd'

/-- Complementary slackness certifies simultaneous primal and dual optimality. -/
theorem isInternalPrimalOptimal_and_dualOptimal_of_complementary_slackness
    {m n : Type*} [Fintype m] [Fintype n]
    {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu : n → ℝ}
    {y : m → ℝ} {zl zu : n → ℝ}
    (hp : IsInternalPrimalFeasible A b l u x xl xu)
    (hd : IsInternalDualFeasible A c y zl zu)
    (hxl : ∀ j, xl j * zl j = 0) (hxu : ∀ j, xu j * zu j = 0) :
    IsInternalPrimalOptimal A b c l u x xl xu ∧
      IsInternalDualOptimal A b c l u y zl zu :=
  isInternalPrimalOptimal_and_dualOptimal_of_eq hp hd
    ((internal_complementary_slackness_iff hp hd).mpr ⟨hxl, hxu⟩)

end InternalLP

/-! ### Active bound sets and extended bounds -/

section ActiveBounds

/-- Active lower-bound index set $\mathcal{L} = \{j : l_j \neq -\infty\}$ for extended lower bounds
`lExt : n → WithBot ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def lowerActiveSet {n : Type*} [Fintype n] (lExt : n → WithBot ℝ) : Finset n :=
  @Finset.filter n (fun j ↦ lExt j ≠ ⊥) (Classical.decPred _) Finset.univ

lemma lowerActiveSet_def {n : Type*} [Fintype n] (lExt : n → WithBot ℝ) :
    lowerActiveSet lExt =
      @Finset.filter n (fun j ↦ lExt j ≠ ⊥) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_lowerActiveSet_iff {n : Type*} [Fintype n] {lExt : n → WithBot ℝ} {j : n} :
    j ∈ lowerActiveSet lExt ↔ lExt j ≠ ⊥ := by
  simp [lowerActiveSet]

lemma mem_lowerActiveSet_iff_bot_lt {n : Type*} [Fintype n] {lExt : n → WithBot ℝ} {j : n} :
    j ∈ lowerActiveSet lExt ↔ ⊥ < lExt j := by
  rw [mem_lowerActiveSet_iff, bot_lt_iff_ne_bot]

@[simp]
lemma lowerActiveSet_coe {n : Type*} [Fintype n] (l : n → ℝ) :
    lowerActiveSet (fun j ↦ (l j : WithBot ℝ)) = Finset.univ := by
  ext j
  simp

@[simp]
lemma lowerActiveSet_const_bot {n : Type*} [Fintype n] :
    lowerActiveSet (fun _ : n ↦ (⊥ : WithBot ℝ)) = ∅ := by
  ext j
  simp

/-- Active upper-bound index set $\mathcal{U} = \{j : u_j \neq +\infty\}$ for extended upper bounds
`uExt : n → WithTop ℝ`. -/
@[nolint defsWithUnderscore]
noncomputable def upperActiveSet {n : Type*} [Fintype n] (uExt : n → WithTop ℝ) : Finset n :=
  @Finset.filter n (fun j ↦ uExt j ≠ ⊤) (Classical.decPred _) Finset.univ

lemma upperActiveSet_def {n : Type*} [Fintype n] (uExt : n → WithTop ℝ) :
    upperActiveSet uExt =
      @Finset.filter n (fun j ↦ uExt j ≠ ⊤) (Classical.decPred _) Finset.univ := by rfl

@[simp, grind =]
lemma mem_upperActiveSet_iff {n : Type*} [Fintype n] {uExt : n → WithTop ℝ} {j : n} :
    j ∈ upperActiveSet uExt ↔ uExt j ≠ ⊤ := by
  simp [upperActiveSet]

lemma mem_upperActiveSet_iff_lt_top {n : Type*} [Fintype n] {uExt : n → WithTop ℝ} {j : n} :
    j ∈ upperActiveSet uExt ↔ uExt j < ⊤ := by
  rw [mem_upperActiveSet_iff, lt_top_iff_ne_top]

@[simp]
lemma upperActiveSet_coe {n : Type*} [Fintype n] (u : n → ℝ) :
    upperActiveSet (fun j ↦ (u j : WithTop ℝ)) = Finset.univ := by
  ext j
  simp

@[simp]
lemma upperActiveSet_const_top {n : Type*} [Fintype n] :
    upperActiveSet (fun _ : n ↦ (⊤ : WithTop ℝ)) = ∅ := by
  ext j
  simp

/-- No-free-variables condition $\mathcal{L} \cup \mathcal{U} = \mathrm{univ}$, requiring every
variable to possess at least one finite bound. -/
@[nolint defsWithUnderscore]
def HasNoFreeVars {n : Type*} [Fintype n] [DecidableEq n] (L U : Finset n) : Prop :=
  L ∪ U = Finset.univ

lemma hasNoFreeVars_def {n : Type*} [Fintype n] [DecidableEq n] (L U : Finset n) :
    HasNoFreeVars L U = (L ∪ U = Finset.univ) := by rfl

@[simp, grind =]
lemma hasNoFreeVars_iff {n : Type*} [Fintype n] [DecidableEq n] {L U : Finset n} :
    HasNoFreeVars L U ↔ ∀ j, j ∈ L ∨ j ∈ U := by
  simp [HasNoFreeVars, Finset.ext_iff]

/-- `HasNoFreeVars` holds whenever every variable has a finite lower bound. -/
lemma hasNoFreeVars_univ_left {n : Type*} [Fintype n] [DecidableEq n] (U : Finset n) :
    HasNoFreeVars Finset.univ U := by
  simp

/-- `HasNoFreeVars` holds whenever every variable has a finite upper bound. -/
lemma hasNoFreeVars_univ_right {n : Type*} [Fintype n] [DecidableEq n] (L : Finset n) :
    HasNoFreeVars L Finset.univ := by
  simp

/-- On a nonempty variable set without free variables, $|\mathcal{L}| + |\mathcal{U}| > 0$,
guarding the denominator of the interior-point complementarity measure $\mu$. -/
theorem card_pos_of_hasNoFreeVars {n : Type*} [Fintype n] [DecidableEq n] [Nonempty n]
    {L U : Finset n} (h : HasNoFreeVars L U) :
    0 < L.card + U.card := by
  have hpos : 0 < (L ∪ U).card := by
    rw [h]
    exact Finset.univ_nonempty.card_pos
  exact lt_of_lt_of_le hpos (Finset.card_union_le L U)

/-- Active-bound primal feasibility enforcing $A x = b$, lower-bound slack relations on
$j \in \mathcal{L}$, and upper-bound slack relations on $j \in \mathcal{U}$. -/
@[nolint defsWithUnderscore]
def IsActivePrimalFeasible {m n : Type*} [Fintype n]
    (L U : Finset n) (A : Matrix m n ℝ) (b : m → ℝ) (l u x xl xu : n → ℝ) : Prop :=
  A *ᵥ x = b ∧
    (∀ j ∈ L, x j - xl j = l j ∧ 0 ≤ xl j) ∧
    (∀ j ∈ U, x j + xu j = u j ∧ 0 ≤ xu j)

lemma isActivePrimalFeasible_def {m n : Type*} [Fintype n]
    (L U : Finset n) (A : Matrix m n ℝ) (b : m → ℝ) (l u x xl xu : n → ℝ) :
    IsActivePrimalFeasible L U A b l u x xl xu =
      (A *ᵥ x = b ∧
        (∀ j ∈ L, x j - xl j = l j ∧ 0 ≤ xl j) ∧
        (∀ j ∈ U, x j + xu j = u j ∧ 0 ≤ xu j)) := by rfl

@[grind =]
lemma isActivePrimalFeasible_iff {m n : Type*} [Fintype n]
    {L U : Finset n} {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ} :
    IsActivePrimalFeasible L U A b l u x xl xu ↔
      A *ᵥ x = b ∧
        (∀ j ∈ L, x j - xl j = l j ∧ 0 ≤ xl j) ∧
        (∀ j ∈ U, x j + xu j = u j ∧ 0 ≤ xu j) := .rfl

/-- Active primal feasibility implies $A x = b$. -/
theorem IsActivePrimalFeasible.mulVec_eq {m n : Type*} [Fintype n]
    {L U : Finset n} {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (h : IsActivePrimalFeasible L U A b l u x xl xu) : A *ᵥ x = b :=
  h.1

/-- Active primal feasibility enforces $x_j - x^l_j = l_j$ for $j \in \mathcal{L}$. -/
theorem IsActivePrimalFeasible.sub_eq {m n : Type*} [Fintype n]
    {L U : Finset n} {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (h : IsActivePrimalFeasible L U A b l u x xl xu) {j : n} (hj : j ∈ L) :
    x j - xl j = l j :=
  (h.2.1 j hj).1

/-- Active primal feasibility enforces $0 \le x^l_j$ for $j \in \mathcal{L}$. -/
theorem IsActivePrimalFeasible.xl_nonneg {m n : Type*} [Fintype n]
    {L U : Finset n} {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (h : IsActivePrimalFeasible L U A b l u x xl xu) {j : n} (hj : j ∈ L) :
    0 ≤ xl j :=
  (h.2.1 j hj).2

/-- Active primal feasibility enforces $x_j + x^u_j = u_j$ for $j \in \mathcal{U}$. -/
theorem IsActivePrimalFeasible.add_eq {m n : Type*} [Fintype n]
    {L U : Finset n} {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (h : IsActivePrimalFeasible L U A b l u x xl xu) {j : n} (hj : j ∈ U) :
    x j + xu j = u j :=
  (h.2.2 j hj).1

/-- Active primal feasibility enforces $0 \le x^u_j$ for $j \in \mathcal{U}$. -/
theorem IsActivePrimalFeasible.xu_nonneg {m n : Type*} [Fintype n]
    {L U : Finset n} {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (h : IsActivePrimalFeasible L U A b l u x xl xu) {j : n} (hj : j ∈ U) :
    0 ≤ xu j :=
  (h.2.2 j hj).2

/-- Active primal feasibility implies $l_j \le x_j$ on active lower bounds $j \in \mathcal{L}$. -/
theorem IsActivePrimalFeasible.lower_le {m n : Type*} [Fintype n]
    {L U : Finset n} {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (h : IsActivePrimalFeasible L U A b l u x xl xu) {j : n} (hj : j ∈ L) :
    l j ≤ x j := by
  have hsub := h.sub_eq hj
  have hxl := h.xl_nonneg hj
  linarith

/-- Active primal feasibility implies $x_j \le u_j$ on active upper bounds $j \in \mathcal{U}$. -/
theorem IsActivePrimalFeasible.le_upper {m n : Type*} [Fintype n]
    {L U : Finset n} {A : Matrix m n ℝ} {b : m → ℝ} {l u x xl xu : n → ℝ}
    (h : IsActivePrimalFeasible L U A b l u x xl xu) {j : n} (hj : j ∈ U) :
    x j ≤ u j := by
  have hadd := h.add_eq hj
  have hxu := h.xu_nonneg hj
  linarith

/-- Active-bound dual feasibility enforcing $A^\top y + z^l - z^u = c$, $z^l, z^u \ge 0$, and
vanishing dual multipliers $z^l_j = 0$ for $j \notin \mathcal{L}$ and $z^u_j = 0$ for
$j \notin \mathcal{U}$. -/
@[nolint defsWithUnderscore]
def IsActiveDualFeasible {m n : Type*} [Fintype m]
    (L U : Finset n) (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) : Prop :=
  Aᵀ *ᵥ y + zl - zu = c ∧
    (∀ j, 0 ≤ zl j) ∧ (∀ j, 0 ≤ zu j) ∧
    (∀ j, j ∉ L → zl j = 0) ∧ (∀ j, j ∉ U → zu j = 0)

lemma isActiveDualFeasible_def {m n : Type*} [Fintype m]
    (L U : Finset n) (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    IsActiveDualFeasible L U A c y zl zu =
      (Aᵀ *ᵥ y + zl - zu = c ∧
        (∀ j, 0 ≤ zl j) ∧ (∀ j, 0 ≤ zu j) ∧
        (∀ j, j ∉ L → zl j = 0) ∧ (∀ j, j ∉ U → zu j = 0)) := by rfl

@[grind =]
lemma isActiveDualFeasible_iff {m n : Type*} [Fintype m]
    {L U : Finset n} {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ} :
    IsActiveDualFeasible L U A c y zl zu ↔
      Aᵀ *ᵥ y + zl - zu = c ∧
        (∀ j, 0 ≤ zl j) ∧ (∀ j, 0 ≤ zu j) ∧
        (∀ j, j ∉ L → zl j = 0) ∧ (∀ j, j ∉ U → zu j = 0) := .rfl

/-- Every active-bound dual feasible triple is internally dual feasible. -/
theorem IsActiveDualFeasible.toInternalDualFeasible {m n : Type*} [Fintype m]
    {L U : Finset n} {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    (h : IsActiveDualFeasible L U A c y zl zu) :
    IsInternalDualFeasible A c y zl zu :=
  ⟨h.1, h.2.1, h.2.2.1⟩

/-- Active dual feasibility enforces $z^l_j = 0$ outside $\mathcal{L}$. -/
theorem IsActiveDualFeasible.zl_eq_zero_of_notMem {m n : Type*} [Fintype m]
    {L U : Finset n} {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    (h : IsActiveDualFeasible L U A c y zl zu) {j : n} (hj : j ∉ L) :
    zl j = 0 :=
  h.2.2.2.1 j hj

/-- Active dual feasibility enforces $z^u_j = 0$ outside $\mathcal{U}$. -/
theorem IsActiveDualFeasible.zu_eq_zero_of_notMem {m n : Type*} [Fintype m]
    {L U : Finset n} {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    (h : IsActiveDualFeasible L U A c y zl zu) {j : n} (hj : j ∉ U) :
    zu j = 0 :=
  h.2.2.2.2 j hj

/-- Active-bound dual objective $b^\top y + \sum_{j \in \mathcal{L}} l_j z^l_j
- \sum_{j \in \mathcal{U}} u_j z^u_j$. -/
@[nolint defsWithUnderscore]
def activeDualObj {m n : Type*} [Fintype m]
    (L U : Finset n) (b : m → ℝ) (l u : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) : ℝ :=
  b ⬝ᵥ y + (∑ j ∈ L, l j * zl j) - (∑ j ∈ U, u j * zu j)

lemma activeDualObj_def {m n : Type*} [Fintype m]
    (L U : Finset n) (b : m → ℝ) (l u : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    activeDualObj L U b l u y zl zu =
      b ⬝ᵥ y + (∑ j ∈ L, l j * zl j) - (∑ j ∈ U, u j * zu j) := by rfl

@[simp, grind =]
lemma activeDualObj_zero_vars {m n : Type*} [Fintype m]
    (L U : Finset n) (b : m → ℝ) (l u : n → ℝ) :
    activeDualObj L U b l u 0 0 0 = 0 := by
  simp [activeDualObj]

/-- When $z^l$ vanishes outside $\mathcal{L}$ and $z^u$ vanishes outside $\mathcal{U}$,
`activeDualObj` coincides with `dualObj`. -/
theorem IsActiveDualFeasible.activeDualObj_eq_dualObj {m n : Type*} [Fintype m] [Fintype n]
    {L U : Finset n} {A : Matrix m n ℝ} {c : n → ℝ} {y : m → ℝ} {zl zu : n → ℝ}
    (hd : IsActiveDualFeasible L U A c y zl zu) (b : m → ℝ) (l u : n → ℝ) :
    activeDualObj L U b l u y zl zu = dualObj b l u y zl zu := by
  have hl : (∑ j ∈ L, l j * zl j) = l ⬝ᵥ zl := by
    simp only [dotProduct]
    exact Finset.sum_subset (Finset.subset_univ L) fun j _ hj ↦ by
      rw [hd.zl_eq_zero_of_notMem hj, mul_zero]
  have hu : (∑ j ∈ U, u j * zu j) = u ⬝ᵥ zu := by
    simp only [dotProduct]
    exact Finset.sum_subset (Finset.subset_univ U) fun j _ hj ↦ by
      rw [hd.zu_eq_zero_of_notMem hj, mul_zero]
  rw [activeDualObj, dualObj, hl, hu]

/-- Exact primal–dual objective gap for active-bound feasible primal and dual triples:
$c^\top x - f_{d,\mathrm{active}} = \sum_{j \in \mathcal{L}} x^l_j z^l_j
+ \sum_{j \in \mathcal{U}} x^u_j z^u_j$. -/
theorem primalObj_sub_activeDualObj_eq_of_feasible {m n : Type*} [Fintype m] [Fintype n]
    {L U : Finset n} {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu : n → ℝ}
    {y : m → ℝ} {zl zu : n → ℝ}
    (hp : IsActivePrimalFeasible L U A b l u x xl xu)
    (hd : IsActiveDualFeasible L U A c y zl zu) :
    primalObj c x - activeDualObj L U b l u y zl zu =
      (∑ j ∈ L, xl j * zl j) + (∑ j ∈ U, xu j * zu j) := by
  have hcx : c ⬝ᵥ x = b ⬝ᵥ y + (∑ j ∈ L, x j * zl j) - (∑ j ∈ U, x j * zu j) := by
    have hAy : (Aᵀ *ᵥ y) ⬝ᵥ x = b ⬝ᵥ y := by
      rw [dotProduct_comm, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose, hp.mulVec_eq]
    have hzl : zl ⬝ᵥ x = ∑ j ∈ L, x j * zl j := by
      simp only [dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ L) fun j _ hj ↦ by
        rw [hd.zl_eq_zero_of_notMem hj, zero_mul]]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm (zl j) (x j)
    have hzu : zu ⬝ᵥ x = ∑ j ∈ U, x j * zu j := by
      simp only [dotProduct]
      rw [← Finset.sum_subset (Finset.subset_univ U) fun j _ hj ↦ by
        rw [hd.zu_eq_zero_of_notMem hj, zero_mul]]
      exact Finset.sum_congr rfl fun j _ ↦ mul_comm (zu j) (x j)
    rw [← hd.toInternalDualFeasible.dual_eq, sub_dotProduct, add_dotProduct, hAy, hzl, hzu]
  have hl_split : (∑ j ∈ L, x j * zl j) - (∑ j ∈ L, l j * zl j) = ∑ j ∈ L, xl j * zl j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hsub := hp.sub_eq hj
    have hxj : x j - l j = xl j := by linarith
    calc
      x j * zl j - l j * zl j = (x j - l j) * zl j := by ring
      _ = xl j * zl j := by rw [hxj]
  have hu_split : (∑ j ∈ U, u j * zu j) - (∑ j ∈ U, x j * zu j) = ∑ j ∈ U, xu j * zu j := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    have hadd := hp.add_eq hj
    have hxj : u j - x j = xu j := by linarith
    calc
      u j * zu j - x j * zu j = (u j - x j) * zu j := by ring
      _ = xu j * zu j := by rw [hxj]
  rw [primalObj, activeDualObj, hcx]
  linarith

/-- Weak duality for the active-bound LP formulation. -/
theorem active_weak_duality {m n : Type*} [Fintype m] [Fintype n]
    {L U : Finset n} {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu : n → ℝ}
    {y : m → ℝ} {zl zu : n → ℝ}
    (hp : IsActivePrimalFeasible L U A b l u x xl xu)
    (hd : IsActiveDualFeasible L U A c y zl zu) :
    activeDualObj L U b l u y zl zu ≤ primalObj c x := by
  have hgap := primalObj_sub_activeDualObj_eq_of_feasible hp hd
  have hL : 0 ≤ ∑ j ∈ L, xl j * zl j :=
    Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hp.xl_nonneg hj) (hd.toInternalDualFeasible.zl_nonneg j)
  have hU : 0 ≤ ∑ j ∈ U, xu j * zu j :=
    Finset.sum_nonneg fun j hj ↦
      mul_nonneg (hp.xu_nonneg hj) (hd.toInternalDualFeasible.zu_nonneg j)
  linarith

/-- Complementary slackness characterization for active-bound primal and dual feasible triples. -/
theorem active_complementary_slackness_iff {m n : Type*} [Fintype m] [Fintype n]
    {L U : Finset n} {A : Matrix m n ℝ} {b : m → ℝ} {c l u x xl xu : n → ℝ}
    {y : m → ℝ} {zl zu : n → ℝ}
    (hp : IsActivePrimalFeasible L U A b l u x xl xu)
    (hd : IsActiveDualFeasible L U A c y zl zu) :
    primalObj c x = activeDualObj L U b l u y zl zu ↔
      (∀ j ∈ L, xl j * zl j = 0) ∧ (∀ j ∈ U, xu j * zu j = 0) := by
  have hgap := primalObj_sub_activeDualObj_eq_of_feasible hp hd
  have hL_nonneg : ∀ j ∈ L, 0 ≤ xl j * zl j :=
    fun j hj ↦ mul_nonneg (hp.xl_nonneg hj) (hd.toInternalDualFeasible.zl_nonneg j)
  have hU_nonneg : ∀ j ∈ U, 0 ≤ xu j * zu j :=
    fun j hj ↦ mul_nonneg (hp.xu_nonneg hj) (hd.toInternalDualFeasible.zu_nonneg j)
  have hL : 0 ≤ ∑ j ∈ L, xl j * zl j := Finset.sum_nonneg hL_nonneg
  have hU : 0 ≤ ∑ j ∈ U, xu j * zu j := Finset.sum_nonneg hU_nonneg
  rw [← sub_eq_zero, hgap]
  constructor
  · intro hsum
    have h1 : (∑ j ∈ L, xl j * zl j) = 0 := by linarith
    have h2 : (∑ j ∈ U, xu j * zu j) = 0 := by linarith
    exact ⟨(Finset.sum_eq_zero_iff_of_nonneg hL_nonneg).mp h1,
      (Finset.sum_eq_zero_iff_of_nonneg hU_nonneg).mp h2⟩
  · rintro ⟨h1, h2⟩
    rw [(Finset.sum_eq_zero_iff_of_nonneg hL_nonneg).mpr h1,
      (Finset.sum_eq_zero_iff_of_nonneg hU_nonneg).mpr h2, add_zero]

/-- When all lower and upper bounds are active (`Finset.univ`), `IsActivePrimalFeasible` coincides
with `IsInternalPrimalFeasible`. -/
@[grind =]
theorem isActivePrimalFeasible_univ_iff {m n : Type*} [Fintype n]
    (A : Matrix m n ℝ) (b : m → ℝ) (l u x xl xu : n → ℝ) :
    IsActivePrimalFeasible Finset.univ Finset.univ A b l u x xl xu ↔
      IsInternalPrimalFeasible A b l u x xl xu := by
  simp only [IsActivePrimalFeasible, IsInternalPrimalFeasible, Finset.mem_univ, forall_true_left,
    forall_and]
  constructor
  · rintro ⟨hAx, ⟨hsub, hxl⟩, ⟨hadd, hxu⟩⟩
    exact ⟨hAx, funext hsub, funext hadd, hxl, hxu⟩
  · rintro ⟨hAx, hsub, hadd, hxl, hxu⟩
    exact ⟨hAx, ⟨congr_fun hsub, hxl⟩, ⟨congr_fun hadd, hxu⟩⟩

/-- When all lower and upper bounds are active (`Finset.univ`), `IsActiveDualFeasible` coincides
with `IsInternalDualFeasible`. -/
@[grind =]
theorem isActiveDualFeasible_univ_iff {m n : Type*} [Fintype m] [Fintype n]
    (A : Matrix m n ℝ) (c : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    IsActiveDualFeasible Finset.univ Finset.univ A c y zl zu ↔
      IsInternalDualFeasible A c y zl zu := by
  simp [IsActiveDualFeasible, IsInternalDualFeasible]

@[simp, grind =]
theorem activeDualObj_univ {m n : Type*} [Fintype m] [Fintype n]
    (b : m → ℝ) (l u : n → ℝ) (y : m → ℝ) (zl zu : n → ℝ) :
    activeDualObj Finset.univ Finset.univ b l u y zl zu = dualObj b l u y zl zu := by
  rfl

/-- Concrete coupled primal–dual witness on `Fin 1 × Fin 2` with strictly proper active sets
`L = {0} ≠ Finset.univ` and `U = {1} ≠ Finset.univ` satisfying `HasNoFreeVars L U`, joint
active primal and dual feasibility, and zero duality gap `activeDualObj = primalObj`. -/
theorem exists_proper_activeSet_primal_dual_witness :
    ∃ (A : Matrix (Fin 1) (Fin 2) ℝ) (b : Fin 1 → ℝ) (c l u : Fin 2 → ℝ)
      (lExt : Fin 2 → WithBot ℝ) (uExt : Fin 2 → WithTop ℝ)
      (x xl xu : Fin 2 → ℝ) (y : Fin 1 → ℝ) (zl zu : Fin 2 → ℝ),
      let L := lowerActiveSet lExt
      let U := upperActiveSet uExt
      L ≠ Finset.univ ∧ U ≠ Finset.univ ∧ HasNoFreeVars L U ∧
      IsActivePrimalFeasible L U A b l u x xl xu ∧
      IsActiveDualFeasible L U A c y zl zu ∧
      activeDualObj L U b l u y zl zu = primalObj c x := by
  let A : Matrix (Fin 1) (Fin 2) ℝ := Matrix.of fun _ _ ↦ (1 : ℝ); let b : Fin 1 → ℝ := ![4]
  let c : Fin 2 → ℝ := ![2, 1]; let l : Fin 2 → ℝ := ![1, 0]; let u : Fin 2 → ℝ := ![0, 3]
  let lExt : Fin 2 → WithBot ℝ := ![((1 : ℝ) : WithBot ℝ), ⊥]
  let uExt : Fin 2 → WithTop ℝ := ![⊤, ((3 : ℝ) : WithTop ℝ)]
  let x : Fin 2 → ℝ := ![1, 3]; let xl : Fin 2 → ℝ := 0; let xu : Fin 2 → ℝ := 0
  let y : Fin 1 → ℝ := ![3 / 2]; let zl : Fin 2 → ℝ := ![1 / 2, 0]
  let zu : Fin 2 → ℝ := ![0, 1 / 2]
  have hp : IsActivePrimalFeasible (lowerActiveSet lExt) (upperActiveSet uExt)
      A b l u x xl xu := by
    refine ⟨?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · ext i; fin_cases i; simp [A, b, x, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; norm_num
    · fin_cases j <;> simp [lExt, l, x, xl] at hj ⊢
    · fin_cases j <;> simp [uExt, u, x, xu] at hj ⊢
  have hd : IsActiveDualFeasible (lowerActiveSet lExt) (upperActiveSet uExt) A c y zl zu := by
    refine ⟨?_, fun j ↦ ?_, fun j ↦ ?_, fun j hj ↦ ?_, fun j hj ↦ ?_⟩
    · ext j; fin_cases j <;> · simp only [Pi.sub_apply, Pi.add_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_one, Matrix.transpose_apply, Matrix.of_apply, A, c, y, zl, zu]; norm_num
    · fin_cases j <;> norm_num [zl]
    · fin_cases j <;> norm_num [zu]
    · fin_cases j <;> simp [lExt, zl] at hj ⊢
    · fin_cases j <;> simp [uExt, zu] at hj ⊢
  refine ⟨A, b, c, l, u, lExt, uExt, x, xl, xu, y, zl, zu, ?_, ?_, ?_, hp, hd, ?_⟩
  · intro h; exact absurd (h ▸ Finset.mem_univ (1 : Fin 2)) (by simp [lExt])
  · intro h; exact absurd (h ▸ Finset.mem_univ (0 : Fin 2)) (by simp [uExt])
  · rw [hasNoFreeVars_iff]; intro j; fin_cases j <;> simp [lExt, uExt]
  · have hgap := primalObj_sub_activeDualObj_eq_of_feasible hp hd
    simp only [xl, xu, Pi.zero_apply, zero_mul, Finset.sum_const_zero, add_zero] at hgap
    exact (sub_eq_zero.mp hgap).symm

end ActiveBounds

end Papers.arxiv_2508_04370
