module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yingxin Zhou, Stefano Cipolla, Phan Tu
   Vuong, "Anderson Accelerated Primal-Dual Hybrid Gradient for solving LP", arXiv:2508.08062,
   https://arxiv.org/abs/2508.08062. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.BoxProjection.ExtendedBox
public import Mathlib.Data.Matrix.ColumnRowPartitioned

/-!
# Box-Constrained Linear Programming Problem Definitions

Core definitions and basic structural API for the box-constrained linear programming problem
(primal, Lagrangian, dual, KKT conditions, primal box, dual cone, and dual bound cone) from
Section 2.1 of Zhou–Cipolla–Vuong, *"Anderson Accelerated Primal-Dual Hybrid Gradient for solving
LP"* (`arXiv:2508.08062`, dated 2026-07-10).

## Main declarations

- `LPBoxProblem`, `dualBoundInterval`, `effLowerPairing`, `effUpperPairing`.
- `LPBoxProblem.IsBoxWellPosed`, `LPBoxProblem.K`, `LPBoxProblem.q`, `LPBoxProblem.primalBox`,
  `LPBoxProblem.dualCone`, `LPBoxProblem.dualBoundCone`.
- `LPBoxProblem.IsPrimalFeasible`, `LPBoxProblem.IsPrimalOptimal`, `LPBoxProblem.lagrangian`,
  `LPBoxProblem.dualObj`, `LPBoxProblem.dualStationary`, `LPBoxProblem.IsDualFeasible`,
  `LPBoxProblem.IsDualOptimal`, `LPBoxProblem.IsKKTSolution`.

## Source correspondence

Anchored to `INFORMS-IJOC-Template.tex` (`arXiv:2508.08062`, dated
2026-07-10), Section 2.1 (`INFORMS-IJOC-Template.tex:241–309`):
- Eq. (2): `LPBoxProblem`, `LPBoxProblem.IsBoxWellPosed`, `LPBoxProblem.primalBox`,
  `LPBoxProblem.IsPrimalFeasible`, `LPBoxProblem.IsPrimalOptimal`.
- Eqs. (3), (4): `effLowerPairing`, `effUpperPairing`,
  `LPBoxProblem.lagrangian`, `LPBoxProblem.dualObj`, `LPBoxProblem.dualStationary`.
- Eqs. (5), (6): `LPBoxProblem.K`, `LPBoxProblem.q`,
  `LPBoxProblem.dualCone`, `dualBoundInterval`, `LPBoxProblem.dualBoundCone`,
  `LPBoxProblem.IsDualFeasible`, `LPBoxProblem.IsDualOptimal`, `LPBoxProblem.IsKKTSolution`.

## Formalization Notes

None.
-/

public section

open Set
open scoped Matrix

namespace Papers.arxiv_2508_08062

/-! ### 1. Box-Constrained LP Structure and Extended Bound Pairings -/

/-- Box-constrained linear programming problem: minimize `cᵀ x` subject to `G x ≥ h`,
`A x = b`, and `l ≤ x ≤ u`, where `l, u : Fin n → EReal` represent extended-real coordinate
bounds. -/
@[ext]
structure LPBoxProblem (m₁ m₂ n : ℕ) where
  /-- Inequality constraint matrix `G ∈ ℝ^{m₁ × n}`. -/
  G : Matrix (Fin m₁) (Fin n) ℝ
  /-- Inequality right-hand side `h ∈ ℝ^{m₁}`. -/
  h : Fin m₁ → ℝ
  /-- Equality constraint matrix `A ∈ ℝ^{m₂ × n}`. -/
  A : Matrix (Fin m₂) (Fin n) ℝ
  /-- Equality right-hand side `b ∈ ℝ^{m₂}`. -/
  b : Fin m₂ → ℝ
  /-- Objective cost vector `c ∈ ℝⁿ`. -/
  c : Fin n → ℝ
  /-- Lower variable bounds `l ∈ (ℝ ∪ {-∞})ⁿ`. -/
  l : Fin n → EReal
  /-- Upper variable bounds `u ∈ (ℝ ∪ {+∞})ⁿ`. -/
  u : Fin n → EReal

/-- Coordinatewise dual bound interval `Λᵢ ⊆ ℝ` associated with extended bounds `(lᵢ, uᵢ)`. -/
def dualBoundInterval (a b : EReal) : Set ℝ :=
  {t : ℝ | (a = ⊥ → t ≤ 0) ∧ (b = ⊤ → 0 ≤ t)}

theorem dualBoundInterval_def (a b : EReal) :
    dualBoundInterval a b = {t : ℝ | (a = ⊥ → t ≤ 0) ∧ (b = ⊤ → 0 ≤ t)} := by rfl

@[simp, grind =]
theorem mem_dualBoundInterval_iff {a b : EReal} {t : ℝ} :
    t ∈ dualBoundInterval a b ↔ (a = ⊥ → t ≤ 0) ∧ (b = ⊤ → 0 ≤ t) := by exact Iff.rfl

@[simp, grind =]
theorem dualBoundInterval_bot_top : dualBoundInterval ⊥ ⊤ = ({0} : Set ℝ) := by
  ext t; simp [le_antisymm_iff]

@[simp, grind =]
theorem dualBoundInterval_bot_of_ne_top {b : EReal} (hb : b ≠ ⊤) :
    dualBoundInterval ⊥ b = Set.Iic (0 : ℝ) := by
  ext t; simp [hb]

@[simp, grind =]
theorem dualBoundInterval_of_ne_bot_top {a : EReal} (ha : a ≠ ⊥) :
    dualBoundInterval a ⊤ = Set.Ici (0 : ℝ) := by
  ext t; simp [ha]

@[simp, grind =]
theorem dualBoundInterval_of_ne_bot_of_ne_top {a b : EReal} (ha : a ≠ ⊥) (hb : b ≠ ⊤) :
    dualBoundInterval a b = (Set.univ : Set ℝ) := by
  ext t; simp [ha, hb]

/-- Piecewise four-case formula for `dualBoundInterval a b`. -/
theorem dualBoundInterval_eq_ite (a b : EReal) :
    dualBoundInterval a b =
      by
        classical
        exact if a = ⊥ then (if b = ⊤ then {0} else Set.Iic 0)
          else (if b = ⊤ then Set.Ici 0 else Set.univ) := by
  classical
  by_cases ha : a = ⊥ <;> by_cases hb : b = ⊤ <;> simp [ha, hb]

/-- Zero always belongs to `dualBoundInterval a b`. -/
theorem zero_mem_dualBoundInterval (a b : EReal) : (0 : ℝ) ∈ dualBoundInterval a b := by
  simp

/-- Guarded lower-bound pairing `∑ i, (l i).toReal * lamPlus i`, vanishing on coordinates with
`l i = ⊥`. -/
def effLowerPairing {n : ℕ} (l : Fin n → EReal) (lamPlus : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (l i).toReal * lamPlus i

theorem effLowerPairing_def {n : ℕ} (l : Fin n → EReal) (lamPlus : Fin n → ℝ) :
    effLowerPairing l lamPlus = ∑ i : Fin n, (l i).toReal * lamPlus i := by rfl

@[simp, grind =]
theorem effLowerPairing_eq_sum {n : ℕ} (l : Fin n → EReal) (lamPlus : Fin n → ℝ) :
    effLowerPairing l lamPlus = ∑ i : Fin n, (l i).toReal * lamPlus i := by rfl

/-- Guarded upper-bound pairing `∑ i, (u i).toReal * lamMinus i`, vanishing on coordinates with
`u i = ⊤`. -/
def effUpperPairing {n : ℕ} (u : Fin n → EReal) (lamMinus : Fin n → ℝ) : ℝ :=
  ∑ i : Fin n, (u i).toReal * lamMinus i

theorem effUpperPairing_def {n : ℕ} (u : Fin n → EReal) (lamMinus : Fin n → ℝ) :
    effUpperPairing u lamMinus = ∑ i : Fin n, (u i).toReal * lamMinus i := by rfl

@[simp, grind =]
theorem effUpperPairing_eq_sum {n : ℕ} (u : Fin n → EReal) (lamMinus : Fin n → ℝ) :
    effUpperPairing u lamMinus = ∑ i : Fin n, (u i).toReal * lamMinus i := by rfl

namespace LPBoxProblem

/-! ### 2. Stacked Operators, Boxes, and Cones -/

section DerivedObjects

variable {m₁ m₂ n : ℕ} (P : LPBoxProblem m₁ m₂ n)

/-- Well-posedness of the extended-real box bounds `P.l` and `P.u`: `l i ≤ u i`, `l i ≠ ⊤`,
and `u i ≠ ⊥` for every coordinate `i`. -/
def IsBoxWellPosed : Prop :=
  BoxProjection.IsExtendedBox P.l P.u

theorem isBoxWellPosed_def : P.IsBoxWellPosed = BoxProjection.IsExtendedBox P.l P.u := by rfl

@[simp, grind =]
theorem isBoxWellPosed_iff :
    P.IsBoxWellPosed ↔ BoxProjection.IsExtendedBox P.l P.u := by exact Iff.rfl

/-- Stacked constraint matrix `K := [G; A]` (`Matrix.fromRows P.G P.A`). -/
def K : Matrix (Fin m₁ ⊕ Fin m₂) (Fin n) ℝ :=
  Matrix.fromRows P.G P.A

theorem K_def : P.K = Matrix.fromRows P.G P.A := by rfl

@[simp, grind =]
theorem K_apply_inl (i : Fin m₁) (j : Fin n) : P.K (.inl i) j = P.G i j := by rfl

@[simp, grind =]
theorem K_apply_inr (i : Fin m₂) (j : Fin n) : P.K (.inr i) j = P.A i j := by rfl

@[simp]
theorem K_mulVec_inl (x : Fin n → ℝ) (i : Fin m₁) : (P.K *ᵥ x) (.inl i) = (P.G *ᵥ x) i := by rfl

@[simp]
theorem K_mulVec_inr (x : Fin n → ℝ) (i : Fin m₂) : (P.K *ᵥ x) (.inr i) = (P.A *ᵥ x) i := by rfl

/-- Action of `P.Kᵀ` splits into `P.Gᵀ *ᵥ (y ∘ .inl) + P.Aᵀ *ᵥ (y ∘ .inr)`. -/
theorem K_transpose_mulVec (y : Fin m₁ ⊕ Fin m₂ → ℝ) :
    P.Kᵀ *ᵥ y = P.Gᵀ *ᵥ (fun i ↦ y (.inl i)) + P.Aᵀ *ᵥ (fun i ↦ y (.inr i)) := by
  ext j
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply,
    Fintype.sum_sum_type, K_apply_inl, K_apply_inr]

/-- Stacked right-hand side vector `q := [h; b]` (`Sum.elim P.h P.b`). -/
def q : Fin m₁ ⊕ Fin m₂ → ℝ :=
  Sum.elim P.h P.b

theorem q_def : P.q = Sum.elim P.h P.b := by rfl

@[simp, grind =]
theorem q_inl (i : Fin m₁) : P.q (.inl i) = P.h i := by rfl

@[simp, grind =]
theorem q_inr (i : Fin m₂) : P.q (.inr i) = P.b i := by rfl

/-- Inner product splitting `P.q ⬝ᵥ y = P.h ⬝ᵥ (y ∘ .inl) + P.b ⬝ᵥ (y ∘ .inr)`. -/
theorem q_dotProduct (y : Fin m₁ ⊕ Fin m₂ → ℝ) :
    P.q ⬝ᵥ y = P.h ⬝ᵥ (fun i ↦ y (.inl i)) + P.b ⬝ᵥ (fun i ↦ y (.inr i)) := by
  simp only [dotProduct, Fintype.sum_sum_type, q_inl, q_inr]

/-- Primal variable constraint box `X = {x ∈ ℝⁿ | l ≤ x ≤ u}` as an extended hyperrectangle in
`EuclideanSpace ℝ (Fin n)`. -/
def primalBox : Set (EuclideanSpace ℝ (Fin n)) :=
  BoxProjection.extendedBox P.l P.u

theorem primalBox_def : P.primalBox = BoxProjection.extendedBox P.l P.u := by rfl

@[simp, grind =]
theorem mem_primalBox_iff {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ P.primalBox ↔ ∀ i, x i ∈ BoxProjection.extendedScalarInterval (P.l i) (P.u i) :=
  Iff.rfl

/-- Convexity of `P.primalBox`. -/
theorem convex_primalBox : Convex ℝ P.primalBox :=
  BoxProjection.convex_extendedBox P.l P.u

/-- Closedness of `P.primalBox`. -/
theorem isClosed_primalBox : IsClosed P.primalBox :=
  BoxProjection.isClosed_extendedBox P.l P.u

/-- Completeness of `P.primalBox`. -/
theorem isComplete_primalBox : IsComplete P.primalBox :=
  BoxProjection.isComplete_extendedBox P.l P.u

/-- `P.primalBox` is nonempty if and only if `P.IsBoxWellPosed`. -/
theorem nonempty_primalBox_iff : P.primalBox.Nonempty ↔ P.IsBoxWellPosed :=
  BoxProjection.nonempty_extendedBox_iff

/-- Dual cone `Y := ℝ₊^{m₁} × ℝ^{m₂}` in `EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)`. -/
def dualCone (_P : LPBoxProblem m₁ m₂ n) : Set (EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) :=
  {y | ∀ i : Fin m₁, 0 ≤ y (.inl i)}

theorem dualCone_def : P.dualCone = {y | ∀ i : Fin m₁, 0 ≤ y (.inl i)} := by rfl

@[simp, grind =]
theorem mem_dualCone_iff {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} :
    y ∈ P.dualCone ↔ ∀ i : Fin m₁, 0 ≤ y (.inl i) := by exact Iff.rfl

/-- Nonemptiness of `P.dualCone` (witnessed by `0`). -/
theorem nonempty_dualCone : P.dualCone.Nonempty :=
  ⟨0, fun _ ↦ le_rfl⟩

/-- Convexity of `P.dualCone`. -/
theorem convex_dualCone : Convex ℝ P.dualCone := by
  intro y₁ hy₁ y₂ hy₂ a b ha hb _ i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  exact add_nonneg (mul_nonneg ha (hy₁ i)) (mul_nonneg hb (hy₂ i))

/-- Closedness of `P.dualCone`. -/
theorem isClosed_dualCone : IsClosed P.dualCone := by
  have heq : P.dualCone =
      ⋂ i : Fin m₁, {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂) | 0 ≤ y (.inl i)} := by
    ext y; simp
  rw [heq]
  exact isClosed_iInter fun i ↦
    isClosed_le continuous_const
      (PiLp.continuous_apply 2 (fun _ : Fin m₁ ⊕ Fin m₂ ↦ ℝ) (Sum.inl i))

/-- Completeness of `P.dualCone`. -/
theorem isComplete_dualCone : IsComplete P.dualCone :=
  P.isClosed_dualCone.isComplete

/-- Dual bound multiplier cone `Λ = Λ₁ × ⋯ × Λₙ` in `EuclideanSpace ℝ (Fin n)`. -/
def dualBoundCone : Set (EuclideanSpace ℝ (Fin n)) :=
  {lam | ∀ i : Fin n, lam i ∈ dualBoundInterval (P.l i) (P.u i)}

theorem dualBoundCone_def :
    P.dualBoundCone = {lam | ∀ i : Fin n, lam i ∈ dualBoundInterval (P.l i) (P.u i)} := by rfl

@[simp, grind =]
theorem mem_dualBoundCone_iff {lam : EuclideanSpace ℝ (Fin n)} :
    lam ∈ P.dualBoundCone ↔
      ∀ i : Fin n, lam i ∈ dualBoundInterval (P.l i) (P.u i) := by exact Iff.rfl

/-- Explicit four-case membership characterization of `P.dualBoundCone`. -/
theorem mem_dualBoundCone_iff_cases {lam : EuclideanSpace ℝ (Fin n)} :
    lam ∈ P.dualBoundCone ↔
      ∀ i : Fin n,
        (P.l i = ⊥ ∧ P.u i = ⊤ → lam i = 0) ∧
        (P.l i = ⊥ ∧ P.u i ≠ ⊤ → lam i ≤ 0) ∧
        (P.l i ≠ ⊥ ∧ P.u i = ⊤ → 0 ≤ lam i) ∧
        (P.l i ≠ ⊥ ∧ P.u i ≠ ⊤ → True) := by
  rw [mem_dualBoundCone_iff]
  refine forall_congr' fun i ↦ ?_
  by_cases hl : P.l i = ⊥ <;> by_cases hu : P.u i = ⊤ <;> simp [hl, hu, le_antisymm_iff]

/-- Nonemptiness of `P.dualBoundCone` (witnessed by `0`). -/
theorem nonempty_dualBoundCone : P.dualBoundCone.Nonempty :=
  ⟨0, fun i ↦ by simp⟩

/-- Convexity of `P.dualBoundCone`. -/
theorem convex_dualBoundCone : Convex ℝ P.dualBoundCone := by
  intro lam₁ h₁ lam₂ h₂ a b ha hb _ i
  rw [mem_dualBoundInterval_iff]
  have h1i := mem_dualBoundInterval_iff.mp (h₁ i)
  have h2i := mem_dualBoundInterval_iff.mp (h₂ i)
  change (P.l i = ⊥ → a * lam₁ i + b * lam₂ i ≤ 0) ∧
    (P.u i = ⊤ → 0 ≤ a * lam₁ i + b * lam₂ i)
  refine ⟨fun hl ↦ ?_, fun hu ↦ ?_⟩
  · exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos ha (h1i.1 hl))
      (mul_nonpos_of_nonneg_of_nonpos hb (h2i.1 hl))
  · exact add_nonneg (mul_nonneg ha (h1i.2 hu)) (mul_nonneg hb (h2i.2 hu))

/-- Closedness of `P.dualBoundCone`. -/
theorem isClosed_dualBoundCone : IsClosed P.dualBoundCone := by
  have heq : P.dualBoundCone =
      ⋂ i : Fin n,
        (if P.l i = ⊥ then {lam : EuclideanSpace ℝ (Fin n) | lam i ≤ 0} else Set.univ) ∩
        (if P.u i = ⊤ then {lam : EuclideanSpace ℝ (Fin n) | 0 ≤ lam i} else Set.univ) := by
    ext lam
    simp only [mem_dualBoundCone_iff, mem_dualBoundInterval_iff, Set.mem_iInter, Set.mem_inter_iff]
    refine forall_congr' fun i ↦ ?_
    by_cases hl : P.l i = ⊥ <;> by_cases hu : P.u i = ⊤ <;> simp [hl, hu]
  rw [heq]
  refine isClosed_iInter fun i ↦ IsClosed.inter ?_ ?_
  · split_ifs
    · exact isClosed_le (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i) continuous_const
    · exact isClosed_univ
  · split_ifs
    · exact isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ ↦ ℝ) i)
    · exact isClosed_univ

/-- Completeness of `P.dualBoundCone`. -/
theorem isComplete_dualBoundCone : IsComplete P.dualBoundCone :=
  P.isClosed_dualBoundCone.isComplete

end DerivedObjects

/-! ### 3. Primal, Dual, Lagrangian, and KKT Predicates -/

section PrimalDualDefs

variable {m₁ m₂ n : ℕ} (P : LPBoxProblem m₁ m₂ n)

/-- Primal feasibility for a box-constrained LP: `P.h ≤ P.G *ᵥ x.ofLp`, `P.A *ᵥ x.ofLp = P.b`,
and `x ∈ P.primalBox`. -/
def IsPrimalFeasible (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i : Fin m₁, P.h i ≤ (P.G *ᵥ x.ofLp) i) ∧ P.A *ᵥ x.ofLp = P.b ∧ x ∈ P.primalBox

theorem isPrimalFeasible_def (x : EuclideanSpace ℝ (Fin n)) :
    P.IsPrimalFeasible x =
      ((∀ i : Fin m₁, P.h i ≤ (P.G *ᵥ x.ofLp) i) ∧ P.A *ᵥ x.ofLp = P.b ∧ x ∈ P.primalBox) := by
  rfl

@[simp, grind =]
theorem isPrimalFeasible_iff {x : EuclideanSpace ℝ (Fin n)} :
    P.IsPrimalFeasible x ↔
      (∀ i : Fin m₁, P.h i ≤ (P.G *ᵥ x.ofLp) i) ∧ P.A *ᵥ x.ofLp = P.b ∧ x ∈ P.primalBox := by
  exact Iff.rfl

theorem IsPrimalFeasible.ge_h {P : LPBoxProblem m₁ m₂ n} {x : EuclideanSpace ℝ (Fin n)}
    (hx : P.IsPrimalFeasible x) (i : Fin m₁) : P.h i ≤ (P.G *ᵥ x.ofLp) i := hx.1 i

theorem IsPrimalFeasible.A_mulVec_eq {P : LPBoxProblem m₁ m₂ n} {x : EuclideanSpace ℝ (Fin n)}
    (hx : P.IsPrimalFeasible x) : P.A *ᵥ x.ofLp = P.b := hx.2.1

theorem IsPrimalFeasible.mem_primalBox {P : LPBoxProblem m₁ m₂ n} {x : EuclideanSpace ℝ (Fin n)}
    (hx : P.IsPrimalFeasible x) : x ∈ P.primalBox := hx.2.2

/-- Primal optimality for a box-constrained LP: `x` is primal feasible and minimizes
`P.c ⬝ᵥ x.ofLp` over all primal feasible points. -/
def IsPrimalOptimal (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  P.IsPrimalFeasible x ∧ ∀ x' : EuclideanSpace ℝ (Fin n),
    P.IsPrimalFeasible x' → P.c ⬝ᵥ x.ofLp ≤ P.c ⬝ᵥ x'.ofLp

theorem isPrimalOptimal_def (x : EuclideanSpace ℝ (Fin n)) :
    P.IsPrimalOptimal x =
      (P.IsPrimalFeasible x ∧ ∀ x' : EuclideanSpace ℝ (Fin n),
        P.IsPrimalFeasible x' → P.c ⬝ᵥ x.ofLp ≤ P.c ⬝ᵥ x'.ofLp) := by rfl

@[simp, grind =]
theorem isPrimalOptimal_iff {x : EuclideanSpace ℝ (Fin n)} :
    P.IsPrimalOptimal x ↔
      P.IsPrimalFeasible x ∧ ∀ x' : EuclideanSpace ℝ (Fin n),
        P.IsPrimalFeasible x' → P.c ⬝ᵥ x.ofLp ≤ P.c ⬝ᵥ x'.ofLp := by exact Iff.rfl

/-- Primal–dual Lagrangian of a box-constrained LP problem, with guarded extended-bound
pairings `effLowerPairing` and `effUpperPairing`. -/
def lagrangian (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (lamPlus lamMinus : Fin n → ℝ) : ℝ :=
  P.c ⬝ᵥ x.ofLp +
    (fun i ↦ y (.inl i)) ⬝ᵥ (P.h - P.G *ᵥ x.ofLp) +
    (fun i ↦ y (.inr i)) ⬝ᵥ (P.b - P.A *ᵥ x.ofLp) +
    (lamMinus ⬝ᵥ x.ofLp - effUpperPairing P.u lamMinus) +
    (effLowerPairing P.l lamPlus - lamPlus ⬝ᵥ x.ofLp)

theorem lagrangian_def (x : EuclideanSpace ℝ (Fin n)) (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (lamPlus lamMinus : Fin n → ℝ) :
    P.lagrangian x y lamPlus lamMinus =
      P.c ⬝ᵥ x.ofLp +
        (fun i ↦ y (.inl i)) ⬝ᵥ (P.h - P.G *ᵥ x.ofLp) +
        (fun i ↦ y (.inr i)) ⬝ᵥ (P.b - P.A *ᵥ x.ofLp) +
        (lamMinus ⬝ᵥ x.ofLp - effUpperPairing P.u lamMinus) +
        (effLowerPairing P.l lamPlus - lamPlus ⬝ᵥ x.ofLp) := by rfl

/-- Dual objective functional of a box-constrained LP problem:
`P.q ⬝ᵥ y.ofLp + effLowerPairing P.l lamPlus - effUpperPairing P.u lamMinus`. -/
def dualObj (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (lamPlus lamMinus : Fin n → ℝ) : ℝ :=
  P.q ⬝ᵥ y.ofLp + effLowerPairing P.l lamPlus - effUpperPairing P.u lamMinus

theorem dualObj_def (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (lamPlus lamMinus : Fin n → ℝ) :
    P.dualObj y lamPlus lamMinus =
      P.q ⬝ᵥ y.ofLp + effLowerPairing P.l lamPlus - effUpperPairing P.u lamMinus := by rfl

/-- Dual stationarity condition `c - Kᵀ y + λ⁻ - λ⁺ = 0` ensuring finite dual function
value. -/
def dualStationary (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (lamPlus lamMinus : Fin n → ℝ) : Prop :=
  P.c - P.Kᵀ *ᵥ y.ofLp + lamMinus - lamPlus = 0

theorem dualStationary_def (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (lamPlus lamMinus : Fin n → ℝ) :
    P.dualStationary y lamPlus lamMinus =
      (P.c - P.Kᵀ *ᵥ y.ofLp + lamMinus - lamPlus = 0) := by rfl

theorem dualStationary_iff {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {lamPlus lamMinus : Fin n → ℝ} :
    P.dualStationary y lamPlus lamMinus ↔ P.c - P.Kᵀ *ᵥ y.ofLp = lamPlus - lamMinus := by
  rw [dualStationary_def]
  constructor
  · intro h
    ext j
    have hj := congrFun h j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hj ⊢
    linarith
  · intro h
    ext j
    have hj := congrFun h j
    simp only [Pi.sub_apply, Pi.add_apply, Pi.zero_apply] at hj ⊢
    linarith

/-- Dual feasibility for a box-constrained LP: `y ∈ P.dualCone`, nonnegativity of `lamPlus` and
`lamMinus`, zero multipliers on infinite bounds, stationarity `c - Kᵀ y = lamPlus - lamMinus`,
and `WithLp.toLp 2 (lamPlus - lamMinus) ∈ P.dualBoundCone`. -/
def IsDualFeasible (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (lamPlus lamMinus : Fin n → ℝ) : Prop :=
  y ∈ P.dualCone ∧
    (∀ i : Fin n, 0 ≤ lamPlus i ∧ 0 ≤ lamMinus i) ∧
    (∀ i : Fin n, P.l i = ⊥ → lamPlus i = 0) ∧
    (∀ i : Fin n, P.u i = ⊤ → lamMinus i = 0) ∧
    P.c - P.Kᵀ *ᵥ y.ofLp = lamPlus - lamMinus ∧
    WithLp.toLp 2 (lamPlus - lamMinus) ∈ P.dualBoundCone

theorem isDualFeasible_def (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (lamPlus lamMinus : Fin n → ℝ) :
    P.IsDualFeasible y lamPlus lamMinus =
      (y ∈ P.dualCone ∧
        (∀ i : Fin n, 0 ≤ lamPlus i ∧ 0 ≤ lamMinus i) ∧
        (∀ i : Fin n, P.l i = ⊥ → lamPlus i = 0) ∧
        (∀ i : Fin n, P.u i = ⊤ → lamMinus i = 0) ∧
        P.c - P.Kᵀ *ᵥ y.ofLp = lamPlus - lamMinus ∧
        WithLp.toLp 2 (lamPlus - lamMinus) ∈ P.dualBoundCone) := by rfl

@[simp, grind =]
theorem isDualFeasible_iff {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {lamPlus lamMinus : Fin n → ℝ} :
    P.IsDualFeasible y lamPlus lamMinus ↔
      y ∈ P.dualCone ∧
        (∀ i : Fin n, 0 ≤ lamPlus i ∧ 0 ≤ lamMinus i) ∧
        (∀ i : Fin n, P.l i = ⊥ → lamPlus i = 0) ∧
        (∀ i : Fin n, P.u i = ⊤ → lamMinus i = 0) ∧
        P.c - P.Kᵀ *ᵥ y.ofLp = lamPlus - lamMinus ∧
        WithLp.toLp 2 (lamPlus - lamMinus) ∈ P.dualBoundCone := by exact Iff.rfl

/-- Convenience constructor for `P.IsDualFeasible` deriving `dualBoundCone` membership
automatically from nonnegativity and infinite-bound vanishing. -/
theorem IsDualFeasible.mk' {P : LPBoxProblem m₁ m₂ n}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {lamPlus lamMinus : Fin n → ℝ}
    (hy : y ∈ P.dualCone) (hnn : ∀ i : Fin n, 0 ≤ lamPlus i ∧ 0 ≤ lamMinus i)
    (hl : ∀ i : Fin n, P.l i = ⊥ → lamPlus i = 0)
    (hu : ∀ i : Fin n, P.u i = ⊤ → lamMinus i = 0)
    (hstat : P.c - P.Kᵀ *ᵥ y.ofLp = lamPlus - lamMinus) :
    P.IsDualFeasible y lamPlus lamMinus := by
  refine ⟨hy, hnn, hl, hu, hstat, fun i ↦ ?_⟩
  rw [mem_dualBoundInterval_iff]
  change (P.l i = ⊥ → lamPlus i - lamMinus i ≤ 0) ∧ (P.u i = ⊤ → 0 ≤ lamPlus i - lamMinus i)
  refine ⟨fun hli ↦ ?_, fun hui ↦ ?_⟩
  · rw [hl i hli, zero_sub]; linarith [(hnn i).2]
  · rw [hu i hui, sub_zero]; exact (hnn i).1

theorem IsDualFeasible.mem_dualCone {P : LPBoxProblem m₁ m₂ n}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {lamPlus lamMinus : Fin n → ℝ}
    (h : P.IsDualFeasible y lamPlus lamMinus) : y ∈ P.dualCone := h.1

theorem IsDualFeasible.lamPlus_nonneg {P : LPBoxProblem m₁ m₂ n}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {lamPlus lamMinus : Fin n → ℝ}
    (h : P.IsDualFeasible y lamPlus lamMinus) (i : Fin n) : 0 ≤ lamPlus i := (h.2.1 i).1

theorem IsDualFeasible.lamMinus_nonneg {P : LPBoxProblem m₁ m₂ n}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {lamPlus lamMinus : Fin n → ℝ}
    (h : P.IsDualFeasible y lamPlus lamMinus) (i : Fin n) : 0 ≤ lamMinus i := (h.2.1 i).2

theorem IsDualFeasible.lamPlus_eq_zero_of_eq_bot {P : LPBoxProblem m₁ m₂ n}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {lamPlus lamMinus : Fin n → ℝ}
    (h : P.IsDualFeasible y lamPlus lamMinus) {i : Fin n} (hi : P.l i = ⊥) :
    lamPlus i = 0 := h.2.2.1 i hi

theorem IsDualFeasible.lamMinus_eq_zero_of_eq_top {P : LPBoxProblem m₁ m₂ n}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {lamPlus lamMinus : Fin n → ℝ}
    (h : P.IsDualFeasible y lamPlus lamMinus) {i : Fin n} (hi : P.u i = ⊤) :
    lamMinus i = 0 := h.2.2.2.1 i hi

theorem IsDualFeasible.transpose_mulVec_sub_eq {P : LPBoxProblem m₁ m₂ n}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {lamPlus lamMinus : Fin n → ℝ}
    (h : P.IsDualFeasible y lamPlus lamMinus) :
    P.c - P.Kᵀ *ᵥ y.ofLp = lamPlus - lamMinus := h.2.2.2.2.1

theorem IsDualFeasible.mem_dualBoundCone {P : LPBoxProblem m₁ m₂ n}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {lamPlus lamMinus : Fin n → ℝ}
    (h : P.IsDualFeasible y lamPlus lamMinus) :
    WithLp.toLp 2 (lamPlus - lamMinus) ∈ P.dualBoundCone := h.2.2.2.2.2

theorem IsDualFeasible.dualStationary {P : LPBoxProblem m₁ m₂ n}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {lamPlus lamMinus : Fin n → ℝ}
    (h : P.IsDualFeasible y lamPlus lamMinus) :
    P.dualStationary y lamPlus lamMinus :=
  P.dualStationary_iff.mpr h.transpose_mulVec_sub_eq

/-- Dual optimality for a box-constrained LP: `(y, lamPlus, lamMinus)` is dual feasible and
maximizes `P.dualObj` over all dual feasible triples. -/
def IsDualOptimal (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (lamPlus lamMinus : Fin n → ℝ) : Prop :=
  P.IsDualFeasible y lamPlus lamMinus ∧
    ∀ (y' : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (lp' lm' : Fin n → ℝ),
      P.IsDualFeasible y' lp' lm' →
        P.dualObj y' lp' lm' ≤ P.dualObj y lamPlus lamMinus

theorem isDualOptimal_def (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂))
    (lamPlus lamMinus : Fin n → ℝ) :
    P.IsDualOptimal y lamPlus lamMinus =
      (P.IsDualFeasible y lamPlus lamMinus ∧
        ∀ (y' : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (lp' lm' : Fin n → ℝ),
          P.IsDualFeasible y' lp' lm' →
            P.dualObj y' lp' lm' ≤ P.dualObj y lamPlus lamMinus) := by rfl

@[simp, grind =]
theorem isDualOptimal_iff {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {lamPlus lamMinus : Fin n → ℝ} :
    P.IsDualOptimal y lamPlus lamMinus ↔
      P.IsDualFeasible y lamPlus lamMinus ∧
        ∀ (y' : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (lp' lm' : Fin n → ℝ),
          P.IsDualFeasible y' lp' lm' →
            P.dualObj y' lp' lm' ≤ P.dualObj y lamPlus lamMinus := by exact Iff.rfl

/-- Karush–Kuhn–Tucker optimality conditions for a box-constrained LP: primal feasibility,
dual feasibility, and complementary slackness for inequality and finite variable-bound
constraints. -/
def IsKKTSolution (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (lamPlus lamMinus : Fin n → ℝ) : Prop :=
  P.IsPrimalFeasible x ∧
    P.IsDualFeasible y lamPlus lamMinus ∧
    (∀ i : Fin m₁, y (.inl i) * ((P.G *ᵥ x.ofLp) i - P.h i) = 0) ∧
    (∀ i : Fin n, P.l i ≠ ⊥ → lamPlus i * (x i - (P.l i).toReal) = 0) ∧
    (∀ i : Fin n, P.u i ≠ ⊤ → lamMinus i * ((P.u i).toReal - x i) = 0)

theorem isKKTSolution_def (x : EuclideanSpace ℝ (Fin n))
    (y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)) (lamPlus lamMinus : Fin n → ℝ) :
    P.IsKKTSolution x y lamPlus lamMinus =
      (P.IsPrimalFeasible x ∧
        P.IsDualFeasible y lamPlus lamMinus ∧
        (∀ i : Fin m₁, y (.inl i) * ((P.G *ᵥ x.ofLp) i - P.h i) = 0) ∧
        (∀ i : Fin n, P.l i ≠ ⊥ → lamPlus i * (x i - (P.l i).toReal) = 0) ∧
        (∀ i : Fin n, P.u i ≠ ⊤ → lamMinus i * ((P.u i).toReal - x i) = 0)) := by rfl

@[simp, grind =]
theorem isKKTSolution_iff {x : EuclideanSpace ℝ (Fin n)}
    {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)} {lamPlus lamMinus : Fin n → ℝ} :
    P.IsKKTSolution x y lamPlus lamMinus ↔
      P.IsPrimalFeasible x ∧
        P.IsDualFeasible y lamPlus lamMinus ∧
        (∀ i : Fin m₁, y (.inl i) * ((P.G *ᵥ x.ofLp) i - P.h i) = 0) ∧
        (∀ i : Fin n, P.l i ≠ ⊥ → lamPlus i * (x i - (P.l i).toReal) = 0) ∧
        (∀ i : Fin n, P.u i ≠ ⊤ → lamMinus i * ((P.u i).toReal - x i) = 0) := by exact Iff.rfl

theorem IsKKTSolution.isPrimalFeasible {P : LPBoxProblem m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {lamPlus lamMinus : Fin n → ℝ} (h : P.IsKKTSolution x y lamPlus lamMinus) :
    P.IsPrimalFeasible x := h.1

theorem IsKKTSolution.isDualFeasible {P : LPBoxProblem m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {lamPlus lamMinus : Fin n → ℝ} (h : P.IsKKTSolution x y lamPlus lamMinus) :
    P.IsDualFeasible y lamPlus lamMinus := h.2.1

theorem IsKKTSolution.compSlack_ineq {P : LPBoxProblem m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {lamPlus lamMinus : Fin n → ℝ} (h : P.IsKKTSolution x y lamPlus lamMinus) (i : Fin m₁) :
    y (.inl i) * ((P.G *ᵥ x.ofLp) i - P.h i) = 0 := h.2.2.1 i

theorem IsKKTSolution.compSlack_lower {P : LPBoxProblem m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {lamPlus lamMinus : Fin n → ℝ} (h : P.IsKKTSolution x y lamPlus lamMinus)
    {i : Fin n} (hi : P.l i ≠ ⊥) :
    lamPlus i * (x i - (P.l i).toReal) = 0 := h.2.2.2.1 i hi

theorem IsKKTSolution.compSlack_upper {P : LPBoxProblem m₁ m₂ n}
    {x : EuclideanSpace ℝ (Fin n)} {y : EuclideanSpace ℝ (Fin m₁ ⊕ Fin m₂)}
    {lamPlus lamMinus : Fin n → ℝ} (h : P.IsKKTSolution x y lamPlus lamMinus)
    {i : Fin n} (hi : P.u i ≠ ⊤) :
    lamMinus i * ((P.u i).toReal - x i) = 0 := h.2.2.2.2 i hi

end PrimalDualDefs

end LPBoxProblem

end Papers.arxiv_2508_08062

end
