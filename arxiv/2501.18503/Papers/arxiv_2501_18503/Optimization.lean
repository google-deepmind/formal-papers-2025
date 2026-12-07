module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yulan Zhang, Kamil A. Khan, "New
   complementarity formulations for root-finding and optimization of piecewise-affine functions
   in abs-normal form", arXiv:2501.18503, https://arxiv.org/abs/2501.18503v1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Basic
public import Papers.arxiv_2501_18503.Defs

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# LPCC and Big-M MILP Formulations for Global Optimization in Abs-Normal Form

This module formalizes the global optimization reformulations for scalar-valued piecewise-affine
functions `f : (Fin n → ℝ) → ℝ` (`m = 1`) in abs-normal form:

1. **LPCC equivalence**: `AbsNormalForm.IsLPCCFeasible`, `AbsNormalForm.IsLPCCSolution`, and
   `AbsNormalForm.isMinOn_iff_isLPCCSolution` showing that `x* : Fin n → ℝ` is a global minimum
   of `x ↦ A.f x 0` if and only if there exists `w* : Fin s → ℝ` such that `(x*, w*)` solves
   the linear program with complementarity constraints (LPCC).
2. **Big-M MILP reformulation and attainment boundary**: `AbsNormalForm.IsMILPFeasible`,
   `AbsNormalForm.IsMILPSolution`, the forward direction
   `AbsNormalForm.exists_isMILPSolution_of_isMinOn`, the sharp repaired equivalence
   `AbsNormalForm.isMinOn_iff_exists_isMILPSolution_of_exists_min` (assuming `f` attains a global
   minimum), and the counterexample `negAbsANF` (`f(x) = -|x|`, `μ = 1`) illustrating that
   without global-minimum attainment the big-M bound on LPCC solutions holds vacuously while the
   MILP still admits an optimal solution.

## Main declarations

- `Papers.arxiv_2501_18503.AbsNormalForm.objVal`, `AbsNormalForm.IsLPCCFeasible`,
  `AbsNormalForm.IsLPCCSolution`, `AbsNormalForm.isMinOn_iff_isLPCCSolution`.
- `Papers.arxiv_2501_18503.AbsNormalForm.IsMILPFeasible`, `AbsNormalForm.IsMILPSolution`,
  `AbsNormalForm.exists_isMILPSolution_of_isMinOn`,
  `AbsNormalForm.isMinOn_iff_exists_isMILPSolution_of_exists_min`.
- `Papers.arxiv_2501_18503.negAbsANF`, `Papers.arxiv_2501_18503.negAbsANF_no_global_min`,
  `Papers.arxiv_2501_18503.negAbsANF_isMILPSolution`,
  `Papers.arxiv_2501_18503.negAbsANF_counterexample`.

## Source correspondence

- `main.tex` (`arXiv:2501.18503v1`), Section 4.1:
  - Theorem 2, Equation (8) (`main.tex:580-592`): `AbsNormalForm.IsLPCCFeasible`,
    `AbsNormalForm.IsLPCCSolution`, `AbsNormalForm.isMinOn_iff_isLPCCSolution`.
  - Corollary 4.1, Equation (9) (`main.tex:652-668`): `AbsNormalForm.IsMILPFeasible`,
    `AbsNormalForm.IsMILPSolution`, `AbsNormalForm.exists_isMILPSolution_of_isMinOn`,
    `AbsNormalForm.isMinOn_iff_exists_isMILPSolution_of_exists_min`, `negAbsANF`.

## Formalization Notes

- In Corollary 4.1 (`main.tex:652-668`), the reverse implication ("if `(x*, w*, y*)` solves the
  MILP, then `x*` is a global minimum of `f`") requires assuming that `f` possesses a global
  minimum (which the authors check via Equation (11) in Section 5); otherwise `f(x) = -|x|`
  with `μ = 1` has no LPCC solutions (making the `μ`-bound hypothesis hold vacuously) yet the
  MILP admits the optimal solution `(-1, 1, 1)`. See `README.md#formalization-notes`.
-/

public section

open Matrix Set

namespace Papers.arxiv_2501_18503

namespace AbsNormalForm

/-! ### LPCC formulation for global optimization -/

section LPCC

variable {n s : ℕ} (A : AbsNormalForm n 1 s)

/-- Linear objective function `b̃ + J̃ x + Ỹ w` of the LPCC and MILP formulations (`m = 1`). -/
noncomputable def objVal (x : Fin n → ℝ) (w : Fin s → ℝ) : ℝ :=
  (A.tildeB + A.tildeJ *ᵥ x + A.tildeY *ᵥ w) 0

theorem objVal_def (x : Fin n → ℝ) (w : Fin s → ℝ) :
    A.objVal x w = (A.tildeB + A.tildeJ *ᵥ x + A.tildeY *ᵥ w) 0 := by rfl

/-- Feasibility of `(x, w)` in the LPCC `0 ≤ w ⊥ c̃ + Z̃ x + L̃ w ≥ 0`. -/
def IsLPCCFeasible (x : Fin n → ℝ) (w : Fin s → ℝ) : Prop :=
  Complementarity.IsNCPSolution (fun v ↦ A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ v) w

theorem isLPCCFeasible_def (x : Fin n → ℝ) (w : Fin s → ℝ) :
    A.IsLPCCFeasible x w ↔
      Complementarity.IsNCPSolution (fun v ↦ A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ v) w := by
  exact Iff.rfl

/-- Global optimality of `(x*, w*)` in the LPCC. -/
def IsLPCCSolution (xStar : Fin n → ℝ) (wStar : Fin s → ℝ) : Prop :=
  A.IsLPCCFeasible xStar wStar ∧
    ∀ (x : Fin n → ℝ) (w : Fin s → ℝ),
      A.IsLPCCFeasible x w → A.objVal xStar wStar ≤ A.objVal x w

theorem isLPCCSolution_def (xStar : Fin n → ℝ) (wStar : Fin s → ℝ) :
    A.IsLPCCSolution xStar wStar ↔
      A.IsLPCCFeasible xStar wStar ∧
        ∀ (x : Fin n → ℝ) (w : Fin s → ℝ),
          A.IsLPCCFeasible x w → A.objVal xStar wStar ≤ A.objVal x w := by
  exact Iff.rfl

/-- Every `x : Fin n → ℝ` admits a unique LPCC-feasible companion `w : Fin s → ℝ`, and at
that `w` the LPCC objective equals `A.f x 0`. -/
theorem existsUnique_isLPCCFeasible (x : Fin n → ℝ) :
    ∃! w : Fin s → ℝ, A.IsLPCCFeasible x w ∧ A.objVal x w = A.f x 0 := by
  obtain ⟨w₀, ⟨hncp₀, hf₀⟩, huniq⟩ := A.exists_unique_w_newMLCP x
  refine ⟨w₀, ⟨hncp₀, by simp only [objVal, hf₀]⟩, ?_⟩
  rintro w ⟨hw, hobj⟩
  exact huniq w ⟨hw, by simp only [objVal] at hobj; ext i; fin_cases i; exact hobj.symm⟩

/-- At any LPCC-feasible pair `(x, w)`, the LPCC objective `A.objVal x w` equals `A.f x 0`. -/
theorem objVal_eq_f_of_isLPCCFeasible {x : Fin n → ℝ} {w : Fin s → ℝ}
    (hfeas : A.IsLPCCFeasible x w) : A.objVal x w = A.f x 0 := by
  obtain ⟨w₀, ⟨hfeas₀, hobj₀⟩, huniq⟩ := A.existsUnique_isLPCCFeasible x
  have hww₀ : w = w₀ := by
    let u : Fin s → ℝ := A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ w
    obtain ⟨-, -, habs_eq⟩ := of_isNCPSolution_posPart_negPart hfeas
    have hz_eq : u - w = A.c + A.Z *ᵥ x + A.L *ᵥ (u + w) :=
      (A.u_eq_tilde_iff x u w).mpr rfl
    have hz_fixed : u - w = A.c + A.Z *ᵥ x + A.L *ᵥ (fun j ↦ |(u - w) j|) := by
      rwa [habs_eq]
    have hzw : u - w = A.z x := A.z_unique hz_fixed
    have hf_w : A.f x = A.tildeB + A.tildeJ *ᵥ x + A.tildeY *ᵥ w := by
      rw [A.f_eq x, ← hzw, habs_eq, A.f_eq_tilde_of_u_eq rfl]
    have hobj_w : A.objVal x w = A.f x 0 := by simp only [objVal, hf_w]
    exact huniq w ⟨hfeas, hobj_w⟩
  rw [hww₀, hobj₀]

/-- **LPCC global optimality equivalence.** A point `x* : Fin n → ℝ` is a global minimum of
`x ↦ A.f x 0` if and only if there exists `w* : Fin s → ℝ` such that `(x*, w*)` solves the
LPCC. -/
theorem isMinOn_iff_isLPCCSolution (xStar : Fin n → ℝ) :
    IsMinOn (fun x ↦ A.f x 0) Set.univ xStar ↔
      ∃ wStar : Fin s → ℝ, A.IsLPCCSolution xStar wStar := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    obtain ⟨wStar, ⟨hfeasStar, hobjStar⟩, _⟩ := A.existsUnique_isLPCCFeasible xStar
    refine ⟨wStar, hfeasStar, fun x w hfeas ↦ ?_⟩
    rw [hobjStar, A.objVal_eq_f_of_isLPCCFeasible hfeas]
    exact hmin x
  · rintro ⟨wStar, hfeasStar, hoptStar⟩ x
    obtain ⟨w, ⟨hfeas, hobj⟩, _⟩ := A.existsUnique_isLPCCFeasible x
    rw [← A.objVal_eq_f_of_isLPCCFeasible hfeasStar, ← hobj]
    exact hoptStar x w hfeas

end LPCC

/-! ### Big-M MILP reformulation -/

section MILP

variable {n s : ℕ} (A : AbsNormalForm n 1 s)

/-- Feasibility of `(x, w, y)` in the big-M MILP reformulation with bound `μ`:
`0 ≤ w ≤ μ y`, `0 ≤ c̃ + Z̃ x + L̃ w ≤ μ (1 - y)`, and `y ∈ {0, 1}^s`. -/
def IsMILPFeasible (μ : ℝ) (x : Fin n → ℝ) (w y : Fin s → ℝ) : Prop :=
  (∀ i : Fin s, 0 ≤ w i ∧ w i ≤ μ * y i) ∧
  (∀ i : Fin s, 0 ≤ (A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ w) i ∧
    (A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ w) i ≤ μ * (1 - y i)) ∧
  (∀ i : Fin s, y i = 0 ∨ y i = 1)

theorem isMILPFeasible_def (μ : ℝ) (x : Fin n → ℝ) (w y : Fin s → ℝ) :
    A.IsMILPFeasible μ x w y ↔
      (∀ i : Fin s, 0 ≤ w i ∧ w i ≤ μ * y i) ∧
      (∀ i : Fin s, 0 ≤ (A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ w) i ∧
        (A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ w) i ≤ μ * (1 - y i)) ∧
      (∀ i : Fin s, y i = 0 ∨ y i = 1) := by
  exact Iff.rfl

/-- Global optimality of `(x*, w*, y*)` in the big-M MILP reformulation. -/
def IsMILPSolution (μ : ℝ) (xStar : Fin n → ℝ) (wStar yStar : Fin s → ℝ) : Prop :=
  A.IsMILPFeasible μ xStar wStar yStar ∧
    ∀ (x : Fin n → ℝ) (w y : Fin s → ℝ), A.IsMILPFeasible μ x w y →
      A.objVal xStar wStar ≤ A.objVal x w

theorem isMILPSolution_def (μ : ℝ) (xStar : Fin n → ℝ) (wStar yStar : Fin s → ℝ) :
    A.IsMILPSolution μ xStar wStar yStar ↔
      A.IsMILPFeasible μ xStar wStar yStar ∧
        ∀ (x : Fin n → ℝ) (w y : Fin s → ℝ), A.IsMILPFeasible μ x w y →
          A.objVal xStar wStar ≤ A.objVal x w := by
  exact Iff.rfl

/-- Every MILP-feasible triple `(x, w, y)` projects to an LPCC-feasible pair `(x, w)`. -/
theorem IsMILPFeasible.isLPCCFeasible {μ : ℝ} {x : Fin n → ℝ} {w y : Fin s → ℝ}
    (hmilp : A.IsMILPFeasible μ x w y) : A.IsLPCCFeasible x w := by
  obtain ⟨hw, hu, hy⟩ := hmilp
  rw [IsLPCCFeasible, Complementarity.isNCPSolution_iff]
  refine ⟨fun i ↦ (hw i).1, fun i ↦ (hu i).1, fun i ↦ ?_⟩
  rcases hy i with hy0 | hy1
  · have hwi0 : w i ≤ 0 := by simpa [hy0] using (hw i).2
    have hwi : w i = 0 := le_antisymm hwi0 (hw i).1
    rw [hwi, zero_mul]
  · have hui0 : (A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ w) i ≤ 0 := by
      simpa [hy1] using (hu i).2
    have hui : (A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ w) i = 0 :=
      le_antisymm hui0 (hu i).1
    rw [hui, mul_zero]

/-- Every LPCC-feasible pair `(x, w)` bounded by `μ` lifts to a MILP-feasible triple
`(x, w, y)`. -/
theorem exists_isMILPFeasible_of_isLPCCFeasible {μ : ℝ} {x : Fin n → ℝ}
    {w : Fin s → ℝ} (hlpcc : A.IsLPCCFeasible x w) (hw_le : ∀ i, w i ≤ μ)
    (hu_le : ∀ i, (A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ w) i ≤ μ) :
    ∃ y : Fin s → ℝ, A.IsMILPFeasible μ x w y := by
  classical
  rw [IsLPCCFeasible, Complementarity.isNCPSolution_iff] at hlpcc
  obtain ⟨hw0, hu0, hperp⟩ := hlpcc
  let y : Fin s → ℝ := fun i ↦ if w i = 0 then 0 else 1
  refine ⟨y, fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩
  · dsimp only [y]
    split_ifs with hwi
    · simp [hwi]
    · simp [hw0 i, hw_le i]
  · dsimp only [y]
    split_ifs with hwi
    · simp only [sub_zero, mul_one]
      exact ⟨hu0 i, hu_le i⟩
    · have hui : (A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ w) i = 0 :=
        (mul_eq_zero.mp (hperp i)).resolve_left hwi
      simp [hui]
  · dsimp only [y]
    split_ifs <;> simp

/-- **Big-M MILP forward optimality.** If `μ` bounds every LPCC optimal solution and `x*` is
a global minimum of `x ↦ A.f x 0`, then there exist `w*, y*` such that `(x*, w*, y*)` solves the
big-M MILP. -/
theorem exists_isMILPSolution_of_isMinOn {μ : ℝ}
    (hbound : ∀ x w, A.IsLPCCSolution x w →
      (∀ i, w i ≤ μ) ∧ (∀ i, (A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ w) i ≤ μ))
    {xStar : Fin n → ℝ} (hmin : IsMinOn (fun x ↦ A.f x 0) Set.univ xStar) :
    ∃ wStar yStar : Fin s → ℝ, A.IsMILPSolution μ xStar wStar yStar := by
  obtain ⟨wStar, hlpccSol⟩ := (A.isMinOn_iff_isLPCCSolution xStar).mp hmin
  obtain ⟨hw_le, hu_le⟩ := hbound xStar wStar hlpccSol
  obtain ⟨yStar, hmilpFeas⟩ :=
    A.exists_isMILPFeasible_of_isLPCCFeasible hlpccSol.1 hw_le hu_le
  refine ⟨wStar, yStar, hmilpFeas, fun x w y hfeas ↦ ?_⟩
  exact hlpccSol.2 x w hfeas.isLPCCFeasible

/-- **Big-M MILP equivalence under attainment.** When `x ↦ A.f x 0` possesses at least one
global minimum and `μ` bounds every LPCC optimal solution, `x*` is a global minimum of
`x ↦ A.f x 0` if and only if there exist `w*, y*` such that `(x*, w*, y*)` solves the big-M
MILP. -/
theorem isMinOn_iff_exists_isMILPSolution_of_exists_min {μ : ℝ}
    (hbound : ∀ x w, A.IsLPCCSolution x w →
      (∀ i, w i ≤ μ) ∧ (∀ i, (A.tildeC + A.tildeZ *ᵥ x + A.tildeL *ᵥ w) i ≤ μ))
    (hexMin : ∃ xMin : Fin n → ℝ, IsMinOn (fun x ↦ A.f x 0) Set.univ xMin)
    (xStar : Fin n → ℝ) :
    IsMinOn (fun x ↦ A.f x 0) Set.univ xStar ↔
      ∃ wStar yStar : Fin s → ℝ, A.IsMILPSolution μ xStar wStar yStar := by
  refine ⟨A.exists_isMILPSolution_of_isMinOn hbound, ?_⟩
  rintro ⟨wStar, yStar, hmilpSol⟩
  obtain ⟨xMin, hxMin⟩ := hexMin
  obtain ⟨wMin, yMin, hmilpMin⟩ := A.exists_isMILPSolution_of_isMinOn hbound hxMin
  rw [isMinOn_univ_iff] at hxMin ⊢
  intro x
  have hobj_le : A.objVal xStar wStar ≤ A.objVal xMin wMin :=
    hmilpSol.2 xMin wMin yMin hmilpMin.1
  rw [A.objVal_eq_f_of_isLPCCFeasible hmilpSol.1.isLPCCFeasible,
    A.objVal_eq_f_of_isLPCCFeasible hmilpMin.1.isLPCCFeasible] at hobj_le
  exact hobj_le.trans (hxMin x)

end MILP

/-! ### Counterexample to big-M MILP reverse implication without attainment -/

section Counterexample

/-- Abs-normal form of `f(x) = -|x|` on `ℝ` (`n = 1, m = 1, s = 1`), with `c = 0`, `b = 0`,
`Z = [1]`, `L = [0]`, `J = [0]`, and `Y = [-1]`. -/
def negAbsANF : AbsNormalForm 1 1 1 :=
  AbsNormalForm.ofMatrices
    (fun _ ↦ 0)
    (fun _ ↦ 0)
    (Matrix.of fun _ _ ↦ 1)
    (Matrix.of fun _ _ ↦ 0)
    (Matrix.of fun _ _ ↦ 0)
    (Matrix.of fun _ _ ↦ -1)
    isStrictlyLowerTriangular_zero

private theorem negAbsANF_c : negAbsANF.c = 0 := rfl
private theorem negAbsANF_b : negAbsANF.b = 0 := rfl
private theorem negAbsANF_Z : negAbsANF.Z = Matrix.of fun _ _ ↦ 1 := rfl
private theorem negAbsANF_L : negAbsANF.L = 0 := by ext i j; rfl
private theorem negAbsANF_J : negAbsANF.J = 0 := by ext i j; rfl
private theorem negAbsANF_Y : negAbsANF.Y = Matrix.of fun _ _ ↦ -1 := rfl

/-- Explicit formula `negAbsANF.f x 0 = -|x 0|`. -/
theorem negAbsANF_apply (x : Fin 1 → ℝ) : negAbsANF.f x 0 = -|x 0| := by
  have hz : negAbsANF.z x 0 = x 0 := by
    have heq := congrFun (negAbsANF.z_eq x) 0
    simpa [negAbsANF_c, negAbsANF_Z, negAbsANF_L, Matrix.mulVec, dotProduct] using heq
  rw [negAbsANF.f_eq x]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, hz, negAbsANF_b, negAbsANF_J, negAbsANF_Y, zero_add,
    Matrix.zero_apply, zero_mul, Matrix.of_apply, neg_mul, one_mul]

/-- `f(x) = -|x|` has no global minimum on `ℝ`. -/
theorem negAbsANF_no_global_min :
    ¬ ∃ xStar : Fin 1 → ℝ, IsMinOn (fun x ↦ negAbsANF.f x 0) Set.univ xStar := by
  rintro ⟨xStar, hmin⟩
  rw [isMinOn_univ_iff] at hmin
  have hle := hmin (fun _ ↦ |xStar 0| + 1)
  rw [negAbsANF_apply, negAbsANF_apply] at hle
  have hpos : 0 ≤ |xStar 0| + 1 := by positivity
  rw [abs_of_nonneg hpos] at hle
  linarith

/-- Because `f(x) = -|x|` has no global minimum, its LPCC has no optimal solutions, so any bound
`μ > 0` on LPCC solutions holds vacuously. -/
theorem negAbsANF_no_isLPCCSolution (x : Fin 1 → ℝ) (w : Fin 1 → ℝ) :
    ¬ negAbsANF.IsLPCCSolution x w := fun hsol ↦
  negAbsANF_no_global_min ⟨x, (negAbsANF.isMinOn_iff_isLPCCSolution x).mpr ⟨w, hsol⟩⟩

/-- For `f(x) = -|x|` and `μ = 1`, `(-1, 1, 1)` is an optimal solution of the big-M MILP even
though `-1` is not a global minimum of `f`. -/
theorem negAbsANF_isMILPSolution :
    negAbsANF.IsMILPSolution 1 (fun _ ↦ -1) (fun _ ↦ 1) (fun _ ↦ 1) := by
  have htildeC : negAbsANF.tildeC = 0 := by
    rw [tildeC_def, negAbsANF_c, negAbsANF_L]
    simp
  have htildeB : negAbsANF.tildeB = 0 := by
    rw [tildeB_def, negAbsANF_b, htildeC, Matrix.mulVec_zero, add_zero]
  have htildeL : negAbsANF.tildeL = 1 := by
    rw [tildeL_def, negAbsANF_L]
    simp
  have htildeZ : negAbsANF.tildeZ = Matrix.of fun _ _ ↦ 1 := by
    rw [tildeZ_def, negAbsANF_L, negAbsANF_Z]
    simp
  have htildeJ : negAbsANF.tildeJ = Matrix.of fun _ _ ↦ -1 := by
    rw [tildeJ_def, negAbsANF_J, negAbsANF_Y, htildeZ]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
  have htildeY : negAbsANF.tildeY = Matrix.of fun _ _ ↦ -2 := by
    rw [tildeY_def, negAbsANF_Y, htildeL]
    ext i j
    fin_cases i; fin_cases j
    simp [Matrix.mul_apply]
    norm_num
  have hobj (x w : Fin 1 → ℝ) : negAbsANF.objVal x w = -x 0 - 2 * w 0 := by
    rw [objVal, htildeB, htildeJ, htildeY]
    simp [Matrix.mulVec, dotProduct]
    ring
  refine ⟨⟨fun i ↦ ?_, fun i ↦ ?_, fun i ↦ ?_⟩, fun x w y hfeas ↦ ?_⟩
  · fin_cases i; norm_num
  · fin_cases i
    rw [htildeC, htildeZ, htildeL]
    simp [Matrix.mulVec, dotProduct]
  · fin_cases i; exact Or.inr rfl
  · rw [hobj, hobj]
    have hw0 := (hfeas.1 0).2
    have hu0 := (hfeas.2.1 0).2
    have hy0 := hfeas.2.2 0
    rw [htildeC, htildeZ, htildeL] at hu0
    simp only [zero_add, Pi.add_apply, Matrix.mulVec, dotProduct,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply,
      Matrix.one_apply_eq, one_mul] at hu0
    rcases hy0 with hy0 | hy0 <;> rw [hy0] at hw0 hu0 <;> linarith

/-- Summary counterexample to the literal reverse implication of Corollary 4.1 without
global-minimum attainment: `μ = 1 > 0` vacuously bounds all LPCC solutions of `negAbsANF`,
`(-1, 1, 1)` solves the big-M MILP, yet `-1` is not a global minimum of `negAbsANF.f · 0`. -/
theorem negAbsANF_counterexample :
    (0 : ℝ) < 1 ∧
    (∀ x w, negAbsANF.IsLPCCSolution x w →
      (∀ i, w i ≤ 1) ∧
      (∀ i, (negAbsANF.tildeC + negAbsANF.tildeZ *ᵥ x + negAbsANF.tildeL *ᵥ w) i ≤ 1)) ∧
    negAbsANF.IsMILPSolution 1 (fun _ ↦ -1) (fun _ ↦ 1) (fun _ ↦ 1) ∧
    ¬ IsMinOn (fun x ↦ negAbsANF.f x 0) Set.univ (fun _ ↦ -1) :=
  ⟨zero_lt_one,
   fun x w hsol ↦ False.elim (negAbsANF_no_isLPCCSolution x w hsol),
   negAbsANF_isMILPSolution,
   fun hmin ↦ negAbsANF_no_global_min ⟨_, hmin⟩⟩

end Counterexample

end AbsNormalForm

end Papers.arxiv_2501_18503
