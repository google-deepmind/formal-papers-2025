module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Parth Brahmbhatt, David L. Cole, Victor M.
   Zavala, Styliani Avraamidou, "Benders Decomposition using Graph Modeling and Multi-Parametric
   Programming", arXiv:2508.01100, https://arxiv.org/abs/2508.01100. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_01100.MultiparametricLP

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linter.Style

/-!
# Active-Set Theory, Surrogate Cut Equivalence, and Algorithm 2 (`arXiv:2508.01100`, Sec. 2.4–2.5)

Formalization of scenario-dependent multiparametric Benders subproblems (Eq. (8) and
Eq. (9)), active-set KKT optimality and critical-region sensitivity (Eq. (12), Eq. (13)),
exact equivalence between classical Benders cuts and mp-surrogate affine cuts (Eq. (11)),
Algorithm 2 (`main.tex:499-537`) convergence preservation, and counterexamples to the source
formulation discrepancies.

## Main declarations

- `ScenarioSubproblem`, `ScenarioSubproblem.toPolyhedralSubproblem`,
  `ScenarioSubproblem.toMPLPProblem`: scenario-parameterized subproblem (Eq. (8)) and
  its exact multiparametric LP embedding (Eq. (9)).
- `ScenarioSubproblem.toMPLPProblem_optVal_eq`,
  `ScenarioSubproblem.toMPLPProblem_isDualFeasible_iff`:
  primal value and dual variable bridges between the copy-variable subproblem and mp-LP.
- `activeSetMatrix`, `activeSetRhsB`, `activeSetRhsF`, `activeSetPiece`,
  `activeSet_isKKTPoint_and_optimal`: active-set equality mp-LP (Eq. (12)) and
  KKT sensitivity inside a critical region.
- `mpSurrogateCut`, `activeSet_dual_eq_mpGradient`,
  `cutEquivalence_classical_eq_mpSurrogate`, `isBendersCut_mpSurrogate`,
  `hasFDerivAt_valueFun_of_eventually_activeSet`, `mpBendersStep_eq_classical`,
  `mpMultiCutBendersStep_eq_classical`, `mpMultiCutBendersStep_valid`:
  exact equivalence between classical Benders cuts and mp-based cuts, differentiability on
  active-set regions, global cut validity (`Optimization.IsBendersCut`), and Algorithm 2 =
  Algorithm 1 iteration equivalence (both single-cut and batch multi-cut).
- `erratum_printedSubproblemBlocks_mismatch`, `erratum_activeSetPrintedDual_unbounded`:
  compiling counterexamples to the printed `(c, H)` block definitions (`main.tex:328-333`) and
  the printed equality-dual inequalities (Eq. (15), `main.tex:444-451`).

## Source correspondence

- `main.tex` (`arXiv:2508.01100`), Section 2.4 (Eq. (8), Eq. (9)), Section 2.4.1 (Eq. (10),
  Eq. (11), Eq. (12), Eq. (13), Eq. (15)), and Section 2.5 (Algorithm 2).

## Formalization Notes

1. `main.tex:327-333`: the printed `(c, H)` blocks swap `[c_{w,f}, 0]` and place `I` in the
   `(z_w, \bar{x}_m^i)` block rather than `(x_{w,r}, c_{w,k})`, omitting `c_{w,k}` and breaking
   `\bar{x}_m^i`-independence of the objective (`erratum_printedSubproblemBlocks_mismatch`).
2. `main.tex:436-470` (Eq. (15)): the printed dual of the equality-constrained active-set mp-LP
   enforces `A_{AS}^\top \lambda \ge c + H\theta, \lambda \ge 0` instead of equality
   `A_{AS}^\top \nu = c + H\theta` with sign-unrestricted `\nu = -\lambda`, making the dual
   unbounded above (`erratum_activeSetPrintedDual_unbounded`).
-/

public section

open Matrix Set
open scoped BigOperators

namespace Papers.arxiv_2508_01100

/-! ### 1. Scenario-Parameterized Benders Subproblems (Eq. (8), Eq. (9)) -/

section ScenarioSubproblemSection

/-- Scenario-dependent Benders subproblem (Eq. (8)): local decisions `x_w = (x_{w,f},
x_{w,r})` split into fixed-cost (`nwF`) and scenario-cost (`nwR`) components, linking constraints
split into fixed (`mLinkF`) and scenario-dependent (`mLinkR`) rows, and parameter vector
`θ = (\bar{x}_m, c_{w,k}, q_{w,k})` constrained by `A_θ θ ≤ b_θ`. -/
structure ScenarioSubproblem (nm nwF nwR mAw mLinkF mLinkR r : Type*) where
  /-- Fixed subproblem cost vector `c_{w,f}`. -/
  cwf : nwF → ℝ
  /-- Subproblem local inequality matrix `A_w`. -/
  Aw : Matrix mAw (nwF ⊕ nwR) ℝ
  /-- Subproblem local right-hand side `b_w`. -/
  bw : mAw → ℝ
  /-- Master linking matrix `C_w`. -/
  Cw : Matrix (mLinkF ⊕ mLinkR) nm ℝ
  /-- Subproblem linking matrix `D_w`. -/
  Dw : Matrix (mLinkF ⊕ mLinkR) (nwF ⊕ nwR) ℝ
  /-- Fixed linking right-hand side `q_{w,f}`. -/
  qwf : mLinkF → ℝ
  /-- Parameter space inequality matrix `A_θ`. -/
  Aθ : Matrix r (nm ⊕ nwR ⊕ mLinkR) ℝ
  /-- Parameter space right-hand side `b_θ`. -/
  bθ : r → ℝ

namespace ScenarioSubproblem

variable {nm nwF nwR mAw mLinkF mLinkR r : Type*}

/-- Realize `ScenarioSubproblem` at scenario `(cwk, qwk)` as a `PolyhedralSubproblem`. -/
@[expose] def toPolyhedralSubproblem (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (cwk : nwR → ℝ) (qwk : mLinkR → ℝ) :
    PolyhedralSubproblem nm (nwF ⊕ nwR) mAw (mLinkF ⊕ mLinkR) where
  cw := Sum.elim S.cwf cwk
  Aw := S.Aw
  bw := S.bw
  Cw := S.Cw
  Dw := S.Dw
  qw := Sum.elim S.qwf qwk

@[simp]
theorem toPolyhedralSubproblem_cw (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (cwk : nwR → ℝ) (qwk : mLinkR → ℝ) :
    (S.toPolyhedralSubproblem cwk qwk).cw = Sum.elim S.cwf cwk := rfl

@[simp]
theorem toPolyhedralSubproblem_qw (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (cwk : nwR → ℝ) (qwk : mLinkR → ℝ) :
    (S.toPolyhedralSubproblem cwk qwk).qw = Sum.elim S.qwf qwk := rfl

/-- Embed `ScenarioSubproblem` as an `MPLPProblem` (Eq. (9)) on combined decisions
`x = (x_w, z_w)` and parameter `θ = (\bar{x}_m, c_{w,k}, q_{w,k})`, using corrected `(c, H)`
block matrices so the objective equals `c_{w,f}ᵀ x_{w,f} + c_{w,k}ᵀ x_{w,r}`. -/
@[expose] def toMPLPProblem [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r) :
    MPLPProblem ((nwF ⊕ nwR) ⊕ nm) (nm ⊕ nwR ⊕ mLinkR) (mAw ⊕ (mLinkF ⊕ mLinkR)) nm r where
  c := Sum.elim (Sum.elim S.cwf (0 : nwR → ℝ)) (0 : nm → ℝ)
  H := Matrix.fromRows
    (Matrix.fromCols (0 : Matrix (nwF ⊕ nwR) nm ℝ)
      (Matrix.fromCols
        (Matrix.fromRows (0 : Matrix nwF nwR ℝ) (1 : Matrix nwR nwR ℝ))
        (0 : Matrix (nwF ⊕ nwR) mLinkR ℝ)))
    (0 : Matrix nm (nm ⊕ nwR ⊕ mLinkR) ℝ)
  A := Matrix.fromRows (Matrix.fromCols S.Aw (0 : Matrix mAw nm ℝ)) (Matrix.fromCols S.Dw S.Cw)
  b := Sum.elim S.bw (Sum.elim S.qwf (0 : mLinkR → ℝ))
  F := Matrix.fromRows (0 : Matrix mAw (nm ⊕ nwR ⊕ mLinkR) ℝ)
    (Matrix.fromCols (0 : Matrix (mLinkF ⊕ mLinkR) nm ℝ)
      (Matrix.fromCols (0 : Matrix (mLinkF ⊕ mLinkR) nwR ℝ)
        (Matrix.fromRows (0 : Matrix mLinkF mLinkR ℝ) (1 : Matrix mLinkR mLinkR ℝ))))
  Aeq := Matrix.fromCols (0 : Matrix nm (nwF ⊕ nwR) ℝ) (1 : Matrix nm nm ℝ)
  beq := 0
  Feq := Matrix.fromCols (1 : Matrix nm nm ℝ) (0 : Matrix nm (nwR ⊕ mLinkR) ℝ)
  Aθ := S.Aθ
  bθ := S.bθ

theorem toMPLPProblem_A_inl_inl [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (i : mAw) (j : nwF ⊕ nwR) :
    S.toMPLPProblem.A (.inl i) (.inl j) = S.Aw i j := rfl

theorem toMPLPProblem_A_inl_inr [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (i : mAw) (j : nm) :
    S.toMPLPProblem.A (.inl i) (.inr j) = 0 := rfl

theorem toMPLPProblem_A_inr_inl [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (i : mLinkF ⊕ mLinkR) (j : nwF ⊕ nwR) :
    S.toMPLPProblem.A (.inr i) (.inl j) = S.Dw i j := rfl

theorem toMPLPProblem_A_inr_inr [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (i : mLinkF ⊕ mLinkR) (j : nm) :
    S.toMPLPProblem.A (.inr i) (.inr j) = S.Cw i j := rfl

theorem toMPLPProblem_b_inl [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r) (i : mAw) :
    S.toMPLPProblem.b (.inl i) = S.bw i := rfl

theorem toMPLPProblem_b_inr_inl [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r) (i : mLinkF) :
    S.toMPLPProblem.b (.inr (.inl i)) = S.qwf i := rfl

theorem toMPLPProblem_b_inr_inr [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r) (i : mLinkR) :
    S.toMPLPProblem.b (.inr (.inr i)) = 0 := rfl

theorem toMPLPProblem_Aeq_inl [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (i : nm) (j : nwF ⊕ nwR) :
    S.toMPLPProblem.Aeq i (.inl j) = 0 := rfl

theorem toMPLPProblem_Aeq_inr [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (i j : nm) :
    S.toMPLPProblem.Aeq i (.inr j) = (1 : Matrix nm nm ℝ) i j := rfl

theorem toMPLPProblem_beq_apply [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r) (i : nm) :
    S.toMPLPProblem.beq i = 0 := rfl

@[simp]
theorem toMPLPProblem_Aθ [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r) :
    S.toMPLPProblem.Aθ = S.Aθ := rfl

@[simp]
theorem toMPLPProblem_bθ [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r) :
    S.toMPLPProblem.bθ = S.bθ := rfl

private lemma dotProduct_sumElim {α β : Type*} [Fintype α] [Fintype β]
    (u₁ v₁ : α → ℝ) (u₂ v₂ : β → ℝ) :
    Sum.elim u₁ u₂ ⬝ᵥ Sum.elim v₁ v₂ = u₁ ⬝ᵥ v₁ + u₂ ⬝ᵥ v₂ := by
  simp [dotProduct]

/-- Parametric cost vector `c + H θ` for `S.toMPLPProblem` evaluates to
`Sum.elim (Sum.elim S.cwf cwk) 0`. -/
theorem toMPLPProblem_c_add_H_mulVec [Fintype nm] [Fintype nwR]
    [Fintype mLinkR] [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (xmBar : nm → ℝ) (cwk : nwR → ℝ) (qwk : mLinkR → ℝ) :
    S.toMPLPProblem.c + S.toMPLPProblem.H *ᵥ Sum.elim xmBar (Sum.elim cwk qwk) =
      Sum.elim (Sum.elim S.cwf cwk) (0 : nm → ℝ) := by
  have hc : S.toMPLPProblem.c = Sum.elim (Sum.elim S.cwf (0 : nwR → ℝ)) (0 : nm → ℝ) := rfl
  have hH : S.toMPLPProblem.H = Matrix.fromRows
      (Matrix.fromCols (0 : Matrix (nwF ⊕ nwR) nm ℝ)
        (Matrix.fromCols
          (Matrix.fromRows (0 : Matrix nwF nwR ℝ) (1 : Matrix nwR nwR ℝ))
          (0 : Matrix (nwF ⊕ nwR) mLinkR ℝ)))
      (0 : Matrix nm (nm ⊕ nwR ⊕ mLinkR) ℝ) := rfl
  rw [hc, hH, Matrix.fromRows_mulVec, Matrix.fromCols_mulVec_sumElim,
    Matrix.fromCols_mulVec_sumElim, Matrix.fromRows_mulVec, Matrix.zero_mulVec,
    Matrix.zero_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec, zero_add, add_zero]
  ext ((jf | jr) | jm) <;> simp

/-- Parametric inequality RHS shift `F θ` for `S.toMPLPProblem` evaluates to
`Sum.elim 0 (Sum.elim 0 qwk)`. -/
theorem toMPLPProblem_F_mulVec [Fintype nm] [Fintype nwR]
    [Fintype mLinkR] [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (xmBar : nm → ℝ) (cwk : nwR → ℝ) (qwk : mLinkR → ℝ) :
    S.toMPLPProblem.F *ᵥ Sum.elim xmBar (Sum.elim cwk qwk) =
      Sum.elim (0 : mAw → ℝ) (Sum.elim (0 : mLinkF → ℝ) qwk) := by
  have hF : S.toMPLPProblem.F = Matrix.fromRows (0 : Matrix mAw (nm ⊕ nwR ⊕ mLinkR) ℝ)
      (Matrix.fromCols (0 : Matrix (mLinkF ⊕ mLinkR) nm ℝ)
        (Matrix.fromCols (0 : Matrix (mLinkF ⊕ mLinkR) nwR ℝ)
          (Matrix.fromRows (0 : Matrix mLinkF mLinkR ℝ) (1 : Matrix mLinkR mLinkR ℝ)))) := rfl
  rw [hF, Matrix.fromRows_mulVec, Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim,
    Matrix.fromRows_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
    Matrix.one_mulVec]
  ext (i | j | k) <;> simp

/-- Parametric equality RHS shift `F_eq θ` for `S.toMPLPProblem` extracts `xmBar`. -/
theorem toMPLPProblem_Feq_mulVec [Fintype nm] [Fintype nwR]
    [Fintype mLinkR] [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (xmBar : nm → ℝ) (cwk : nwR → ℝ) (qwk : mLinkR → ℝ) :
    S.toMPLPProblem.Feq *ᵥ Sum.elim xmBar (Sum.elim cwk qwk) = xmBar := by
  have hFeq : S.toMPLPProblem.Feq =
      Matrix.fromCols (1 : Matrix nm nm ℝ) (0 : Matrix nm (nwR ⊕ mLinkR) ℝ) := rfl
  rw [hFeq, Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero]

/-- Combined inequality RHS `b + F θ` for `S.toMPLPProblem`. -/
theorem toMPLPProblem_b_add_F_mulVec [Fintype nm] [Fintype nwR]
    [Fintype mLinkR] [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (xmBar : nm → ℝ) (cwk : nwR → ℝ) (qwk : mLinkR → ℝ) :
    S.toMPLPProblem.b + S.toMPLPProblem.F *ᵥ Sum.elim xmBar (Sum.elim cwk qwk) =
      Sum.elim S.bw (Sum.elim S.qwf qwk) := by
  rw [S.toMPLPProblem_F_mulVec]
  dsimp [toMPLPProblem]
  ext (i | j | k) <;> simp

/-- Objective identity between `S.toMPLPProblem` (Eq. (9)) and the scenario subproblem
objective `(Sum.elim S.cwf cwk) ⬝ᵥ xw` (independent of `xmBar` and `zw`). -/
theorem toMPLPProblem_obj_eq [Fintype nm] [Fintype nwF] [Fintype nwR] [Fintype mLinkR]
    [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (xmBar : nm → ℝ) (cwk : nwR → ℝ) (qwk : mLinkR → ℝ)
    (xw : nwF ⊕ nwR → ℝ) (zw : nm → ℝ) :
    S.toMPLPProblem.obj (Sum.elim xmBar (Sum.elim cwk qwk)) (Sum.elim xw zw) =
      (S.toPolyhedralSubproblem cwk qwk).cw ⬝ᵥ xw := by
  rw [MPLPProblem.obj_eq_dotProduct, S.toMPLPProblem_c_add_H_mulVec, toPolyhedralSubproblem_cw]
  rw [dotProduct_sumElim, zero_dotProduct, add_zero]

/-- Exact constraint-feasibility equivalence between `S.toMPLPProblem` and
`S.toPolyhedralSubproblem cwk qwk`. -/
theorem toMPLPProblem_isConstraintsFeasible_iff [Fintype nm] [Fintype nwF] [Fintype nwR]
    [Fintype mLinkR] [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (xmBar : nm → ℝ) (cwk : nwR → ℝ) (qwk : mLinkR → ℝ)
    (xw : nwF ⊕ nwR → ℝ) (zw : nm → ℝ) :
    S.toMPLPProblem.IsConstraintsFeasible (Sum.elim xmBar (Sum.elim cwk qwk)) (Sum.elim xw zw) ↔
      (S.toPolyhedralSubproblem cwk qwk).IsPrimalFeasible xmBar xw zw := by
  rw [MPLPProblem.isConstraintsFeasible_iff, PolyhedralSubproblem.isPrimalFeasible_iff]
  dsimp [toMPLPProblem, toPolyhedralSubproblem]
  simp only [Matrix.fromRows_mulVec, Matrix.fromCols_mulVec_sumElim, Matrix.zero_mulVec,
    Matrix.one_mulVec, add_zero, zero_add, Sum.forall, Sum.elim_inl, Sum.elim_inr]
  constructor
  · rintro ⟨⟨hA, hD⟩, hEq⟩
    refine ⟨fun i ↦ ?_, ⟨fun i ↦ ?_, fun i ↦ ?_⟩, funext hEq⟩
    · simpa using hA i
    · simpa using hD.left i
    · simpa using hD.right i
  · rintro ⟨hA, hD, hEq⟩
    refine ⟨⟨fun i ↦ ?_, ⟨fun i ↦ ?_, fun i ↦ ?_⟩⟩, fun j ↦ ?_⟩
    · simpa using hA i
    · simpa using hD.left i
    · simpa using hD.right i
    · simpa using congrFun hEq j

/-- Exact value-function equality between `S.toMPLPProblem` and `S.toPolyhedralSubproblem cwk qwk`
when `θ ∈ S.toMPLPProblem.paramSet`. -/
theorem toMPLPProblem_optVal_eq [Fintype nm] [Fintype nwF] [Fintype nwR] [Fintype mLinkR]
    [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    {xmBar : nm → ℝ} {cwk : nwR → ℝ} {qwk : mLinkR → ℝ}
    (hθ : Sum.elim xmBar (Sum.elim cwk qwk) ∈ S.toMPLPProblem.paramSet) :
    S.toMPLPProblem.optVal (Sum.elim xmBar (Sum.elim cwk qwk)) =
      (S.toPolyhedralSubproblem cwk qwk).valueFun xmBar := by
  rw [MPLPProblem.optVal_def, PolyhedralSubproblem.valueFun_def]
  congr 1
  ext z
  constructor
  · rintro ⟨x, ⟨_, hfeas⟩, rfl⟩
    have hx : x = Sum.elim (x ∘ Sum.inl) (x ∘ Sum.inr) := by ext (a | b) <;> rfl
    rw [hx] at hfeas ⊢
    refine ⟨(x ∘ Sum.inl, x ∘ Sum.inr),
      (S.toMPLPProblem_isConstraintsFeasible_iff xmBar cwk qwk _ _).mp hfeas, ?_⟩
    exact (S.toMPLPProblem_obj_eq xmBar cwk qwk _ _).symm
  · rintro ⟨⟨xw, zw⟩, hfeas, rfl⟩
    refine ⟨Sum.elim xw zw, ⟨hθ,
      (S.toMPLPProblem_isConstraintsFeasible_iff xmBar cwk qwk xw zw).mpr hfeas⟩, ?_⟩
    exact S.toMPLPProblem_obj_eq xmBar cwk qwk xw zw

/-- Exact dual-feasibility equivalence between `S.toMPLPProblem` (with dual multipliers
`(Sum.elim muA muC, muEq)`) and `S.toPolyhedralSubproblem cwk qwk` (linking dual `lam = -muEq`).
-/
theorem toMPLPProblem_isDualFeasible_iff [Fintype nm] [Fintype nwR]
    [Fintype mAw] [Fintype mLinkF] [Fintype mLinkR]
    [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (xmBar : nm → ℝ) (cwk : nwR → ℝ) (qwk : mLinkR → ℝ)
    (muA : mAw → ℝ) (muC : mLinkF ⊕ mLinkR → ℝ) (muEq : nm → ℝ) :
    S.toMPLPProblem.IsDualFeasible (Sum.elim xmBar (Sum.elim cwk qwk))
        (Sum.elim muA muC) muEq ↔
      (S.toPolyhedralSubproblem cwk qwk).IsDualFeasible muA muC (-muEq) := by
  rw [MPLPProblem.isDualFeasible_iff, PolyhedralSubproblem.isDualFeasible_iff, Sum.forall]
  have hStat : S.toMPLPProblem.c +
      S.toMPLPProblem.H *ᵥ Sum.elim xmBar (Sum.elim cwk qwk) +
      S.toMPLPProblem.Aᵀ *ᵥ Sum.elim muA muC +
      S.toMPLPProblem.Aeqᵀ *ᵥ muEq =
      Sum.elim
        (S.Awᵀ *ᵥ muA + S.Dwᵀ *ᵥ muC + (S.toPolyhedralSubproblem cwk qwk).cw)
        (S.Cwᵀ *ᵥ muC + muEq) := by
    rw [S.toMPLPProblem_c_add_H_mulVec]
    dsimp [toMPLPProblem, toPolyhedralSubproblem]
    rw [Matrix.transpose_fromRows, Matrix.fromCols_mulVec_sumElim, Matrix.transpose_fromCols,
      Matrix.transpose_fromCols, Matrix.transpose_fromCols, Matrix.transpose_zero,
      Matrix.transpose_one, Matrix.fromRows_mulVec, Matrix.fromRows_mulVec,
      Matrix.fromRows_mulVec, Matrix.zero_mulVec, Matrix.one_mulVec]
    ext ((jf | jr) | jm) <;>
      simp [Pi.add_apply, Sum.elim_inl, Sum.elim_inr] <;> ring
  rw [hStat]
  constructor
  · rintro ⟨⟨hmuA, hmuC⟩, hzero⟩
    refine ⟨hmuA, hmuC, ?_, ?_⟩
    · ext j
      exact congrFun hzero (.inl j)
    · ext j
      have hj := congrFun hzero (.inr j)
      simp only [Sum.elim_inr, Pi.add_apply, Pi.zero_apply] at hj
      dsimp [toPolyhedralSubproblem]
      linarith
  · rintro ⟨hmuA, hmuC, hAw, hCw⟩
    refine ⟨⟨hmuA, hmuC⟩, ?_⟩
    ext (j | j)
    · exact congrFun hAw j
    · have hj := congrFun hCw j
      dsimp [toPolyhedralSubproblem] at hj
      simp only [Sum.elim_inr, Pi.add_apply, Pi.zero_apply]
      linarith

/-- Exact dual-objective equality between `S.toMPLPProblem` and `S.toPolyhedralSubproblem cwk qwk`
when `lam = -muEq`. -/
theorem toMPLPProblem_dualObj_eq [Fintype nm] [Fintype nwR] [Fintype mAw]
    [Fintype mLinkF] [Fintype mLinkR]
    [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (xmBar : nm → ℝ) (cwk : nwR → ℝ) (qwk : mLinkR → ℝ)
    (muA : mAw → ℝ) (muC : mLinkF ⊕ mLinkR → ℝ) (muEq : nm → ℝ) :
    S.toMPLPProblem.dualObj (Sum.elim xmBar (Sum.elim cwk qwk))
        (Sum.elim muA muC) muEq =
      (S.toPolyhedralSubproblem cwk qwk).dualObj muA muC (-muEq) xmBar := by
  rw [MPLPProblem.dualObj_apply, PolyhedralSubproblem.dualObj_apply]
  have hFθ : S.toMPLPProblem.b + S.toMPLPProblem.F *ᵥ Sum.elim xmBar (Sum.elim cwk qwk) =
      Sum.elim S.bw (Sum.elim S.qwf qwk) := by
    dsimp [toMPLPProblem]
    rw [Matrix.fromRows_mulVec, Matrix.fromCols_mulVec_sumElim, Matrix.fromCols_mulVec_sumElim,
      Matrix.fromRows_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec, Matrix.zero_mulVec,
      Matrix.one_mulVec]
    ext (i | j | k) <;> simp
  have hFeqθ : S.toMPLPProblem.beq + S.toMPLPProblem.Feq *ᵥ Sum.elim xmBar (Sum.elim cwk qwk) =
      xmBar := by
    dsimp [toMPLPProblem]
    rw [Matrix.fromCols_mulVec_sumElim, Matrix.one_mulVec, Matrix.zero_mulVec]
    ext j
    simp
  rw [hFθ, hFeqθ, dotProduct_sumElim, neg_dotProduct]
  dsimp [toPolyhedralSubproblem]
  congr 1
  simp [sub_eq_add_neg]

end ScenarioSubproblem

end ScenarioSubproblemSection

/-! ### 2. Active-Set Equality mp-LP, Sensitivity & Main Cut Equivalence (Eq. (11)) -/

section ActiveSetAndCutEquivalence

section ActiveSetGeneral

variable {ιx ιθ m s r : Type*}

/-- Active-set constraint matrix `A_{AS} = [A_K ; A_{eq}]` (Eq. (12)). -/
@[expose] def activeSetMatrix (P : MPLPProblem ιx ιθ m s r) (K : Finset m) :
    Matrix ({i : m // i ∈ K} ⊕ s) ιx ℝ :=
  Matrix.fromRows (Matrix.of fun i j ↦ P.A i.val j) P.Aeq

/-- Active-set base RHS `b_{AS} = [b_K ; b_{eq}]`. -/
@[expose] def activeSetRhsB (P : MPLPProblem ιx ιθ m s r) (K : Finset m) :
    ({i : m // i ∈ K} ⊕ s) → ℝ :=
  Sum.elim (fun i ↦ P.b i.val) P.beq

/-- Active-set parameter RHS matrix `F_{AS} = [F_K ; F_{eq}]`. -/
@[expose] def activeSetRhsF (P : MPLPProblem ιx ιθ m s r) (K : Finset m) :
    Matrix ({i : m // i ∈ K} ⊕ s) ιθ ℝ :=
  Matrix.fromRows (Matrix.of fun i j ↦ P.F i.val j) P.Feq

/-- Affine primal sensitivity matrix `A^v = A_{AS}^{-1} F_{AS}` (`main.tex:441`). -/
@[expose] def activeSetAffineMatrix [Fintype s]
    (P : MPLPProblem ιx ιθ m s r) (K : Finset m)
    (A_AS_inv : Matrix ιx ({i : m // i ∈ K} ⊕ s) ℝ) : Matrix ιx ιθ ℝ :=
  A_AS_inv * activeSetRhsF P K

/-- Affine primal intercept `b^v = A_{AS}^{-1} b_{AS}` (`main.tex:441`). -/
@[expose] def activeSetAffineConst [Fintype s]
    (P : MPLPProblem ιx ιθ m s r) (K : Finset m)
    (A_AS_inv : Matrix ιx ({i : m // i ∈ K} ⊕ s) ℝ) : ιx → ℝ :=
  A_AS_inv *ᵥ activeSetRhsB P K

/-- Active-set Lagrange multiplier vector `λ = -(A_{AS}^\top)^{-1} (c + H θ)`
(Eq. (13), `main.tex:436`). -/
@[expose] def activeSetMultiplier [Fintype ιx] [Fintype ιθ]
    (P : MPLPProblem ιx ιθ m s r) (K : Finset m)
    (A_AS_inv : Matrix ιx ({i : m // i ∈ K} ⊕ s) ℝ) (θ : ιθ → ℝ) :
    ({i : m // i ∈ K} ⊕ s) → ℝ :=
  -((A_AS_invᵀ) *ᵥ (P.c + P.H *ᵥ θ))

@[simp, grind =]
theorem activeSetMultiplier_apply [Fintype ιx] [Fintype ιθ]
    (P : MPLPProblem ιx ιθ m s r) (K : Finset m)
    (A_AS_inv : Matrix ιx ({i : m // i ∈ K} ⊕ s) ℝ) (θ : ιθ → ℝ) :
    activeSetMultiplier P K A_AS_inv θ = -((A_AS_invᵀ) *ᵥ (P.c + P.H *ᵥ θ)) := rfl

theorem activeSetMatrix_inl (P : MPLPProblem ιx ιθ m s r) (K : Finset m)
    (i : {i : m // i ∈ K}) (j : ιx) :
    activeSetMatrix P K (.inl i) j = P.A i.val j := rfl

theorem activeSetMatrix_inr (P : MPLPProblem ιx ιθ m s r) (K : Finset m)
    (i : s) (j : ιx) :
    activeSetMatrix P K (.inr i) j = P.Aeq i j := rfl

theorem activeSetRhsB_inl (P : MPLPProblem ιx ιθ m s r) (K : Finset m)
    (i : {i : m // i ∈ K}) :
    activeSetRhsB P K (.inl i) = P.b i.val := rfl

theorem activeSetRhsB_inr (P : MPLPProblem ιx ιθ m s r) (K : Finset m) (i : s) :
    activeSetRhsB P K (.inr i) = P.beq i := rfl

theorem activeSetRhsF_mulVec_inl [Fintype ιθ] (P : MPLPProblem ιx ιθ m s r) (K : Finset m)
    (θ : ιθ → ℝ) (i : {i : m // i ∈ K}) :
    (activeSetRhsF P K *ᵥ θ) (.inl i) = (P.F *ᵥ θ) i.val := by
  simp [activeSetRhsF, Matrix.mulVec, dotProduct]

theorem activeSetRhsF_mulVec_inr [Fintype ιθ] (P : MPLPProblem ιx ιθ m s r) (K : Finset m)
    (θ : ιθ → ℝ) (i : s) :
    (activeSetRhsF P K *ᵥ θ) (.inr i) = (P.Feq *ᵥ θ) i := by
  simp [activeSetRhsF, Matrix.mulVec, dotProduct]

theorem activeSetAffineMatrix_def [Fintype s]
    (P : MPLPProblem ιx ιθ m s r) (K : Finset m)
    (A_AS_inv : Matrix ιx ({i : m // i ∈ K} ⊕ s) ℝ) :
    activeSetAffineMatrix P K A_AS_inv = A_AS_inv * activeSetRhsF P K := rfl

theorem activeSetAffineConst_def [Fintype s]
    (P : MPLPProblem ιx ιθ m s r) (K : Finset m)
    (A_AS_inv : Matrix ιx ({i : m // i ∈ K} ⊕ s) ℝ) :
    activeSetAffineConst P K A_AS_inv = A_AS_inv *ᵥ activeSetRhsB P K := rfl

/-- Primal active-set linear solve (`main.tex:441`): when `A_{AS}` has two-sided inverse
`A_AS_inv`, `A_{AS} x = b_{AS} + F_{AS} θ` iff `x = A^v θ + b^v`. -/
theorem activeSet_primal_eq_iff [Fintype ιx] [Fintype ιθ] [Fintype s]
    [DecidableEq ιx] [DecidableEq m] [DecidableEq s]
    {P : MPLPProblem ιx ιθ m s r} {K : Finset m}
    {A_AS_inv : Matrix ιx ({i : m // i ∈ K} ⊕ s) ℝ}
    (hL : A_AS_inv * activeSetMatrix P K = 1)
    (hR : activeSetMatrix P K * A_AS_inv = 1)
    (θ : ιθ → ℝ) (x : ιx → ℝ) :
    activeSetMatrix P K *ᵥ x = activeSetRhsB P K + activeSetRhsF P K *ᵥ θ ↔
      x = activeSetAffineMatrix P K A_AS_inv *ᵥ θ + activeSetAffineConst P K A_AS_inv := by
  constructor
  · intro h
    have hmul := congrArg (A_AS_inv *ᵥ ·) h
    rw [Matrix.mulVec_mulVec, hL, Matrix.one_mulVec, Matrix.mulVec_add,
      Matrix.mulVec_mulVec] at hmul
    rw [hmul, activeSetAffineMatrix, activeSetAffineConst, add_comm]
  · rintro rfl
    simp only [activeSetAffineMatrix, activeSetAffineConst, Matrix.mulVec_add,
      Matrix.mulVec_mulVec, ← Matrix.mul_assoc, hR, Matrix.one_mul, Matrix.one_mulVec, add_comm]

/-- KKT stationarity (`main.tex:429, 436`): `c + H θ + A_{AS}^\top λ = 0`. -/
theorem activeSet_stationarity [Fintype ιx] [Fintype ιθ] [Fintype s] [DecidableEq ιx]
    {P : MPLPProblem ιx ιθ m s r} {K : Finset m}
    {A_AS_inv : Matrix ιx ({i : m // i ∈ K} ⊕ s) ℝ}
    (hL : A_AS_inv * activeSetMatrix P K = 1) (θ : ιθ → ℝ) :
    P.c + P.H *ᵥ θ + (activeSetMatrix P K)ᵀ *ᵥ activeSetMultiplier P K A_AS_inv θ = 0 := by
  rw [activeSetMultiplier_apply, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    ← Matrix.transpose_mul, hL, Matrix.transpose_one, Matrix.one_mulVec, add_neg_cancel]

/-- Active-set critical region piece: stores inequality description `(E^v, f^v)` of the region
and affine primal map `x*(θ) = A^v θ + b^v`. -/
@[expose] def activeSetPiece [Fintype s]
    (P : MPLPProblem ιx ιθ m s r) (K : Finset m)
    (A_AS_inv : Matrix ιx ({i : m // i ∈ K} ⊕ s) ℝ)
    {mCR : Type*} (E : Matrix mCR ιθ ℝ) (f : mCR → ℝ) :
    CriticalRegionPiece ιx ιθ mCR where
  E := E
  f := f
  A := activeSetAffineMatrix P K A_AS_inv
  b := activeSetAffineConst P K A_AS_inv

/-- Extension of active-set inequality multipliers `λ_K` by zero on inactive indices `i ∉ K`. -/
@[expose]
def extendActiveIneqMultiplier [DecidableEq m] (K : Finset m) (lam : {i : m // i ∈ K} ⊕ s → ℝ) :
    m → ℝ :=
  fun i ↦ if h : i ∈ K then lam (.inl ⟨i, h⟩) else 0

/-- **Active-set KKT optimality theorem**: if `θ ∈ P.paramSet`, all inactive inequalities
`(A x*(θ))_i ≤ b_i + (F θ)_i` (`i ∉ K`) hold, and all active Lagrange multipliers satisfy
`0 ≤ λ (.inl i)` (`i ∈ K`), then `(x*(θ), μIneq, μEq)` is a KKT point of `P`, `x*(θ)` is primal
optimal, and `P.optVal θ = P.obj θ (x*(θ)) = P.dualObj θ μIneq μEq`. -/
theorem activeSet_isKKTPoint_and_optimal [Fintype ιx] [Fintype ιθ] [Fintype m] [Fintype s]
    [DecidableEq ιx] [DecidableEq m] [DecidableEq s]
    {P : MPLPProblem ιx ιθ m s r} {K : Finset m}
    {A_AS_inv : Matrix ιx ({i : m // i ∈ K} ⊕ s) ℝ}
    (hL : A_AS_inv * activeSetMatrix P K = 1)
    (hR : activeSetMatrix P K * A_AS_inv = 1)
    {θ : ιθ → ℝ} (hθ : θ ∈ P.paramSet)
    (hInactive : ∀ i : m, i ∉ K →
      (P.A *ᵥ (activeSetAffineMatrix P K A_AS_inv *ᵥ θ +
        activeSetAffineConst P K A_AS_inv)) i ≤ P.b i + (P.F *ᵥ θ) i)
    (hDualPos : ∀ i : {i : m // i ∈ K}, 0 ≤ activeSetMultiplier P K A_AS_inv θ (.inl i)) :
    let xStar := activeSetAffineMatrix P K A_AS_inv *ᵥ θ + activeSetAffineConst P K A_AS_inv
    let lam := activeSetMultiplier P K A_AS_inv θ
    let μIneq := extendActiveIneqMultiplier K lam
    let μEq := fun j ↦ lam (.inr j)
    P.IsKKTPoint θ xStar μIneq μEq ∧ P.IsPrimalOptimal θ xStar ∧
      P.optVal θ = P.obj θ xStar ∧ P.obj θ xStar = P.dualObj θ μIneq μEq := by
  intro xStar lam μIneq μEq
  have hActiveEq : activeSetMatrix P K *ᵥ xStar = activeSetRhsB P K + activeSetRhsF P K *ᵥ θ :=
    (activeSet_primal_eq_iff hL hR θ xStar).mpr rfl
  have hPrimal : P.IsPrimalFeasible θ xStar := by
    refine ⟨hθ, fun i ↦ ?_, fun j ↦ ?_⟩
    · by_cases hi : i ∈ K
      · have hrow := congrFun hActiveEq (.inl ⟨i, hi⟩)
        simp only [activeSetMatrix, activeSetRhsB, activeSetRhsF, Matrix.fromRows_mulVec,
          Sum.elim_inl, Pi.add_apply] at hrow
        have hA : (Matrix.of (fun r : {i : m // i ∈ K} ↦ fun c ↦ P.A r.val c) *ᵥ xStar)
              ⟨i, hi⟩ = (P.A *ᵥ xStar) i := by
          simp [Matrix.mulVec, dotProduct]
        have hF : (Matrix.of (fun r : {i : m // i ∈ K} ↦ fun c ↦ P.F r.val c) *ᵥ θ)
              ⟨i, hi⟩ = (P.F *ᵥ θ) i := by
          simp [Matrix.mulVec, dotProduct]
        rw [hA, hF] at hrow
        exact hrow.le
      · exact hInactive i hi
    · have hrow := congrFun hActiveEq (.inr j)
      simp only [activeSetMatrix, activeSetRhsB, activeSetRhsF, Matrix.fromRows_mulVec,
        Sum.elim_inr, Pi.add_apply] at hrow
      exact hrow
  have hDual : P.IsDualFeasible θ μIneq μEq := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · by_cases hi : i ∈ K
      · have h := hDualPos ⟨i, hi⟩
        change 0 ≤ lam (.inl ⟨i, hi⟩) at h
        dsimp [μIneq, extendActiveIneqMultiplier]
        simp only [hi, ↓reduceDIte]
        exact h
      · simp [μIneq, extendActiveIneqMultiplier, hi]
    · have hStat := activeSet_stationarity hL θ
      have hMul : (activeSetMatrix P K)ᵀ *ᵥ lam = P.Aᵀ *ᵥ μIneq + P.Aeqᵀ *ᵥ μEq := by
        have hlamSplit : lam = Sum.elim (fun i : {i : m // i ∈ K} ↦ lam (.inl i))
            (fun j : s ↦ lam (.inr j)) := by ext (a | b) <;> rfl
        conv_lhs => rw [hlamSplit]
        dsimp [activeSetMatrix]
        rw [LinearProgramming.fromRows_transpose_mulVec]
        congr 1
        ext k
        simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply, μIneq]
        have hsub : (∑ i : m, P.A i k * extendActiveIneqMultiplier K lam i) =
            ∑ i ∈ K, P.A i k * extendActiveIneqMultiplier K lam i := by
          symm
          refine Finset.sum_subset (Finset.subset_univ K) fun i _ hi ↦ ?_
          dsimp [extendActiveIneqMultiplier]
          simp only [hi, ↓reduceDIte, mul_zero]
        have hval : ∀ i : {i : m // i ∈ K},
            extendActiveIneqMultiplier K lam i.val = lam (.inl i) := by
          rintro ⟨i, hi⟩
          dsimp [extendActiveIneqMultiplier]
          simp only [hi, ↓reduceDIte]
        rw [hsub, ← Finset.sum_coe_sort K]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [hval i]
      rw [add_assoc, ← hMul]
      exact hStat
  have hCs : ∀ i : m, μIneq i * ((P.b + P.F *ᵥ θ) i - (P.A *ᵥ xStar) i) = 0 := by
    intro i
    by_cases hi : i ∈ K
    · have hrow := congrFun hActiveEq (.inl ⟨i, hi⟩)
      simp only [activeSetMatrix, activeSetRhsB, activeSetRhsF, Matrix.fromRows_mulVec,
        Sum.elim_inl, Pi.add_apply] at hrow
      have hA : (Matrix.of (fun r : {i : m // i ∈ K} ↦ fun c ↦ P.A r.val c) *ᵥ xStar)
            ⟨i, hi⟩ = (P.A *ᵥ xStar) i := by
        simp [Matrix.mulVec, dotProduct]
      have hF : (Matrix.of (fun r : {i : m // i ∈ K} ↦ fun c ↦ P.F r.val c) *ᵥ θ)
            ⟨i, hi⟩ = (P.F *ᵥ θ) i := by
        simp [Matrix.mulVec, dotProduct]
      rw [hA, hF] at hrow
      simp [Pi.add_apply, hrow]
    · simp [μIneq, extendActiveIneqMultiplier, hi]
  have hKKT : P.IsKKTPoint θ xStar μIneq μEq := ⟨hPrimal, hDual, hCs⟩
  obtain ⟨hOpt, hObjEq⟩ := P.isPrimalOptimal_of_isKKTPoint hKKT
  exact ⟨hKKT, hOpt, hOpt.optVal_eq, hObjEq⟩

end ActiveSetGeneral

section CutEquivalenceMain

variable {nm nwF nwR mAw mLinkF mLinkR r : Type*}

/-- Master-variable sensitivity column block `A^v_{x_m}` (`main.tex:384-391`) extracted from the
active-set affine solution matrix `A^v` of `S.toMPLPProblem`. -/
@[expose] def mpMasterSensitivity [Fintype nm]
    [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (K : Finset (mAw ⊕ (mLinkF ⊕ mLinkR)))
    (A_AS_inv : Matrix ((nwF ⊕ nwR) ⊕ nm) ({i : mAw ⊕ (mLinkF ⊕ mLinkR) // i ∈ K} ⊕ nm) ℝ) :
    Matrix ((nwF ⊕ nwR) ⊕ nm) nm ℝ :=
  Matrix.of fun row j ↦ (activeSetAffineMatrix S.toMPLPProblem K A_AS_inv) row (.inl j)

/-- Multiparametric surrogate cut slope `(A^v_{x_m})^\top (c + H \bar{\theta})`
(Eq. (11), `main.tex:390, 400`). -/
@[expose] def mpSurrogateSlope [Fintype nm] [Fintype nwF] [Fintype nwR] [Fintype mLinkR]
    [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (K : Finset (mAw ⊕ (mLinkF ⊕ mLinkR)))
    (A_AS_inv : Matrix ((nwF ⊕ nwR) ⊕ nm) ({i : mAw ⊕ (mLinkF ⊕ mLinkR) // i ∈ K} ⊕ nm) ℝ)
    (θBar : nm ⊕ nwR ⊕ mLinkR → ℝ) : nm → ℝ :=
  (mpMasterSensitivity S K A_AS_inv)ᵀ *ᵥ (S.toMPLPProblem.c + S.toMPLPProblem.H *ᵥ θBar)

/-- Multiparametric surrogate affine Benders cut (Eq. (11)):
`xm ↦ phiBar + ((A^v_{x_m})^\top (c + H \bar{\theta})) \cdot (xm - \bar{x}_m)`. -/
@[expose] def mpSurrogateCut [Fintype nm] [Fintype nwF] [Fintype nwR] [Fintype mLinkR]
    [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (K : Finset (mAw ⊕ (mLinkF ⊕ mLinkR)))
    (A_AS_inv : Matrix ((nwF ⊕ nwR) ⊕ nm) ({i : mAw ⊕ (mLinkF ⊕ mLinkR) // i ∈ K} ⊕ nm) ℝ)
    (θBar : nm ⊕ nwR ⊕ mLinkR → ℝ) (phiBar : ℝ) (xmBar : nm → ℝ) : (nm → ℝ) → ℝ :=
  fun xm ↦ phiBar + mpSurrogateSlope S K A_AS_inv θBar ⬝ᵥ (xm - xmBar)

@[simp, grind =]
theorem mpSurrogateCut_apply [Fintype nm] [Fintype nwF] [Fintype nwR] [Fintype mLinkR]
    [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (K : Finset (mAw ⊕ (mLinkF ⊕ mLinkR)))
    (A_AS_inv : Matrix ((nwF ⊕ nwR) ⊕ nm) ({i : mAw ⊕ (mLinkF ⊕ mLinkR) // i ∈ K} ⊕ nm) ℝ)
    (θBar : nm ⊕ nwR ⊕ mLinkR → ℝ) (phiBar : ℝ) (xmBar xm : nm → ℝ) :
    mpSurrogateCut S K A_AS_inv θBar phiBar xmBar xm =
      phiBar + mpSurrogateSlope S K A_AS_inv θBar ⬝ᵥ (xm - xmBar) := rfl

/-- The `x_m` column block of `F_{AS}` for `S.toMPLPProblem` is `[0 ; I_{nm}]`, because the master
decision enters `S.toMPLPProblem` solely through the linking equality `z_w = \bar{x}_m`. -/
private theorem toMPLPProblem_activeSetRhsF_inl
    [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (K : Finset (mAw ⊕ (mLinkF ⊕ mLinkR))) :
    (Matrix.of fun row (j : nm) ↦ (activeSetRhsF S.toMPLPProblem K) row (.inl j)) =
      Matrix.fromRows (0 : Matrix {i : mAw ⊕ (mLinkF ⊕ mLinkR) // i ∈ K} nm ℝ)
        (1 : Matrix nm nm ℝ) := by
  ext (i | j) k
  · rcases i with ⟨a | b | c, hi⟩ <;> simp [activeSetRhsF, ScenarioSubproblem.toMPLPProblem]
  · simp [activeSetRhsF, ScenarioSubproblem.toMPLPProblem]

/-- **Core dual-to-mp sensitivity identity (`main.tex:400, 464-470`)**:
for any active-set multiplier `λ = activeSetMultiplier S.toMPLPProblem K A_AS_inv θBar`, the
classical Benders linking dual `-λ_{eq}` equals the mp-surrogate slope
`(A^v_{x_m})^\top (c + H \bar{\theta})`. -/
theorem activeSet_dual_eq_mpGradient [Fintype nm] [Fintype nwF] [Fintype nwR] [Fintype mLinkR]
    [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (K : Finset (mAw ⊕ (mLinkF ⊕ mLinkR)))
    (A_AS_inv : Matrix ((nwF ⊕ nwR) ⊕ nm) ({i : mAw ⊕ (mLinkF ⊕ mLinkR) // i ∈ K} ⊕ nm) ℝ)
    (θBar : nm ⊕ nwR ⊕ mLinkR → ℝ) :
    -(fun j ↦ activeSetMultiplier S.toMPLPProblem K A_AS_inv θBar (.inr j)) =
      mpSurrogateSlope S K A_AS_inv θBar := by
  let Fxm : Matrix ({i : mAw ⊕ (mLinkF ⊕ mLinkR) // i ∈ K} ⊕ nm) nm ℝ :=
    Matrix.fromRows (0 : Matrix {i : mAw ⊕ (mLinkF ⊕ mLinkR) // i ∈ K} nm ℝ)
      (1 : Matrix nm nm ℝ)
  have hAvxm : mpMasterSensitivity S K A_AS_inv = A_AS_inv * Fxm := by
    dsimp [Fxm]
    rw [← toMPLPProblem_activeSetRhsF_inl S K]
    ext row j
    simp [mpMasterSensitivity, activeSetAffineMatrix, Matrix.mul_apply]
  have hMul : Fxmᵀ *ᵥ activeSetMultiplier S.toMPLPProblem K A_AS_inv θBar =
      fun j ↦ activeSetMultiplier S.toMPLPProblem K A_AS_inv θBar (.inr j) := by
    have hsplit : activeSetMultiplier S.toMPLPProblem K A_AS_inv θBar =
        Sum.elim
          (fun i ↦ activeSetMultiplier S.toMPLPProblem K A_AS_inv θBar (.inl i))
          (fun j ↦ activeSetMultiplier S.toMPLPProblem K A_AS_inv θBar (.inr j)) := by
      ext (a | b) <;> rfl
    conv_lhs => rw [hsplit]
    dsimp [Fxm]
    rw [LinearProgramming.fromRows_transpose_mulVec, Matrix.transpose_zero, Matrix.zero_mulVec,
      Matrix.transpose_one, Matrix.one_mulVec, zero_add]
  have hNeg := congrArg (- ·) hMul
  calc -(fun j ↦ activeSetMultiplier S.toMPLPProblem K A_AS_inv θBar (.inr j))
      = Fxmᵀ *ᵥ (-(activeSetMultiplier S.toMPLPProblem K A_AS_inv θBar)) := by
        rw [← hNeg, Matrix.mulVec_neg]
    _ = Fxmᵀ *ᵥ ((A_AS_invᵀ) *ᵥ (S.toMPLPProblem.c + S.toMPLPProblem.H *ᵥ θBar)) := by
        rw [activeSetMultiplier_apply, neg_neg]
    _ = (A_AS_inv * Fxm)ᵀ *ᵥ (S.toMPLPProblem.c + S.toMPLPProblem.H *ᵥ θBar) := by
        rw [Matrix.mulVec_mulVec, ← Matrix.transpose_mul]
    _ = mpSurrogateSlope S K A_AS_inv θBar := by
        rw [← hAvxm, mpSurrogateSlope]

/-- **Main Cut Equivalence Theorem (`main.tex:398-477`, Section 2.4.1)**:
at an optimal active-set critical region for `θBar = (xmBar, cwk, qwk)` with two-sided inverse
`A_AS_inv` of `A_{AS}`:
1. The active-set affine policy `x*(θBar)` solves `S.toMPLPProblem` optimally and achieves
   `phiBar = (S.toPolyhedralSubproblem cwk qwk).valueFun xmBar`.
2. The induced dual multipliers `(muA, muC, lam)` are dual feasible for `S.toPolyhedralSubproblem`
   and attain exact dual value `phiBar` at `xmBar`.
3. The mp-surrogate cut `mpSurrogateCut` (Eq. (11)) is **pointwise identical** across
   all `xm : nm → ℝ` to the classical Benders cut `xm ↦ phiBar + lam ⬝ᵥ (xm - xmBar)`. -/
theorem cutEquivalence_classical_eq_mpSurrogate [Fintype nm] [Fintype nwF] [Fintype nwR]
    [Fintype mAw] [Fintype mLinkF] [Fintype mLinkR]
    [DecidableEq nm] [DecidableEq nwF] [DecidableEq nwR] [DecidableEq mLinkR]
    [DecidableEq (mAw ⊕ (mLinkF ⊕ mLinkR))]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (K : Finset (mAw ⊕ (mLinkF ⊕ mLinkR)))
    (A_AS_inv : Matrix ((nwF ⊕ nwR) ⊕ nm) ({i : mAw ⊕ (mLinkF ⊕ mLinkR) // i ∈ K} ⊕ nm) ℝ)
    (hL : A_AS_inv * activeSetMatrix S.toMPLPProblem K = 1)
    (hR : activeSetMatrix S.toMPLPProblem K * A_AS_inv = 1)
    (xmBar : nm → ℝ) (cwk : nwR → ℝ) (qwk : mLinkR → ℝ)
    (hθ : Sum.elim xmBar (Sum.elim cwk qwk) ∈ S.toMPLPProblem.paramSet)
    (hInactive : ∀ i, i ∉ K →
      (S.toMPLPProblem.A *ᵥ
        (activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ Sum.elim xmBar (Sum.elim cwk qwk) +
          activeSetAffineConst S.toMPLPProblem K A_AS_inv)) i ≤
        S.toMPLPProblem.b i + (S.toMPLPProblem.F *ᵥ Sum.elim xmBar (Sum.elim cwk qwk)) i)
    (hDualPos : ∀ i : {i : mAw ⊕ (mLinkF ⊕ mLinkR) // i ∈ K},
      0 ≤ activeSetMultiplier S.toMPLPProblem K A_AS_inv (Sum.elim xmBar (Sum.elim cwk qwk))
        (.inl i)) :
    let θBar := Sum.elim xmBar (Sum.elim cwk qwk)
    let xStar := activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ θBar +
      activeSetAffineConst S.toMPLPProblem K A_AS_inv
    let lamAS := activeSetMultiplier S.toMPLPProblem K A_AS_inv θBar
    let μIneq := extendActiveIneqMultiplier K lamAS
    let muA := fun i ↦ μIneq (.inl i)
    let muC := fun i ↦ μIneq (.inr i)
    let lamBenders := -(fun j ↦ lamAS (.inr j))
    let phiBar := S.toMPLPProblem.obj θBar xStar
    S.toMPLPProblem.IsPrimalOptimal θBar xStar ∧
      phiBar = (S.toPolyhedralSubproblem cwk qwk).valueFun xmBar ∧
      (S.toPolyhedralSubproblem cwk qwk).IsDualFeasible muA muC lamBenders ∧
      phiBar = (S.toPolyhedralSubproblem cwk qwk).dualObj muA muC lamBenders xmBar ∧
      lamBenders = mpSurrogateSlope S K A_AS_inv θBar ∧
      (∀ xm : nm → ℝ,
        phiBar + lamBenders ⬝ᵥ (xm - xmBar) =
          mpSurrogateCut S K A_AS_inv θBar phiBar xmBar xm) := by
  intro θBar xStar lamAS μIneq muA muC lamBenders phiBar
  obtain ⟨hKKT, hOpt, hValEq, hGapEq⟩ :=
    activeSet_isKKTPoint_and_optimal hL hR hθ hInactive hDualPos
  have hμSplit : μIneq = Sum.elim muA muC := by ext (i | j) <;> rfl
  have hDualMPLP : S.toMPLPProblem.IsDualFeasible θBar (Sum.elim muA muC)
      (fun j ↦ lamAS (.inr j)) := by
    rw [← hμSplit]
    exact hKKT.right.left
  have hDualBenders : (S.toPolyhedralSubproblem cwk qwk).IsDualFeasible muA muC lamBenders :=
    (S.toMPLPProblem_isDualFeasible_iff xmBar cwk qwk muA muC _).mp hDualMPLP
  have hValSub : phiBar = (S.toPolyhedralSubproblem cwk qwk).valueFun xmBar := by
    change S.toMPLPProblem.obj θBar xStar = (S.toPolyhedralSubproblem cwk qwk).valueFun xmBar
    rw [← hValEq, S.toMPLPProblem_optVal_eq hθ]
  have hDualObjEq :
      phiBar = (S.toPolyhedralSubproblem cwk qwk).dualObj muA muC lamBenders xmBar := by
    change S.toMPLPProblem.obj θBar xStar =
      (S.toPolyhedralSubproblem cwk qwk).dualObj muA muC lamBenders xmBar
    rw [hGapEq, ← S.toMPLPProblem_dualObj_eq xmBar cwk qwk muA muC _]
    rw [← hμSplit]
  have hSlopeEq : lamBenders = mpSurrogateSlope S K A_AS_inv θBar :=
    activeSet_dual_eq_mpGradient S K A_AS_inv θBar
  refine ⟨hOpt, hValSub, hDualBenders, hDualObjEq, hSlopeEq, fun xm ↦ ?_⟩
  rw [mpSurrogateCut_apply, hSlopeEq]

/-- **Global validity (`Optimization.IsBendersCut`) of the mp-surrogate cut**: the affine cut
`mpSurrogateCut` globally underestimates `(S.toPolyhedralSubproblem cwk qwk).valueFun` on any
master domain `P` where the subproblem is feasible. -/
theorem isBendersCut_mpSurrogate [Fintype nm] [Fintype nwF] [Fintype nwR]
    [Finite mAw] [Finite mLinkF] [Fintype mLinkR]
    [DecidableEq nm] [DecidableEq nwF] [DecidableEq nwR] [DecidableEq mLinkR]
    [DecidableEq (mAw ⊕ (mLinkF ⊕ mLinkR))]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (K : Finset (mAw ⊕ (mLinkF ⊕ mLinkR)))
    (A_AS_inv : Matrix ((nwF ⊕ nwR) ⊕ nm) ({i : mAw ⊕ (mLinkF ⊕ mLinkR) // i ∈ K} ⊕ nm) ℝ)
    (hL : A_AS_inv * activeSetMatrix S.toMPLPProblem K = 1)
    (hR : activeSetMatrix S.toMPLPProblem K * A_AS_inv = 1)
    (xmBar : nm → ℝ) (cwk : nwR → ℝ) (qwk : mLinkR → ℝ)
    (hθ : Sum.elim xmBar (Sum.elim cwk qwk) ∈ S.toMPLPProblem.paramSet)
    (hInactive : ∀ i, i ∉ K →
      (S.toMPLPProblem.A *ᵥ
        (activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ Sum.elim xmBar (Sum.elim cwk qwk) +
          activeSetAffineConst S.toMPLPProblem K A_AS_inv)) i ≤
        S.toMPLPProblem.b i + (S.toMPLPProblem.F *ᵥ Sum.elim xmBar (Sum.elim cwk qwk)) i)
    (hDualPos : ∀ i : {i : mAw ⊕ (mLinkF ⊕ mLinkR) // i ∈ K},
      0 ≤ activeSetMultiplier S.toMPLPProblem K A_AS_inv (Sum.elim xmBar (Sum.elim cwk qwk))
        (.inl i))
    {P : Set (nm → ℝ)}
    (hFeas : ∀ xm ∈ P, ∃ xw zw, (S.toPolyhedralSubproblem cwk qwk).IsPrimalFeasible xm xw zw) :
    let θBar := Sum.elim xmBar (Sum.elim cwk qwk)
    let phiBar := S.toMPLPProblem.obj θBar
      (activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ θBar +
        activeSetAffineConst S.toMPLPProblem K A_AS_inv)
    PaperLib.Optimization.IsBendersCut P (S.toPolyhedralSubproblem cwk qwk).valueFun
      (mpSurrogateCut S K A_AS_inv θBar phiBar xmBar) := by
  intro θBar phiBar
  let : Fintype mAw := Fintype.ofFinite mAw
  let : Fintype mLinkF := Fintype.ofFinite mLinkF
  obtain ⟨_, _, hDual, hDualObj, hSlope, hCutEq⟩ :=
    cutEquivalence_classical_eq_mpSurrogate S K A_AS_inv hL hR xmBar cwk qwk
      hθ hInactive hDualPos
  have hCut := PolyhedralSubproblem.isBendersCut_classicalCut hDual hDualObj hFeas
  intro xm hx
  rw [← hCutEq xm]
  exact hCut xm hx

/-- Continuous linear functional on `nm → ℝ` paired with a slope vector `v : nm → ℝ`. -/
@[expose] noncomputable def masterLinearFunctional [Fintype nm] (v : nm → ℝ) :
    StrongDual ℝ (nm → ℝ) :=
  ∑ j : nm, v j • ContinuousLinearMap.proj j

@[simp, grind =]
theorem masterLinearFunctional_apply [Fintype nm] (v xm : nm → ℝ) :
    masterLinearFunctional v xm = v ⬝ᵥ xm := by
  simp [masterLinearFunctional, dotProduct]

private lemma dotProduct_transpose_mulVec_ce {α β : Type*} [Fintype α] [Fintype β]
    (M : Matrix α β ℝ) (u : α → ℝ) (v : β → ℝ) :
    (Mᵀ *ᵥ u) ⬝ᵥ v = u ⬝ᵥ (M *ᵥ v) := by
  rw [Matrix.mulVec_transpose, ← Matrix.dotProduct_mulVec, dotProduct_comm]

/-- **Gradient of the active-set affine surrogate value (`main.tex:378-386`)**: holding `(cwk, qwk)`
fixed, the active-set objective `xm ↦ obj (xm, cwk, qwk) (A^v (xm, cwk, qwk) + b^v)` is strictly
affine in `xm` with Fréchet derivative `mpSurrogateSlope` everywhere. -/
theorem hasFDerivAt_activeSetSurrogateObj [Fintype nm] [Fintype nwF] [Fintype nwR] [Fintype mLinkR]
    [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (K : Finset (mAw ⊕ (mLinkF ⊕ mLinkR)))
    (A_AS_inv : Matrix ((nwF ⊕ nwR) ⊕ nm) ({i : mAw ⊕ (mLinkF ⊕ mLinkR) // i ∈ K} ⊕ nm) ℝ)
    (cwk : nwR → ℝ) (qwk : mLinkR → ℝ) (xm₀ : nm → ℝ) :
    let θ₀ := Sum.elim xm₀ (Sum.elim cwk qwk)
    let f : (nm → ℝ) → ℝ := fun xm ↦
      S.toMPLPProblem.obj (Sum.elim xm (Sum.elim cwk qwk))
        (activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ Sum.elim xm (Sum.elim cwk qwk) +
          activeSetAffineConst S.toMPLPProblem K A_AS_inv)
    HasFDerivAt f (masterLinearFunctional (mpSurrogateSlope S K A_AS_inv θ₀)) xm₀ := by
  intro θ₀ f
  let costVec : (nwF ⊕ nwR) ⊕ nm → ℝ := S.toMPLPProblem.c + S.toMPLPProblem.H *ᵥ θ₀
  let Avxm := mpMasterSensitivity S K A_AS_inv
  let Avθ := Matrix.of fun row (j : nwR ⊕ mLinkR) ↦
    (activeSetAffineMatrix S.toMPLPProblem K A_AS_inv) row (.inr j)
  let constTerm : ℝ :=
    costVec ⬝ᵥ (Avθ *ᵥ Sum.elim cwk qwk + activeSetAffineConst S.toMPLPProblem K A_AS_inv)
  have hf_eq : f = fun xm ↦
      (masterLinearFunctional (mpSurrogateSlope S K A_AS_inv θ₀) : (nm → ℝ) → ℝ) xm +
        constTerm := by
    ext xm
    change S.toMPLPProblem.obj (Sum.elim xm (Sum.elim cwk qwk))
        (activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ Sum.elim xm (Sum.elim cwk qwk) +
          activeSetAffineConst S.toMPLPProblem K A_AS_inv) = _
    rw [MPLPProblem.obj_eq_dotProduct]
    have hCostIndep :
        S.toMPLPProblem.c + S.toMPLPProblem.H *ᵥ Sum.elim xm (Sum.elim cwk qwk) = costVec := by
      dsimp [costVec]
      rw [S.toMPLPProblem_c_add_H_mulVec, S.toMPLPProblem_c_add_H_mulVec]
    have hSplitAv :
        activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ Sum.elim xm (Sum.elim cwk qwk) =
          Avxm *ᵥ xm + Avθ *ᵥ Sum.elim cwk qwk := by
      ext row
      simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fintype.sum_sum_type,
        Sum.elim_inl, Sum.elim_inr, Avxm, Avθ, mpMasterSensitivity, Matrix.of_apply]
    rw [hCostIndep, hSplitAv, add_assoc, dotProduct_add,
      ← dotProduct_transpose_mulVec_ce Avxm costVec xm,
      masterLinearFunctional_apply, mpSurrogateSlope]
  rw [hf_eq]
  exact (ContinuousLinearMap.hasFDerivAt _).add_const constTerm

/-- **Subproblem value-function differentiability inside a critical region (`main.tex:378-386`)**:
when the active set `K` remains primal-dual optimal in a neighborhood of `xm₀` (interior of a
critical region), `(S.toPolyhedralSubproblem cwk qwk).valueFun` is Fréchet differentiable at `xm₀`
with derivative equal to the classical Benders dual / mp-surrogate slope. -/
theorem hasFDerivAt_valueFun_of_eventually_activeSet [Fintype nm] [Fintype nwF] [Fintype nwR]
    [Finite mAw] [Finite mLinkF] [Fintype mLinkR]
    [DecidableEq nm] [DecidableEq nwF] [DecidableEq nwR] [DecidableEq mLinkR]
    [DecidableEq (mAw ⊕ (mLinkF ⊕ mLinkR))]
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (K : Finset (mAw ⊕ (mLinkF ⊕ mLinkR)))
    (A_AS_inv : Matrix ((nwF ⊕ nwR) ⊕ nm) ({i : mAw ⊕ (mLinkF ⊕ mLinkR) // i ∈ K} ⊕ nm) ℝ)
    (hL : A_AS_inv * activeSetMatrix S.toMPLPProblem K = 1)
    (hR : activeSetMatrix S.toMPLPProblem K * A_AS_inv = 1)
    (cwk : nwR → ℝ) (qwk : mLinkR → ℝ) (xm₀ : nm → ℝ)
    (hNbhd : ∀ᶠ xm in nhds xm₀,
      Sum.elim xm (Sum.elim cwk qwk) ∈ S.toMPLPProblem.paramSet ∧
      (∀ i, i ∉ K →
        (S.toMPLPProblem.A *ᵥ
          (activeSetAffineMatrix S.toMPLPProblem K A_AS_inv *ᵥ Sum.elim xm (Sum.elim cwk qwk) +
            activeSetAffineConst S.toMPLPProblem K A_AS_inv)) i ≤
          S.toMPLPProblem.b i + (S.toMPLPProblem.F *ᵥ Sum.elim xm (Sum.elim cwk qwk)) i) ∧
      (∀ i : {i : mAw ⊕ (mLinkF ⊕ mLinkR) // i ∈ K},
        0 ≤ activeSetMultiplier S.toMPLPProblem K A_AS_inv (Sum.elim xm (Sum.elim cwk qwk))
          (.inl i))) :
    let θ₀ := Sum.elim xm₀ (Sum.elim cwk qwk)
    HasFDerivAt (S.toPolyhedralSubproblem cwk qwk).valueFun
      (masterLinearFunctional (mpSurrogateSlope S K A_AS_inv θ₀)) xm₀ := by
  intro θ₀
  let : Fintype mAw := Fintype.ofFinite mAw
  let : Fintype mLinkF := Fintype.ofFinite mLinkF
  have hDeriv := hasFDerivAt_activeSetSurrogateObj S K A_AS_inv cwk qwk xm₀
  refine hDeriv.congr_of_eventuallyEq ?_
  filter_upwards [hNbhd] with xm ⟨hθ, hInact, hDual⟩
  obtain ⟨_, hVal, _⟩ :=
    cutEquivalence_classical_eq_mpSurrogate S K A_AS_inv hL hR xm cwk qwk hθ hInact hDual
  exact hVal.symm

/-- **Single-cut Algorithm 2 vs. Algorithm 1 equivalence (`main.tex:221-241, 499-537`)**:
appending the mp-surrogate cut produces the exact same `BendersIterate` (cuts, lower bound, upper
bound) as appending the classical Benders cut, preserving Algorithm 1's monotonicity, bound
bracketing, and `ε`-optimality certificates. -/
theorem mpBendersStep_eq_classical [Fintype nm] [Fintype nwF] [Fintype nwR] [Fintype mLinkR]
    [DecidableEq nm] [DecidableEq nwR] [DecidableEq mLinkR]
    (s : BendersIterate (nm → ℝ))
    (S : ScenarioSubproblem nm nwF nwR mAw mLinkF mLinkR r)
    (K : Finset (mAw ⊕ (mLinkF ⊕ mLinkR)))
    (A_AS_inv : Matrix ((nwF ⊕ nwR) ⊕ nm) ({i : mAw ⊕ (mLinkF ⊕ mLinkR) // i ∈ K} ⊕ nm) ℝ)
    (xmBar : nm → ℝ) (cwk : nwR → ℝ) (qwk : mLinkR → ℝ)
    (phiBar candObj : ℝ) :
    let θBar := Sum.elim xmBar (Sum.elim cwk qwk)
    let lamBenders := -(fun j ↦ activeSetMultiplier S.toMPLPProblem K A_AS_inv θBar (.inr j))
    s.step (mpSurrogateCut S K A_AS_inv θBar phiBar xmBar) candObj =
      s.step (fun xm ↦ phiBar + lamBenders ⬝ᵥ (xm - xmBar)) candObj := by
  intro θBar lamBenders
  have hEq : mpSurrogateCut S K A_AS_inv θBar phiBar xmBar =
      fun xm ↦ phiBar + lamBenders ⬝ᵥ (xm - xmBar) := by
    ext xm
    rw [mpSurrogateCut_apply]
    change phiBar + mpSurrogateSlope S K A_AS_inv θBar ⬝ᵥ (xm - xmBar) =
      phiBar + (-(fun j ↦ activeSetMultiplier S.toMPLPProblem K A_AS_inv θBar (.inr j))) ⬝ᵥ
        (xm - xmBar)
    rw [activeSet_dual_eq_mpGradient]
  rw [hEq]

end CutEquivalenceMain

section MultiCutAlgorithm2

/-- **Batch multi-cut Algorithm 2 vs. Algorithm 1 equivalence (`main.tex:221-241, 499-537`)**:
evaluating mp-surrogate cuts across all subproblems `w : W` simultaneously and appending the full
batch of `|W|` cuts to a `MultiCutBendersIterate` produces the exact same iterate (cuts, multi-cut
lower bound, and upper bound) as appending the classical Benders cuts. -/
theorem mpMultiCutBendersStep_eq_classical
    {W nm : Type*} {nwF nwR mAw mLinkF mLinkR r : W → Type*}
    [Fintype nm] [DecidableEq nm]
    [∀ w, Fintype (nwF w)] [∀ w, Fintype (nwR w)] [∀ w, Fintype (mLinkR w)]
    [∀ w, DecidableEq (nwR w)] [∀ w, DecidableEq (mLinkR w)]
    (s : MultiCutBendersIterate (nm → ℝ) W)
    (S : ∀ w : W, ScenarioSubproblem nm (nwF w) (nwR w) (mAw w) (mLinkF w) (mLinkR w) (r w))
    (K : ∀ w : W, Finset (mAw w ⊕ (mLinkF w ⊕ mLinkR w)))
    (A_AS_inv : ∀ w : W, Matrix ((nwF w ⊕ nwR w) ⊕ nm)
      ({i : mAw w ⊕ (mLinkF w ⊕ mLinkR w) // i ∈ K w} ⊕ nm) ℝ)
    (xmBar : nm → ℝ) (cwk : ∀ w : W, nwR w → ℝ) (qwk : ∀ w : W, mLinkR w → ℝ)
    (phiBar : W → ℝ) (candObj : ℝ) :
    let θBar := fun w ↦ Sum.elim xmBar (Sum.elim (cwk w) (qwk w))
    let lamBenders := fun w j ↦
      -activeSetMultiplier (S w).toMPLPProblem (K w) (A_AS_inv w) (θBar w) (.inr j)
    s.step (fun w ↦ mpSurrogateCut (S w) (K w) (A_AS_inv w) (θBar w) (phiBar w) xmBar)
        candObj =
      s.step (fun w xm ↦ phiBar w + lamBenders w ⬝ᵥ (xm - xmBar)) candObj := by
  intro θBar lamBenders
  have hEq : (fun w ↦ mpSurrogateCut (S w) (K w) (A_AS_inv w) (θBar w) (phiBar w) xmBar) =
      (fun w xm ↦ phiBar w + lamBenders w ⬝ᵥ (xm - xmBar)) := by
    ext w xm
    rw [mpSurrogateCut_apply]
    change phiBar w + mpSurrogateSlope (S w) (K w) (A_AS_inv w) (θBar w) ⬝ᵥ (xm - xmBar) =
      phiBar w +
        (-(fun j ↦ activeSetMultiplier (S w).toMPLPProblem (K w) (A_AS_inv w) (θBar w) (.inr j))) ⬝ᵥ
          (xm - xmBar)
    rw [activeSet_dual_eq_mpGradient]
  rw [hEq]

/-- **Full batch multi-cut Algorithm 2 step soundness (`main.tex:525-534`)**: when every subproblem
`w : W` lies in a primal-dual optimal active-set critical region `(K w, A_AS_inv w)` at
`(xmBar, cwk w, qwk w)`, the Algorithm 2 batch step coincides with classical multi-cut Algorithm 1,
computes exact subproblem values `phiBar w` and candidate upper bound `cm xmBar + ∑ w, phiBar w`,
and preserves per-subproblem `IsBendersCutFamily` validity on `P`. -/
theorem mpMultiCutBendersStep_valid
    {W nm : Type*} {nwF nwR mAw mLinkF mLinkR r : W → Type*}
    [Fintype W] [Fintype nm] [DecidableEq nm]
    [∀ w, Fintype (nwF w)] [∀ w, Fintype (nwR w)]
    [∀ w, Finite (mAw w)] [∀ w, Finite (mLinkF w)] [∀ w, Fintype (mLinkR w)]
    [∀ w, DecidableEq (nwF w)] [∀ w, DecidableEq (nwR w)] [∀ w, DecidableEq (mLinkR w)]
    [∀ w, DecidableEq (mAw w ⊕ (mLinkF w ⊕ mLinkR w))]
    (s : MultiCutBendersIterate (nm → ℝ) W)
    (P : Set (nm → ℝ)) (cm : (nm → ℝ) → ℝ)
    (S : ∀ w : W, ScenarioSubproblem nm (nwF w) (nwR w) (mAw w) (mLinkF w) (mLinkR w) (r w))
    (K : ∀ w : W, Finset (mAw w ⊕ (mLinkF w ⊕ mLinkR w)))
    (A_AS_inv : ∀ w : W, Matrix ((nwF w ⊕ nwR w) ⊕ nm)
      ({i : mAw w ⊕ (mLinkF w ⊕ mLinkR w) // i ∈ K w} ⊕ nm) ℝ)
    (hL : ∀ w, A_AS_inv w * activeSetMatrix (S w).toMPLPProblem (K w) = 1)
    (hR : ∀ w, activeSetMatrix (S w).toMPLPProblem (K w) * A_AS_inv w = 1)
    (xmBar : nm → ℝ) (cwk : ∀ w : W, nwR w → ℝ) (qwk : ∀ w : W, mLinkR w → ℝ)
    (hθ : ∀ w, Sum.elim xmBar (Sum.elim (cwk w) (qwk w)) ∈ (S w).toMPLPProblem.paramSet)
    (hInactive : ∀ w, ∀ i, i ∉ K w →
      ((S w).toMPLPProblem.A *ᵥ
        (activeSetAffineMatrix (S w).toMPLPProblem (K w) (A_AS_inv w) *ᵥ
            Sum.elim xmBar (Sum.elim (cwk w) (qwk w)) +
          activeSetAffineConst (S w).toMPLPProblem (K w) (A_AS_inv w))) i ≤
        (S w).toMPLPProblem.b i +
          ((S w).toMPLPProblem.F *ᵥ Sum.elim xmBar (Sum.elim (cwk w) (qwk w))) i)
    (hDualPos : ∀ w, ∀ i : {i : mAw w ⊕ (mLinkF w ⊕ mLinkR w) // i ∈ K w},
      0 ≤ activeSetMultiplier (S w).toMPLPProblem (K w) (A_AS_inv w)
        (Sum.elim xmBar (Sum.elim (cwk w) (qwk w))) (.inl i))
    (hFeas : ∀ w, ∀ xm ∈ P, ∃ xw zw,
      ((S w).toPolyhedralSubproblem (cwk w) (qwk w)).IsPrimalFeasible xm xw zw)
    (hCuts : ∀ w, PaperLib.Optimization.IsBendersCutFamily P
      (fun xm ↦ ((S w).toPolyhedralSubproblem (cwk w) (qwk w)).valueFun xm) (s.cuts w)) :
    let θBar := fun w ↦ Sum.elim xmBar (Sum.elim (cwk w) (qwk w))
    let phiBar := fun w ↦ (S w).toMPLPProblem.obj (θBar w)
      (activeSetAffineMatrix (S w).toMPLPProblem (K w) (A_AS_inv w) *ᵥ θBar w +
        activeSetAffineConst (S w).toMPLPProblem (K w) (A_AS_inv w))
    let lamBenders := fun w j ↦
      -activeSetMultiplier (S w).toMPLPProblem (K w) (A_AS_inv w) (θBar w) (.inr j)
    let candObj := cm xmBar + ∑ w : W, phiBar w
    let nextS := s.step (fun w ↦ mpSurrogateCut (S w) (K w) (A_AS_inv w) (θBar w)
      (phiBar w) xmBar) candObj
    nextS = s.step (fun w xm ↦ phiBar w + lamBenders w ⬝ᵥ (xm - xmBar)) candObj ∧
      (∀ w, phiBar w = ((S w).toPolyhedralSubproblem (cwk w) (qwk w)).valueFun xmBar) ∧
      candObj = cm xmBar +
        ∑ w : W, ((S w).toPolyhedralSubproblem (cwk w) (qwk w)).valueFun xmBar ∧
      ∀ w, PaperLib.Optimization.IsBendersCutFamily P
        (fun xm ↦ ((S w).toPolyhedralSubproblem (cwk w) (qwk w)).valueFun xm) (nextS.cuts w) := by
  intro θBar phiBar lamBenders candObj nextS
  have hStep : nextS =
      s.step (fun w xm ↦ phiBar w + lamBenders w ⬝ᵥ (xm - xmBar)) candObj :=
    mpMultiCutBendersStep_eq_classical s S K A_AS_inv xmBar cwk qwk phiBar candObj
  have hPhi : ∀ w, phiBar w = ((S w).toPolyhedralSubproblem (cwk w) (qwk w)).valueFun xmBar := by
    intro w
    let : Fintype (mAw w) := Fintype.ofFinite (mAw w)
    let : Fintype (mLinkF w) := Fintype.ofFinite (mLinkF w)
    exact (cutEquivalence_classical_eq_mpSurrogate (S w) (K w) (A_AS_inv w) (hL w) (hR w)
      xmBar (cwk w) (qwk w) (hθ w) (hInactive w) (hDualPos w)).right.left
  have hCand : candObj = cm xmBar +
      ∑ w : W, ((S w).toPolyhedralSubproblem (cwk w) (qwk w)).valueFun xmBar := by
    dsimp only [candObj]
    congr 1
    exact Finset.sum_congr rfl fun w _ ↦ hPhi w
  have hNextCuts : ∀ w, PaperLib.Optimization.IsBendersCutFamily P
      (fun xm ↦ ((S w).toPolyhedralSubproblem (cwk w) (qwk w)).valueFun xm) (nextS.cuts w) := by
    intro w ℓ
    have hℓ : ∀ i : Fin (s.nIters + 1),
        PaperLib.Optimization.IsBendersCut P
          (fun xm ↦ ((S w).toPolyhedralSubproblem (cwk w) (qwk w)).valueFun xm)
          ((s.step (fun w ↦ mpSurrogateCut (S w) (K w) (A_AS_inv w) (θBar w) (phiBar w) xmBar)
            candObj).cuts w i) := by
      intro i
      rw [MultiCutBendersIterate.step_cuts]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · rw [Fin.snoc_last]
        exact isBendersCut_mpSurrogate (S w) (K w) (A_AS_inv w) (hL w) (hR w)
          xmBar (cwk w) (qwk w) (hθ w) (hInactive w) (hDualPos w) (hFeas w)
      · rw [Fin.snoc_castSucc]
        exact hCuts w j
    exact hℓ ℓ
  exact ⟨hStep, hPhi, hCand, hNextCuts⟩

end MultiCutAlgorithm2

end ActiveSetAndCutEquivalence

/-! ### 3. Counterexamples to Source Discrepancies (`main.tex:327-333`, `main.tex:444-451`) -/

section CutEquivalenceErrata

/-- Literal printed objective of `main.tex:328-333` (`c = [[0, c_{w,f}], 0]`,
`H = [[0, 0, 0], [I, 0, 0]]`) on 1-dimensional blocks: swaps `[c_{w,f}, 0]` and places `I` in
the `(z_w, \bar{x}_m)` block instead of `(x_{w,r}, c_{w,k})`. -/
@[expose] def printedSubproblemMPObjective (cwf xmBar xwf xwr zw : ℝ) : ℝ :=
  (0 * xwf + cwf * xwr + 0 * zw) + (xmBar * zw)

/-- **Source block-indexing discrepancy counterexample (`main.tex:327-333`)**: there exist
`cwf, cwk, xmBar, xwf, xwr, zw` with linking equality `zw = xmBar` where the literal `(c, H)`
definition printed in `main.tex:328-333` disagrees with Eq. (9) (`main.tex:310`), and strictly
changes value when `xmBar` varies. -/
theorem erratum_printedSubproblemBlocks_mismatch :
    ∃ (cwf cwk xmBar xwf xwr zw : ℝ),
      zw = xmBar ∧
      printedSubproblemMPObjective cwf xmBar xwf xwr zw ≠ cwf * xwf + cwk * xwr ∧
      printedSubproblemMPObjective cwf 2 xwf xwr 2 ≠
        printedSubproblemMPObjective cwf 1 xwf xwr 1 := by
  refine ⟨2, 5, 1, 1, 0, 1, rfl, ?_, ?_⟩ <;> norm_num [printedSubproblemMPObjective]

/-- Literal printed dual feasibility condition (`main.tex:447-448`, Eq. (15)):
`A_{AS}^\top λ ≥ c + H θ` and `λ ≥ 0`. -/
@[expose] def printedActiveSetDualFeasible {ιx ιAS : Type*} [Fintype ιAS]
    (A_AS : Matrix ιAS ιx ℝ) (cost : ιx → ℝ) (lam : ιAS → ℝ) : Prop :=
  (∀ j : ιx, cost j ≤ (A_ASᵀ *ᵥ lam) j) ∧ ∀ i : ιAS, 0 ≤ lam i

/-- **Source active-set dual discrepancy counterexample (`main.tex:436-470`, Eq. (15))**:
for the 1×1 invertible active-set equality LP `min { 1*x | 1*x = 1 }` (`A_AS = 1, b_AS = 1,
c = 1, H = 0`), the optimal primal value is `1` and the KKT multiplier (`main.tex:436`) is
`λ = -1`; however:
1. `λ = -1` fails the printed dual feasibility inequalities (`λ ≥ 0` and `A_ASᵀ λ ≥ c`),
2. the printed dual feasible objective `{ λᵀ (b_AS + F_AS θ) | A_ASᵀ λ ≥ c ∧ λ ≥ 0 }` is
   unbounded above, and
3. the corrected sign-unrestricted equality dual (`A_ASᵀ ν = c + H θ`, with `ν = -λ = 1`) attains
   the exact primal optimum `1`. -/
theorem erratum_activeSetPrintedDual_unbounded :
    let P : MPLPProblem (Fin 1) (Fin 1) Empty (Fin 1) (Fin 2) :=
      { c := fun _ ↦ 1
        H := 0
        A := 0
        b := 0
        F := 0
        Aeq := 1
        beq := fun _ ↦ 1
        Feq := 0
        Aθ := Matrix.of fun i _ ↦ if i = 0 then 1 else -1
        bθ := fun _ ↦ 1 }
    let K : Finset Empty := ∅
    let A_AS : Matrix ({i : Empty // i ∈ K} ⊕ Fin 1) (Fin 1) ℝ := activeSetMatrix P K
    let A_AS_inv : Matrix (Fin 1) ({i : Empty // i ∈ K} ⊕ Fin 1) ℝ :=
      Matrix.of fun _ _ ↦ 1
    let θ : Fin 1 → ℝ := 0
    let lam := activeSetMultiplier P K A_AS_inv θ
    let ν := -lam
    IsCompact P.paramSet ∧
      P.paramSet = {θ' : Fin 1 → ℝ | -1 ≤ θ' 0 ∧ θ' 0 ≤ 1} ∧
      A_AS_inv * A_AS = 1 ∧
      A_AS * A_AS_inv = 1 ∧
      P.optVal θ = 1 ∧
      lam (.inr 0) = -1 ∧
      ¬ printedActiveSetDualFeasible A_AS (P.c + P.H *ᵥ θ) lam ∧
      ¬ BddAbove {z : ℝ | ∃ μ, printedActiveSetDualFeasible A_AS (P.c + P.H *ᵥ θ) μ ∧
        z = μ ⬝ᵥ (activeSetRhsB P K + activeSetRhsF P K *ᵥ θ)} ∧
      (A_ASᵀ *ᵥ ν = P.c + P.H *ᵥ θ ∧
        ν ⬝ᵥ (activeSetRhsB P K + activeSetRhsF P K *ᵥ θ) = 1) := by
  intro P K A_AS A_AS_inv θ lam ν
  have hParamEq : P.paramSet = {θ' : Fin 1 → ℝ | -1 ≤ θ' 0 ∧ θ' 0 ≤ 1} := by
    ext θ'
    simp only [MPLPProblem.mem_paramSet_iff, Set.mem_ofPred_eq, Fin.forall_fin_two,
      Matrix.mulVec, dotProduct, Fin.sum_univ_one, P, Matrix.of_apply]
    norm_num
    constructor <;> intro h <;> constructor <;> linarith
  have hCompact : IsCompact P.paramSet := by
    rw [hParamEq]
    have hPi : {θ' : Fin 1 → ℝ | -1 ≤ θ' 0 ∧ θ' 0 ≤ 1} =
        Set.univ.pi (fun _ : Fin 1 ↦ Set.Icc (-1 : ℝ) 1) := by
      ext θ'
      simp [Fin.forall_fin_one, Set.Icc]
    rw [hPi]
    exact isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hL : A_AS_inv * A_AS = 1 := by
    ext j k
    fin_cases j; fin_cases k
    simp [A_AS, A_AS_inv, activeSetMatrix, P, Matrix.mul_apply]
  have hR : A_AS * A_AS_inv = 1 := by
    ext (⟨i, hi⟩ | j) (⟨i', hi'⟩ | j')
    · exact Empty.elim i
    · exact Empty.elim i
    · exact Empty.elim i'
    · fin_cases j; fin_cases j'
      simp [A_AS, A_AS_inv, activeSetMatrix, P, Matrix.mul_apply]
  have hθ : θ ∈ P.paramSet := by
    rw [hParamEq]
    simp [θ]
  have hVal : P.optVal θ = 1 := by
    have hPrimal : P.IsPrimalOptimal θ (fun _ ↦ 1) := by
      refine ⟨⟨hθ, fun i ↦ Empty.elim i, fun j ↦ ?_⟩, fun x' hx' ↦ ?_⟩
      · fin_cases j; simp [P, θ]
      · have h0 := hx'.right.right 0
        simpa [P, θ, MPLPProblem.obj_apply, dotProduct] using h0.ge
    rw [hPrimal.optVal_eq]
    simp [P, θ, MPLPProblem.obj_apply, dotProduct]
  have hlam : lam (.inr 0) = -1 := by
    simp [lam, activeSetMultiplier_apply, A_AS_inv, P, θ, Matrix.mulVec, dotProduct]
  have hNotPrinted : ¬ printedActiveSetDualFeasible A_AS (P.c + P.H *ᵥ θ) lam := by
    rintro ⟨_, hnn⟩
    have h0 := hnn (.inr 0)
    rw [hlam] at h0
    linarith
  have hUnbdd : ¬ BddAbove {z : ℝ | ∃ μ, printedActiveSetDualFeasible A_AS (P.c + P.H *ᵥ θ) μ ∧
      z = μ ⬝ᵥ (activeSetRhsB P K + activeSetRhsF P K *ᵥ θ)} := by
    rintro ⟨M, hM⟩
    let μ : ({i : Empty // i ∈ K} ⊕ Fin 1) → ℝ :=
      Sum.elim (fun e ↦ Empty.elim e.val) (fun _ ↦ max 1 (M + 1))
    have hμFeas : printedActiveSetDualFeasible A_AS (P.c + P.H *ᵥ θ) μ := by
      refine ⟨fun j ↦ ?_, fun i ↦ ?_⟩
      · fin_cases j
        simp [A_AS, activeSetMatrix, P, θ, μ, Matrix.mulVec, dotProduct]
      · rcases i with ⟨e, _⟩ | j
        · exact Empty.elim e
        · simp [μ, le_trans zero_le_one (le_max_left _ _)]
    have hmem : μ ⬝ᵥ (activeSetRhsB P K + activeSetRhsF P K *ᵥ θ) ∈
        {z : ℝ | ∃ μ, printedActiveSetDualFeasible A_AS (P.c + P.H *ᵥ θ) μ ∧
          z = μ ⬝ᵥ (activeSetRhsB P K + activeSetRhsF P K *ᵥ θ)} :=
      ⟨μ, hμFeas, rfl⟩
    have hle := hM hmem
    have hEval : μ ⬝ᵥ (activeSetRhsB P K + activeSetRhsF P K *ᵥ θ) = max 1 (M + 1) := by
      simp [μ, activeSetRhsB, activeSetRhsF, P, θ, dotProduct]
    rw [hEval] at hle
    have hlt : M < max 1 (M + 1) := lt_max_of_lt_right (lt_add_one M)
    linarith
  have hStatCorr : A_ASᵀ *ᵥ ν = P.c + P.H *ᵥ θ := by
    have hst := activeSet_stationarity hL θ
    change P.c + P.H *ᵥ θ + A_ASᵀ *ᵥ lam = 0 at hst
    ext k
    have hk := congrFun hst k
    simp only [ν, Matrix.mulVec_neg, Pi.neg_apply, Pi.add_apply, Pi.zero_apply] at hk ⊢
    linarith
  have hDualValCorr : ν ⬝ᵥ (activeSetRhsB P K + activeSetRhsF P K *ᵥ θ) = 1 := by
    simp [ν, lam, activeSetMultiplier_apply, activeSetRhsB, activeSetRhsF, A_AS_inv, P, θ,
      dotProduct, Matrix.mulVec]
  exact ⟨hCompact, hParamEq, hL, hR, hVal, hlam, hNotPrinted, hUnbdd, hStatCorr, hDualValCorr⟩

end CutEquivalenceErrata

attribute [nolint defsWithUnderscore]
  ScenarioSubproblem.cwf ScenarioSubproblem.Aw ScenarioSubproblem.bw ScenarioSubproblem.Cw
  ScenarioSubproblem.Dw ScenarioSubproblem.qwf ScenarioSubproblem.Aθ ScenarioSubproblem.bθ
  ScenarioSubproblem.toPolyhedralSubproblem ScenarioSubproblem.toMPLPProblem activeSetMatrix
  activeSetRhsB activeSetRhsF activeSetAffineMatrix activeSetAffineConst activeSetMultiplier
  activeSetPiece extendActiveIneqMultiplier mpMasterSensitivity mpSurrogateSlope mpSurrogateCut
  masterLinearFunctional printedSubproblemMPObjective printedActiveSetDualFeasible

end Papers.arxiv_2508_01100
