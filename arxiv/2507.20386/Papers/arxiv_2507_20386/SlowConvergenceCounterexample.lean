module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Brosch, Jan Schwiddessen, Angelika
   Wiegele, "The Augmented Mixing Method: Computing High-Accuracy Primal-Dual Solutions to
   Large-Scale SDPs via Column Updates", arXiv:2507.20386, https://arxiv.org/abs/2507.20386,
   DOI: https://doi.org/10.1080/10556788.2026.2683647. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2507_20386.StallingCounterexample

import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Slow-Convergence Counterexample for the Augmented Mixing Method

Formalization of the $3\times 3 + 1\times 1$ slow-convergence SDP counterexample from Section 4.5
(`sec:fail`, `main.tex:590-605`) of Brosch, Schwiddessen, and Wiegele (`arXiv:2507.20386`,
DOI `10.1080/10556788.2026.2683647`) under standard Lean axioms:

1. **Problem data and standing assumptions**: `slowConvergenceC0`, `slowConvergenceJ3`,
   `slowConvergenceI3`, `slowConvergenceMultiSdp`, `slowConvergenceMixedSdp`, and
   `slowConvergence_slater_and_linearIndep` (linear independence, primal/dual Slater strict
   feasibility, Barvinok–Pataki ranks `![2, 1]` and `2`, and initial penalty `√3`).
2. **KKT optimality and uniqueness**: `slowConvergenceOptPrimal`, `slowConvergenceOptFactor`,
   and `slowConvergence_kkt_and_unique_optimal` (KKT optimality, zero optimal value, zero stopping
   error, and strict uniqueness of both the primal and dual optima).
3. **Slow-convergence mechanism**: `slowConvergenceNearOptFactor` and
   `slowConvergence_nearOpt_small_dual_step` (shrinking dual updates `p * μ * ε₁` and penalty
   increase triggered via `penaltyRatio = ε₁ / (μ * (ε₀ - ε₁))`).

## Main declarations

- `Papers.arxiv_2507_20386.slowConvergenceC0`, `Papers.arxiv_2507_20386.slowConvergenceJ3`,
  `Papers.arxiv_2507_20386.slowConvergenceI3`,
  `Papers.arxiv_2507_20386.slowConvergenceMultiSdp`,
  `Papers.arxiv_2507_20386.slowConvergenceMixedSdp`,
  `Papers.arxiv_2507_20386.slowConvergence_slater_and_linearIndep`,
  `Papers.arxiv_2507_20386.slowConvergenceOptPrimal`,
  `Papers.arxiv_2507_20386.slowConvergenceOptFactor`,
  `Papers.arxiv_2507_20386.slowConvergence_kkt_and_unique_optimal`,
  `Papers.arxiv_2507_20386.slowConvergenceNearOptFactor`,
  `Papers.arxiv_2507_20386.slowConvergence_nearOpt_small_dual_step`.

## Source correspondence

- Section 4.5 (`sec:fail`, slow-convergence $3\times 3 + 1\times 1$ SDP, `main.tex:590-605`).

## Formalization Notes

None.
-/

public section

open Matrix Set
open scoped InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2507_20386

/-! ### Private algebraic and block-diagonal utilities -/

private lemma fin1_sq_pos {x : Fin 1 → ℝ} (hx : x ≠ 0) : 0 < x 0 ^ 2 :=
  sq_pos_of_ne_zero fun h0 ↦ hx (funext fun i ↦ Fin.fin_one_eq_zero i ▸ h0)

private lemma fin3_sq_pos {x : Fin 3 → ℝ} (hx : x ≠ 0) :
    0 < x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
  have hne : x 0 ≠ 0 ∨ x 1 ≠ 0 ∨ x 2 ≠ 0 := by
    by_contra h0; push Not at h0
    exact hx (funext fun i ↦ by fin_cases i <;> simp [h0.1, h0.2.1, h0.2.2])
  rcases hne with h0 | h1 | h2 <;>
    [nlinarith [sq_pos_of_ne_zero h0, sq_nonneg (x 1), sq_nonneg (x 2)];
     nlinarith [sq_pos_of_ne_zero h1, sq_nonneg (x 0), sq_nonneg (x 2)];
     nlinarith [sq_pos_of_ne_zero h2, sq_nonneg (x 0), sq_nonneg (x 1)]]

private lemma finSigma_31_00 :
    finSigmaFinEquiv (n := ![3, 1]) ⟨0, ⟨0, by decide⟩⟩ = (0 : Fin 4) := by ext; simp
private lemma finSigma_31_01 :
    finSigmaFinEquiv (n := ![3, 1]) ⟨0, ⟨1, by decide⟩⟩ = (1 : Fin 4) := by ext; simp
private lemma finSigma_31_02 :
    finSigmaFinEquiv (n := ![3, 1]) ⟨0, ⟨2, by decide⟩⟩ = (2 : Fin 4) := by ext; simp
private lemma finSigma_31_1 :
    finSigmaFinEquiv (n := ![3, 1]) ⟨1, ⟨0, by decide⟩⟩ = (3 : Fin 4) := by ext; simp

private lemma blockDiag_31_entry
    (A : ∀ r : Fin 2, Matrix.SymmFrobenius (Fin ((![3, 1] : Fin 2 → ℕ) r)))
    {a b : Fin 4} {r₁ r₂ : Fin 2} {k₁ : Fin ((![3, 1] : Fin 2 → ℕ) r₁)}
    {k₂ : Fin ((![3, 1] : Fin 2 → ℕ) r₂)}
    (ha : a.1 = (finSigmaFinEquiv ⟨r₁, k₁⟩).1) (hb : b.1 = (finSigmaFinEquiv ⟨r₂, k₂⟩).1) :
    ((blockDiagSymm A).toMatrix : Matrix (Fin 4) (Fin 4) ℝ) a b =
      (blockDiagSymm A).toMatrix (finSigmaFinEquiv ⟨r₁, k₁⟩) (finSigmaFinEquiv ⟨r₂, k₂⟩) :=
  congrArg₂ (blockDiagSymm A).toMatrix (Fin.ext ha) (Fin.ext hb)

private lemma toMatrix_multiDualSlack_mb0 {q : ℕ} {n : Fin q → ℕ} {mₐ : ℕ}
    (M : MultiBlockSdp n mₐ 0) (yₐ : EuclideanSpace ℝ (Fin mₐ))
    (y_b : EuclideanSpace ℝ (Fin 0)) (r : Fin q) :
    (M.dualSlack yₐ y_b r).toMatrix =
      (M.C r).toMatrix - ∑ i : Fin mₐ, yₐ.ofLp i • (M.A i r).toMatrix := by
  rw [MultiBlockSdp.dualSlack_apply, Subsingleton.elim y_b 0, MultiBlockSdp.ineqAdjoint_def,
    Finset.univ_eq_empty, Finset.sum_empty, sub_zero, map_sub, MultiBlockSdp.eqAdjoint_def]
  simp

/-! ### Slow-convergence 3×3 + 1×1 SDP -/

section SlowConvergenceExample

/-- Symmetric $3\times 3$ cost matrix $\begin{pmatrix} 1 & 1 & 0 \\ 1 & 1 & 0 \\ 0 & 0 & 0
\end{pmatrix}$ in `Matrix.SymmFrobenius (Fin 3)`. -/
@[expose] def slowConvergenceC0 : Matrix.SymmFrobenius (Fin 3) :=
  Matrix.SymmFrobenius.ofIsSymm
    (Matrix.of fun i j : Fin 3 ↦ if i.1 ≤ 1 ∧ j.1 ≤ 1 then (1 : ℝ) else 0)
    (by ext i j; simp only [Matrix.transpose_apply, Matrix.of_apply]; split_ifs <;> tauto)

@[simp, grind =] lemma slowConvergenceC0_apply (i j : Fin 3) :
    slowConvergenceC0.toMatrix i j = if i.1 ≤ 1 ∧ j.1 ≤ 1 then (1 : ℝ) else 0 := rfl

/-- Symmetric $3\times 3$ all-ones matrix $J_3$ in `Matrix.SymmFrobenius (Fin 3)`. -/
@[expose] def slowConvergenceJ3 : Matrix.SymmFrobenius (Fin 3) :=
  Matrix.SymmFrobenius.ofIsSymm (Matrix.of fun _ _ : Fin 3 ↦ (1 : ℝ)) (by ext; rfl)

@[simp, grind =] lemma slowConvergenceJ3_apply (i j : Fin 3) :
    slowConvergenceJ3.toMatrix i j = 1 := rfl

/-- Symmetric $3\times 3$ identity matrix $I_3$ in `Matrix.SymmFrobenius (Fin 3)`. -/
@[expose] def slowConvergenceI3 : Matrix.SymmFrobenius (Fin 3) :=
  Matrix.SymmFrobenius.ofIsSymm (1 : Matrix (Fin 3) (Fin 3) ℝ) Matrix.isSymm_one

@[simp, grind =] lemma slowConvergenceI3_apply (i j : Fin 3) :
    slowConvergenceI3.toMatrix i j = if i = j then 1 else 0 := by
  change (1 : Matrix (Fin 3) (Fin 3) ℝ) i j = _; simp [Matrix.one_apply]

/-- Two-block slow-convergence SDP (`sec:fail`, $3\times 3 + 1\times 1$). -/
@[expose] def slowConvergenceMultiSdp : MultiBlockSdp ![3, 1] 2 0 where
  C r := match r with | 0 => slowConvergenceC0 | 1 => scalarSymm 1
  A i r := match i, r with
    | 0, 0 => slowConvergenceI3 | 0, 1 => scalarSymm 1
    | 1, 0 => slowConvergenceJ3 | 1, 1 => scalarSymm 1
  B := Fin.elim0
  a := ![4, 4]
  b := Fin.elim0

@[simp, grind =] lemma slowConvergenceMultiSdp_C_zero :
    slowConvergenceMultiSdp.C 0 = slowConvergenceC0 := rfl
@[simp, grind =] lemma slowConvergenceMultiSdp_C_one :
    slowConvergenceMultiSdp.C 1 = scalarSymm 1 := rfl
@[simp, grind =] lemma slowConvergenceMultiSdp_A_zero_zero :
    slowConvergenceMultiSdp.A 0 0 = slowConvergenceI3 := rfl
@[simp, grind =] lemma slowConvergenceMultiSdp_A_zero_one :
    slowConvergenceMultiSdp.A 0 1 = scalarSymm 1 := rfl
@[simp, grind =] lemma slowConvergenceMultiSdp_A_one_zero :
    slowConvergenceMultiSdp.A 1 0 = slowConvergenceJ3 := rfl
@[simp, grind =] lemma slowConvergenceMultiSdp_A_one_one :
    slowConvergenceMultiSdp.A 1 1 = scalarSymm 1 := rfl
@[simp, grind =] lemma slowConvergenceMultiSdp_a_zero : slowConvergenceMultiSdp.a 0 = 4 := rfl
@[simp, grind =] lemma slowConvergenceMultiSdp_a_one : slowConvergenceMultiSdp.a 1 = 4 := rfl

/-- Canonical $4\times 4$ single-block embedding of `slowConvergenceMultiSdp`. -/
abbrev slowConvergenceMixedSdp : MixedSdp 4 2 0 := slowConvergenceMultiSdp.toMixedSdp

private lemma inner_slowC0 (X : Matrix.SymmFrobenius (Fin 3)) :
    inner ℝ slowConvergenceC0 X =
      X.toMatrix 0 0 + X.toMatrix 0 1 + (X.toMatrix 1 0 + X.toMatrix 1 1) := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, slowConvergenceC0_apply]; norm_num

private lemma inner_slowI3 (X : Matrix.SymmFrobenius (Fin 3)) :
    inner ℝ slowConvergenceI3 X = X.toMatrix 0 0 + X.toMatrix 1 1 + X.toMatrix 2 2 := by
  rw [Matrix.SymmFrobenius.inner_eq_sum, Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, slowConvergenceI3_apply]; norm_num

private lemma inner_slowJ3 (X : Matrix.SymmFrobenius (Fin 3)) :
    inner ℝ slowConvergenceJ3 X = ∑ i : Fin 3, ∑ j : Fin 3, X.toMatrix i j := by
  rw [Matrix.SymmFrobenius.inner_eq_sum]; simp [slowConvergenceJ3_apply]

private lemma inner_slowC0_blk (X : Matrix.SymmFrobenius (Fin ((![3, 1] : Fin 2 → ℕ) 0))) :
    inner ℝ (slowConvergenceMultiSdp.C 0) X =
      X.toMatrix ⟨0, by decide⟩ ⟨0, by decide⟩ + X.toMatrix ⟨0, by decide⟩ ⟨1, by decide⟩ +
        (X.toMatrix ⟨1, by decide⟩ ⟨0, by decide⟩ + X.toMatrix ⟨1, by decide⟩ ⟨1, by decide⟩) :=
  inner_slowC0 X

private lemma inner_slowI3_blk (X : Matrix.SymmFrobenius (Fin ((![3, 1] : Fin 2 → ℕ) 0))) :
    inner ℝ (slowConvergenceMultiSdp.A 0 0) X =
      X.toMatrix ⟨0, by decide⟩ ⟨0, by decide⟩ + X.toMatrix ⟨1, by decide⟩ ⟨1, by decide⟩ +
        X.toMatrix ⟨2, by decide⟩ ⟨2, by decide⟩ :=
  inner_slowI3 X

private lemma inner_slowJ3_blk (X : Matrix.SymmFrobenius (Fin ((![3, 1] : Fin 2 → ℕ) 0))) :
    inner ℝ (slowConvergenceMultiSdp.A 1 0) X =
      ∑ i : Fin 3, ∑ j : Fin 3, X.toMatrix ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ :=
  inner_slowJ3 X

private lemma inner_slowC1_blk (X : Matrix.SymmFrobenius (Fin ((![3, 1] : Fin 2 → ℕ) 1))) :
    inner ℝ (slowConvergenceMultiSdp.C 1) X = X.toMatrix ⟨0, by decide⟩ ⟨0, by decide⟩ :=
  (inner_scalarSymm_left 1 X).trans (one_mul _)

private lemma inner_slowA01_blk (X : Matrix.SymmFrobenius (Fin ((![3, 1] : Fin 2 → ℕ) 1))) :
    inner ℝ (slowConvergenceMultiSdp.A 0 1) X = X.toMatrix ⟨0, by decide⟩ ⟨0, by decide⟩ :=
  (inner_scalarSymm_left 1 X).trans (one_mul _)

private lemma inner_slowA11_blk (X : Matrix.SymmFrobenius (Fin ((![3, 1] : Fin 2 → ℕ) 1))) :
    inner ℝ (slowConvergenceMultiSdp.A 1 1) X = X.toMatrix ⟨0, by decide⟩ ⟨0, by decide⟩ :=
  (inner_scalarSymm_left 1 X).trans (one_mul _)

private lemma castSucc_zero_fin3 : (0 : Fin 3).castSucc = (0 : Fin 4) := rfl
private lemma castSucc_one_fin3 : (1 : Fin 3).castSucc = (1 : Fin 4) := rfl
private lemma castSucc_two_fin3 : (2 : Fin 3).castSucc = (2 : Fin 4) := rfl

private lemma blockDiag_31_blk0
    (A : ∀ r : Fin 2, Matrix.SymmFrobenius (Fin ((![3, 1] : Fin 2 → ℕ) r))) (i j : Fin 3) :
    ((blockDiagSymm A).toMatrix : Matrix (Fin 4) (Fin 4) ℝ) i.castSucc j.castSucc =
      (A 0).toMatrix ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ :=
  (blockDiag_31_entry A (r₁ := 0) (r₂ := 0) (k₁ := ⟨i.1, i.2⟩) (k₂ := ⟨j.1, j.2⟩)
    (by simp) (by simp)).trans (toMatrix_blockDiagSymm_apply_eq A 0 _ _)

private lemma blockDiag_31_blk1
    (A : ∀ r : Fin 2, Matrix.SymmFrobenius (Fin ((![3, 1] : Fin 2 → ℕ) r))) :
    ((blockDiagSymm A).toMatrix : Matrix (Fin 4) (Fin 4) ℝ) (3 : Fin 4) (3 : Fin 4) =
      (A 1).toMatrix ⟨0, by decide⟩ ⟨0, by decide⟩ :=
  (blockDiag_31_entry A (r₁ := 1) (r₂ := 1) (k₁ := ⟨0, by decide⟩) (k₂ := ⟨0, by decide⟩)
    (by simp) (by simp)).trans (toMatrix_blockDiagSymm_apply_eq A 1 _ _)

private lemma blockDiag_31_off01
    (A : ∀ r : Fin 2, Matrix.SymmFrobenius (Fin ((![3, 1] : Fin 2 → ℕ) r))) (i : Fin 3) :
    ((blockDiagSymm A).toMatrix : Matrix (Fin 4) (Fin 4) ℝ) i.castSucc (3 : Fin 4) = 0 ∧
      ((blockDiagSymm A).toMatrix : Matrix (Fin 4) (Fin 4) ℝ) (3 : Fin 4) i.castSucc = 0 :=
  ⟨(blockDiag_31_entry A (r₁ := 0) (r₂ := 1) (k₁ := ⟨i.1, i.2⟩) (k₂ := ⟨0, by decide⟩)
      (by simp) (by simp)).trans (toMatrix_blockDiagSymm_apply_ne A (by decide) _ _),
   (blockDiag_31_entry A (r₁ := 1) (r₂ := 0) (k₁ := ⟨0, by decide⟩) (k₂ := ⟨i.1, i.2⟩)
      (by simp) (by simp)).trans (toMatrix_blockDiagSymm_apply_ne A (by decide) _ _)⟩

private lemma inner_blockDiag_31
    (A : ∀ r : Fin 2, Matrix.SymmFrobenius (Fin ((![3, 1] : Fin 2 → ℕ) r)))
    (X : Matrix.SymmFrobenius (Fin 4)) :
    let B : Matrix.SymmFrobenius (Fin 4) := blockDiagSymm A
    inner ℝ B X =
      (∑ i : Fin 3, ∑ j : Fin 3,
        (A 0).toMatrix ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ * X.toMatrix i.castSucc j.castSucc) +
      (A 1).toMatrix ⟨0, by decide⟩ ⟨0, by decide⟩ * X.toMatrix 3 3 := by
  intro B; rw [Matrix.SymmFrobenius.inner_eq_sum, Fin.sum_univ_four, Fin.sum_univ_three]
  simp only [Fin.sum_univ_four, Fin.sum_univ_three]
  have e : ∀ i j : Fin 3, B.toMatrix i.castSucc j.castSucc =
      (A 0).toMatrix ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ := blockDiag_31_blk0 A
  have e3 : B.toMatrix (3 : Fin 4) (3 : Fin 4) =
      (A 1).toMatrix ⟨0, by decide⟩ ⟨0, by decide⟩ := blockDiag_31_blk1 A
  have o0 : B.toMatrix (0 : Fin 3).castSucc (3 : Fin 4) = 0 ∧
      B.toMatrix (3 : Fin 4) (0 : Fin 3).castSucc = 0 := blockDiag_31_off01 A 0
  have o1 : B.toMatrix (1 : Fin 3).castSucc (3 : Fin 4) = 0 ∧
      B.toMatrix (3 : Fin 4) (1 : Fin 3).castSucc = 0 := blockDiag_31_off01 A 1
  have o2 : B.toMatrix (2 : Fin 3).castSucc (3 : Fin 4) = 0 ∧
      B.toMatrix (3 : Fin 4) (2 : Fin 3).castSucc = 0 := blockDiag_31_off01 A 2
  change B.toMatrix (0 : Fin 3).castSucc (0 : Fin 3).castSucc *
        X.toMatrix (0 : Fin 3).castSucc (0 : Fin 3).castSucc +
      B.toMatrix (0 : Fin 3).castSucc (1 : Fin 3).castSucc *
        X.toMatrix (0 : Fin 3).castSucc (1 : Fin 3).castSucc +
      B.toMatrix (0 : Fin 3).castSucc (2 : Fin 3).castSucc *
        X.toMatrix (0 : Fin 3).castSucc (2 : Fin 3).castSucc +
      B.toMatrix (0 : Fin 3).castSucc (3 : Fin 4) * X.toMatrix (0 : Fin 3).castSucc 3 +
    (B.toMatrix (1 : Fin 3).castSucc (0 : Fin 3).castSucc *
        X.toMatrix (1 : Fin 3).castSucc (0 : Fin 3).castSucc +
      B.toMatrix (1 : Fin 3).castSucc (1 : Fin 3).castSucc *
        X.toMatrix (1 : Fin 3).castSucc (1 : Fin 3).castSucc +
      B.toMatrix (1 : Fin 3).castSucc (2 : Fin 3).castSucc *
        X.toMatrix (1 : Fin 3).castSucc (2 : Fin 3).castSucc +
      B.toMatrix (1 : Fin 3).castSucc (3 : Fin 4) * X.toMatrix (1 : Fin 3).castSucc 3) +
    (B.toMatrix (2 : Fin 3).castSucc (0 : Fin 3).castSucc *
        X.toMatrix (2 : Fin 3).castSucc (0 : Fin 3).castSucc +
      B.toMatrix (2 : Fin 3).castSucc (1 : Fin 3).castSucc *
        X.toMatrix (2 : Fin 3).castSucc (1 : Fin 3).castSucc +
      B.toMatrix (2 : Fin 3).castSucc (2 : Fin 3).castSucc *
        X.toMatrix (2 : Fin 3).castSucc (2 : Fin 3).castSucc +
      B.toMatrix (2 : Fin 3).castSucc (3 : Fin 4) * X.toMatrix (2 : Fin 3).castSucc 3) +
    (B.toMatrix (3 : Fin 4) (0 : Fin 3).castSucc * X.toMatrix 3 (0 : Fin 3).castSucc +
      B.toMatrix (3 : Fin 4) (1 : Fin 3).castSucc * X.toMatrix 3 (1 : Fin 3).castSucc +
      B.toMatrix (3 : Fin 4) (2 : Fin 3).castSucc * X.toMatrix 3 (2 : Fin 3).castSucc +
      B.toMatrix (3 : Fin 4) (3 : Fin 4) * X.toMatrix 3 3) = _
  rw [e 0 0, e 0 1, e 0 2, e 1 0, e 1 1, e 1 2, e 2 0, e 2 1, e 2 2, e3,
    o0.1, o0.2, o1.1, o1.2, o2.1, o2.2]
  ring

private lemma slowC0_blk_apply (i j : Fin ((![3, 1] : Fin 2 → ℕ) 0)) :
    (slowConvergenceMultiSdp.C 0).toMatrix i j = if i.1 ≤ 1 ∧ j.1 ≤ 1 then 1 else 0 := rfl

private lemma slowI3_blk_apply (i j : Fin ((![3, 1] : Fin 2 → ℕ) 0)) :
    (slowConvergenceMultiSdp.A 0 0).toMatrix i j = if i.1 = j.1 then 1 else 0 := by
  suffices h : ∀ a b : Fin 3, slowConvergenceI3.toMatrix a b = if a.1 = b.1 then 1 else 0 from
    h ⟨i.1, i.2⟩ ⟨j.1, j.2⟩
  intro a b; simp [slowConvergenceI3_apply, Fin.ext_iff]

private lemma slowJ3_blk_apply (i j : Fin ((![3, 1] : Fin 2 → ℕ) 0)) :
    (slowConvergenceMultiSdp.A 1 0).toMatrix i j = 1 := rfl

private lemma slowC1_blk_apply (i j : Fin ((![3, 1] : Fin 2 → ℕ) 1)) :
    (slowConvergenceMultiSdp.C 1).toMatrix i j = 1 := rfl

private lemma slowA01_blk_apply (i j : Fin ((![3, 1] : Fin 2 → ℕ) 1)) :
    (slowConvergenceMultiSdp.A 0 1).toMatrix i j = 1 := rfl

private lemma slowA11_blk_apply (i j : Fin ((![3, 1] : Fin 2 → ℕ) 1)) :
    (slowConvergenceMultiSdp.A 1 1).toMatrix i j = 1 := rfl

private lemma inner_slowMixed_C (X : Matrix.SymmFrobenius (Fin 4)) :
    inner ℝ slowConvergenceMixedSdp.C X =
      X.toMatrix 0 0 + X.toMatrix 0 1 + (X.toMatrix 1 0 + X.toMatrix 1 1) + X.toMatrix 3 3 := by
  have h := inner_blockDiag_31 slowConvergenceMultiSdp.C X
  change inner ℝ slowConvergenceMixedSdp.C X = _ at h
  simp only [Fin.sum_univ_three, slowC0_blk_apply, slowC1_blk_apply, castSucc_zero_fin3,
    castSucc_one_fin3, castSucc_two_fin3] at h
  norm_num at h; exact h

private lemma inner_slowMixed_A0 (X : Matrix.SymmFrobenius (Fin 4)) :
    inner ℝ (slowConvergenceMixedSdp.A 0) X =
      X.toMatrix 0 0 + X.toMatrix 1 1 + X.toMatrix 2 2 + X.toMatrix 3 3 := by
  have h := inner_blockDiag_31 (slowConvergenceMultiSdp.A 0) X
  change inner ℝ (slowConvergenceMixedSdp.A 0) X = _ at h
  simp only [Fin.sum_univ_three, slowI3_blk_apply, slowA01_blk_apply, castSucc_zero_fin3,
    castSucc_one_fin3, castSucc_two_fin3] at h
  norm_num at h; exact h

private lemma inner_slowMixed_A1 (X : Matrix.SymmFrobenius (Fin 4)) :
    inner ℝ (slowConvergenceMixedSdp.A 1) X =
      (∑ i : Fin 3, ∑ j : Fin 3, X.toMatrix i.castSucc j.castSucc) + X.toMatrix 3 3 := by
  have h := inner_blockDiag_31 (slowConvergenceMultiSdp.A 1) X
  change inner ℝ (slowConvergenceMixedSdp.A 1) X = _ at h
  simp only [slowJ3_blk_apply, slowA11_blk_apply, one_mul] at h
  exact h

/-- Verification of standing assumptions for `slowConvergenceMultiSdp` and
`slowConvergenceMixedSdp`: linear independence, primal and dual Slater strict feasibility,
Barvinok–Pataki ranks `![2, 1]` and `2`, and initial penalty `multiBlockMuStart ![3, 1] = √3`. -/
theorem slowConvergence_slater_and_linearIndep :
    LinearIndependent ℝ slowConvergenceMultiSdp.A ∧
      LinearIndependent ℝ slowConvergenceMixedSdp.A ∧
      slowConvergenceMultiSdp.IsPrimalSlater ∧ slowConvergenceMultiSdp.IsDualSlater ∧
      slowConvergenceMixedSdp.IsPrimalSlater ∧ slowConvergenceMixedSdp.IsDualSlater ∧
      multiBlockRank ![3, 1] 2 0 0 = 2 ∧ multiBlockRank ![3, 1] 2 0 1 = 1 ∧
      barvinokPatakiRank 4 2 0 = 2 ∧ multiBlockMuStart ![3, 1] = Real.sqrt 3 := by
  have hli_multi : LinearIndependent ℝ slowConvergenceMultiSdp.A := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; rw [Fin.sum_univ_two] at hc
    have h01 := congrArg (fun f ↦ (f 0 : Matrix.SymmFrobenius (Fin 3)).toMatrix 0 1) hc
    have h00 := congrArg (fun f ↦ (f 0 : Matrix.SymmFrobenius (Fin 3)).toMatrix 0 0) hc
    change c 0 * slowConvergenceI3.toMatrix 0 1 + c 1 * slowConvergenceJ3.toMatrix 0 1 = 0 at h01
    change c 0 * slowConvergenceI3.toMatrix 0 0 + c 1 * slowConvergenceJ3.toMatrix 0 0 = 0 at h00
    simp at h01 h00; fin_cases i <;> dsimp <;> linarith
  have hli_mix : LinearIndependent ℝ slowConvergenceMixedSdp.A := by
    rw [Fintype.linearIndependent_iff]; intro c hc i; rw [Fin.sum_univ_two] at hc
    have h01 := congrArg (fun M : Matrix.SymmFrobenius (Fin 4) ↦ M.toMatrix 0 1) hc
    have h00 := congrArg (fun M : Matrix.SymmFrobenius (Fin 4) ↦ M.toMatrix 0 0) hc
    have hA0_01 : (slowConvergenceMixedSdp.A 0).toMatrix 0 1 = 0 :=
      (blockDiag_31_blk0 (slowConvergenceMultiSdp.A 0) 0 1).trans
        (by change slowConvergenceI3.toMatrix 0 1 = 0; rw [slowConvergenceI3_apply]; norm_num)
    have hA1_01 : (slowConvergenceMixedSdp.A 1).toMatrix 0 1 = 1 :=
      (blockDiag_31_blk0 (slowConvergenceMultiSdp.A 1) 0 1).trans
        (by change slowConvergenceJ3.toMatrix 0 1 = 1; exact slowConvergenceJ3_apply 0 1)
    have hA0_00 : (slowConvergenceMixedSdp.A 0).toMatrix 0 0 = 1 :=
      (blockDiag_31_blk0 (slowConvergenceMultiSdp.A 0) 0 0).trans
        (by change slowConvergenceI3.toMatrix 0 0 = 1; rw [slowConvergenceI3_apply]; norm_num)
    have hA1_00 : (slowConvergenceMixedSdp.A 1).toMatrix 0 0 = 1 :=
      (blockDiag_31_blk0 (slowConvergenceMultiSdp.A 1) 0 0).trans
        (by change slowConvergenceJ3.toMatrix 0 0 = 1; exact slowConvergenceJ3_apply 0 0)
    rw [map_add, map_smul, map_smul, map_zero, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, smul_eq_mul, hA0_01, hA1_01] at h01
    rw [map_add, map_smul, map_smul, map_zero, Matrix.add_apply, Matrix.smul_apply,
      Matrix.smul_apply, Matrix.zero_apply, smul_eq_mul, smul_eq_mul, hA0_00, hA1_00] at h00
    fin_cases i <;> dsimp <;> linarith
  have hP_slater : slowConvergenceMultiSdp.IsPrimalSlater := by
    rw [MultiBlockSdp.isPrimalSlater_iff]
    let Xsl : ∀ r : Fin 2, Matrix.SymmFrobenius (Fin ((![3, 1] : Fin 2 → ℕ) r))
      | 0 => slowConvergenceI3
      | 1 => scalarSymm 1
    refine ⟨Xsl, fun r ↦ ProperCone.mem_interior_psdCone_iff.mpr (by
        fin_cases r
        · exact Matrix.PosDef.one
        · change (scalarSymm 1).toMatrix.PosDef
          rw [scalarSymm_one, Matrix.SymmFrobenius.toMatrix_ofIsSymm]; exact Matrix.PosDef.one),
      ?_, fun j ↦ Fin.elim0 j⟩
    ext i; rw [MultiBlockSdp.eqOp_apply, Fin.sum_univ_two]; fin_cases i
    · change inner ℝ (slowConvergenceMultiSdp.A 0 0) (Xsl 0) +
          inner ℝ (slowConvergenceMultiSdp.A 0 1) (Xsl 1) = slowConvergenceMultiSdp.a 0
      rw [inner_slowI3_blk, inner_slowA01_blk]
      change slowConvergenceI3.toMatrix 0 0 + slowConvergenceI3.toMatrix 1 1 +
          slowConvergenceI3.toMatrix 2 2 + (scalarSymm 1).toMatrix 0 0 = 4
      simp [slowConvergenceI3_apply]; norm_num
    · change inner ℝ (slowConvergenceMultiSdp.A 1 0) (Xsl 0) +
          inner ℝ (slowConvergenceMultiSdp.A 1 1) (Xsl 1) = slowConvergenceMultiSdp.a 1
      rw [inner_slowJ3_blk, inner_slowA11_blk]
      change (∑ i : Fin 3, ∑ j : Fin 3, slowConvergenceI3.toMatrix i j) +
          (scalarSymm 1).toMatrix 0 0 = 4
      simp; norm_num
  have hD_slater : slowConvergenceMultiSdp.IsDualSlater := by
    rw [MultiBlockSdp.isDualSlater_iff]
    refine ⟨WithLp.toLp 2 ![-1, -1], 0, fun j ↦ Fin.elim0 j, fun r ↦ ?_⟩
    rw [ProperCone.mem_interior_psdCone_iff]; fin_cases r
    · refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (slowConvergenceMultiSdp.dualSlack _ 0 0).isHermitian_toMatrix fun (x : Fin 3 → ℝ) hx ↦ ?_
      have hS0 := toMatrix_multiDualSlack_mb0 slowConvergenceMultiSdp (WithLp.toLp 2 ![-1, -1]) 0 0
      rw [Fin.sum_univ_two] at hS0
      let Z0 : Matrix (Fin 3) (Fin 3) ℝ :=
        (slowConvergenceMultiSdp.dualSlack (WithLp.toLp 2 ![-1, -1]) 0 0).toMatrix
      have hZ0 : Z0 = slowConvergenceC0.toMatrix + slowConvergenceI3.toMatrix +
          slowConvergenceJ3.toMatrix := by
        ext a b
        have hab := congrArg (fun M ↦ M ⟨a.1, a.2⟩ ⟨b.1, b.2⟩) hS0
        change Z0 a b = slowConvergenceC0.toMatrix a b -
            ((-1 : ℝ) * slowConvergenceI3.toMatrix a b +
              (-1 : ℝ) * slowConvergenceJ3.toMatrix a b) at hab
        rw [hab]
        change slowConvergenceC0.toMatrix a b - ((-1 : ℝ) * slowConvergenceI3.toMatrix a b +
            (-1 : ℝ) * slowConvergenceJ3.toMatrix a b) =
          (slowConvergenceC0.toMatrix + slowConvergenceI3.toMatrix +
            slowConvergenceJ3.toMatrix) a b
        simp only [Matrix.add_apply]; ring
      change 0 < star x ⬝ᵥ Z0 *ᵥ x
      rw [hZ0, show star x ⬝ᵥ (slowConvergenceC0.toMatrix + slowConvergenceI3.toMatrix +
          slowConvergenceJ3.toMatrix) *ᵥ x =
          (x 0 + x 1) ^ 2 + (x 0 + x 1 + x 2) ^ 2 + (x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2) by
        simp [dotProduct, mulVec, Fin.sum_univ_three]; ring]
      nlinarith [fin3_sq_pos hx, sq_nonneg (x 0 + x 1), sq_nonneg (x 0 + x 1 + x 2)]
    · refine Matrix.PosDef.of_dotProduct_mulVec_pos
        (slowConvergenceMultiSdp.dualSlack _ 0 1).isHermitian_toMatrix fun (x : Fin 1 → ℝ) hx ↦ ?_
      have hS1 := toMatrix_multiDualSlack_mb0 slowConvergenceMultiSdp (WithLp.toLp 2 ![-1, -1]) 0 1
      rw [Fin.sum_univ_two] at hS1
      let Z1 : Matrix (Fin 1) (Fin 1) ℝ :=
        (slowConvergenceMultiSdp.dualSlack (WithLp.toLp 2 ![-1, -1]) 0 1).toMatrix
      have hZ1 : Z1 = (3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext a b
        have hab := congrArg (fun M ↦ M ⟨a.1, a.2⟩ ⟨b.1, b.2⟩) hS1
        change Z1 a b = (scalarSymm 1).toMatrix a b -
            ((-1 : ℝ) * (scalarSymm 1).toMatrix a b +
              (-1 : ℝ) * (scalarSymm 1).toMatrix a b) at hab
        rw [hab]
        change (scalarSymm 1).toMatrix a b - ((-1 : ℝ) * (scalarSymm 1).toMatrix a b +
            (-1 : ℝ) * (scalarSymm 1).toMatrix a b) =
          ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) a b
        fin_cases a; fin_cases b; simp; norm_num
      change 0 < star x ⬝ᵥ Z1 *ᵥ x
      rw [hZ1, show star x ⬝ᵥ ((3 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ x = 3 * x 0 ^ 2 by
        simp [dotProduct, mulVec]; ring]
      nlinarith [fin1_sq_pos hx]
  have hsq3 : Nat.sqrt (2 * (2 + 0) - 1) = 1 := le_antisymm
    (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))
  have hmu : multiBlockMuStart ![3, 1] = Real.sqrt 3 := by
    have hsup : (Finset.univ.sup fun r : Fin 2 ↦ (![3, 1] : Fin 2 → ℕ) r) = 3 := le_antisymm
      (Finset.sup_le fun r _ ↦ by fin_cases r <;> simp)
      (Finset.le_sup (f := fun r : Fin 2 ↦ (![3, 1] : Fin 2 → ℕ) r) (Finset.mem_univ 0))
    rw [multiBlockMuStart_def, hsup]; norm_num
  exact ⟨hli_multi, hli_mix, hP_slater, hD_slater,
    slowConvergenceMultiSdp.isPrimalSlater_toMixedSdp_iff.mpr hP_slater,
    slowConvergenceMultiSdp.isDualSlater_toMixedSdp_iff.mpr hD_slater,
    by rw [multiBlockRank_def, barvinokPatakiRank_def]; norm_num [hsq3],
    by rw [multiBlockRank_def, barvinokPatakiRank_def]; norm_num [hsq3],
    by rw [barvinokPatakiRank_def]; norm_num [hsq3], hmu⟩

/-- Optimal primal matrix block pair `(diag(0, 0, 4), 0)` for `slowConvergenceMultiSdp`. -/
@[expose] def slowConvergenceOptPrimal :
    ∀ r : Fin 2, Matrix.SymmFrobenius (Fin ((![3, 1] : Fin 2 → ℕ) r))
  | 0 => Matrix.SymmFrobenius.ofIsSymm (Matrix.diagonal ![0, 0, (4 : ℝ)])
      (Matrix.isSymm_diagonal _)
  | 1 => 0

private lemma slowConvergenceOptPrimal_0_apply (i j : Fin ((![3, 1] : Fin 2 → ℕ) 0)) :
    (slowConvergenceOptPrimal 0).toMatrix i j = if i.1 = 2 ∧ j.1 = 2 then 4 else 0 := by
  suffices h : ∀ a b : Fin 3,
      (Matrix.diagonal ![0, 0, (4 : ℝ)]) a b = if a.1 = 2 ∧ b.1 = 2 then 4 else 0 from
    h ⟨i.1, i.2⟩ ⟨j.1, j.2⟩
  intro a b; fin_cases a <;> fin_cases b <;> simp

private lemma slowConvergenceOptPrimal_1_apply (i j : Fin ((![3, 1] : Fin 2 → ℕ) 1)) :
    (slowConvergenceOptPrimal 1).toMatrix i j = 0 := by
  change (0 : Matrix (Fin 1) (Fin 1) ℝ) ⟨i.1, i.2⟩ ⟨j.1, j.2⟩ = 0; rfl

/-- Rank-1 Burer–Monteiro factor pair `(V₁, V₂)` at `multiBlockRank ![3, 1] 2 0` realizing
`slowConvergenceOptPrimal`. -/
@[expose] def slowConvergenceOptFactor :
    ∀ r : Fin 2,
      Matrix (Fin (multiBlockRank ![3, 1] 2 0 r)) (Fin ((![3, 1] : Fin 2 → ℕ) r)) ℝ
  | 0 => Matrix.of fun q i ↦ if q.1 = 0 ∧ i.1 = 2 then 2 else 0
  | 1 => 0

private lemma blockDiag_31_opt_apply
    (a b : Fin (∑ r : Fin 2, (![3, 1] : Fin 2 → ℕ) r)) :
    (blockDiagSymm slowConvergenceOptPrimal).toMatrix a b =
      if a.1 = 2 ∧ b.1 = 2 then 4 else 0 := by
  suffices h : ∀ a4 b4 : Fin 4,
      ((blockDiagSymm slowConvergenceOptPrimal).toMatrix : Matrix (Fin 4) (Fin 4) ℝ) a4 b4 =
        if a4.1 = 2 ∧ b4.1 = 2 then 4 else 0 from h ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
  intro a4 b4; fin_cases a4 <;> fin_cases b4 <;> dsimp only
  · exact (blockDiag_31_blk0 slowConvergenceOptPrimal 0 0).trans
      (by rw [slowConvergenceOptPrimal_0_apply]; norm_num)
  · exact (blockDiag_31_blk0 slowConvergenceOptPrimal 0 1).trans
      (by rw [slowConvergenceOptPrimal_0_apply]; norm_num)
  · exact (blockDiag_31_blk0 slowConvergenceOptPrimal 0 2).trans
      (by rw [slowConvergenceOptPrimal_0_apply]; norm_num)
  · exact (blockDiag_31_off01 slowConvergenceOptPrimal 0).1
  · exact (blockDiag_31_blk0 slowConvergenceOptPrimal 1 0).trans
      (by rw [slowConvergenceOptPrimal_0_apply]; norm_num)
  · exact (blockDiag_31_blk0 slowConvergenceOptPrimal 1 1).trans
      (by rw [slowConvergenceOptPrimal_0_apply]; norm_num)
  · exact (blockDiag_31_blk0 slowConvergenceOptPrimal 1 2).trans
      (by rw [slowConvergenceOptPrimal_0_apply]; norm_num)
  · exact (blockDiag_31_off01 slowConvergenceOptPrimal 1).1
  · exact (blockDiag_31_blk0 slowConvergenceOptPrimal 2 0).trans
      (by rw [slowConvergenceOptPrimal_0_apply]; norm_num)
  · exact (blockDiag_31_blk0 slowConvergenceOptPrimal 2 1).trans
      (by rw [slowConvergenceOptPrimal_0_apply]; norm_num)
  · exact (blockDiag_31_blk0 slowConvergenceOptPrimal 2 2).trans
      (by rw [slowConvergenceOptPrimal_0_apply]; norm_num)
  · exact (blockDiag_31_off01 slowConvergenceOptPrimal 2).1
  · exact (blockDiag_31_off01 slowConvergenceOptPrimal 0).2
  · exact (blockDiag_31_off01 slowConvergenceOptPrimal 1).2
  · exact (blockDiag_31_off01 slowConvergenceOptPrimal 2).2
  · exact (blockDiag_31_blk1 slowConvergenceOptPrimal).trans
      (by rw [slowConvergenceOptPrimal_1_apply]; norm_num)

/-- KKT optimality, zero optimal value, zero stopping error, and strict uniqueness of BOTH the
primal optimal solution `(diag(0, 0, 4), 0)` and the dual optimal solution `(0, 0)ᵀ`. -/
theorem slowConvergence_kkt_and_unique_optimal :
    (∀ r : Fin 2, bmFactor (slowConvergenceOptFactor r) = slowConvergenceOptPrimal r) ∧
      slowConvergenceMultiSdp.IsBmPrimalFeasible slowConvergenceOptFactor ∧
      slowConvergenceMultiSdp.IsKktTriple slowConvergenceOptPrimal 0 0 ∧
      slowConvergenceMixedSdp.IsKktTriple (blockDiagSymm slowConvergenceOptPrimal) 0 0 ∧
      slowConvergenceMultiSdp.primalObj slowConvergenceOptPrimal = 0 ∧
      slowConvergenceMultiSdp.dualObj 0 0 = 0 ∧
      slowConvergenceMultiSdp.maxError slowConvergenceOptPrimal
        (slowConvergenceMultiSdp.dualSlackProj 0 0) 0 0 = 0 ∧
      (∀ tol : ℝ, 0 < tol → slowConvergenceMixedSdp.meetsStoppingTol
        (blockDiagSymm slowConvergenceOptPrimal)
        (slowConvergenceMixedSdp.dualSlackProj 0 0) 0 0 tol) ∧
      (∀ X, slowConvergenceMultiSdp.IsPrimalFeasible X →
        slowConvergenceMultiSdp.primalObj X = 0 → X = slowConvergenceOptPrimal) ∧
      (∀ X, slowConvergenceMixedSdp.IsPrimalFeasible X →
        slowConvergenceMixedSdp.primalObj X = 0 → X = blockDiagSymm slowConvergenceOptPrimal) ∧
      (∀ yₐ y_b, slowConvergenceMultiSdp.IsDualFeasible yₐ y_b →
        slowConvergenceMultiSdp.dualObj yₐ y_b = 0 → yₐ = 0) ∧
      (∀ yₐ y_b, slowConvergenceMixedSdp.IsDualFeasible yₐ y_b →
        slowConvergenceMixedSdp.dualObj yₐ y_b = 0 → yₐ = 0) := by
  have hsq3 : Nat.sqrt (2 * (2 + 0) - 1) = 1 := le_antisymm
    (Nat.lt_succ_iff.mp (Nat.sqrt_lt'.mpr (by norm_num))) (Nat.le_sqrt.mpr (by norm_num))
  have hr0 : multiBlockRank ![3, 1] 2 0 0 = 2 := by
    rw [multiBlockRank_def, barvinokPatakiRank_def]; norm_num [hsq3]
  have hbm0 : bmFactor (slowConvergenceOptFactor 0) = slowConvergenceOptPrimal 0 := by
    ext i j
    rw [toMatrix_bmFactor_apply, ← (finCongr hr0.symm).sum_comp, Fin.sum_univ_two]
    have hval0 : ((finCongr hr0.symm) 0).1 = 0 := rfl
    have hval1 : ((finCongr hr0.symm) 1).1 = 1 := rfl
    change (if ((finCongr hr0.symm) 0).1 = 0 ∧ i.1 = 2 then (2 : ℝ) else 0) *
        (if ((finCongr hr0.symm) 0).1 = 0 ∧ j.1 = 2 then 2 else 0) +
      (if ((finCongr hr0.symm) 1).1 = 0 ∧ i.1 = 2 then 2 else 0) *
        (if ((finCongr hr0.symm) 1).1 = 0 ∧ j.1 = 2 then 2 else 0) =
      (slowConvergenceOptPrimal 0).toMatrix i j
    rw [hval0, hval1, slowConvergenceOptPrimal_0_apply]
    suffices h : ∀ a b : Fin 3,
        ((if 0 = 0 ∧ a.1 = 2 then (2 : ℝ) else 0) * (if 0 = 0 ∧ b.1 = 2 then 2 else 0) +
         (if 1 = 0 ∧ a.1 = 2 then 2 else 0) * (if 1 = 0 ∧ b.1 = 2 then 2 else 0)) =
          if a.1 = 2 ∧ b.1 = 2 then 4 else 0 from h ⟨i.1, i.2⟩ ⟨j.1, j.2⟩
    intro a b; fin_cases a <;> fin_cases b <;> norm_num
  have hbm1 : bmFactor (slowConvergenceOptFactor 1) = slowConvergenceOptPrimal 1 := by
    ext i j; rw [toMatrix_bmFactor_apply]
    change ∑ q : Fin (multiBlockRank ![3, 1] 2 0 1), (0 : ℝ) * 0 =
      (slowConvergenceOptPrimal 1).toMatrix i j
    rw [slowConvergenceOptPrimal_1_apply]; simp
  have hbm_eq : ∀ r : Fin 2, bmFactor (slowConvergenceOptFactor r) = slowConvergenceOptPrimal r :=
    fun r ↦ by fin_cases r <;> [exact hbm0; exact hbm1]
  have hP_opt : slowConvergenceMultiSdp.IsPrimalFeasible slowConvergenceOptPrimal := by
    rw [MultiBlockSdp.isPrimalFeasible_iff]
    refine ⟨fun r ↦ (hbm_eq r) ▸ bmFactor_mem_psdCone (slowConvergenceOptFactor r),
      ?_, fun j ↦ Fin.elim0 j⟩
    ext i; rw [MultiBlockSdp.eqOp_apply, Fin.sum_univ_two]; fin_cases i
    · change inner ℝ (slowConvergenceMultiSdp.A 0 0) (slowConvergenceOptPrimal 0) +
          inner ℝ (slowConvergenceMultiSdp.A 0 1) (slowConvergenceOptPrimal 1) =
        slowConvergenceMultiSdp.a 0
      rw [inner_slowI3_blk, inner_slowA01_blk, slowConvergenceOptPrimal_0_apply,
        slowConvergenceOptPrimal_0_apply, slowConvergenceOptPrimal_0_apply,
        slowConvergenceOptPrimal_1_apply, slowConvergenceMultiSdp_a_zero]
      norm_num
    · change inner ℝ (slowConvergenceMultiSdp.A 1 0) (slowConvergenceOptPrimal 0) +
          inner ℝ (slowConvergenceMultiSdp.A 1 1) (slowConvergenceOptPrimal 1) =
        slowConvergenceMultiSdp.a 1
      rw [inner_slowJ3_blk, inner_slowA11_blk, slowConvergenceOptPrimal_1_apply]
      simp_rw [slowConvergenceOptPrimal_0_apply]
      rw [Fin.sum_univ_three]
      simp only [Fin.sum_univ_three, slowConvergenceMultiSdp_a_one]
      norm_num
  have hD_opt : slowConvergenceMultiSdp.IsDualFeasible 0 0 := by
    rw [MultiBlockSdp.isDualFeasible_iff]
    refine ⟨fun j ↦ Fin.elim0 j, fun r ↦ ProperCone.mem_psdCone_iff.mpr ?_⟩
    fin_cases r
    · have hC0 : slowConvergenceC0.toMatrix = Matrix.vecMulVec ![1, 1, 0] (star ![1, 1, 0]) := by
        ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.vecMulVec_apply]
      have hS0 := toMatrix_multiDualSlack_mb0 slowConvergenceMultiSdp 0 0 0
      rw [Fin.sum_univ_two] at hS0
      let Z0 : Matrix (Fin 3) (Fin 3) ℝ := (slowConvergenceMultiSdp.dualSlack 0 0 0).toMatrix
      have hZ0 : Z0 = Matrix.vecMulVec ![1, 1, 0] (star ![1, 1, 0]) := by
        rw [← hC0]; ext a b
        have hab := congrArg (fun M ↦ M ⟨a.1, a.2⟩ ⟨b.1, b.2⟩) hS0
        change Z0 a b = slowConvergenceC0.toMatrix a b - ((0 : ℝ) * slowConvergenceI3.toMatrix a b +
            (0 : ℝ) * slowConvergenceJ3.toMatrix a b) at hab
        rw [hab]; ring
      change Z0.PosSemidef; rw [hZ0]; exact Matrix.posSemidef_vecMulVec_self_star ![1, 1, 0]
    · have hS1 := toMatrix_multiDualSlack_mb0 slowConvergenceMultiSdp 0 0 1
      rw [Fin.sum_univ_two] at hS1
      let Z1 : Matrix (Fin 1) (Fin 1) ℝ := (slowConvergenceMultiSdp.dualSlack 0 0 1).toMatrix
      have hZ1 : Z1 = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext a b
        have hab := congrArg (fun M ↦ M ⟨a.1, a.2⟩ ⟨b.1, b.2⟩) hS1
        change Z1 a b = (scalarSymm 1).toMatrix a b - ((0 : ℝ) * (scalarSymm 1).toMatrix a b +
            (0 : ℝ) * (scalarSymm 1).toMatrix a b) at hab
        rw [hab]; fin_cases a; fin_cases b; simp
      change Z1.PosSemidef; rw [hZ1]; exact Matrix.PosDef.one.posSemidef
  have hp_val : slowConvergenceMultiSdp.primalObj slowConvergenceOptPrimal = 0 := by
    rw [MultiBlockSdp.primalObj_apply, Fin.sum_univ_two, inner_slowC0_blk, inner_slowC1_blk,
      slowConvergenceOptPrimal_0_apply, slowConvergenceOptPrimal_0_apply,
      slowConvergenceOptPrimal_0_apply, slowConvergenceOptPrimal_0_apply,
      slowConvergenceOptPrimal_1_apply]
    norm_num
  have hd_val : slowConvergenceMultiSdp.dualObj 0 0 = 0 := by
    rw [MultiBlockSdp.dualObj_apply, inner_zero_right, inner_zero_right, add_zero]
  obtain ⟨hkkt, _, _⟩ :=
    slowConvergenceMultiSdp.optimal_of_zero_gap hP_opt hD_opt (hp_val.trans hd_val.symm)
  have hkkt_mix :=
    (slowConvergenceMultiSdp.isKktTriple_toMixedSdp_blockDiagSymm slowConvergenceOptPrimal 0 0).mpr
      hkkt
  have huniq_P : ∀ X, slowConvergenceMultiSdp.IsPrimalFeasible X →
      slowConvergenceMultiSdp.primalObj X = 0 → X = slowConvergenceOptPrimal := fun X hX hobj ↦ by
    obtain ⟨hpsd, heq, _⟩ := (slowConvergenceMultiSdp.isPrimalFeasible_iff X).mp hX
    let X₀ : Matrix (Fin 3) (Fin 3) ℝ := (X 0).toMatrix
    let X₁ : Matrix (Fin 1) (Fin 1) ℝ := (X 1).toMatrix
    have hX0_psd : X₀.PosSemidef := ProperCone.mem_psdCone_iff.mp (hpsd 0)
    have hX1_psd : X₁.PosSemidef := ProperCone.mem_psdCone_iff.mp (hpsd 1)
    have hcomm : ∀ a b : Fin 3, X₀ a b = X₀ b a := (X 0).toMatrix_apply_comm
    have hc0_nn : 0 ≤ X₀ 0 0 + 2 * X₀ 0 1 + X₀ 1 1 := by
      have hq := hX0_psd.dotProduct_mulVec_nonneg ![1, 1, 0]
      have hid : star (![1, 1, 0] : Fin 3 → ℝ) ⬝ᵥ X₀ *ᵥ ![1, 1, 0] =
          X₀ 0 0 + 2 * X₀ 0 1 + X₀ 1 1 := by
        simp [dotProduct, mulVec, Fin.sum_univ_three, hcomm 1 0]; ring
      linarith
    have hx2_nn : 0 ≤ X₁ 0 0 := by
      simpa [dotProduct, mulVec] using hX1_psd.dotProduct_mulVec_nonneg ![1]
    rw [MultiBlockSdp.primalObj_apply, Fin.sum_univ_two, inner_slowC0_blk, inner_slowC1_blk]
      at hobj
    change X₀ 0 0 + X₀ 0 1 + (X₀ 1 0 + X₀ 1 1) + X₁ 0 0 = 0 at hobj
    have hc0_zero : X₀ 0 0 + 2 * X₀ 0 1 + X₀ 1 1 = 0 := by linarith [hcomm 1 0]
    have hx2_zero : X₁ 0 0 = 0 := by linarith [hcomm 1 0]
    have hXv := (hX0_psd.dotProduct_mulVec_zero_iff (x := ![1, 1, 0])).mp (by
      simp [dotProduct, mulVec, Fin.sum_univ_three, hcomm 1 0]; linarith)
    have hXv2 : X₀ 2 0 + X₀ 2 1 = 0 := by
      simpa [mulVec, dotProduct, Fin.sum_univ_three] using congrFun hXv 2
    have h0 := congrFun (congrArg WithLp.ofLp heq) 0
    have h1 := congrFun (congrArg WithLp.ofLp heq) 1
    rw [MultiBlockSdp.eqOp_apply, Fin.sum_univ_two] at h0 h1
    rw [inner_slowI3_blk, inner_slowA01_blk] at h0
    rw [inner_slowJ3_blk, inner_slowA11_blk] at h1
    change X₀ 0 0 + X₀ 1 1 + X₀ 2 2 + X₁ 0 0 = 4 at h0
    change (∑ i : Fin 3, ∑ j : Fin 3, X₀ i j) + X₁ 0 0 = 4 at h1
    simp only [Fin.sum_univ_three] at h1
    have h22 : X₀ 2 2 = 4 := by linarith [hcomm 1 0, hcomm 0 2, hcomm 1 2]
    have h00_nn : 0 ≤ X₀ 0 0 := by
      simpa [dotProduct, mulVec, Fin.sum_univ_three] using
        hX0_psd.dotProduct_mulVec_nonneg ![1, 0, 0]
    have h11_nn : 0 ≤ X₀ 1 1 := by
      simpa [dotProduct, mulVec, Fin.sum_univ_three] using
        hX0_psd.dotProduct_mulVec_nonneg ![0, 1, 0]
    have h00_z : X₀ 0 0 = 0 := by linarith
    have h11_z : X₀ 1 1 = 0 := by linarith
    have hXe0 := (hX0_psd.dotProduct_mulVec_zero_iff (x := ![1, 0, 0])).mp (by
      simpa [dotProduct, mulVec, Fin.sum_univ_three] using h00_z)
    have hXe1 := (hX0_psd.dotProduct_mulVec_zero_iff (x := ![0, 1, 0])).mp (by
      simpa [dotProduct, mulVec, Fin.sum_univ_three] using h11_z)
    have h01_z : X₀ 0 1 = 0 := by
      simpa [mulVec, dotProduct, Fin.sum_univ_three] using congrFun hXe1 0
    have h02_z : X₀ 0 2 = 0 := by
      rw [hcomm 0 2]; simpa [mulVec, dotProduct, Fin.sum_univ_three] using congrFun hXe0 2
    have h12_z : X₀ 1 2 = 0 := by
      rw [hcomm 1 2]; simpa [mulVec, dotProduct, Fin.sum_univ_three] using congrFun hXe1 2
    funext r; fin_cases r
    · ext a b
      have ha : (a.1 : ℕ) < 3 := a.2; have hb : (b.1 : ℕ) < 3 := b.2
      change X₀ ⟨a.1, ha⟩ ⟨b.1, hb⟩ = (Matrix.diagonal ![0, 0, (4 : ℝ)]) ⟨a.1, ha⟩ ⟨b.1, hb⟩
      fin_cases a <;> fin_cases b <;>
        simp [h00_z, h01_z, h02_z, h11_z, h12_z, h22, hcomm 1 0, hcomm 2 0, hcomm 2 1]
    · ext a b; fin_cases a; fin_cases b; exact hx2_zero
  have huniq_P_mix : ∀ X, slowConvergenceMixedSdp.IsPrimalFeasible X →
      slowConvergenceMixedSdp.primalObj X = 0 → X = blockDiagSymm slowConvergenceOptPrimal := by
    intro X hX hobj
    have hobj' : slowConvergenceMultiSdp.primalObj (blockExtractSymm X) = 0 :=
      (slowConvergenceMultiSdp.primalObj_toMixedSdp_eq_blockExtractSymm X).symm.trans hobj
    have hblk := huniq_P (blockExtractSymm X)
      (slowConvergenceMultiSdp.isPrimalFeasible_blockExtractSymm hX) hobj'
    have hX_psd := ProperCone.mem_psdCone_iff.mp
      ((slowConvergenceMixedSdp.isPrimalFeasible_iff X).mp hX).1
    have hdiag0 : ∀ i : Fin 4, i ≠ 2 → X.toMatrix i i = 0 := fun i hi ↦ by
      fin_cases i
      · have h : X.toMatrix (finSigmaFinEquiv (n := ![3, 1]) ⟨0, ⟨0, by decide⟩⟩)
            (finSigmaFinEquiv (n := ![3, 1]) ⟨0, ⟨0, by decide⟩⟩) =
            (slowConvergenceOptPrimal 0).toMatrix ⟨0, by decide⟩ ⟨0, by decide⟩ :=
          congrArg (fun M : Matrix.SymmFrobenius (Fin ((![3, 1] : Fin 2 → ℕ) 0)) ↦
            M.toMatrix ⟨0, by decide⟩ ⟨0, by decide⟩) (congrFun hblk 0)
        rw [finSigma_31_00, slowConvergenceOptPrimal_0_apply] at h; norm_num at h; exact h
      · have h : X.toMatrix (finSigmaFinEquiv (n := ![3, 1]) ⟨0, ⟨1, by decide⟩⟩)
            (finSigmaFinEquiv (n := ![3, 1]) ⟨0, ⟨1, by decide⟩⟩) =
            (slowConvergenceOptPrimal 0).toMatrix ⟨1, by decide⟩ ⟨1, by decide⟩ :=
          congrArg (fun M : Matrix.SymmFrobenius (Fin ((![3, 1] : Fin 2 → ℕ) 0)) ↦
            M.toMatrix ⟨1, by decide⟩ ⟨1, by decide⟩) (congrFun hblk 0)
        rw [finSigma_31_01, slowConvergenceOptPrimal_0_apply] at h; norm_num at h; exact h
      · exact absurd rfl hi
      · have h : X.toMatrix (finSigmaFinEquiv (n := ![3, 1]) ⟨1, ⟨0, by decide⟩⟩)
            (finSigmaFinEquiv (n := ![3, 1]) ⟨1, ⟨0, by decide⟩⟩) =
            (slowConvergenceOptPrimal 1).toMatrix ⟨0, by decide⟩ ⟨0, by decide⟩ :=
          congrArg (fun M : Matrix.SymmFrobenius (Fin ((![3, 1] : Fin 2 → ℕ) 1)) ↦
            M.toMatrix ⟨0, by decide⟩ ⟨0, by decide⟩) (congrFun hblk 1)
        rw [finSigma_31_1, slowConvergenceOptPrimal_1_apply] at h; exact h
    have hcol0 := fun i (hi : i ≠ 2) ↦
      (hX_psd.dotProduct_mulVec_zero_iff (x := Pi.single i (1 : ℝ))).mp
        (by simp [dotProduct, mulVec, Pi.single_apply, hdiag0 i hi])
    have hX22 : X.toMatrix 2 2 = 4 := by
      have h : X.toMatrix (finSigmaFinEquiv (n := ![3, 1]) ⟨0, ⟨2, by decide⟩⟩)
          (finSigmaFinEquiv (n := ![3, 1]) ⟨0, ⟨2, by decide⟩⟩) =
          (slowConvergenceOptPrimal 0).toMatrix ⟨2, by decide⟩ ⟨2, by decide⟩ :=
        congrArg (fun M : Matrix.SymmFrobenius (Fin ((![3, 1] : Fin 2 → ℕ) 0)) ↦
          M.toMatrix ⟨2, by decide⟩ ⟨2, by decide⟩) (congrFun hblk 0)
      rw [finSigma_31_02, slowConvergenceOptPrimal_0_apply] at h; norm_num at h; exact h
    have hzero_off : ∀ a b : Fin 4, a ≠ 2 ∨ b ≠ 2 → X.toMatrix a b = 0 := fun a b hab ↦ by
      rcases hab with ha | hb
      · rw [X.toMatrix_apply_comm]
        simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (hcol0 a ha) b
      · simpa [mulVec, dotProduct, Pi.single_apply] using congrFun (hcol0 b hb) a
    ext a b
    have hbd := blockDiag_31_opt_apply ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
    change X.toMatrix a b = (blockDiagSymm slowConvergenceOptPrimal).toMatrix ⟨a.1, a.2⟩ ⟨b.1, b.2⟩
    rw [hbd]
    change X.toMatrix a b = if a.1 = 2 ∧ b.1 = 2 then 4 else 0
    by_cases ha : a.1 = 2 <;> by_cases hb : b.1 = 2
    · have ha' : a = 2 := Fin.ext ha; have hb' : b = 2 := Fin.ext hb
      simp only [ha, hb, and_self, ↓reduceIte]; subst ha'; subst hb'; exact hX22
    · have hb' : b ≠ 2 := fun h ↦ hb (congrArg Fin.val h)
      simp only [hb, and_false, ↓reduceIte]; exact hzero_off a b (Or.inr hb')
    · have ha' : a ≠ 2 := fun h ↦ ha (congrArg Fin.val h)
      simp only [ha, false_and, ↓reduceIte]; exact hzero_off a b (Or.inl ha')
    · have ha' : a ≠ 2 := fun h ↦ ha (congrArg Fin.val h)
      simp only [ha, false_and, ↓reduceIte]; exact hzero_off a b (Or.inl ha')
  have huniq_D : ∀ yₐ y_b, slowConvergenceMultiSdp.IsDualFeasible yₐ y_b →
      slowConvergenceMultiSdp.dualObj yₐ y_b = 0 → yₐ = 0 := fun yₐ y_b hY hval ↦ by
    let Z₀ : Matrix (Fin 3) (Fin 3) ℝ := (slowConvergenceMultiSdp.dualSlack yₐ y_b 0).toMatrix
    have hZ0 : Z₀.PosSemidef := ProperCone.mem_psdCone_iff.mp
      (((slowConvergenceMultiSdp.isDualFeasible_iff yₐ y_b).mp hY).2 0)
    rw [MultiBlockSdp.dualObj_apply, PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two,
      Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hval
    simp only [RCLike.inner_apply, conj_trivial, slowConvergenceMultiSdp_a_zero,
      slowConvergenceMultiSdp_a_one] at hval
    have hsum0 : yₐ.ofLp 0 + yₐ.ofLp 1 = 0 := by linarith
    have hS0 := toMatrix_multiDualSlack_mb0 slowConvergenceMultiSdp yₐ y_b 0
    rw [Fin.sum_univ_two] at hS0
    have hZ_rw : Z₀ = slowConvergenceC0.toMatrix - (yₐ.ofLp 0 • slowConvergenceI3.toMatrix +
        yₐ.ofLp 1 • slowConvergenceJ3.toMatrix) := by
      ext a b
      have hab := congrArg (fun M ↦ M ⟨a.1, a.2⟩ ⟨b.1, b.2⟩) hS0
      change Z₀ a b = slowConvergenceC0.toMatrix a b - (yₐ.ofLp 0 * slowConvergenceI3.toMatrix a b +
          yₐ.ofLp 1 * slowConvergenceJ3.toMatrix a b) at hab
      rw [hab]
      change slowConvergenceC0.toMatrix a b - (yₐ.ofLp 0 * slowConvergenceI3.toMatrix a b +
          yₐ.ofLp 1 * slowConvergenceJ3.toMatrix a b) =
        (slowConvergenceC0.toMatrix - (yₐ.ofLp 0 • slowConvergenceI3.toMatrix +
          yₐ.ofLp 1 • slowConvergenceJ3.toMatrix)) a b
      simp only [Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    have h22 : Z₀ 2 2 = 0 := by rw [hZ_rw]; simp; linarith
    have hcol2 := (hZ0.dotProduct_mulVec_zero_iff (x := ![0, 0, 1])).mp (by
      simpa [dotProduct, mulVec, Fin.sum_univ_three] using h22)
    have h02 := congrFun hcol2 0
    rw [hZ_rw] at h02
    simp only [mulVec, dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, mul_zero, zero_add, mul_one, Pi.zero_apply, Matrix.sub_apply,
      Matrix.add_apply, Matrix.smul_apply, smul_eq_mul, slowConvergenceC0_apply,
      slowConvergenceI3_apply, slowConvergenceJ3_apply] at h02
    norm_num at h02; ext i; fin_cases i <;> simp <;> linarith
  exact ⟨hbm_eq, (slowConvergenceMultiSdp.bmFactor_mem_primalFeasible_iff _).mp
      (by convert hP_opt using 1; funext r; exact hbm_eq r),
    hkkt, hkkt_mix, hp_val, hd_val,
    (slowConvergenceMultiSdp.zero_error_iff_kkt
      ((slowConvergenceMultiSdp.isPrimalFeasible_iff _).mp hP_opt).1
      ((slowConvergenceMultiSdp.isDualFeasible_iff _ _).mp hD_opt).1).mpr hkkt,
    fun tol htol ↦ (slowConvergenceMixedSdp.meetsStoppingTol_of_isKktTriple hkkt_mix htol).1,
    huniq_P, huniq_P_mix, huniq_D, fun yₐ y_b hY hval ↦ huniq_D yₐ y_b
      ((slowConvergenceMultiSdp.isDualFeasible_toMixedSdp_iff yₐ y_b).mp hY)
      ((slowConvergenceMultiSdp.dualObj_toMixedSdp_eq yₐ y_b).symm.trans hval)⟩

/-- Rank-`2` near-optimal Burer–Monteiro factor family `V(ε) : Matrix (Fin 2) (Fin 4) ℝ`
for `slowConvergenceMixedSdp` (`0 < ε ≤ 2`), realizing objective `ε`, zero first-constraint
residual, and second-constraint residual `ε`. -/
@[expose] noncomputable def slowConvergenceNearOptFactor (ε : ℝ) : Matrix (Fin 2) (Fin 4) ℝ :=
  Matrix.of fun q j ↦ match q, j with
    | 0, 0 => Real.sqrt (ε / 2)
    | 0, 1 => -Real.sqrt (ε / 2)
    | 1, 2 => Real.sqrt (4 - 2 * ε)
    | 1, 3 => Real.sqrt ε
    | _, _ => 0

private lemma slowConvergenceNearOpt_eval {ε : ℝ} (hε0 : 0 ≤ ε) (hε2 : ε ≤ 2) :
    slowConvergenceMixedSdp.bmObj (slowConvergenceNearOptFactor ε) = ε ∧
      (slowConvergenceMixedSdp.eqOp (bmFactor (slowConvergenceNearOptFactor ε))).ofLp 0 = 4 ∧
      (slowConvergenceMixedSdp.eqOp
        (bmFactor (slowConvergenceNearOptFactor ε))).ofLp 1 = 4 - ε := by
  have h1 : (Real.sqrt (ε / 2)) ^ 2 = ε / 2 := Real.sq_sqrt (by linarith)
  have h2 : (Real.sqrt (4 - 2 * ε)) ^ 2 = 4 - 2 * ε := Real.sq_sqrt (by linarith)
  have h3 : (Real.sqrt ε) ^ 2 = ε := Real.sq_sqrt hε0
  have hbm : slowConvergenceMixedSdp.bmObj (slowConvergenceNearOptFactor ε) = ε := by
    rw [MixedSdp.bmObj_apply, MixedSdp.primalObj_apply, inner_slowMixed_C]
    simp_rw [toMatrix_bmFactor_apply]
    simp only [Fin.sum_univ_two, slowConvergenceNearOptFactor, Matrix.of_apply]
    linarith [h1, h3]
  have heq0 : (slowConvergenceMixedSdp.eqOp (bmFactor (slowConvergenceNearOptFactor ε))).ofLp 0 =
      4 := by
    rw [MixedSdp.eqOp_apply, inner_slowMixed_A0]
    simp_rw [toMatrix_bmFactor_apply]
    simp only [Fin.sum_univ_two, slowConvergenceNearOptFactor, Matrix.of_apply]
    linarith [h1, h2, h3]
  have heq1 : (slowConvergenceMixedSdp.eqOp (bmFactor (slowConvergenceNearOptFactor ε))).ofLp 1 =
      4 - ε := by
    rw [MixedSdp.eqOp_apply, inner_slowMixed_A1]
    simp_rw [toMatrix_bmFactor_apply]
    simp only [Fin.sum_univ_three, Fin.sum_univ_two, castSucc_zero_fin3, castSucc_one_fin3,
      castSucc_two_fin3, slowConvergenceNearOptFactor, Matrix.of_apply]
    linarith [h1, h2, h3]
  exact ⟨hbm, heq0, heq1⟩

/-- **Slow-convergence mechanism (`main.tex:602-603`)**: along `slowConvergenceNearOptFactor ε`,
`pinf = ε / 5`, `‖dualEqUpdate - yₐ‖ = p * μ * ε`, and across consecutive steps `0 < ε₁ < ε₀ ≤ 2`,
`penaltyRatio = ε₁ / (μ * (ε₀ - ε₁))`, triggering penalty growth under
`AugMixingParams.default 3` whenever `6 / 5 < ε₁ / (μ * (ε₀ - ε₁))`. -/
theorem slowConvergence_nearOpt_small_dual_step {ε₀ ε₁ p μ δ : ℝ} (hε₁ : 0 < ε₁)
    (hε01 : ε₁ < ε₀) (hε₀ : ε₀ ≤ 2) (hp : 0 ≤ p) (hμ : 0 < μ) :
    let V₀ := slowConvergenceNearOptFactor ε₀
    let V₁ := slowConvergenceNearOptFactor ε₁
    slowConvergenceMixedSdp.bmObj V₁ = ε₁ ∧
      slowConvergenceMixedSdp.pinf (bmFactor V₁) = ε₁ / 5 ∧
      (∀ yₐ : EuclideanSpace ℝ (Fin 2),
        dualEqUpdate slowConvergenceMixedSdp yₐ p μ V₁ - yₐ = (p * μ) • WithLp.toLp 2 ![0, ε₁] ∧
        ‖dualEqUpdate slowConvergenceMixedSdp yₐ p μ V₁ - yₐ‖ = p * μ * ε₁) ∧
      (μ * ε₁ < δ → 0 < p → ∀ yₐ : EuclideanSpace ℝ (Fin 2),
        ‖dualEqUpdate slowConvergenceMixedSdp yₐ p μ V₁ - yₐ‖ < p * δ) ∧
      penaltyRatio slowConvergenceMixedSdp V₀ V₁ 0 μ = ε₁ / (μ * (ε₀ - ε₁)) ∧
      ((6 / 5 : ℝ) < ε₁ / (μ * (ε₀ - ε₁)) →
        μ < (AugMixingParams.default 3).penaltyStep μ
          (penaltyRatio slowConvergenceMixedSdp V₀ V₁ 0 μ)) := by
  intro V₀ V₁
  obtain ⟨_, h0_eq0, h0_eq1⟩ := slowConvergenceNearOpt_eval (by linarith) hε₀
  obtain ⟨h1_obj, h1_eq0, h1_eq1⟩ := slowConvergenceNearOpt_eval hε₁.le (by linarith)
  have hpinf : slowConvergenceMixedSdp.pinf (bmFactor V₁) = ε₁ / 5 := by
    rw [MixedSdp.pinf_def]
    have hv1 : vecMaxNorm (fun i : Fin 2 ↦ slowConvergenceMixedSdp.a i -
        (slowConvergenceMixedSdp.eqOp (bmFactor V₁)).ofLp i) = ε₁ := by
      rw [vecMaxNorm_def]; simp only [Nat.ofNat_pos, ↓reduceDIte]
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ ?_) ?_
      · fin_cases i
        · change |slowConvergenceMixedSdp.a 0 -
              (slowConvergenceMixedSdp.eqOp (bmFactor V₁)).ofLp 0| ≤ ε₁
          rw [h1_eq0]; change |(4 : ℝ) - 4| ≤ ε₁; norm_num; exact hε₁.le
        · change |slowConvergenceMixedSdp.a 1 -
              (slowConvergenceMixedSdp.eqOp (bmFactor V₁)).ofLp 1| ≤ ε₁
          rw [h1_eq1]; simp [slowConvergenceMultiSdp_a_one, abs_of_pos hε₁]
      · refine le_trans ?_ (Finset.le_sup' (fun i : Fin 2 ↦ |slowConvergenceMixedSdp.a i -
          (slowConvergenceMixedSdp.eqOp (bmFactor V₁)).ofLp i|) (Finset.mem_univ 1))
        change ε₁ ≤ |slowConvergenceMixedSdp.a 1 -
            (slowConvergenceMixedSdp.eqOp (bmFactor V₁)).ofLp 1|
        rw [h1_eq1]; simp [slowConvergenceMultiSdp_a_one, abs_of_pos hε₁]
    have hv2 : vecMaxNorm (fun j : Fin 0 ↦ max (slowConvergenceMixedSdp.b j -
        (slowConvergenceMixedSdp.ineqOp (bmFactor V₁)).ofLp j) 0) = 0 := by
      rw [vecMaxNorm_def]; simp
    have hva : vecMaxNorm slowConvergenceMixedSdp.a = 4 := by
      rw [vecMaxNorm_def]; simp only [Nat.ofNat_pos, ↓reduceDIte]
      refine le_antisymm (Finset.sup'_le _ _ fun i _ ↦ by fin_cases i <;> norm_num)
        (le_trans (by norm_num) (Finset.le_sup' (fun i : Fin 2 ↦ |slowConvergenceMixedSdp.a i|)
          (Finset.mem_univ 0)))
    have hvb : vecMaxNorm slowConvergenceMixedSdp.b = 0 := by rw [vecMaxNorm_def]; simp
    rw [hv1, hv2, hva, hvb, max_eq_left hε₁.le, max_eq_left (by norm_num : (0 : ℝ) ≤ 4)]; norm_num
  have hdual : ∀ yₐ : EuclideanSpace ℝ (Fin 2),
      dualEqUpdate slowConvergenceMixedSdp yₐ p μ V₁ - yₐ = (p * μ) • WithLp.toLp 2 ![0, ε₁] ∧
      ‖dualEqUpdate slowConvergenceMixedSdp yₐ p μ V₁ - yₐ‖ = p * μ * ε₁ := fun yₐ ↦ by
    have hdiff : dualEqUpdate slowConvergenceMixedSdp yₐ p μ V₁ - yₐ =
        (p * μ) • WithLp.toLp 2 ![0, ε₁] := by
      ext i; fin_cases i
      · change (dualEqUpdate slowConvergenceMixedSdp yₐ p μ V₁).ofLp 0 - yₐ.ofLp 0 = _
        rw [dualEqUpdate_apply, h1_eq0]; simp [MultiBlockSdp.toMixedSdp_a]
      · change (dualEqUpdate slowConvergenceMixedSdp yₐ p μ V₁).ofLp 1 - yₐ.ofLp 1 = _
        rw [dualEqUpdate_apply, h1_eq1]; simp [MultiBlockSdp.toMixedSdp_a]
    have hnorm : ‖(p * μ) • WithLp.toLp 2 ![0, ε₁]‖ = p * μ * ε₁ := by
      rw [norm_smul, EuclideanSpace.norm_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs,
        zero_pow two_ne_zero, zero_add, Real.sqrt_sq hε₁.le, abs_of_nonneg (mul_nonneg hp hμ.le)]
    exact ⟨hdiff, hdiff ▸ hnorm⟩
  have hratio : penaltyRatio slowConvergenceMixedSdp V₀ V₁ 0 μ = ε₁ / (μ * (ε₀ - ε₁)) := by
    have hact1 : activeDualIneqSet slowConvergenceMixedSdp V₁ 0 = ∅ := Finset.eq_empty_of_isEmpty _
    have hnum : penaltyNumSq slowConvergenceMixedSdp V₁ 0 = ε₁ ^ 2 := by
      rw [penaltyNumSq_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, norm_sq_projActive, hact1,
        Finset.sum_empty, add_zero]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      change (slowConvergenceMixedSdp.a 0 -
          (slowConvergenceMixedSdp.eqOp (bmFactor V₁)).ofLp 0) ^ 2 +
        (slowConvergenceMixedSdp.a 1 -
          (slowConvergenceMixedSdp.eqOp (bmFactor V₁)).ofLp 1) ^ 2 = ε₁ ^ 2
      rw [h1_eq0, h1_eq1]; simp [MultiBlockSdp.toMixedSdp_a]
    have hden : penaltyDenSq slowConvergenceMixedSdp V₀ V₁ 0 = (ε₀ - ε₁) ^ 2 := by
      rw [penaltyDenSq_apply, PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, norm_sq_projActive, hact1,
        Finset.sum_empty, add_zero, MixedSdp.eqOp_sub]
      simp only [WithLp.ofLp_sub, Pi.sub_apply, Real.norm_eq_abs, sq_abs]
      change ((slowConvergenceMixedSdp.eqOp (bmFactor V₁)).ofLp 0 -
          (slowConvergenceMixedSdp.eqOp (bmFactor V₀)).ofLp 0) ^ 2 +
        ((slowConvergenceMixedSdp.eqOp (bmFactor V₁)).ofLp 1 -
          (slowConvergenceMixedSdp.eqOp (bmFactor V₀)).ofLp 1) ^ 2 = (ε₀ - ε₁) ^ 2
      rw [h0_eq0, h0_eq1, h1_eq0, h1_eq1]; ring
    rw [penaltyRatio_apply, hnum, hden, Real.sqrt_sq hε₁.le, Real.sqrt_sq (by linarith)]
  refine ⟨h1_obj, hpinf, hdual, fun hlt hp_pos yₐ ↦ ?_, hratio, fun hgt ↦ ?_⟩
  · rw [(hdual yₐ).2]; nlinarith
  · rw [hratio, AugMixingParams.penaltyStep_apply]
    exact penaltyUpdate_gt_of_gt hμ (by simp; norm_num) (by simpa using hgt)

end SlowConvergenceExample

attribute [nolint defsWithUnderscore] slowConvergenceC0 slowConvergenceJ3 slowConvergenceI3
  slowConvergenceMultiSdp slowConvergenceMixedSdp slowConvergenceOptPrimal
  slowConvergenceOptFactor slowConvergenceNearOptFactor

end Papers.arxiv_2507_20386
