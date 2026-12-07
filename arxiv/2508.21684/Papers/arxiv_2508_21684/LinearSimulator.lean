module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant A. Joshi, Saviz Mowlavi, Mouhacine
   Benosman, "A Dual Ensemble Kalman Filter Approach to Robust Control of Nonlinear Systems: An
   Application to Partial Differential Equations", arXiv:2508.21684,
   https://arxiv.org/abs/2508.21684v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21684.Helpers

/-!
# Simulator-Based Linear System Identification, Hamiltonian Minimization, and Algorithm 1

Formalization of Section II-C (simulator-based linear implementation: Remark 3 basis-vector
system identification, linear control Hamiltonian minimization, and consistency of the known-`B`
and unknown-`B` branches of Algorithm 1) of:
Anant A. Joshi, Saviz Mowlavi, and Mouhacine Benosman, *A Dual Ensemble Kalman Filter Approach to
Robust Control of Nonlinear Systems: An Application to Partial Differential Equations*,
`arXiv:2508.21684`.

## Main declarations

- `system_id_from_simulator`: exact recovery of columns of `A` and `B`
  in `n + m` evaluations of `linearSimulator A B`.
- `linearSimHamiltonian_minimizer_le`,
  `linearSimHamiltonian_eq_minimizer_iff`: global quadratic optimality
  and uniqueness of `-(Matrix.careGain B R P_N *ᵥ x)`.
- `algRobustControl_branches_consistent`: equivalence of the Moore–Penrose
  known-`B` formula and the minimum-norm simulator optimization branch under full row rank of `B`.
- `algRobustControlKnownB_eq_linearRegularizedRobustTerm` (Remark 2): exact
  identification of the known-`B` Algorithm 1 output with `linearRegularizedRobustTerm`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.21684v1`, Section II-C,
lines 281–343):
- Remark 3 (`main.tex:291-294`): `system_id_from_simulator`.
- Eq. (4) (`main.tex:316-323`): `linearSimHamiltonian_minimizer_le`,
  `linearSimHamiltonian_eq_minimizer_iff`.
- Algorithm 1 (`main.tex:329-343`): `algRobustControl_branches_consistent`,
  `algRobustControlKnownB_eq_linearRegularizedRobustTerm`.

## Formalization notes

See `Papers/arxiv_2508_21684/README.md` (`## Formalization Notes`) and
`Papers/arxiv_2508_21684/Counterexamples.lean` regarding the right pseudoinverse `B.pinv` for wide
input matrices `m > n`.
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2508_21684

section SimulatorAndAlgorithm1

variable {n m : Type*}

/-- **Remark 3 (`main.tex:291-294`)**:
Evaluating the disturbance-free simulator `S(x, u) = A x + B u` on coordinate basis vectors
recovers the columns of `A` and `B` in `n + m` evaluations. -/
theorem system_id_from_simulator [Fintype n] [Fintype m] [DecidableEq n] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) :
    (∀ i : n, A *ᵥ Pi.single i 1 = linearSimulator A B (Pi.single i 1) 0) ∧
      (∀ j : m, B *ᵥ Pi.single j 1 = linearSimulator A B 0 (Pi.single j 1)) :=
  ⟨fun i ↦ by simp [linearSimulator_apply],
    fun j ↦ by simp [linearSimulator_apply]⟩

private lemma two_mul_linearSimHamiltonian_eq [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) (R : Matrix m m ℝ)
    (P_N : Matrix n n ℝ) (x : n → ℝ) (u : m → ℝ) :
    2 * linearSimHamiltonian A B Q R P_N x u =
      Matrix.quadAffineHamiltonian (A *ᵥ x) B (x ⬝ᵥ (Q *ᵥ x)) R ((2 : ℝ) • (P_N *ᵥ x)) u := by
  rw [linearSimHamiltonian_apply, linearSimulator_apply, Matrix.quadAffineHamiltonian_apply,
    dotProduct_smul, smul_eq_mul, dotProduct_comm (P_N *ᵥ x) (A *ᵥ x + B *ᵥ u)]
  ring

/-- Global optimality of `-(Matrix.careGain B R P_N *ᵥ x)` for the linear simulator
control Hamiltonian `linearSimHamiltonian` (Eq. (4), `main.tex:316-323`). -/
theorem linearSimHamiltonian_minimizer_le [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) {R : Matrix m m ℝ}
    (hR : R.PosDef) (P_N : Matrix n n ℝ) (x : n → ℝ) (u : m → ℝ) :
    linearSimHamiltonian A B Q R P_N x (-(Matrix.careGain B R P_N *ᵥ x)) ≤
      linearSimHamiltonian A B Q R P_N x u := by
  have hle := Matrix.quadAffineHamiltonian_minimizer_le
    (A *ᵥ x) B (x ⬝ᵥ (Q *ᵥ x)) hR ((2 : ℝ) • (P_N *ᵥ x)) u
  rw [Matrix.quadAffineMinimizer_two_smul_mulVec] at hle
  linarith [two_mul_linearSimHamiltonian_eq A B Q R P_N x (-(Matrix.careGain B R P_N *ᵥ x)),
    two_mul_linearSimHamiltonian_eq A B Q R P_N x u]

/-- Strict uniqueness of `-(Matrix.careGain B R P_N *ᵥ x)` as the global minimizer of
`u ↦ linearSimHamiltonian A B Q R P_N x u` when `R.PosDef`. -/
theorem linearSimHamiltonian_eq_minimizer_iff [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ) {R : Matrix m m ℝ}
    (hR : R.PosDef) (P_N : Matrix n n ℝ) (x : n → ℝ) (u : m → ℝ) :
    linearSimHamiltonian A B Q R P_N x u =
      linearSimHamiltonian A B Q R P_N x (-(Matrix.careGain B R P_N *ᵥ x)) ↔
        u = -(Matrix.careGain B R P_N *ᵥ x) := by
  have hiff := Matrix.quadAffineHamiltonian_eq_minimizer_iff
    (A *ᵥ x) B (x ⬝ᵥ (Q *ᵥ x)) hR ((2 : ℝ) • (P_N *ᵥ x)) u
  rw [Matrix.quadAffineMinimizer_two_smul_mulVec,
    ← two_mul_linearSimHamiltonian_eq A B Q R P_N x u,
    ← two_mul_linearSimHamiltonian_eq A B Q R P_N x
      (-(Matrix.careGain B R P_N *ᵥ x))] at hiff
  constructor
  · intro heq
    exact hiff.mp (congrArg (2 * ·) heq)
  · intro hu
    rw [hu]

/-- **Consistency of the Known-`B` and Unknown-`B` Branches of Algorithm 1
(`main.tex:329-343`)**:
When `B.rank = Fintype.card n`, the Moore–Penrose candidate
`v := (max (euclidNorm (P_N *ᵥ x)) r)⁻¹ • (B.pinv *ᵥ (P_N *ᵥ x))`
satisfies the least-norm simulator optimization criterion `IsAlgRobustSimMinimizer`, and every
vector `v'` satisfying `IsAlgRobustSimMinimizer (linearSimulator A B) P_N r x v'` yields the
exact same robust control output `-lam • v' = algRobustControlKnownB B P_N r lam x`. -/
theorem algRobustControl_branches_consistent [Fintype n] [Fintype m]
    (A : Matrix n n ℝ) {B : Matrix n m ℝ}
    (hB : B.rank = Fintype.card n) (P_N : Matrix n n ℝ) (r lam : ℝ) (x : n → ℝ) :
    let v : m → ℝ :=
      (max (euclidNorm (P_N *ᵥ x)) r)⁻¹ • (B.pinv *ᵥ (P_N *ᵥ x))
    IsAlgRobustSimMinimizer (linearSimulator A B) P_N r x v ∧
      ∀ v' : m → ℝ,
        IsAlgRobustSimMinimizer (linearSimulator A B) P_N r x v' →
          -lam • v' = algRobustControlKnownB B P_N r lam x := by
  intro v
  set target : n → ℝ := (max (euclidNorm (P_N *ᵥ x)) r)⁻¹ • (P_N *ᵥ x)
  have hv_eq_mp : v = B.pinv *ᵥ target := by
    dsimp only [v, target]
    rw [Matrix.mulVec_smul]
  have hSv : linearSimulator A B 0 v = target := by
    simp only [linearSimulator_apply, Matrix.mulVec_zero, zero_add]
    rw [hv_eq_mp, mulVec_pinv_eq_self_of_rank hB]
  have hv_min : IsAlgRobustSimMinimizer (linearSimulator A B) P_N r x v := by
    rw [isAlgRobustSimMinimizer_def]
    dsimp only [target] at hSv ⊢
    refine ⟨fun w ↦ ?_, fun w hw ↦ ?_⟩
    · rw [hSv, sub_self, (euclidNorm_eq_zero_iff 0).mpr rfl]
      exact euclidNorm_nonneg _
    · rw [hSv, sub_self, (euclidNorm_eq_zero_iff 0).mpr rfl, euclidNorm_eq_zero_iff,
        sub_eq_zero] at hw
      simp only [linearSimulator_apply, Matrix.mulVec_zero, zero_add] at hw
      have hpyth := pythagoras_pinv_fiber B
        ((max (euclidNorm (P_N *ᵥ x)) r)⁻¹ • (P_N *ᵥ x)) hw
      dsimp only at hpyth
      rw [← hv_eq_mp] at hpyth
      have hdiff_nonneg : 0 ≤ euclidNorm (w - v) ^ 2 := sq_nonneg _
      nlinarith [euclidNorm_nonneg v, euclidNorm_nonneg w]
  refine ⟨hv_min, fun v' hv' ↦ ?_⟩
  rw [isAlgRobustSimMinimizer_def] at hv'
  dsimp only [target] at hv' hSv
  have hSv'_le :
      euclidNorm (linearSimulator A B 0 v' -
        (max (euclidNorm (P_N *ᵥ x)) r)⁻¹ • (P_N *ᵥ x)) ≤ 0 := by
    have h0 := hv'.1 v
    rw [hSv, sub_self, (euclidNorm_eq_zero_iff 0).mpr rfl] at h0
    exact h0
  have hBv' : B *ᵥ v' = (max (euclidNorm (P_N *ᵥ x)) r)⁻¹ • (P_N *ᵥ x) := by
    have h0 :
        euclidNorm (linearSimulator A B 0 v' -
          (max (euclidNorm (P_N *ᵥ x)) r)⁻¹ • (P_N *ᵥ x)) = 0 :=
      le_antisymm hSv'_le (euclidNorm_nonneg _)
    rw [euclidNorm_eq_zero_iff, sub_eq_zero] at h0
    simpa [linearSimulator_apply] using h0
  have hv'_norm_le : euclidNorm v' ≤ euclidNorm v := by
    refine hv'.2 v ?_
    rw [hSv, sub_self, (euclidNorm_eq_zero_iff 0).mpr rfl]
    exact (le_antisymm hSv'_le (euclidNorm_nonneg _)).symm
  have hpyth := pythagoras_pinv_fiber B
    ((max (euclidNorm (P_N *ᵥ x)) r)⁻¹ • (P_N *ᵥ x)) hBv'
  dsimp only at hpyth
  rw [← hv_eq_mp] at hpyth
  have hdiff_sq : euclidNorm (v' - v) ^ 2 = 0 := by
    nlinarith [euclidNorm_nonneg v, euclidNorm_nonneg v', sq_nonneg (euclidNorm (v' - v))]
  have hv'_eq_v : v' = v := by
    have hdiff0 : euclidNorm (v' - v) = 0 := sq_eq_zero_iff.mp hdiff_sq
    exact sub_eq_zero.mp ((euclidNorm_eq_zero_iff _).mp hdiff0)
  rw [hv'_eq_v, algRobustControlKnownB_def]

/-- **Known-`B` Algorithm 1 Output Equals Regularized Lyapunov-Redesign Control (Algorithm 1,
`main.tex:329-343`, Remark 2)**:
For any gain `lam : ℝ` and regularization parameter `r : ℝ`, the known-`B` branch of Algorithm 1
`algRobustControlKnownB B P_N r lam x` coincides identically with `linearRegularizedRobustTerm`
evaluated at the constant bound `fun _ _ ↦ lam`. -/
theorem algRobustControlKnownB_eq_linearRegularizedRobustTerm [Fintype n] [Fintype m]
    (B : Matrix n m ℝ) (P_N : Matrix n n ℝ) (r lam t : ℝ) (x : n → ℝ) :
    algRobustControlKnownB B P_N r lam x =
      linearRegularizedRobustTerm B P_N (fun _ _ ↦ lam) r t x := by
  rw [algRobustControlKnownB_def, linearRegularizedRobustTerm_def, smul_smul, neg_mul,
    div_eq_mul_inv]

end SimulatorAndAlgorithm1

end Papers.arxiv_2508_21684
