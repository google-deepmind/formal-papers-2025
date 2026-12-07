module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gil Goldshlager, Jiang Hu, Lin Lin, "A
   Sketch-and-Project Analysis of Subsampled Natural Gradient Algorithms", arXiv:2508.21022
   (v3), https://arxiv.org/abs/2508.21022v3. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import Papers.arxiv_2508_21022.SketchAndProject

import Mathlib.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.InnerProductSpace.SingularValues
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# SPRING Acceleration Equivalence and LLQ Acceleration Conjecture

This module formalizes the equivalence between Nesterov-accelerated regularized sketch-and-project
and the subsampled projected-increment natural gradient (SPRING) algorithm (Theorem 6.1,
Appendix H), the conjectured `λ = 0` accelerated convergence rate of SVS-SPRING on consistent
linear least-quadratics (Conjecture 6.2), an explicit `λ > 0` counterexample to the unguarded rate
formula, and unconditional exact convergence in the isotropic full-batch regime under standard Lean
axioms.

## Main declarations

1. **Accelerated regularized sketch-and-project and SPRING equivalence**:
   `arkOrigStep`, `arkOrigIter`, `arkNewStep`, `arkNewIter`, `springStep`, `springIter`,
   `arkNewNgdIter`, `springStep_zero_mom_fst`, `arkOrigIter_eq_arkNewIter`,
   `arkNewStep_ngdSubproblem_eq_springStep`, `arkNewStep_ngdSubproblem_rescaled_eq_springStep`,
   `springIter_eq_arkNewIter_ngdSubproblem`.
2. **SPRING Markov iterate law, LLQ acceleration conjecture, and unconditional base cases**:
   `springLinearIterPMF`, `map_fst_springLinearIterPMF_zero_mom`,
   `mem_range_transpose_of_mem_support_springLinearIterPMF`, `SVSSpringLLQConjecture`,
   `not_conj_spring_unguarded_lam_pos`,
   `expected_norm_sq_springLinearIterPMF_isotropic_fullBatch_eq_zero`,
   `regBlockKaczmarz_and_ark_fin_two_witness`.

## Source correspondence

- `arXiv:2508.21022v3`, Section 6 and Appendix H.

## Source notes

- **Section 6, Conjecture 6.2 (`\label{conj:spring}`, `main.tex:504-511`)**: The literal expression
  `1 - κ(H)⁻¹ · √(α / β) / γ` in Conjecture 6.2 breaks down for `λ > 0`, because as `λ → ∞` we
  have `α = Θ((1 + λ)⁻¹)`, `β = Θ(1)`, and `γ = Θ((1 + λ)⁻¹)`, so `√(α / β) / γ = Θ(√(1 + λ))`
  diverges and drives the base `< 0` (`not_conj_spring_unguarded_lam_pos` on
  `H = diagonal ![1, 2]`, `J = 1`, `k = 2`, `b = 0`, refuting both the unguarded `λ ≥ 0` formula
  and its `max 0 (...)` variant). `SVSSpringLLQConjecture` scopes the open conjecture to `λ = 0`
  (matching `fig:spring`) with `0 < c₀ ≤ 1 / 2` and `min 1 (√(α / β) / γ)`.
-/

public section

namespace Papers.arxiv_2508_21022

open MeasureTheory
open scoped BigOperators ENNReal InnerProductSpace Matrix Matrix.Norms.L2Operator MatrixOrder

/-! ### 1. Accelerated Regularized Sketch-and-Project and SPRING Equivalence -/

/-- One step `(θ̃_{t+1}, ϕ̃_{t+1})` of the Nesterov-accelerated regularized sketch-and-project
method in its standard `(w_t, ϕ̃_{t+1}, θ̃_{t+1})` parameterization. -/
noncomputable def arkOrigStep {m n k : ℕ} (Ω : Matrix (Fin k) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam μ_mom η_tilde : ℝ)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  let w := (regPinv (Ω * J) lam).toEuclideanLin (Ω.toEuclideanLin (J.toEuclideanLin state.1 - b))
  let ϕ_next := μ_mom • (state.2 - w)
  (state.1 - w + η_tilde • ϕ_next, ϕ_next)
/-- Definitional expansion of `arkOrigStep`. -/
theorem arkOrigStep_def {m n k : ℕ} (Ω : Matrix (Fin k) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam μ_mom η_tilde : ℝ)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    arkOrigStep Ω J b lam μ_mom η_tilde state =
      (let w :=
        (regPinv (Ω * J) lam).toEuclideanLin (Ω.toEuclideanLin (J.toEuclideanLin state.1 - b))
       let ϕ_next := μ_mom • (state.2 - w)
       (state.1 - w + η_tilde • ϕ_next, ϕ_next)) := by rfl
@[simp] theorem arkOrigStep_fst {m n k : ℕ} (Ω : Matrix (Fin k) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam μ_mom η_tilde : ℝ)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (arkOrigStep Ω J b lam μ_mom η_tilde state).1 =
      state.1 -
        (regPinv (Ω * J) lam).toEuclideanLin (Ω.toEuclideanLin (J.toEuclideanLin state.1 - b)) +
        η_tilde • (μ_mom • (state.2 -
          (regPinv (Ω * J) lam).toEuclideanLin
            (Ω.toEuclideanLin (J.toEuclideanLin state.1 - b)))) := by rfl
@[simp] theorem arkOrigStep_snd {m n k : ℕ} (Ω : Matrix (Fin k) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam μ_mom η_tilde : ℝ)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (arkOrigStep Ω J b lam μ_mom η_tilde state).2 =
      μ_mom • (state.2 -
        (regPinv (Ω * J) lam).toEuclideanLin
          (Ω.toEuclideanLin (J.toEuclideanLin state.1 - b))) := by rfl

/-- Trajectory `(θ̃_t, ϕ̃_t)` of `arkOrigStep` initialized at `(θ₀, 0)` along a sketch sequence
`Ω : ℕ → Matrix (Fin k) (Fin m) ℝ`. -/
noncomputable def arkOrigIter {m n k : ℕ} (Ω : ℕ → Matrix (Fin k) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam μ_mom η_tilde : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (θ₀, 0)
  | t + 1 => arkOrigStep (Ω t) J b lam μ_mom η_tilde (arkOrigIter Ω J b lam μ_mom η_tilde θ₀ t)
@[simp] theorem arkOrigIter_zero {m n k : ℕ} (Ω : ℕ → Matrix (Fin k) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam μ_mom η_tilde : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) : arkOrigIter Ω J b lam μ_mom η_tilde θ₀ 0 = (θ₀, 0) := by rfl
@[simp] theorem arkOrigIter_succ {m n k : ℕ} (Ω : ℕ → Matrix (Fin k) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam μ_mom η_tilde : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    arkOrigIter Ω J b lam μ_mom η_tilde θ₀ (t + 1) =
      arkOrigStep (Ω t) J b lam μ_mom η_tilde (arkOrigIter Ω J b lam μ_mom η_tilde θ₀ t) := by rfl

/-- One step `(θ_{t+1}, ϕ_{t+1})` of the reformulated Nesterov-accelerated regularized
sketch-and-project method for `J θ = b`. -/
noncomputable def arkNewStep {m n k : ℕ} (Ω : Matrix (Fin k) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam μ_mom η : ℝ)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  let ϕ_next := μ_mom • state.2 +
    (regPinv (Ω * J) lam).toEuclideanLin
      (Ω.toEuclideanLin (b - J.toEuclideanLin (state.1 + μ_mom • state.2)))
  (state.1 + η • ϕ_next, ϕ_next)
/-- Definitional expansion of `arkNewStep`. -/
theorem arkNewStep_def {m n k : ℕ} (Ω : Matrix (Fin k) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam μ_mom η : ℝ)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    arkNewStep Ω J b lam μ_mom η state =
      (let ϕ_next := μ_mom • state.2 +
        (regPinv (Ω * J) lam).toEuclideanLin
          (Ω.toEuclideanLin (b - J.toEuclideanLin (state.1 + μ_mom • state.2)))
       (state.1 + η • ϕ_next, ϕ_next)) := by rfl
@[simp] theorem arkNewStep_fst {m n k : ℕ} (Ω : Matrix (Fin k) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam μ_mom η : ℝ)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (arkNewStep Ω J b lam μ_mom η state).1 =
      state.1 + η • (μ_mom • state.2 +
        (regPinv (Ω * J) lam).toEuclideanLin
          (Ω.toEuclideanLin (b - J.toEuclideanLin (state.1 + μ_mom • state.2)))) := by rfl
@[simp] theorem arkNewStep_snd {m n k : ℕ} (Ω : Matrix (Fin k) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam μ_mom η : ℝ)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (arkNewStep Ω J b lam μ_mom η state).2 =
      μ_mom • state.2 +
        (regPinv (Ω * J) lam).toEuclideanLin
          (Ω.toEuclideanLin (b - J.toEuclideanLin (state.1 + μ_mom • state.2))) := by rfl

/-- Trajectory `(θ_t, ϕ_t)` of `arkNewStep` initialized at `(θ₀, 0)` along a sketch sequence
`Ω : ℕ → Matrix (Fin k) (Fin m) ℝ`. -/
noncomputable def arkNewIter {m n k : ℕ} (Ω : ℕ → Matrix (Fin k) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam μ_mom η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) : ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (θ₀, 0)
  | t + 1 => arkNewStep (Ω t) J b lam μ_mom η (arkNewIter Ω J b lam μ_mom η θ₀ t)
@[simp] theorem arkNewIter_zero {m n k : ℕ} (Ω : ℕ → Matrix (Fin k) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam μ_mom η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) : arkNewIter Ω J b lam μ_mom η θ₀ 0 = (θ₀, 0) := by rfl
@[simp] theorem arkNewIter_succ {m n k : ℕ} (Ω : ℕ → Matrix (Fin k) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam μ_mom η : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    arkNewIter Ω J b lam μ_mom η θ₀ (t + 1) =
      arkNewStep (Ω t) J b lam μ_mom η (arkNewIter Ω J b lam μ_mom η θ₀ t) := by rfl

/-- One step `(θ_{t+1}, ϕ_{t+1})` of the subsampled projected-increment natural gradient (SPRING)
algorithm with Jacobian `J`, residual `r`, regularization `lam`, momentum `μ_mom`, step size `η`,
and row mini-batch `S`. -/
noncomputable def springStep {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (lam μ_mom η : ℝ) (S : RowBatch m k)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) :=
  let ϕ_next := μ_mom • state.2 +
    (regPinv (subMat S J) lam).toEuclideanLin
      (subVec S r - μ_mom • (subMat S J).toEuclideanLin state.2)
  (state.1 - η • ϕ_next, ϕ_next)
/-- Definitional expansion of `springStep`. -/
theorem springStep_def {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (lam μ_mom η : ℝ) (S : RowBatch m k)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    springStep J r lam μ_mom η S state =
      (let ϕ_next := μ_mom • state.2 +
        (regPinv (subMat S J) lam).toEuclideanLin
          (subVec S r - μ_mom • (subMat S J).toEuclideanLin state.2)
       (state.1 - η • ϕ_next, ϕ_next)) := by rfl
@[simp] theorem springStep_fst {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (lam μ_mom η : ℝ) (S : RowBatch m k)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (springStep J r lam μ_mom η S state).1 =
      state.1 - η • (μ_mom • state.2 +
        (regPinv (subMat S J) lam).toEuclideanLin
          (subVec S r - μ_mom • (subMat S J).toEuclideanLin state.2)) := by rfl
@[simp] theorem springStep_snd {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (lam μ_mom η : ℝ) (S : RowBatch m k)
    (state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :
    (springStep J r lam μ_mom η S state).2 =
      μ_mom • state.2 +
        (regPinv (subMat S J) lam).toEuclideanLin
          (subVec S r - μ_mom • (subMat S J).toEuclideanLin state.2) := by rfl

/-- At zero momentum `μ_mom = 0`, the parameter update of `springStep` reduces to `sngStep`. -/
theorem springStep_zero_mom_fst {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (lam η : ℝ) (S : RowBatch m k)
    (θ ϕ : EuclideanSpace ℝ (Fin n)) :
    (springStep J r lam 0 η S (θ, ϕ)).1 = sngStep J r lam η S θ := by
  simp [springStep_fst, sngStep_def]

/-- Exact trajectory equivalence between the standard Nesterov-accelerated regularized
sketch-and-project iteration `arkOrigIter` with step size `η_tilde` and the reformulated iteration
`arkNewIter` with step size `η = 1 + μ_mom * (η_tilde - 1)` via `ϕ̃_t = μ_mom • ϕ_t` and
`θ̃_t = θ_t + μ_mom • ϕ_t`. -/
theorem arkOrigIter_eq_arkNewIter {m n k : ℕ} (Ω : ℕ → Matrix (Fin k) (Fin m) ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (b : EuclideanSpace ℝ (Fin m)) (lam μ_mom η_tilde : ℝ)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    (arkOrigIter Ω J b lam μ_mom η_tilde θ₀ t).2 =
        μ_mom • (arkNewIter Ω J b lam μ_mom (1 + μ_mom * (η_tilde - 1)) θ₀ t).2 ∧
      (arkOrigIter Ω J b lam μ_mom η_tilde θ₀ t).1 =
        (arkNewIter Ω J b lam μ_mom (1 + μ_mom * (η_tilde - 1)) θ₀ t).1 +
          μ_mom • (arkNewIter Ω J b lam μ_mom (1 + μ_mom * (η_tilde - 1)) θ₀ t).2 := by
  let η := 1 + μ_mom * (η_tilde - 1)
  change (arkOrigIter Ω J b lam μ_mom η_tilde θ₀ t).2 =
      μ_mom • (arkNewIter Ω J b lam μ_mom η θ₀ t).2 ∧
    (arkOrigIter Ω J b lam μ_mom η_tilde θ₀ t).1 =
      (arkNewIter Ω J b lam μ_mom η θ₀ t).1 + μ_mom • (arkNewIter Ω J b lam μ_mom η θ₀ t).2
  induction t with
  | zero => simp
  | succ t ih =>
    rcases ih with ⟨hϕ, hθ⟩
    let sNew := arkNewIter Ω J b lam μ_mom η θ₀ t
    let u := (regPinv (Ω t * J) lam).toEuclideanLin
      ((Ω t).toEuclideanLin (b - J.toEuclideanLin (sNew.1 + μ_mom • sNew.2)))
    have hw : (regPinv (Ω t * J) lam).toEuclideanLin
        ((Ω t).toEuclideanLin (J.toEuclideanLin
          (arkOrigIter Ω J b lam μ_mom η_tilde θ₀ t).1 - b)) = -u := by
      rw [hθ, show J.toEuclideanLin (sNew.1 + μ_mom • sNew.2) - b =
        -(b - J.toEuclideanLin (sNew.1 + μ_mom • sNew.2)) by abel, map_neg, map_neg]
    refine ⟨by rw [arkOrigIter_succ, arkNewIter_succ, arkOrigStep_snd, arkNewStep_snd, hw, hϕ,
      sub_neg_eq_add], ?_⟩
    rw [arkOrigIter_succ, arkNewIter_succ, arkOrigStep_fst, arkNewStep_fst, arkNewStep_snd,
      hw, hϕ, hθ]
    simp only [sub_neg_eq_add]
    let ϕ_next := μ_mom • sNew.2 + u
    change sNew.1 + μ_mom • sNew.2 + u + η_tilde • (μ_mom • ϕ_next) =
      (sNew.1 + η • ϕ_next) + μ_mom • ϕ_next
    rw [show sNew.1 + μ_mom • sNew.2 + u = sNew.1 + (1 : ℝ) • ϕ_next by
      simp only [ϕ_next, one_smul, add_assoc], smul_smul, add_assoc sNew.1, ← add_smul,
      add_assoc sNew.1, ← add_smul, show 1 + η_tilde * μ_mom = η + μ_mom by dsimp only [η]; ring]

/-- Applying `arkNewStep` with row-sampling sketch `batchSelect S` and step size `η₂` to the
natural gradient subproblem `J θ' = J θ - η₁ r` from rescaled momentum `(-η₁) • ϕ` recovers the
SPRING update `springStep` with joined step size `η₁ * η₂`. -/
theorem arkNewStep_ngdSubproblem_eq_springStep {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (lam μ_mom η₁ η₂ : ℝ) (S : RowBatch m k)
    (θ ϕ : EuclideanSpace ℝ (Fin n)) :
    (arkNewStep (batchSelect S) J (J.toEuclideanLin θ - η₁ • r) lam μ_mom η₂
        (θ, (-η₁) • ϕ)).1 =
      (springStep J r lam μ_mom (η₁ * η₂) S (θ, ϕ)).1 ∧
    (arkNewStep (batchSelect S) J (J.toEuclideanLin θ - η₁ • r) lam μ_mom η₂
        (θ, (-η₁) • ϕ)).2 =
      (-η₁) • (springStep J r lam μ_mom (η₁ * η₂) S (θ, ϕ)).2 := by
  have hvec : (batchSelect S).toEuclideanLin
      ((J.toEuclideanLin θ - η₁ • r) - J.toEuclideanLin (θ + μ_mom • ((-η₁) • ϕ))) =
        (-η₁) • (subVec S r - μ_mom • (subMat S J).toEuclideanLin ϕ) := by
    have hin : (J.toEuclideanLin θ - η₁ • r) - J.toEuclideanLin (θ + μ_mom • ((-η₁) • ϕ)) =
        (-η₁) • (r - μ_mom • J.toEuclideanLin ϕ) := by
      rw [map_add, map_smul, map_smul, smul_comm μ_mom (-η₁), smul_sub, neg_smul, neg_smul]; abel
    rw [← subVec_def, hin, subVec_smul, subVec_sub, subVec_smul, subVec_toEuclideanLin]
  have hsnd : (arkNewStep (batchSelect S) J (J.toEuclideanLin θ - η₁ • r) lam μ_mom η₂
      (θ, (-η₁) • ϕ)).2 = (-η₁) • (springStep J r lam μ_mom (η₁ * η₂) S (θ, ϕ)).2 := by
    rw [arkNewStep_snd, ← subMat_def, hvec, map_smul, smul_comm μ_mom (-η₁), ← smul_add,
      springStep_snd]
  refine ⟨?_, hsnd⟩
  rw [arkNewStep_fst, springStep_fst]
  have h1 : (regPinv (batchSelect S * J) lam).toEuclideanLin
      ((batchSelect S).toEuclideanLin ((J.toEuclideanLin θ - η₁ • r) -
        J.toEuclideanLin (θ + μ_mom • ((-η₁) • ϕ)))) =
      (-η₁) • (regPinv (subMat S J) lam).toEuclideanLin
        (subVec S r - μ_mom • (subMat S J).toEuclideanLin ϕ) := by
    rw [← subMat_def, hvec, map_smul]
  rw [h1, smul_comm μ_mom (-η₁), ← smul_add, smul_smul, show η₂ * -η₁ = -(η₁ * η₂) by ring]
  dsimp only; rw [neg_smul, ← sub_eq_add_neg]

/-- Inverse-rescaled form of `arkNewStep_ngdSubproblem_eq_springStep` when `η₁ ≠ 0`: rescaling
the output momentum by `-η₁⁻¹` yields `springStep J r lam μ_mom (η₁ * η₂) S (θ, ϕ)` in both
coordinates. -/
theorem arkNewStep_ngdSubproblem_rescaled_eq_springStep {m n k : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) (r : EuclideanSpace ℝ (Fin m)) (lam μ_mom : ℝ)
    {η₁ : ℝ} (hη₁ : η₁ ≠ 0) (η₂ : ℝ) (S : RowBatch m k)
    (θ ϕ : EuclideanSpace ℝ (Fin n)) :
    let out := arkNewStep (batchSelect S) J (J.toEuclideanLin θ - η₁ • r) lam μ_mom η₂
      (θ, (-η₁) • ϕ)
    (out.1, (-η₁⁻¹) • out.2) = springStep J r lam μ_mom (η₁ * η₂) S (θ, ϕ) := by
  rcases arkNewStep_ngdSubproblem_eq_springStep J r lam μ_mom η₁ η₂ S θ ϕ with ⟨hfst, hsnd⟩
  ext1
  · exact hfst
  · dsimp only; rw [hsnd, smul_smul, neg_mul_neg, inv_mul_cancel₀ hη₁, one_smul]

/-- Deterministic trajectory `(θ_t, ϕ_t)` of `springStep` initialized at `(θ₀, 0)` along a
mini-batch sequence `S : ℕ → RowBatch m k` and residual field
`r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)`. -/
noncomputable def springIter {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam μ_mom η : ℝ)
    (S : ℕ → RowBatch m k) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (θ₀, 0)
  | t + 1 =>
    let state := springIter J r lam μ_mom η S θ₀ t
    springStep J (r state.1) lam μ_mom η (S t) state
@[simp] theorem springIter_zero {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam μ_mom η : ℝ)
    (S : ℕ → RowBatch m k) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    springIter J r lam μ_mom η S θ₀ 0 = (θ₀, 0) := by rfl
@[simp] theorem springIter_succ {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam μ_mom η : ℝ)
    (S : ℕ → RowBatch m k) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    springIter J r lam μ_mom η S θ₀ (t + 1) =
      let state := springIter J r lam μ_mom η S θ₀ t
      springStep J (r state.1) lam μ_mom η (S t) state := by rfl

/-- Multi-step trajectory of `arkNewStep` applied to the natural gradient subproblem
`J θ' = J θ_t - η₁ r(θ_t)` with row-sampling sketch `batchSelect (S t)` from `(θ₀, 0)`. -/
noncomputable def arkNewNgdIter {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam μ_mom η₁ η₂ : ℝ)
    (S : ℕ → RowBatch m k) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    ℕ → EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)
  | 0 => (θ₀, 0)
  | t + 1 =>
    let state := arkNewNgdIter J r lam μ_mom η₁ η₂ S θ₀ t
    arkNewStep (batchSelect (S t)) J (J.toEuclideanLin state.1 - η₁ • r state.1) lam μ_mom η₂ state
@[simp] theorem arkNewNgdIter_zero {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam μ_mom η₁ η₂ : ℝ)
    (S : ℕ → RowBatch m k) (θ₀ : EuclideanSpace ℝ (Fin n)) :
    arkNewNgdIter J r lam μ_mom η₁ η₂ S θ₀ 0 = (θ₀, 0) := by rfl
@[simp] theorem arkNewNgdIter_succ {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam μ_mom η₁ η₂ : ℝ)
    (S : ℕ → RowBatch m k) (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    arkNewNgdIter J r lam μ_mom η₁ η₂ S θ₀ (t + 1) =
      let state := arkNewNgdIter J r lam μ_mom η₁ η₂ S θ₀ t
      arkNewStep (batchSelect (S t)) J (J.toEuclideanLin state.1 - η₁ • r state.1)
        lam μ_mom η₂ state := by rfl

/-- Multi-step trajectory equivalence of Theorem 6.1 / Appendix H: when
`η₁ ≠ 0`, rescaling the momentum coordinate of `arkNewNgdIter` by `-η₁⁻¹` recovers the SPRING
trajectory `springIter` with joined step size `η₁ * η₂` at every iteration `t : ℕ`. -/
theorem springIter_eq_arkNewIter_ngdSubproblem {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m)) (lam μ_mom : ℝ)
    {η₁ : ℝ} (hη₁ : η₁ ≠ 0) (η₂ : ℝ) (S : ℕ → RowBatch m k)
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    let out := arkNewNgdIter J r lam μ_mom η₁ η₂ S θ₀ t
    (out.1, (-η₁⁻¹) • out.2) = springIter J r lam μ_mom (η₁ * η₂) S θ₀ t := by
  induction t with
  | zero => simp
  | succ t ih =>
    rcases Prod.ext_iff.mp ih with ⟨h1, hsnd⟩
    have h2 : (arkNewNgdIter J r lam μ_mom η₁ η₂ S θ₀ t).2 =
        (-η₁) • (springIter J r lam μ_mom (η₁ * η₂) S θ₀ t).2 := by
      rw [← hsnd, smul_smul, neg_mul_neg, mul_inv_cancel₀ hη₁, one_smul]
    have hst : arkNewNgdIter J r lam μ_mom η₁ η₂ S θ₀ t =
        ((springIter J r lam μ_mom (η₁ * η₂) S θ₀ t).1,
          (-η₁) • (springIter J r lam μ_mom (η₁ * η₂) S θ₀ t).2) := Prod.ext h1 h2
    dsimp only; rw [arkNewNgdIter_succ, springIter_succ]; dsimp only; rw [hst]
    exact arkNewStep_ngdSubproblem_rescaled_eq_springStep J
      (r (springIter J r lam μ_mom (η₁ * η₂) S θ₀ t).1) lam μ_mom hη₁ η₂ (S t)
      (springIter J r lam μ_mom (η₁ * η₂) S θ₀ t).1
      (springIter J r lam μ_mom (η₁ * η₂) S θ₀ t).2

/-! ### 2. SPRING Markov Iterate Law, LLQ Acceleration Conjecture, and Unconditional Base Cases -/

/-- Joint parameter-and-momentum law `(θ_t, ϕ_t)` at step `t` of SPRING on a linear ansatz
`v(θ) = J θ` starting at `(θ₀, 0)` with batch distribution `ν`. -/
noncomputable def springLinearIterPMF {m n k : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (lam μ_mom η : ℝ) (ν : PMF (RowBatch m k))
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    PMF (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)) :=
  markovIterPMF (θ₀, 0)
    (fun _ state ↦ ν.map (fun S ↦
      springStep J (gradient L (J.toEuclideanLin state.1)) lam μ_mom η S state)) t
/-- Definitional expansion of `springLinearIterPMF`. -/
theorem springLinearIterPMF_def {m n k : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (lam μ_mom η : ℝ) (ν : PMF (RowBatch m k))
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    springLinearIterPMF L J lam μ_mom η ν θ₀ t =
      markovIterPMF (θ₀, 0)
        (fun _ state ↦ ν.map (fun S ↦
          springStep J (gradient L (J.toEuclideanLin state.1)) lam μ_mom η S state)) t := by rfl
/-- Finite support of `springLinearIterPMF`. -/
theorem support_finite_springLinearIterPMF {m n k : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (lam μ_mom η : ℝ) (ν : PMF (RowBatch m k))
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    (springLinearIterPMF L J lam μ_mom η ν θ₀ t).support.Finite :=
  support_finite_markovIterPMF (θ₀, 0) _
    (fun _ _ ↦ support_finite_map_of_support_finite ν (Set.toFinite _) _) t

/-- At zero momentum `μ_mom = 0`, the parameter marginal of `springLinearIterPMF` coincides with
`sngLinearIterPMF` at every step `t`. -/
theorem map_fst_springLinearIterPMF_zero_mom {m n k : ℕ} (L : EuclideanSpace ℝ (Fin m) → ℝ)
    (J : Matrix (Fin m) (Fin n) ℝ) (lam η : ℝ) (ν : PMF (RowBatch m k))
    (θ₀ : EuclideanSpace ℝ (Fin n)) (t : ℕ) :
    (springLinearIterPMF L J lam 0 η ν θ₀ t).map Prod.fst =
      sngLinearIterPMF L J lam η ν θ₀ t := by
  induction t with
  | zero =>
    rw [springLinearIterPMF_def, sngLinearIterPMF_def, markovIterPMF_zero, markovIterPMF_zero,
      PMF.pure_map]
  | succ t ih =>
    rw [springLinearIterPMF_def, sngLinearIterPMF_def, markovIterPMF_succ, markovIterPMF_succ,
      ← springLinearIterPMF_def, ← sngLinearIterPMF_def, PMF.map_bind, ← ih, PMF.bind_map]
    refine congrArg (PMF.bind (springLinearIterPMF L J lam 0 η ν θ₀ t)) (funext fun state ↦ ?_)
    rw [PMF.map_comp]
    exact congrArg (fun f ↦ ν.map f) (funext fun S ↦
      springStep_zero_mom_fst J (gradient L (J.toEuclideanLin state.1)) lam η S state.1 state.2)

/-- Every single-step SPRING update preserves `range(Jᵀ) × range(Jᵀ)`. -/
theorem springStep_mem_range_transpose {m n k : ℕ} (J : Matrix (Fin m) (Fin n) ℝ)
    (r : EuclideanSpace ℝ (Fin m)) (lam μ_mom η : ℝ) (S : RowBatch m k)
    {state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)}
    (hθ : state.1 ∈ LinearMap.range Jᵀ.toEuclideanLin)
    (hϕ : state.2 ∈ LinearMap.range Jᵀ.toEuclideanLin) :
    (springStep J r lam μ_mom η S state).1 ∈ LinearMap.range Jᵀ.toEuclideanLin ∧
      (springStep J r lam μ_mom η S state).2 ∈ LinearMap.range Jᵀ.toEuclideanLin := by
  have hpinv_mem : (regPinv (subMat S J) lam).toEuclideanLin
      (subVec S r - μ_mom • (subMat S J).toEuclideanLin state.2) ∈
      LinearMap.range Jᵀ.toEuclideanLin := by
    refine ⟨((batchSelect S)ᵀ * (subMat S J * (subMat S J)ᵀ + lam • 1).pinv).toEuclideanLin
      (subVec S r - μ_mom • (subMat S J).toEuclideanLin state.2), ?_⟩
    rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same]
    congr 1; simp only [regPinv_def, subMat_def, Matrix.transpose_mul, Matrix.mul_assoc]
  have hsnd : (springStep J r lam μ_mom η S state).2 ∈ LinearMap.range Jᵀ.toEuclideanLin := by
    rw [springStep_snd]; exact Submodule.add_mem _ (Submodule.smul_mem _ μ_mom hϕ) hpinv_mem
  refine ⟨?_, hsnd⟩
  rw [springStep_fst, ← springStep_snd]; exact Submodule.sub_mem _ hθ (Submodule.smul_mem _ η hsnd)

/-- Range containment for `springLinearIterPMF`: if `θ₀ ∈ range(Jᵀ)`, then every `(θ_t, ϕ_t)` in
the support of `springLinearIterPMF` lies in `range(Jᵀ) × range(Jᵀ)`. -/
theorem mem_range_transpose_of_mem_support_springLinearIterPMF {m n k : ℕ}
    (L : EuclideanSpace ℝ (Fin m) → ℝ) (J : Matrix (Fin m) (Fin n) ℝ) (lam μ_mom η : ℝ)
    (ν : PMF (RowBatch m k)) {θ₀ : EuclideanSpace ℝ (Fin n)}
    (hθ₀ : θ₀ ∈ LinearMap.range Jᵀ.toEuclideanLin) :
    ∀ (t : ℕ) {state : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n)},
      state ∈ (springLinearIterPMF L J lam μ_mom η ν θ₀ t).support →
        state.1 ∈ LinearMap.range Jᵀ.toEuclideanLin ∧
          state.2 ∈ LinearMap.range Jᵀ.toEuclideanLin
  | 0, state, hstate => by
    rw [springLinearIterPMF_def, markovIterPMF_zero, PMF.support_pure,
      Set.mem_singleton_iff] at hstate
    rw [hstate]; exact ⟨hθ₀, Submodule.zero_mem _⟩
  | t + 1, state, hstate => by
    rw [springLinearIterPMF_def, markovIterPMF_succ, PMF.mem_support_bind_iff] at hstate
    rcases hstate with ⟨prev, hprev, hstep⟩
    rw [PMF.mem_support_map_iff] at hstep
    rcases hstep with ⟨S, _, rfl⟩
    rcases mem_range_transpose_of_mem_support_springLinearIterPMF L J lam μ_mom η ν hθ₀ t hprev
      with ⟨hθ, hϕ⟩
    exact springStep_mem_range_transpose J _ lam μ_mom η S hθ hϕ

/-- Open conjecture (`arXiv:2508.21022v3`, Conjecture 6.2) in the
unregularized regime `λ = 0` (`fig:spring`): SVS-SPRING with suitable step size `η` and
momentum `μ_mom` achieves accelerated linear convergence with rate factor
`1 - c₀ * κ(H)⁻¹ * min 1 (√(α / β) / γ)` on consistent linear least-quadratics initialized in
`range(Jᵀ)`. As proved in `not_conj_spring_unguarded_lam_pos`, the literal `λ ≥ 0` expression
`1 - c₀ * κ(H)⁻¹ * √(α / β) / γ` breaks down when `λ > 0`. -/
def SVSSpringLLQConjecture : Prop :=
  ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 2 ∧
    ∀ {m n k : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (J : Matrix (Fin m) (Fin n) ℝ)
      (b : EuclideanSpace ℝ (Fin m)),
      H.PosDef → IsConsistentLLQ H J b → 1 ≤ k → J ≠ 0 →
      ∀ (hpart : 0 < svsPartition J k 0),
      let ν := svsPMF J k 0 le_rfl hpart
      let α := sketchRate ν J 0
      let β := accelBeta ν J 0
      let γ := secondMomentGamma ν J 0
      ∃ (η μ_mom C : ℝ), 0 < C ∧
        ∀ (θ₀ : EuclideanSpace ℝ (Fin n)), θ₀ ∈ LinearMap.range Jᵀ.toEuclideanLin →
          ∀ t : ℕ,
            ∫ state, ‖state.1 - llqOptParam H J b‖ ^ 2
              ∂(springLinearIterPMF (llqLoss H b) J 0 μ_mom η ν θ₀ t).toMeasure ≤
              C * (1 - c₀ * (H.l2CondNumber)⁻¹ * min 1 (Real.sqrt (α / β) / γ)) ^ t *
                ‖θ₀ - llqOptParam H J b‖ ^ 2
/-- Definitional expansion of `SVSSpringLLQConjecture`. -/
theorem svsSpringLLQConjecture_def :
    SVSSpringLLQConjecture =
      (∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 2 ∧
        ∀ {m n k : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (J : Matrix (Fin m) (Fin n) ℝ)
          (b : EuclideanSpace ℝ (Fin m)),
          H.PosDef → IsConsistentLLQ H J b → 1 ≤ k → J ≠ 0 →
          ∀ (hpart : 0 < svsPartition J k 0),
          let ν := svsPMF J k 0 le_rfl hpart
          let α := sketchRate ν J 0
          let β := accelBeta ν J 0
          let γ := secondMomentGamma ν J 0
          ∃ (η μ_mom C : ℝ), 0 < C ∧
            ∀ (θ₀ : EuclideanSpace ℝ (Fin n)), θ₀ ∈ LinearMap.range Jᵀ.toEuclideanLin →
              ∀ t : ℕ,
                ∫ state, ‖state.1 - llqOptParam H J b‖ ^ 2
                  ∂(springLinearIterPMF (llqLoss H b) J 0 μ_mom η ν θ₀ t).toMeasure ≤
                  C * (1 - c₀ * (H.l2CondNumber)⁻¹ * min 1 (Real.sqrt (α / β) / γ)) ^ t *
                    ‖θ₀ - llqOptParam H J b‖ ^ 2) := by rfl
@[simp] theorem svsSpringLLQConjecture_iff :
    SVSSpringLLQConjecture ↔
      ∃ c₀ : ℝ, 0 < c₀ ∧ c₀ ≤ 1 / 2 ∧
        ∀ {m n k : ℕ} (H : Matrix (Fin m) (Fin m) ℝ) (J : Matrix (Fin m) (Fin n) ℝ)
          (b : EuclideanSpace ℝ (Fin m)),
          H.PosDef → IsConsistentLLQ H J b → 1 ≤ k → J ≠ 0 →
          ∀ (hpart : 0 < svsPartition J k 0),
          let ν := svsPMF J k 0 le_rfl hpart
          let α := sketchRate ν J 0
          let β := accelBeta ν J 0
          let γ := secondMomentGamma ν J 0
          ∃ (η μ_mom C : ℝ), 0 < C ∧
            ∀ (θ₀ : EuclideanSpace ℝ (Fin n)), θ₀ ∈ LinearMap.range Jᵀ.toEuclideanLin →
              ∀ t : ℕ,
                ∫ state, ‖state.1 - llqOptParam H J b‖ ^ 2
                  ∂(springLinearIterPMF (llqLoss H b) J 0 μ_mom η ν θ₀ t).toMeasure ≤
                  C * (1 - c₀ * (H.l2CondNumber)⁻¹ * min 1 (Real.sqrt (α / β) / γ)) ^ t *
                    ‖θ₀ - llqOptParam H J b‖ ^ 2 := Iff.rfl

private lemma pinv_mul_self_toEuclideanLin_eq_of_mem_range_transpose {m n : ℕ}
    (J : Matrix (Fin m) (Fin n) ℝ) {w : EuclideanSpace ℝ (Fin n)}
    (hw : w ∈ LinearMap.range Jᵀ.toEuclideanLin) :
    (J.pinv * J).toEuclideanLin w = w := by
  rcases hw with ⟨z, rfl⟩
  have hsymm : (J.pinv * J)ᵀ = J.pinv * J := by
    simpa only [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.isHermitian_pinv_mul J
  have hmat : J.pinv * J * Jᵀ = Jᵀ := by
    calc J.pinv * J * Jᵀ = (J.pinv * J)ᵀ * Jᵀ := by rw [hsymm]
      _ = (J * J.pinv * J)ᵀ := by rw [← Matrix.transpose_mul, Matrix.mul_assoc]
      _ = Jᵀ := by rw [Matrix.mul_pinv_mul_self]
  rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, hmat]

private lemma sngStep_isotropic_fullBatch_eq_llqOptParam {m n : ℕ} {c : ℝ} (hc : 0 < c)
    (J : Matrix (Fin m) (Fin n) ℝ) {b : EuclideanSpace ℝ (Fin m)}
    (hcons : IsConsistentLLQ (c • (1 : Matrix (Fin m) (Fin m) ℝ)) J b)
    {θ : EuclideanSpace ℝ (Fin n)} (hθ : θ ∈ LinearMap.range Jᵀ.toEuclideanLin) :
    sngStep J (gradient (llqLoss (c • (1 : Matrix (Fin m) (Fin m) ℝ)) b) (J.toEuclideanLin θ))
      0 c⁻¹ (fullRowBatch m) θ =
      llqOptParam (c • (1 : Matrix (Fin m) (Fin m) ℝ)) J b := by
  let H : Matrix (Fin m) (Fin m) ℝ := c • 1
  have hH : H.PosDef := Matrix.PosDef.one.smul hc
  let θ_star := llqOptParam H J b
  have hgrad : gradient (llqLoss H b) (J.toEuclideanLin θ) = c • J.toEuclideanLin (θ - θ_star) := by
    rw [gradient_llqLoss hH.isHermitian, ← mulVec_llqOptParam_eq_of_isConsistentLLQ hH hcons]
    dsimp only [θ_star]
    simp only [H, map_smul, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      map_sub, smul_sub]
  change sngStep J (gradient (llqLoss H b) (J.toEuclideanLin θ)) 0 c⁻¹ (fullRowBatch m) θ = θ_star
  rw [sngStep_def, subMat_fullRowBatch, subVec_fullRowBatch, regPinv_zero, hgrad, map_smul,
    smul_smul, inv_mul_cancel₀ hc.ne', one_smul, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul_same, pinv_mul_self_toEuclideanLin_eq_of_mem_range_transpose J
      (Submodule.sub_mem _ hθ (llqOptParam_mem_range hH.isHermitian J b)), sub_sub_cancel]

private lemma sngLinearIterPMF_isotropic_fullBatch_eq_pure {m n : ℕ} {c : ℝ} (hc : 0 < c)
    (J : Matrix (Fin m) (Fin n) ℝ) {b : EuclideanSpace ℝ (Fin m)}
    (hcons : IsConsistentLLQ (c • (1 : Matrix (Fin m) (Fin m) ℝ)) J b)
    {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ LinearMap.range Jᵀ.toEuclideanLin) :
    ∀ {t : ℕ}, 1 ≤ t →
      sngLinearIterPMF (llqLoss (c • (1 : Matrix (Fin m) (Fin m) ℝ)) b) J 0 c⁻¹
        (PMF.pure (fullRowBatch m)) θ₀ t =
        PMF.pure (llqOptParam (c • (1 : Matrix (Fin m) (Fin m) ℝ)) J b)
  | 0, ht => absurd ht (by omega)
  | 1, _ => by
    rw [sngLinearIterPMF_def, markovIterPMF_succ, markovIterPMF_zero, PMF.pure_bind,
      PMF.pure_map, sngStep_isotropic_fullBatch_eq_llqOptParam hc J hcons hθ₀]
  | t + 2, _ => by
    have ih := sngLinearIterPMF_isotropic_fullBatch_eq_pure hc J hcons hθ₀ (t := t + 1) (by omega)
    rw [sngLinearIterPMF_def, markovIterPMF_succ, ← sngLinearIterPMF_def, ih, PMF.pure_bind,
      PMF.pure_map, sngStep_isotropic_fullBatch_eq_llqOptParam hc J hcons
        (llqOptParam_mem_range (Matrix.PosDef.one.smul hc).isHermitian J b)]

/-- Every probability mass function on `RowBatch m m` equals `PMF.pure (fullRowBatch m)`. -/
theorem pmf_rowBatch_self_eq_pure {m : ℕ} (ν : PMF (RowBatch m m)) :
    ν = PMF.pure (fullRowBatch m) := by
  ext S; obtain rfl : S = fullRowBatch m := Subsingleton.elim S (fullRowBatch m)
  have htsum : ∑' x : RowBatch m m, ν x = 1 := ν.tsum_coe
  rw [tsum_eq_single (fullRowBatch m)
    (fun x hx ↦ absurd (Subsingleton.elim x (fullRowBatch m)) hx)] at htsum
  rwa [PMF.pure_apply_self]

/-- Unconditional one-step exact convergence of SPRING for consistent isotropic linear
least-quadratics (`H = c • 1`, `0 < c`) at full batch (`k = m`), zero regularization (`lam = 0`),
zero momentum (`μ_mom = 0`), and step size `η = c⁻¹` from any `θ₀ ∈ range(Jᵀ)`. -/
theorem expected_norm_sq_springLinearIterPMF_isotropic_fullBatch_eq_zero {m n : ℕ} {c : ℝ}
    (hc : 0 < c) (J : Matrix (Fin m) (Fin n) ℝ) {b : EuclideanSpace ℝ (Fin m)}
    (hcons : IsConsistentLLQ (c • (1 : Matrix (Fin m) (Fin m) ℝ)) J b)
    {θ₀ : EuclideanSpace ℝ (Fin n)} (hθ₀ : θ₀ ∈ LinearMap.range Jᵀ.toEuclideanLin)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ state, ‖state.1 - llqOptParam (c • (1 : Matrix (Fin m) (Fin m) ℝ)) J b‖ ^ 2
      ∂(springLinearIterPMF (llqLoss (c • (1 : Matrix (Fin m) (Fin m) ℝ)) b) J 0 0 c⁻¹
        (PMF.pure (fullRowBatch m)) θ₀ t).toMeasure = 0 := by
  let H : Matrix (Fin m) (Fin m) ℝ := c • 1
  let θ_star := llqOptParam H J b
  rw [← integral_map_toMeasure_of_support_finite
      (springLinearIterPMF (llqLoss H b) J 0 0 c⁻¹ (PMF.pure (fullRowBatch m)) θ₀ t)
      (support_finite_springLinearIterPMF (llqLoss H b) J 0 0 c⁻¹
        (PMF.pure (fullRowBatch m)) θ₀ t) Prod.fst (fun θ ↦ ‖θ - θ_star‖ ^ 2),
    map_fst_springLinearIterPMF_zero_mom,
    sngLinearIterPMF_isotropic_fullBatch_eq_pure hc J hcons hθ₀ ht, integral_pure_toMeasure]
  simp [θ_star, H]

private lemma toEuclideanLin_eigenvectorBasis_local {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) (i : Fin n) :
    P.toEuclideanLin (hP.eigenvectorBasis i) = hP.eigenvalues i • hP.eigenvectorBasis i :=
  WithLp.ofLp_injective 2 (hP.mulVec_eigenvectorBasis i)

private lemma inner_toEuclideanLin_self_local {n : ℕ}
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.IsHermitian) (x y : EuclideanSpace ℝ (Fin n)) :
    ⟪P.toEuclideanLin x, y⟫_ℝ = ⟪x, P.toEuclideanLin y⟫_ℝ := by
  have hPT : Pᵀ = P := by simpa [Matrix.IsHermitian] using hP
  rw [← hPT, inner_toEuclideanLin_transpose_left, hPT]

private lemma norm_sq_and_inner_eigenbasis_local {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.IsHermitian) (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, ⟪hM.eigenvectorBasis i, x⟫_ℝ ^ 2 ∧
      ⟪x, M.toEuclideanLin x⟫_ℝ =
        ∑ i : Fin n, hM.eigenvalues i * ⟪hM.eigenvectorBasis i, x⟫_ℝ ^ 2 := by
  let b := hM.eigenvectorBasis
  refine ⟨?_, ?_⟩
  · rw [← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner x x]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_comm x (b i), sq]
  · rw [← b.sum_inner_mul_inner x (M.toEuclideanLin x)]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← inner_toEuclideanLin_self_local hM (b i) x,
      toEuclideanLin_eigenvectorBasis_local hM i, inner_smul_left,
      starRingEnd_apply, star_trivial, real_inner_comm x (b i)]; ring

private lemma inner_le_l2_opNorm_mul_norm_sq_of_posSemidef {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) (x : EuclideanSpace ℝ (Fin n)) :
    ⟪x, M.toEuclideanLin x⟫_ℝ ≤ ‖M‖ * ‖x‖ ^ 2 := by
  rcases norm_sq_and_inner_eigenbasis_local hM.isHermitian x with ⟨hnorm_sq, hquad⟩
  rw [hquad, hnorm_sq, Finset.mul_sum,
    Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hM.isHermitian]
  refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  simpa [Real.norm_of_nonneg (hM.eigenvalues_nonneg i)] using
    norm_le_pi_norm hM.isHermitian.eigenvalues i

private lemma l2_opNorm_le_of_inner_le_of_posSemidef {n : ℕ}
    {M : Matrix (Fin n) (Fin n) ℝ} (hM : M.PosSemidef) {c : ℝ} (hc : 0 ≤ c)
    (hle : ∀ x : EuclideanSpace ℝ (Fin n), ⟪x, M.toEuclideanLin x⟫_ℝ ≤ c * ‖x‖ ^ 2) :
    ‖M‖ ≤ c := by
  rw [Matrix.IsHermitian.l2_opNorm_eq_norm_eigenvalues hM.isHermitian, pi_norm_le_iff_of_nonneg hc]
  intro i; rw [Real.norm_of_nonneg (hM.eigenvalues_nonneg i)]
  have hbound := hle (hM.isHermitian.eigenvectorBasis i)
  rwa [toEuclideanLin_eigenvectorBasis_local hM.isHermitian i, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hM.isHermitian.eigenvectorBasis.orthonormal.1 i,
    one_pow, mul_one, mul_one] at hbound

private lemma pinv_smul_one_fin_two {c : ℝ} (hc : c ≠ 0) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).pinv = c⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  symm
  refine Matrix.IsMoorePenroseInverse.eq_pinv ⟨by simp [smul_smul, hc], by simp [smul_smul, hc],
    ?_, ?_⟩ <;> { rw [show _ * _ =
      (1 : Matrix (Fin 2) (Fin 2) ℝ) by simp [smul_smul, hc]]; exact Matrix.isHermitian_one }

private lemma posSemidefRpow_half_smul_one_fin_two {c : ℝ} (hc : 0 ≤ c) :
    Matrix.posSemidefRpow (1 / 2) (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
      Real.sqrt c • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  let A : Matrix (Fin 2) (Fin 2) ℝ := c • 1
  let B : Matrix (Fin 2) (Fin 2) ℝ := Real.sqrt c • 1
  have hA : A.PosSemidef := Matrix.PosSemidef.one.smul hc
  have hRR : Matrix.posSemidefRpow (1 / 2) A * Matrix.posSemidefRpow (1 / 2) A = A := by
    rw [Matrix.posSemidefRpow_mul_posSemidefRpow hA, add_halves,
      Matrix.posSemidefRpow_one hA.isHermitian]
  have hBB : B * B = A := by
    dsimp only [A, B]
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul, Real.mul_self_sqrt hc]
  exact (CFC.mul_self_eq_mul_self_iff _ B
    (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidefRpow_posSemidef hA (1 / 2)))
    (Matrix.nonneg_iff_posSemidef.mpr (Matrix.PosSemidef.one.smul (Real.sqrt_nonneg c)))).mp
    (hRR.trans hBB.symm)

private lemma l2_opNorm_smul_one_fin_two {c : ℝ} (hc : 0 ≤ c) :
    ‖c • (1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = c := by
  rw [norm_smul, norm_one, mul_one, Real.norm_of_nonneg hc]

private lemma minPosSingularValue_smul_one_fin_two {c : ℝ} (hc : 0 < c) :
    (c • (1 : Matrix (Fin 2) (Fin 2) ℝ)).minPosSingularValue = c := by
  let P : Matrix (Fin 2) (Fin 2) ℝ := c • 1
  have hP_ne : P ≠ 0 := fun h0 ↦ by
    have h00 := congrFun (congrFun h0 0) 0; simp [P] at h00; linarith
  rcases (Matrix.isLeast_minPosSingularValue hP_ne).1 with ⟨⟨i, hval⟩, _⟩
  rw [← hval]
  let idx : Fin (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2))) :=
    ⟨i, lt_of_lt_of_le (P.toEuclideanLin.singularValues_pos_iff_lt_finrank_range.mp
      (by rwa [hval])) P.toEuclideanLin.finrank_range_le⟩
  have hnorm := P.toEuclideanLin.norm_apply_rightSingularBasis idx
  rw [show P.toEuclideanLin (P.toEuclideanLin.rightSingularBasis idx) =
      c • P.toEuclideanLin.rightSingularBasis idx by simp [P], norm_smul,
    P.toEuclideanLin.rightSingularBasis.orthonormal.1 idx, mul_one,
    Real.norm_of_nonneg hc.le] at hnorm
  exact hnorm.symm

private lemma inner_diagonal_fin_two (d : Fin 2 → ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, (Matrix.diagonal d).toEuclideanLin x⟫_ℝ = d 0 * x.ofLp 0 ^ 2 + d 1 * x.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct, Fin.sum_univ_two]
  change (Matrix.diagonal d *ᵥ x.ofLp) 0 * x.ofLp 0 +
      (Matrix.diagonal d *ᵥ x.ofLp) 1 * x.ofLp 1 = d 0 * x.ofLp 0 ^ 2 + d 1 * x.ofLp 1 ^ 2
  rw [Matrix.mulVec_diagonal, Matrix.mulVec_diagonal]; ring

private lemma l2CondNumber_diag_one_two :
    (Matrix.diagonal ![1, (2 : ℝ)]).l2CondNumber = 2 := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let Hinv : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, (1 / 2 : ℝ)]
  have hH_pd : H.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hHinv_pd : Hinv.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hnormH : ‖H‖ = 2 := by
    refine le_antisymm
      (l2_opNorm_le_of_inner_le_of_posSemidef hH_pd.posSemidef (by norm_num) fun x ↦ ?_) ?_
    · rw [inner_diagonal_fin_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x.ofLp 0)]
    · have h1 := inner_le_l2_opNorm_mul_norm_sq_of_posSemidef hH_pd.posSemidef
        (EuclideanSpace.single 1 (1 : ℝ))
      rw [inner_diagonal_fin_two, show ‖(EuclideanSpace.single 1 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2))‖ = 1 by simp, one_pow, mul_one] at h1; simpa using h1
  have hnormHinv : ‖H⁻¹‖ = 1 := by
    rw [Matrix.inv_eq_right_inv (show H * Hinv = 1 by
      ext i j; fin_cases i <;> fin_cases j <;> simp [H, Hinv])]
    refine le_antisymm
      (l2_opNorm_le_of_inner_le_of_posSemidef hHinv_pd.posSemidef (by norm_num) fun x ↦ ?_) ?_
    · rw [inner_diagonal_fin_two, EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Real.norm_eq_abs, sq_abs]
      nlinarith [sq_nonneg (x.ofLp 1)]
    · have h0 := inner_le_l2_opNorm_mul_norm_sq_of_posSemidef hHinv_pd.posSemidef
        (EuclideanSpace.single 0 (1 : ℝ))
      rw [inner_diagonal_fin_two, show ‖(EuclideanSpace.single 0 (1 : ℝ) :
        EuclideanSpace ℝ (Fin 2))‖ = 1 by simp, one_pow, mul_one] at h0; simpa using h0
  rw [Matrix.l2CondNumber_def, hnormH, hnormHinv, mul_one]

private lemma svs_fin_two_constants {lam : ℝ} (hlam : 0 < lam)
    (hpart : 0 < svsPartition (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 lam) :
    let ν := svsPMF (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 lam hlam.le hpart
    sketchRate ν (1 : Matrix (Fin 2) (Fin 2) ℝ) lam = (1 + lam)⁻¹ ∧
      accelBeta ν (1 : Matrix (Fin 2) (Fin 2) ℝ) lam = 1 ∧
      secondMomentGamma ν (1 : Matrix (Fin 2) (Fin 2) ℝ) lam = (1 + lam)⁻¹ := by
  dsimp only
  have hν := pmf_rowBatch_self_eq_pure (svsPMF (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 lam hlam.le hpart)
  have h1lam : (1 + lam : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < 1 + lam).ne'
  have hregPinv : regPinv (subMat (fullRowBatch 2) (1 : Matrix (Fin 2) (Fin 2) ℝ)) lam =
      (1 + lam)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [subMat_fullRowBatch, regPinv_def]
    simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul]
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) + lam • 1 = (1 + lam) • 1 by rw [add_smul, one_smul],
      pinv_smul_one_fin_two h1lam]
  have hexp : expectedProj (svsPMF (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 lam hlam.le hpart)
      (1 : Matrix (Fin 2) (Fin 2) ℝ) lam =
      (1 + lam)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [expectedProj_def, hν, integral_pure_toMeasure, regProj_def, hregPinv, subMat_fullRowBatch]
    simp
  refine ⟨?_, ?_, ?_⟩
  · rw [sketchRate_def, hexp]
    exact minPosSingularValue_smul_one_fin_two (inv_pos.mpr (by linarith))
  · rw [accelBeta_def, hexp, hν, integral_pure_toMeasure, hregPinv, subMat_fullRowBatch,
      pinv_smul_one_fin_two (inv_ne_zero h1lam), inv_inv,
      posSemidefRpow_half_smul_one_fin_two (by linarith)]
    rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ)ᵀ *
        ((1 + lam)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
        ((1 + lam) • 1) * ((1 + lam)⁻¹ • 1) * 1 =
        (1 + lam)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) by simp [smul_smul, h1lam]]
    simp only [Matrix.mul_smul, Matrix.mul_one, smul_smul]
    rw [mul_left_comm, Real.mul_self_sqrt (by linarith), inv_mul_cancel₀ h1lam, one_smul]
    exact norm_one
  · rw [secondMomentGamma_def, secondMomentMat_def, sngPrecond_def, hexp, hν,
      integral_pure_toMeasure, hregPinv, batchSelect_fullRowBatch]
    simp only [Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, Matrix.pinv_one]
    rw [show Matrix.posSemidefRpow (1 / 2) (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 by
      rw [← one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ),
        posSemidefRpow_half_smul_one_fin_two zero_le_one, Real.sqrt_one, one_smul],
      Matrix.one_mul, Matrix.mul_one, pinv_smul_one_fin_two (inv_ne_zero h1lam), inv_inv,
      show ((1 + lam)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ))ᵀ *
        ((1 + lam) • 1) * ((1 + lam)⁻¹ • 1) =
        (1 + lam)⁻¹ • (1 : Matrix (Fin 2) (Fin 2) ℝ) by simp [smul_smul, h1lam]]
    exact l2_opNorm_smul_one_fin_two (inv_nonneg.mpr (by linarith))

private lemma spring_fin_two_step_one_ge {lam : ℝ} (hlam : 0 < lam)
    (hpart : 0 < svsPartition (1 : Matrix (Fin 2) (Fin 2) ℝ) 2 lam) (η μ_mom : ℝ) :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let J : Matrix (Fin 2) (Fin 2) ℝ := 1
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    (1 / 5 : ℝ) ≤
      ∫ state, ‖state.1 - llqOptParam H J 0‖ ^ 2
        ∂(springLinearIterPMF (llqLoss H 0) J lam μ_mom η
          (svsPMF J 2 lam hlam.le hpart) θ₀ 1).toMeasure := by
  intro H J θ₀
  have h1lam : (1 + lam : ℝ) ≠ 0 := (by linarith : (0 : ℝ) < 1 + lam).ne'
  have hH_herm : H.IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have hiter : springLinearIterPMF (llqLoss H 0) J lam μ_mom η
      (svsPMF J 2 lam hlam.le hpart) θ₀ 1 =
      PMF.pure (springStep J (gradient (llqLoss H 0) (J.toEuclideanLin θ₀)) lam μ_mom η
        (fullRowBatch 2) (θ₀, 0)) := by
    rw [springLinearIterPMF_def, markovIterPMF_succ, markovIterPMF_zero, PMF.pure_bind,
      pmf_rowBatch_self_eq_pure (svsPMF J 2 lam hlam.le hpart), PMF.pure_map]
  rw [hiter, integral_pure_toMeasure, show llqOptParam H J 0 = 0 by simp [llqOptParam_def],
    sub_zero, springStep_fst]
  simp only [smul_zero, map_zero, sub_zero, zero_add, subMat_fullRowBatch, subVec_fullRowBatch]
  rw [gradient_llqLoss hH_herm, sub_zero, regPinv_def]
  simp only [J, Matrix.transpose_one, Matrix.mul_one, Matrix.one_mul, Matrix.toLpLin_one,
    LinearMap.id_apply]
  rw [show (1 : Matrix (Fin 2) (Fin 2) ℝ) + lam • 1 = (1 + lam) • 1 by rw [add_smul, one_smul],
    pinv_smul_one_fin_two h1lam, map_smul, Matrix.toLpLin_one, LinearMap.smul_apply,
    LinearMap.id_apply, smul_smul]
  let s : ℝ := η * (1 + lam)⁻¹
  have hnorm : ‖θ₀ - s • H.toEuclideanLin θ₀‖ ^ 2 = (1 - s) ^ 2 + (1 - 2 * s) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    have h0 : (θ₀ - s • H.toEuclideanLin θ₀).ofLp 0 = 1 - s := by
      change θ₀.ofLp 0 - s * (H *ᵥ θ₀.ofLp) 0 = 1 - s; simp [θ₀, H, Matrix.mulVec_diagonal]
    have h1 : (θ₀ - s • H.toEuclideanLin θ₀).ofLp 1 = 1 - 2 * s := by
      change θ₀.ofLp 1 - s * (H *ᵥ θ₀.ofLp) 1 = 1 - 2 * s
      simp [θ₀, H, Matrix.mulVec_diagonal]; ring
    rw [h0, h1, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
  change (1 / 5 : ℝ) ≤ ‖θ₀ - s • H.toEuclideanLin θ₀‖ ^ 2
  rw [hnorm]; nlinarith [sq_nonneg (s - 3 / 5)]

/-- Explicit counterexample showing that the unguarded rate formula
`1 - c₀ * κ(H)⁻¹ * √(α / β) / γ` in Conjecture 6.2 (`\label{conj:spring}`, `main.tex:504-511`)
breaks down when `λ > 0`: on the consistent two-dimensional LLQ instance `H = diagonal ![1, 2]`,
`J = 1`, `k = 2`, `b = 0` from `θ₀ = (1, 1)`, at `λ = 4` the paper's literal `c₀ = 1` contraction
base is negative (`1 - √5 / 2 < 0`), and for every `c₀ > 0` taking `λ = (2 / c₀) ^ 2` yields a
negative contraction base (and `max 0 (...) = 0`) while `E[‖θ₁ - θ*‖²] ≥ 1 / 5` for every
`(η, μ_mom)`, refuting both the unguarded `λ ≥ 0` formula and its `max 0 (...)` variant. -/
theorem not_conj_spring_unguarded_lam_pos :
    let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let J : Matrix (Fin 2) (Fin 2) ℝ := 1
    let b : EuclideanSpace ℝ (Fin 2) := 0
    let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    H.PosDef ∧ IsConsistentLLQ H J b ∧ J ≠ 0 ∧ θ₀ ∈ LinearMap.range Jᵀ.toEuclideanLin ∧
      (∀ (lam : ℝ) (hlam : 0 < lam) (hpart : 0 < svsPartition J 2 lam) (η μ_mom : ℝ),
        (1 / 5 : ℝ) ≤
          ∫ state, ‖state.1 - llqOptParam H J b‖ ^ 2
            ∂(springLinearIterPMF (llqLoss H b) J lam μ_mom η
              (svsPMF J 2 lam hlam.le hpart) θ₀ 1).toMeasure) ∧
      (∃ (hpart4 : 0 < svsPartition J 2 4),
        let ν₄ := svsPMF J 2 4 (by norm_num) hpart4
        1 - (H.l2CondNumber)⁻¹ * Real.sqrt (sketchRate ν₄ J 4 / accelBeta ν₄ J 4) /
          secondMomentGamma ν₄ J 4 < 0) ∧
      (∀ c₀ > (0 : ℝ), ∃ (lam : ℝ) (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J 2 lam),
        let ν := svsPMF J 2 lam hlam hpart
        1 - c₀ * (H.l2CondNumber)⁻¹ * Real.sqrt (sketchRate ν J lam / accelBeta ν J lam) /
          secondMomentGamma ν J lam < 0 ∧
        max 0 (1 - c₀ * (H.l2CondNumber)⁻¹ *
          Real.sqrt (sketchRate ν J lam / accelBeta ν J lam) /
          secondMomentGamma ν J lam) = 0) ∧
      (¬ ∃ c₀ > (0 : ℝ), ∀ {m n k : ℕ} (H' : Matrix (Fin m) (Fin m) ℝ)
          (J' : Matrix (Fin m) (Fin n) ℝ) (b' : EuclideanSpace ℝ (Fin m)) (lam : ℝ),
          H'.PosDef → IsConsistentLLQ H' J' b' → 1 ≤ k → J' ≠ 0 →
          ∀ (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J' k lam),
          let ν := svsPMF J' k lam hlam hpart
          ∃ (η μ_mom C : ℝ), 0 < C ∧
            ∀ (θ₀' : EuclideanSpace ℝ (Fin n)), θ₀' ∈ LinearMap.range J'ᵀ.toEuclideanLin →
              ∀ t : ℕ,
                ∫ state, ‖state.1 - llqOptParam H' J' b'‖ ^ 2
                  ∂(springLinearIterPMF (llqLoss H' b') J' lam μ_mom η ν θ₀' t).toMeasure ≤
                  C * (1 - c₀ * (H'.l2CondNumber)⁻¹ *
                    Real.sqrt (sketchRate ν J' lam / accelBeta ν J' lam) /
                    secondMomentGamma ν J' lam) ^ t *
                    ‖θ₀' - llqOptParam H' J' b'‖ ^ 2) ∧
      (¬ ∃ c₀ > (0 : ℝ), ∀ {m n k : ℕ} (H' : Matrix (Fin m) (Fin m) ℝ)
          (J' : Matrix (Fin m) (Fin n) ℝ) (b' : EuclideanSpace ℝ (Fin m)) (lam : ℝ),
          H'.PosDef → IsConsistentLLQ H' J' b' → 1 ≤ k → J' ≠ 0 →
          ∀ (hlam : 0 ≤ lam) (hpart : 0 < svsPartition J' k lam),
          let ν := svsPMF J' k lam hlam hpart
          ∃ (η μ_mom C : ℝ), 0 < C ∧
            ∀ (θ₀' : EuclideanSpace ℝ (Fin n)), θ₀' ∈ LinearMap.range J'ᵀ.toEuclideanLin →
              ∀ t : ℕ,
                ∫ state, ‖state.1 - llqOptParam H' J' b'‖ ^ 2
                  ∂(springLinearIterPMF (llqLoss H' b') J' lam μ_mom η ν θ₀' t).toMeasure ≤
                  C * (max 0 (1 - c₀ * (H'.l2CondNumber)⁻¹ *
                    Real.sqrt (sketchRate ν J' lam / accelBeta ν J' lam) /
                    secondMomentGamma ν J' lam)) ^ t *
                    ‖θ₀' - llqOptParam H' J' b'‖ ^ 2) := by
  let H : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
  let J : Matrix (Fin 2) (Fin 2) ℝ := 1
  let b : EuclideanSpace ℝ (Fin 2) := 0
  let θ₀ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
  have hH_pd : H.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hcons : IsConsistentLLQ H J b := isConsistentLLQ_iff.mpr ⟨0, by simp [b]⟩
  have hJ_ne : J ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h0; norm_num [J] at h00
  have hθ₀_mem : θ₀ ∈ LinearMap.range Jᵀ.toEuclideanLin := ⟨θ₀, by simp [J]⟩
  have hbase_neg : ∀ c₀ > (0 : ℝ), ∀ (lam : ℝ) (hlam : 0 < lam)
      (hpart : 0 < svsPartition J 2 lam),
      let ν := svsPMF J 2 lam hlam.le hpart
      c₀ * Real.sqrt (1 + lam) > 2 →
      1 - c₀ * (H.l2CondNumber)⁻¹ * Real.sqrt (sketchRate ν J lam / accelBeta ν J lam) /
        secondMomentGamma ν J lam < 0 := by
    intro c₀ _ lam hlam hpart ν hgt
    rcases svs_fin_two_constants hlam hpart with ⟨hrate, hbeta, hgamma⟩
    have h1lam : 0 < 1 + lam := by linarith
    have hsqrt : Real.sqrt (sketchRate ν J lam / accelBeta ν J lam) /
        secondMomentGamma ν J lam = Real.sqrt (1 + lam) := by
      rw [hrate, hbeta, hgamma, div_one, Real.sqrt_inv, div_inv_eq_mul]
      have hne : Real.sqrt (1 + lam) ≠ 0 := (Real.sqrt_pos.mpr h1lam).ne'
      calc (Real.sqrt (1 + lam))⁻¹ * (1 + lam)
          = (Real.sqrt (1 + lam))⁻¹ * (Real.sqrt (1 + lam) * Real.sqrt (1 + lam)) := by
            rw [Real.mul_self_sqrt h1lam.le]
        _ = Real.sqrt (1 + lam) := by field_simp [hne]
    rw [l2CondNumber_diag_one_two, mul_div_assoc, hsqrt]; linarith
  have h4_part : 0 < svsPartition J 2 4 :=
    svsPartition_pos_of_lam_pos J (by decide : 2 ≤ 2) (by norm_num)
  have h4_neg : 1 - (H.l2CondNumber)⁻¹ *
      Real.sqrt (sketchRate (svsPMF J 2 4 (by norm_num) h4_part) J 4 /
        accelBeta (svsPMF J 2 4 (by norm_num) h4_part) J 4) /
      secondMomentGamma (svsPMF J 2 4 (by norm_num) h4_part) J 4 < 0 := by
    have h5 : (2 : ℝ) < Real.sqrt (1 + 4) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤
        2)]; exact Real.sqrt_lt_sqrt (by positivity) (by norm_num)
    simpa only [one_mul] using hbase_neg 1 zero_lt_one 4 (by norm_num) h4_part (by linarith)
  have hwitness_pos : ∀ c₀ > (0 : ℝ),
      let lam : ℝ := (2 / c₀) ^ 2
      ∃ (hlam : 0 < lam) (hpart : 0 < svsPartition J 2 lam),
        let ν := svsPMF J 2 lam hlam.le hpart
        1 - c₀ * (H.l2CondNumber)⁻¹ * Real.sqrt (sketchRate ν J lam / accelBeta ν J lam) /
          secondMomentGamma ν J lam < 0 ∧
        max 0 (1 - c₀ * (H.l2CondNumber)⁻¹ *
          Real.sqrt (sketchRate ν J lam / accelBeta ν J lam) /
          secondMomentGamma ν J lam) = 0 := by
    intro c₀ hc₀; let lam : ℝ := (2 / c₀) ^ 2
    have hlam_pos : 0 < lam := by positivity
    have hpart : 0 < svsPartition J 2 lam :=
      svsPartition_pos_of_lam_pos J (by decide : 2 ≤ 2) hlam_pos
    have hgt : 2 < c₀ * Real.sqrt (1 + lam) := by
      have hlt : 2 / c₀ < Real.sqrt (1 + lam) := by
        rw [show (2 / c₀ : ℝ) = Real.sqrt lam by rw [Real.sqrt_sq (by positivity)]]
        exact Real.sqrt_lt_sqrt (by positivity) (by linarith)
      calc (2 : ℝ) = c₀ * (2 / c₀) := by field_simp [hc₀.ne']
        _ < c₀ * Real.sqrt (1 + lam) := mul_lt_mul_of_pos_left hlt hc₀
    have hneg := hbase_neg c₀ hc₀ lam hlam_pos hpart hgt
    exact ⟨hlam_pos, hpart, hneg, max_eq_left hneg.le⟩
  refine ⟨hH_pd, hcons, hJ_ne, hθ₀_mem,
    fun lam hlam hpart η μ_mom ↦ spring_fin_two_step_one_ge hlam hpart η μ_mom, ⟨h4_part, h4_neg⟩,
    fun c₀ hc₀ ↦ by
      obtain ⟨hlam, hpart, hneg, hmax⟩ := hwitness_pos c₀ hc₀
      exact ⟨(2 / c₀) ^ 2, hlam.le, hpart, hneg, hmax⟩, ?_, ?_⟩
  · rintro ⟨c₀, hc₀, hforall⟩
    obtain ⟨hlam, hpart, hneg, _⟩ := hwitness_pos c₀ hc₀
    obtain ⟨η, μ_mom, C, hC, hbound⟩ :=
      hforall H J b ((2 / c₀) ^ 2) hH_pd hcons (by decide) hJ_ne hlam.le hpart
    have hstep := hbound θ₀ hθ₀_mem 1
    have hlow := spring_fin_two_step_one_ge hlam hpart η μ_mom
    have hmul_neg : C * (1 - c₀ * (H.l2CondNumber)⁻¹ *
        Real.sqrt (sketchRate (svsPMF J 2 ((2 / c₀) ^ 2) hlam.le hpart) J ((2 / c₀) ^ 2) /
          accelBeta (svsPMF J 2 ((2 / c₀) ^ 2) hlam.le hpart) J ((2 / c₀) ^ 2)) /
        secondMomentGamma (svsPMF J 2 ((2 / c₀) ^ 2) hlam.le hpart) J ((2 / c₀) ^ 2)) ^ 1 *
        ‖θ₀ - llqOptParam H J b‖ ^ 2 ≤ 0 := by
      rw [pow_one]
      exact mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hC.le hneg.le)
        (sq_nonneg _)
    linarith
  · rintro ⟨c₀, hc₀, hforall⟩
    obtain ⟨hlam, hpart, _, hmax⟩ := hwitness_pos c₀ hc₀
    obtain ⟨η, μ_mom, C, hC, hbound⟩ :=
      hforall H J b ((2 / c₀) ^ 2) hH_pd hcons (by decide) hJ_ne hlam.le hpart
    have hstep := hbound θ₀ hθ₀_mem 1
    rw [hmax, pow_one, mul_zero, zero_mul] at hstep
    have hlow := spring_fin_two_step_one_ge hlam hpart η μ_mom
    linarith

/-- Concrete two-dimensional subsampled (`k = 1`, `m = n = 2`) non-vacuity witness instantiating
both `expected_norm_sq_regBlockKaczmarzIterPMF_le` (with exact rate `sketchRate = 1 / 2`) and
`arkOrigIter_eq_arkNewIter`. -/
theorem regBlockKaczmarz_and_ark_fin_two_witness (b θ₀ : EuclideanSpace ℝ (Fin 2)) (t : ℕ) :
    let μ := unifBatchPMF 2 1 (by decide)
    let J : Matrix (Fin 2) (Fin 2) ℝ := 1
    sketchRate μ J 0 = 1 / 2 ∧
      ∫ θ, ‖θ - b‖ ^ 2 ∂(regBlockKaczmarzIterPMF J b 0 μ θ₀ t).toMeasure ≤
        (1 / 2 : ℝ) ^ t * ‖θ₀ - b‖ ^ 2 ∧
      (arkOrigIter (Function.const ℕ (batchSelect (fullRowBatch 2))) J b 0 (1 / 2) 2 θ₀ t).1 =
        (arkNewIter (Function.const ℕ (batchSelect (fullRowBatch 2))) J b 0 (1 / 2) (3 / 2)
            θ₀ t).1 +
          (1 / 2 : ℝ) •
            (arkNewIter (Function.const ℕ (batchSelect (fullRowBatch 2))) J b 0 (1 / 2) (3 / 2)
                θ₀ t).2 := by
  let μ := unifBatchPMF 2 1 (by decide)
  let J : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hexp : expectedProj μ J 0 = (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [expectedProj_def]
    simp_rw [show ∀ S : RowBatch 2 1, regProj J 0 S =
      (batchSelect S)ᵀ * batchSelect S from fun S ↦ by
      rw [regProj_def, regPinv_def, subMat_def]
      simp only [J, Matrix.mul_one, zero_smul, add_zero, batchSelect_mul_transpose_self,
        Matrix.pinv_one]]
    simpa [one_div] using
      integral_unifBatchPMF_transpose_batchSelect_mul_self (m := 2) (k := 1) (by decide) (by decide)
  have hker : LinearMap.ker (expectedProj μ J 0).toEuclideanLin = ⊥ := by
    rw [hexp]; ext x
    simp only [LinearMap.mem_ker, Submodule.mem_bot, map_smul, LinearMap.smul_apply,
      Matrix.toLpLin_one, LinearMap.id_apply, smul_eq_zero]
    exact ⟨fun h ↦ h.resolve_left (by norm_num), fun hx ↦ Or.inr hx⟩
  have hrate : sketchRate μ J 0 = 1 / 2 := by
    rw [sketchRate_def, hexp]; exact minPosSingularValue_smul_one_fin_two (by norm_num)
  refine ⟨hrate, ?_, ?_⟩
  · have hbound := expected_norm_sq_regBlockKaczmarzIterPMF_le J (b := b) (θ_star := b)
      (by simp [J]) le_rfl μ hker θ₀ t
    rw [hrate] at hbound; norm_num at hbound; exact hbound
  · have hark := (arkOrigIter_eq_arkNewIter
      (Function.const ℕ (batchSelect (fullRowBatch 2))) J b 0 (1 / 2) 2 θ₀ t).2
    rwa [show (1 : ℝ) + 1 / 2 * (2 - 1) = 3 / 2 by ring] at hark

end Papers.arxiv_2508_21022
end
