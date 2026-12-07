module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavia Chorobura, Daniela Lupu, Ion
   Necoara, "Coordinate projected gradient descent minimization and its application to
   orthogonal nonnegative matrix factorization", arXiv:2504.00770 (v1),
   https://arxiv.org/abs/2504.00770, DOI: https://doi.org/10.1109/CDC51059.2022.9992996.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.VariationalAnalysis.SemialgebraicKL
public import Papers.arxiv_2504_00770.Convergence
public import Papers.arxiv_2504_00770.ONMF

import Mathlib.Analysis.Asymptotics.Defs
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Gradient.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Data.Fintype.Prod
import Mathlib.Topology.Algebra.Module.FiniteDimension
import Mathlib.Topology.MetricSpace.ProperSpace

/-!
# Orthogonal Nonnegative Matrix Factorization (ONMF): Updates, KL Property, and Convergence

Completes Section IV of Chorobura, Lupu, and Necoara (`arXiv:2504.00770v1`):

1. **Concave-Quadratic Absorption & `Assumption1` (`onmfShiftedAssumption1`)**: absorbs
   `-λ ‖V‖_F^2` into `f̃(W, V)` so that `L₂(W) = ‖Wᵀ * W‖_F + 2 λ` and `H_{ψ̃, 2} = 6 λ`.
2. **Explicit CPGD Projection & Cubic Step Rule**: closed-form entrywise positive-part projection
   `max(A, 0)`, explicit `W_{k+1}` and `V_{k+1}` updates, and the depressed cubic root equation
   for `adaptiveStepAlpha`.
3. **Semialgebraicity, KL Property & Convergence Rates**: unconditional `SatisfiesPaperKL` on
   compact constant-level sets via
   `VariationalAnalysis.exists_lojasiewiczProfile_subdiffKL_of_isSemialgebraicEReal`, specialization
   of Theorem 3 (`onmf_kl_convergence_rates`, `RCD_matrix_fact_cdc22_vers2.tex:380-398`), literal
   `‖V‖_F`-step descent (`onmf_cpgd_V_update_Vnorm_descent`, lines 455–463), and a concrete
   `2 × 2` (`m = 2, r = 1, n = 2`) intended-domain joint non-vacuity witness.
-/

public section

open Filter Set MvPolynomial
open scoped Topology NNReal InnerProductSpace Matrix Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_00770

/-! ### Concave-Quadratic Absorption and `Assumption1` for ONMF -/

section ShiftedAssumption1

/-- Shifted data-fidelity term `f̃(W, V) = f(W, V) - λ ‖V‖_F^2`, absorbing the concave `-λ ‖V‖_F^2`
piece of `ψ` into `f`. -/
noncomputable def onmfFShifted (m r n : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    (z : ONMFBlockSpace m r n) : ℝ :=
  onmfF m r n X z - lam * ‖onmfV z‖ ^ 2

theorem onmfFShifted_def (m r n : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    (z : ONMFBlockSpace m r n) :
    onmfFShifted m r n X lam z = onmfF m r n X z - lam * ‖onmfV z‖ ^ 2 := by rfl

/-- Shifted quartic orthogonality penalty `ψ̃(W, V) = ψ(W, V) + λ ‖V‖_F^2`, which has positive
semidefinite Hessian `2 λ (Z Vᵀ V + V Zᵀ V + V Vᵀ Z)` satisfying `Assumption1.[A.2]`. -/
noncomputable def onmfPsiShifted (m r n : ℕ) (lam : ℝ) (z : ONMFBlockSpace m r n) : ℝ :=
  onmfPsi m r n lam z + lam * ‖onmfV z‖ ^ 2

theorem onmfPsiShifted_def (m r n : ℕ) (lam : ℝ) (z : ONMFBlockSpace m r n) :
    onmfPsiShifted m r n lam z = onmfPsi m r n lam z + lam * ‖onmfV z‖ ^ 2 := by rfl

theorem onmfFShifted_add_onmfPsiShifted (m r n : ℕ) (X : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (z : ONMFBlockSpace m r n) :
    onmfFShifted m r n X lam z + onmfPsiShifted m r n lam z =
      onmfF m r n X z + onmfPsi m r n lam z := by
  rw [onmfFShifted_def, onmfPsiShifted_def]
  ring

private lemma inner_frobenius_smul_left {a b : ℕ} (c : ℝ)
    (A B : Matrix (Fin a) (Fin b) ℝ) :
    ⟪c • A, B⟫_ℝ = c * ⟪A, B⟫_ℝ := by
  simp only [Matrix.frobenius_real_inner_eq_sum_mul, Matrix.smul_apply, smul_eq_mul,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

private lemma hasGradientAt_norm_snd_sq {m r n : ℕ} (z : ONMFBlockSpace m r n) :
    HasGradientAt (fun w : ONMFBlockSpace m r n ↦ ‖onmfV w‖ ^ 2)
      (onmfPair 0 ((2 : ℝ) • onmfV z)) z := by
  rw [hasGradientAt_iff_isLittleO_nhds_zero, Asymptotics.isLittleO_iff]
  intro c hc
  filter_upwards [Metric.ball_mem_nhds (0 : ONMFBlockSpace m r n) hc] with h hh
  rw [Metric.mem_ball, dist_zero_right] at hh
  rw [onmfV_add, norm_add_sq_real, inner_onmfBlockSpace, onmfW_onmfPair, onmfV_onmfPair,
    inner_zero_left, zero_add, inner_frobenius_smul_left]
  have heq : ‖onmfV z‖ ^ 2 + 2 * ⟪onmfV z, onmfV h⟫_ℝ + ‖onmfV h‖ ^ 2 -
      ‖onmfV z‖ ^ 2 - 2 * ⟪onmfV z, onmfV h⟫_ℝ = ‖onmfV h‖ ^ 2 := by ring
  rw [heq, Real.norm_of_nonneg (sq_nonneg _)]
  calc ‖onmfV h‖ ^ 2 ≤ ‖h‖ ^ 2 := by gcongr; exact norm_onmfV_le h
    _ = ‖h‖ * ‖h‖ := sq ‖h‖
    _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right hh.le (norm_nonneg h)

private lemma hasGradientAt_add {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f g : H → ℝ} {f' g' : H} {x : H}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun w ↦ f w + g w) (f' + g') x := by
  rw [HasGradientAt, HasGradientAtFilter, map_add]
  exact hf.add hg

private lemma hasGradientAt_sub {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f g : H → ℝ} {f' g' : H} {x : H}
    (hf : HasGradientAt f f' x) (hg : HasGradientAt g g' x) :
    HasGradientAt (fun w ↦ f w - g w) (f' - g') x := by
  rw [HasGradientAt, HasGradientAtFilter, map_sub]
  exact hf.sub hg

private lemma hasGradientAt_const_smul {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] {f : H → ℝ} {f' : H} {x : H} (c : ℝ)
    (hf : HasGradientAt f f' x) :
    HasGradientAt (fun w ↦ c * f w) (c • f') x := by
  rw [HasGradientAt, HasGradientAtFilter, map_smul]
  exact hf.const_smul c

/-- Gradient of the shifted data-fidelity objective `onmfFShifted m r n X lam`. -/
lemma hasGradientAt_onmfFShifted {m r n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (z : ONMFBlockSpace m r n) :
    HasGradientAt (onmfFShifted m r n X lam)
      (onmfPair (onmfW z * onmfV z * (onmfV z)ᵀ - X * (onmfV z)ᵀ)
        (((onmfW z)ᵀ * onmfW z * onmfV z - (onmfW z)ᵀ * X) - (2 * lam) • onmfV z)) z := by
  have h3 := hasGradientAt_sub (hasGradientAt_onmfF X z)
    (hasGradientAt_const_smul lam (hasGradientAt_norm_snd_sq z))
  have hf : onmfFShifted m r n X lam = fun w ↦ onmfF m r n X w - lam * ‖onmfV w‖ ^ 2 := rfl
  rw [hf]
  convert h3 using 1
  apply onmfBlockSpace_ext
  · simp
  · simp [smul_smul, mul_comm]

private lemma hasGradientAt_onmfPsiShifted {m r n : ℕ} (lam : ℝ) (z : ONMFBlockSpace m r n) :
    HasGradientAt (onmfPsiShifted m r n lam)
      (onmfPair 0 ((2 * lam) • (onmfV z * (onmfV z)ᵀ * onmfV z))) z := by
  have h3 := hasGradientAt_add (hasGradientAt_onmfPsi lam z)
    (hasGradientAt_const_smul lam (hasGradientAt_norm_snd_sq z))
  have hf : onmfPsiShifted m r n lam = fun w ↦ onmfPsi m r n lam w + lam * ‖onmfV w‖ ^ 2 := rfl
  rw [hf]
  convert h3 using 1
  apply onmfBlockSpace_ext
  · simp
  · simp only [onmfV_add, onmfV_smul, onmfV_onmfPair, smul_sub, smul_smul]
    rw [mul_comm lam 2]
    abel

private lemma hasFDerivAt_gradient_onmfPsiShifted {m r n : ℕ} (lam : ℝ)
    (z : ONMFBlockSpace m r n) :
    HasFDerivAt (gradient (onmfPsiShifted m r n lam))
      (onmfHessPsiCLM lam z +
        (2 * lam) • ((blockInject (ONMFBlockFamily m r n) 1).comp
          (blockProj (ONMFBlockFamily m r n) 1))) z := by
  have heq : gradient (onmfPsiShifted m r n lam) =
      fun w ↦ gradient (onmfPsi m r n lam) w +
        (2 * lam) • blockInject (ONMFBlockFamily m r n) 1
          (blockProj (ONMFBlockFamily m r n) 1 w) := by
    funext w
    rw [(hasGradientAt_onmfPsiShifted lam w).gradient, gradient_onmfPsi]
    apply onmfBlockSpace_ext
    · rw [onmfW_add, onmfW_onmfPair, onmfW_onmfPair, onmfW_smul,
        onmfW_blockInject_one, smul_zero, add_zero]
    · rw [onmfV_add, onmfV_onmfPair, onmfV_onmfPair, onmfV_smul,
        onmfV_blockInject_one, smul_sub, ← onmfV_eq_val_blockProj]
      abel
  rw [heq]
  exact (hasFDerivAt_gradient_onmfPsi lam z).add
    (((blockInject (ONMFBlockFamily m r n) 1).comp
      (blockProj (ONMFBlockFamily m r n) 1)).hasFDerivAt.const_smul (2 * lam))

/-- `C^2` smoothness of the shifted quartic orthogonality penalty `onmfPsiShifted m r n lam`. -/
lemma contDiff_onmfPsiShifted (m r n : ℕ) (lam : ℝ) :
    ContDiff ℝ 2 (onmfPsiShifted m r n lam) := by
  have heq : onmfPsiShifted m r n lam =
      fun z ↦ onmfPsi m r n lam z +
        lam * ∑ i : Fin r, ∑ j : Fin n, (onmfV z i j) ^ 2 := by
    ext z; rw [onmfPsiShifted_def, frobenius_norm_sq_eq_sum]
  rw [heq]
  exact (contDiff_onmfPsi m r n lam).add
    (contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦
      (contDiff_onmfEntrySnd m r n i j).pow 2))

private lemma frobenius_norm_smul_mat {a b : ℕ} (c : ℝ) (A : Matrix (Fin a) (Fin b) ℝ) :
    ‖c • A‖ = |c| * ‖A‖ := by
  rw [← FrobMat.norm_eq_val (⟨c • A⟩ : FrobMat a b), ← FrobMat.norm_eq_val (⟨A⟩ : FrobMat a b)]
  exact norm_smul c (⟨A⟩ : FrobMat a b)

/-- Shifted ONMF decomposition `(onmfFShifted m r n X lam, onmfPsiShifted m r n lam)` satisfies
`Assumption1` with `p = 2`, `HPsi 0 = 0`, `HPsi 1 = 6 * lam`, `L 0 z = ‖V * Vᵀ‖_F`, and
`L 1 z = ‖Wᵀ * W‖_F + 2 * lam` whenever a global minimizer exists on
`Optimization.productSet (onmfConstraintSet m r n)`. -/
noncomputable def onmfShiftedAssumption1 {m r n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (FStar : ℝ)
    (hmin : ∃ zStar ∈ Optimization.productSet (onmfConstraintSet m r n),
      onmfFShifted m r n X lam zStar + onmfPsiShifted m r n lam zStar = FStar ∧
      ∀ z ∈ Optimization.productSet (onmfConstraintSet m r n),
        FStar ≤ onmfFShifted m r n X lam z + onmfPsiShifted m r n lam z) :
    Assumption1 (onmfFShifted m r n X lam) (onmfPsiShifted m r n lam)
      (onmfConstraintSet m r n) where
  L := fun i z ↦ match i with
    | ⟨0, _⟩ => ‖onmfV z * (onmfV z)ᵀ‖
    | ⟨1, _⟩ => ‖(onmfW z)ᵀ * onmfW z‖ + 2 * lam
  f_diff := fun z ↦ (hasGradientAt_onmfFShifted X lam z).differentiableAt
  L_nonneg := fun i z ↦ by
    rcases i with ⟨_ | _ | i, hi⟩
    · exact norm_nonneg _
    · positivity
    · omega
  L_indep_block := fun i z h ↦ by
    rcases i with ⟨_ | _ | i, hi⟩
    · change ‖onmfV (z + blockInject (ONMFBlockFamily m r n) 0 h) *
        (onmfV (z + blockInject (ONMFBlockFamily m r n) 0 h))ᵀ‖ = ‖onmfV z * (onmfV z)ᵀ‖
      rw [onmfV_add, onmfV_blockInject_zero, add_zero]
    · change ‖(onmfW (z + blockInject (ONMFBlockFamily m r n) 1 h))ᵀ *
        onmfW (z + blockInject (ONMFBlockFamily m r n) 1 h)‖ + 2 * lam =
        ‖(onmfW z)ᵀ * onmfW z‖ + 2 * lam
      rw [onmfW_add, onmfW_blockInject_one, add_zero]
    · omega
  grad_f_block_lip := fun i z h ↦ by
    rcases i with ⟨_ | _ | i, hi⟩
    · change ‖blockProj (ONMFBlockFamily m r n) 0
          (gradient (onmfFShifted m r n X lam)
            (z + blockInject (ONMFBlockFamily m r n) 0 h)) -
        blockProj (ONMFBlockFamily m r n) 0 (gradient (onmfFShifted m r n X lam) z)‖ ≤
        ‖onmfV z * (onmfV z)ᵀ‖ * ‖(h : FrobMat m r)‖
      have hgrad0 : ∀ w : ONMFBlockSpace m r n,
          blockProj (ONMFBlockFamily m r n) 0 (gradient (onmfFShifted m r n X lam) w) =
            blockProj (ONMFBlockFamily m r n) 0 (gradient (onmfF m r n X) w) := by
        intro w
        rw [(hasGradientAt_onmfFShifted X lam w).gradient, gradient_onmfF]
        apply FrobMat.ext
        rw [← onmfW_eq_val_blockProj, ← onmfW_eq_val_blockProj, onmfW_onmfPair, onmfW_onmfPair]
      rw [hgrad0, hgrad0]
      exact norm_blockProj_zero_gradient_onmfF_sub_le X z (h : FrobMat m r)
    · change ‖blockProj (ONMFBlockFamily m r n) 1
          (gradient (onmfFShifted m r n X lam)
            (z + blockInject (ONMFBlockFamily m r n) 1 h)) -
        blockProj (ONMFBlockFamily m r n) 1 (gradient (onmfFShifted m r n X lam) z)‖ ≤
        (‖(onmfW z)ᵀ * onmfW z‖ + 2 * lam) * ‖(h : FrobMat r n)‖
      have hgrad1 : ∀ w : ONMFBlockSpace m r n,
          onmfV (gradient (onmfFShifted m r n X lam) w) =
            onmfV (gradient (onmfF m r n X) w) - (2 * lam) • onmfV w := by
        intro w
        rw [(hasGradientAt_onmfFShifted X lam w).gradient, gradient_onmfF,
          onmfV_onmfPair, onmfV_onmfPair]
      rw [FrobMat.norm_eq_val, FrobMat.norm_eq_val, FrobMat.val_sub,
        ← onmfV_eq_val_blockProj, ← onmfV_eq_val_blockProj]
      rw [hgrad1, hgrad1, onmfV_add, onmfV_blockInject_one, smul_add,
        sub_sub_sub_comm, add_sub_cancel_left]
      have hgDiff_le := norm_blockProj_one_gradient_onmfF_sub_le X z (h : FrobMat r n)
      rw [FrobMat.norm_eq_val, FrobMat.val_sub, ← onmfV_eq_val_blockProj,
        ← onmfV_eq_val_blockProj] at hgDiff_le
      calc ‖onmfV (gradient (onmfF m r n X)
              (z + blockInject (ONMFBlockFamily m r n) 1 h)) -
            onmfV (gradient (onmfF m r n X) z) - (2 * lam) • (h : FrobMat r n).val‖
          ≤ ‖onmfV (gradient (onmfF m r n X)
                (z + blockInject (ONMFBlockFamily m r n) 1 h)) -
              onmfV (gradient (onmfF m r n X) z)‖ +
            ‖(2 * lam) • (h : FrobMat r n).val‖ := norm_sub_le _ _
        _ ≤ ‖(onmfW z)ᵀ * onmfW z‖ * ‖(h : FrobMat r n)‖ +
              |2 * lam| * ‖(h : FrobMat r n)‖ := by
            rw [frobenius_norm_smul_mat, ← FrobMat.norm_eq_val (h : FrobMat r n)]
            exact add_le_add hgDiff_le le_rfl
        _ = (‖(onmfW z)ᵀ * onmfW z‖ + 2 * lam) * ‖(h : FrobMat r n).val‖ := by
            rw [abs_of_nonneg (by linarith), FrobMat.norm_eq_val]; ring
    · omega
  psi_contDiff := contDiff_onmfPsiShifted m r n lam
  p := 2
  one_le_p := by norm_num
  HPsi := fun i ↦ match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 6 * lam
  H_psi_nonneg := fun i ↦ by fin_cases i <;> dsimp only <;> linarith
  hess_psi_bound := fun i y h ↦ by
    rcases i with ⟨_ | _ | i, hi⟩
    · change ‖blockProj (ONMFBlockFamily m r n) 0
          ((fderiv ℝ (gradient (onmfPsiShifted m r n lam)) y)
            (blockInject (ONMFBlockFamily m r n) 0 h))‖ ≤
        0 * ‖y‖ ^ 2 * ‖(h : FrobMat m r)‖
      rw [(hasFDerivAt_gradient_onmfPsiShifted lam y).fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
        blockProj_blockInject_of_ne (ONMFBlockFamily m r n) (j := 0) (i := 1) (by decide),
        smul_zero, add_zero, onmfHessPsiCLM_apply]
      rw [FrobMat.norm_eq_val, ← onmfW_eq_val_blockProj, onmfW_onmfPair, norm_zero]
      positivity
    · change ‖blockProj (ONMFBlockFamily m r n) 1
          ((fderiv ℝ (gradient (onmfPsiShifted m r n lam)) y)
            (blockInject (ONMFBlockFamily m r n) 1 h))‖ ≤
        6 * lam * ‖y‖ ^ 2 * ‖(h : FrobMat r n)‖
      rw [(hasFDerivAt_gradient_onmfPsiShifted lam y).fderiv]
      simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply,
        ContinuousLinearMap.map_add, ContinuousLinearMap.map_smul,
        blockProj_blockInject_same (ONMFBlockFamily m r n) 1, onmfHessPsiCLM_apply]
      rw [FrobMat.norm_eq_val, FrobMat.norm_eq_val, FrobMat.val_add, FrobMat.val_smul,
        ← onmfV_eq_val_blockProj, onmfV_onmfPair, onmfV_blockInject_one]
      have hV_le : ‖onmfV y‖ ^ 2 ≤ ‖y‖ ^ 2 := by
        rw [norm_sq_onmfBlockSpace]
        linarith [sq_nonneg ‖onmfW y‖]
      have hsimp : (2 * lam) • ((h : FrobMat r n).val * (onmfV y)ᵀ * onmfV y +
          onmfV y * (h : FrobMat r n).valᵀ * onmfV y +
          onmfV y * (onmfV y)ᵀ * (h : FrobMat r n).val - (h : FrobMat r n).val) +
          (2 * lam) • (h : FrobMat r n).val =
          (2 * lam) • ((h : FrobMat r n).val * (onmfV y)ᵀ * onmfV y +
            onmfV y * (h : FrobMat r n).valᵀ * onmfV y +
            onmfV y * (onmfV y)ᵀ * (h : FrobMat r n).val) := by
        rw [← smul_add]; congr 1; abel
      rw [hsimp, frobenius_norm_smul_mat, abs_of_nonneg (by linarith)]
      calc (2 * lam) * ‖(h : FrobMat r n).val * (onmfV y)ᵀ * onmfV y +
            onmfV y * (h : FrobMat r n).valᵀ * onmfV y +
            onmfV y * (onmfV y)ᵀ * (h : FrobMat r n).val‖
          ≤ (2 * lam) * (3 * ‖onmfV y‖ ^ 2 * ‖(h : FrobMat r n).val‖) :=
            mul_le_mul_of_nonneg_left
              (norm_cubic_hess_terms_le (onmfV y) (h : FrobMat r n).val) (by linarith)
        _ = 6 * lam * ‖onmfV y‖ ^ 2 * ‖(h : FrobMat r n).val‖ := by ring
        _ ≤ 6 * lam * ‖y‖ ^ 2 * ‖(h : FrobMat r n).val‖ := by gcongr
    · omega
  Q_nonempty := nonempty_onmfConstraintSet m r n
  Q_closed := isClosed_onmfConstraintSet m r n
  Q_convex := convex_onmfConstraintSet m r n
  FStar := FStar
  exists_minimizer := hmin

end ShiftedAssumption1

/-! ### Explicit ONMF Metric Projection and Cubic Stepsize Rule -/

section ProjectionAndCubicStep

/-- Closed-form Frobenius metric projection onto the nonnegative `W`-block constraint set
`onmfConstraintSet m r n 0`: entrywise positive part `max(A_{i,j}, 0)`. -/
theorem metricProj_onmfConstraintSet_zero (m r n : ℕ) (A : ONMFBlockFamily m r n 0) :
    Optimization.metricProj (onmfConstraintSet m r n 0) A =
      (⟨Matrix.of fun i j ↦ max ((A : FrobMat m r).val i j) 0⟩ : ONMFBlockFamily m r n 0) := by
  symm
  rw [Optimization.eq_metricProj_iff (nonempty_onmfConstraintSet m r n 0)
    (isClosed_onmfConstraintSet m r n 0) (convex_onmfConstraintSet m r n 0)]
  refine ⟨?_, fun Y hY ↦ ?_⟩
  · rw [mem_onmfConstraintSet_zero_iff, mem_nonnegMatSet_iff]
    exact fun i j ↦ le_max_right _ _
  · rw [mem_onmfConstraintSet_zero_iff, mem_nonnegMatSet_iff] at hY
    rw [FrobMat.inner_eq_val, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
    simp only [FrobMat.val_sub, Matrix.sub_apply, Matrix.of_apply]
    rcases le_total 0 (A.val i j) with hA | hA
    · rw [max_eq_left hA, sub_self, zero_mul]
    · rw [max_eq_right hA, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hA (sub_nonneg.2 (hY i j))

/-- Closed-form Frobenius metric projection onto the nonnegative `V`-block constraint set
`onmfConstraintSet m r n 1`: entrywise positive part `max(A_{i,j}, 0)`. -/
theorem metricProj_onmfConstraintSet_one (m r n : ℕ) (A : ONMFBlockFamily m r n 1) :
    Optimization.metricProj (onmfConstraintSet m r n 1) A =
      (⟨Matrix.of fun i j ↦ max ((A : FrobMat r n).val i j) 0⟩ : ONMFBlockFamily m r n 1) := by
  symm
  rw [Optimization.eq_metricProj_iff (nonempty_onmfConstraintSet m r n 1)
    (isClosed_onmfConstraintSet m r n 1) (convex_onmfConstraintSet m r n 1)]
  refine ⟨?_, fun Y hY ↦ ?_⟩
  · rw [mem_onmfConstraintSet_one_iff, mem_nonnegMatSet_iff]
    exact fun i j ↦ le_max_right _ _
  · rw [mem_onmfConstraintSet_one_iff, mem_nonnegMatSet_iff] at hY
    rw [FrobMat.inner_eq_val, Matrix.frobenius_real_inner_eq_sum_mul]
    refine Finset.sum_nonpos fun i _ ↦ Finset.sum_nonpos fun j _ ↦ ?_
    simp only [FrobMat.val_sub, Matrix.sub_apply, Matrix.of_apply]
    rcases le_total 0 (A.val i j) with hA | hA
    · rw [max_eq_left hA, sub_self, zero_mul]
    · rw [max_eq_right hA, sub_zero]
      exact mul_nonpos_of_nonpos_of_nonneg hA (sub_nonneg.2 (hY i j))

private lemma gradient_onmfShifted_sum {m r n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (lam : ℝ) (z : ONMFBlockSpace m r n) :
    gradient (fun w ↦ onmfFShifted m r n X lam w + onmfPsiShifted m r n lam w) z =
      gradient (onmfF m r n X) z + gradient (onmfPsi m r n lam) z := by
  have hsum : (fun w : ONMFBlockSpace m r n ↦
      onmfFShifted m r n X lam w + onmfPsiShifted m r n lam w) =
      onmfF m r n X + onmfPsi m r n lam :=
    funext (onmfFShifted_add_onmfPsiShifted m r n X lam)
  have hgrad : HasGradientAt (onmfF m r n X + onmfPsi m r n lam)
      (gradient (onmfF m r n X) z + gradient (onmfPsi m r n lam) z) z := by
    rw [gradient_onmfF, gradient_onmfPsi]
    exact hasGradientAt_add (hasGradientAt_onmfF X z) (hasGradientAt_onmfPsi lam z)
  rw [hsum, hgrad.gradient]

/-- Explicit `W_{k+1}` block update (line 454 of Section IV):
`W_{k+1} = max(W_k - (1 / H_{f_W}) (W_k V_k V_kᵀ - X V_kᵀ), 0)`. -/
theorem onmf_cpgd_W_update {m r n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (lam H_fW : ℝ) (W : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) :
    let H_psi : Fin 2 → ℝ := fun i ↦ match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 6 * lam
    onmfW (cpgdBlockUpdate (onmfFShifted m r n X lam) (onmfPsiShifted m r n lam)
      (onmfConstraintSet m r n) 2 H_psi 0 H_fW (onmfPair W V)) =
      Matrix.of (fun i j ↦ max ((W - (1 / H_fW) • (W * V * Vᵀ - X * Vᵀ)) i j) 0) := by
  intro H_psi
  have hgrad : blockProj (ONMFBlockFamily m r n) 0
      (gradient (fun z ↦ onmfFShifted m r n X lam z + onmfPsiShifted m r n lam z)
        (onmfPair W V)) =
      (⟨W * V * Vᵀ - X * Vᵀ⟩ : ONMFBlockFamily m r n 0) := by
    apply FrobMat.ext
    rw [← onmfW_eq_val_blockProj, gradient_onmfShifted_sum, onmfW_add, onmfW_gradient_onmfF,
      onmfW_gradient_onmfPsi, add_zero, onmfW_onmfPair, onmfV_onmfPair]
  have hHF : adaptiveStepHF 2 0 ‖onmfPair W V‖ H_fW
      ‖blockProj (ONMFBlockFamily m r n) 0
        (gradient (fun z ↦ onmfFShifted m r n X lam z + onmfPsiShifted m r n lam z)
          (onmfPair W V))‖ = H_fW := by
    rw [adaptiveStepHF_def]; ring
  rw [cpgdBlockUpdate_def]
  dsimp only [H_psi]
  rw [hHF, hgrad, onmfW_add, onmfW_blockInject_zero, FrobMat.val_sub,
    metricProj_onmfConstraintSet_zero, FrobMat.val_sub, FrobMat.val_smul,
    ← onmfW_eq_val_blockProj, onmfW_onmfPair, add_sub_cancel]

/-- Explicit `V_{k+1}` block update for the shifted ONMF decomposition via `cpgdBlockUpdate`:
`V_{k+1} = max(V_k - (1 / H_F) (W_{k+1}ᵀ W_{k+1} V_k - W_{k+1}ᵀ X + 2 λ (V_k V_kᵀ V_k - V_k)), 0)`,
where `H_F` evaluates `adaptiveStepHF` at `‖onmfPair W V‖` (matching `Assumption1.[A.2]`'s `‖y‖^p`).
See `onmf_cpgd_V_update_Vnorm_descent` for the literal Section IV variant
(`RCD_matrix_fact_cdc22_vers2.tex:455-463`) using `‖V‖` directly. -/
theorem onmf_cpgd_V_update {m r n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    (lam H_fV : ℝ) (W : Matrix (Fin m) (Fin r) ℝ) (V : Matrix (Fin r) (Fin n) ℝ) :
    let H_psi : Fin 2 → ℝ := fun i ↦ match i with | ⟨0, _⟩ => 0 | ⟨1, _⟩ => 6 * lam
    let gV : Matrix (Fin r) (Fin n) ℝ := (Wᵀ * W * V - Wᵀ * X) + (2 * lam) • (V * Vᵀ * V - V)
    let H_F := adaptiveStepHF 2 (6 * lam) ‖onmfPair W V‖ H_fV ‖gV‖
    onmfV (cpgdBlockUpdate (onmfFShifted m r n X lam) (onmfPsiShifted m r n lam)
      (onmfConstraintSet m r n) 2 H_psi 1 H_fV (onmfPair W V)) =
      Matrix.of (fun i j ↦ max ((V - (1 / H_F) • gV) i j) 0) := by
  intro H_psi gV H_F
  have hgrad : blockProj (ONMFBlockFamily m r n) 1
      (gradient (fun z ↦ onmfFShifted m r n X lam z + onmfPsiShifted m r n lam z)
        (onmfPair W V)) = (⟨gV⟩ : ONMFBlockFamily m r n 1) := by
    apply FrobMat.ext
    rw [← onmfV_eq_val_blockProj, gradient_onmfShifted_sum, onmfV_add, onmfV_gradient_onmfF,
      onmfV_gradient_onmfPsi, onmfW_onmfPair, onmfV_onmfPair]
  have hnorm_g : ‖blockProj (ONMFBlockFamily m r n) 1
      (gradient (fun z ↦ onmfFShifted m r n X lam z + onmfPsiShifted m r n lam z)
        (onmfPair W V))‖ = ‖gV‖ := by
    rw [hgrad]
    exact FrobMat.norm_eq_val ⟨gV⟩
  rw [cpgdBlockUpdate_def]
  dsimp only [H_psi]
  rw [hnorm_g, hgrad, onmfV_add, onmfV_blockInject_one, FrobMat.val_sub,
    metricProj_onmfConstraintSet_one, FrobMat.val_sub, FrobMat.val_smul,
    ← onmfV_eq_val_blockProj, onmfV_onmfPair, add_sub_cancel]

private lemma onmf_cpgd_V_update_Vnorm_descent_aux {m r n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {lam H_fV H_F α : ℝ} (hlam : 0 ≤ lam) (W : Matrix (Fin m) (Fin r) ℝ)
    {V : Matrix (Fin r) (Fin n) ℝ} (hV_nn : V ∈ nonnegMatSet r n)
    (hHF_pos : 0 < H_F) (hHF_ge : H_fV ≤ H_F)
    (hHF_sub : H_F - H_fV = 12 * lam * ‖V‖ ^ 2 + 12 * lam * α ^ 2)
    {gV : Matrix (Fin r) (Fin n) ℝ}
    (hgV_eq : gV = (Wᵀ * W * V - Wᵀ * X) + (2 * lam) • (V * Vᵀ * V - V))
    (hstep_norm : ‖(⟨V⟩ : FrobMat r n) - (1 / H_F) • ⟨gV⟩ - ⟨V⟩‖ = α) :
    let V_next : Matrix (Fin r) (Fin n) ℝ := Matrix.of (fun i j ↦ max ((V - (1 / H_F) • gV) i j) 0)
    onmfF m r n X (onmfPair W V_next) + onmfPsi m r n lam (onmfPair W V_next) ≤
      onmfF m r n X (onmfPair W V) + onmfPsi m r n lam (onmfPair W V) -
        (H_fV - ‖Wᵀ * W‖ / 2) * ‖V_next - V‖ ^ 2 := by
  intro V_next
  let z : ONMFBlockSpace m r n := onmfPair W V
  let z_next : ONMFBlockSpace m r n := onmfPair W V_next
  let D : FrobMat r n := ⟨V_next - V⟩
  have hV_mem : (⟨V⟩ : ONMFBlockFamily m r n 1) ∈ onmfConstraintSet m r n 1 :=
    (mem_onmfConstraintSet_one_iff ⟨V⟩).2 hV_nn
  have hbar : (⟨V - (1 / H_F) • gV⟩ : ONMFBlockFamily m r n 1) - (⟨V_next⟩ : FrobMat r n) =
      -D - (1 / H_F) • ⟨gV⟩ := by
    apply FrobMat.ext
    change (V - (1 / H_F) • gV) - V_next = -(V_next - V) - (1 / H_F) • gV
    abel
  have hVnext_proj :
      Optimization.metricProj (onmfConstraintSet m r n 1) ⟨V - (1 / H_F) • gV⟩ =
        (⟨V_next⟩ : FrobMat r n) :=
    metricProj_onmfConstraintSet_one m r n ⟨V - (1 / H_F) • gV⟩
  have hD_norm : ‖D‖ = ‖V_next - V‖ := FrobMat.norm_eq_val D
  have hz_next_eq : z_next = z + blockInject (ONMFBlockFamily m r n) 1 D := by
    apply onmfBlockSpace_ext
    · rw [onmfW_add, onmfW_blockInject_one, add_zero, onmfW_onmfPair, onmfW_onmfPair]
    · rw [onmfV_add, onmfV_blockInject_one, onmfV_onmfPair, onmfV_onmfPair]
      change V_next = V + (V_next - V)
      abel
  -- Block Lipschitz descent for `onmfF`
  have hf_desc : onmfF m r n X z_next ≤
      onmfF m r n X z + ⟪blockProj (ONMFBlockFamily m r n) 1 (gradient (onmfF m r n X) z), D⟫_ℝ +
        (‖Wᵀ * W‖ / 2) * ‖D‖ ^ 2 := by
    rw [hz_next_eq]
    have hlip : ∀ H' : ONMFBlockFamily m r n 1,
        ‖blockProj (ONMFBlockFamily m r n) 1
            (gradient (onmfF m r n X) (z + blockInject (ONMFBlockFamily m r n) 1 H')) -
          blockProj (ONMFBlockFamily m r n) 1 (gradient (onmfF m r n X) z)‖ ≤
          ‖Wᵀ * W‖ * ‖H'‖ := by
      intro H'
      simpa [z, onmfW_onmfPair] using norm_blockProj_one_gradient_onmfF_sub_le X z H'
    exact block_descent_of_grad_lip (E := ONMFBlockFamily m r n) (i := 1) (x := z)
      (L_i := ‖Wᵀ * W‖) (differentiable_onmfF X) hlip D
  -- Variational inequality for `V_next = proj_{Q_1}(V - (1 / H_F) gV)`
  have hvi : ⟪(⟨gV⟩ : FrobMat r n), D⟫_ℝ ≤ -H_F * ‖D‖ ^ 2 := by
    have hobtuse : ⟪(⟨V - (1 / H_F) • gV⟩ : FrobMat r n) - ⟨V_next⟩,
        (⟨V⟩ : FrobMat r n) - ⟨V_next⟩⟫_ℝ ≤ 0 := by
      rw [← hVnext_proj]
      exact Optimization.inner_sub_metricProj_le_zero (nonempty_onmfConstraintSet m r n 1)
        (isClosed_onmfConstraintSet m r n 1) (convex_onmfConstraintSet m r n 1)
        ⟨V - (1 / H_F) • gV⟩ hV_mem
    have hV_sub : (⟨V⟩ : FrobMat r n) - ⟨V_next⟩ = -D := by
      apply FrobMat.ext; change V - V_next = -(V_next - V); abel
    rw [hbar, hV_sub, inner_sub_left, inner_neg_left, inner_neg_right, inner_neg_right, neg_neg,
      real_inner_self_eq_norm_sq, real_inner_smul_left] at hobtuse
    have hmul := mul_le_mul_of_nonneg_left hobtuse hHF_pos.le
    have hcancel : H_F * (1 / H_F) = 1 := mul_one_div_cancel hHF_pos.ne'
    have hexp : H_F * (‖D‖ ^ 2 - -(1 / H_F * ⟪(⟨gV⟩ : FrobMat r n), D⟫_ℝ)) =
        H_F * ‖D‖ ^ 2 + ⟪(⟨gV⟩ : FrobMat r n), D⟫_ℝ := by
      calc H_F * (‖D‖ ^ 2 - -(1 / H_F * ⟪(⟨gV⟩ : FrobMat r n), D⟫_ℝ))
          = H_F * ‖D‖ ^ 2 + (H_F * (1 / H_F)) * ⟪(⟨gV⟩ : FrobMat r n), D⟫_ℝ := by ring
        _ = H_F * ‖D‖ ^ 2 + ⟪(⟨gV⟩ : FrobMat r n), D⟫_ℝ := by rw [hcancel, one_mul]
    rw [hexp] at hmul
    linarith
  -- Non-expansiveness of projection: `‖D‖ ≤ α`
  have hD_le_alpha : ‖D‖ ≤ α := by
    have hproj_V : Optimization.metricProj (onmfConstraintSet m r n 1) ⟨V⟩ =
        (⟨V⟩ : FrobMat r n) :=
      Optimization.metricProj_eq_self hV_mem
    have hlip1 :=
      (Optimization.lipschitzWith_one_metricProj (onmfConstraintSet m r n 1)).dist_le_mul
        ⟨V - (1 / H_F) • gV⟩ ⟨V⟩
    rw [NNReal.coe_one, one_mul, dist_eq_norm, dist_eq_norm, hVnext_proj, hproj_V] at hlip1
    have hdiff_D : (⟨V_next⟩ : FrobMat r n) - ⟨V⟩ = D := by
      apply FrobMat.ext
      rw [FrobMat.val_sub]
    have hsub_bar : (⟨V - (1 / H_F) • gV⟩ : FrobMat r n) - ⟨V⟩ =
        (⟨V⟩ - (1 / H_F) • ⟨gV⟩) - ⟨V⟩ := by
      apply FrobMat.ext
      simp only [FrobMat.val_sub, FrobMat.val_smul]
    rwa [hdiff_D, hsub_bar, hstep_norm] at hlip1
  -- Second-order directional Hessian bound for `onmfPsi` along `V + s • (V_next - V)`
  have hpsi_diff : Differentiable ℝ (onmfPsi m r n lam) := differentiable_onmfPsi lam
  let γ : ℝ → ℝ := fun s ↦ onmfPsi m r n lam (z + s • blockInject (ONMFBlockFamily m r n) 1 D)
  let δ : ℝ → ℝ := fun s ↦
    ⟪blockProj (ONMFBlockFamily m r n) 1
      (gradient (onmfPsi m r n lam) (z + s • blockInject (ONMFBlockFamily m r n) 1 D)), D⟫_ℝ
  have hγ_deriv : ∀ s : ℝ, HasDerivAt γ (δ s) s := by
    intro s
    have hline : HasDerivAt (fun u : ℝ ↦ z + u • blockInject (ONMFBlockFamily m r n) 1 D)
        (blockInject (ONMFBlockFamily m r n) 1 D) s := by
      simpa using
        ((hasDerivAt_id s).smul_const (blockInject (ONMFBlockFamily m r n) 1 D)).const_add z
    have hgrad : HasFDerivAt (onmfPsi m r n lam)
        (InnerProductSpace.toDual ℝ (ONMFBlockSpace m r n)
          (gradient (onmfPsi m r n lam) (z + s • blockInject (ONMFBlockFamily m r n) 1 D)))
        (z + s • blockInject (ONMFBlockFamily m r n) 1 D) :=
      (hpsi_diff _).hasGradientAt
    have hcomp := hgrad.comp_hasDerivAt s hline
    have hval : (InnerProductSpace.toDual ℝ (ONMFBlockSpace m r n)
        (gradient (onmfPsi m r n lam) (z + s • blockInject (ONMFBlockFamily m r n) 1 D)))
        (blockInject (ONMFBlockFamily m r n) 1 D) = δ s := by
      change ⟪gradient (onmfPsi m r n lam) _, blockInject (ONMFBlockFamily m r n) 1 D⟫_ℝ = _
      exact inner_blockInject_right (ONMFBlockFamily m r n) 1 _ D
    rwa [hval] at hcomp
  obtain ⟨t, ht, hpsi_mvt⟩ := exists_hasDerivAt_eq_slope γ δ zero_lt_one
    (fun s _ ↦ (hγ_deriv s).continuousAt.continuousWithinAt) (fun s _ ↦ hγ_deriv s)
  rw [sub_zero, div_one] at hpsi_mvt
  dsimp only [γ] at hpsi_mvt
  rw [zero_smul, add_zero, one_smul, ← hz_next_eq] at hpsi_mvt
  have hδ_deriv : ∀ s : ℝ,
      HasDerivAt δ
        ⟪D, blockProj (ONMFBlockFamily m r n) 1
          (fderiv ℝ (gradient (onmfPsi m r n lam))
            (z + s • blockInject (ONMFBlockFamily m r n) 1 D)
            (blockInject (ONMFBlockFamily m r n) 1 D))⟫_ℝ s := by
    intro s
    have hline : HasDerivAt (fun u : ℝ ↦ z + u • blockInject (ONMFBlockFamily m r n) 1 D)
        (blockInject (ONMFBlockFamily m r n) 1 D) s := by
      simpa using
        ((hasDerivAt_id s).smul_const (blockInject (ONMFBlockFamily m r n) 1 D)).const_add z
    have hgf := (hasFDerivAt_gradient_onmfPsi lam
      (z + s • blockInject (ONMFBlockFamily m r n) 1 D)).comp_hasDerivAt s hline
    have hproj := (blockProj (ONMFBlockFamily m r n) 1).hasFDerivAt.comp_hasDerivAt s hgf
    have hdual := (InnerProductSpace.toDual ℝ (FrobMat r n) D).hasFDerivAt.comp_hasDerivAt s hproj
    have hderiv_eq : fderiv ℝ (gradient (onmfPsi m r n lam))
        (z + s • blockInject (ONMFBlockFamily m r n) 1 D) =
        onmfHessPsiCLM lam (z + s • blockInject (ONMFBlockFamily m r n) 1 D) :=
      (hasFDerivAt_gradient_onmfPsi lam _).fderiv
    have hfn :
        ((InnerProductSpace.toDual ℝ (FrobMat r n) D : FrobMat r n → ℝ) ∘
          ⇑(blockProj (ONMFBlockFamily m r n) 1) ∘
          gradient (onmfPsi m r n lam) ∘
          fun u : ℝ ↦ z + u • blockInject (ONMFBlockFamily m r n) 1 D) = δ := by
      funext u
      exact real_inner_comm _ _
    rw [hfn, ← hderiv_eq] at hdual
    exact hdual
  have hδ_bound : ∀ s ∈ Icc (0 : ℝ) t,
      ⟪D, blockProj (ONMFBlockFamily m r n) 1
        (fderiv ℝ (gradient (onmfPsi m r n lam))
          (z + s • blockInject (ONMFBlockFamily m r n) 1 D)
          (blockInject (ONMFBlockFamily m r n) 1 D))⟫_ℝ ≤
        (H_F - H_fV) * ‖D‖ ^ 2 := by
    intro s hs
    have hquad := inner_blockProj_one_hess_onmfPsi_le hlam
      (z + s • blockInject (ONMFBlockFamily m r n) 1 D) D
    have hVs_le : ‖onmfV (z + s • blockInject (ONMFBlockFamily m r n) 1 D)‖ ^ 2 ≤
        2 * (‖V‖ ^ 2 + ‖D‖ ^ 2) := by
      rw [onmfV_add, onmfV_smul, onmfV_blockInject_one, onmfV_onmfPair]
      have htri : ‖V + s • D.val‖ ≤ ‖V‖ + ‖D‖ := by
        calc ‖V + s • D.val‖ ≤ ‖V‖ + ‖s • D.val‖ := norm_add_le _ _
          _ = ‖V‖ + |s| * ‖D.val‖ := by rw [frobenius_norm_smul_mat]
          _ ≤ ‖V‖ + 1 * ‖D‖ := by
              rw [abs_of_nonneg hs.1, FrobMat.norm_eq_val]
              gcongr
              exact hs.2.trans ht.2.le
          _ = ‖V‖ + ‖D‖ := by ring
      have hsq : ‖V + s • D.val‖ ^ 2 ≤ (‖V‖ + ‖D‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) htri 2
      nlinarith [sq_nonneg (‖V‖ - ‖D‖)]
    calc ⟪D, blockProj (ONMFBlockFamily m r n) 1
            (fderiv ℝ (gradient (onmfPsi m r n lam))
              (z + s • blockInject (ONMFBlockFamily m r n) 1 D)
              (blockInject (ONMFBlockFamily m r n) 1 D))⟫_ℝ
        ≤ 6 * lam * ‖D‖ ^ 2 * ‖onmfV (z + s • blockInject (ONMFBlockFamily m r n) 1 D)‖ ^ 2 :=
          hquad
      _ ≤ 6 * lam * ‖D‖ ^ 2 * (2 * (‖V‖ ^ 2 + ‖D‖ ^ 2)) := by
          have h1 : 0 ≤ 6 * lam * ‖D‖ ^ 2 := by positivity
          exact mul_le_mul_of_nonneg_left hVs_le h1
      _ = (12 * lam * ‖V‖ ^ 2 + 12 * lam * ‖D‖ ^ 2) * ‖D‖ ^ 2 := by ring
      _ ≤ (12 * lam * ‖V‖ ^ 2 + 12 * lam * α ^ 2) * ‖D‖ ^ 2 := by
          have hD2 : ‖D‖ ^ 2 ≤ α ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hD_le_alpha 2
          gcongr
      _ = (H_F - H_fV) * ‖D‖ ^ 2 := by rw [hHF_sub]
  have hδ_inc : δ t - δ 0 ≤ (H_F - H_fV) * ‖D‖ ^ 2 := by
    obtain ⟨s, hs, hs_eq⟩ := exists_hasDerivAt_eq_slope δ _ ht.1
      (fun u _ ↦ (hδ_deriv u).continuousAt.continuousWithinAt) (fun u _ ↦ hδ_deriv u)
    have hsb := hδ_bound s ⟨hs.1.le, hs.2.le⟩
    have hslope : δ t - δ 0 ≤ (H_F - H_fV) * ‖D‖ ^ 2 * (t - 0) := by
      have ht0 : 0 < t - 0 := sub_pos.2 ht.1
      rw [hs_eq] at hsb
      exact (div_le_iff₀ ht0).1 hsb
    have hnn : 0 ≤ (H_F - H_fV) * ‖D‖ ^ 2 := by
      positivity [sub_nonneg.2 hHF_ge]
    calc δ t - δ 0 ≤ (H_F - H_fV) * ‖D‖ ^ 2 * (t - 0) := hslope
      _ ≤ (H_F - H_fV) * ‖D‖ ^ 2 * 1 := mul_le_mul_of_nonneg_left (by linarith [ht.2]) hnn
      _ = (H_F - H_fV) * ‖D‖ ^ 2 := by ring
  have hgrad_split :
      ⟪blockProj (ONMFBlockFamily m r n) 1 (gradient (onmfF m r n X) z), D⟫_ℝ + δ 0 =
        ⟪(⟨gV⟩ : FrobMat r n), D⟫_ℝ := by
    dsimp only [δ]
    rw [zero_smul, add_zero, ← inner_add_left]
    congr 1
    apply FrobMat.ext
    rw [FrobMat.val_add, ← onmfV_eq_val_blockProj, ← onmfV_eq_val_blockProj,
      onmfV_gradient_onmfF, onmfV_gradient_onmfPsi, hgV_eq]
    dsimp [z]
    rw [onmfW_onmfPair, onmfV_onmfPair]
  rw [← hD_norm]
  change onmfF m r n X z_next + onmfPsi m r n lam z_next ≤
    onmfF m r n X z + onmfPsi m r n lam z - (H_fV - ‖Wᵀ * W‖ / 2) * ‖D‖ ^ 2
  linarith

/-- **Literal Section IV `V`-step descent (`RCD_matrix_fact_cdc22_vers2.tex:455-463`)**: using the
paper's `V`-only norm `‖V‖_F` in `adaptiveStepHF` (`H_F = 12 λ ‖V‖_F^2 + 12 λ α^2 + H_{f,V}`)
and the unshifted condition `H_{f,V} > ‖Wᵀ W‖_F / 2`, the projected update
`V_next = max(V - (1 / H_F) g_V, 0)` directly satisfies block descent for `onmfF + onmfPsi` via
the quadratic Hessian bound `inner_blockProj_one_hess_onmfPsi_le`. -/
theorem onmf_cpgd_V_update_Vnorm_descent {m r n : ℕ} (X : Matrix (Fin m) (Fin n) ℝ)
    {lam H_fV : ℝ} (hlam : 0 ≤ lam) (W : Matrix (Fin m) (Fin r) ℝ)
    {V : Matrix (Fin r) (Fin n) ℝ} (hV_nn : V ∈ nonnegMatSet r n)
    (hHfV : ‖Wᵀ * W‖ / 2 < H_fV) :
    let gV : Matrix (Fin r) (Fin n) ℝ := (Wᵀ * W * V - Wᵀ * X) + (2 * lam) • (V * Vᵀ * V - V)
    let H_F := adaptiveStepHF 2 (6 * lam) ‖V‖ H_fV ‖gV‖
    let V_next : Matrix (Fin r) (Fin n) ℝ := Matrix.of (fun i j ↦ max ((V - (1 / H_F) • gV) i j) 0)
    onmfF m r n X (onmfPair W V_next) + onmfPsi m r n lam (onmfPair W V_next) ≤
      onmfF m r n X (onmfPair W V) + onmfPsi m r n lam (onmfPair W V) -
        (H_fV - ‖Wᵀ * W‖ / 2) * ‖V_next - V‖ ^ 2 := by
  intro gV H_F V_next
  have hHfV_pos : 0 < H_fV := lt_of_le_of_lt (div_nonneg (norm_nonneg _) zero_le_two) hHfV
  have hHpsi_nn : 0 ≤ 6 * lam := by linarith
  have hHF_pos : 0 < H_F :=
    adaptiveStepHF_pos 2 hHpsi_nn (norm_nonneg V) hHfV_pos (norm_nonneg gV)
  have hHF_ge : H_fV ≤ H_F :=
    adaptiveStepHF_ge 2 hHpsi_nn (norm_nonneg V) hHfV_pos (norm_nonneg gV)
  let α : ℝ := adaptiveStepAlpha 2 (6 * lam) ‖V‖ H_fV ‖gV‖
  have hHF_sub : H_F - H_fV = 12 * lam * ‖V‖ ^ 2 + 12 * lam * α ^ 2 := by
    dsimp [H_F, α]; rw [adaptiveStepHF_def]; ring
  have hstep_norm : ‖(⟨V⟩ : FrobMat r n) - (1 / H_F) • ⟨gV⟩ - ⟨V⟩‖ = α := by
    have hng : ‖(⟨gV⟩ : FrobMat r n)‖ = ‖gV‖ := FrobMat.norm_eq_val ⟨gV⟩
    simpa [α, H_F, hng] using
      norm_xbar_sub_eq_alpha 2 hHpsi_nn (norm_nonneg V) hHfV_pos (⟨V⟩ : FrobMat r n) ⟨gV⟩
  exact onmf_cpgd_V_update_Vnorm_descent_aux X hlam W hV_nn hHF_pos hHF_ge hHF_sub rfl hstep_norm

/-- Depressed cubic step rule (`RCD_matrix_fact_cdc22_vers2.tex:460-463`): for `0 ≤ lam`,
`0 ≤ vNorm`, `0 < H_fV`, `0 ≤ gNorm`, `adaptiveStepAlpha 2 (6 * lam) vNorm H_fV gNorm` is the
unique nonnegative root of `12 λ α^3 + (12 λ vNorm^2 + H_fV) α - gNorm = 0`. -/
theorem onmf_adaptiveStepAlpha_cubic_root {lam vNorm H_fV gNorm : ℝ}
    (hlam : 0 ≤ lam) (hv : 0 ≤ vNorm) (hHf : 0 < H_fV) (hg : 0 ≤ gNorm) :
    let α := adaptiveStepAlpha 2 (6 * lam) vNorm H_fV gNorm
    0 ≤ α ∧
      12 * lam * α ^ 3 + (12 * lam * vNorm ^ 2 + H_fV) * α - gNorm = 0 ∧
      ∀ β : ℝ, 0 ≤ β →
        12 * lam * β ^ 3 + (12 * lam * vNorm ^ 2 + H_fV) * β - gNorm = 0 → β = α := by
  intro α
  have hHpsi : 0 ≤ 6 * lam := by linarith
  refine ⟨adaptiveStepAlpha_nonneg 2 hHpsi hv hHf hg, ?_, fun β hβ0 hβeq ↦ ?_⟩
  · have hspec := adaptiveStepAlpha_spec 2 hHpsi hv hHf hg
    dsimp [α]; norm_num at hspec; linarith
  · refine adaptiveStepAlpha_unique 2 hHpsi hv hHf hg hβ0 ?_
    norm_num; linarith

end ProjectionAndCubicStep

/-! ### Semialgebraicity, KL Property, ONMF Theorem 3 Specialization, and Non-Vacuity -/

section SemialgebraicKLAndWitness

private lemma contDiff_onmfEntryFst (m r n : ℕ) (i : Fin m) (k : Fin r) :
    ContDiff ℝ 2 (fun z : ONMFBlockSpace m r n ↦ onmfW z i k) := by
  let L : ONMFBlockSpace m r n →L[ℝ] ℝ :=
    LinearMap.mkContinuous
      { toFun := fun z ↦ onmfW z i k
        map_add' := fun _ _ ↦ by simp
        map_smul' := fun _ _ ↦ by simp }
      1
      (fun z ↦ by
        rw [one_mul]
        exact (Matrix.norm_apply_le_frobenius_norm (onmfW z) i k).trans (norm_onmfW_le z))
  exact L.contDiff

private lemma contDiff_onmfF (m r n : ℕ) (X : Matrix (Fin m) (Fin n) ℝ) :
    ContDiff ℝ 2 (onmfF m r n X) := by
  have hnorm_sq : onmfF m r n X = fun z ↦ (1 / 2) * ∑ i : Fin m, ∑ j : Fin n,
      (X i j - ∑ k : Fin r, onmfW z i k * onmfV z k j) ^ 2 := by
    ext z
    rw [onmfF_def, frobenius_norm_sq_eq_sum]
    refine congrArg ((1 / 2 : ℝ) * ·)
      (Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_)
    simp [Matrix.sub_apply, Matrix.mul_apply]
  rw [hnorm_sq]
  refine contDiff_const.mul (ContDiff.sum fun i _ ↦ ContDiff.sum fun j _ ↦ ?_)
  exact (contDiff_const.sub (ContDiff.sum fun k _ ↦
    (contDiff_onmfEntryFst m r n i k).mul (contDiff_onmfEntrySnd m r n k j))).pow 2

/-- Equivalence flattening `(Fin m × Fin r) ⊕ (Fin r × Fin n)` into `Fin (m * r + r * n)`. -/
def onmfCoordSumEquiv (m r n : ℕ) :
    Fin (m * r + r * n) ≃ (Fin m × Fin r) ⊕ (Fin r × Fin n) :=
  finSumFinEquiv.symm.trans (Equiv.sumCongr finProdFinEquiv.symm finProdFinEquiv.symm)

/-- Linear isomorphism `(Fin (m * r + r * n) → ℝ) ≃ₗ[ℝ] ONMFBlockSpace m r n`. -/
noncomputable def onmfCoordLinearEquiv (m r n : ℕ) :
    (Fin (m * r + r * n) → ℝ) ≃ₗ[ℝ] ONMFBlockSpace m r n where
  toFun x := onmfPair
    (Matrix.of fun i j ↦ x ((onmfCoordSumEquiv m r n).symm (Sum.inl (i, j))))
    (Matrix.of fun i j ↦ x ((onmfCoordSumEquiv m r n).symm (Sum.inr (i, j))))
  invFun z idx := match onmfCoordSumEquiv m r n idx with
    | Sum.inl (i, j) => onmfW z i j
    | Sum.inr (i, j) => onmfV z i j
  left_inv x := by
    ext idx; dsimp only
    rcases h : onmfCoordSumEquiv m r n idx with ⟨i, j⟩ | ⟨i, j⟩
    · have hsymm : (onmfCoordSumEquiv m r n).symm (Sum.inl (i, j)) = idx := by
        rw [← h, Equiv.symm_apply_apply]
      simp [hsymm]
    · have hsymm : (onmfCoordSumEquiv m r n).symm (Sum.inr (i, j)) = idx := by
        rw [← h, Equiv.symm_apply_apply]
      simp [hsymm]
  right_inv z := by
    apply onmfBlockSpace_ext <;> (ext i j; simp)
  map_add' x y := by
    apply onmfBlockSpace_ext <;> (ext i j; simp [Matrix.add_apply, Matrix.of_apply])
  map_smul' c x := by
    apply onmfBlockSpace_ext <;> (ext i j; simp [Matrix.smul_apply, Matrix.of_apply])

/-- Coordinate homeomorphism `(Fin (m * r + r * n) → ℝ) ≃L[ℝ] ONMFBlockSpace m r n`. -/
noncomputable def onmfCoordEquiv (m r n : ℕ) :
    (Fin (m * r + r * n) → ℝ) ≃L[ℝ] ONMFBlockSpace m r n :=
  (onmfCoordLinearEquiv m r n).toContinuousLinearEquiv

theorem onmfCoordEquiv_def (m r n : ℕ) :
    onmfCoordEquiv m r n = (onmfCoordLinearEquiv m r n).toContinuousLinearEquiv := by rfl

@[simp, grind =]
theorem onmfCoordEquiv_apply (m r n : ℕ) (x : Fin (m * r + r * n) → ℝ) :
    onmfCoordEquiv m r n x =
      onmfPair
        (Matrix.of fun i j ↦ x ((onmfCoordSumEquiv m r n).symm (Sum.inl (i, j))))
        (Matrix.of fun i j ↦ x ((onmfCoordSumEquiv m r n).symm (Sum.inr (i, j)))) := by rfl

/-- In flattened Euclidean coordinates, `onmfObj m r n X lam` is an `IsSemialgebraicEReal`
function (lines 431–433 of Section IV). -/
theorem isSemialgebraicEReal_onmfObj_comp (m r n : ℕ)
    (X : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ) :
    VariationalAnalysis.IsSemialgebraicEReal
      (onmfObj m r n X lam ∘ onmfCoordEquiv m r n) := by
  let e := onmfCoordEquiv m r n
  let idxW (i : Fin m) (k : Fin r) : Fin (m * r + r * n) :=
    (onmfCoordSumEquiv m r n).symm (Sum.inl (i, k))
  let idxV (k : Fin r) (j : Fin n) : Fin (m * r + r * n) :=
    (onmfCoordSumEquiv m r n).symm (Sum.inr (k, j))
  let pF : MvPolynomial (Fin (m * r + r * n)) ℝ :=
    C (1 / 2) * ∑ i : Fin m, ∑ j : Fin n,
      (C (X i j) - ∑ k : Fin r, MvPolynomial.X (idxW i k) * MvPolynomial.X (idxV k j)) ^ 2
  let pPsi : MvPolynomial (Fin (m * r + r * n)) ℝ :=
    C (lam / 2) * ∑ i : Fin r, ∑ j : Fin r,
      (C (if i = j then (1 : ℝ) else 0) -
        ∑ k : Fin n, MvPolynomial.X (idxV i k) * MvPolynomial.X (idxV j k)) ^ 2
  let S : Set (Fin (m * r + r * n) → ℝ) :=
    ⋂ idx : Fin (m * r + r * n), {x | 0 ≤ MvPolynomial.eval x (MvPolynomial.X idx)}
  have hF_sa : VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin (m * r + r * n) → ℝ ↦ ((onmfF m r n X (e x) : ℝ) : EReal)) := by
    convert VariationalAnalysis.isSemialgebraicEReal_mvPolynomial pF using 1
    ext x
    rw [EReal.coe_eq_coe_iff, onmfF_def, frobenius_norm_sq_eq_sum]
    simp only [e, onmfCoordEquiv_apply, onmfW_onmfPair, onmfV_onmfPair,
      pF, map_mul, eval_C, map_sum, map_pow, map_sub, eval_X,
      Matrix.sub_apply, Matrix.mul_apply, Matrix.of_apply, idxW, idxV]
  have hPsi_sa : VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin (m * r + r * n) → ℝ ↦ ((onmfPsi m r n lam (e x) : ℝ) : EReal)) := by
    convert VariationalAnalysis.isSemialgebraicEReal_mvPolynomial pPsi using 1
    ext x
    rw [EReal.coe_eq_coe_iff, onmfPsi_def, frobenius_norm_sq_eq_sum]
    simp only [e, onmfCoordEquiv_apply, onmfV_onmfPair,
      pPsi, map_mul, eval_C, map_sum, map_pow, map_sub, eval_X,
      Matrix.sub_apply, Matrix.one_apply, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.of_apply, idxV]
  have hS_sa : TauCeti.IsSemialgebraic S :=
    TauCeti.IsSemialgebraic.iInter fun idx ↦
      TauCeti.isSemialgebraic_eval_nonneg (MvPolynomial.X idx)
  have hInd_sa : VariationalAnalysis.IsSemialgebraicEReal
      (fun x : Fin (m * r + r * n) → ℝ ↦
        Optimization.erealIndicator (Optimization.productSet (onmfConstraintSet m r n)) (e x)) := by
    convert VariationalAnalysis.isSemialgebraicEReal_charIndicator hS_sa using 1
    ext x
    have hmem_iff : e x ∈ Optimization.productSet (onmfConstraintSet m r n) ↔ x ∈ S := by
      rw [mem_productSet_onmfConstraintSet_iff]
      simp only [S, mem_iInter, mem_ofPred_eq, eval_X, e, onmfCoordEquiv_apply,
        onmfW_onmfPair, onmfV_onmfPair, mem_nonnegMatSet_iff, Matrix.of_apply]
      refine ⟨fun ⟨hW, hV⟩ idx ↦ ?_, fun hx ↦ ⟨fun i j ↦ hx _, fun i j ↦ hx _⟩⟩
      rcases h : onmfCoordSumEquiv m r n idx with ⟨i, j⟩ | ⟨i, j⟩
      · have hsymm : (onmfCoordSumEquiv m r n).symm (Sum.inl (i, j)) = idx := by
          rw [← h, Equiv.symm_apply_apply]
        simpa [hsymm] using hW i j
      · have hsymm : (onmfCoordSumEquiv m r n).symm (Sum.inr (i, j)) = idx := by
          rw [← h, Equiv.symm_apply_apply]
        simpa [hsymm] using hV i j
    by_cases hx : x ∈ S
    · have hex : e x ∈ Optimization.productSet (onmfConstraintSet m r n) := hmem_iff.mpr hx
      rw [Optimization.erealIndicator_of_mem hex, VariationalAnalysis.charIndicator_of_mem hx]
    · have hex : e x ∉ Optimization.productSet (onmfConstraintSet m r n) := mt hmem_iff.mp hx
      rw [Optimization.erealIndicator_of_notMem hex, VariationalAnalysis.charIndicator_of_notMem hx]
  have hsum := VariationalAnalysis.isSemialgebraicEReal_add hF_sa
    (VariationalAnalysis.isSemialgebraicEReal_add hPsi_sa hInd_sa)
  convert hsum using 1
  ext x
  dsimp only [Function.comp_apply]
  rw [onmfObj_def, compositeObj_def, EReal.coe_add, add_assoc]

/-- **Kurdyka–Łojasiewicz property for ONMF** (lines 431–433 of Section IV): on any nonempty
compact constant-level set `Ω` of `onmfObj m r n X lam` (with finite level `FStar`), there exist
`q > 1`, `σ_q > 0`, `δ > 0`, and `ε > 0` such that
`SatisfiesPaperKL (onmfObj m r n X lam) Ω FStar q σ_q δ ε`. -/
theorem onmfObj_satisfiesPaperKL {m r n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) (lam : ℝ)
    {Ω : Set (ONMFBlockSpace m r n)} (hΩ_comp : IsCompact Ω) (hΩ_ne : Ω.Nonempty)
    {FStar : ℝ} (hconst : ∀ z ∈ Ω, onmfObj m r n X lam z = (FStar : EReal)) :
    ∃ q σ_q δ ε : ℝ, 1 < q ∧ 0 < σ_q ∧ 0 < δ ∧ 0 < ε ∧
      SatisfiesPaperKL (onmfObj m r n X lam) Ω FStar q σ_q δ ε := by
  let e := onmfCoordEquiv m r n
  have hφ_sa := isSemialgebraicEReal_onmfObj_comp m r n X lam
  have hex : ∀ z : Ω, ∃ (r_z η_z c_z θ_z : ℝ),
      0 < r_z ∧ 0 < c_z ∧ θ_z ∈ Set.Ico (0 : ℝ) 1 ∧
      VariationalAnalysis.SatisfiesSubdiffKLOn (onmfObj m r n X lam ∘ e)
        (Metric.ball (e.symm z.1) r_z) FStar η_z (TauCeti.lojasiewiczProfile c_z θ_z) := by
    intro z
    obtain ⟨U, hU, η_z, c_z, θ_z, hc_z, hθ_z, hsat⟩ :=
      VariationalAnalysis.exists_lojasiewiczProfile_subdiffKL_of_isSemialgebraicEReal
        hφ_sa (e.symm z.1)
    obtain ⟨r_z, hr_z, hball⟩ := Metric.mem_nhds_iff.1 hU
    have hval : ((onmfObj m r n X lam ∘ e) (e.symm z.1)).toReal = FStar := by
      dsimp only [Function.comp_apply]
      rw [ContinuousLinearEquiv.apply_symm_apply, hconst z.1 z.2, EReal.toReal_coe]
    rw [hval] at hsat
    exact ⟨r_z, η_z, c_z, θ_z, hr_z, hc_z, hθ_z, hsat.mono_set hball⟩
  choose r_z η_z c_z θ_z hr_pos hc_pos hθ_mem hsat using hex
  let K : Set (Fin (m * r + r * n) → ℝ) := e.symm '' Ω
  have hK_comp : IsCompact K := hΩ_comp.image e.symm.continuous
  have hcover : K ⊆ ⋃ z : Ω, Metric.ball (e.symm z.1) (r_z z / 2) := by
    rintro y ⟨w, hw, rfl⟩
    exact Set.mem_iUnion.2 ⟨⟨w, hw⟩, Metric.mem_ball_self (half_pos (hr_pos ⟨w, hw⟩))⟩
  obtain ⟨s, hs_cover⟩ := hK_comp.elim_finite_subcover
    (fun z : Ω ↦ Metric.ball (e.symm z.1) (r_z z / 2)) (fun _ ↦ Metric.isOpen_ball) hcover
  have hs_ne : s.Nonempty := by
    obtain ⟨w, hw⟩ := hΩ_ne
    obtain ⟨z, hz, _⟩ := Set.mem_iUnion₂.1 (hs_cover ⟨w, hw, rfl⟩)
    exact ⟨z, hz⟩
  let r₀ : ℝ := s.inf' hs_ne fun z ↦ r_z z / 2
  let η₀ : ℝ := min 1 (s.inf' hs_ne fun z ↦ η_z z)
  let θ_max : ℝ := max (1 / 2) (s.sup' hs_ne fun z ↦ θ_z z)
  have hr₀_pos : 0 < r₀ := (Finset.lt_inf'_iff hs_ne).2 fun z _ ↦ half_pos (hr_pos z)
  have hη₀_pos : 0 < η₀ := lt_min zero_lt_one
    ((Finset.lt_inf'_iff hs_ne).2 fun z _ ↦ (hsat z).1.eta_pos)
  have hθ_ge_half : 1 / 2 ≤ θ_max := le_max_left _ _
  have hθ_pos : 0 < θ_max := by linarith
  have hθ_lt_one : θ_max < 1 :=
    max_lt (by norm_num) ((Finset.sup'_lt_iff hs_ne).2 fun z _ ↦ (hθ_mem z).2)
  let A : ℝ := s.sup' hs_ne fun z ↦ c_z z
  have hA_pos : 0 < A := by
    obtain ⟨z₀, hz₀⟩ := hs_ne
    exact (hc_pos z₀).trans_le (Finset.le_sup' (f := c_z) hz₀)
  let eCLM : (Fin (m * r + r * n) → ℝ) →L[ℝ] ONMFBlockSpace m r n :=
    (e : (Fin (m * r + r * n) → ℝ) →L[ℝ] ONMFBlockSpace m r n)
  let esCLM : ONMFBlockSpace m r n →L[ℝ] (Fin (m * r + r * n) → ℝ) :=
    (e.symm : ONMFBlockSpace m r n →L[ℝ] (Fin (m * r + r * n) → ℝ))
  let C_e : ℝ := max ‖eCLM‖ ‖esCLM‖ + 1
  have hCe_pos : 0 < C_e := by positivity
  let δ : ℝ := r₀ / (4 * C_e)
  have hδ_pos : 0 < δ := div_pos hr₀_pos (by positivity)
  let q : ℝ := 1 / θ_max
  have hq_gt_one : 1 < q := (one_lt_div hθ_pos).2 hθ_lt_one
  let σ_q : ℝ := (A * C_e) ^ q
  have hσq_pos : 0 < σ_q := Real.rpow_pos_of_pos (mul_pos hA_pos hCe_pos) q
  refine ⟨q, σ_q, δ, η₀, hq_gt_one, hσq_pos, hδ_pos, hη₀_pos, ?_⟩
  rw [satisfiesPaperKL_def]
  refine ⟨hΩ_comp, hconst, by linarith, hσq_pos, hδ_pos, hη₀_pos, ?_⟩
  intro w hw_dist hw_bot hw_top hw_gt hw_lt
  have hw_dom : w ∈ Optimization.productSet (onmfConstraintSet m r n) := by
    rw [onmfObj_def] at hw_bot hw_top
    exact (mem_dom_compositeObj_iff).1 ⟨hw_bot, hw_top⟩
  have hsub_ne : (VariationalAnalysis.limitingSubdiff (onmfObj m r n X lam) w).Nonempty := by
    have hcd : ContDiffAt ℝ 1 (fun u ↦ onmfF m r n X u + onmfPsi m r n lam u) w :=
      (((contDiff_onmfF m r n X).add (contDiff_onmfPsi m r n lam)).contDiffAt).of_le
        (by norm_num)
    have h0_norm : (0 : ONMFBlockSpace m r n →L[ℝ] ℝ) ∈
        VariationalAnalysis.frechetSubdiff
          (Optimization.erealIndicator (Optimization.productSet (onmfConstraintSet m r n))) w := by
      rw [VariationalAnalysis.mem_frechetSubdiff_iff_exists_pos,
        Optimization.erealIndicator_of_mem hw_dom]
      refine ⟨EReal.zero_ne_bot, EReal.zero_ne_top, fun ε' _ ↦ ⟨1, zero_lt_one, fun u _ ↦ ?_⟩⟩
      by_cases hu : u ∈ Optimization.productSet (onmfConstraintSet m r n)
      · rw [Optimization.erealIndicator_of_mem hu, EReal.toReal_zero, zero_apply,
          add_zero, zero_sub, ← EReal.coe_zero, EReal.coe_le_coe_iff, neg_nonpos]
        exact mul_nonneg (by positivity) (norm_nonneg _)
      · rw [Optimization.erealIndicator_of_notMem hu]; exact le_top
    have hcomp : onmfObj m r n X lam = fun u ↦
        Optimization.erealIndicator (Optimization.productSet (onmfConstraintSet m r n)) u +
          ((onmfF m r n X u + onmfPsi m r n lam u : ℝ) : EReal) := by
      ext u; rw [onmfObj_def, compositeObj_def, EReal.coe_add, add_comm]
    have hsum_mem : fderiv ℝ (fun u ↦ onmfF m r n X u + onmfPsi m r n lam u) w ∈
        VariationalAnalysis.limitingSubdiff (onmfObj m r n X lam) w := by
      rw [hcomp, VariationalAnalysis.mem_limitingSubdiff_add_coe_iff_of_contDiffAt hcd, sub_self]
      exact VariationalAnalysis.frechetSubdiff_subset_limitingSubdiff _ w h0_norm
    exact ⟨_, hsum_mem⟩
  obtain ⟨u, huΩ, hwu⟩ := (Metric.infDist_lt_iff hΩ_ne).1
    (hw_dist.trans_lt (lt_two_mul_self hδ_pos))
  obtain ⟨z, hzs, huz⟩ := Set.mem_iUnion₂.1 (hs_cover ⟨u, huΩ, rfl⟩)
  have hy_ball : e.symm w ∈ Metric.ball (e.symm z.1) (r_z z) := by
    rw [Metric.mem_ball] at huz ⊢
    have hdist_w : dist (e.symm w) (e.symm u) ≤ C_e * dist w u := by
      rw [dist_eq_norm, dist_eq_norm, ← map_sub]
      calc ‖esCLM (w - u)‖ ≤ ‖esCLM‖ * ‖w - u‖ := esCLM.le_opNorm _
        _ ≤ C_e * ‖w - u‖ :=
            mul_le_mul_of_nonneg_right (by dsimp [C_e]; linarith [le_max_right ‖eCLM‖ ‖esCLM‖])
              (norm_nonneg _)
    have hwu_bound : C_e * dist w u < r₀ / 2 := by
      calc C_e * dist w u < C_e * (2 * δ) := mul_lt_mul_of_pos_left hwu hCe_pos
        _ = r₀ / 2 := by dsimp [δ]; field_simp [hCe_pos.ne']; ring
    have hr₀_le : r₀ ≤ r_z z / 2 := Finset.inf'_le (f := fun v ↦ r_z v / 2) hzs
    have htri : dist (e.symm w) (e.symm z.1) ≤
        dist (e.symm w) (e.symm u) + dist (e.symm u) (e.symm z.1) := dist_triangle _ _ _
    linarith
  set t : ℝ := (onmfObj m r n X lam w).toReal - FStar
  have ht_pos : 0 < t := sub_pos.2 hw_gt
  have ht_lt_η₀ : t < η₀ := by linarith
  have ht_lt_one : t < 1 := ht_lt_η₀.trans_le (min_le_left _ _)
  have ht_lt_ηz : t < η_z z :=
    ht_lt_η₀.trans_le ((min_le_right _ _).trans (Finset.inf'_le (f := η_z) hzs))
  have hξ_bound : ∀ ξ ∈ VariationalAnalysis.limitingSubdiff (onmfObj m r n X lam) w,
      1 ≤ (A * C_e) * t ^ (-θ_max) * ‖ξ‖ := by
    intro ξ hξ
    set ζ : (Fin (m * r + r * n) → ℝ) →L[ℝ] ℝ := ξ.comp eCLM
    have hζ_mem : ζ ∈ VariationalAnalysis.limitingSubdiff (onmfObj m r n X lam ∘ e) (e.symm w) :=
      (VariationalAnalysis.mem_limitingSubdiff_comp_continuousLinearEquiv e).2
        (by simpa [ζ, eCLM] using hξ)
    have hval_comp : ((onmfObj m r n X lam ∘ e) (e.symm w)).toReal ∈
        Set.Ioo FStar (FStar + η_z z) := by
      dsimp only [Function.comp_apply]
      rw [ContinuousLinearEquiv.apply_symm_apply]
      exact ⟨hw_gt, by linarith⟩
    have h1 := (hsat z).2 (e.symm w) hy_ball
      (by simpa [e] using hw_bot) (by simpa [e] using hw_top) hval_comp ζ hζ_mem
    dsimp only [Function.comp_apply] at h1
    rw [ContinuousLinearEquiv.apply_symm_apply,
      TauCeti.deriv_lojasiewiczProfile (hθ_mem z).2 ht_pos] at h1
    have hθ_le : θ_z z ≤ θ_max :=
      (Finset.le_sup' (f := θ_z) hzs).trans (le_max_right _ _)
    have hrpow_le : t ^ (-θ_z z) ≤ t ^ (-θ_max) :=
      Real.rpow_le_rpow_of_exponent_ge ht_pos ht_lt_one.le (by linarith)
    have hcoeff_le : c_z z ≤ A := Finset.le_sup' (f := c_z) hzs
    have hζ_norm : ‖ζ‖ ≤ C_e * ‖ξ‖ := by
      calc ‖ζ‖ ≤ ‖ξ‖ * ‖eCLM‖ := ξ.opNorm_comp_le _
        _ = ‖eCLM‖ * ‖ξ‖ := mul_comm _ _
        _ ≤ C_e * ‖ξ‖ :=
            mul_le_mul_of_nonneg_right (by dsimp [C_e]; linarith [le_max_left ‖eCLM‖ ‖esCLM‖])
              (norm_nonneg _)
    calc (1 : ℝ) ≤ c_z z * t ^ (-θ_z z) * ‖ζ‖ := h1
      _ ≤ A * t ^ (-θ_max) * (C_e * ‖ξ‖) := by gcongr
      _ = (A * C_e) * t ^ (-θ_max) * ‖ξ‖ := by ring
  have hdist_lb : ((A * C_e) * t ^ (-θ_max))⁻¹ ≤ subdiffDist (onmfObj m r n X lam) w := by
    rw [subdiffDist_def, Metric.le_infDist hsub_ne]
    intro ξ hξ
    rw [dist_zero_left]
    have hpos_fac : 0 < (A * C_e) * t ^ (-θ_max) :=
      mul_pos (mul_pos hA_pos hCe_pos) (Real.rpow_pos_of_pos ht_pos _)
    exact (inv_le_iff_one_le_mul₀' hpos_fac).2 (hξ_bound ξ hξ)
  have ht_rpow_le : t ^ θ_max ≤ (A * C_e) * subdiffDist (onmfObj m r n X lam) w := by
    have hpos_fac : 0 < (A * C_e) * t ^ (-θ_max) :=
      mul_pos (mul_pos hA_pos hCe_pos) (Real.rpow_pos_of_pos ht_pos _)
    have hmul := mul_le_mul_of_nonneg_left hdist_lb hpos_fac.le
    rw [mul_inv_cancel₀ hpos_fac.ne'] at hmul
    have hmul2 := mul_le_mul_of_nonneg_left hmul (Real.rpow_pos_of_pos ht_pos θ_max).le
    rw [mul_one, ← mul_assoc, ← mul_assoc, mul_comm (t ^ θ_max) (A * C_e), mul_assoc (A * C_e),
      ← Real.rpow_add ht_pos, add_neg_cancel, Real.rpow_zero, mul_one] at hmul2
    exact hmul2
  calc t = (t ^ θ_max) ^ q := by
        rw [← Real.rpow_mul ht_pos.le, show θ_max * q = 1 by dsimp [q]; field_simp [hθ_pos.ne'],
          Real.rpow_one]
    _ ≤ ((A * C_e) * subdiffDist (onmfObj m r n X lam) w) ^ q :=
        Real.rpow_le_rpow (Real.rpow_nonneg ht_pos.le _) ht_rpow_le (by linarith)
    _ = σ_q * subdiffDist (onmfObj m r n X lam) w ^ q :=
        Real.mul_rpow (mul_nonneg hA_pos.le hCe_pos.le) (subdiffDist_nonneg _ _)

/-- **ONMF Convergence Rates (Section IV + Theorem 3)**: for any bounded CPGD sequence
`z_k = (W_k, V_k)` generated on the shifted ONMF decomposition with `0 ≤ lam`, `0 < eta_min`, and
a global minimizer, `onmfObj m r n X lam` automatically satisfies the KL property on its cluster
set (`onmfObj_satisfiesPaperKL`), and `onmfF m r n X z_k + onmfPsi m r n lam z_k` converges
monotonically to a limit `F_lim` at the sublinear (`1 < q < 2`), linear (`q = 2`), or superlinear
(`q > 2`) rate of Theorem 3 (`cpgdSeq_kl_convergence_rates`, lines 380–398 of
`RCD_matrix_fact_cdc22_vers2.tex`). -/
theorem onmf_kl_convergence_rates {m r n : ℕ}
    (X : Matrix (Fin m) (Fin n) ℝ) {lam : ℝ} (hlam : 0 ≤ lam)
    (FStar : ℝ)
    (hmin : ∃ zStar ∈ Optimization.productSet (onmfConstraintSet m r n),
      onmfFShifted m r n X lam zStar + onmfPsiShifted m r n lam zStar = FStar ∧
      ∀ z ∈ Optimization.productSet (onmfConstraintSet m r n),
        FStar ≤ onmfFShifted m r n X lam z + onmfPsiShifted m r n lam z)
    {H_f_seq : ℕ → Fin 2 → ℝ} {z₀ : ONMFBlockSpace m r n}
    (hz₀ : z₀ ∈ Optimization.productSet (onmfConstraintSet m r n))
    (A2 : Assumption2 (onmfShiftedAssumption1 X hlam FStar hmin) H_f_seq z₀)
    {eta_min : ℝ} (heta : 0 < eta_min)
    (hHf : ∀ (k : ℕ) (i : Fin 2),
      let A1 := onmfShiftedAssumption1 X hlam FStar hmin
      (A1.L i (cpgdInnerState (onmfFShifted m r n X lam) (onmfPsiShifted m r n lam)
        (onmfConstraintSet m r n) A1.p A1.HPsi H_f_seq k i.1
        (cpgdSeq (onmfFShifted m r n X lam) (onmfPsiShifted m r n lam)
          (onmfConstraintSet m r n) A1.p A1.HPsi H_f_seq z₀ k)) + eta_min) / 2 ≤
        H_f_seq k i)
    {L : ℝ≥0}
    (hL : LipschitzOnWith L (gradient (onmfFShifted m r n X lam)) (Metric.closedBall 0 (2 * A2.R)))
    {L_psi_max : ℝ} (hLpsi_nn : 0 ≤ L_psi_max)
    (hLpsi : ∀ (i : Fin 2) (y : ONMFBlockSpace m r n), y ∈ Metric.closedBall 0 (2 * A2.R) →
      ∀ v : ONMFBlockSpace m r n,
        ‖blockProj (ONMFBlockFamily m r n) i
          (fderiv ℝ (gradient (onmfPsiShifted m r n lam)) y v)‖ ≤ L_psi_max * ‖v‖)
    {H_F_max : ℝ}
    (hHF_max : ∀ (k : ℕ) (i : Fin 2),
      let A1 := onmfShiftedAssumption1 X hlam FStar hmin
      let x_ki := cpgdInnerState (onmfFShifted m r n X lam) (onmfPsiShifted m r n lam)
        (onmfConstraintSet m r n) A1.p A1.HPsi H_f_seq k i.1
        (cpgdSeq (onmfFShifted m r n X lam) (onmfPsiShifted m r n lam)
          (onmfConstraintSet m r n) A1.p A1.HPsi H_f_seq z₀ k)
      adaptiveStepHF A1.p (A1.HPsi i) ‖x_ki‖ (H_f_seq k i)
        ‖blockProj (ONMFBlockFamily m r n) i
          (gradient (fun z ↦ onmfFShifted m r n X lam z + onmfPsiShifted m r n lam z) x_ki)‖ ≤
        H_F_max) :
    let A1 := onmfShiftedAssumption1 X hlam FStar hmin
    let x := cpgdSeq (onmfFShifted m r n X lam) (onmfPsiShifted m r n lam)
      (onmfConstraintSet m r n) A1.p A1.HPsi H_f_seq z₀
    let C := 4 * (2 : ℝ) * (L : ℝ) ^ 2 + 4 * (2 : ℝ) * L_psi_max ^ 2 + 2 * H_F_max ^ 2
    let D := eta_min / (2 * C)
    ∃ (F_lim q σ_q δ ε : ℝ) (K₀ : ℕ),
      1 < q ∧ 0 < σ_q ∧ 0 < δ ∧ 0 < ε ∧
      Tendsto (fun k ↦ onmfF m r n X (x k) + onmfPsi m r n lam (x k)) atTop (𝓝 F_lim) ∧
      ((∀ k : ℕ, Metric.infDist (x (k + 1)) (clusterSet x) ≤ δ ∧
        onmfF m r n X (x (k + 1)) + onmfPsi m r n lam (x (k + 1)) < F_lim + ε) → K₀ = 0) ∧
      (1 < q ∧ q < 2 → ∀ k : ℕ, K₀ ≤ k →
        onmfF m r n X (x k) + onmfPsi m r n lam (x k) - F_lim ≤
          (onmfF m r n X (x K₀) + onmfPsi m r n lam (x K₀) - F_lim) /
            (1 + ((2 - q) / 2) * ((k - K₀ : ℕ) : ℝ) *
              Real.log (1 + D * σ_q ^ (- (2 / q)) *
                (onmfF m r n X (x K₀) + onmfPsi m r n lam (x K₀) - F_lim) ^ ((2 - q) / q))) ^
              (q / (2 - q))) ∧
      (q = 2 → ∀ k : ℕ, K₀ ≤ k →
        onmfF m r n X (x k) + onmfPsi m r n lam (x k) - F_lim ≤
          (σ_q / (σ_q + D)) ^ (k - K₀) *
            (onmfF m r n X (x K₀) + onmfPsi m r n lam (x K₀) - F_lim)) ∧
      (2 < q → ∀ k : ℕ, K₀ < k → F_lim < onmfF m r n X (x k) + onmfPsi m r n lam (x k) →
        onmfF m r n X (x k) + onmfPsi m r n lam (x k) - F_lim ≤
          (onmfF m r n X (x (k - 1)) + onmfPsi m r n lam (x (k - 1)) - F_lim) /
            (1 + D * σ_q ^ (- (2 / q)) *
              (onmfF m r n X (x k) + onmfPsi m r n lam (x k) - F_lim) ^ ((2 - q) / q))) := by
  intro A1 x C D
  obtain ⟨hΩ_ne, hΩ_comp, ⟨F_lim, hv_tend, _, hconst_shift⟩, _⟩ :=
    clusterSet_cpgdSeq_properties A1 hz₀ A2 heta hHf
  have hobj_eq : compositeObj (onmfFShifted m r n X lam) (onmfPsiShifted m r n lam)
      (onmfConstraintSet m r n) = onmfObj m r n X lam := by
    ext u
    rw [onmfObj_def, compositeObj_def, compositeObj_def, onmfFShifted_add_onmfPsiShifted]
  have hconst : ∀ z ∈ clusterSet x, onmfObj m r n X lam z = (F_lim : EReal) := by
    intro z hz
    rw [← hobj_eq]
    exact (hconst_shift z hz).2.1
  obtain ⟨q, σ_q, δ, ε, hq, hσ, hδ, hε, hKL⟩ :=
    onmfObj_satisfiesPaperKL X lam hΩ_comp hΩ_ne hconst
  have hKL_shift : SatisfiesPaperKL
      (compositeObj (onmfFShifted m r n X lam) (onmfPsiShifted m r n lam)
        (onmfConstraintSet m r n)) (clusterSet x) F_lim q σ_q δ ε := by
    rwa [hobj_eq]
  obtain ⟨K₀, hK₀, h1, h2, h3⟩ :=
    cpgdSeq_kl_convergence_rates A1 hz₀ A2 heta hHf hL hLpsi_nn hLpsi hHF_max hv_tend hKL_shift
  have hv_tend' :
      Tendsto (fun k ↦ onmfF m r n X (x k) + onmfPsi m r n lam (x k)) atTop (𝓝 F_lim) := by
    simpa only [onmfFShifted_add_onmfPsiShifted] using hv_tend
  simp only [Nat.cast_ofNat, onmfFShifted_add_onmfPsiShifted] at hK₀ h1 h2 h3
  exact ⟨F_lim, q, σ_q, δ, ε, K₀, hq, hσ, hδ, hε, hv_tend', hK₀, h1, h2, h3⟩

/-- **Intended-domain joint non-vacuity witness** on `2 × 2` ONMF (`m = 2, r = 1, n = 2`) with
`X = !![1, 0; 0, 0]`, `lam = 1`, `W₀ = !![1; 0]`, `V₀ = !![1, 0]`: jointly satisfies
`Assumption1` (`onmfShiftedAssumption1`), `W₀ ∈ nonnegMatSet 2 1`,
`V₀ ∈ nonnegMatSet 1 2`, `onmfObj 2 1 2 X 1 z₀ = (0 : EReal)`, and `SatisfiesPaperKL`. -/
theorem onmf_joint_nonvacuity_witness :
    let X : Matrix (Fin 2) (Fin 2) ℝ :=
      Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (1 : ℝ) else 0
    let W₀ : Matrix (Fin 2) (Fin 1) ℝ :=
      Matrix.of fun i _ ↦ if i = 0 then (1 : ℝ) else 0
    let V₀ : Matrix (Fin 1) (Fin 2) ℝ :=
      Matrix.of fun _ j ↦ if j = 0 then (1 : ℝ) else 0
    let z₀ : ONMFBlockSpace 2 1 2 := onmfPair W₀ V₀
    Nonempty (Assumption1 (onmfFShifted 2 1 2 X 1) (onmfPsiShifted 2 1 2 1)
        (onmfConstraintSet 2 1 2)) ∧
      W₀ ∈ nonnegMatSet 2 1 ∧
      V₀ ∈ nonnegMatSet 1 2 ∧
      onmfObj 2 1 2 X 1 z₀ = (0 : EReal) ∧
      ∃ q σ_q δ ε : ℝ, 1 < q ∧ 0 < σ_q ∧ 0 < δ ∧ 0 < ε ∧
        SatisfiesPaperKL (onmfObj 2 1 2 X 1) {z₀} 0 q σ_q δ ε := by
  intro X W₀ V₀ z₀
  have hW₀ : W₀ ∈ nonnegMatSet 2 1 := by
    rw [mem_nonnegMatSet_iff]
    intro i j; dsimp [W₀]; split_ifs <;> norm_num
  have hV₀ : V₀ ∈ nonnegMatSet 1 2 := by
    rw [mem_nonnegMatSet_iff]
    intro i j; dsimp [V₀]; split_ifs <;> norm_num
  have hz₀_mem : z₀ ∈ Optimization.productSet (onmfConstraintSet 2 1 2) := by
    rw [mem_productSet_onmfConstraintSet_iff]
    exact ⟨by simpa [z₀] using hW₀, by simpa [z₀] using hV₀⟩
  have hWV : W₀ * V₀ = X := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [W₀, V₀, X, Matrix.mul_apply]
  have hVV : V₀ * V₀ᵀ = (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j
    fin_cases i; fin_cases j
    simp [V₀, Matrix.mul_apply]
  have hf0 : onmfF 2 1 2 X z₀ = 0 := by
    rw [onmfF_def, onmfW_onmfPair, onmfV_onmfPair, hWV, sub_self, norm_zero, sq, mul_zero, mul_zero]
  have hpsi0 : onmfPsi 2 1 2 1 z₀ = 0 := by
    rw [onmfPsi_def, onmfV_onmfPair, hVV, sub_self, norm_zero, sq, mul_zero, mul_zero]
  have hobj0 : onmfObj 2 1 2 X 1 z₀ = (0 : EReal) := by
    rw [onmfObj_def, compositeObj_of_mem hz₀_mem, hf0, hpsi0, add_zero, EReal.coe_zero]
  have hnonneg_all : ∀ z : ONMFBlockSpace 2 1 2,
      0 ≤ onmfFShifted 2 1 2 X 1 z + onmfPsiShifted 2 1 2 1 z := by
    intro z
    rw [onmfFShifted_add_onmfPsiShifted, onmfF_def, onmfPsi_def]
    positivity
  have hmin : ∃ zStar ∈ Optimization.productSet (onmfConstraintSet 2 1 2),
      onmfFShifted 2 1 2 X 1 zStar + onmfPsiShifted 2 1 2 1 zStar = 0 ∧
      ∀ z ∈ Optimization.productSet (onmfConstraintSet 2 1 2),
        0 ≤ onmfFShifted 2 1 2 X 1 z + onmfPsiShifted 2 1 2 1 z := by
    refine ⟨z₀, hz₀_mem, ?_, fun z _ ↦ hnonneg_all z⟩
    rw [onmfFShifted_add_onmfPsiShifted, hf0, hpsi0, add_zero]
  have hass1 : Assumption1 (onmfFShifted 2 1 2 X 1) (onmfPsiShifted 2 1 2 1)
      (onmfConstraintSet 2 1 2) :=
    onmfShiftedAssumption1 X zero_le_one 0 hmin
  have hkl := onmfObj_satisfiesPaperKL X 1 isCompact_singleton (singleton_nonempty z₀)
    (fun z hz ↦ by rw [mem_singleton_iff.1 hz, hobj0, EReal.coe_zero])
  exact ⟨⟨hass1⟩, hW₀, hV₀, hobj0, hkl⟩

end SemialgebraicKLAndWitness

end Papers.arxiv_2504_00770
