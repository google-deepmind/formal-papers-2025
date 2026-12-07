module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Frank E. Curtis, Shima Dezfulian, Andreas
   Waechter, "An interior-point algorithm for continuous nonlinearly constrained optimization
   with noisy function and derivative evaluations", arXiv:2502.11302 (v1),
   https://arxiv.org/abs/2502.11302, DOI: https://doi.org/10.1007/s10107-026-02433-2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_11302.Algorithm

import PaperLib.Analysis.Matrix.SqrtPerturbation

/-!
# Iteration Error Bounds, Gram Perturbation, and Cauchy Decrease for `arxiv-2502.11302`

Formalizes the iteration error quantities, Gram/Jacobian-product perturbation bounds, and
noiseless Cauchy decrease lower bound from Section 4.3 of Curtis, Dezfulian, and Wächter
(*An Interior-Point Algorithm for Continuous Nonlinearly Constrained Optimization with Noisy
Function and Derivative Evaluations*):

1. **Iteration error quantities (`(11)`, `(27)`)**: `epskv`, `epsku`,
   `epskd`, `epsktau`, `epskf`, `epskg`, `epskc`, `epskJ`, `epsk`, together with `_def` lemmas,
   `epskd_eq_epskv_add_epsku`, `AssumptionErr0` bounds, `epsktau_le_tau0`, `epsk_pos`, and
   `epsC_le_epsk`.
2. **Gram & constraint-gradient perturbation (`Lemma 4.2` and
   `body.tex:245`)**: `Eq. (28a)`, `Eq. (28b)`, `Eq. (28c)` (via
   `Matrix.norm_cfcSqrt_mul_transpose_sub_le`), `Eq. (28d)`, and the uniform `body.tex:245`
   infeasibility-gradient error bound under `AssumptionErr0` + `AssumptionSBounded`.
3. **Noiseless Cauchy decrease (`Lemma 4.4`)**: `xiOne` with `_def`,
   nonnegativity, strict positivity for nonzero Jacobians, upper-norm lower bound, and
   `prelim_cauchy_det` / `prelim_cauchy_det_one`.

## Main declarations

- Error quantities: `epskv`, `epsku`, `epskd`, `epsktau`, `epskf`, `epskg`, `epskc`, `epskJ`,
  `epsk`, `epskd_eq_epskv_add_epsku`, `abs_epskf_le`, `norm_epskg_le`, `norm_epskc_le`,
  `l2_opNorm_epskJ_le`, `epsktau_le_tau0`, `epsk_pos`, `epsC_le_epsk`.
- Gram & gradient perturbation: `l2_opNorm_barrierJac_transpose_mul_sub_le`,
  `l2_opNorm_barrierJac_mul_transpose_sub_le`,
  `l2_opNorm_cfcSqrt_barrierJac_mul_transpose_sub_le`,
  `norm_barrierJac_transpose_barrierCon_sub_le`,
  `norm_barrierJac_transpose_barrierCon_sub_le_of_bounds`,
  `exists_norm_barrierJac_transpose_barrierCon_sub_le`.
- Cauchy decrease: `xiOne`, `xiOne_nonneg`, `xiOne_pos_of_ne_zero`, `le_xiOne_of_norm_le`,
  `prelim_cauchy_det`, `prelim_cauchy_det_one`.

## Source correspondence

* `body.tex`:
  - `body.tex:194, 334-337`, `(11)`, `(27)`: Section 1.
  - `body.tex:245`, `Lemma 4.2` (`(28a)`–
    `(28d)`, `body.tex:341-363`): Section 2.
  - `Lemma 4.4` (`(29)`, `body.tex:380-405`):
    Section 3.

## Formalization notes

* `Assumption 4.1` is stated in `body.tex:342, 381`
  (`Lemma 4.2`, `Lemma 4.4`), yet neither result depends on `W_k`,
  `d_k`, or `u_k`; we generalize away the unused `AssumptionBounded` hypothesis.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

/-! ### 1. Iteration Error Quantities (`(11)`, `(27)`) -/

section IterationErrors

variable {n q : ℕ}

/-- Normal-step discrepancy `ε_k^v = v_k - v̄_k`. -/
def epskv (vSeq vBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin q) := vSeq k - vBarSeq k

/-- Tangential-step discrepancy `ε_k^u = u_k - ū_k`. -/
def epsku (uSeq uBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin q) := uSeq k - uBarSeq k

/-- Full-step discrepancy `ε_k^d = d_k - d̄_k`. -/
def epskd (dSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin q) := dSeq k - dBarSeq k

/-- Merit-parameter discrepancy `ε_k^τ = τ_k - τ̄_k`. -/
def epsktau (tauSeq tauBarSeq : ℕ → ℝ) (k : ℕ) : ℝ := tauSeq k - tauBarSeq k

/-- Barrier-objective evaluation error `ε_{f,k} = f_k - f̄_k`. -/
def epskf (P : NlpProblem n q) (O : NoisyOracle n q) (μ : ℝ)
    (zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (k : ℕ) : ℝ :=
  O.barrierObj μ (zSeq k) - P.trueBarrierObj μ (zSeq k)

/-- Barrier-gradient evaluation error `ε_{g,k} = g_k - ḡ_k`. -/
def epskg (P : NlpProblem n q) (O : NoisyOracle n q) (μ : ℝ)
    (zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (k : ℕ) :
    EuclideanSpace ℝ (Fin n ⊕ Fin q) :=
  O.barrierGrad μ (zSeq k) - P.trueBarrierGrad μ (zSeq k)

/-- Barrier-constraint evaluation error `ε_{c,k} = c_k - c̄_k`. -/
def epskc (P : NlpProblem n q) (O : NoisyOracle n q)
    (zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (k : ℕ) : EuclideanSpace ℝ (Fin q) :=
  O.barrierCon (zSeq k) - P.trueBarrierCon (zSeq k)

/-- Barrier-Jacobian evaluation error `ε_{J,k} = J_k - J̄_k`. -/
def epskJ (P : NlpProblem n q) (O : NoisyOracle n q)
    (zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (k : ℕ) : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ :=
  O.barrierJac (zSeq k) - P.trueBarrierJac (zSeq k)

/-- Combined merit noise threshold `ε_k = τ_k ε_f + ε_c`. -/
def epsk (ε : NoiseBounds) (tauSeq : ℕ → ℝ) (k : ℕ) : ℝ := tauSeq k * ε.epsF + ε.epsC

theorem epskv_def (vSeq vBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (k : ℕ) :
    epskv vSeq vBarSeq k = vSeq k - vBarSeq k := by rfl
theorem epsku_def (uSeq uBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (k : ℕ) :
    epsku uSeq uBarSeq k = uSeq k - uBarSeq k := by rfl
theorem epskd_def (dSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (k : ℕ) :
    epskd dSeq dBarSeq k = dSeq k - dBarSeq k := by rfl
theorem epsktau_def (tauSeq tauBarSeq : ℕ → ℝ) (k : ℕ) :
    epsktau tauSeq tauBarSeq k = tauSeq k - tauBarSeq k := by rfl
theorem epskf_def (P : NlpProblem n q) (O : NoisyOracle n q) (μ : ℝ)
    (zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (k : ℕ) :
    epskf P O μ zSeq k = O.barrierObj μ (zSeq k) - P.trueBarrierObj μ (zSeq k) := by rfl
theorem epskg_def (P : NlpProblem n q) (O : NoisyOracle n q) (μ : ℝ)
    (zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (k : ℕ) :
    epskg P O μ zSeq k = O.barrierGrad μ (zSeq k) - P.trueBarrierGrad μ (zSeq k) := by rfl
theorem epskc_def (P : NlpProblem n q) (O : NoisyOracle n q)
    (zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (k : ℕ) :
    epskc P O zSeq k = O.barrierCon (zSeq k) - P.trueBarrierCon (zSeq k) := by rfl
theorem epskJ_def (P : NlpProblem n q) (O : NoisyOracle n q)
    (zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)) (k : ℕ) :
    epskJ P O zSeq k = O.barrierJac (zSeq k) - P.trueBarrierJac (zSeq k) := by rfl
theorem epsk_def (ε : NoiseBounds) (tauSeq : ℕ → ℝ) (k : ℕ) :
    epsk ε tauSeq k = tauSeq k * ε.epsF + ε.epsC := by rfl

/-- Step-error decomposition `ε_k^d = ε_k^v + ε_k^u`. -/
theorem epskd_eq_epskv_add_epsku
    {vSeq uSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)} {k : ℕ}
    (hu : uSeq k = tangStep (dSeq k) (vSeq k))
    (huBar : uBarSeq k = tangStep (dBarSeq k) (vBarSeq k)) :
    epskd dSeq dBarSeq k = epskv vSeq vBarSeq k + epsku uSeq uBarSeq k := by
  rw [epskd_def, epskv_def, epsku_def, hu, huBar, tangStep_def, tangStep_def]; abel

/-- Objective-noise bound `|ε_{f,k}| ≤ ε_f` under `AssumptionErr0`. -/
theorem abs_epskf_le {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds}
    {X : Set (EuclideanSpace ℝ (Fin n))} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hErr : AssumptionErr0 P O ε X xSeq) (μ : ℝ)
    {zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)} {k : ℕ} (hx : primalX (zSeq k) ∈ X) :
    |epskf P O μ zSeq k| ≤ ε.epsF := by
  rw [epskf_def, abs_sub_comm]; exact hErr.barrierObj_error_le μ hx

/-- Gradient-noise bound `‖ε_{g,k}‖ ≤ ε_g` under `AssumptionErr0`. -/
theorem norm_epskg_le {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds}
    {X : Set (EuclideanSpace ℝ (Fin n))} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hErr : AssumptionErr0 P O ε X xSeq) (μ : ℝ)
    {zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)} {k : ℕ} (hx : primalX (zSeq k) ∈ X) :
    ‖epskg P O μ zSeq k‖ ≤ ε.epsG := by
  rw [epskg_def, norm_sub_rev]; exact hErr.barrierGrad_error_le μ hx

/-- Constraint-noise bound `‖ε_{c,k}‖ ≤ ε_c` under `AssumptionErr0`. -/
theorem norm_epskc_le {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds}
    {X : Set (EuclideanSpace ℝ (Fin n))} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hErr : AssumptionErr0 P O ε X xSeq)
    {zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)} {k : ℕ} (hx : primalX (zSeq k) ∈ X) :
    ‖epskc P O zSeq k‖ ≤ ε.epsC := by
  rw [epskc_def, norm_sub_rev]; exact hErr.barrierCon_error_le hx

/-- Jacobian-noise bound `‖ε_{J,k}‖ ≤ ε_J` under `AssumptionErr0`. -/
theorem l2_opNorm_epskJ_le {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds}
    {X : Set (EuclideanSpace ℝ (Fin n))} {xSeq : ℕ → EuclideanSpace ℝ (Fin n)}
    (hErr : AssumptionErr0 P O ε X xSeq)
    {zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)} {k : ℕ} (hx : primalX (zSeq k) ∈ X) :
    ‖epskJ P O zSeq k‖ ≤ ε.epsJ := by
  rw [epskJ_def, norm_sub_rev]; exact hErr.barrierJac_error_le hx

/-- Merit-parameter discrepancy bound `ε_k^τ ≤ τ_0`. -/
theorem epsktau_le_tau0 {P : NlpProblem n q} {O : NoisyOracle n q} {ε : NoiseBounds}
    {p : AlgoParams} {μ : ℝ} {y0 : EuclideanSpace ℝ (Fin q)}
    {zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    {WSeq : ℕ → Matrix (Fin n ⊕ Fin q) (Fin n ⊕ Fin q) ℝ}
    {ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin q)}
    {tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ}
    (hRun : IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
      vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq) (k : ℕ) :
    epsktau tauSeq tauBarSeq k ≤ tauSeq 0 := by
  rw [epsktau_def]; linarith only [hRun.tauSeq_le_tau0 k, hRun.tauBarSeq_nonneg k]

/-- Strict positivity `0 < ε_k` whenever `ε.IsPos` and `0 ≤ τ_k`. -/
theorem epsk_pos {ε : NoiseBounds} (hε : ε.IsPos) {tauSeq : ℕ → ℝ} {k : ℕ}
    (hτ : 0 ≤ tauSeq k) : 0 < epsk ε tauSeq k := by
  rw [epsk_def]; exact add_pos_of_nonneg_of_pos (mul_nonneg hτ hε.1.le) hε.2.2.1

/-- Lower bound `ε_c ≤ ε_k` whenever `ε.IsPos` and `0 ≤ τ_k`. -/
theorem epsC_le_epsk {ε : NoiseBounds} (hε : ε.IsPos) {tauSeq : ℕ → ℝ} {k : ℕ}
    (hτ : 0 ≤ tauSeq k) : ε.epsC ≤ epsk ε tauSeq k := by
  rw [epsk_def]; exact le_add_of_nonneg_left (mul_nonneg hτ hε.1.le)

end IterationErrors

/-! ### 2. `Lemma 4.2` and `body.tex:245` -/

section GramAndGradientPerturbation

private lemma l2_opNorm_transpose_eq {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (A : Matrix m p ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

private lemma toEuclideanLin_sub_apply {m p : Type*} [Fintype p] [DecidableEq p]
    (A B : Matrix m p ℝ) (x : EuclideanSpace ℝ p) :
    (A - B).toEuclideanLin x = A.toEuclideanLin x - B.toEuclideanLin x := by
  ext i; change ((A - B) *ᵥ x.ofLp) i = (A *ᵥ x.ofLp) i - (B *ᵥ x.ofLp) i
  rw [Matrix.sub_mulVec, Pi.sub_apply]

private lemma toEuclideanLin_mul_apply {m k p : Type*} [Fintype k] [DecidableEq k]
    [Fintype p] [DecidableEq p] (A : Matrix m k ℝ) (B : Matrix k p ℝ) (x : EuclideanSpace ℝ p) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i; change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i; rw [Matrix.mulVec_mulVec]

private lemma rect_l2_opNorm_mul_le {m r p : Type*} [Fintype m] [Fintype r] [DecidableEq r]
    [Fintype p] [DecidableEq p] (A : Matrix m r ℝ) (B : Matrix r p ℝ) :
    ‖A * B‖ ≤ ‖A‖ * ‖B‖ := by
  classical
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  simp only [LinearEquiv.trans_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    fun x ↦ ?_
  have hAB := toEuclideanLin_mul_apply A B x
  calc ‖(LinearMap.toContinuousLinearMap (A * B).toEuclideanLin) x‖
      = ‖(LinearMap.toContinuousLinearMap A.toEuclideanLin)
          ((LinearMap.toContinuousLinearMap B.toEuclideanLin) x)‖ := by
        simp only [LinearMap.coe_toContinuousLinearMap', hAB]
    _ ≤ ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖ *
          ‖(LinearMap.toContinuousLinearMap B.toEuclideanLin) x‖ :=
        ContinuousLinearMap.le_opNorm _ _
    _ ≤ ‖LinearMap.toContinuousLinearMap A.toEuclideanLin‖ *
          (‖LinearMap.toContinuousLinearMap B.toEuclideanLin‖ * ‖x‖) :=
        mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm _ _) (norm_nonneg _)
    _ = _ := by ring

private lemma gram_transpose_mul_sub_le {m p : Type*} [Fintype m] [Fintype p] [DecidableEq p]
    (A B : Matrix m p ℝ) {δ M : ℝ} (hdiff : ‖B - A‖ ≤ δ) (hB : ‖B‖ ≤ M) :
    ‖Aᵀ * A - Bᵀ * B‖ ≤ δ * (δ + 2 * M) := by
  classical
  have hAB : ‖A - B‖ ≤ δ := by rwa [norm_sub_rev]
  have hAle : ‖A‖ ≤ δ + M := by linarith only [norm_le_norm_sub_add A B, hAB, hB]
  have hsplit : Aᵀ * A - Bᵀ * B = Aᵀ * (A - B) + (A - B)ᵀ * B := by
    rw [Matrix.mul_sub, Matrix.transpose_sub, Matrix.sub_mul]; abel
  calc ‖Aᵀ * A - Bᵀ * B‖ = ‖Aᵀ * (A - B) + (A - B)ᵀ * B‖ := by rw [hsplit]
    _ ≤ ‖Aᵀ * (A - B)‖ + ‖(A - B)ᵀ * B‖ := norm_add_le _ _
    _ ≤ ‖Aᵀ‖ * ‖A - B‖ + ‖(A - B)ᵀ‖ * ‖B‖ :=
        add_le_add (rect_l2_opNorm_mul_le _ _) (rect_l2_opNorm_mul_le _ _)
    _ = ‖A‖ * ‖A - B‖ + ‖A - B‖ * ‖B‖ := by
        rw [l2_opNorm_transpose_eq, l2_opNorm_transpose_eq]
    _ ≤ (δ + M) * δ + δ * M :=
        add_le_add (mul_le_mul hAle hAB (norm_nonneg _) ((norm_nonneg A).trans hAle))
          (mul_le_mul hAB hB (norm_nonneg _) ((norm_nonneg _).trans hAB))
    _ = δ * (δ + 2 * M) := by ring

private lemma gram_mul_transpose_sub_le {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (A B : Matrix m p ℝ) {δ M : ℝ}
    (hdiff : ‖B - A‖ ≤ δ) (hB : ‖B‖ ≤ M) : ‖A * Aᵀ - B * Bᵀ‖ ≤ δ * (δ + 2 * M) := by
  simpa only [Matrix.transpose_transpose] using
    gram_transpose_mul_sub_le Aᵀ Bᵀ (by rwa [← Matrix.transpose_sub, l2_opNorm_transpose_eq])
      (by rwa [l2_opNorm_transpose_eq])

private lemma jac_transpose_con_sub_le {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (JBar J : Matrix m p ℝ) (cBar c : EuclideanSpace ℝ m)
    {MJ MC δJ δC : ℝ} (hJ : ‖JBar‖ ≤ MJ) (hc : ‖cBar‖ ≤ MC)
    (hJdiff : ‖JBar - J‖ ≤ δJ) (hcdiff : ‖cBar - c‖ ≤ δC) :
    ‖JBarᵀ.toEuclideanLin cBar - Jᵀ.toEuclideanLin c‖ ≤ MJ * δC + (MC + δC) * δJ := by
  have hcle : ‖c‖ ≤ MC + δC := by
    have h := norm_le_norm_sub_add c cBar; rw [norm_sub_rev] at h; linarith only [h, hcdiff, hc]
  have hsplit : JBarᵀ.toEuclideanLin cBar - Jᵀ.toEuclideanLin c =
      JBarᵀ.toEuclideanLin (cBar - c) + (JBar - J)ᵀ.toEuclideanLin c := by
    rw [map_sub, Matrix.transpose_sub, toEuclideanLin_sub_apply]; abel
  calc ‖JBarᵀ.toEuclideanLin cBar - Jᵀ.toEuclideanLin c‖
      = ‖JBarᵀ.toEuclideanLin (cBar - c) + (JBar - J)ᵀ.toEuclideanLin c‖ := by rw [hsplit]
    _ ≤ ‖JBarᵀ.toEuclideanLin (cBar - c)‖ + ‖(JBar - J)ᵀ.toEuclideanLin c‖ := norm_add_le _ _
    _ ≤ ‖JBarᵀ‖ * ‖cBar - c‖ + ‖(JBar - J)ᵀ‖ * ‖c‖ :=
        add_le_add (Matrix.l2_opNorm_mulVec JBarᵀ (cBar - c))
          (Matrix.l2_opNorm_mulVec (JBar - J)ᵀ c)
    _ = ‖JBar‖ * ‖cBar - c‖ + ‖JBar - J‖ * ‖c‖ := by
        rw [l2_opNorm_transpose_eq, l2_opNorm_transpose_eq]
    _ ≤ MJ * δC + δJ * (MC + δC) :=
        add_le_add (mul_le_mul hJ hcdiff (norm_nonneg _) ((norm_nonneg JBar).trans hJ))
          (mul_le_mul hJdiff hcle (norm_nonneg _) ((norm_nonneg _).trans hJdiff))
    _ = MJ * δC + (MC + δC) * δJ := by ring

variable {n q : ℕ}

/-- Source-Gram perturbation bound: `‖J_kᵀ J_k - J̄_kᵀ J̄_k‖ ≤ ε_J (ε_J + 2 ‖J̄_k‖)`. -/
theorem l2_opNorm_barrierJac_transpose_mul_sub_le {P : NlpProblem n q} {O : NoisyOracle n q}
    {ε : NoiseBounds} {X : Set (EuclideanSpace ℝ (Fin n))}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hErr : AssumptionErr0 P O ε X xSeq)
    {zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)} {k : ℕ} (hx : primalX (zSeq k) ∈ X) :
    ‖(O.barrierJac (zSeq k))ᵀ * O.barrierJac (zSeq k) -
        (P.trueBarrierJac (zSeq k))ᵀ * P.trueBarrierJac (zSeq k)‖ ≤
      ε.epsJ * (ε.epsJ + 2 * ‖P.trueBarrierJac (zSeq k)‖) :=
  gram_transpose_mul_sub_le (O.barrierJac (zSeq k)) (P.trueBarrierJac (zSeq k))
    (hErr.barrierJac_error_le hx) le_rfl

/-- Target-Gram perturbation bound: `‖J_k J_kᵀ - J̄_k J̄_kᵀ‖ ≤ ε_J (ε_J + 2 ‖J̄_k‖)`. -/
theorem l2_opNorm_barrierJac_mul_transpose_sub_le {P : NlpProblem n q} {O : NoisyOracle n q}
    {ε : NoiseBounds} {X : Set (EuclideanSpace ℝ (Fin n))}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hErr : AssumptionErr0 P O ε X xSeq)
    {zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)} {k : ℕ} (hx : primalX (zSeq k) ∈ X) :
    ‖O.barrierJac (zSeq k) * (O.barrierJac (zSeq k))ᵀ -
        P.trueBarrierJac (zSeq k) * (P.trueBarrierJac (zSeq k))ᵀ‖ ≤
      ε.epsJ * (ε.epsJ + 2 * ‖P.trueBarrierJac (zSeq k)‖) :=
  gram_mul_transpose_sub_le (O.barrierJac (zSeq k)) (P.trueBarrierJac (zSeq k))
    (hErr.barrierJac_error_le hx) le_rfl

/-- Gram square-root perturbation bound:
`‖(J_k J_kᵀ)^{1/2} - (J̄_k J̄_kᵀ)^{1/2}‖ ≤ √(ε_J (ε_J + 2 ‖J̄_k‖))`. -/
theorem l2_opNorm_cfcSqrt_barrierJac_mul_transpose_sub_le {P : NlpProblem n q}
    {O : NoisyOracle n q} {ε : NoiseBounds} {X : Set (EuclideanSpace ℝ (Fin n))}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hErr : AssumptionErr0 P O ε X xSeq)
    {zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)} {k : ℕ} (hx : primalX (zSeq k) ∈ X) :
    ‖CFC.sqrt (O.barrierJac (zSeq k) * (O.barrierJac (zSeq k))ᵀ) -
        CFC.sqrt (P.trueBarrierJac (zSeq k) * (P.trueBarrierJac (zSeq k))ᵀ)‖ ≤
      Real.sqrt (ε.epsJ * (ε.epsJ + 2 * ‖P.trueBarrierJac (zSeq k)‖)) := by
  have hJdiff : ‖O.barrierJac (zSeq k) - P.trueBarrierJac (zSeq k)‖ ≤ ε.epsJ := by
    rw [norm_sub_rev]; exact hErr.barrierJac_error_le hx
  refine (Matrix.norm_cfcSqrt_mul_transpose_sub_le (O.barrierJac (zSeq k))
    (P.trueBarrierJac (zSeq k))).trans (Real.sqrt_le_sqrt ?_)
  exact mul_le_mul hJdiff (add_le_add hJdiff le_rfl) (by positivity) hErr.pos_noise.2.2.2.le

/-- Constraint-gradient perturbation bound:
`‖J̄_kᵀ c̄_k - J_kᵀ c_k‖ ≤ ‖J̄_k‖ ε_c + (‖c̄_k‖ + ε_c) ε_J`. -/
theorem norm_barrierJac_transpose_barrierCon_sub_le {P : NlpProblem n q} {O : NoisyOracle n q}
    {ε : NoiseBounds} {X : Set (EuclideanSpace ℝ (Fin n))}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hErr : AssumptionErr0 P O ε X xSeq)
    {zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)} {k : ℕ} (hx : primalX (zSeq k) ∈ X) :
    ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k)) -
        (O.barrierJac (zSeq k))ᵀ.toEuclideanLin (O.barrierCon (zSeq k))‖ ≤
      ‖P.trueBarrierJac (zSeq k)‖ * ε.epsC +
        (‖P.trueBarrierCon (zSeq k)‖ + ε.epsC) * ε.epsJ :=
  jac_transpose_con_sub_le (P.trueBarrierJac (zSeq k)) (O.barrierJac (zSeq k))
    (P.trueBarrierCon (zSeq k)) (O.barrierCon (zSeq k)) le_rfl le_rfl
    (hErr.barrierJac_error_le hx) (hErr.barrierCon_error_le hx)

/-- Uniform finite-termination infeasibility-gradient error bound for explicit domain bounds
`cISup`, `sSup`, and `JSup`. -/
theorem norm_barrierJac_transpose_barrierCon_sub_le_of_bounds {P : NlpProblem n q}
    {O : NoisyOracle n q} {ε : NoiseBounds} {X : Set (EuclideanSpace ℝ (Fin n))}
    {xSeq : ℕ → EuclideanSpace ℝ (Fin n)} (hErr : AssumptionErr0 P O ε X xSeq)
    {zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)} {cISup sSup JSup : ℝ}
    (hcI : ∀ x ∈ X, ‖P.cBarI x‖ ≤ cISup) (hs : ∀ k, ‖primalS (zSeq k)‖ ≤ sSup)
    (hJ : ∀ k, ‖P.trueBarrierJac (zSeq k)‖ ≤ JSup) {k : ℕ} (hx : primalX (zSeq k) ∈ X) :
    ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k)) -
        (O.barrierJac (zSeq k))ᵀ.toEuclideanLin (O.barrierCon (zSeq k))‖ ≤
      JSup * ε.epsC + (cISup + sSup + ε.epsC) * ε.epsJ := by
  have hcBar : ‖P.trueBarrierCon (zSeq k)‖ ≤ cISup + sSup := by
    rw [NlpProblem.trueBarrierCon_def]
    exact (norm_add_le _ _).trans (add_le_add (hcI _ hx) (hs k))
  exact jac_transpose_con_sub_le (P.trueBarrierJac (zSeq k)) (O.barrierJac (zSeq k))
    (P.trueBarrierCon (zSeq k)) (O.barrierCon (zSeq k)) (hJ k) hcBar
    (hErr.barrierJac_error_le hx) (hErr.barrierCon_error_le hx)

/-- Uniform `O(ε_c + ε_J)` infeasibility-gradient error bound under `AssumptionErr0` and
`AssumptionSBounded`. -/
theorem exists_norm_barrierJac_transpose_barrierCon_sub_le {P : NlpProblem n q}
    {O : NoisyOracle n q} {ε : NoiseBounds} {X : Set (EuclideanSpace ℝ (Fin n))}
    {zSeq : ℕ → EuclideanSpace ℝ (Fin n ⊕ Fin q)}
    (hErr : AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)))
    (hS : AssumptionSBounded zSeq) :
    ∃ cISup sSup JSup : ℝ, 0 < cISup ∧ 0 < sSup ∧ 0 < JSup ∧ ∀ k,
      ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k)) -
          (O.barrierJac (zSeq k))ᵀ.toEuclideanLin (O.barrierCon (zSeq k))‖ ≤
        JSup * ε.epsC + (cISup + sSup + ε.epsC) * ε.epsJ := by
  obtain ⟨cISup, hcI_pos, hcI⟩ := hErr.bdd_cBarI
  obtain ⟨sSup, hs_pos, hs⟩ := (AssumptionSBounded.def zSeq).mp hS
  obtain ⟨_, JSup, _, hJ_pos, hBnd⟩ := trueGrad_trueJac_bdd_of_assumptionSBounded hErr hS 0
  exact ⟨cISup, sSup, JSup, hcI_pos, hs_pos, hJ_pos, fun k ↦
    norm_barrierJac_transpose_barrierCon_sub_le_of_bounds hErr hcI hs (fun j ↦ (hBnd j).2)
      (hErr.iter_mem k)⟩

end GramAndGradientPerturbation

/-! ### 3. Noiseless Cauchy Decrease Lower Bound (`Lemma 4.4`) -/

section CauchyDecreaseDet

variable {n q : ℕ}

/-- Cauchy decrease constant `ξ₁(J, ω, δ_v) = (1/2) δ_v min(‖Jᵀ J‖⁻¹, ω)`. -/
def xiOne {col : Type*} [Fintype col] [DecidableEq col] (J : Matrix (Fin q) col ℝ)
    (ω δv : ℝ) : ℝ := (1 / 2 : ℝ) * δv * min (‖Jᵀ * J‖⁻¹) ω

theorem xiOne_def {col : Type*} [Fintype col] [DecidableEq col] (J : Matrix (Fin q) col ℝ)
    (ω δv : ℝ) : xiOne J ω δv = (1 / 2 : ℝ) * δv * min (‖Jᵀ * J‖⁻¹) ω := by rfl

/-- Nonnegativity of `xiOne` when `0 ≤ ω` and `0 ≤ δ_v`. -/
theorem xiOne_nonneg {col : Type*} [Fintype col] [DecidableEq col] (J : Matrix (Fin q) col ℝ)
    {ω δv : ℝ} (hω : 0 ≤ ω) (hδ : 0 ≤ δv) : 0 ≤ xiOne J ω δv := by
  rw [xiOne_def]
  exact mul_nonneg (mul_nonneg (by positivity) hδ) (le_min (inv_nonneg.mpr (norm_nonneg _)) hω)

private lemma l2_opNorm_transpose_mul_self_eq_sq {m col : Type*} [Fintype m]
    [Fintype col] [DecidableEq col] (J : Matrix m col ℝ) : ‖Jᵀ * J‖ = ‖J‖ ^ 2 := by
  classical
  have h := Matrix.l2_opNorm_conjTranspose_mul_self J
  rw [Matrix.conjTranspose_eq_transpose_of_trivial] at h
  rw [sq, ← h]

/-- Strict positivity of `xiOne J ω δ_v` when `J ≠ 0`, `0 < ω`, and `0 < δ_v`
(guarding Mathlib's totalized `0⁻¹ = 0`). -/
theorem xiOne_pos_of_ne_zero {col : Type*} [Fintype col] [DecidableEq col]
    {J : Matrix (Fin q) col ℝ} (hJ : J ≠ 0) {ω δv : ℝ} (hω : 0 < ω) (hδ : 0 < δv) :
    0 < xiOne J ω δv := by
  rw [xiOne_def]
  have hgram : 0 < ‖Jᵀ * J‖ := by
    rw [l2_opNorm_transpose_mul_self_eq_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hJ)
  exact mul_pos (mul_pos (by positivity) hδ) (lt_min (inv_pos.mpr hgram) hω)

/-- Lower bound `(1/2) δ_v min((JSup^2)⁻¹, ω) ≤ xiOne J ω δ_v` when `J ≠ 0`, `‖J‖ ≤ JSup`,
and `0 ≤ δ_v` (requiring `J ≠ 0` to guard `0⁻¹ = 0`). -/
theorem le_xiOne_of_norm_le {col : Type*} [Fintype col] [DecidableEq col]
    {J : Matrix (Fin q) col ℝ} (hJ : J ≠ 0) {JSup : ℝ} (hnorm : ‖J‖ ≤ JSup) {ω δv : ℝ}
    (hδ : 0 ≤ δv) : (1 / 2 : ℝ) * δv * min ((JSup ^ 2)⁻¹) ω ≤ xiOne J ω δv := by
  rw [xiOne_def]
  have hgram : 0 < ‖Jᵀ * J‖ := by
    rw [l2_opNorm_transpose_mul_self_eq_sq]; exact sq_pos_of_pos (norm_pos_iff.mpr hJ)
  have hsq : ‖Jᵀ * J‖ ≤ JSup ^ 2 := by
    rw [l2_opNorm_transpose_mul_self_eq_sq]; exact pow_le_pow_left₀ (norm_nonneg _) hnorm 2
  exact mul_le_mul_of_nonneg_left (min_le_min_right ω (inv_anti₀ hgram hsq)) (by positivity)

/-- **Cauchy decrease lower bound**: for any normal trust-region step `v` and any `δ_v ∈ (0, 1]`,
`xiOne J ω δ_v * ‖Jᵀ c‖^2 ≤ ‖c‖ * (‖c‖ - ‖c + J v‖)`. -/
theorem prelim_cauchy_det {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {c : EuclideanSpace ℝ (Fin q)} {ω : ℝ} (hω : 0 < ω)
    {v : EuclideanSpace ℝ (Fin n ⊕ Fin q)} (hv : IsNormalTRStep J c ω v)
    {δv : ℝ} (hδ : δv ∈ Set.Ioc 0 1) :
    xiOne J ω δv * ‖Jᵀ.toEuclideanLin c‖ ^ 2 ≤ ‖c‖ * (‖c‖ - ‖c + J.toEuclideanLin v‖) := by
  by_cases hc : Jᵀ.toEuclideanLin c = 0
  · rw [hc, norm_zero, zero_pow two_ne_zero, mul_zero]
    exact mul_nonneg (norm_nonneg _) (hv.progress_nonneg hω.le)
  obtain ⟨_, _, _, _, _, hpb⟩ := hv.cauchy_decrease hω
  let a := ‖J.toEuclideanLin (Jᵀ.toEuclideanLin c)‖ ^ 2
  let b := ‖Jᵀ.toEuclideanLin c‖ ^ 2
  have hb_pos : 0 < b := sq_pos_of_pos (norm_pos_iff.mpr hc)
  have ha_le : a ≤ ‖Jᵀ * J‖ * b := by
    rw [l2_opNorm_transpose_mul_self_eq_sq, mul_comm]
    have hmul := Matrix.l2_opNorm_mulVec J (Jᵀ.toEuclideanLin c)
    calc a = ‖J.toEuclideanLin (Jᵀ.toEuclideanLin c)‖ ^ 2 := rfl
      _ ≤ (‖J‖ * ‖Jᵀ.toEuclideanLin c‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hmul 2
      _ = b * ‖J‖ ^ 2 := by simp only [b]; ring
  have hmin_le : (1 / 2 : ℝ) * min (‖Jᵀ * J‖⁻¹) ω * b ≤ -prelimBound a b ω := by
    rw [prelimBound_def]; split_ifs with ha0
    · rw [neg_mul, neg_neg, show b / 2 * ω = (1 / 2 : ℝ) * ω * b by ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_right _ _) (by positivity)) hb_pos.le
    · have ha_pos : 0 < a := lt_of_le_of_ne (sq_nonneg _) (Ne.symm ha0)
      have hgram_pos : 0 < ‖Jᵀ * J‖ := by
        by_contra hle; push Not at hle
        rw [le_antisymm hle (norm_nonneg _), zero_mul] at ha_le; linarith only [ha_pos, ha_le]
      have hinv_le : ‖Jᵀ * J‖⁻¹ ≤ b / |a| := by
        rw [abs_of_pos ha_pos, le_div_iff₀ ha_pos, inv_mul_le_iff₀' hgram_pos]
        exact ha_le.trans_eq (mul_comm _ _)
      rw [neg_mul, neg_neg, show b / 2 * min (b / |a|) ω = (1 / 2 : ℝ) * min (b / |a|) ω * b by
        ring]
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (min_le_min_right ω hinv_le) (by positivity)) hb_pos.le
  have hcoeff_nn : 0 ≤ (1 / 2 : ℝ) * min (‖Jᵀ * J‖⁻¹) ω * b :=
    mul_nonneg (mul_nonneg (by positivity) (le_min (inv_nonneg.mpr (norm_nonneg _)) hω.le))
      hb_pos.le
  calc xiOne J ω δv * b = δv * ((1 / 2 : ℝ) * min (‖Jᵀ * J‖⁻¹) ω * b) := by rw [xiOne_def]; ring
    _ ≤ 1 * ((1 / 2 : ℝ) * min (‖Jᵀ * J‖⁻¹) ω * b) := mul_le_mul_of_nonneg_right hδ.2 hcoeff_nn
    _ = (1 / 2 : ℝ) * min (‖Jᵀ * J‖⁻¹) ω * b := one_mul _
    _ ≤ -prelimBound a b ω := hmin_le
    _ ≤ ‖c‖ * (‖c‖ - ‖c + J.toEuclideanLin v‖) := hpb

/-- Specialization of `prelim_cauchy_det` to `δ_v = 1`. -/
theorem prelim_cauchy_det_one {J : Matrix (Fin q) (Fin n ⊕ Fin q) ℝ}
    {c : EuclideanSpace ℝ (Fin q)} {ω : ℝ} (hω : 0 < ω)
    {v : EuclideanSpace ℝ (Fin n ⊕ Fin q)} (hv : IsNormalTRStep J c ω v) :
    xiOne J ω 1 * ‖Jᵀ.toEuclideanLin c‖ ^ 2 ≤ ‖c‖ * (‖c‖ - ‖c + J.toEuclideanLin v‖) :=
  prelim_cauchy_det hω hv ⟨zero_lt_one, le_rfl⟩

end CauchyDecreaseDet

end

end Papers.arxiv_2502_11302
