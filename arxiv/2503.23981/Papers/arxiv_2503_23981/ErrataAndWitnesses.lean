module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chenyi Huang, Xianchao Xiu, "Federated
   Structured Sparse PCA for Anomaly Detection in IoT Networks", arXiv:2503.23981 (v3),
   https://arxiv.org/abs/2503.23981. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_23981.PAMAlgorithm
public import Papers.arxiv_2503_23981.WSubproblem

import Mathlib.Analysis.Calculus.FDeriv.Basic

/-!
# Federated Structured Sparse PCA (FedSSP): Discrepancy Counterexamples and Witnesses

Compiling counterexamples on genuine carriers for the five mathematical discrepancies identified in
the compiled source `FedSSP.tex` (`arXiv:2503.23981v3`), together
with an intended-domain joint witness exercising the full FedSSP consensus, Riemannian conjugate
gradient, nonconvex proximal alternating minimization, and anomaly detection pipeline.

## Main declarations

- **Source discrepancy counterexamples and repairs**:
  - `Papers.«arxiv-2503.23981».erratum1_threshold_exponent_counterexample`: counterexample to the
    printed threshold exponent $(q + 1) / (q - 2)$ in Lemma 1 at $\lambda = 1, q = 1/3$, showing
    the printed threshold falls strictly below `Optimization.nonconvexLqThreshold 1 (1 / 3)` so
    `0` remains the unique global minimizer.
  - `Papers.«arxiv-2503.23981».erratum2_stationary_root_nonunique_counterexample`: counterexample at
    $\lambda = 1, q = 1/2, a = 33/16$ showing that $\{x > 0 \mid x - a + \lambda q\,\mathrm{sgn}(x)
    x^{q-1} = 0\}$ contains two distinct positive roots, and that the lower root $1/16$ is
    strictly suboptimal while `Optimization.nonconvexLqStationaryRoot` selects the unique global
    minimizer.
  - `Papers.«arxiv-2503.23981».erratum3_wSubproblem_grad_counterexample`: counterexample on
    $\mathrm{St}(3, 2)$ showing that omitting $\tau_1 (W - W_k)$ from the Euclidean gradient of the
    $W_t$-subproblem yields a false Fréchet derivative and alters the Stiefel tangent projection
    `WeightedStiefel.weightedStiefelProj 1 W`.
  - `Papers.«arxiv-2503.23981».erratum4_consensus_scaling_counterexample`: counterexample on two
    gateways over $\mathrm{St}(3, 2)$ showing that unscaled consensus regularization $(\lambda_1,
    \lambda_2)$ scales penalties by $N$ and changes both objective values and global minimizers
    on $\mathrm{St}(3, 2)$, whereas $(\lambda_1 / N, \lambda_2 / N)$ preserves both.
  - `Papers.«arxiv-2503.23981».erratum5_armijo_sign_counterexample`: counterexample on
    $\mathrm{St}(3, 2)$ showing that the reversed $\ge$ Armijo backtracking test fails for all
    sufficiently small positive step sizes $t \in (0, \delta)$ along a descent direction, whereas
    the repaired $\le$ inequality holds with strict descent.
- **Intended-domain joint witness**:
  - `Papers.«arxiv-2503.23981».exists_fedSSP_intended_domain_joint_witness`: concrete non-degenerate
    two-gateway, $\mathrm{St}(3, 2)$, fractional $\ell_{1/2}$ and $\ell_{2, 1/2}$ witness
    jointly inhabiting all model, Riemannian descent, PAM convergence, and anomaly detection
    hypotheses.

## Source correspondence

Anchored to `FedSSP.tex` (`arXiv:2503.23981v3`):

- **Section 1 & Section 2 (consensus reformulation)**: `erratum4_consensus_scaling_counterexample`.
- **Subsection 2.1 ($W_t$-subproblem gradient and Algorithm 2 Step 5)**:
  `erratum3_wSubproblem_grad_counterexample`, `erratum5_armijo_sign_counterexample`.
- **Subsection 2.2 (Lemma 1 threshold and stationary root)**:
  `erratum1_threshold_exponent_counterexample`, `erratum2_stationary_root_nonunique_counterexample`.
- **Sections 1–3 joint non-vacuity**: `exists_fedSSP_intended_domain_joint_witness`.
-/

@[expose] public section

namespace Papers.arxiv_2503_23981

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Discrepancy counterexamples and repaired formulations -/

section ErrataCounterexamples

/-- Local Frobenius `NormedSpace` instance for matrix Fréchet differentiability counterexamples. -/
noncomputable local instance (priority := 1000) instFrobNormedSpaceWitness
    (m n : Type*) [Fintype m] [Fintype n] :
    NormedSpace ℝ (Matrix m n ℝ) :=
  Matrix.frobeniusInnerProductSpace.toNormedSpace

/-- Local Frobenius `Module` instance for matrix Fréchet differentiability counterexamples. -/
noncomputable local instance (priority := 1000) instFrobModuleWitness
    (m n : Type*) [Fintype m] [Fintype n] :
    Module ℝ (Matrix m n ℝ) :=
  (instFrobNormedSpaceWitness m n).toModule

/-- **Discrepancy 1 (Threshold exponent in Lemma 1, `FedSSP.tex` line 314)**:
At `lam = 1` and `q = 1 / 3`, the printed threshold expression with exponent `(q + 1) / (q - 2)`
evaluates to `aPrinted < Optimization.nonconvexLqThreshold 1 (1 / 3)` (exponent
`(1 - q) / (q - 2)`). Consequently, at `a = aPrinted`, `0` is the unique global minimizer
(`Optimization.nonconvexLqProxSet 1 (1 / 3) aPrinted = {0}`) and the nonzero jump candidate
`Real.sign aPrinted * Optimization.nonconvexLqJumpValue 1 (1 / 3)` is strictly suboptimal. -/
theorem erratum1_threshold_exponent_counterexample :
    let lam : ℝ := 1
    let q : ℝ := 1 / 3
    let aPrinted : ℝ :=
      (2 - q) * lam ^ (1 / (2 - q)) * (2 * (1 - q)) ^ ((q + 1) / (q - 2))
    (0 < lam ∧ 0 ≤ q ∧ q < 1) ∧
      0 < aPrinted ∧
      aPrinted < Optimization.nonconvexLqThreshold lam q ∧
      Optimization.nonconvexLqProxSet lam q aPrinted = {0} ∧
      Real.sign aPrinted * Optimization.nonconvexLqJumpValue lam q ∉
        Optimization.nonconvexLqProxSet lam q aPrinted := by
  intro lam q aPrinted
  obtain ⟨hlt, hnotmem⟩ := lemma1_threshold_exponent_witness
  have ha_pos : 0 < aPrinted := by positivity
  have habs : |aPrinted| < Optimization.nonconvexLqThreshold lam q := by
    rwa [abs_of_pos ha_pos]
  refine ⟨⟨zero_lt_one, by norm_num, by norm_num⟩, ha_pos, hlt, ?_, hnotmem⟩
  ext x
  rw [lemma1_prox_iff (lam := lam) zero_lt_one (by norm_num) (by norm_num), Set.mem_singleton_iff]
  simp [habs]

/-- **Discrepancy 2 (Multiple positive stationary roots in Lemma 1, `FedSSP.tex` line 315)**:
For `lam = 1`, `q = 1 / 2`, and `a = 33 / 16 > Optimization.nonconvexLqThreshold 1 (1 / 2)`:
- `xLower = 1 / 16 > 0` satisfies the stationary equation
  `x - a + lam * q * Real.sign x * x ^ (q - 1) = 0`, yet
  `Optimization.nonconvexLqProxObj lam q a 0 < Optimization.nonconvexLqProxObj lam q a xLower`, so
  `xLower ∉ Optimization.nonconvexLqProxSet lam q a`;
- `xUpper = Optimization.nonconvexLqStationaryRoot lam q a > xLower` also satisfies the
  stationary equation and is the unique global minimizer
  (`Optimization.nonconvexLqProxSet lam q a = {xUpper}`). -/
theorem erratum2_stationary_root_nonunique_counterexample :
    let lam : ℝ := 1
    let q : ℝ := 1 / 2
    let a : ℝ := 33 / 16
    let xLower : ℝ := 1 / 16
    let xUpper : ℝ := Optimization.nonconvexLqStationaryRoot lam q a
    (0 < lam ∧ 0 < q ∧ q < 1 ∧ Optimization.nonconvexLqThreshold lam q < a) ∧
      (0 < xLower ∧ xLower - a + lam * q * Real.sign xLower * xLower ^ (q - 1) = 0) ∧
      (0 < xUpper ∧ xUpper - a + lam * q * Real.sign xUpper * xUpper ^ (q - 1) = 0) ∧
      xLower < xUpper ∧
      Optimization.nonconvexLqProxObj lam q a 0 <
        Optimization.nonconvexLqProxObj lam q a xLower ∧
      xLower ∉ Optimization.nonconvexLqProxSet lam q a ∧
      Optimization.nonconvexLqProxSet lam q a = {xUpper} := by
  intro lam q a xLower xUpper
  have hkap : Optimization.nonconvexLqThreshold lam q = 3 / 2 := by
    rw [Optimization.nonconvexLqThreshold_half, Real.one_rpow, mul_one]
  have ha_gt : Optimization.nonconvexLqThreshold lam q < a := by
    rw [hkap]
    norm_num
  have hxL_pow : xLower ^ (q - 1) = 4 := by
    change (1 / 16 : ℝ) ^ ((1 / 2 : ℝ) - 1) = 4
    rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
      ← Real.rpow_mul (by norm_num),
      show ((2 : ℕ) : ℝ) * ((1 / 2 : ℝ) - 1) = (-1 : ℝ) by norm_num, Real.rpow_neg_one]
    norm_num
  have hxL_stat : xLower - a + lam * q * Real.sign xLower * xLower ^ (q - 1) = 0 := by
    have hsign : Real.sign xLower = 1 := Real.sign_of_pos (by norm_num)
    rw [hsign, hxL_pow]
    norm_num
  have hxU_pos : 0 < xUpper :=
    Optimization.nonconvexLqStationaryRoot_pos zero_lt_one (by norm_num) (by norm_num) ha_gt
  have hxU_stat : xUpper - a + lam * q * Real.sign xUpper * xUpper ^ (q - 1) = 0 := by
    have hsign : Real.sign xUpper = 1 := Real.sign_of_pos hxU_pos
    rw [hsign, mul_one]
    exact Optimization.nonconvexLqStationaryRoot_eq zero_lt_one (by norm_num) (by norm_num) ha_gt
  have hxL_lt_hxU : xLower < xUpper := by
    have hj_lt : Optimization.nonconvexLqJumpValue lam q < xUpper :=
      Optimization.nonconvexLqJumpValue_lt_stationaryRoot
        zero_lt_one (by norm_num) (by norm_num) ha_gt
    have hj_eq : Optimization.nonconvexLqJumpValue lam q = 1 := by
      rw [Optimization.nonconvexLqJumpValue_half, Real.one_rpow]
    linarith [show xLower < 1 by norm_num]
  have hobj_lt : Optimization.nonconvexLqProxObj lam q a 0 <
      Optimization.nonconvexLqProxObj lam q a xLower := by
    rw [Optimization.nonconvexLqProxObj_zero, Optimization.nonconvexLqProxObj_def,
      Optimization.nonconvexLqPenalty_of_ne_zero _ (by norm_num), abs_of_pos (by norm_num)]
    have hxL_half : xLower ^ q = 1 / 4 := by
      change (1 / 16 : ℝ) ^ (1 / 2 : ℝ) = 1 / 4
      rw [show (1 / 16 : ℝ) = (1 / 4 : ℝ) ^ (2 : ℕ) by norm_num, ← Real.rpow_natCast,
        ← Real.rpow_mul (by norm_num), show ((2 : ℕ) : ℝ) * (1 / 2 : ℝ) = 1 by norm_num,
        Real.rpow_one]
    rw [hxL_half]
    norm_num
  have hxL_notMem : xLower ∉ Optimization.nonconvexLqProxSet lam q a := by
    intro hmem
    have hle : Optimization.nonconvexLqProxObj lam q a xLower ≤
        Optimization.nonconvexLqProxObj lam q a 0 :=
      (Optimization.mem_nonconvexLqProxSet_iff_isMinOn lam q a xLower).mp hmem trivial
    linarith
  have hset : Optimization.nonconvexLqProxSet lam q a = {xUpper} := by
    ext x
    rw [lemma1_prox_iff (lam := lam) zero_lt_one (by norm_num) (by norm_num), Set.mem_singleton_iff]
    have habs : |a| = a := abs_of_pos (by norm_num)
    have hsign : Real.sign a = 1 := Real.sign_of_pos (by norm_num)
    simp [habs, ha_gt.not_gt, ha_gt.ne', hsign, xUpper]
  exact ⟨⟨zero_lt_one, by norm_num, by norm_num, ha_gt⟩,
    ⟨by norm_num, hxL_stat⟩, ⟨hxU_pos, hxU_stat⟩, hxL_lt_hxU, hobj_lt, hxL_notMem, hset⟩

/-- **Discrepancy 3 (Omitted proximal term in $W_t$-subproblem gradient, `FedSSP.tex` lines 180
and 196–201)**:
On $\mathrm{St}(3, 2)$ with $\tau_1 = 1$ and $W \ne W_k$, omitting $+\tau_1 (W - W_k)$ from the
Euclidean gradient of `wSubproblemRestrictedObj` yields a matrix `GPrinted` that:
1. differs from `wSubproblemEucGrad`,
2. fails to define a valid Fréchet derivative of `wSubproblemRestrictedObj` at `W`, and
3. has strictly different Stiefel tangent projection `WeightedStiefel.weightedStiefelProj 1 W`
   from `wSubproblemRiemGrad` (so the omitted term does not vanish in the normal space). -/
theorem erratum3_wSubproblem_grad_counterexample :
    ∃ (Xt : Matrix (Fin 3) (Fin 2) ℝ)
      (beta1 beta2 beta3 tau1 : ℝ)
      (Uk Vk Zk Wk W : Matrix (Fin 3) (Fin 2) ℝ),
      W ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
      Wk ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
      let GPrinted : Matrix (Fin 3) (Fin 2) ℝ :=
        -(2 : ℝ) • ((Xt * Xtᵀ) * W) +
          beta1 • (W - Uk) + beta2 • (W - Vk) + beta3 • (W - Zk)
      GPrinted ≠ wSubproblemEucGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W ∧
      WeightedStiefel.weightedStiefelProj 1 W GPrinted ≠
        wSubproblemRiemGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W ∧
      ¬ HasFDerivAt
          (wSubproblemRestrictedObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk)
          (innerSL ℝ GPrinted) W ∧
      HasFDerivAt
          (wSubproblemRestrictedObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk)
          (innerSL ℝ (wSubproblemEucGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W)) W := by
  let W : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0
  let Wk : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 2 ∧ j.1 = 1) then (1 : ℝ) else 0
  have hW : W ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, ← Matrix.ext_iff]
    simp [W, Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
  have hWk : Wk ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, ← Matrix.ext_iff]
    simp [Wk, Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
  refine ⟨0, 1, 1, 1, 1, W, W, W, Wk, W, hW, hWk, ?_⟩
  dsimp only
  set GPrinted : Matrix (Fin 3) (Fin 2) ℝ :=
    -(2 : ℝ) • (((0 : Matrix (Fin 3) (Fin 2) ℝ) * (0 : Matrix (Fin 3) (Fin 2) ℝ)ᵀ) * W) +
      (1 : ℝ) • (W - W) + (1 : ℝ) • (W - W) + (1 : ℝ) • (W - W)
  have hGP0 : GPrinted = 0 := by
    ext i j
    simp [GPrinted]
  have hRiem_ne : WeightedStiefel.weightedStiefelProj 1 W GPrinted ≠
      wSubproblemRiemGrad (0 : Matrix (Fin 3) (Fin 2) ℝ) 1 1 1 1 W W W Wk W := by
    intro heq
    have h21 := congr_fun (congr_fun heq 2) 1
    rw [hGP0, WeightedStiefel.weightedStiefelProj_zero, wSubproblemRiemGrad_eq_sub_symPart,
      wSubproblemEucGrad_def] at h21
    simp [W, Wk, Matrix.mul_apply] at h21
  have hEuc_ne :
      GPrinted ≠ wSubproblemEucGrad (0 : Matrix (Fin 3) (Fin 2) ℝ) 1 1 1 1 W W W Wk W := by
    intro heq
    apply hRiem_ne
    rw [wSubproblemRiemGrad_def, heq]
  have hNotDeriv : ¬ HasFDerivAt
      (wSubproblemRestrictedObj (0 : Matrix (Fin 3) (Fin 2) ℝ) 1 1 1 1 W W W Wk)
      (innerSL ℝ GPrinted) W := by
    intro hBad
    have hGood := hasFDerivAt_wSubproblemRestrictedObj
      (0 : Matrix (Fin 3) (Fin 2) ℝ) 1 1 1 1 W W W Wk W
    have hFun : innerSL ℝ GPrinted =
        innerSL ℝ (wSubproblemEucGrad (0 : Matrix (Fin 3) (Fin 2) ℝ) 1 1 1 1 W W W Wk W) :=
      hBad.unique hGood
    set D : Matrix (Fin 3) (Fin 2) ℝ :=
      wSubproblemEucGrad (0 : Matrix (Fin 3) (Fin 2) ℝ) 1 1 1 1 W W W Wk W - GPrinted
    have hEval := DFunLike.congr_fun hFun D
    rw [innerSL_apply_apply, innerSL_apply_apply] at hEval
    have hD0 : ‖D‖ ^ 2 = 0 := by
      rw [← real_inner_self_eq_norm_sq]
      simp only [D, inner_sub_left]
      linarith
    have hDeq : D = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hD0)
    exact hEuc_ne (sub_eq_zero.mp hDeq).symm
  exact ⟨hEuc_ne, hRiem_ne, hNotDeriv,
    hasFDerivAt_wSubproblemRestrictedObj 0 1 1 1 1 W W W Wk W⟩

private lemma orth2_row_sum_sq {u1 u2 v1 v2 : ℝ}
    (hu : u1 ^ 2 + u2 ^ 2 = 1) (hv : v1 ^ 2 + v2 ^ 2 = 1) (huv : u1 * v1 + u2 * v2 = 0) :
    u1 ^ 2 + v1 ^ 2 = 1 ∧ u2 ^ 2 + v2 ^ 2 = 1 ∧ u1 * u2 + v1 * v2 = 0 := by
  have hid1 : (u1 * u2 + v1 * v2) ^ 2 + (u1 * v2 - v1 * u2) ^ 2 =
      (u1 ^ 2 + v1 ^ 2) * (u2 ^ 2 + v2 ^ 2) := by ring
  have hid2 : (u1 * v2 - v1 * u2) ^ 2 =
      (u1 ^ 2 + u2 ^ 2) * (v1 ^ 2 + v2 ^ 2) - (u1 * v1 + u2 * v2) ^ 2 := by ring
  rw [hu, hv, huv] at hid2
  have hprod : (u1 ^ 2 + v1 ^ 2) * (u2 ^ 2 + v2 ^ 2) = (u1 * u2 + v1 * v2) ^ 2 + 1 := by
    linarith
  have hsum : (u1 ^ 2 + v1 ^ 2) + (u2 ^ 2 + v2 ^ 2) = 2 := by linarith
  have hsq : ((u1 ^ 2 + v1 ^ 2) - (u2 ^ 2 + v2 ^ 2)) ^ 2 +
      4 * (u1 * u2 + v1 * v2) ^ 2 = 0 := by nlinarith
  have h1 : (u1 ^ 2 + v1 ^ 2) - (u2 ^ 2 + v2 ^ 2) = 0 := by
    nlinarith [sq_nonneg (u1 * u2 + v1 * v2)]
  have h2 : u1 * u2 + v1 * v2 = 0 := by
    nlinarith [sq_nonneg ((u1 ^ 2 + v1 ^ 2) - (u2 ^ 2 + v2 ^ 2))]
  exact ⟨by linarith, by linarith, h2⟩

private lemma recon_sum_fin32_of_stiefel (X : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ)
    (hX0 : X 0 = Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (3 / 2 : ℝ) else 0)
    (hX1 : X 1 = Matrix.of fun i j ↦ if (i = 1 ∨ i = 2) ∧ j = 0 then (3 / 2 : ℝ) else 0)
    {Z : Matrix (Fin 3) (Fin 2) ℝ}
    (hZ : Z ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2)) :
    ‖(1 - Z * Zᵀ) * X 0‖ ^ 2 + ‖(1 - Z * Zᵀ) * X 1‖ ^ 2 =
      (9 / 4 : ℝ) *
        (3 - (Z 0 0 ^ 2 + Z 0 1 ^ 2 + (Z 1 0 + Z 2 0) ^ 2 + (Z 1 1 + Z 2 1) ^ 2)) := by
  have hZZ : Zᵀ * Z = 1 :=
    Matrix.isOrthonormalCols_iff.mp ((Matrix.mem_stiefelMatrixSet_iff).mp hZ)
  have hIdem : (1 - Z * Zᵀ)ᵀ * (1 - Z * Zᵀ) = 1 - Z * Zᵀ := by
    calc (1 - Z * Zᵀ)ᵀ * (1 - Z * Zᵀ)
        = (1 - Z * Zᵀ) * (1 - Z * Zᵀ) := by
          simp [Matrix.transpose_sub, Matrix.transpose_one, Matrix.transpose_mul]
      _ = 1 - Z * Zᵀ - Z * Zᵀ + Z * (Zᵀ * Z) * Zᵀ := by
          simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one,
            Matrix.mul_assoc]
          abel
      _ = 1 - Z * Zᵀ := by rw [hZZ, Matrix.mul_one]; abel
  have hNormEq : ∀ M : Matrix (Fin 3) (Fin 2) ℝ,
      ‖(1 - Z * Zᵀ) * M‖ ^ 2 = (Mᵀ * M).trace - ‖Zᵀ * M‖ ^ 2 := fun M ↦ by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.frobenius_inner_eq_trace_conjTranspose_mul,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.conjTranspose_eq_transpose_of_trivial]
    have h1 : ((1 - Z * Zᵀ) * M)ᵀ * ((1 - Z * Zᵀ) * M) = Mᵀ * M - (Zᵀ * M)ᵀ * (Zᵀ * M) := by
      calc ((1 - Z * Zᵀ) * M)ᵀ * ((1 - Z * Zᵀ) * M)
          = Mᵀ * ((1 - Z * Zᵀ)ᵀ * (1 - Z * Zᵀ)) * M := by
            simp only [Matrix.transpose_mul, Matrix.mul_assoc]
        _ = Mᵀ * (1 - Z * Zᵀ) * M := by rw [hIdem]
        _ = Mᵀ * M - (Zᵀ * M)ᵀ * (Zᵀ * M) := by
            simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, Matrix.transpose_mul,
              Matrix.transpose_transpose, Matrix.mul_assoc]
    rw [h1, Matrix.trace_sub]
  have hFrob2 : ∀ A : Matrix (Fin 2) (Fin 2) ℝ,
      ‖A‖ ^ 2 = A 0 0 ^ 2 + A 0 1 ^ 2 + A 1 0 ^ 2 + A 1 1 ^ 2 := fun A ↦ by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul,
      Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    ring
  rw [hNormEq (X 0), hNormEq (X 1), hFrob2 (Zᵀ * X 0), hFrob2 (Zᵀ * X 1)]
  simp only [Matrix.trace, Matrix.diag_apply, hX0, hX1, Matrix.mul_apply, Matrix.transpose_apply,
    Fin.sum_univ_two, Fin.sum_univ_three]
  norm_num
  ring

private lemma zero_penalties_ge_of_no_zero_row (Z : Matrix (Fin 3) (Fin 2) ℝ)
    (hrow : ∀ i : Fin 3, ∃ j : Fin 2, Z i j ≠ 0) :
    3 ≤ Z.nonconvexRowL2pPenalty 0 ∧ 3 ≤ Z.nonconvexEntryLqPenalty 0 := by
  have hL2 : Z.nonconvexRowL2pPenalty 0 = 3 := by
    rw [Matrix.nonconvexRowL2pPenalty_zero]
    have huniv : Z.nonzeroRowFinset = Finset.univ := by
      ext i
      simp [Matrix.mem_nonzeroRowFinset_iff, hrow i]
    rw [huniv, Finset.card_fin]
    norm_num
  have hEnt : 3 ≤ Z.nonconvexEntryLqPenalty 0 := by
    rw [Matrix.nonconvexEntryLqPenalty_zero]
    have hcard := Matrix.card_nonzeroRowFinset_le_entryZeroNorm Z
    have huniv : Z.nonzeroRowFinset = Finset.univ := by
      ext i
      simp [Matrix.mem_nonzeroRowFinset_iff, hrow i]
    rw [huniv, Finset.card_fin] at hcard
    exact_mod_cast hcard
  exact ⟨hL2.ge, hEnt⟩

private lemma zero_penalties_ge_of_stiefel {Z : Matrix (Fin 3) (Fin 2) ℝ}
    (hZ : Z ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2)) :
    2 ≤ Z.nonconvexRowL2pPenalty 0 ∧ 2 ≤ Z.nonconvexEntryLqPenalty 0 := by
  have hZZ : Zᵀ * Z = 1 :=
    Matrix.isOrthonormalCols_iff.mp ((Matrix.mem_stiefelMatrixSet_iff).mp hZ)
  have hcol : ∀ j : Fin 2, ∃ i : Fin 3, Z i j ≠ 0 := fun j ↦ by
    by_contra hall
    push Not at hall
    have hdiag := congr_fun (congr_fun hZZ j) j
    simp [Matrix.mul_apply, hall] at hdiag
  have hEnt : 2 ≤ Z.nonconvexEntryLqPenalty 0 := by
    rw [Matrix.nonconvexEntryLqPenalty_zero]
    have hcard := Matrix.card_nonzeroColFinset_le_entryZeroNorm Z
    have huniv : Z.nonzeroColFinset = Finset.univ := by
      ext j
      simp [Matrix.mem_nonzeroColFinset_iff, hcol j]
    rw [huniv, Finset.card_fin] at hcard
    exact_mod_cast hcard
  have hL2 : 2 ≤ Z.nonconvexRowL2pPenalty 0 := by
    rw [Matrix.nonconvexRowL2pPenalty_zero]
    have hrank : Z.rank ≤ Z.nonzeroRowFinset.card := Matrix.rank_le_card_nonzeroRowFinset Z
    have hmul : (Zᵀ * Z).rank ≤ Z.rank := Matrix.rank_mul_le_right Zᵀ Z
    rw [hZZ, Matrix.rank_one, Fintype.card_fin] at hmul
    exact_mod_cast hmul.trans hrank
  exact ⟨hL2, hEnt⟩

/-- **Discrepancy 4 (Unscaled regularization weights in consensus reformulation, `FedSSP.tex` lines
89–94 vs. 111–118)**:
Placing unscaled `(lam1, lam2)` inside the sum over `N` gateways in `fedSSPConsensusObj` multiplies
the sparsity weights by `(N : ℝ)` (`fedSSPConsensusObj_eq_scaled`), altering both objective values
and global minimizers on `Matrix.stiefelMatrixSet (Fin 3) (Fin 2)` when `N = 2`. Under the
repaired normalization `(lam1 / N, lam2 / N)` (`fedSSPConsensusObj_div_eq`), objective values and
minimizers agree identically with `fedSSPObj`. -/
theorem erratum4_consensus_scaling_counterexample :
    ∃ (X : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ)
      (Z₀ Z₁ : Matrix (Fin 3) (Fin 2) ℝ),
      Z₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
      Z₁ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
      fedSSPObj X 1 1 0 0 Z₀ ≠ fedSSPConsensusObj X 1 1 0 0 (fun _ ↦ Z₀) ∧
      IsMinOn (fun Z ↦ fedSSPConsensusObj X 1 1 0 0 (fun _ ↦ Z))
        (Matrix.stiefelMatrixSet (Fin 3) (Fin 2)) Z₀ ∧
      fedSSPObj X 1 1 0 0 Z₁ < fedSSPObj X 1 1 0 0 Z₀ ∧
      ¬ IsMinOn (fedSSPObj X 1 1 0 0) (Matrix.stiefelMatrixSet (Fin 3) (Fin 2)) Z₀ ∧
      (∀ Z : Matrix (Fin 3) (Fin 2) ℝ,
        fedSSPConsensusObj X (1 / 2) (1 / 2) 0 0 (fun _ ↦ Z) = fedSSPObj X 1 1 0 0 Z) ∧
      fedSSPConsensusObj X (1 / 2) (1 / 2) 0 0 (fun _ ↦ Z₁) <
        fedSSPConsensusObj X (1 / 2) (1 / 2) 0 0 (fun _ ↦ Z₀) := by
  let X0 : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (3 / 2 : ℝ) else 0
  let X1 : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if (i = 1 ∨ i = 2) ∧ j = 0 then (3 / 2 : ℝ) else 0
  let X : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ := ![X0, X1]
  have hX0 : X 0 = X0 := rfl
  have hX1 : X 1 = X1 := rfl
  let Z₀ : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0
  let Z₁ : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦
      if i = 0 ∧ j = 0 then (1 : ℝ)
      else if i = 1 ∧ j = 1 then (3 / 5 : ℝ)
      else if i = 2 ∧ j = 1 then (4 / 5 : ℝ)
      else 0
  have hZ₀ : Z₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, ← Matrix.ext_iff]
    simp [Z₀, Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
  have hZ₁ : Z₁ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, ← Matrix.ext_iff]
    simp [Z₁, Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_three, Function.swap]
    norm_num
  have hZ₀_pen : Z₀.nonconvexRowL2pPenalty 0 = 2 ∧ Z₀.nonconvexEntryLqPenalty 0 = 2 := by
    have hL2 : Z₀.nonconvexRowL2pPenalty 0 = 2 := by
      rw [Matrix.nonconvexRowL2pPenalty_zero]
      have hset : Z₀.nonzeroRowFinset = {0, 1} := by
        ext i
        fin_cases i <;> simp [Z₀]
      rw [hset]
      norm_num
    have hEnt : Z₀.nonconvexEntryLqPenalty 0 = 2 := by
      rw [Matrix.nonconvexEntryLqPenalty_zero, Matrix.entryZeroNorm_eq_card_filter]
      have hset : (Finset.univ.filter fun p : Fin 3 × Fin 2 ↦ Z₀ p.1 p.2 ≠ 0) =
          {(0, 0), (1, 1)} := by
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [Z₀]
      rw [hset]
      norm_num
    exact ⟨hL2, hEnt⟩
  have hZ₁_pen : Z₁.nonconvexRowL2pPenalty 0 = 3 ∧ Z₁.nonconvexEntryLqPenalty 0 = 3 := by
    have hL2 : Z₁.nonconvexRowL2pPenalty 0 = 3 := by
      rw [Matrix.nonconvexRowL2pPenalty_zero]
      have hset : Z₁.nonzeroRowFinset = Finset.univ := by
        ext i
        simp only [Finset.mem_univ, iff_true, Matrix.mem_nonzeroRowFinset_iff]
        fin_cases i
        · exact ⟨0, by simp [Z₁]⟩
        · exact ⟨1, by simp [Z₁]⟩
        · exact ⟨1, by simp [Z₁]⟩
      rw [hset, Finset.card_fin]
      norm_num
    have hEnt : Z₁.nonconvexEntryLqPenalty 0 = 3 := by
      rw [Matrix.nonconvexEntryLqPenalty_zero, Matrix.entryZeroNorm_eq_card_filter]
      have hset : (Finset.univ.filter fun p : Fin 3 × Fin 2 ↦ Z₁ p.1 p.2 ≠ 0) =
          {(0, 0), (1, 1), (2, 1)} := by
        ext ⟨i, j⟩
        fin_cases i <;> fin_cases j <;> simp [Z₁] <;> norm_num
      rw [hset]
      norm_num
    exact ⟨hL2, hEnt⟩
  have hValZ₀ : fedSSPObj X 1 1 0 0 Z₀ = 25 / 4 := by
    rw [fedSSPObj_def, Fin.sum_univ_two, recon_sum_fin32_of_stiefel X hX0 hX1 hZ₀,
      hZ₀_pen.1, hZ₀_pen.2]
    simp [Z₀]
    norm_num
  have hConsZ₀ : fedSSPConsensusObj X 1 1 0 0 (fun _ ↦ Z₀) = 41 / 4 := by
    rw [fedSSPConsensusObj_eq_scaled X 1 1 0 0 (fun _ ↦ Z₀) Z₀ (fun _ ↦ rfl),
      fedSSPObj_def, Fin.sum_univ_two, recon_sum_fin32_of_stiefel X hX0 hX1 hZ₀,
      hZ₀_pen.1, hZ₀_pen.2]
    simp [Z₀]
    norm_num
  have hValZ₁ : fedSSPObj X 1 1 0 0 Z₁ = 609 / 100 := by
    rw [fedSSPObj_def, Fin.sum_univ_two, recon_sum_fin32_of_stiefel X hX0 hX1 hZ₁,
      hZ₁_pen.1, hZ₁_pen.2]
    simp [Z₁]
    norm_num
  have hMinZ₀ : IsMinOn (fun Z ↦ fedSSPConsensusObj X 1 1 0 0 (fun _ ↦ Z))
      (Matrix.stiefelMatrixSet (Fin 3) (Fin 2)) Z₀ := by
    rw [isMinOn_iff]
    intro Z hZ
    rw [hConsZ₀, fedSSPConsensusObj_eq_scaled X 1 1 0 0 (fun _ ↦ Z) Z (fun _ ↦ rfl),
      fedSSPObj_def, Fin.sum_univ_two]
    by_cases hrow : ∀ i : Fin 3, ∃ j : Fin 2, Z i j ≠ 0
    · obtain ⟨hL2, hEnt⟩ := zero_penalties_ge_of_no_zero_row Z hrow
      have hr0 : 0 ≤ ‖(1 - Z * Zᵀ) * X 0‖ ^ 2 := sq_nonneg _
      have hr1 : 0 ≤ ‖(1 - Z * Zᵀ) * X 1‖ ^ 2 := sq_nonneg _
      norm_num
      linarith
    · push Not at hrow
      obtain ⟨i₀, hi₀⟩ := hrow
      obtain ⟨hL2, hEnt⟩ := zero_penalties_ge_of_stiefel hZ
      have hZZ : Zᵀ * Z = 1 :=
        Matrix.isOrthonormalCols_iff.mp ((Matrix.mem_stiefelMatrixSet_iff).mp hZ)
      have hc0 : Z 0 0 ^ 2 + Z 1 0 ^ 2 + Z 2 0 ^ 2 = 1 := by
        have h := congr_fun (congr_fun hZZ 0) 0
        simp [Matrix.mul_apply, Fin.sum_univ_three, sq] at h ⊢
        linarith
      have hc1 : Z 0 1 ^ 2 + Z 1 1 ^ 2 + Z 2 1 ^ 2 = 1 := by
        have h := congr_fun (congr_fun hZZ 1) 1
        simp [Matrix.mul_apply, Fin.sum_univ_three, sq] at h ⊢
        linarith
      have hc01 : Z 0 0 * Z 0 1 + Z 1 0 * Z 1 1 + Z 2 0 * Z 2 1 = 0 := by
        have h := congr_fun (congr_fun hZZ 0) 1
        simp [Matrix.mul_apply, Fin.sum_univ_three] at h ⊢
        linarith
      have hsum2 : Z 0 0 ^ 2 + Z 0 1 ^ 2 + (Z 1 0 + Z 2 0) ^ 2 + (Z 1 1 + Z 2 1) ^ 2 = 2 := by
        fin_cases i₀
        · have hz0 : Z 0 0 = 0 := hi₀ 0
          have hz1 : Z 0 1 = 0 := hi₀ 1
          simp only [hz0, hz1] at hc0 hc1 hc01 ⊢
          obtain ⟨ha, hb, hab⟩ := orth2_row_sum_sq
            (by linarith : Z 1 0 ^ 2 + Z 2 0 ^ 2 = 1)
            (by linarith : Z 1 1 ^ 2 + Z 2 1 ^ 2 = 1)
            (by linarith : Z 1 0 * Z 1 1 + Z 2 0 * Z 2 1 = 0)
          linarith
        · have hz0 : Z 1 0 = 0 := hi₀ 0
          have hz1 : Z 1 1 = 0 := hi₀ 1
          simp only [hz0, hz1] at hc0 hc1 hc01 ⊢
          obtain ⟨ha, hb, _⟩ := orth2_row_sum_sq
            (by linarith : Z 0 0 ^ 2 + Z 2 0 ^ 2 = 1)
            (by linarith : Z 0 1 ^ 2 + Z 2 1 ^ 2 = 1)
            (by linarith : Z 0 0 * Z 0 1 + Z 2 0 * Z 2 1 = 0)
          linarith
        · have hz0 : Z 2 0 = 0 := hi₀ 0
          have hz1 : Z 2 1 = 0 := hi₀ 1
          simp only [hz0, hz1] at hc0 hc1 hc01 ⊢
          obtain ⟨ha, hb, _⟩ := orth2_row_sum_sq
            (by linarith : Z 0 0 ^ 2 + Z 1 0 ^ 2 = 1)
            (by linarith : Z 0 1 ^ 2 + Z 1 1 ^ 2 = 1)
            (by linarith : Z 0 0 * Z 0 1 + Z 1 0 * Z 1 1 = 0)
          linarith
      rw [recon_sum_fin32_of_stiefel X hX0 hX1 hZ, hsum2]
      norm_num
      linarith
  have hlt : fedSSPObj X 1 1 0 0 Z₁ < fedSSPObj X 1 1 0 0 Z₀ := by
    rw [hValZ₁, hValZ₀]
    norm_num
  have hNotMin : ¬ IsMinOn (fedSSPObj X 1 1 0 0)
      (Matrix.stiefelMatrixSet (Fin 3) (Fin 2)) Z₀ := by
    intro hMin
    exact hlt.not_ge (hMin hZ₁)
  have hRep : ∀ Z : Matrix (Fin 3) (Fin 2) ℝ,
      fedSSPConsensusObj X (1 / 2) (1 / 2) 0 0 (fun _ ↦ Z) = fedSSPObj X 1 1 0 0 Z :=
    fun Z ↦ fedSSPConsensusObj_div_eq (by norm_num) X 1 1 0 0 (fun _ ↦ Z) Z (fun _ ↦ rfl)
  refine ⟨X, Z₀, Z₁, hZ₀, hZ₁, ?_, hMinZ₀, hlt, hNotMin, hRep, ?_⟩
  · rw [hValZ₀, hConsZ₀]
    norm_num
  · rw [hRep Z₁, hRep Z₀]
    exact hlt

/-- **Discrepancy 5 (Reversed Armijo backtracking inequality in Algorithm 2 Step 5, `FedSSP.tex`
line 228)**:
On $\mathrm{St}(3, 2)$ along a descent direction $\xi \in T_W \mathrm{St}(3, 2)$ with
$\mathrm{tr}(\eta^\top \xi) < 0$ and $c = 1 / 2 \in (0, 1)$, there exists $\delta > 0$ such that for
every step size $t \in (0, \delta)$:
1. the geodesic iterate remains on $\mathrm{St}(3, 2)$,
2. the repaired Armijo inequality `g(R_W(t ξ)) < g(W) + c * t * tr(ηᵀ ξ)` and strict descent
   `g(R_W(t ξ)) < g(W)` both hold, whereas
3. the printed `≥` inequality `g(W) + c * t * tr(ηᵀ ξ) ≤ g(R_W(t ξ))` is false for every
   `t ∈ (0, δ)`. -/
theorem erratum5_armijo_sign_counterexample :
    ∃ (Xt : Matrix (Fin 3) (Fin 2) ℝ)
      (beta1 beta2 beta3 tau1 c : ℝ)
      (Uk Vk Zk Wk W ξ : Matrix (Fin 3) (Fin 2) ℝ),
      W ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
      WeightedStiefel.IsInWeightedStiefelTangent 1 W ξ ∧
      0 < c ∧ c < 1 ∧
      let eta := wSubproblemRiemGrad Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W
      (etaᵀ * ξ).trace < 0 ∧
      ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ,
        WeightedStiefel.stiefelExpCurve 1 W ξ t ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
        wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk
            (WeightedStiefel.stiefelExpCurve 1 W ξ t) <
          wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W +
            c * t * (etaᵀ * ξ).trace ∧
        wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk
            (WeightedStiefel.stiefelExpCurve 1 W ξ t) <
          wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W ∧
        ¬ (wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk W +
              c * t * (etaᵀ * ξ).trace ≤
            wSubproblemObj Xt beta1 beta2 beta3 tau1 Uk Vk Zk Wk
              (WeightedStiefel.stiefelExpCurve 1 W ξ t)) := by
  let W : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0
  let Uk : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 2 ∧ j.1 = 1) then (1 : ℝ) else 0
  have hW : W ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, ← Matrix.ext_iff]
    simp [W, Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
  let eta : Matrix (Fin 3) (Fin 2) ℝ :=
    wSubproblemRiemGrad (0 : Matrix (Fin 3) (Fin 2) ℝ) 1 1 1 1 Uk W W W W
  let ξ : Matrix (Fin 3) (Fin 2) ℝ := -eta
  have heta_tan : WeightedStiefel.IsInWeightedStiefelTangent 1 W eta :=
    isInWeightedStiefelTangent_wSubproblemRiemGrad
      (0 : Matrix (Fin 3) (Fin 2) ℝ) 1 1 1 1 Uk W W W hW
  have hξ_tan : WeightedStiefel.IsInWeightedStiefelTangent 1 W ξ :=
    (WeightedStiefel.mem_weightedStiefelTangentSubmodule_iff 1 W ξ).mp
      ((WeightedStiefel.weightedStiefelTangentSubmodule 1 W).neg_mem
        ((WeightedStiefel.mem_weightedStiefelTangentSubmodule_iff 1 W eta).mpr heta_tan))
  have hInner_eq : (etaᵀ * ξ).trace = ⟪eta, ξ⟫_ℝ := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial eta,
      ← Matrix.frobenius_inner_eq_trace_conjTranspose_mul]
  have htr : (etaᵀ * ξ).trace = -1 := by
    have heta_val : eta = Matrix.of fun i j ↦ if i = 2 ∧ j = 1 then (-1 : ℝ) else 0 := by
      ext i j
      dsimp only [eta]
      rw [wSubproblemRiemGrad_eq_sub_symPart, wSubproblemEucGrad_def]
      fin_cases i <;> fin_cases j <;>
        simp [W, Uk, Matrix.mul_apply, Fin.sum_univ_three]
      norm_num
    dsimp only [ξ]
    rw [heta_val]
    simp [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
  have hdesc : ⟪eta, ξ⟫_ℝ < 0 := by
    rw [← hInner_eq, htr]
    norm_num
  obtain ⟨δ, hδpos, hδ⟩ :=
    exists_armijo_step_stiefelExpCurve
      (0 : Matrix (Fin 3) (Fin 2) ℝ) 1 1 1 1 Uk W W W hW hξ_tan hdesc
      (c := 1 / 2) (by norm_num) (by norm_num)
  refine ⟨0, 1, 1, 1, 1, 1 / 2, Uk, W, W, W, W, ξ, hW, hξ_tan, by norm_num, by norm_num, ?_⟩
  dsimp only
  refine ⟨by linarith [htr], δ, hδpos, fun t ht ↦ ?_⟩
  obtain ⟨hmem, harm, hdec⟩ := hδ t ht
  rw [← hInner_eq] at harm
  exact ⟨hmem, harm, hdec, harm.not_ge⟩

end ErrataCounterexamples

/-! ### 2. Intended-domain joint non-vacuity witness -/

section JointIntendedDomainWitness

/-- **Intended-domain joint witness for FedSSP**:
Constructs a concrete two-gateway ($N = 2$), three-feature ($d = 3$), rank-two Stiefel
($m = 2$, $W_0(0) \ne W_0(1)$ on $\mathrm{St}(3, 2)$), non-proportional dataset ($X_0 \ne X_1$),
fractional $\ell_{1/2}$ and $\ell_{2, 1/2}$ regularized FedSSP instance with positive penalty and
proximal parameters, simultaneously witnessing:
1. exact normalized consensus equivalence (`fedSSPConsensusObj_div_eq`) and penalty majorization
   (`fedSSPSplittingObj_le_fedSSPPenaltyObj`, `fedSSPPenaltyExtendedObj_eq_coe_of_stiefel`),
2. nonzero Stiefel Riemannian gradient and geodesic Armijo strict descent
   (`exists_armijo_step_stiefelExpCurve`),
3. active closed-form nonconvex $U_t$-, $V_t$-, and $Z$-subproblem global minimizers (`U₁ 0 ≠ 0` and
   `V₁ 0 ≠ 0`),
4. existence and convergence of an infinite 4-block PAM trajectory (`exists_pamSequence`,
   `pamSequence_antitone_and_summable`), and
5. PCA reconstruction anomaly separation (`anomalyReconScore Z xNorm < anomalyReconScore Z xAnom`)
   and binary detection metric identities (`binaryRecall`, `binaryFNR`, `binaryF1`). -/
theorem exists_fedSSP_intended_domain_joint_witness :
    ∃ (X : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ)
      (W₀ U₀ V₀ : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ)
      (Z₀ : Matrix (Fin 3) (Fin 2) ℝ)
      (W U V : ℕ → Fin 2 → Matrix (Fin 3) (Fin 2) ℝ)
      (Z : ℕ → Matrix (Fin 3) (Fin 2) ℝ)
      (xNorm xAnom : EuclideanSpace ℝ (Fin 3)),
      X 0 ≠ X 1 ∧
      W₀ 0 ≠ W₀ 1 ∧
      (∀ t : Fin 2, W₀ t ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2)) ∧
      fedSSPConsensusObj X (1 / 4) (1 / 4) (1 / 2) (1 / 2) (fun _ ↦ Z₀) =
        fedSSPObj X (1 / 2) (1 / 2) (1 / 2) (1 / 2) Z₀ ∧
      fedSSPSplittingObj X (1 / 2) (1 / 2) (1 / 2) (1 / 2) W₀ U₀ V₀ ≤
        fedSSPPenaltyObj X (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 1 W₀ U₀ V₀ Z₀ ∧
      fedSSPPenaltyExtendedObj X (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 1 W₀ U₀ V₀ Z₀ =
        (fedSSPPenaltyObj X (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 1 W₀ U₀ V₀ Z₀ : EReal) ∧
      (let xi := -wSubproblemRiemGrad (X 0) 1 1 1 1 (U₀ 0) (V₀ 0) Z₀ (W₀ 0) (W₀ 0)
       ∃ δ > 0, ∀ t ∈ Set.Ioo 0 δ,
         WeightedStiefel.stiefelExpCurve 1 (W₀ 0) xi t ∈
           Matrix.stiefelMatrixSet (Fin 3) (Fin 2) ∧
         wSubproblemObj (X 0) 1 1 1 1 (U₀ 0) (V₀ 0) Z₀ (W₀ 0)
             (WeightedStiefel.stiefelExpCurve 1 (W₀ 0) xi t) <
           wSubproblemObj (X 0) 1 1 1 1 (U₀ 0) (V₀ 0) Z₀ (W₀ 0) (W₀ 0)) ∧
      (let U₁ := uSubproblemUpdate (1 / 2) (1 / 2) 1 1 (W₀ 0) (U₀ 0)
       let V₁ := vSubproblemUpdate (1 / 2) (1 / 2) 1 1 (W₀ 0) (V₀ 0)
       let Z₁ := zSubproblemUpdate 1 1 W₀ Z₀
       U₁ ≠ 0 ∧ V₁ ≠ 0 ∧
         IsMinOn (uSubproblemObj (1 / 2) (1 / 2) 1 1 (W₀ 0) (U₀ 0)) Set.univ U₁ ∧
         IsMinOn (vSubproblemObj (1 / 2) (1 / 2) 1 1 (W₀ 0) (V₀ 0)) Set.univ V₁ ∧
         IsMinOn (zSubproblemObj 1 1 W₀ Z₀) Set.univ Z₁) ∧
      (W 0 = W₀ ∧ U 0 = U₀ ∧ V 0 = V₀ ∧ Z 0 = Z₀ ∧
        (∀ k t, W k t ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2)) ∧
        (∀ k, IsPAMStep X (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 1 1 1 1 1
          (W k) (U k) (V k) (Z k) (W (k + 1)) (U (k + 1)) (V (k + 1)) (Z (k + 1))) ∧
        Antitone (fun k ↦
          fedSSPPenaltyObj X (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 1 (W k) (U k) (V k) (Z k)) ∧
        Summable (fun k ↦ ∑ t : Fin 2, ‖W (k + 1) t - W k t‖ ^ 2) ∧
        Filter.Tendsto (fun k ↦ ‖Z (k + 1) - Z k‖) Filter.atTop (nhds 0)) ∧
      anomalyReconScore Z₀ xNorm < anomalyReconScore Z₀ xAnom ∧
      binaryRecall 29 1 + binaryFNR 29 1 = 1 ∧
      0 < binaryF1 29 2 1 ∧ binaryF1 29 2 1 < 1 := by
  let X0 : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then (2 : ℝ) else 0
  let X1 : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 2 ∧ j = 0 then (3 : ℝ) else if i = 0 ∧ j = 1 then (1 : ℝ) else 0
  let X : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ := ![X0, X1]
  let F0 : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i.1 = j.1 then (1 : ℝ) else 0
  let F1 : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if (i.1 = 0 ∧ j.1 = 0) ∨ (i.1 = 2 ∧ j.1 = 1) then (1 : ℝ) else 0
  let W₀ : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ := ![F0, F1]
  let M₀ : Matrix (Fin 3) (Fin 2) ℝ :=
    Matrix.of fun i j ↦ if i = 0 ∧ j = 0 then (3 : ℝ) else if i = 2 ∧ j = 0 then (4 : ℝ) else 0
  let U₀ : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ := fun _ ↦ M₀
  let V₀ : Fin 2 → Matrix (Fin 3) (Fin 2) ℝ := fun _ ↦ M₀
  let Z₀ : Matrix (Fin 3) (Fin 2) ℝ := F0
  have hX_ne : X 0 ≠ X 1 := by
    intro heq
    have h00 := congr_fun (congr_fun heq 0) 0
    simp [X, X0, X1] at h00
  have hW_ne : W₀ 0 ≠ W₀ 1 := by
    intro heq
    have h11 := congr_fun (congr_fun heq 1) 1
    simp [W₀, F0, F1] at h11
  have hF0 : F0 ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, ← Matrix.ext_iff]
    simp [F0, Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
  have hF1 : F1 ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := by
    rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff, ← Matrix.ext_iff]
    simp [F1, Fin.forall_fin_two, Matrix.mul_apply, Fin.sum_univ_three]
  have hW₀ : ∀ t : Fin 2, W₀ t ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := fun t ↦ by
    fin_cases t
    · exact hF0
    · exact hF1
  obtain ⟨W, U, V, Z, hW0, hU0, hV0, hZ0, hWk, hstep⟩ :=
    exists_pamSequence (by norm_num : 2 ≤ 3) X
      (lam1 := 1 / 2) (lam2 := 1 / 2) (p := 1 / 2) (q := 1 / 2)
      (beta1 := 1) (beta2 := 1) (beta3 := 1) (tau1 := 1) (tau2 := 1) (tau3 := 1) (tau4 := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) W₀ U₀ V₀ Z₀ hW₀
  obtain ⟨hanti, hsumW, _, _, _, hTendZ, _⟩ :=
    pamSequence_antitone_and_summable X
      (lam1 := 1 / 2) (lam2 := 1 / 2) (p := 1 / 2) (q := 1 / 2)
      (beta1 := 1) (beta2 := 1) (beta3 := 1) (tau1 := 1) (tau2 := 1) (tau3 := 1) (tau4 := 1)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) (by norm_num) (by norm_num) W U V Z
      (fun t ↦ by rw [hW0]; exact hW₀ t) hstep
  let eta := wSubproblemRiemGrad (X 0) 1 1 1 1 (U₀ 0) (V₀ 0) Z₀ (W₀ 0) (W₀ 0)
  let xi := -eta
  have heta_tan : WeightedStiefel.IsInWeightedStiefelTangent 1 (W₀ 0) eta :=
    isInWeightedStiefelTangent_wSubproblemRiemGrad
      (X 0) 1 1 1 1 (U₀ 0) (V₀ 0) Z₀ (W₀ 0) (hW₀ 0)
  have hxi_tan : WeightedStiefel.IsInWeightedStiefelTangent 1 (W₀ 0) xi :=
    (WeightedStiefel.mem_weightedStiefelTangentSubmodule_iff 1 (W₀ 0) xi).mp
      ((WeightedStiefel.weightedStiefelTangentSubmodule 1 (W₀ 0)).neg_mem
        ((WeightedStiefel.mem_weightedStiefelTangentSubmodule_iff 1 (W₀ 0) eta).mpr heta_tan))
  have heta_20 : eta 2 0 = -8 := by
    dsimp only [eta]
    rw [wSubproblemRiemGrad_eq_sub_symPart, wSubproblemEucGrad_def]
    simp [X, X0, W₀, F0, U₀, V₀, Z₀, M₀, Matrix.mul_apply, Fin.sum_univ_three]
    norm_num
  have heta_ne : eta ≠ 0 := by
    intro h0
    rw [h0, Matrix.zero_apply] at heta_20
    norm_num at heta_20
  have hdesc : ⟪eta, xi⟫_ℝ < 0 := by
    have hnorm : 0 < ‖eta‖ := norm_pos_iff.mpr heta_ne
    rw [inner_neg_right, real_inner_self_eq_norm_sq]
    exact neg_neg_of_pos (sq_pos_of_pos hnorm)
  obtain ⟨δ, hδpos, hδ⟩ :=
    exists_armijo_step_stiefelExpCurve (X 0) 1 1 1 1 (U₀ 0) (V₀ 0) Z₀ (W₀ 0) (hW₀ 0)
      hxi_tan hdesc (c := 1 / 2) (by norm_num) (by norm_num)
  have hkap_lt : Optimization.nonconvexLqThreshold ((1 / 2 : ℝ) / (1 + 1)) (1 / 2) < 2 := by
    rw [show ((1 / 2 : ℝ) / (1 + 1)) = 1 / 4 by norm_num, Optimization.nonconvexLqThreshold_half]
    have hrpow : (1 / 4 : ℝ) ^ (2 / 3 : ℝ) ≤ 1 :=
      Real.rpow_le_one (by norm_num) (by norm_num) (by norm_num)
    linarith
  have hsel_pos : 0 < scalarLqProxSelect ((1 / 2 : ℝ) / (1 + 1)) (1 / 2) 2 := by
    have hmem := scalarLqProxSelect_mem (q := 1 / 2)
      (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) / (1 + 1)) (by norm_num) (by norm_num) 2
    rw [lemma1_prox_iff (q := 1 / 2) (by norm_num : (0 : ℝ) < (1 / 2 : ℝ) / (1 + 1))
      (by norm_num) (by norm_num)] at hmem
    have habs2 : |(2 : ℝ)| = 2 := abs_of_pos (by norm_num)
    have hnot_lt : ¬ (2 < Optimization.nonconvexLqThreshold ((1 / 2 : ℝ) / (1 + 1)) (1 / 2)) :=
      hkap_lt.not_gt
    have hne : (2 : ℝ) ≠ Optimization.nonconvexLqThreshold ((1 / 2 : ℝ) / (1 + 1)) (1 / 2) :=
      hkap_lt.ne'
    have hsign2 : Real.sign (2 : ℝ) = 1 := Real.sign_of_pos (by norm_num)
    simp only [habs2, hnot_lt, ↓reduceIte, hne, hsign2, one_mul] at hmem
    rw [hmem]
    exact Optimization.nonconvexLqStationaryRoot_pos
      (by norm_num) (by norm_num) (by norm_num) hkap_lt
  have hU1_ne : uSubproblemUpdate (1 / 2) (1 / 2) 1 1 (W₀ 0) (U₀ 0) ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    rw [uSubproblemUpdate_def, Matrix.of_apply, Matrix.zero_apply] at h00
    have hc00 : uSubproblemCenter 1 1 (W₀ 0) (U₀ 0) 0 0 = 2 := by
      rw [uSubproblemCenter_def]
      simp [W₀, F0, U₀, M₀]
      norm_num
    rw [hc00] at h00
    exact hsel_pos.ne' h00
  have hV1_ne : vSubproblemUpdate (1 / 2) (1 / 2) 1 1 (W₀ 0) (V₀ 0) ≠ 0 := by
    intro h0
    have h00 := congr_fun (congr_fun h0 0) 0
    rw [vSubproblemUpdate_def] at h00
    dsimp only at h00
    rw [Matrix.of_apply, Matrix.zero_apply] at h00
    set B := vSubproblemCenter 1 1 (W₀ 0) (V₀ 0)
    have hB00 : B 0 0 = 2 := by
      dsimp only [B]
      rw [vSubproblemCenter_def]
      simp [W₀, F0, V₀, M₀]
      norm_num
    have hB01 : B 0 1 = 0 := by
      dsimp only [B]
      rw [vSubproblemCenter_def]
      simp [W₀, F0, V₀, M₀]
    have hB0_ne : B 0 ≠ 0 := fun hb0 ↦ by
      have := congr_fun hb0 0
      rw [hB00, Pi.zero_apply] at this
      norm_num at this
    have hBn0 : B.rowL2Norm 0 = 2 := by
      rw [Matrix.rowL2Norm_def, Fin.sum_univ_two, hB00, hB01]
      rw [show (2 : ℝ) ^ 2 + (0 : ℝ) ^ 2 = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [ite_eq_right hB0_ne, Pi.smul_apply, smul_eq_mul, hBn0, hB00,
      div_mul_cancel₀ _ two_ne_zero] at h00
    exact hsel_pos.ne' h00
  let xNorm : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun i : Fin 3 ↦ if i = 0 then (1 : ℝ) else 0
  let xAnom : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 fun i : Fin 3 ↦ if i = 2 then (2 : ℝ) else 0
  have hRecon : anomalyReconScore Z₀ xNorm < anomalyReconScore Z₀ xAnom := by
    have hZ₀' : Z₀ ∈ Matrix.stiefelMatrixSet (Fin 3) (Fin 2) := hF0
    rw [anomalyReconScore_eq_norm_sq_sub hZ₀', anomalyReconScore_eq_norm_sq_sub hZ₀']
    simp_rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_two]
    simp [Z₀, F0, xNorm, xAnom, Matrix.mulVec_apply, dotProduct]
  have hRecFNR : binaryRecall 29 1 + binaryFNR 29 1 = 1 :=
    binaryRecall_add_binaryFNR_eq_one (by norm_num)
  have hF1_eq : binaryF1 29 2 1 = 58 / 61 := by
    rw [binaryF1_eq_two_mul_div (by norm_num) (by norm_num)]
    norm_num
  refine ⟨X, W₀, U₀, V₀, Z₀, W, U, V, Z, xNorm, xAnom,
    hX_ne, hW_ne, hW₀, ?_, ?_, ?_, ?_, ?_, ?_, hRecon, hRecFNR, ?_, ?_⟩
  · rw [show (1 / 4 : ℝ) = (1 / 2 : ℝ) / (2 : ℕ) by norm_num]
    exact fedSSPConsensusObj_div_eq (by norm_num)
      X (1 / 2) (1 / 2) (1 / 2) (1 / 2) (fun _ ↦ Z₀) Z₀ (fun _ ↦ rfl)
  · exact fedSSPSplittingObj_le_fedSSPPenaltyObj
      X (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 1
      (by norm_num) (by norm_num) (by norm_num) W₀ U₀ V₀ Z₀
  · exact fedSSPPenaltyExtendedObj_eq_coe_of_stiefel
      X (1 / 2) (1 / 2) (1 / 2) (1 / 2) 1 1 1 W₀ U₀ V₀ Z₀ hW₀
  · exact ⟨δ, hδpos, fun t ht ↦ ⟨(hδ t ht).1, (hδ t ht).2.2⟩⟩
  · exact ⟨hU1_ne, hV1_ne,
      isMinOn_uSubproblemUpdate (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (W₀ 0) (U₀ 0),
      isMinOn_vSubproblemUpdate (by norm_num) (by norm_num) (by norm_num) (by norm_num)
        (W₀ 0) (V₀ 0),
      isMinOn_zSubproblemUpdate (by norm_num) W₀ Z₀⟩
  · exact ⟨hW0, hU0, hV0, hZ0, hWk, hstep, hanti, hsumW, hTendZ⟩
  · rw [hF1_eq]; norm_num
  · rw [hF1_eq]; norm_num

end JointIntendedDomainWitness

end Papers.arxiv_2503_23981
