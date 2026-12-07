module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hendrik Bernd Zarucha, Peter Jung, Giuseppe
   Caire, "Robustness of Covariance Estimators with Application in Activity Detection",
   arXiv:2510.07044 (v2), https://arxiv.org/abs/2510.07044. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_07044.Defs
public import TauCeti.Analysis.Matrix.SampleSecondMoment

import PaperLib.LinearAlgebra.Matrix.Woodbury
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Topology.Bases
import Papers.arxiv_2510_07044.SampleRate
import Papers.arxiv_2510_07044.TraceLogDet
import TauCeti.Analysis.Calculus.FDeriv.Det.Basic

/-!
# Coordinate Descent Convergence for Relaxed Maximum Likelihood Estimation

Fréchet differentiability of `relaxedMLObj`, sublevel compactness, rank-one Sherman--Morrison
updates, exact 1D minimization invariants, cluster-point convergence of cyclic coordinate descent,
and a `1 × 1` counterexample for raw initialization when $x^0 \ne 0$ in `arXiv:2510.07044v2`.

## Source correspondence & errata
* `Sections/proof_coordinate_descent.tex`:
  `\label{Lemma:ml_level_set_compact}`, `\label{Subsection:proof_coordinate_descent}`.
* `Sections/result_coordinate_descent.tex`:
  `\label{Algorithm:coord_desc}`, `\label{Theorem:coord_desc_convergence}`.
  Erratum (`Algorithm:coord_desc`, l. 22): $\Sigma' \leftarrow \Sigma^{-1}$ matches
  $(\mathcal{A}(x^0)+\Sigma)^{-1}$ only for $x^0 = 0$; nonzero $x^0$ uses `coordDescSeq`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_07044

open Filter Matrix Set Topology
open scoped ComplexOrder InnerProductSpace Matrix MatrixOrder

/-! ### 1. Fréchet Differentiability and First-Order Stationarity -/

section Differentiability

private lemma trace_vecMulVec_mul {M : ℕ} (a b : Fin M → ℂ) (B : Matrix (Fin M) (Fin M) ℂ) :
    (Matrix.vecMulVec a b * B).trace = b ⬝ᵥ (B *ᵥ a) := by
  simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Matrix.vecMulVec_apply, dotProduct,
    mulVec]
  rw [Finset.sum_comm]; simp_rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trace_codebookOp_mul_re {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (v : EuclideanSpace ℝ (Fin N)) (H : Matrix (Fin M) (Fin M) ℂ) :
    ((codebookOp A (realVecToComplex v)) * H).trace.re =
      ∑ n : Fin N, v n * (star (A.col n) ⬝ᵥ (H *ᵥ A.col n)).re := by
  rw [codebookOp_apply, Finset.sum_mul, Matrix.trace_sum, Complex.re_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ by
    simp [Matrix.trace_smul, realVecToComplex_apply, trace_vecMulVec_mul]

private lemma update_eq_add_smul_single {N : ℕ} (x : EuclideanSpace ℝ (Fin N)) (n : Fin N)
    (t : ℝ) :
    WithLp.toLp 2 (Function.update x.ofLp n (x n + t)) = x + t • EuclideanSpace.single n 1 := by
  ext k; by_cases hk : k = n <;> simp [hk]

open scoped Matrix.Norms.Operator in
/-- Fréchet differentiability of `relaxedMLObj A Sigma W` at every vector `x` where
$\mathcal{A}(x) + \Sigma$ is positive definite. -/
theorem hasFDerivAt_relaxedMLObj {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {Sigma : Matrix (Fin M) (Fin M) ℂ} (W : Matrix (Fin M) (Fin M) ℂ)
    {x : EuclideanSpace ℝ (Fin N)} (hZ : (codebookOp A (realVecToComplex x) + Sigma).PosDef) :
    HasFDerivAt (relaxedMLObj A Sigma W)
      (∑ n : Fin N,
        ((star (A.col n) ⬝ᵥ ((codebookOp A (realVecToComplex x) + Sigma)⁻¹ *ᵥ A.col n)).re -
          (star (A.col n) ⬝ᵥ (((codebookOp A (realVecToComplex x) + Sigma)⁻¹ * W *
            (codebookOp A (realVecToComplex x) + Sigma)⁻¹) *ᵥ A.col n)).re) •
          (EuclideanSpace.proj (𝕜 := ℝ) n)) x := by
  let Z := codebookOp A (realVecToComplex x) + Sigma
  let L : EuclideanSpace ℝ (Fin N) →L[ℝ] Matrix (Fin M) (Fin M) ℂ := ∑ n : Fin N,
    (EuclideanSpace.proj (𝕜 := ℝ) n).smulRight (Matrix.vecMulVec (A.col n) (star (A.col n)))
  have hL (v) : L v = codebookOp A (realVecToComplex v) := by
    simp [L, codebookOp_apply, realVecToComplex_apply, Complex.coe_smul]
  have hZmap : HasFDerivAt (fun y ↦ codebookOp A (realVecToComplex y) + Sigma) L x := by
    rw [show (fun y ↦ codebookOp A (realVecToComplex y) + Sigma) = fun y ↦ L y + Sigma from
      funext fun y ↦ by rw [hL]]; exact L.hasFDerivAt.add_const Sigma
  have hInv : HasFDerivAt (fun Y : Matrix (Fin M) (Fin M) ℂ ↦ Y⁻¹)
      (-ContinuousLinearMap.mulLeftRight ℝ (Matrix (Fin M) (Fin M) ℂ) Z⁻¹ Z⁻¹) Z := by
    rw [show (fun Y : Matrix (Fin M) (Fin M) ℂ ↦ Y⁻¹) = Ring.inverse from
      funext Matrix.nonsing_inv_eq_ringInverse]
    simpa only [← Ring.inverse_unit, IsUnit.unit_spec, ← Matrix.nonsing_inv_eq_ringInverse] using
      hasFDerivAt_ringInverse (𝕜 := ℝ) hZ.isUnit.unit
  let trW : Matrix (Fin M) (Fin M) ℂ →L[ℝ] ℝ := Complex.reCLM.comp
    ({ toFun := fun Y ↦ (Y * W).trace
       map_add' := fun X Y ↦ by rw [Matrix.add_mul, Matrix.trace_add]
       map_smul' := fun r Y ↦ by simp [Matrix.trace_smul]
       cont := continuous_id.matrix_trace.comp (continuous_id.mul continuous_const) } :
      Matrix (Fin M) (Fin M) ℂ →L[ℝ] ℂ)
  rw [show relaxedMLObj A Sigma W = (trW ∘ (fun Y ↦ Y⁻¹) ∘
      fun y ↦ codebookOp A (realVecToComplex y) + Sigma) +
      Real.log ∘ (Complex.reCLM ∘ det) ∘ fun y ↦ codebookOp A (realVecToComplex y) + Sigma from
    funext fun y ↦ by simp only [relaxedMLObj_apply, traceLogDetObj_apply, Pi.add_apply,
      Function.comp_apply, trW, Complex.reCLM_apply]; rfl]
  refine ((trW.hasFDerivAt.comp x (hInv.comp x hZmap)).add
    ((Real.hasDerivAt_log (posDef_det_re_pos hZ).ne').hasFDerivAt.comp x
      ((Complex.reCLM.hasFDerivAt.comp Z ((Matrix.hasFDerivAt_det
        ((Matrix.isUnit_iff_isUnit_det Z).mp hZ.isUnit)).restrictScalars ℝ)).comp x
        hZmap))).congr_fderiv ?_
  ext v
  change (-(Z⁻¹ * L v * Z⁻¹) * W).trace.re + (Z.det * (Z⁻¹ * L v).trace).re * (Z.det.re)⁻¹ = _
  rw [hL v, mul_comm _ (Z.det.re)⁻¹]
  have hcyc1 : (-(Z⁻¹ * codebookOp A (realVecToComplex v) * Z⁻¹) * W).trace.re =
      -(codebookOp A (realVecToComplex v) * (Z⁻¹ * W * Z⁻¹)).trace.re := by
    rw [Matrix.neg_mul, Matrix.trace_neg, Complex.neg_re, Matrix.mul_assoc Z⁻¹,
      Matrix.mul_assoc Z⁻¹, Matrix.trace_mul_comm Z⁻¹]; simp only [Matrix.mul_assoc]
  have hcyc2 : (Z.det.re)⁻¹ * (Z.det * (Z⁻¹ * codebookOp A (realVecToComplex v)).trace).re =
      (codebookOp A (realVecToComplex v) * Z⁻¹).trace.re := by
    rw [posDef_det_eq_ofReal_re hZ, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
      sub_zero, ← mul_assoc, inv_mul_cancel₀ (posDef_det_re_pos hZ).ne', one_mul,
      Matrix.trace_mul_comm]
  simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul]
  rw [hcyc1, hcyc2, trace_codebookOp_mul_re, trace_codebookOp_mul_re, neg_add_eq_sub,
    ← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Every coordinate-wise global minimum of `relaxedMLObj A Sigma W` over $\mathbb{R}_+^N$ is a
stationary point over $\mathbb{R}_+^N$ whenever $\Sigma \in \mathbb{HPD}^M$. -/
theorem isCoordWiseGlobalMin_imp_isStationaryPointOnNonneg {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℂ) {Sigma : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosDef)
    (W : Matrix (Fin M) (Fin M) ℂ) {x : EuclideanSpace ℝ (Fin N)}
    (hmin : IsCoordWiseGlobalMin (relaxedMLObj A Sigma W) x) :
    IsStationaryPointOnNonneg (relaxedMLObj A Sigma W) x := by
  rw [isCoordWiseGlobalMin_iff] at hmin
  have hf := hasFDerivAt_relaxedMLObj A W (posDef_codebookOp_add A hSigma hmin.1)
  rw [isStationaryPointOnNonneg_iff]; refine ⟨hmin.1, hf.differentiableAt, fun z hz ↦ ?_⟩
  rw [hf.fderiv]; simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply,
    EuclideanSpace.coe_proj, smul_eq_mul, PiLp.sub_apply]; refine Finset.sum_nonneg fun n _ ↦ ?_
  let Z := codebookOp A (realVecToComplex x) + Sigma; let e := EuclideanSpace.single n (1 : ℝ)
  let q := (star (A.col n) ⬝ᵥ (Z⁻¹ *ᵥ A.col n)).re
  let w := (star (A.col n) ⬝ᵥ ((Z⁻¹ * W * Z⁻¹) *ᵥ A.col n)).re
  let g := fun t : ℝ ↦ relaxedMLObj A Sigma W (x + t • e)
  have hg : HasDerivAt g (q - w) 0 := by
    refine ((by simpa using hf :
        HasFDerivAt (relaxedMLObj A Sigma W) _ (x + (0 : ℝ) • e)).comp_hasDerivAt 0 (by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const e).const_add x)).congr_deriv ?_
    simp only [FunLike.coe_sum, Finset.sum_apply, smul_apply, EuclideanSpace.coe_proj, smul_eq_mul,
      e, PiLp.single_apply]
    rw [Finset.sum_eq_single n (fun _ _ hkn ↦ by simp [hkn]) (by simp)]; dsimp [q, w, Z]; simp
  have hg_ge : ∀ t, -x n ≤ t → g 0 ≤ g t := fun t ht ↦ by
    simpa [g, e, update_eq_add_smul_single] using hmin.2 n (x n + t) (by linarith)
  rcases eq_or_lt_of_le (mem_nonnegVecSet.mp hmin.1 n) with hx0 | hxpos
  · exact mul_nonneg (ge_of_tendsto hg.tendsto_slope_zero_right <| by
      filter_upwards [self_mem_nhdsWithin] with t ht; simp only [smul_eq_mul, zero_add]
      exact mul_nonneg (inv_nonneg.mpr (mem_Ioi.mp ht).le)
        (sub_nonneg.mpr (hg_ge t (by linarith [mem_Ioi.mp ht]))))
      (by linarith [mem_nonnegVecSet.mp hz n])
  · have hqw : q - w = 0 := hg.deriv.symm.trans (IsLocalMin.deriv_eq_zero <| by
      filter_upwards [Ioo_mem_nhds (neg_lt_zero.mpr hxpos) hxpos] with t ht; exact hg_ge t ht.1.le)
    dsimp [q, w, Z] at hqw; rw [hqw, zero_mul]

end Differentiability

/-! ### 2. Level-Set Compactness for Relaxed Maximum Likelihood -/

section LevelSetCompact

open scoped Matrix.Norms.L2Operator in
/-- Every sublevel set $\{z \in \mathbb{R}_+^N : \mathrm{relaxedMLObj}(A, \Sigma, W, z) \le
\gamma\}$ is compact when $\mathcal{A}$ satisfies `HasSignedKernelCondition` and
$\Sigma, W \in \mathbb{HPD}^M$. -/
theorem isCompact_relaxedML_levelSet {M N S : ℕ} [NeZero M] (A : Matrix (Fin M) (Fin N) ℂ)
    (hSKC : HasSignedKernelCondition (codebookOp A) S)
    {Sigma W : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosDef) (hW : W.PosDef) (γ : ℝ) :
    IsCompact {z ∈ nonnegVecSet N | relaxedMLObj A Sigma W z ≤ γ} := by
  have hcont : ContinuousOn (relaxedMLObj A Sigma W) (nonnegVecSet N) := fun z hz ↦
    (hasFDerivAt_relaxedMLObj A W
      (posDef_codebookOp_add A hSigma hz)).continuousAt.continuousWithinAt
  have hK_closed :=
    hcont.preimage_isClosed_of_isClosed (isClosed_nonnegVecSet N) (isClosed_Iic (a := γ))
  have hH_sub : {codebookOp A (realVecToComplex z) + Sigma | z ∈ nonnegVecSet N} ⊆
      {Z | Z.PosDef} := fun _ ⟨_, hz, h⟩ ↦ h ▸ posDef_codebookOp_add A hSigma hz
  obtain ⟨α, hα⟩ := (isCompact_covEstimator_levelSet_left
    isSufficientlyConvexTuple_traceLogDet.toSufficientlyNiceTuple hH_sub
    ((isClosed_add_image_nonnegVecSet hSKC Sigma).preimage continuous_subtype_val) hW
    (γ - Real.log W.det.re)).isBounded.subset_closedBall (0 : Matrix (Fin M) (Fin M) ℂ)
  refine (isCompact_nnlr_levelSet hSKC (-Sigma) α).of_isClosed_subset hK_closed
    fun z ⟨hz1, hz2⟩ ↦ ⟨hz1, ?_⟩
  rw [relaxedMLObj_apply,
    traceLogDetObj_eq_covEstimatorObj_add_log_det (hH_sub ⟨z, hz1, rfl⟩) hW] at hz2
  simpa [sub_neg_eq_add, Metric.mem_closedBall, dist_zero_right] using
    hα ⟨⟨z, hz1, rfl⟩, by linarith⟩

end LevelSetCompact

/-! ### 3. Rank-One Sherman--Morrison and Exact 1D Coordinate Minimization -/

section RankOneAndMinimization

private lemma posDef_re_dotProduct_pos_and_eq {M : ℕ} {H : Matrix (Fin M) (Fin M) ℂ}
    (hH : H.PosDef) {a : Fin M → ℂ} (ha : a ≠ 0) :
    0 < (star a ⬝ᵥ (H *ᵥ a)).re ∧ star a ⬝ᵥ (H *ᵥ a) = ((star a ⬝ᵥ (H *ᵥ a)).re : ℂ) :=
  let h := RCLike.pos_iff.mp (hH.dotProduct_mulVec_pos ha); ⟨h.1, Complex.ext rfl h.2⟩

private lemma posDef_inv_mul_mul_inv {M : ℕ} {Z W : Matrix (Fin M) (Fin M) ℂ}
    (hZ : Z.PosDef) (hW : W.PosDef) : (Z⁻¹ * W * Z⁻¹).PosDef := by
  simpa only [hZ.inv.isHermitian.eq] using hW.conjTranspose_mul_mul_same hZ.inv.mulVec_injective

private lemma codebookOp_update_add {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    (Sigma : Matrix (Fin M) (Fin M) ℂ) (x : EuclideanSpace ℝ (Fin N)) (n : Fin N) (t : ℝ) :
    codebookOp A (realVecToComplex (WithLp.toLp 2 (Function.update x.ofLp n (x n + t)))) + Sigma =
      (codebookOp A (realVecToComplex x) + Sigma) +
        (t : ℂ) • Matrix.vecMulVec (A.col n) (star (A.col n)) := by
  rw [show realVecToComplex (WithLp.toLp 2 (Function.update x.ofLp n (x n + t))) =
      realVecToComplex x + Pi.single n (t : ℂ) by ext k; by_cases hk : k = n <;> simp [hk],
    map_add, add_right_comm]; congr 1
  rw [codebookOp_apply, Finset.sum_eq_single n (fun _ _ hkn ↦ by simp [hkn]) (by simp)]; simp

private lemma vecMulVec_mul_eq_smul_right {M : ℕ} (S : Matrix (Fin M) (Fin M) ℂ) (a b : Fin M → ℂ) :
    S * Matrix.vecMulVec a b * S = Matrix.vecMulVec (S *ᵥ a) (b ᵥ* S) := by
  ext i j; simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, mulVec, vecMul, dotProduct,
    Finset.sum_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma mem_nonnegVecSet_update_add {N : ℕ} {x : EuclideanSpace ℝ (Fin N)}
    (hx : x ∈ nonnegVecSet N) (n : Fin N) {r : ℝ} (hr : -x n ≤ r) :
    WithLp.toLp 2 (Function.update x.ofLp n (x n + r)) ∈ nonnegVecSet N :=
  mem_nonnegVecSet.mpr fun k ↦ if hk : k = n then by
    subst hk; simp only [Function.update_self]; linarith
  else by simp only [Function.update_of_ne hk]; exact mem_nonnegVecSet.mp hx k

/-- Positivity of the Sherman--Morrison denominator $1 + t (a^H Z^{-1} a)$ whenever
$Z$ and $Z + t a a^H$ are both Hermitian positive definite. -/
theorem one_add_mul_re_inv_pos_of_posDef {M : ℕ} {Z : Matrix (Fin M) (Fin M) ℂ} (hZ : Z.PosDef)
    {a : Fin M → ℂ} (ha : a ≠ 0) {t : ℝ}
    (hZt : (Z + (t : ℂ) • Matrix.vecMulVec a (star a)).PosDef) :
    0 < 1 + t * (star a ⬝ᵥ (Z⁻¹ *ᵥ a)).re := by
  let v := Z⁻¹ *ᵥ a; let q := (star a ⬝ᵥ v).re
  obtain ⟨hq_pos, hq_eq⟩ := posDef_re_dotProduct_pos_and_eq hZ.inv ha
  have hrank : Matrix.vecMulVec a (star a) *ᵥ v = (q : ℂ) • a := by
    ext i; simp only [mulVec, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul, dotProduct]
    simp_rw [mul_assoc, ← Finset.mul_sum]
    rw [show (∑ j, star a j * v j) = (q : ℂ) from hq_eq, mul_comm]
  have hpos_val := (posDef_re_dotProduct_pos_and_eq hZt
    fun h0 ↦ ha (hZ.inv.mulVec_injective (by simpa [v] using h0))).1
  rw [show star v ⬝ᵥ ((Z + (t : ℂ) • Matrix.vecMulVec a (star a)) *ᵥ v) =
      ((q * (1 + t * q) : ℝ) : ℂ) by
    have hZv : Z *ᵥ v = a := by dsimp [v]; rw [mulVec_mulVec,
      Matrix.mul_nonsing_inv Z ((Matrix.isUnit_iff_isUnit_det Z).mp hZ.isUnit), one_mulVec]
    have hva : star v ⬝ᵥ a = (q : ℂ) := by
      rw [show star v ⬝ᵥ a = star (star a ⬝ᵥ v) by simp [dotProduct, mul_comm],
        show star a ⬝ᵥ v = (q : ℂ) from hq_eq]; simp
    rw [Matrix.add_mulVec, dotProduct_add, hZv, Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul,
      hrank, dotProduct_smul, smul_eq_mul, hva]; push_cast; ring] at hpos_val
  rw [Complex.ofReal_re] at hpos_val; exact pos_of_mul_pos_right hpos_val hq_pos.le

/-- Rank-one Sherman--Morrison inverse formula along coordinate `n` for
$(\mathcal{A}(x') + \Sigma)^{-1}$. -/
theorem inv_codebookOp_update_add {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {Sigma : Matrix (Fin M) (Fin M) ℂ} {x : EuclideanSpace ℝ (Fin N)}
    (hZ : (codebookOp A (realVecToComplex x) + Sigma).PosDef) (n : Fin N) (ha : A.col n ≠ 0)
    {t : ℝ} (hZt : (codebookOp A (realVecToComplex
      (WithLp.toLp 2 (Function.update x.ofLp n (x n + t)))) + Sigma).PosDef) :
    (codebookOp A (realVecToComplex
        (WithLp.toLp 2 (Function.update x.ofLp n (x n + t)))) + Sigma)⁻¹ =
      (codebookOp A (realVecToComplex x) + Sigma)⁻¹ -
        ((t * (1 + t * (star (A.col n) ⬝ᵥ ((codebookOp A (realVecToComplex x) + Sigma)⁻¹ *ᵥ
          A.col n)).re)⁻¹ : ℝ) : ℂ) • ((codebookOp A (realVecToComplex x) + Sigma)⁻¹ *
            Matrix.vecMulVec (A.col n) (star (A.col n)) *
            (codebookOp A (realVecToComplex x) + Sigma)⁻¹) := by
  let Z := codebookOp A (realVecToComplex x) + Sigma; let a := A.col n
  rw [codebookOp_update_add] at hZt ⊢
  have hq_eq := (posDef_re_dotProduct_pos_and_eq hZ.inv ha).2
  rw [Matrix.sherman_morrison_inv_add_smul_vecMulVec hZ.isUnit (t : ℂ) (by
      rw [hq_eq]; exact_mod_cast (one_add_mul_re_inv_pos_of_posDef hZ ha hZt).ne'),
    vecMulVec_mul_eq_smul_right, hq_eq]; congr 2; push_cast; rw [div_eq_mul_inv]; simp

/-- Rank-one determinant identity along coordinate `n` for $\det(\mathcal{A}(x') + \Sigma)$. -/
theorem det_codebookOp_update_add {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {Sigma : Matrix (Fin M) (Fin M) ℂ} {x : EuclideanSpace ℝ (Fin N)}
    (hZ : (codebookOp A (realVecToComplex x) + Sigma).PosDef) (n : Fin N) (ha : A.col n ≠ 0)
    (t : ℝ) :
    (codebookOp A (realVecToComplex
        (WithLp.toLp 2 (Function.update x.ofLp n (x n + t)))) + Sigma).det =
      (codebookOp A (realVecToComplex x) + Sigma).det * ((1 + t * (star (A.col n) ⬝ᵥ
        ((codebookOp A (realVecToComplex x) + Sigma)⁻¹ *ᵥ A.col n)).re : ℝ) : ℂ) := by
  rw [codebookOp_update_add, show (t : ℂ) • Matrix.vecMulVec (A.col n) (star (A.col n)) =
      Matrix.vecMulVec ((t : ℂ) • A.col n) (star (A.col n)) by ext; simp,
    Matrix.det_add_vecMulVec hZ.isUnit]
  congr 1; rw [Matrix.mulVec_smul, dotProduct_smul, smul_eq_mul,
    (posDef_re_dotProduct_pos_and_eq hZ.inv ha).2]; push_cast; rfl

/-- Exact 1D objective difference formula along coordinate `n`. -/
theorem relaxedMLObj_update_add_sub {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {Sigma W : Matrix (Fin M) (Fin M) ℂ} {x : EuclideanSpace ℝ (Fin N)}
    (hZ : (codebookOp A (realVecToComplex x) + Sigma).PosDef) (n : Fin N) (ha : A.col n ≠ 0)
    {t : ℝ} (hZt : (codebookOp A (realVecToComplex
      (WithLp.toLp 2 (Function.update x.ofLp n (x n + t)))) + Sigma).PosDef) :
    let Z := codebookOp A (realVecToComplex x) + Sigma
    let q : ℝ := (star (A.col n) ⬝ᵥ (Z⁻¹ *ᵥ A.col n)).re
    let w : ℝ := (star (A.col n) ⬝ᵥ ((Z⁻¹ * W * Z⁻¹) *ᵥ A.col n)).re
    relaxedMLObj A Sigma W (WithLp.toLp 2 (Function.update x.ofLp n (x n + t))) -
        relaxedMLObj A Sigma W x = (Real.log (1 + t * q) + (w / q) / (1 + t * q)) - w / q := by
  intro Z q w
  have hden : 0 < 1 + t * q :=
    one_add_mul_re_inv_pos_of_posDef hZ ha (codebookOp_update_add A Sigma x n t ▸ hZt)
  have hq_pos : 0 < q := (posDef_re_dotProduct_pos_and_eq hZ.inv ha).1
  simp only [relaxedMLObj_apply, traceLogDetObj_apply]
  rw [inv_codebookOp_update_add A hZ n ha hZt, det_codebookOp_update_add A hZ n ha t,
    Matrix.sub_mul, Matrix.trace_sub, Complex.sub_re, Matrix.smul_mul, Matrix.trace_smul]
  simp only [smul_eq_mul, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    mul_zero, sub_zero]
  rw [Real.log_mul (posDef_det_re_pos hZ).ne' hden.ne']
  change ((Z⁻¹ * W).trace.re - t * (1 + t * q)⁻¹ *
    (Z⁻¹ * Matrix.vecMulVec (A.col n) (star (A.col n)) * Z⁻¹ * W).trace.re + _) - _ = _
  rw [show (Z⁻¹ * Matrix.vecMulVec (A.col n) (star (A.col n)) * Z⁻¹ * W).trace.re = w from
    congrArg Complex.re <| by rw [Matrix.mul_assoc Z⁻¹, Matrix.mul_assoc Z⁻¹,
      Matrix.trace_mul_comm Z⁻¹, Matrix.mul_assoc, Matrix.mul_assoc, trace_vecMulVec_mul,
      ← Matrix.mul_assoc]]
  have hq0 := hq_pos.ne'; have hd0 := hden.ne'
  linarith [show -(t * (1 + t * q)⁻¹ * w) = (w / q) / (1 + t * q) - w / q by field_simp; ring]

private lemma scalar_1d_min_ineq {c₀ a₀ u : ℝ} (hc₀ : 0 < c₀) (ha₀ : 0 < a₀) (hu : a₀ ≤ u) :
    Real.log (max a₀ c₀) + c₀ / max a₀ c₀ ≤ Real.log u + c₀ / u ∧
      (Real.log (max a₀ c₀) + c₀ / max a₀ c₀ = Real.log u + c₀ / u ↔ u = max a₀ c₀) := by
  let φ : ℝ → ℝ := fun z ↦ Real.log z + c₀ / z
  have hcont : ContinuousOn φ (Ioi 0) :=
    (Real.continuousOn_log.mono fun _ hz ↦ (mem_Ioi.mp hz).ne').add
      (continuousOn_const.div continuousOn_id fun _ hz ↦ (mem_Ioi.mp hz).ne')
  have hderiv : ∀ z ∈ Ioi (0 : ℝ), HasDerivAt φ ((z - c₀) / z ^ 2) z := fun z hz ↦ by
    have hz0 := (mem_Ioi.mp hz).ne'
    exact (((Real.hasDerivAt_log hz0).add ((hasDerivAt_id z).inv hz0 |>.const_mul c₀))
      |>.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ by simp [φ, div_eq_mul_inv]))
      |>.congr_deriv (by simp only [id_eq]; field_simp; ring)
  have hanti : StrictAntiOn φ (Ioc 0 c₀) := strictAntiOn_of_deriv_neg (convex_Ioc 0 c₀)
    (hcont.mono Ioc_subset_Ioi_self) fun z hz ↦ by
      rw [interior_Ioc] at hz; rw [(hderiv z hz.1).deriv]
      exact div_neg_of_neg_of_pos (sub_neg.mpr hz.2) (sq_pos_of_pos hz.1)
  have hmono : StrictMonoOn φ (Ici c₀) := strictMonoOn_of_deriv_pos (convex_Ici c₀)
    (hcont.mono fun _ hz ↦ hc₀.trans_le hz) fun z hz ↦ by
      rw [interior_Ici] at hz; rw [(hderiv z (hc₀.trans hz)).deriv]
      exact div_pos (sub_pos.mpr hz) (sq_pos_of_pos (hc₀.trans hz))
  rcases le_or_gt a₀ c₀ with hac | hac
  · rw [max_eq_right hac]; rcases le_or_gt u c₀ with huc | huc
    · exact ⟨hanti.antitoneOn ⟨ha₀.trans_le hu, huc⟩ (right_mem_Ioc.mpr hc₀) huc,
        ⟨fun h ↦ (hanti.injOn (right_mem_Ioc.mpr hc₀) ⟨ha₀.trans_le hu, huc⟩ h).symm,
          fun h ↦ h ▸ rfl⟩⟩
    · exact ⟨hmono.monotoneOn self_mem_Ici huc.le huc.le,
        ⟨fun h ↦ (hmono.injOn self_mem_Ici huc.le h).symm, fun h ↦ h ▸ rfl⟩⟩
  · rw [max_eq_left hac.le]; exact ⟨hmono.monotoneOn hac.le (hac.le.trans hu) hu,
      ⟨fun h ↦ (hmono.injOn hac.le (hac.le.trans hu) h).symm, fun h ↦ h ▸ rfl⟩⟩

private lemma coordDesc_1d_setup {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {Sigma W : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosDef) (hW : W.PosDef)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ nonnegVecSet N) (n : Fin N) (ha : A.col n ≠ 0) :
    let Z := codebookOp A (realVecToComplex x) + Sigma
    let q := (star (A.col n) ⬝ᵥ (Z⁻¹ *ᵥ A.col n)).re
    let w := (star (A.col n) ⬝ᵥ ((Z⁻¹ * W * Z⁻¹) *ᵥ A.col n)).re
    let tStar := coordDescStepSize (A.col n) W Z⁻¹ (x n)
    0 < q ∧ 0 < w ∧ 0 < 1 - x n * q ∧ 1 + tStar * q = max (1 - x n * q) (w / q) ∧ Z.PosDef ∧
      (codebookOp A (realVecToComplex
        (WithLp.toLp 2 (Function.update x.ofLp n (x n + tStar)))) + Sigma).PosDef := by
  let Z := codebookOp A (realVecToComplex x) + Sigma; have hZ := posDef_codebookOp_add A hSigma hx
  let q := (star (A.col n) ⬝ᵥ (Z⁻¹ *ᵥ A.col n)).re
  let w := (star (A.col n) ⬝ᵥ ((Z⁻¹ * W * Z⁻¹) *ᵥ A.col n)).re
  have hq_pos : 0 < q := (posDef_re_dotProduct_pos_and_eq hZ.inv ha).1
  have hw_pos : 0 < w := (posDef_re_dotProduct_pos_and_eq (posDef_inv_mul_mul_inv hZ hW) ha).1
  let tStar := coordDescStepSize (A.col n) W Z⁻¹ (x n)
  have huStar : 1 + tStar * q = max (1 - x n * q) (w / q) := by
    dsimp [tStar]; rw [coordDescStepSize_def]
    change 1 + max (-x n) ((w - q) * q⁻¹ ^ 2) * q = max (1 - x n * q) (w / q)
    rw [max_mul_of_nonneg _ _ hq_pos.le, add_max, show 1 + -x n * q = 1 - x n * q by ring,
      show 1 + (w - q) * q⁻¹ ^ 2 * q = w / q by field_simp [hq_pos.ne']; ring]
  have ha₀ : 0 < 1 - x n * q := by
    linarith [one_add_mul_re_inv_pos_of_posDef hZ ha (codebookOp_update_add A Sigma x n (-x n) ▸
      posDef_codebookOp_add A hSigma (mem_nonnegVecSet_update_add hx n (r := -x n) le_rfl))]
  exact ⟨hq_pos, hw_pos, ha₀, huStar, hZ, posDef_codebookOp_add A hSigma
    (mem_nonnegVecSet_update_add hx n (by rw [coordDescStepSize_def]; exact le_max_left _ _))⟩

/-- Exact 1D coordinate optimality: the coordinate descent update along coordinate `n` minimizes
`relaxedMLObj A Sigma W` over all non-negative choices of the `n`-th coordinate. -/
theorem relaxedMLObj_coordDescUpdate_le {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {Sigma W : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosDef) (hW : W.PosDef)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ nonnegVecSet N) (n : Fin N) (ha : A.col n ≠ 0)
    {s : ℝ} (hs : 0 ≤ s) :
    relaxedMLObj A Sigma W
        (coordDescUpdate A W n (x, (codebookOp A (realVecToComplex x) + Sigma)⁻¹)).1 ≤
      relaxedMLObj A Sigma W (WithLp.toLp 2 (Function.update x.ofLp n s)) := by
  obtain ⟨hq_pos, hw_pos, ha₀, huStar, hZ, hZtStar⟩ := coordDesc_1d_setup A hSigma hW hx n ha
  let q := (star (A.col n) ⬝ᵥ ((codebookOp A (realVecToComplex x) + Sigma)⁻¹ *ᵥ A.col n)).re
  let t := s - x n
  have hineq := huStar ▸ (scalar_1d_min_ineq (div_pos hw_pos hq_pos) ha₀
    (show 1 - x n * q ≤ 1 + t * q by
      linarith [mul_le_mul_of_nonneg_right (show -x n ≤ t by dsimp [t]; linarith) hq_pos.le])).1
  rw [coordDescUpdate_fst, show WithLp.toLp 2 (Function.update x.ofLp n s) =
    WithLp.toLp 2 (Function.update x.ofLp n (x n + t)) by simp only [t, add_sub_cancel]]
  linarith [relaxedMLObj_update_add_sub A (W := W) hZ n ha hZtStar,
    relaxedMLObj_update_add_sub A (W := W) hZ n ha (posDef_codebookOp_add A hSigma
      (mem_nonnegVecSet_update_add hx n (r := t) (by dsimp [t]; linarith))), hineq]

/-- Strict uniqueness of the 1D coordinate minimizer: the coordinate update preserves the objective
value if and only if the coordinate does not move. -/
theorem relaxedMLObj_coordDescUpdate_eq_iff {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {Sigma W : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosDef) (hW : W.PosDef)
    {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ nonnegVecSet N) (n : Fin N) (ha : A.col n ≠ 0) :
    relaxedMLObj A Sigma W
        (coordDescUpdate A W n (x, (codebookOp A (realVecToComplex x) + Sigma)⁻¹)).1 =
      relaxedMLObj A Sigma W x ↔
      (coordDescUpdate A W n (x, (codebookOp A (realVecToComplex x) + Sigma)⁻¹)).1 = x := by
  refine ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩
  obtain ⟨hq_pos, hw_pos, ha₀, huStar, hZ, hZtStar⟩ := coordDesc_1d_setup A hSigma hW hx n ha
  let Z := codebookOp A (realVecToComplex x) + Sigma
  let tStar := coordDescStepSize (A.col n) W Z⁻¹ (x n)
  let q := (star (A.col n) ⬝ᵥ (Z⁻¹ *ᵥ A.col n)).re
  let w := (star (A.col n) ⬝ᵥ ((Z⁻¹ * W * Z⁻¹) *ᵥ A.col n)).re
  rw [coordDescUpdate_fst] at heq ⊢; dsimp only at heq ⊢
  have heq_phi : Real.log (1 + tStar * q) + (w / q) / (1 + tStar * q) =
      Real.log 1 + (w / q) / 1 := by
    simp only [Real.log_one, zero_add, div_one]
    linarith [relaxedMLObj_update_add_sub A (W := W) hZ n ha hZtStar]
  have hu1 := (scalar_1d_min_ineq (div_pos hw_pos hq_pos) ha₀
    (by linarith [mul_nonneg (mem_nonnegVecSet.mp hx n) hq_pos.le])).2.mp (huStar ▸ heq_phi)
  have ht0 : tStar = 0 := (mul_eq_zero.mp (by linarith [huStar, hu1])).resolve_right hq_pos.ne'
  rw [show coordDescStepSize (A.col n) W Z⁻¹ (x n) = 0 from ht0, add_zero]
  ext k; by_cases hk : k = n <;> simp [hk]

/-- Inductive invariant for `coordDescState`: every iterate stays in $\mathbb{R}_+^N$, maintains the
exact inverse matrix $\Sigma'_j = (\mathcal{A}(x_j) + \Sigma)^{-1}$, and decreases the objective. -/
theorem coordDescState_invariant {M N : ℕ} [NeZero N] (A : Matrix (Fin M) (Fin N) ℂ)
    {Sigma W : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosDef) (hW : W.PosDef)
    (ha : ∀ n : Fin N, A.col n ≠ 0) (σ : Equiv.Perm (Fin N))
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ nonnegVecSet N) :
    ∀ j : ℕ,
      (coordDescState A Sigma W σ x₀ j).1 ∈ nonnegVecSet N ∧
      (coordDescState A Sigma W σ x₀ j).2 =
        (codebookOp A (realVecToComplex (coordDescState A Sigma W σ x₀ j).1) + Sigma)⁻¹ ∧
      relaxedMLObj A Sigma W (coordDescState A Sigma W σ x₀ (j + 1)).1 ≤
        relaxedMLObj A Sigma W (coordDescState A Sigma W σ x₀ j).1 := by
  have hmem_inv : ∀ j : ℕ, (coordDescState A Sigma W σ x₀ j).1 ∈ nonnegVecSet N ∧
      (coordDescState A Sigma W σ x₀ j).2 =
        (codebookOp A (realVecToComplex (coordDescState A Sigma W σ x₀ j).1) + Sigma)⁻¹ :=
    Nat.rec (by simp [hx₀]) fun j ⟨hxj, hSj⟩ ↦ by
      let n := σ ⟨j % N, Nat.mod_lt j (NeZero.pos N)⟩
      let x := (coordDescState A Sigma W σ x₀ j).1
      have hstep : -x n ≤ coordDescStepSize (A.col n) W
          (codebookOp A (realVecToComplex x) + Sigma)⁻¹ (x n) :=
        coordDescStepSize_def _ _ _ _ ▸ le_max_left _ _
      rw [coordDescState_succ, coordDescUpdate_fst, coordDescUpdate_snd, hSj]
      exact ⟨mem_nonnegVecSet_update_add hxj n hstep,
        (inv_codebookOp_update_add A (posDef_codebookOp_add A hSigma hxj) n (ha n)
          (posDef_codebookOp_add A hSigma (mem_nonnegVecSet_update_add hxj n hstep))).symm⟩
  intro j; rcases hmem_inv j with ⟨hxj, hSj⟩; refine ⟨hxj, hSj, ?_⟩
  let n := σ ⟨j % N, Nat.mod_lt j (NeZero.pos N)⟩
  have hle := relaxedMLObj_coordDescUpdate_le A hSigma hW hxj n (ha n)
    (s := (coordDescState A Sigma W σ x₀ j).1 n) (mem_nonnegVecSet.mp hxj n)
  rw [Function.update_eq_self] at hle; rw [coordDescState_succ]
  conv_lhs => rw [← Prod.mk.eta (p := coordDescState A Sigma W σ x₀ j), hSj]
  exact hle

end RankOneAndMinimization

/-! ### 4. Cluster-Point Convergence of Coordinate Descent -/

section Convergence

/-- Full row rank `Y.rank = M` (`M > 0`) implies `0 < K` and positive definiteness of
`Matrix.sampleCovariance Y`. -/
theorem posDef_sampleCov_of_rank_eq {M K : ℕ} [NeZero M] {Y : Matrix (Fin M) (Fin K) ℂ}
    (hY : Y.rank = M) : 0 < K ∧ (Matrix.sampleCovariance Y).PosDef := by
  have hK : 0 < K := lt_of_lt_of_le (NeZero.pos M)
    (hY ▸ by simpa [Matrix.rank] using LinearMap.finrank_range_le Y.mulVecLin)
  have hsurj : Function.Surjective Y.mulVecLin :=
    LinearMap.range_eq_top.mp (Submodule.eq_top_of_finrank_eq (by simpa [Matrix.rank] using hY))
  refine ⟨hK, (Matrix.posSemidef_sampleCovariance Y).posDef_iff_mulVec_injective.mpr fun u v huv ↦
    sub_eq_zero.mp ?_⟩
  have hYY : (Y * Yᴴ) *ᵥ (u - v) = 0 := (smul_eq_zero.mp (by
    simpa [Matrix.sampleCovariance_def, Matrix.smul_mulVec, Complex.coe_smul] using
      show Matrix.sampleCovariance Y *ᵥ (u - v) = 0 by
        rw [Matrix.mulVec_sub, huv, sub_self])).resolve_left
    (Complex.ofReal_ne_zero.mpr (one_div_ne_zero (Nat.cast_ne_zero.mpr hK.ne')))
  have hYh : Yᴴ *ᵥ (u - v) = 0 := dotProduct_star_self_eq_zero.mp <| by
    rw [Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose, ← Matrix.dotProduct_mulVec,
      Matrix.mulVec_mulVec, hYY, dotProduct_zero]
  obtain ⟨z, hz⟩ := hsurj (u - v); refine dotProduct_star_self_eq_zero.mp ?_
  calc star (u - v) ⬝ᵥ (u - v) = star (u - v) ⬝ᵥ (Y *ᵥ z) := congrArg (star _ ⬝ᵥ ·) hz.symm
    _ = star (Yᴴ *ᵥ (u - v)) ⬝ᵥ z := by
      rw [Matrix.dotProduct_mulVec, Matrix.star_mulVec, Matrix.conjTranspose_conjTranspose]
    _ = 0 := by rw [hYh, star_zero, zero_dotProduct]

open scoped Matrix.Norms.Operator in
private lemma continuousAt_coordDescUpdate_fst {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℂ)
    {Sigma : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosDef) (W : Matrix (Fin M) (Fin M) ℂ)
    (n : Fin N) (ha : A.col n ≠ 0) {x : EuclideanSpace ℝ (Fin N)} (hx : x ∈ nonnegVecSet N) :
    ContinuousAt (fun y ↦ (coordDescUpdate A W n
      (y, (codebookOp A (realVecToComplex y) + Sigma)⁻¹)).1) x := by
  let Zlin : EuclideanSpace ℝ (Fin N) →ₗ[ℝ] Matrix (Fin M) (Fin M) ℂ :=
    { toFun := fun y ↦ codebookOp A (realVecToComplex y)
      map_add' := fun u v ↦ by rw [realVecToComplex_add, map_add]
      map_smul' := fun r u ↦ by rw [realVecToComplex_smul, map_smul, Complex.coe_smul]; rfl }
  let Zmap := fun y ↦ Zlin y + Sigma
  have hZ_pd : (Zmap x).PosDef := posDef_codebookOp_add A hSigma hx
  have hInv_at : ContinuousAt (fun y ↦ (Zmap y)⁻¹) x := by
    rw [show (fun y ↦ (Zmap y)⁻¹) = Ring.inverse ∘ Zmap from
      funext fun y ↦ Matrix.nonsing_inv_eq_ringInverse (Zmap y)]
    have hunit := NormedRing.inverse_continuousAt hZ_pd.isUnit.unit; rw [IsUnit.unit_spec] at hunit
    exact hunit.comp (Zlin.continuous_of_finiteDimensional.add continuous_const).continuousAt
  let l1 : Matrix (Fin M) (Fin M) ℂ →ₗ[ℝ] ℝ :=
    { toFun := fun H ↦ (star (A.col n) ⬝ᵥ (H *ᵥ A.col n)).re
      map_add' := fun H₁ H₂ ↦ by simp [Matrix.add_mulVec, dotProduct_add]
      map_smul' := fun r H ↦ by simp [Matrix.smul_mulVec, dotProduct_smul] }
  have hq := l1.continuous_of_finiteDimensional.continuousAt.comp hInv_at
  have hw := l1.continuous_of_finiteDimensional.continuousAt.comp
    ((hInv_at.mul (continuousAt_const (y := W))).mul hInv_at)
  change ContinuousAt (fun y ↦ (coordDescUpdate A W n (y, (Zmap y)⁻¹)).1) x
  rw [show (fun y ↦ (coordDescUpdate A W n (y, (Zmap y)⁻¹)).1) = fun y ↦
      y + (coordDescStepSize (A.col n) W (Zmap y)⁻¹ (y n)) • EuclideanSpace.single n 1 from
    funext fun y ↦ by rw [coordDescUpdate_fst, update_eq_add_smul_single]]
  simp_rw [coordDescStepSize_def]
  exact continuousAt_id.add ((((PiLp.continuous_apply 2 _ n).continuousAt.neg).max
    ((hw.sub hq).mul ((hq.inv₀ (posDef_re_dotProduct_pos_and_eq hZ_pd.inv ha).1.ne').pow 2))).smul
      continuousAt_const)

/-- Cluster-point convergence for `coordDescSeq` with an arbitrary `W.PosDef`: every cluster point
is both a stationary point and a coordinate-wise global minimum of `relaxedMLObj A Sigma W` over
$\mathbb{R}_+^N$. -/
theorem coordDescSeq_clusterPt_of_posDef {M N S : ℕ} [NeZero M] [NeZero N]
    {A : Matrix (Fin M) (Fin N) ℂ} (hSKC : HasSignedKernelCondition (codebookOp A) S)
    {Sigma W : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosDef) (hW : W.PosDef)
    (σ : Equiv.Perm (Fin N)) {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ nonnegVecSet N)
    {xStar : EuclideanSpace ℝ (Fin N)}
    (hclust : MapClusterPt xStar atTop (coordDescSeq A Sigma W σ x₀)) :
    IsStationaryPointOnNonneg (relaxedMLObj A Sigma W) xStar ∧
      IsCoordWiseGlobalMin (relaxedMLObj A Sigma W) xStar := by
  have ha := col_ne_zero_of_hasSignedKernelCondition hSKC
  let st := coordDescState A Sigma W σ x₀; let f := relaxedMLObj A Sigma W
  let U : Fin N → EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin N) := fun n x ↦
    (coordDescUpdate A W n (x, (codebookOp A (realVecToComplex x) + Sigma)⁻¹)).1
  have hinv := coordDescState_invariant A hSigma hW ha σ hx₀
  have hanti : Antitone (fun j ↦ f (st j).1) := antitone_nat_of_succ_le fun j ↦ (hinv j).2.2
  have hf_lim : Tendsto (fun j ↦ f (st j).1) atTop (𝓝 (⨅ j, f (st j).1)) :=
    let ⟨B, hB⟩ := ((isCompact_relaxedML_levelSet A hSKC hSigma hW (f x₀)).image_of_continuousOn
      fun z hz ↦ (hasFDerivAt_relaxedMLObj A W
        (posDef_codebookOp_add A hSigma hz.1)).continuousAt.continuousWithinAt).bddBelow
    tendsto_atTop_ciInf hanti ⟨B, by rintro _ ⟨j, rfl⟩; exact hB ⟨(st j).1, ⟨(hinv j).1,
      by simpa only [st, coordDescState_zero] using hanti (Nat.zero_le j)⟩, rfl⟩⟩
  have hlim_val : ∀ {g : ℕ → ℕ} {z}, Tendsto g atTop atTop →
      Tendsto (fun k ↦ (st (g k)).1) atTop (𝓝 z) → z ∈ nonnegVecSet N ∧ f z = ⨅ j, f (st j).1 :=
    fun {g z} hg hz ↦ let hzm : z ∈ nonnegVecSet N :=
      (isClosed_nonnegVecSet N).mem_of_tendsto hz (Eventually.of_forall fun k ↦ (hinv (g k)).1)
    ⟨hzm, tendsto_nhds_unique ((hasFDerivAt_relaxedMLObj A W
      (posDef_codebookOp_add A hSigma hzm)).continuousAt.tendsto.comp hz) (hf_lim.comp hg)⟩
  obtain ⟨φ, hφ_mono, hφ_lim⟩ := hclust.tendsto_subseq
  have hφ_lim' : Tendsto (fun k ↦ (st (φ k + 1)).1) atTop (𝓝 xStar) := by
    simpa only [Function.comp_def, coordDescSeq_def] using hφ_lim
  obtain ⟨hxStar, hfxStar⟩ := hlim_val
    (tendsto_atTop_mono (fun k ↦ Nat.le_add_right (φ k) 1) hφ_mono.tendsto_atTop) hφ_lim'
  obtain ⟨r₀, hr₀⟩ := Finite.exists_infinite_fiber
    (fun k : ℕ ↦ (⟨(φ k + 1) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N))
  obtain ⟨ψ, hψ_mono, hψ_mod⟩ := extraction_of_frequently_atTop (frequently_atTop.mpr fun K ↦
    let ⟨k, hk_eq, hk_ge⟩ := (Set.infinite_coe_iff.mp hr₀).exists_gt K
    ⟨k, hk_ge.le, show (φ k + 1) % N = r₀.val from congrArg Fin.val hk_eq⟩)
  let m : ℕ → ℕ := fun k ↦ φ (ψ k) + 1
  have hadvance : ∀ d : ℕ, Tendsto (fun k ↦ (st (m k + d)).1) atTop (𝓝 xStar) →
      U (σ ⟨(r₀.val + d) % N, Nat.mod_lt _ (NeZero.pos N)⟩) xStar = xStar ∧
        Tendsto (fun k ↦ (st (m k + (d + 1))).1) atTop (𝓝 xStar) := fun d hd_lim ↦ by
    let idx := σ ⟨(r₀.val + d) % N, Nat.mod_lt _ (NeZero.pos N)⟩
    have hU_lim : Tendsto (fun k ↦ (st (m k + (d + 1))).1) atTop (𝓝 (U idx xStar)) := by
      simp_rw [show ∀ k, (st (m k + (d + 1))).1 = U idx (st (m k + d)).1 from fun k ↦ by
        have hfin : (⟨(m k + d) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) =
            ⟨(r₀.val + d) % N, Nat.mod_lt _ (NeZero.pos N)⟩ := Fin.ext <| by
          dsimp only [m]; rw [Nat.add_mod, hψ_mod k]
          conv_lhs => rw [← Nat.mod_eq_of_lt r₀.2, ← Nat.add_mod]
        dsimp [U, st, idx]; rw [← Nat.add_assoc, coordDescState_succ, hfin,
          ← Prod.mk.eta (p := coordDescState A Sigma W σ x₀ (m k + d)), (hinv (m k + d)).2.1]]
      exact (continuousAt_coordDescUpdate_fst A hSigma W idx (ha idx) hxStar).tendsto.comp hd_lim
    have hfix_d := (relaxedMLObj_coordDescUpdate_eq_iff A hSigma hW hxStar idx (ha idx)).mp
      ((hlim_val (tendsto_atTop_mono (fun k ↦ Nat.le_add_right (m k) (d + 1))
        (tendsto_atTop_mono (fun k ↦ Nat.le_add_right _ 1)
          (hφ_mono.comp hψ_mono).tendsto_atTop)) hU_lim).2.trans hfxStar.symm)
    exact ⟨hfix_d, hfix_d ▸ hU_lim⟩
  have hlim_all : ∀ d : ℕ, Tendsto (fun k ↦ (st (m k + d)).1) atTop (𝓝 xStar) := Nat.rec
    (by simpa only [Nat.add_zero, m, Function.comp_def] using hφ_lim'.comp hψ_mono.tendsto_atTop)
    fun d ih ↦ (hadvance d ih).2
  have hfix : ∀ n : Fin N, U n xStar = xStar := fun n ↦ by
    let k₀ := σ.symm n; let d := (k₀.val + N - r₀.val) % N
    have hd_mod : (r₀.val + d) % N = k₀.val := by
      rw [Nat.add_mod, show d % N = (k₀.val + N - r₀.val) % N from Nat.mod_mod _ N, ← Nat.add_mod,
        show r₀.val + (k₀.val + N - r₀.val) = k₀.val + N by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt k₀.2]
    have hfin : (⟨(r₀.val + d) % N, Nat.mod_lt _ (NeZero.pos N)⟩ : Fin N) = k₀ := Fin.ext hd_mod
    simpa [hfin, k₀] using (hadvance d (hlim_all d)).1
  have hcmin : IsCoordWiseGlobalMin f xStar := (isCoordWiseGlobalMin_iff _ _).mpr
    ⟨hxStar, fun n s hs ↦ by
      conv_lhs => rw [← hfix n]
      exact relaxedMLObj_coordDescUpdate_le A hSigma hW hxStar n (ha n) hs⟩
  exact ⟨isCoordWiseGlobalMin_imp_isStationaryPointOnNonneg A hSigma W hcmin, hcmin⟩

/-- Any cluster point of cyclic coordinate descent (`coordDescSeq`) under the signed kernel
condition and a full-row-rank measurement matrix `Y` is a stationary point and a coordinate-wise
global minimum of `relaxedMLObj A Sigma (Matrix.sampleCovariance Y)` over $\mathbb{R}_+^N$. -/
theorem coordDescSeq_clusterPt_stationary_and_coordMin {M N S K : ℕ} [NeZero M] [NeZero N]
    {A : Matrix (Fin M) (Fin N) ℂ} (hSKC : HasSignedKernelCondition (codebookOp A) S)
    {Sigma : Matrix (Fin M) (Fin M) ℂ} (hSigma : Sigma.PosDef)
    {Y : Matrix (Fin M) (Fin K) ℂ} (hY : Y.rank = M) (σ : Equiv.Perm (Fin N))
    {x₀ : EuclideanSpace ℝ (Fin N)} (hx₀ : x₀ ∈ nonnegVecSet N)
    {xStar : EuclideanSpace ℝ (Fin N)}
    (hclust :
      MapClusterPt xStar atTop (coordDescSeq A Sigma (Matrix.sampleCovariance Y) σ x₀)) :
    IsStationaryPointOnNonneg (relaxedMLObj A Sigma (Matrix.sampleCovariance Y)) xStar ∧
      IsCoordWiseGlobalMin (relaxedMLObj A Sigma (Matrix.sampleCovariance Y)) xStar :=
  coordDescSeq_clusterPt_of_posDef hSKC hSigma (posDef_sampleCov_of_rank_eq hY).2 σ hx₀ hclust

/-- For zero initialization $x^0 = 0$, the verbatim algorithm initialization $\Sigma' \leftarrow
\Sigma^{-1}$ (`coordDescSeqRaw`) has the same cluster-point optimality guarantee. -/
theorem coordDescSeqRaw_zero_init_clusterPt_stationary_and_coordMin {M N S K : ℕ}
    [NeZero M] [NeZero N] {A : Matrix (Fin M) (Fin N) ℂ}
    (hSKC : HasSignedKernelCondition (codebookOp A) S) {Sigma : Matrix (Fin M) (Fin M) ℂ}
    (hSigma : Sigma.PosDef) {Y : Matrix (Fin M) (Fin K) ℂ} (hY : Y.rank = M)
    (σ : Equiv.Perm (Fin N)) {xStar : EuclideanSpace ℝ (Fin N)}
    (hclust :
      MapClusterPt xStar atTop (coordDescSeqRaw A Sigma (Matrix.sampleCovariance Y) σ 0)) :
    IsStationaryPointOnNonneg (relaxedMLObj A Sigma (Matrix.sampleCovariance Y)) xStar ∧
      IsCoordWiseGlobalMin (relaxedMLObj A Sigma (Matrix.sampleCovariance Y)) xStar :=
  coordDescSeq_clusterPt_stationary_and_coordMin hSKC hSigma hY σ (zero_mem_nonnegVecSet N) <|
    (funext fun j ↦
      coordDescSeqRaw_zero_init_eq A Sigma (Matrix.sampleCovariance Y) σ j) ▸ hclust

end Convergence

/-! ### 5. Counterexample for Raw Initialization with Nonzero $x^0$ -/

section Counterexample

/-- Explicit `1 × 1` counterexample satisfying all hypotheses of the convergence theorem (with
$S = 0 \le \lceil \frac{1}{2} M^2 \rceil - 1$, $\Sigma \in \mathbb{HPD}^1$, $\mathrm{rank}(Y) = 1$,
and $x^0 \in \mathbb{R}_+^1 \setminus \{0\}$) where the raw initialization $\Sigma'_0 =
\Sigma^{-1}$ produces a constant sequence converging to $x^* = (4)$ that is neither stationary nor a
coordinate-wise global minimum. -/
theorem not_stationary_coordDescSeqRaw_nonzero_init :
    HasSignedKernelCondition (codebookOp (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 ∧
      ((0 : ℤ) ≤ ⌈(1 / 2 : ℝ) * (1 : ℝ) ^ 2⌉ - 1) ∧ (1 : Matrix (Fin 1) (Fin 1) ℂ).PosDef ∧
      (2 : Matrix (Fin 1) (Fin 1) ℂ).rank = 1 ∧ EuclideanSpace.single 0 (1 : ℝ) ∈ nonnegVecSet 1 ∧
      MapClusterPt (EuclideanSpace.single 0 (4 : ℝ)) atTop
        (coordDescSeqRaw (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)
          (Matrix.sampleCovariance (2 : Matrix (Fin 1) (Fin 1) ℂ)) (Equiv.refl (Fin 1))
          (EuclideanSpace.single 0 1)) ∧
      ¬ IsStationaryPointOnNonneg (relaxedMLObj (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (1 : Matrix (Fin 1) (Fin 1) ℂ) (Matrix.sampleCovariance (2 : Matrix (Fin 1) (Fin 1) ℂ)))
        (EuclideanSpace.single 0 (4 : ℝ)) ∧
      ¬ IsCoordWiseGlobalMin (relaxedMLObj (1 : Matrix (Fin 1) (Fin 1) ℂ)
        (1 : Matrix (Fin 1) (Fin 1) ℂ) (Matrix.sampleCovariance (2 : Matrix (Fin 1) (Fin 1) ℂ)))
        (EuclideanSpace.single 0 (4 : ℝ)) := by
  have h11 (X Y : Matrix (Fin 1) (Fin 1) ℂ) (h : X 0 0 = Y 0 0) : X = Y := by
    ext i j; rw [Subsingleton.elim i 0, Subsingleton.elim j 0]; exact h
  have hv1 (u v : EuclideanSpace ℝ (Fin 1)) (h : u 0 = v 0) : u = v := by
    ext i; rw [Subsingleton.elim i 0]; exact h
  have hcol : (1 : Matrix (Fin 1) (Fin 1) ℂ).col 0 = fun _ ↦ 1 :=
    funext fun i ↦ by rw [Subsingleton.elim i 0]; simp
  have hquad (H : Matrix (Fin 1) (Fin 1) ℂ) : star ((1 : Matrix (Fin 1) (Fin 1) ℂ).col 0) ⬝ᵥ
      (H *ᵥ (1 : Matrix (Fin 1) (Fin 1) ℂ).col 0) = H 0 0 := by simp [hcol, dotProduct, mulVec]
  have hW : Matrix.sampleCovariance (2 : Matrix (Fin 1) (Fin 1) ℂ) = (4 : ℂ) • 1 := h11 _ _ (by
    simp [Matrix.sampleCovariance_apply, map_ofNat,
      show (2 : Matrix (Fin 1) (Fin 1) ℂ) 0 0 = 2 by simp [← one_add_one_eq_two]]; norm_num)
  have hstep (x c : ℝ) : coordDescStepSize ((1 : Matrix (Fin 1) (Fin 1) ℂ).col 0)
      (Matrix.sampleCovariance (2 : Matrix (Fin 1) (Fin 1) ℂ))
      ((c : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) x =
      max (-x) ((4 * c ^ 2 - c) * c⁻¹ ^ 2) := by
    rw [coordDescStepSize_def, hquad, hquad, hW]; simp [Matrix.smul_apply, Matrix.one_apply_eq]
    ring_nf
  have hskc : HasSignedKernelCondition (codebookOp (1 : Matrix (Fin 1) (Fin 1) ℂ)) 0 := by
    rw [hasSignedKernelCondition_def]; intro v hv _ hne; exfalso; apply hne
    ext i; rw [Subsingleton.elim i 0]
    simpa [codebookOp_apply, hcol, Matrix.vecMulVec_apply] using
      congrArg (fun M ↦ M 0 0) (LinearMap.mem_ker.mp hv)
  have hrank : (2 : Matrix (Fin 1) (Fin 1) ℂ).rank = 1 := by
    have h2 : (2 : Matrix (Fin 1) (Fin 1) ℂ) = (2 : ℂ) • 1 :=
      h11 _ _ (by simp [← one_add_one_eq_two])
    rw [Matrix.rank, LinearMap.range_eq_top.mpr fun w ↦ ⟨(2⁻¹ : ℂ) • w, by
      ext i; rw [Subsingleton.elim i 0]; simp [h2]⟩]; simp
  have hstate : ∀ j : ℕ, coordDescStateRaw (1 : Matrix (Fin 1) (Fin 1) ℂ) 1
      (Matrix.sampleCovariance (2 : Matrix (Fin 1) (Fin 1) ℂ)) (Equiv.refl (Fin 1))
      (EuclideanSpace.single 0 1) (j + 1) =
      (EuclideanSpace.single 0 4, (4⁻¹ : ℂ) • (1 : Matrix (Fin 1) (Fin 1) ℂ)) := by
    have hvec : Matrix.vecMulVec ((1 : Matrix (Fin 1) (Fin 1) ℂ).col 0)
        (star ((1 : Matrix (Fin 1) (Fin 1) ℂ).col 0)) = 1 :=
      h11 _ _ (by simp [hcol, Matrix.vecMulVec_apply])
    have hinv1 : (1 : Matrix (Fin 1) (Fin 1) ℂ)⁻¹ = ((1 : ℝ) : ℂ) • 1 :=
      (Matrix.inv_eq_right_inv (Matrix.mul_one _)).trans (by simp)
    refine Nat.rec ?_ fun j ih ↦ ?_
    · rw [coordDescStateRaw_succ, coordDescStateRaw_zero,
        Subsingleton.elim (Equiv.refl (Fin 1) _) 0, Prod.ext_iff, coordDescUpdate_fst,
        coordDescUpdate_snd]; dsimp only; rw [hinv1, hstep, hquad]
      exact ⟨hv1 _ _ (by simp), h11 _ _ (by simp [hvec]; norm_num)⟩
    · rw [coordDescStateRaw_succ, ih, Subsingleton.elim (Equiv.refl (Fin 1) _) 0, Prod.ext_iff,
        coordDescUpdate_fst, coordDescUpdate_snd]; dsimp only
      rw [show (4⁻¹ : ℂ) = ((4⁻¹ : ℝ) : ℂ) by push_cast; rfl, hstep, hquad]
      exact ⟨hv1 _ _ (by simp; norm_num), h11 _ _ (by simp [hvec]; norm_num)⟩
  have hnot_stat : ¬ IsStationaryPointOnNonneg (relaxedMLObj (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (1 : Matrix (Fin 1) (Fin 1) ℂ) (Matrix.sampleCovariance (2 : Matrix (Fin 1) (Fin 1) ℂ)))
      (EuclideanSpace.single 0 (4 : ℝ)) := by
    intro hstat; let A : Matrix (Fin 1) (Fin 1) ℂ := 1
    let xStar : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 4
    have hxStar : xStar ∈ nonnegVecSet 1 :=
      mem_nonnegVecSet.mpr fun i ↦ by rw [Subsingleton.elim i 0]; simp [xStar]
    have hZinv : (codebookOp A (realVecToComplex xStar) + 1)⁻¹ = (5⁻¹ : ℂ) • 1 := by
      rw [h11 (codebookOp A (realVecToComplex xStar) + 1) ((5 : ℂ) • 1) (by
        simp [codebookOp_apply, realVecToComplex_apply, xStar, A, hcol, Matrix.vecMulVec_apply]
        norm_num)]
      exact Matrix.inv_eq_right_inv (h11 _ _ (by norm_num))
    have hdir := ((isStationaryPointOnNonneg_iff _ _).mp hstat).2.2 0 (zero_mem_nonnegVecSet 1)
    rw [(hasFDerivAt_relaxedMLObj A (Matrix.sampleCovariance (2 : Matrix (Fin 1) (Fin 1) ℂ))
      (posDef_codebookOp_add A Matrix.PosDef.one hxStar)).fderiv] at hdir
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, smul_apply,
      EuclideanSpace.coe_proj, smul_eq_mul, zero_sub, PiLp.neg_apply, PiLp.single_apply,
      Fin.isValue, ↓reduceIte] at hdir
    rw [hZinv] at hdir; dsimp [A] at hdir; rw [hW, hquad, hquad] at hdir
    simp at hdir; norm_num at hdir
  refine ⟨hskc, by norm_num, Matrix.PosDef.one, hrank,
    mem_nonnegVecSet.mpr fun i ↦ by rw [Subsingleton.elim i 0]; simp, ?_, hnot_stat,
    fun hcmin ↦ hnot_stat
      (isCoordWiseGlobalMin_imp_isStationaryPointOnNonneg _ Matrix.PosDef.one _ hcmin)⟩
  rw [show coordDescSeqRaw (1 : Matrix (Fin 1) (Fin 1) ℂ) (1 : Matrix (Fin 1) (Fin 1) ℂ)
      (Matrix.sampleCovariance (2 : Matrix (Fin 1) (Fin 1) ℂ)) (Equiv.refl (Fin 1))
      (EuclideanSpace.single 0 1) = fun _ ↦ EuclideanSpace.single 0 (4 : ℝ) from
    funext fun j ↦ by rw [coordDescSeqRaw_def, hstate j]]
  exact tendsto_const_nhds.mapClusterPt

end Counterexample

end Papers.arxiv_2510_07044
