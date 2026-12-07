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

public import Papers.arxiv_2502_11302.InfeasibilityConvergence
public import Papers.arxiv_2502_11302.StationarityConsequences

import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.InnerProductSpace.Convex

/-!
# Non-Degenerate Two-Dimensional Main Convergence Witness (`arXiv:2502.11302v1`)

Constructs an explicit two-dimensional (`n = 2, q = 2`) nonlinearly constrained problem,
distinct noisy evaluation oracle, proper open convex bounded domain, and non-terminating
interior-point run satisfying all standing convergence hypotheses simultaneously, and
instantiates the finite-threshold stationarity, gradient-infeasibility, and reciprocal
step-size guarantees.

## Main declarations

- `exists_nonlinear_main_convergence_witness_fin2`: joint two-dimensional witness for
  `AssumptionErr0`, `TrialSegInDomain`, `AssumptionBounded`, `AssumptionSBounded`,
  `AssumptionSigmaJ`, `AssumptionNoiseLevel`, and `IsAlgoRun`, with non-constant true objective
  gradient, full-row-rank nonzero constraint Jacobian, distinct noisy oracle components, nonzero
  noisy and noiseless search directions at every iteration, and direct instantiations of
  `thm_main1`, `thm_main1_part2`, `thm_Jc`, and `exists_inv_alphaMaxSeq_le`.

## Source correspondence

* `body.tex` (`arXiv:2502.11302v1`), `body.tex:984-1044`, and
  `appendix.tex`, `appendix.tex:3-63`.
-/

public section

open Filter Matrix Set
open scoped BigOperators InnerProductSpace Matrix.Norms.L2Operator MatrixOrder Topology

namespace Papers.arxiv_2502_11302

noncomputable section

section MainConvergenceWitness

/-! ### 1. Problem, Distinct Noisy Oracle, and Calculus Identities on `Fin 2` -/

private def mcX : Set (EuclideanSpace ℝ (Fin 2)) := Metric.ball 0 1

private def mcP : NlpProblem 2 2 where
  fBar0 x := (x 0 ^ 2 + x 1 ^ 2) / 4
  cBarI x := (17 / 32 : ℝ) • x - (2 : ℝ) • onesVec 2

private def mcSVal (t : ℝ) : ℝ := max (9 / 4 - t / 2) 1
private def mcDsVal (t : ℝ) : ℝ := (t / 4) / mcSVal t
private def mcYVal (t : ℝ) : ℝ := (1 - mcDsVal t) / mcSVal t
private def mcYOf (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ mcYVal (x i)

private def mcO : NoisyOracle 2 2 where
  f0 x := mcP.fBar0 x + 1 / 16
  g0 x := (1 / 2 : ℝ) • x - (1 / 2 : ℝ) • mcYOf x
  cI x := (1 / 2 : ℝ) • x - (9 / 4 : ℝ) • onesVec 2
  JI _ := (1 / 2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

private def mcNoise : NoiseBounds := ⟨4, 1, 4, 1 / 32⟩
private def mcParams : AlgoParams := AlgoParams.standard

private lemma mc_norm_fin2_sq (x : EuclideanSpace ℝ (Fin 2)) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]; simp [Real.norm_eq_abs, sq_abs]
private lemma mc_norm_ones : ‖onesVec 2‖ = Real.sqrt 2 := by simpa using norm_onesVec 2

private lemma mc_l2_opNorm_one_fin2 : ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖ = 1 := by
  rw [← Matrix.diagonal_one, Matrix.l2_opNorm_diagonal]
  exact le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).mpr fun _ ↦ by simp) (by simp)

private lemma mc_l2_opNorm_transpose {m p : Type*} [Fintype m] [DecidableEq m]
    [Fintype p] [DecidableEq p] (A : Matrix m p ℝ) : ‖Aᵀ‖ = ‖A‖ := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.l2_opNorm_conjTranspose]

private lemma mc_one_toEuclideanLin_fin2 (v : EuclideanSpace ℝ (Fin 2)) :
    (1 : Matrix (Fin 2) (Fin 2) ℝ).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2 (Matrix.one_mulVec v.ofLp)
private lemma mc_one_toEuclideanLin_sum (v : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) :
    (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).toEuclideanLin v = v :=
  WithLp.ofLp_injective 2 (Matrix.one_mulVec v.ofLp)

private lemma mc_one_eq_hessianBlock :
    (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) =
      hessianBlock (1 : Matrix (Fin 2) (Fin 2) ℝ) (diagMat (onesVec 2)) := by
  ext (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;>
    simp [hessianBlock_def, diagMat_def, onesVec_def]

private lemma mc_hasFDerivAt_fBar0 (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt mcP.fBar0
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((1 / 2 : ℝ) • x)) x := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hsq0 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0 ^ 2 / 4) ((x 0 / 2) • p0) x := by
    have hp := ((hasDerivAt_pow 2 (x 0)).div_const 4).comp_hasFDerivAt (f := p0) x p0.hasFDerivAt
    have hd : (((2 : ℕ) : ℝ) * x 0 ^ (2 - 1) / 4) = x 0 / 2 := by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    rwa [hd] at hp
  have hsq1 : HasFDerivAt (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1 ^ 2 / 4) ((x 1 / 2) • p1) x := by
    have hp := ((hasDerivAt_pow 2 (x 1)).div_const 4).comp_hasFDerivAt (f := p1) x p1.hasFDerivAt
    have hd : (((2 : ℕ) : ℝ) * x 1 ^ (2 - 1) / 4) = x 1 / 2 := by
      simp only [Nat.cast_ofNat, Nat.add_one_sub_one, pow_one]; ring
    rwa [hd] at hp
  have heq : mcP.fBar0 = (fun v ↦ v 0 ^ 2 / 4) + (fun v ↦ v 1 ^ 2 / 4) := by
    ext v; simp [mcP, add_div]
  have hf : HasFDerivAt mcP.fBar0 ((x 0 / 2) • p0 + (x 1 / 2) • p1) x := heq ▸ hsq0.add hsq1
  have hd_eq : (x 0 / 2) • p0 + (x 1 / 2) • p1 =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 2)) ((1 / 2 : ℝ) • x) := by
    ext h; simp [p0, p1, InnerProductSpace.toDual_apply_apply,
      EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]; ring
  rwa [hd_eq] at hf

private lemma mcP_trueGrad0 (x : EuclideanSpace ℝ (Fin 2)) : mcP.trueGrad0 x = (1 / 2 : ℝ) • x := by
  rw [NlpProblem.trueGrad0_def]; simpa using (mc_hasFDerivAt_fBar0 x).hasGradientAt.gradient

private lemma mcP_trueJacI (x : EuclideanSpace ℝ (Fin 2)) :
    mcP.trueJacI x = (17 / 32 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have heq : mcP.cBarI = (17 / 32 : ℝ) • id - fun _ ↦ (2 : ℝ) • onesVec 2 := by ext v; rfl
  have hc : HasFDerivAt mcP.cBarI
      ((17 / 32 : ℝ) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) x := by
    rw [heq]; simpa only [sub_zero] using ((hasFDerivAt_id x).const_smul (17 / 32 : ℝ)).sub
      (hasFDerivAt_const ((2 : ℝ) • onesVec 2) x)
  ext i j; rw [NlpProblem.trueJacI_def, Matrix.of_apply, hc.fderiv]
  fin_cases i <;> fin_cases j <;> simp

private lemma mcX_ne_univ : mcX ≠ Set.univ := by
  intro h
  have hmem : (WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2)) ∈ mcX := h ▸ trivial
  simp only [mcX, Metric.mem_ball, dist_zero_right] at hmem
  have hsq : ‖(WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2))‖ ^ 2 < 1 := by
    nlinarith [hmem, norm_nonneg (WithLp.toLp 2 ![2, 0] : EuclideanSpace ℝ (Fin 2))]
  rw [mc_norm_fin2_sq] at hsq; norm_num at hsq

private lemma mcP_nonlinear_on_X : ¬ ∃ c, ∀ x ∈ mcX, mcP.trueGrad0 x = c := by
  rintro ⟨c, hc⟩
  have h0 : (0 : EuclideanSpace ℝ (Fin 2)) ∈ mcX := by simp [mcX]
  let x1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1 / 2, 0]
  have hx1 : x1 ∈ mcX := by
    simp only [mcX, Metric.mem_ball, dist_zero_right]
    refine (sq_lt_one_iff₀ (norm_nonneg x1)).mp ?_; rw [mc_norm_fin2_sq]; norm_num [x1]
  have heq : mcP.trueGrad0 x1 = mcP.trueGrad0 0 := (hc x1 hx1).trans (hc 0 h0).symm
  rw [mcP_trueGrad0, mcP_trueGrad0, smul_zero] at heq
  have hcoord := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) heq; simp [x1] at hcoord

private lemma mcP_trueJacI_nondeg :
    ∀ x ∈ mcX, mcP.trueJacI x ≠ 0 ∧ (mcP.trueJacI x).HasFullRowRank := by
  intro x _; rw [mcP_trueJacI]; refine ⟨fun h0 ↦ ?_, ?_⟩
  · have h00 := congrFun (congrFun h0 0) 0; simp at h00
  · rw [Matrix.hasFullRowRank_iff_transpose_mulVec_injective]; intro y1 y2 hy; ext i
    have hi := congrFun hy i
    simp only [Matrix.transpose_smul, Matrix.transpose_one, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.smul_apply, smul_eq_mul] at hi; linarith

private lemma mcO_distinct :
    mcO.f0 ≠ mcP.fBar0 ∧ mcO.g0 ≠ mcP.trueGrad0 ∧ mcO.cI ≠ mcP.cBarI ∧ mcO.JI ≠ mcP.trueJacI := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_, fun h ↦ ?_⟩
  · have h0 := congrFun h 0; simp [mcO, mcP] at h0
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrFun h 0)
    rw [mcP_trueGrad0] at h0; simp [mcO, mcYOf, mcYVal, mcDsVal, mcSVal] at h0; norm_num at h0
  · have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (congrFun h 0)
    simp [mcO, mcP, onesVec_apply] at h0; norm_num at h0
  · have h0 := congrFun (congrFun (congrFun h 0) 0) 0
    rw [mcP_trueJacI] at h0; simp [mcO] at h0; norm_num at h0

/-! ### 2. Iterate Sequences, Domain Invariance, and `AssumptionErr0` -/

private def mcAK (k : ℕ) : ℝ := (1 / 4 : ℝ) * (1 / 2 : ℝ) ^ k
private def mcXSeq (k : ℕ) : EuclideanSpace ℝ (Fin 2) := (-mcAK k) • onesVec 2
private def mcSSeq (k : ℕ) : EuclideanSpace ℝ (Fin 2) := mcSVal (-mcAK k) • onesVec 2
private def mcZSeq (k : ℕ) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := mkPrimal (mcXSeq k) (mcSSeq k)
private def mcDSeq (k : ℕ) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
  mkPrimal ((mcAK k / 2) • onesVec 2) (mcDsVal (-mcAK k) • onesVec 2)
private def mcYSeq : ℕ → EuclideanSpace ℝ (Fin 2) | 0 => 0 | k + 1 => mcYOf (mcXSeq k)

private lemma mcAK_pos (k : ℕ) : 0 < mcAK k := by dsimp only [mcAK]; positivity
private lemma mcAK_le_quarter (k : ℕ) : mcAK k ≤ 1 / 4 := by
  dsimp only [mcAK]; linarith [pow_le_one₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num) (n := k)]
private lemma mcAK_succ (k : ℕ) : mcAK (k + 1) = mcAK k / 2 := by simp only [mcAK, pow_succ]; ring

private lemma mcSVal_eq_of_abs_lt {t : ℝ} (ht : |t| < 1) :
    mcSVal t = 9 / 4 - t / 2 ∧ 7 / 4 < mcSVal t := by
  have hlt := abs_lt.mp ht
  rw [mcSVal, max_eq_left (by linarith [hlt.2])]; exact ⟨rfl, by linarith [hlt.2]⟩

private lemma mcSVal_iter_eq (k : ℕ) :
    mcSVal (-mcAK k) = 9 / 4 + mcAK k / 2 ∧
      9 / 4 < mcSVal (-mcAK k) ∧ mcSVal (-mcAK k) ≤ 19 / 8 := by
  have hpos := mcAK_pos k; have hle := mcAK_le_quarter k
  rw [mcSVal, max_eq_left (by linarith)]; exact ⟨by ring, by linarith, by linarith⟩

private lemma mcX_coord_abs_lt {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ mcX) (i : Fin 2) :
    |x i| < 1 := by
  have hnorm : ‖x‖ < 1 := by simpa [mcX, Metric.mem_ball, dist_zero_right] using hx
  exact (le_of_eq (Real.norm_eq_abs (x i)).symm).trans_lt ((PiLp.norm_apply_le x i).trans_lt hnorm)

private lemma mcYOf_norm_le_of_mem {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ mcX) :
    ‖(1 / 2 : ℝ) • mcYOf x‖ ≤ 1 := by
  have hcoord : ∀ i : Fin 2, |mcYVal (x i)| ≤ 1 := fun i ↦ by
    have hxi := mcX_coord_abs_lt hx i; have hs := (mcSVal_eq_of_abs_lt hxi).2
    have hs_pos : 0 < mcSVal (x i) := by linarith
    have hds : |mcDsVal (x i)| ≤ 1 / 7 := by
      rw [mcDsVal, abs_div, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4),
        abs_of_pos hs_pos, div_le_iff₀ hs_pos]; linarith [hxi.le]
    have hnum : |1 - mcDsVal (x i)| ≤ 8 / 7 := by
      rw [abs_le]; have hds' := abs_le.mp hds; constructor <;> linarith
    rw [mcYVal, abs_div, abs_of_pos hs_pos, div_le_one hs_pos]; linarith
  refine (sq_le_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2), mul_pow, mc_norm_fin2_sq]
  have h0 : (mcYOf x 0) ^ 2 ≤ 1 := by
    simpa only [mcYOf, sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hcoord 0) 2
  have h1 : (mcYOf x 1) ^ 2 ≤ 1 := by
    simpa only [mcYOf, sq_abs, one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hcoord 1) 2
  nlinarith

private lemma mcXSeq_mem (k : ℕ) : mcXSeq k ∈ mcX := by
  simp only [mcX, Metric.mem_ball, dist_zero_right, mcXSeq]
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (mcAK_pos k), mc_norm_ones]
  nlinarith [mcAK_le_quarter k, mcAK_pos k]

private lemma mcXSeq_step (k : ℕ) : mcXSeq (k + 1) = mcXSeq k + (mcAK k / 2) • onesVec 2 := by
  rw [mcXSeq, mcXSeq, mcAK_succ, ← add_smul]; congr 1; ring

private lemma mc_err0 : AssumptionErr0 mcP mcO mcNoise mcX (fun k ↦ primalX (mcZSeq k)) := by
  let p0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 0
  let p1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  refine
    { iter_mem := fun k ↦ by simpa only [mcZSeq, primalX_mkPrimal] using mcXSeq_mem k
      isOpen_X := Metric.isOpen_ball, convex_X := convex_ball 0 1
      contDiff_fBar0 := (((p0.contDiff.pow 2).add (p1.contDiff.pow 2)).div_const 4).contDiffOn
      contDiff_cBarI := ((contDiff_id.const_smul (17 / 32 : ℝ)).sub contDiff_const).contDiffOn
      bddBelow_fBar0 := ⟨0, fun _ _ ↦ by dsimp only [mcP]; positivity⟩
      bdd_cBarI := ⟨5, by norm_num, fun x hx ↦ by
        have hx1 : ‖x‖ < 1 := by simpa [mcX, Metric.mem_ball, dist_zero_right] using hx
        calc ‖mcP.cBarI x‖ ≤ ‖(17 / 32 : ℝ) • x‖ + ‖(2 : ℝ) • onesVec 2‖ := norm_sub_le _ _
          _ = (17 / 32 : ℝ) * ‖x‖ + 2 * Real.sqrt 2 := by
              rw [norm_smul, norm_smul, mc_norm_ones]; norm_num
          _ ≤ 5 := by linarith⟩
      bdd_trueGrad0 := ⟨1, zero_lt_one, fun x hx ↦ by
        have hx1 : ‖x‖ < 1 := by simpa [mcX, Metric.mem_ball, dist_zero_right] using hx
        rw [mcP_trueGrad0, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        linarith⟩
      bdd_trueJacI := ⟨1, zero_lt_one, fun _ _ ↦ by
        rw [mcP_trueJacI, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 32),
          mc_l2_opNorm_one_fin2]; norm_num⟩
      lipschitz_trueGrad0 := ⟨1 / 2, by norm_num, fun x _ y _ ↦ by
        rw [mcP_trueGrad0, mcP_trueGrad0, ← smul_sub, norm_smul,
          Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]⟩
      lipschitz_trueJacI := ⟨1 / 2, by norm_num, fun x _ y _ ↦ by
        rw [mcP_trueJacI, mcP_trueJacI, sub_self, norm_zero]; positivity⟩
      pos_noise := ⟨by norm_num [mcNoise], by norm_num [mcNoise], by norm_num [mcNoise],
        by norm_num [mcNoise]⟩
      err_f0 := fun _ _ ↦ by simp only [mcO, mcNoise]; norm_num
      err_g0 := fun x hx ↦ by
        rw [mcP_trueGrad0, show (1 / 2 : ℝ) • x - mcO.g0 x = (1 / 2 : ℝ) • mcYOf x by
          dsimp only [mcO]; abel]
        simpa only [mcNoise] using mcYOf_norm_le_of_mem hx
      err_cI := fun x hx ↦ by
        have hx1 : ‖x‖ < 1 := by simpa [mcX, Metric.mem_ball, dist_zero_right] using hx
        have hsub : mcP.cBarI x - mcO.cI x = (1 / 32 : ℝ) • x + (1 / 4 : ℝ) • onesVec 2 := by
          ext i; simp only [mcP, mcO, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
            smul_eq_mul, onesVec_apply]; ring
        rw [hsub]
        calc ‖(1 / 32 : ℝ) • x + (1 / 4 : ℝ) • onesVec 2‖
            ≤ ‖(1 / 32 : ℝ) • x‖ + ‖(1 / 4 : ℝ) • onesVec 2‖ := norm_add_le _ _
          _ = (1 / 32 : ℝ) * ‖x‖ + (1 / 4 : ℝ) * Real.sqrt 2 := by
              rw [norm_smul, norm_smul, mc_norm_ones]; norm_num
          _ ≤ mcNoise.epsC := by simp only [mcNoise]; linarith
      err_JI := fun x _ ↦ by
        rw [mcP_trueJacI]
        have hsub : (17 / 32 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) - mcO.JI x =
            (1 / 32 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
          ext i j; simp only [mcO, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]; ring
        rw [hsub, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 32),
          mc_l2_opNorm_one_fin2]; simp [mcNoise] }

private lemma mc_trialSeg : TrialSegInDomain mcX mcZSeq mcDSeq (fun _ ↦ 1) := by
  refine trialSegInDomain_of_endpoint (X := mcX) (convex_ball 0 1)
    (fun k ↦ by simpa only [mcZSeq, primalX_mkPrimal] using mcXSeq_mem k) (fun _ ↦ zero_lt_one)
    fun k ↦ ?_
  rw [mcZSeq, mcDSeq, primalX_mkPrimal, primalX_mkPrimal, one_smul, ← mcXSeq_step k]
  exact mcXSeq_mem (k + 1)

private lemma mc_s_norm_le (k : ℕ) : ‖primalS (mcZSeq k)‖ ≤ 5 := by
  have hsqrt2 : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hs := mcSVal_iter_eq k
  rw [mcZSeq, primalS_mkPrimal, mcSSeq, norm_smul, Real.norm_of_nonneg (by linarith [hs.2.1]),
    mc_norm_ones]; nlinarith [hs.2.2, Real.sqrt_nonneg 2]

private lemma mc_sBounded : AssumptionSBounded mcZSeq := ⟨5, by norm_num, mc_s_norm_le⟩

/-! ### 3. Singular-Value, Noise-Level, Boundedness, and Shadow Sequences -/

private lemma mc_inner_transpose_self (A : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
    (y : EuclideanSpace ℝ (Fin 2)) :
    ⟪y, (A * Aᵀ).toEuclideanLin y⟫_ℝ = ‖Aᵀ.toEuclideanLin y‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have hadj : A.toEuclideanLin = LinearMap.adjoint Aᵀ.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose]
  have heq : (A * Aᵀ).toEuclideanLin y = A.toEuclideanLin (Aᵀ.toEuclideanLin y) := by
    ext i; exact (congrFun (Matrix.mulVec_mulVec y.ofLp A Aᵀ) i).symm
  rw [heq, hadj, LinearMap.adjoint_inner_right]

private lemma mc_minSing_noisy (k : ℕ) : 2 ≤ minRowSingularValue (mcO.barrierJac (mcZSeq k)) := by
  have hgram : mcO.barrierJac (mcZSeq k) * (mcO.barrierJac (mcZSeq k))ᵀ =
      (1 / 4 + mcSVal (-mcAK k) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [NoisyOracle.barrierJac_def, combinedJac_mul_transpose]
    ext i j; fin_cases i <;> fin_cases j <;> simp [mcO, mcZSeq, mcSSeq, onesVec_apply] <;> ring
  refine le_minRowSingularValue_of_forall (by simp) _ fun y ↦ ?_
  have hsq : ‖(mcO.barrierJac (mcZSeq k))ᵀ.toEuclideanLin y‖ ^ 2 =
      (1 / 4 + mcSVal (-mcAK k) ^ 2) * ‖y‖ ^ 2 := by
    rw [← mc_inner_transpose_self, hgram, map_smul, LinearMap.smul_apply,
      mc_one_toEuclideanLin_fin2, inner_smul_right, real_inner_self_eq_norm_sq]
  have hs2 : (2 : ℝ) ^ 2 ≤ 1 / 4 + mcSVal (-mcAK k) ^ 2 := by
    have hs := (mcSVal_iter_eq k).2.1; nlinarith
  refine (sq_le_sq₀ (by positivity) (norm_nonneg _)).mp ?_
  rw [mul_pow, hsq]; exact mul_le_mul_of_nonneg_right hs2 (sq_nonneg ‖y‖)

private lemma mc_sigmaJ : AssumptionSigmaJ mcO mcNoise mcZSeq :=
  ⟨0, 2, by norm_num [mcNoise], fun k _ ↦ mc_minSing_noisy k⟩

private lemma mc_noiseLevel : AssumptionNoiseLevel mcP mcO mcNoise mcZSeq (fun _ ↦ 1) 0 0 := by
  intro k _
  have herrJ := mc_err0.barrierJac_error_le (mc_err0.iter_mem k)
  have hweyl := abs_minRowSingularValue_sub_le
    (mcP.trueBarrierJac (mcZSeq k)) (mcO.barrierJac (mcZSeq k))
  have hJbar_min : (3 / 2 : ℝ) ≤ minRowSingularValue (mcP.trueBarrierJac (mcZSeq k)) := by
    have h1 := (abs_le.mp (hweyl.trans herrJ)).1
    have hm := mc_minSing_noisy k; simp only [mcNoise] at h1; linarith
  have hinv_le : ‖(mcP.trueBarrierJac (mcZSeq k) *
      (mcP.trueBarrierJac (mcZSeq k))ᵀ)⁻¹‖ ≤ ((3 / 2 : ℝ) ^ 2)⁻¹ :=
    l2_opNorm_inv_mul_transpose_le (by decide : 0 < 2) (by norm_num : (0 : ℝ) < 3 / 2) hJbar_min
  have hJBar_ub : ‖mcP.trueBarrierJac (mcZSeq k)‖ ≤ 6 := by
    rw [NlpProblem.trueBarrierJac_def]; refine (l2_opNorm_combinedJac_le _ _).trans ?_
    have h1 : ‖mcP.trueJacI (primalX (mcZSeq k))‖ ≤ 1 := by
      rw [mcP_trueJacI, norm_smul, Real.norm_of_nonneg (by norm_num : (0 : ℝ) ≤ 17 / 32),
        mc_l2_opNorm_one_fin2]; norm_num
    linarith [mc_s_norm_le k]
  have hγ0 : ∀ M : Matrix (Fin 2) (Fin 2 ⊕ Fin 2) ℝ,
      gammaMat (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ) 0 M = 1 := fun M ↦ by
    rw [gammaMat_def, zero_smul, add_zero]
  simp only [hγ0, inv_one, Matrix.mul_one, Matrix.one_mul]
  have hdiff : ‖(mcO.barrierJac (mcZSeq k))ᵀ - (mcP.trueBarrierJac (mcZSeq k))ᵀ‖ ≤ 1 / 32 := by
    rw [← Matrix.transpose_sub, mc_l2_opNorm_transpose, norm_sub_rev]
    simpa only [mcNoise] using herrJ
  rw [mc_l2_opNorm_transpose (mcP.trueBarrierJac (mcZSeq k))]
  have hnn : 0 ≤ ‖mcP.trueBarrierJac (mcZSeq k)‖ *
        ‖(mcO.barrierJac (mcZSeq k))ᵀ - (mcP.trueBarrierJac (mcZSeq k))ᵀ‖ +
      ‖mcP.trueBarrierJac (mcZSeq k)‖ * mcNoise.epsJ +
      ‖(mcO.barrierJac (mcZSeq k))ᵀ - (mcP.trueBarrierJac (mcZSeq k))ᵀ‖ * mcNoise.epsJ := by
    simp only [mcNoise]; positivity
  have hinner : ‖mcP.trueBarrierJac (mcZSeq k)‖ *
        ‖(mcO.barrierJac (mcZSeq k))ᵀ - (mcP.trueBarrierJac (mcZSeq k))ᵀ‖ +
      ‖mcP.trueBarrierJac (mcZSeq k)‖ * mcNoise.epsJ +
      ‖(mcO.barrierJac (mcZSeq k))ᵀ - (mcP.trueBarrierJac (mcZSeq k))ᵀ‖ * mcNoise.epsJ ≤ 1 / 2 := by
    simp only [mcNoise]; nlinarith [norm_nonneg (mcP.trueBarrierJac (mcZSeq k)),
      norm_nonneg ((mcO.barrierJac (mcZSeq k))ᵀ - (mcP.trueBarrierJac (mcZSeq k))ᵀ), hJBar_ub,
      hdiff]
  calc ‖(mcP.trueBarrierJac (mcZSeq k) * (mcP.trueBarrierJac (mcZSeq k))ᵀ)⁻¹‖ * _
      ≤ ((3 / 2 : ℝ) ^ 2)⁻¹ * (1 / 2) := mul_le_mul hinv_le hinner hnn (by norm_num)
    _ < 1 := by norm_num

private lemma mc_spd_one (w : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2)) (hw : w ≠ 0) :
    0 < ⟪w, (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).toEuclideanLin w⟫_ℝ := by
  rw [mc_one_toEuclideanLin_sum, real_inner_self_eq_norm_sq]
  exact sq_pos_of_pos (norm_pos_iff.mpr hw)

private lemma mc_s_pos (k : ℕ) (i : Fin 2) : 0 < primalS (mcZSeq k) i := by
  rw [mcZSeq, primalS_mkPrimal, mcSSeq]
  simp only [PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
  linarith [(mcSVal_iter_eq k).2.1]

private lemma mc_rank_true (k : ℕ) : (mcP.trueBarrierJac (mcZSeq k)).HasFullRowRank := by
  rw [NlpProblem.trueBarrierJac_def]; exact hasFullRowRank_combinedJac_of_pos _ (mc_s_pos k)
private lemma mc_rank_noisy (k : ℕ) : (mcO.barrierJac (mcZSeq k)).HasFullRowRank := by
  rw [NoisyOracle.barrierJac_def]; exact hasFullRowRank_combinedJac_of_pos _ (mc_s_pos k)

private def mcVBarSeq (k : ℕ) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
  normalTRStep (mcP.trueBarrierJac (mcZSeq k)) (mcP.trueBarrierCon (mcZSeq k)) mcParams.omega

private lemma mc_existsUnique_newton_true (k : ℕ) :
    ∃! p : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) × EuclideanSpace ℝ (Fin 2),
      IsPerturbedNewtonSol 1 (mcP.trueBarrierJac (mcZSeq k))
        (mcP.trueBarrierGrad 1 (mcZSeq k)) (mcVBarSeq k) p.1 p.2 :=
  (existsUnique_perturbedNewtonSol_of_spd_null (mc_rank_true k) (fun w _ ↦ mc_spd_one w)).2 _ _

private def mcSolBar (k : ℕ) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) × EuclideanSpace ℝ (Fin 2) :=
  Classical.choose (mc_existsUnique_newton_true k).exists
private def mcDBarSeq (k : ℕ) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) := (mcSolBar k).1
private def mcUBarSeq (k : ℕ) : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) :=
  tangStep (mcDBarSeq k) (mcVBarSeq k)
private def mcYBarSeq : ℕ → EuclideanSpace ℝ (Fin 2) | 0 => 0 | k + 1 => (mcSolBar k).2

private def mcTauBarSeq : ℕ → ℝ := Nat.rec
  (tauStep mcParams.sigma mcParams.deltaTau mcParams.tauNegOne (mcP.trueBarrierGrad 1 (mcZSeq 0))
    (mcP.trueBarrierCon (mcZSeq 0)) (mcP.trueBarrierJac (mcZSeq 0)) 1 (mcVBarSeq 0) (mcUBarSeq 0)
    (mcDBarSeq 0))
  (fun k prev ↦ tauStep mcParams.sigma mcParams.deltaTau prev
    (mcP.trueBarrierGrad 1 (mcZSeq (k + 1))) (mcP.trueBarrierCon (mcZSeq (k + 1)))
    (mcP.trueBarrierJac (mcZSeq (k + 1))) 1 (mcVBarSeq (k + 1)) (mcUBarSeq (k + 1))
    (mcDBarSeq (k + 1)))

private lemma mc_bounded : AssumptionBounded mcP mcO 1 mcZSeq (fun _ ↦ 0) mcVBarSeq (fun _ ↦ 1) :=
  { block_form := fun _ ↦ ⟨1, onesVec 2, Matrix.isSymm_one, fun _ ↦ by simp [onesVec_apply],
      mc_one_eq_hessianBlock⟩
    unique_sol_noisy := fun k ↦
      (existsUnique_perturbedNewtonSol_of_spd_null (mc_rank_noisy k) (fun w _ ↦ mc_spd_one w)).2 _ _
    unique_sol_true := mc_existsUnique_newton_true
    posDef_null := ⟨1, zero_lt_one, fun _ w _ ↦ by
      rw [mc_one_toEuclideanLin_sum, real_inner_self_eq_norm_sq, one_mul]⟩
    bdd_norm := ⟨‖(1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)‖ + 1, by positivity,
      fun _ ↦ le_add_of_nonneg_right zero_le_one⟩ }

/-! ### 4. Verification of `IsAlgoRun` and Step Non-Degeneracy -/

private lemma mc_barrierCon_noisy (k : ℕ) : mcO.barrierCon (mcZSeq k) = 0 := by
  rw [NoisyOracle.barrierCon_def, mcZSeq, primalX_mkPrimal, primalS_mkPrimal]; ext i
  simp only [mcO, mcXSeq, mcSSeq, (mcSVal_iter_eq k).1, PiLp.add_apply, PiLp.sub_apply,
    PiLp.smul_apply, smul_eq_mul, onesVec_apply, PiLp.zero_apply]; ring

private lemma mc_newton_noisy (k : ℕ) :
    IsPerturbedNewtonSol 1 (mcO.barrierJac (mcZSeq k))
      (mcO.barrierGrad 1 (mcZSeq k)) 0 (mcDSeq k) (mcYSeq (k + 1)) := by
  have hs_ne : mcSVal (-mcAK k) ≠ 0 := by linarith [(mcSVal_iter_eq k).2.1]
  rw [isPerturbedNewtonSol_def, mc_one_toEuclideanLin_sum, NoisyOracle.barrierJac_def,
    NoisyOracle.barrierGrad_def, transpose_combinedJac_toEuclideanLin, combinedGrad_def,
    ← mkPrimal_neg]
  refine ⟨?_, ?_⟩
  · rw [mcDSeq, ← mkPrimal_add, primal_ext_iff]
    simp only [primalX_mkPrimal, primalS_mkPrimal, mcZSeq, mcYSeq]
    refine ⟨by ext i; simp only [mcO, mcXSeq, Matrix.transpose_smul, Matrix.transpose_one, map_smul,
        LinearMap.smul_apply, mc_one_toEuclideanLin_fin2, PiLp.add_apply, PiLp.neg_apply,
        PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply]; ring, ?_⟩
    ext i; simp only [mcSSeq, mcYOf, mcXSeq, diagMat_toEuclideanLin_apply, PiLp.add_apply,
      PiLp.neg_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one, mcYVal]
    field_simp [hs_ne]; ring
  · rw [map_zero, combinedJac_toEuclideanLin, mcZSeq, mcDSeq, primalX_mkPrimal, primalS_mkPrimal,
      primalX_mkPrimal, primalS_mkPrimal]; ext i
    simp only [mcO, mcSSeq, map_smul, LinearMap.smul_apply, mc_one_toEuclideanLin_fin2,
      diagMat_toEuclideanLin_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, onesVec_apply,
      mul_one, PiLp.zero_apply, mcDsVal]
    field_simp [hs_ne]; ring

private lemma mc_tau_denom_nonpos (k : ℕ) :
    ⟪mcO.barrierGrad 1 (mcZSeq k), mcDSeq k⟫_ℝ +
      (1 / 2 : ℝ) * ⟪tangStep (mcDSeq k) 0,
        (1 : Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ).toEuclideanLin
          (tangStep (mcDSeq k) 0)⟫_ℝ ≤ 0 := by
  have hinner := ((mc_newton_noisy k).tangStep_eq_zero_iff (fun w _ ↦ mc_spd_one w)).2
  rw [tangStep_def, sub_zero, mc_one_toEuclideanLin_sum, real_inner_self_eq_norm_sq] at hinner ⊢
  linarith [sq_nonneg ‖mcDSeq k‖]

private lemma mc_zSeq_trial_eq_succ (k : ℕ) :
    mcZSeq k + (1 : ℝ) • unscaleDir (primalS (mcZSeq k)) (mcDSeq k) = mcZSeq (k + 1) := by
  have hs_ne : mcSVal (-mcAK k) ≠ 0 := by linarith [(mcSVal_iter_eq k).2.1]
  rw [one_smul, primal_ext_iff]
  simp only [primalX_add, primalS_add, primalX_unscaleDir, primalS_unscaleDir, mcZSeq, mcDSeq,
    primalX_mkPrimal, primalS_mkPrimal]
  refine ⟨(mcXSeq_step k).symm, ?_⟩; ext i
  simp only [mcSSeq, diagMat_toEuclideanLin_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    onesVec_apply, mul_one, mcDsVal]
  rw [mul_div_cancel₀ _ hs_ne, (mcSVal_iter_eq k).1, (mcSVal_iter_eq (k + 1)).1, mcAK_succ]; ring

private lemma mc_armijo (k : ℕ) :
    SatisfiesArmijo mcO 1 mcNoise.epsF mcNoise.epsC mcParams.etaPhi mcParams.zeta
      1 1 (mcZSeq k) (mcDSeq k) := by
  have hmerit : ∀ m, mcO.merit 1 1 (mcZSeq m) = mcO.barrierObj 1 (mcZSeq m) := fun m ↦ by
    rw [NoisyOracle.merit_def, mc_barrierCon_noisy m, norm_zero, one_mul, add_zero]
  rw [satisfiesArmijo_def, mc_zSeq_trial_eq_succ k, hmerit (k + 1), hmerit k]
  have hdiff_obj : mcO.barrierObj 1 (mcZSeq (k + 1)) - mcO.barrierObj 1 (mcZSeq k) ≤ 9 / 2 := by
    rw [NoisyOracle.barrierObj_def, NoisyOracle.barrierObj_def]
    simp only [mcZSeq, primalX_mkPrimal, primalS_mkPrimal, mcO, one_mul, Fin.sum_univ_two,
      mcSSeq, PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
    have hf_nn : 0 ≤ mcP.fBar0 (mcXSeq k) := by dsimp only [mcP]; positivity
    have hf_ub : mcP.fBar0 (mcXSeq (k + 1)) ≤ 1 / 2 := by
      dsimp only [mcP, mcXSeq]; simp only [PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one]
      nlinarith [mcAK_pos (k + 1), mcAK_le_quarter (k + 1)]
    have hs_k := mcSVal_iter_eq k; have hs_k1 := mcSVal_iter_eq (k + 1)
    have hlog_lb : 0 ≤ Real.log (mcSVal (-mcAK (k + 1))) :=
      Real.log_nonneg (by linarith [hs_k1.2.1])
    have hlog_ub : Real.log (mcSVal (-mcAK k)) ≤ 2 := by
      have hp : 0 < mcSVal (-mcAK k) := by linarith [hs_k.2.1]
      linarith [Real.log_le_sub_one_of_pos hp, hs_k.2.2]
    linarith
  have hmod_ub : modelRed (mcO.barrierGrad 1 (mcZSeq k)) (mcO.barrierCon (mcZSeq k))
      (mcO.barrierJac (mcZSeq k)) (mcDSeq k) 1 ≤ 2 := by
    rw [modelRed_def, mc_barrierCon_noisy k, zero_add, (mc_newton_noisy k).2, map_zero, norm_zero,
      sub_zero, neg_one_mul]
    have hinner := ((mc_newton_noisy k).tangStep_eq_zero_iff (fun w _ ↦ mc_spd_one w)).2
    rw [tangStep_def, sub_zero, mc_one_toEuclideanLin_sum, real_inner_self_eq_norm_sq] at hinner
    rw [← hinner, mcDSeq, norm_sq_mkPrimal, norm_smul, norm_smul, mc_norm_ones, mul_pow, mul_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hak_pos := mcAK_pos k; have hak_le := mcAK_le_quarter k; have hs_k := mcSVal_iter_eq k
    have hdx_sq : ‖mcAK k / 2‖ ^ 2 ≤ 1 / 4 := by
      rw [Real.norm_of_nonneg (by positivity)]; nlinarith
    have hds_abs : |mcDsVal (-mcAK k)| ≤ 1 / 4 := by
      rw [mcDsVal, abs_div, abs_div, abs_neg, abs_of_pos hak_pos,
        abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_pos (by linarith [hs_k.2.1]),
        div_le_iff₀ (by linarith [hs_k.2.1])]; linarith [hs_k.2.1]
    have hds_sq : ‖mcDsVal (-mcAK k)‖ ^ 2 ≤ 1 / 4 := by
      rw [Real.norm_eq_abs]; nlinarith [abs_nonneg (mcDsVal (-mcAK k)), hds_abs]
    nlinarith
  rw [show mcParams.etaPhi = 1 / 2 from rfl, show mcParams.zeta = 1 / 10 from rfl]
  simp only [mcNoise]; linarith

private lemma mc_isAlgoRun :
    IsAlgoRun mcP mcO mcNoise mcParams 1 0 mcZSeq (fun _ ↦ 0) (fun _ ↦ 1) mcDSeq mcYSeq
      (fun _ ↦ 1) (fun _ ↦ 1) (fun _ ↦ 1) mcVBarSeq mcUBarSeq mcDBarSeq mcYBarSeq mcTauBarSeq := by
  have hp_in := AlgoParams.standard_inRange
  refine
    { params_inRange := hp_in, noise_pos := mc_err0.pos_noise, mu_pos := zero_lt_one
      init_s_pos := mc_s_pos 0, init_y := rfl
      init_c_nonneg := fun i ↦ by rw [mc_barrierCon_noisy 0]; simp
      no_tm1 := fun k ⟨_, hnot⟩ ↦ hnot fun i ↦ by
        simp only [mcZSeq, primalX_mkPrimal, mcO, mcXSeq, PiLp.sub_apply, PiLp.smul_apply,
          smul_eq_mul, onesVec_apply, mul_one]; linarith [mcAK_pos k]
      normal_step := fun k ↦
        (isNormalTRStep_zero_iff hp_in.omega_pos).mpr (by rw [mc_barrierCon_noisy k, map_zero])
      newton_step := mc_newton_noisy
      no_tm2 := fun k ⟨_, hdual⟩ ↦ by
        have h1 := (mc_newton_noisy k).1; rw [mc_one_toEuclideanLin_sum] at h1
        have hd0 : mcDSeq k = 0 := by
          have hsum : mcDSeq k + (mcO.barrierGrad 1 (mcZSeq k) +
              (mcO.barrierJac (mcZSeq k))ᵀ.toEuclideanLin (mcYSeq (k + 1))) = 0 := by
            calc mcDSeq k + (mcO.barrierGrad 1 (mcZSeq k) +
                  (mcO.barrierJac (mcZSeq k))ᵀ.toEuclideanLin (mcYSeq (k + 1)))
                = (mcDSeq k + (mcO.barrierJac (mcZSeq k))ᵀ.toEuclideanLin (mcYSeq (k + 1))) +
                    mcO.barrierGrad 1 (mcZSeq k) := by abel
              _ = -mcO.barrierGrad 1 (mcZSeq k) + mcO.barrierGrad 1 (mcZSeq k) := by rw [h1]
              _ = 0 := neg_add_cancel _
          rwa [hdual, add_zero] at hsum
        have hc0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ primalX z 0) hd0
        simp only [mcDSeq, primalX_mkPrimal, primalX_zero, PiLp.smul_apply, smul_eq_mul,
          onesVec_apply, mul_one, PiLp.zero_apply] at hc0; linarith [mcAK_pos k]
      tau_step := fun k ↦ by
        have hprev : (if k = 0 then mcParams.tauNegOne else (1 : ℝ)) = 1 := by cases k <;> rfl
        have ht : tauTrialVal mcParams.sigma (mcO.barrierGrad 1 (mcZSeq k))
            (mcO.barrierCon (mcZSeq k)) (mcO.barrierJac (mcZSeq k)) 1 0
            (tangStep (mcDSeq k) 0) (mcDSeq k) = ⊤ := by
          rw [tauTrialVal_def]; dsimp only
          exact ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot (mc_tau_denom_nonpos k))
        rw [tauStep_def, hprev, ht]; simp
      alpha_max_spec := fun k ↦ by
        rw [isFracToBoundary_def, show mcParams.etaS = 1 / 2 from rfl]
        refine ⟨⟨⟨zero_lt_one, le_rfl⟩, fun i ↦ ?_⟩, fun _ hα ↦ hα.1.2⟩
        rw [one_mul, diagMat_toEuclideanLin_apply]; have hs_pos := mc_s_pos k i
        have hds_ge : -(1 / 2 : ℝ) ≤ primalS (mcDSeq k) i := by
          rw [mcDSeq, primalS_mkPrimal]
          simp only [PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one, mcDsVal]
          have hs_k := mcSVal_iter_eq k
          rw [le_div_iff₀ (by linarith [hs_k.2.1])]; nlinarith [mcAK_le_quarter k, hs_k.2.1]
        nlinarith
      alpha_step := fun k ↦
        ⟨0, by simp, by simpa using mc_armijo k, fun j' hj' ↦ False.elim (Nat.not_lt_zero j' hj')⟩
      x_next := fun k ↦ by
        have hz := congrArg primalX (mc_zSeq_trial_eq_succ k)
        simpa only [primalX_add, one_smul, primalX_unscaleDir] using hz.symm
      s_next := fun k ↦ by
        have hz := congrArg primalS (mc_zSeq_trial_eq_succ k)
        simp only [primalS_add, one_smul, primalS_unscaleDir] at hz
        rw [one_smul, hz]; ext i; rw [slackReset_apply]
        have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v i) (mc_barrierCon_noisy (k + 1))
        rw [NoisyOracle.barrierCon_def, PiLp.add_apply, PiLp.zero_apply] at hc0
        have hneg : -mcO.cI (primalX (mcZSeq (k + 1))) i = primalS (mcZSeq (k + 1)) i := by linarith
        rw [hneg, max_self]
      normal_step_true := fun _ ↦ normalTRStep_spec _ _ hp_in.omega_pos.le
      newton_step_true := fun k ↦ Classical.choose_spec (mc_existsUnique_newton_true k).exists
      u_bar_eq := fun _ ↦ rfl
      tau_bar_step := fun k ↦ by cases k <;> rfl }

private lemma mc_steps_ne_zero (k : ℕ) :
    mcDSeq k ≠ 0 ∧ mcDBarSeq k ≠ 0 ∧ mcVBarSeq k ≠ 0 := by
  have hd_ne : mcDSeq k ≠ 0 := fun h0 ↦ by
    have hc0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2 ⊕ Fin 2) ↦ primalX z 0) h0
    simp only [mcDSeq, primalX_mkPrimal, primalX_zero, PiLp.smul_apply, smul_eq_mul,
      onesVec_apply, mul_one, PiLp.zero_apply] at hc0; linarith [mcAK_pos k]
  have hcBar_ne : mcP.trueBarrierCon (mcZSeq k) ≠ 0 := fun h0 ↦ by
    have hc0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) h0
    rw [NlpProblem.trueBarrierCon_def, mcZSeq, primalX_mkPrimal, primalS_mkPrimal] at hc0
    simp only [mcP, mcXSeq, mcSSeq, (mcSVal_iter_eq k).1, PiLp.add_apply, PiLp.sub_apply,
      PiLp.smul_apply, smul_eq_mul, onesVec_apply, mul_one, PiLp.zero_apply] at hc0
    linarith [mcAK_le_quarter k]
  have hJtBar_ne :
      (mcP.trueBarrierJac (mcZSeq k))ᵀ.toEuclideanLin (mcP.trueBarrierCon (mcZSeq k)) ≠ 0 :=
    fun h0 ↦ hcBar_ne <| WithLp.ofLp_injective 2 <|
      (Matrix.hasFullRowRank_iff_transpose_mulVec_injective.mp (mc_rank_true k))
        (by simpa [Matrix.mulVec_zero] using congrArg WithLp.ofLp h0)
  have hω_pos : 0 < mcParams.omega := AlgoParams.standard_inRange.omega_pos
  have hvBar_ne : mcVBarSeq k ≠ 0 :=
    (mc_isAlgoRun.normal_step_true k).ne_zero_of_transpose_mulVec_ne_zero hω_pos hJtBar_ne
  have hdBar_ne : mcDBarSeq k ≠ 0 := fun hd0 ↦ by
    have hprog := ((mc_isAlgoRun.normal_step_true k).progress_pos_iff hω_pos).mpr hJtBar_ne
    have hJv : (mcP.trueBarrierJac (mcZSeq k)).toEuclideanLin (mcVBarSeq k) = 0 := by
      rw [← (mc_isAlgoRun.newton_step_true k).2, hd0, map_zero]
    rw [hJv, add_zero, sub_self] at hprog; exact lt_irrefl 0 hprog
  exact ⟨hd_ne, hdBar_ne, hvBar_ne⟩

/-! ### 5. Main Two-Dimensional Convergence Witness Theorem -/

/-- Explicit non-degenerate two-dimensional (`n = 2, q = 2`) nonlinear optimization problem,
distinct noisy oracle, proper open convex bounded domain, and non-terminating interior-point run
satisfying `AssumptionErr0`, `TrialSegInDomain`, `AssumptionBounded`, `AssumptionSBounded`,
`AssumptionSigmaJ`, `AssumptionNoiseLevel`, and `IsAlgoRun` simultaneously, together with direct
instantiations of the preliminary and iteration-independent stationarity thresholds, the
gradient-infeasibility stationarity bound, and the uniform reciprocal maximum step-size bound. -/
theorem exists_nonlinear_main_convergence_witness_fin2 :
    ∃ (P : NlpProblem 2 2) (O : NoisyOracle 2 2) (ε : NoiseBounds) (p : AlgoParams) (μ : ℝ)
      (y0 : EuclideanSpace ℝ (Fin 2)) (X : Set (EuclideanSpace ℝ (Fin 2)))
      (zSeq vSeq dSeq vBarSeq uBarSeq dBarSeq : ℕ → EuclideanSpace ℝ (Fin 2 ⊕ Fin 2))
      (WSeq : ℕ → Matrix (Fin 2 ⊕ Fin 2) (Fin 2 ⊕ Fin 2) ℝ)
      (ySeq yBarSeq : ℕ → EuclideanSpace ℝ (Fin 2))
      (tauSeq alphaMaxSeq alphaSeq tauBarSeq : ℕ → ℝ),
      X ≠ Set.univ ∧
      (¬ ∃ c, ∀ x ∈ X, P.trueGrad0 x = c) ∧
      (∀ x ∈ X, P.trueJacI x ≠ 0 ∧ (P.trueJacI x).HasFullRowRank) ∧
      (O.f0 ≠ P.fBar0 ∧ O.g0 ≠ P.trueGrad0 ∧ O.cI ≠ P.cBarI ∧ O.JI ≠ P.trueJacI) ∧
      (∀ k, dSeq k ≠ 0 ∧ dBarSeq k ≠ 0 ∧ vBarSeq k ≠ 0) ∧
      AssumptionErr0 P O ε X (fun k ↦ primalX (zSeq k)) ∧
      TrialSegInDomain X zSeq dSeq alphaMaxSeq ∧
      AssumptionBounded P O μ zSeq vSeq vBarSeq WSeq ∧
      AssumptionSBounded zSeq ∧
      AssumptionSigmaJ O ε zSeq ∧
      (∃ kJ lam, 0 ≤ lam ∧ AssumptionNoiseLevel P O ε zSeq WSeq kJ lam) ∧
      IsAlgoRun P O ε p μ y0 zSeq vSeq WSeq dSeq ySeq tauSeq alphaMaxSeq alphaSeq
        vBarSeq uBarSeq dBarSeq yBarSeq tauBarSeq ∧
      (∃ (Lg LJ : ℝ) (k0 : ℕ) (xiD epsD gSup JSup tauBar : ℝ),
        0 < Lg ∧ 0 < LJ ∧ 0 < xiD ∧ 0 < epsD ∧ 0 < gSup ∧ 0 < JSup ∧
        0 < tauBar ∧ (∀ k, k0 ≤ k → tauBarSeq k = tauBar) ∧
        (∃ k : ℕ,
          modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
              (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) ≤
            max
              (2 * (p.etaPhi * EkmOne P O μ zSeq dSeq tauSeq k -
                  (1 - p.etaPhi) * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k) /
                (1 - p.etaPhi))
              (max (-2 * Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k)
                (4 * (4 + 2 * p.zeta) * epsk ε tauSeq k /
                  (hatAlphaSeq P μ Lg LJ p zSeq dSeq dBarSeq tauSeq alphaMaxSeq tauBarSeq k *
                    p.etaPhi)))) ∧
        (∀ k, xiD * ‖dBarSeq k‖ ^ 2 ≤ modelRed (P.trueBarrierGrad μ (zSeq k))
          (P.trueBarrierCon (zSeq k)) (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k)) ∧
        (∀ k, k0 ≤ k → ‖dBarSeq k - dSeq k‖ ≤ epsD ∧
          calEkmOne ε epsD dBarSeq tauSeq tauBarSeq k ≤
            emOneOneFormula (tauSeq 0) ε.epsG ε.epsJ epsD ε.epsC +
              emOneTwoFormula (tauSeq 0) ε.epsG ε.epsJ * ‖dBarSeq k‖ ∧
          calEkmTwo P μ epsD zSeq dBarSeq tauSeq tauBarSeq k ≤
            emTwoOneFormula (tauSeq 0) gSup JSup epsD +
              emTwoTwoFormula (max (tauSeq 0) (tauBarSeq 0)) gSup * ‖dBarSeq k‖) ∧
        ∃ k : ℕ, k0 ≤ k ∧
          modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
              (P.trueBarrierJac (zSeq k)) (dBarSeq k) tauBar ≤
            max (rhoOneFormula P ε μ xiD epsD gSup JSup p zSeq dBarSeq tauSeq tauBarSeq k)
              (max (rhoTwoFormula P ε μ xiD epsD gSup JSup zSeq dBarSeq tauSeq tauBarSeq k)
                (rhoThreeFormula P ε μ Lg LJ xiD epsD p zSeq dBarSeq tauSeq alphaMaxSeq
                  tauBarSeq k))) ∧
      (∃ (Lg LJ xiThree xiFour : ℝ), 0 < Lg ∧ 0 < LJ ∧ 0 < xiThree ∧ 0 < xiFour ∧
        (∀ x ∈ X, ∀ y ∈ X, ‖P.trueGrad0 x - P.trueGrad0 y‖ ≤ Lg * ‖x - y‖) ∧
        (∀ x ∈ X, ∀ y ∈ X, ‖P.trueJacI x - P.trueJacI y‖ ≤ LJ * ‖x - y‖) ∧
        (∀ k : ℕ,
          xiThree * (tauBarSeq k * ‖uBarSeq k‖ ^ 2 +
            ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2) ≤
            modelRed (P.trueBarrierGrad μ (zSeq k)) (P.trueBarrierCon (zSeq k))
              (P.trueBarrierJac (zSeq k)) (dBarSeq k) (tauBarSeq k) ∧
          ‖dBarSeq k‖ ^ 2 ≤ xiFour * (‖uBarSeq k‖ ^ 2 +
            ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2)) ∧
        ∃ k : ℕ,
          ‖(P.trueBarrierJac (zSeq k))ᵀ.toEuclideanLin (P.trueBarrierCon (zSeq k))‖ ^ 2 ≤
            max
              (2 * (p.etaPhi * EkmOne P O μ zSeq dSeq tauSeq k -
                  (1 - p.etaPhi) * EkmTwo P μ zSeq dSeq tauSeq dBarSeq tauBarSeq k) /
                ((1 - p.etaPhi) * xiThree))
              (max (-2 * Ekm P O μ zSeq dSeq tauSeq dBarSeq tauBarSeq k / xiThree)
                (8 * (2 + p.zeta) * epsk ε tauSeq k /
                  (checkAlphaSeq P μ Lg LJ xiThree xiFour p zSeq dSeq uBarSeq dBarSeq tauSeq
                    alphaMaxSeq k * p.etaPhi * xiThree)))) ∧
      (∃ dSupS : ℝ, 0 < dSupS ∧ ∀ k : ℕ,
        (alphaMaxSeq k)⁻¹ ≤ max 1 (p.etaS⁻¹ * ‖primalS (dSeq k)‖) ∧
        max 1 (p.etaS⁻¹ * ‖primalS (dSeq k)‖) ≤ max 1 (p.etaS⁻¹ * dSupS)) := by
  obtain ⟨⟨Lg, LJ, hLg, hLJ, hlipG, hlipJ⟩, hmain⟩ :=
    thm_main1 mc_err0 mc_bounded mc_sBounded mc_trialSeg mc_isAlgoRun
  obtain ⟨hpart1, hpart2⟩ := hmain Lg LJ hLJ.le hlipG hlipJ
  obtain ⟨⟨k0, xiD, epsD, gSup, JSup, tauBar, hxiD, hepsD, hg, hJ, htau, hkTau, hdm, hcor⟩,
      hpart2_all⟩ :=
    hpart2 mc_sigmaJ
  have hk := hpart2_all k0 xiD epsD gSup JSup tauBar hxiD hkTau hdm
    (fun j hj ↦ (hcor j hj).1) (fun j hj ↦ (hcor j hj).2.2.2.1)
    (fun j hj ↦ (hcor j hj).2.2.2.2)
  obtain ⟨⟨LgJ, LJJ, hLgJ, hLJJ, hlipGJ, hlipJJ⟩, hJcAll⟩ :=
    thm_Jc mc_err0 mc_bounded mc_sBounded mc_trialSeg mc_isAlgoRun
  obtain ⟨⟨xiThree, xiFour, h3, h4, hdmJ⟩, hJcInst⟩ :=
    hJcAll LgJ LJJ hLJJ.le hlipGJ hlipJJ
  have hkJc := hJcInst xiThree xiFour h3 h4 (fun k ↦ (hdmJ k).1) (fun k ↦ (hdmJ k).2)
  refine ⟨mcP, mcO, mcNoise, mcParams, 1, 0, mcX, mcZSeq, fun _ ↦ 0, mcDSeq,
    mcVBarSeq, mcUBarSeq, mcDBarSeq, fun _ ↦ 1, mcYSeq, mcYBarSeq,
    fun _ ↦ 1, fun _ ↦ 1, fun _ ↦ 1, mcTauBarSeq,
    mcX_ne_univ, mcP_nonlinear_on_X, mcP_trueJacI_nondeg, mcO_distinct, mc_steps_ne_zero,
    mc_err0, mc_trialSeg, mc_bounded, mc_sBounded, mc_sigmaJ,
    ⟨0, 0, le_rfl, mc_noiseLevel⟩, mc_isAlgoRun,
    ⟨Lg, LJ, k0, xiD, epsD, gSup, JSup, tauBar, hLg, hLJ, hxiD, hepsD, hg, hJ, htau, hkTau,
      hpart1, hdm, fun j hj ↦ ⟨(hcor j hj).1, (hcor j hj).2.1, (hcor j hj).2.2.1⟩, hk⟩,
    ⟨LgJ, LJJ, xiThree, xiFour, hLgJ, hLJJ, h3, h4, hlipGJ, hlipJJ, hdmJ, hkJc⟩,
    exists_inv_alphaMaxSeq_le mc_err0 mc_bounded mc_sBounded mc_sigmaJ mc_isAlgoRun⟩

end MainConvergenceWitness

end

end Papers.arxiv_2502_11302
