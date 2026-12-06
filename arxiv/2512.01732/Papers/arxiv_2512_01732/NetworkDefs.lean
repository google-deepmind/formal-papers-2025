module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yan Huang, Jinming Xu, Jiming Chen, Karl
   Henrik Johansson, "Beyond Scaffold: A Unified Spatio-Temporal Gradient Tracking Method",
   arXiv:2512.01732 (v1), https://arxiv.org/abs/2512.01732v1. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import PaperLib.Analysis.Matrix.SymmetricScaling
public import PaperLib.LinearAlgebra.Matrix.AcceleratedGossip.Basic
public import PaperLib.LinearAlgebra.Matrix.ConsensusProjection
public import PaperLib.LinearAlgebra.Matrix.StochasticConsensus
public import PaperLib.LinearAlgebra.Matrix.Substochastic
public import PaperLib.Optimization.FirstOrder.AverageSmoothness
public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.Analysis.Matrix.MeasurableSpace
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.Analysis.CStarAlgebra.Matrix
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Network Consensus Bridges and Distributed Objectives

Paper-local bridges around canonical `PaperLib` network consensus carriers
(`Matrix.completeConsensus`, `Matrix.IsBalancedConsensus`, `Matrix.spectralNorm`,
`Matrix.consensusProjMatrix`, `Matrix.kronIdMap`, `Matrix.agentMean`,
`Optimization.consensusVec`, `Optimization.finAvg`) and distributed `L`-smooth /
`μ`-strongly convex objective API (`globalObj`, `globalGrad`, `stackedGrad`,
`globalMinimizer`) for Yan Huang, Jinming Xu, Jiming Chen, and Karl Henrik Johansson,
*Beyond Scaffold: A Unified Spatio-Temporal Gradient Tracking Method* (`arXiv:2512.01732v1`).
-/

public section

open Filter MeasureTheory Set
open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2512_01732

/-! ### 1. Spectral Norm Bridges and Kronecker Norm Bounds -/

section SpectralNorm

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private lemma spectralNorm_eq_norm_toEuclideanCLM (A : Matrix ι ι ℝ) :
    Matrix.spectralNorm A = ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A‖ := by
  rw [Matrix.spectralNorm_eq_l2OpNorm, Matrix.l2_opNorm_toEuclideanCLM]

/-- `Matrix.spectralNorm` is continuous on `Matrix ι ι ℝ`. -/
theorem continuous_spectralNorm : Continuous (Matrix.spectralNorm : Matrix ι ι ℝ → ℝ) := by
  have hcont : Continuous (fun A : Matrix ι ι ℝ ↦
      ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A‖) :=
    continuous_norm.comp <| LinearMap.continuous_of_finiteDimensional
      (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ)).toAlgEquiv.toLinearEquiv.toLinearMap
  exact hcont.congr fun A ↦ (spectralNorm_eq_norm_toEuclideanCLM A).symm

/-- `Matrix.spectralNorm` is Borel measurable on `Matrix ι ι ℝ`. -/
theorem measurable_spectralNorm :
    Measurable (Matrix.spectralNorm : Matrix ι ι ℝ → ℝ) :=
  continuous_spectralNorm.measurable

/-- Every entry of `A` is bounded in absolute value by `Matrix.spectralNorm A`. -/
theorem abs_entry_le_spectralNorm (A : Matrix ι ι ℝ) (i j : ι) :
    |A i j| ≤ Matrix.spectralNorm A := by
  let e : EuclideanSpace ℝ ι := WithLp.toLp 2 (Pi.single j (1 : ℝ))
  have he : ‖e‖ ≤ 1 := (sq_le_one_iff₀ (norm_nonneg e)).mp <| by
    rw [PiLp.norm_sq_eq_of_L2, Finset.sum_eq_single j (fun k _ hk ↦ by simp [e, hk])
      (fun hm ↦ (hm (Finset.mem_univ j)).elim)]
    simp [e]
  have hi : |A i j| = ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A e) i‖ := by
    rw [Real.norm_eq_abs, Matrix.ofLp_toEuclideanCLM]
    change |A i j| = |(A *ᵥ (Pi.single j (1 : ℝ))) i|
    simp [Matrix.mulVec_single]
  rw [hi, spectralNorm_eq_norm_toEuclideanCLM]
  calc ‖(Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A e) i‖
      ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A e‖ := PiLp.norm_apply_le _ i
    _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A‖ * ‖e‖ :=
        (Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A).le_opNorm e
    _ ≤ ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) A‖ := by
        simpa using mul_le_mul_of_nonneg_left he (norm_nonneg _)

/-- The spectral norm of `Matrix.consensusProjMatrix ι` is at most `1`. -/
theorem spectralNorm_consensusProjMatrix_le_one :
    Matrix.spectralNorm (Matrix.consensusProjMatrix ι) ≤ 1 := by
  rw [spectralNorm_eq_norm_toEuclideanCLM]
  exact Matrix.l2OpNorm_consensusProjMatrix_le_one

/-- The spectral norm of `Matrix.completeConsensus ι` is at most `1`. -/
theorem spectralNorm_completeConsensus_le_one :
    Matrix.spectralNorm (Matrix.completeConsensus ι) ≤ 1 := by
  rw [spectralNorm_eq_norm_toEuclideanCLM]
  refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ ?_
  rw [one_mul]; refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ?_
  have hsq : ‖Matrix.toEuclideanCLM (n := ι) (𝕜 := ℝ) (Matrix.completeConsensus ι) x‖ ^ 2 =
      x.ofLp ⬝ᵥ (Matrix.completeConsensus ι *ᵥ x.ofLp) := by
    rw [← real_inner_self_eq_norm_sq, Matrix.inner_toEuclideanCLM, Matrix.ofLp_toEuclideanCLM,
      ← Matrix.dotProduct_transpose_mulVec, Matrix.transpose_completeConsensus,
      Matrix.mulVec_mulVec, Matrix.completeConsensus_mul_self]
  have hnorm : x.ofLp ⬝ᵥ x.ofLp = ‖x‖ ^ 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [dotProduct, Real.norm_eq_abs, sq]
  have hpos : 0 ≤ x.ofLp ⬝ᵥ (Matrix.consensusProjMatrix ι *ᵥ x.ofLp) := by
    simpa [star_trivial] using Matrix.posSemidef_consensusProjMatrix.dotProduct_mulVec_nonneg x.ofLp
  rw [Matrix.consensusProjMatrix_eq_one_sub_completeConsensus, Matrix.sub_mulVec,
    Matrix.one_mulVec, dotProduct_sub] at hpos
  linarith

end SpectralNorm

section KronNormBounds

variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Squared operator-norm bound for `Matrix.kronIdMap` via `Matrix.spectralNorm`. -/
theorem norm_kronIdMap_sq_le_spectralNorm_sq (A : Matrix ι ι ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖Matrix.kronIdMap (E := E) A x‖ ^ 2 ≤ Matrix.spectralNorm A ^ 2 * ‖x‖ ^ 2 := by
  have h := Matrix.norm_kronIdMap_le_l2OpNorm_mul_norm (E := E) A x
  rw [← spectralNorm_eq_norm_toEuclideanCLM] at h
  simpa [mul_pow] using pow_le_pow_left₀ (norm_nonneg _) h 2

/-- Squared norm bound for `(W - I) ⊗ I` decomposed via `W - J` and the consensus projector. -/
theorem norm_kronIdMap_sub_one_sq_le (W : Matrix ι ι ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    ‖Matrix.kronIdMap (E := E) (W - 1) x‖ ^ 2 ≤
      2 * (Matrix.spectralNorm (W - Matrix.completeConsensus ι) ^ 2 + 1) * ‖x‖ ^ 2 := by
  rw [show W - 1 = (W - Matrix.completeConsensus ι) - Matrix.consensusProjMatrix ι by
    rw [Matrix.consensusProjMatrix_eq_one_sub_completeConsensus]; abel,
    Matrix.kronIdMap_sub, LinearMap.sub_apply]
  let u := Matrix.kronIdMap (E := E) (W - Matrix.completeConsensus ι) x
  let v := Matrix.kronIdMap (E := E) (Matrix.consensusProjMatrix ι) x
  have htri : ‖u - v‖ ^ 2 ≤ 2 * ‖u‖ ^ 2 + 2 * ‖v‖ ^ 2 := by
    nlinarith [norm_sub_sq_real u v, norm_add_sq_real u v, sq_nonneg ‖u + v‖]
  have hu := norm_kronIdMap_sq_le_spectralNorm_sq (W - Matrix.completeConsensus ι) x
  have hv : ‖v‖ ^ 2 ≤ ‖x‖ ^ 2 := by
    have hv0 := norm_kronIdMap_sq_le_spectralNorm_sq (E := E) (Matrix.consensusProjMatrix ι) x
    have hsp : Matrix.spectralNorm (Matrix.consensusProjMatrix ι) ^ 2 ≤ 1 := by
      have h1 := spectralNorm_consensusProjMatrix_le_one (ι := ι)
      nlinarith [Matrix.spectralNorm_nonneg (Matrix.consensusProjMatrix ι)]
    exact hv0.trans (by simpa using mul_le_mul_of_nonneg_right hsp (sq_nonneg ‖x‖))
  nlinarith

end KronNormBounds

/-! ### 2. Continuous Linear Maps and Balanced-Consensus Bridges -/

section ConsensusBridges

section ConsensusVecCLM

/-- Continuous linear map version of `Optimization.consensusVec`. -/
noncomputable def consensusVecCLM (ι : Type*) [Fintype ι] {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] : E →L[ℝ] (PiLp 2 fun _ : ι ↦ E) :=
  LinearMap.mkContinuous
    { toFun := Optimization.consensusVec ι
      map_add' := Optimization.consensusVec_add ι
      map_smul' := Optimization.consensusVec_smul ι }
    (Real.sqrt (Fintype.card ι)) fun z ↦ by
      have hsq : ‖Optimization.consensusVec ι z‖ ^ 2 ≤ (Real.sqrt (Fintype.card ι) * ‖z‖) ^ 2 := by
        rw [Optimization.norm_consensusVec_sq, mul_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
      exact le_of_sq_le_sq hsq (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg z))

/-- Evaluation formula for `consensusVecCLM`. -/
@[simp, grind =] theorem consensusVecCLM_apply (ι : Type*) [Fintype ι] {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] (z : E) :
    consensusVecCLM ι z = Optimization.consensusVec ι z := by rfl

/-- `Optimization.consensusVec` is continuous. -/
theorem continuous_consensusVec (ι : Type*) {E : Type*} [TopologicalSpace E] :
    Continuous (Optimization.consensusVec (E := E) ι) :=
  (PiLp.continuous_toLp 2 (fun _ : ι ↦ E)).comp (continuous_pi fun _ ↦ continuous_id)

end ConsensusVecCLM

section AgentMeanBridges

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `Matrix.agentMean` preserves zero. -/
theorem agentMean_zero : Matrix.agentMean (0 : PiLp 2 fun _ : ι ↦ E) = 0 := by
  simp [Matrix.agentMean_apply]

/-- `Matrix.agentMean` is additive. -/
theorem agentMean_add (x y : PiLp 2 fun _ : ι ↦ E) :
    Matrix.agentMean (x + y) = Matrix.agentMean x + Matrix.agentMean y :=
  Optimization.meanVec_add x y

/-- `Matrix.agentMean` preserves subtraction. -/
theorem agentMean_sub (x y : PiLp 2 fun _ : ι ↦ E) :
    Matrix.agentMean (x - y) = Matrix.agentMean x - Matrix.agentMean y :=
  Optimization.meanVec_sub x y

/-- `Matrix.agentMean` is homogeneous under real scalar multiplication. -/
theorem agentMean_smul (c : ℝ) (x : PiLp 2 fun _ : ι ↦ E) :
    Matrix.agentMean (c • x) = c • Matrix.agentMean x :=
  Optimization.meanVec_smul c x

/-- Continuous linear map version of `Matrix.agentMean`. -/
noncomputable def agentMeanCLM : (PiLp 2 fun _ : ι ↦ E) →L[ℝ] E :=
  (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, PiLp.proj 2 (fun _ : ι ↦ E) i

/-- Evaluation formula for `agentMeanCLM`. -/
@[simp, grind =] theorem agentMeanCLM_apply (x : PiLp 2 fun _ : ι ↦ E) :
    agentMeanCLM x = Matrix.agentMean x := by
  rw [agentMeanCLM, FunLike.coe_smul, Pi.smul_apply, FunLike.coe_sum, Finset.sum_apply,
    Matrix.agentMean_def]
  simp [PiLp.proj_apply]

/-- `Matrix.agentMean` commutes with finite sums. -/
theorem agentMean_sum {κ : Type*} (s : Finset κ) (f : κ → PiLp 2 fun _ : ι ↦ E) :
    Matrix.agentMean (∑ k ∈ s, f k) = ∑ k ∈ s, Matrix.agentMean (f k) := by
  simpa only [agentMeanCLM_apply] using map_sum (agentMeanCLM (ι := ι) (E := E)) f s

/-- `Matrix.agentMean` is continuous. -/
theorem continuous_agentMean : Continuous (Matrix.agentMean (ι := ι) (E := E)) :=
  (agentMeanCLM (ι := ι) (E := E)).continuous.congr fun x ↦ agentMeanCLM_apply x

/-- `Matrix.agentMean` is Borel measurable when `E` carries a compatible second-countable Borel
space. -/
theorem measurable_agentMean [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] :
    Measurable (Matrix.agentMean (ι := ι) (E := E)) :=
  continuous_agentMean.measurable

/-- Kronecker lift of `Matrix.completeConsensus ι` equals
`Optimization.consensusVec ι (Matrix.agentMean x)`. -/
theorem kronIdMap_completeConsensus_eq_consensusVec (x : PiLp 2 fun _ : ι ↦ E) :
    Matrix.kronIdMap (Matrix.completeConsensus ι) x =
      Optimization.consensusVec ι (Matrix.agentMean x) := by
  ext i
  rw [Matrix.kronIdMap_completeConsensus_apply, Optimization.consensusVec_apply,
    Matrix.agentMean_apply]

/-- Consensus deviation squared norm is bounded by total squared norm. -/
theorem norm_sub_consensusVec_sq_le [Nonempty ι] (x : PiLp 2 fun _ : ι ↦ E) :
    ‖x - Optimization.consensusVec ι (Matrix.agentMean x)‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hm : Matrix.agentMean x = Optimization.meanVec x := by
    rw [Matrix.agentMean_def, Optimization.meanVec_def]
  rw [hm, Optimization.norm_sub_consensusVec_meanVec_sq]
  linarith [mul_nonneg (Nat.cast_nonneg (Fintype.card ι)) (sq_nonneg ‖Optimization.meanVec x‖)]

/-- Scaled mean squared norm is bounded by total squared norm. -/
theorem norm_agentMean_sq_le [Nonempty ι] (x : PiLp 2 fun _ : ι ↦ E) :
    (Fintype.card ι : ℝ) * ‖Matrix.agentMean x‖ ^ 2 ≤ ‖x‖ ^ 2 := by
  have hm : Matrix.agentMean x = Optimization.meanVec x := by
    rw [Matrix.agentMean_def, Optimization.meanVec_def]
  rw [hm]
  have h := Optimization.norm_sub_consensusVec_meanVec_sq x
  linarith [sq_nonneg ‖x - Optimization.consensusVec ι (Optimization.meanVec x)‖]

end AgentMeanBridges

section BalancedConsensus

variable {ι : Type*} [Fintype ι]

/-- Any nonnegative doubly stochastic matrix (`Matrix.IsDoublyStochastic`) satisfies
`Matrix.IsBalancedConsensus`. -/
theorem isBalancedConsensus_of_isDoublyStochastic {W : Matrix ι ι ℝ}
    (hW : Matrix.IsDoublyStochastic W) : W.IsBalancedConsensus :=
  Matrix.isBalancedConsensus_iff_sum.mpr ⟨hW.rowSum_eq_one, hW.colSum_eq_one⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- `(W - completeConsensus ι) ⊗ I` annihilates constant consensus vectors when `W` satisfies
`Matrix.IsBalancedConsensus`. -/
theorem kronIdMap_sub_completeConsensus_consensusVec [Nonempty ι] {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (z : E) :
    Matrix.kronIdMap (E := E) (W - Matrix.completeConsensus ι)
      (Optimization.consensusVec ι z) = 0 := by
  have h1 : Matrix.kronIdMap (E := E) W (Optimization.consensusVec ι z) =
      Optimization.consensusVec ι z := by
    ext i
    simp [Matrix.kronIdMap_apply, Optimization.consensusVec_apply, ← Finset.sum_smul,
      (Matrix.isBalancedConsensus_iff_sum.mp hW).1 i]
  have hmean : Matrix.agentMean (Optimization.consensusVec ι z) = z := by
    rw [Optimization.consensusVec_def, Matrix.agentMean_replicate]
  rw [Matrix.kronIdMap_sub, LinearMap.sub_apply, h1, kronIdMap_completeConsensus_eq_consensusVec,
    hmean, sub_self]

/-- Balanced-consensus mixing preserves `Matrix.agentMean`. -/
theorem agentMean_kronIdMap_of_isBalancedConsensus {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (x : PiLp 2 fun _ : ι ↦ E) :
    Matrix.agentMean (Matrix.kronIdMap (E := E) W x) = Matrix.agentMean x := by
  simp only [Matrix.agentMean_apply, Matrix.kronIdMap_apply]
  congr 1; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun j _ ↦ by
    rw [← Finset.sum_smul, (Matrix.isBalancedConsensus_iff_sum.mp hW).2 j, one_smul]

/-- Consensus deviation after balanced-consensus mixing equals `(W - J) ⊗ I` on deviation. -/
theorem kronIdMap_sub_consensusVec_eq {W : Matrix ι ι ℝ}
    (hW : W.IsBalancedConsensus) (x : PiLp 2 fun _ : ι ↦ E) :
    Matrix.kronIdMap (E := E) W x -
        Optimization.consensusVec ι (Matrix.agentMean (Matrix.kronIdMap W x)) =
      Matrix.kronIdMap (W - Matrix.completeConsensus ι)
        (x - Optimization.consensusVec ι (Matrix.agentMean x)) := by
  have h := Matrix.kronIdMap_sub_completeConsensus_eq (E := E) hW x
  rw [kronIdMap_completeConsensus_eq_consensusVec] at h
  rw [agentMean_kronIdMap_of_isBalancedConsensus hW]
  exact h.symm

end BalancedConsensus

end ConsensusBridges

/-! ### 3. Objectives, Smoothness, Strong Convexity, and Global Minimizer -/

section Objectives

/-- Global average objective `f(x) = (card ι)⁻¹ * ∑ i, f_i(x)` via `Optimization.finAvg`. -/
@[expose] noncomputable def globalObj {ι E : Type*} [Fintype ι] (f : ι → E → ℝ) (x : E) : ℝ :=
  Optimization.finAvg fun i ↦ f i x

/-- Definitional formula for `globalObj`. -/
theorem globalObj_def {ι E : Type*} [Fintype ι] (f : ι → E → ℝ) (x : E) :
    globalObj f x = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i x := by
  rw [globalObj, Optimization.finAvg_def, smul_eq_mul]

/-- Evaluation formula for `globalObj`. -/
@[simp, grind =] theorem globalObj_apply {ι E : Type*} [Fintype ι] (f : ι → E → ℝ) (x : E) :
    globalObj f x = (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, f i x :=
  globalObj_def f x

/-- Global average gradient `(card ι)⁻¹ • ∑ i, gradF i x`. -/
@[expose] noncomputable def globalGrad {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (gradF : ι → E → E) (x : E) : E := (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, gradF i x

/-- Definitional formula for `globalGrad`. -/
theorem globalGrad_def {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (gradF : ι → E → E) (x : E) :
    globalGrad gradF x = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, gradF i x := rfl

/-- Evaluation formula for `globalGrad`. -/
@[simp, grind =] theorem globalGrad_apply {ι E : Type*} [Fintype ι] [AddCommMonoid E] [Module ℝ E]
    (gradF : ι → E → E) (x : E) :
    globalGrad gradF x = (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, gradF i x := rfl

/-- Stacked node-wise gradient vector `i ↦ gradF i (X i)` on `PiLp 2 (ι → E)`. -/
@[expose] def stackedGrad {ι E : Type*} (gradF : ι → E → E) (X : PiLp 2 fun _ : ι ↦ E) :
    PiLp 2 fun _ : ι ↦ E := WithLp.toLp 2 fun i ↦ gradF i (X i)

/-- Definitional formula for `stackedGrad`. -/
theorem stackedGrad_def {ι E : Type*} (gradF : ι → E → E) (X : PiLp 2 fun _ : ι ↦ E) :
    stackedGrad gradF X = WithLp.toLp 2 fun i ↦ gradF i (X i) := rfl

/-- Coordinate evaluation of `stackedGrad`. -/
@[simp, grind =] theorem stackedGrad_apply {ι E : Type*} (gradF : ι → E → E)
    (X : PiLp 2 fun _ : ι ↦ E) (i : ι) : stackedGrad gradF X i = gradF i (X i) := rfl

/-- Mean of `stackedGrad` evaluated at a consensus point equals `globalGrad`. -/
theorem agentMean_stackedGrad_consensusVec {ι E : Type*} [Fintype ι] [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] (gradF : ι → E → E) (x : E) :
    Matrix.agentMean (stackedGrad gradF (Optimization.consensusVec ι x)) = globalGrad gradF x := by
  simp [Matrix.agentMean_apply, stackedGrad_apply, Optimization.consensusVec_apply,
    globalGrad_apply]

end Objectives

section SmoothStrongConvex

variable {ι E : Type*} [Fintype ι] [Nonempty ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- If every `f i` is `L`-smooth, then `globalObj f` is `L`-smooth with gradient `globalGrad`. -/
theorem hasLipschitzGrad_globalObj {L : ℝ} {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) :
    TauCeti.HasLipschitzGrad L (globalObj f) (globalGrad gradF) := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  have hc_nn : 0 ≤ (Fintype.card ι : ℝ)⁻¹ := by positivity
  refine ⟨(hsmooth (Classical.arbitrary ι)).nonneg, fun x ↦ ?_, fun x y ↦ ?_⟩
  · have hsum := HasFDerivAt.fun_sum (u := Finset.univ) fun i _ ↦ (hsmooth i).hasFDerivAt x
    have hsmul := (hsum.const_smul (Fintype.card ι : ℝ)⁻¹).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun y ↦ globalObj_apply f y)
    refine hsmul.congr_fderiv ?_
    ext v; simp [globalGrad_apply]
  · rw [show globalGrad gradF x - globalGrad gradF y =
      (Fintype.card ι : ℝ)⁻¹ • ∑ i : ι, (gradF i x - gradF i y) by
        simp [globalGrad_apply, smul_sub, Finset.sum_sub_distrib],
      norm_smul, Real.norm_of_nonneg hc_nn]
    calc (Fintype.card ι : ℝ)⁻¹ * ‖∑ i : ι, (gradF i x - gradF i y)‖
        ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ i : ι, ‖gradF i x - gradF i y‖ :=
          mul_le_mul_of_nonneg_left (norm_sum_le Finset.univ _) hc_nn
      _ ≤ (Fintype.card ι : ℝ)⁻¹ * ∑ _i : ι, L * ‖x - y‖ :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hsmooth i).lipschitz x y) hc_nn
      _ = L * ‖x - y‖ := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
          rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]

/-- If every `f i` is `μ`-strongly convex, then `globalObj f` is `μ`-strongly convex. -/
theorem strongConvexOn_globalObj {μ : ℝ} {f : ι → E → ℝ}
    (hconv : ∀ i, StrongConvexOn univ μ (f i)) : StrongConvexOn univ μ (globalObj f) := by
  have hne : (Fintype.card ι : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [globalObj_apply, smul_eq_mul]
  have hmul := mul_le_mul_of_nonneg_left (Finset.sum_le_sum (s := Finset.univ) fun i _ ↦
    (hconv i).2 (mem_univ x) (mem_univ y) ha hb hab) (by positivity : 0 ≤ (Fintype.card ι : ℝ)⁻¹)
  simp only [smul_eq_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
    Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_sub, mul_add] at hmul
  have hterm : (Fintype.card ι : ℝ)⁻¹ * ((Fintype.card ι : ℝ) * (a * b * (μ / 2 * ‖x - y‖ ^ 2))) =
      a * b * (μ / 2 * ‖x - y‖ ^ 2) := by rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
  linarith

/-- Global `L`-Lipschitz bound for `stackedGrad gradF` on `PiLp 2 (ι → E)`. -/
theorem norm_stackedGrad_sub_le {L : ℝ} {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
    (X Y : PiLp 2 fun _ : ι ↦ E) :
    ‖stackedGrad gradF X - stackedGrad gradF Y‖ ≤ L * ‖X - Y‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (hsmooth (Classical.arbitrary ι)).nonneg (norm_nonneg _))
  rw [mul_pow, PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2, Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ by
    simpa [stackedGrad_apply, PiLp.sub_apply, mul_pow] using
      pow_le_pow_left₀ (norm_nonneg _) ((hsmooth i).lipschitz (X i) (Y i)) 2

/-- Linear norm growth bound for `stackedGrad gradF`. -/
theorem norm_stackedGrad_le {L : ℝ} {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) (X : PiLp 2 fun _ : ι ↦ E) :
    ‖stackedGrad gradF X‖ ≤ L * ‖X‖ + ‖stackedGrad gradF 0‖ := by
  have h1 := norm_add_le (stackedGrad gradF X - stackedGrad gradF 0) (stackedGrad gradF 0)
  have h2 := norm_stackedGrad_sub_le hsmooth X 0
  rw [sub_add_cancel] at h1; rw [sub_zero] at h2; linarith

/-- Quadratic growth bound for `globalObj f` from `L`-smoothness. -/
theorem abs_globalObj_le {L : ℝ} {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) (x : E) :
    |globalObj f x| ≤ |globalObj f 0| + ‖globalGrad gradF 0‖ * ‖x‖ + L / 2 * ‖x‖ ^ 2 := by
  have hs := (hasLipschitzGrad_globalObj hsmooth).abs_sub_sub_inner_le 0 x
  rw [sub_zero] at hs
  have htri : |globalObj f x| ≤ |globalObj f x - globalObj f 0 - ⟪globalGrad gradF 0, x⟫_ℝ| +
      |globalObj f 0 + ⟪globalGrad gradF 0, x⟫_ℝ| := by
    simpa [sub_add_cancel] using abs_add_le
      (globalObj f x - globalObj f 0 - ⟪globalGrad gradF 0, x⟫_ℝ)
      (globalObj f 0 + ⟪globalGrad gradF 0, x⟫_ℝ)
  have hlin : |globalObj f 0 + ⟪globalGrad gradF 0, x⟫_ℝ| ≤
      |globalObj f 0| + ‖globalGrad gradF 0‖ * ‖x‖ :=
    (abs_add_le _ _).trans (add_le_add le_rfl (abs_real_inner_le_norm (globalGrad gradF 0) x))
  linarith

omit [Fintype ι] [Nonempty ι] in
/-- `stackedGrad gradF` is globally continuous under `HasLipschitzGrad`. -/
theorem continuous_stackedGrad {L : ℝ} {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) : Continuous (stackedGrad gradF) :=
  (PiLp.continuous_toLp 2 (fun _ : ι ↦ E)).comp
    (continuous_pi fun i ↦ (hsmooth i).continuous_grad.comp
      ((continuous_apply i).comp (PiLp.continuous_ofLp 2 _)))

/-- `globalGrad gradF` is continuous under `HasLipschitzGrad`. -/
theorem continuous_globalGrad {L : ℝ} {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) : Continuous (globalGrad gradF) :=
  (hasLipschitzGrad_globalObj hsmooth).continuous_grad

/-- `globalObj f` is continuous under `HasLipschitzGrad`. -/
theorem continuous_globalObj {L : ℝ} {f : ι → E → ℝ} {gradF : ι → E → E}
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) : Continuous (globalObj f) :=
  (hasLipschitzGrad_globalObj hsmooth).continuous

section Minimizer

variable [CompleteSpace E]

/-- Existence of a global minimizer of `globalObj f` under strong convexity and smoothness. -/
theorem exists_isMinOn_globalObj {f : ι → E → ℝ} {gradF : ι → E → E} {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : ∀ i, StrongConvexOn univ μ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) :
    ∃ xstar : E, IsMinOn (globalObj f) univ xstar := by
  by_cases hnt : Nontrivial E
  · have hgc := strongConvexOn_globalObj hconv
    have hgs := hasLipschitzGrad_globalObj hsmooth
    let α : ℝ := 1 / L
    have hα_pos : 0 < α := one_div_pos.mpr hL
    have hα_le : α ≤ 2 / (μ + L) := by
      rw [le_div_iff₀ (add_pos hμ hL), show α * (μ + L) = (μ + L) / L by
        simp [α, div_eq_mul_inv, mul_comm], div_le_iff₀ hL]
      linarith [hgc.le_of_hasLipschitzGrad hgs]
    have hμα : μ * α ≤ 1 := by
      simpa [α, div_eq_mul_inv] using (div_le_one hL).mpr (hgc.le_of_hasLipschitzGrad hgs)
    have hlip := TauCeti.lipschitzWith_gradStep_of_strongConvexOn_of_hasLipschitzGrad
      hμ hL hgc hgs hα_pos.le hα_le hμα
    have hK : Real.toNNReal (1 - μ * α) < 1 :=
      Real.toNNReal_lt_one.mpr (by linarith [mul_pos hμ hα_pos])
    let hcw : ContractingWith (Real.toNNReal (1 - μ * α))
        (fun x ↦ x - α • globalGrad gradF x) := ⟨hK, hlip⟩
    let xstar := hcw.fixedPoint (fun x ↦ x - α • globalGrad gradF x)
    have hsmul0 : α • globalGrad gradF xstar = 0 := by
      have hs := sub_eq_zero.mpr hcw.fixedPoint_isFixedPt
      rwa [sub_sub_cancel_left, neg_eq_zero] at hs
    have hg0 : globalGrad gradF xstar = 0 := (smul_eq_zero.mp hsmul0).resolve_left hα_pos.ne'
    refine ⟨xstar, isMinOn_univ_iff.mpr fun y ↦ ?_⟩
    have htan := hgc.add_inner_add_half_le_of_hasFDerivAt (hgs.hasFDerivAt xstar) y
    rw [hg0, inner_zero_left, add_zero] at htan
    have hnn : 0 ≤ μ / 2 * ‖y - xstar‖ ^ 2 :=
      mul_nonneg (div_nonneg hμ.le zero_le_two) (sq_nonneg _)
    linarith
  · rw [not_nontrivial_iff_subsingleton] at hnt
    exact ⟨0, isMinOn_univ_iff.mpr fun y ↦ by rw [Subsingleton.elim y 0]⟩

/-- Canonical global minimizer of `globalObj f` under strong convexity and smoothness. -/
noncomputable def globalMinimizer (f : ι → E → ℝ) (gradF : ι → E → E) (μ L : ℝ)
    (hμ : 0 < μ) (hL : 0 < L) (hconv : ∀ i, StrongConvexOn univ μ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) : E :=
  Classical.choose (exists_isMinOn_globalObj hμ hL hconv hsmooth)

/-- `globalMinimizer` is a global minimizer of `globalObj f`. -/
theorem isMinOn_globalMinimizer {f : ι → E → ℝ} {gradF : ι → E → E} {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : ∀ i, StrongConvexOn univ μ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) :
    IsMinOn (globalObj f) univ (globalMinimizer f gradF μ L hμ hL hconv hsmooth) :=
  Classical.choose_spec (exists_isMinOn_globalObj hμ hL hconv hsmooth)

/-- Uniqueness: any global minimizer of `globalObj f` equals `globalMinimizer`. -/
theorem eq_globalMinimizer_of_isMinOn {f : ι → E → ℝ} {gradF : ι → E → E} {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : ∀ i, StrongConvexOn univ μ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i))
    {x : E} (hx : IsMinOn (globalObj f) univ x) :
    x = globalMinimizer f gradF μ L hμ hL hconv hsmooth := by
  let xstar := globalMinimizer f gradF μ L hμ hL hconv hsmooth
  have hquad := (strongConvexOn_globalObj hconv).half_mul_norm_sub_sq_le_of_isMin
    (isMinOn_globalMinimizer hμ hL hconv hsmooth) x
  have hle : globalObj f x ≤ globalObj f xstar := hx (mem_univ xstar)
  have hnsq : ‖x - xstar‖ ^ 2 ≤ 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hnsq (sq_nonneg _))))

/-- First-order stationarity at `globalMinimizer`: `globalGrad gradF xstar = 0`. -/
theorem globalGrad_globalMinimizer_eq_zero {f : ι → E → ℝ} {gradF : ι → E → E} {μ L : ℝ}
    (hμ : 0 < μ) (hL : 0 < L) (hconv : ∀ i, StrongConvexOn univ μ (f i))
    (hsmooth : ∀ i, TauCeti.HasLipschitzGrad L (f i) (gradF i)) :
    globalGrad gradF (globalMinimizer f gradF μ L hμ hL hconv hsmooth) = 0 :=
  (hasLipschitzGrad_globalObj hsmooth).grad_eq_zero_of_isMin
    (isMinOn_globalMinimizer hμ hL hconv hsmooth)

end Minimizer

end SmoothStrongConvex

end Papers.arxiv_2512_01732
