module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yahya Sattar, Yassir Jedra, Maryam Fazel,
   Sarah Dean, "Finite Sample Identification of Partially Observed Bilinear Dynamical Systems",
   arXiv:2501.07652 (v2), https://arxiv.org/abs/2501.07652. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2501_07652.SystemAndStability
public import Papers.arxiv_2501_07652.CovariateFeatures
public import Papers.arxiv_2501_07652.ConcentrationTools
public import Papers.arxiv_2501_07652.MarkovParameters
public import Papers.arxiv_2501_07652.MultiplierAndBias
public import Papers.arxiv_2501_07652.PersistenceOfExcitation
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Distributions.Gaussian.Real
import TauCeti.Probability.Independence.DisjointBlocks
import TauCeti.Probability.Independence.InfinitePi

/-!
# Main Finite-Sample Identification Theorem (`arXiv:2501.07652v2`)

Formalizes Theorem 1 (`thm:main`, `main.tex:1449-1458`) and its proof in Appendix C.1
(`main.tex:2150-2163`) of *Finite Sample Identification of Partially Observed Bilinear Dynamical
Systems* (`arXiv:2501.07652v2`) under standard Lean axioms.

## Main declarations

* `measure_norm_leastSquaresEstimator_sub_le`: high-probability operator-norm error bound
  `‖\hat{G} - G‖_{op} ≤ 50 (1 + ‖C‖) (‖B‖ + σ) ((κ ^ 2 * ρ ^ L + κ) / (1 - ρ)) √(...)`
  with probability at least `1 - δ` under uniform scaled spherical excitation and sphere uniform
  stability (`thm:main`, `eq:error bound`, `eqn:trajectory_size_main_thm`).
* `exists_poly_const_measure_norm_leastSquaresEstimator_sub_le`: existential `C > 0` formulation
  matching `main.tex:1451-1457` uniformly across `L, T, δ, κ, ρ, Ω, μ, u, w, z`.
* `exists_joint_nonvacuous_mainTheorem_witness`: concrete `n = p = m = 2` infinite-product
  witness jointly satisfying every hypothesis of `measure_norm_leastSquaresEstimator_sub_le` on
  a non-commuting bilinear system.
-/

public section
noncomputable section

namespace Papers.arxiv_2501_07652

open MeasureTheory ProbabilityTheory Metric
open scoped Matrix Matrix.Norms.L2Operator MatrixOrder ENNReal NNReal InnerProductSpace
  RealInnerProductSpace

/-! ### Private Measurability and Elementary Bound Helpers -/

private theorem continuous_matrix_mul_pi_main {n : ℕ} {β : Type*} [TopologicalSpace β] :
    ∀ {k : ℕ} (f : Fin k → β → Matrix (Fin n) (Fin n) ℝ), (∀ r, Continuous (f r)) →
      Continuous (fun x ↦ (List.ofFn fun r : Fin k ↦ f r x).prod)
  | 0, _, _ => by simp only [List.ofFn_zero, List.prod_nil]; exact continuous_const
  | _ + 1, f, hf => by
    simp only [List.ofFn_succ, List.prod_cons]
    exact (hf 0).mul (continuous_matrix_mul_pi_main (fun r ↦ f r.succ) fun r ↦ hf r.succ)

private theorem continuous_stateMatrix_main {n p m : ℕ} (sys : BilinearDynamics n p m) :
    Continuous sys.stateMatrix := by
  have hfun : sys.stateMatrix = fun u ↦ sys.A₀ + ∑ k : Fin p, u k • sys.A k := by
    ext u i j; rw [sys.stateMatrix_def]
  rw [hfun]
  exact continuous_const.add (continuous_finsetSum Finset.univ fun k _ ↦
    (PiLp.continuous_apply 2 _ k).smul continuous_const)

private theorem continuous_mul_left_matrix {ι κ μ : Type*} [Fintype κ] (A : Matrix ι κ ℝ) :
    Continuous (fun M : Matrix κ μ ℝ ↦ A * M) :=
  continuous_pi fun i ↦ continuous_pi fun j ↦ continuous_finsetSum Finset.univ fun q _ ↦
    (continuous_const : Continuous fun _ : Matrix κ μ ℝ ↦ A i q).mul
      ((continuous_apply j).comp (continuous_apply q))

private theorem reverseWordProd_eq_ofFn_rev_main {n p m : ℕ} (sys : BilinearDynamics n p m)
    (u : ℕ → EuclideanSpace ℝ (Fin p)) (start len : ℕ) :
    sys.reverseWordProd u start len =
      (List.ofFn fun r : Fin len ↦ sys.stateMatrix (u (start + (Fin.rev r).1))).prod := by
  rw [sys.reverseWordProd_def]; congr 1
  refine List.ext_getElem (by simp) fun i hi₁ _ ↦ ?_
  simp only [List.length_map, List.length_reverse, List.length_range] at hi₁
  simp only [List.getElem_map, List.getElem_reverse, List.getElem_range, List.length_range,
    List.getElem_ofFn, Fin.val_rev]
  congr 3; omega

private theorem measurable_reverseWordProd_main {Ω : Type*} [MeasurableSpace Ω] {n p m : ℕ}
    (sys : BilinearDynamics n p m) {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hu : ∀ s, Measurable (u s)) (start len : ℕ) :
    Measurable (fun ω ↦ sys.reverseWordProd (fun s ↦ u s ω) start len) := by
  simp_rw [reverseWordProd_eq_ofFn_rev_main sys]
  have hwin : Continuous (fun v : Fin len → EuclideanSpace ℝ (Fin p) ↦
      (List.ofFn fun r : Fin len ↦ sys.stateMatrix (v (Fin.rev r))).prod) :=
    continuous_matrix_mul_pi_main _ fun _ ↦
      (continuous_stateMatrix_main sys).comp (continuous_apply _)
  have hg : Measurable (fun ω (r : Fin len) ↦ u (start + r.1) ω) :=
    measurable_pi_iff.mpr fun r ↦ hu (start + r.1)
  exact hwin.measurable.comp hg

private theorem measurable_matrix_toEuclideanLin_apply_main {Ω : Type*} [MeasurableSpace Ω]
    {ι κ : Type*} [Fintype κ] [DecidableEq κ] {M : Ω → Matrix ι κ ℝ}
    {v : Ω → EuclideanSpace ℝ κ} (hM : Measurable M) (hv : Measurable v) (j : ι) :
    Measurable (fun ω ↦ (M ω).toEuclideanLin (v ω) j) := by
  change Measurable fun ω ↦ ∑ k : κ, M ω j k * v ω k
  exact Finset.measurable_sum Finset.univ fun k _ ↦
    ((measurable_pi_apply k).comp ((measurable_pi_apply j).comp hM)).mul
      ((PiLp.continuous_apply 2 _ k).measurable.comp hv)

private theorem measurable_stateTrajectory_main {Ω : Type*} [MeasurableSpace Ω] {n p m : ℕ}
    (sys : BilinearDynamics n p m) {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hu_meas : ∀ s, Measurable (u s))
    (hw_meas : ∀ s, Measurable (w s)) (t : ℕ) :
    Measurable (fun ω ↦ sys.stateTrajectory (fun s ↦ u s ω) (fun s ↦ w s ω) t) := by
  induction t with
  | zero => simp [BilinearDynamics.stateTrajectory_zero, measurable_const]
  | succ t ih =>
    simp_rw [BilinearDynamics.stateTrajectory_succ]
    have hA := (continuous_stateMatrix_main sys).measurable.comp (hu_meas t)
    have hAx : Measurable (fun ω ↦ (sys.stateMatrix (u t ω)).toEuclideanLin
        (sys.stateTrajectory (fun s ↦ u s ω) (fun s ↦ w s ω) t)) :=
      (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun i ↦
        measurable_matrix_toEuclideanLin_apply_main hA ih i)
    exact (hAx.add ((LinearMap.continuous_of_finiteDimensional
      sys.B.toEuclideanLin).measurable.comp (hu_meas t))).add (hw_meas t)

private theorem measurable_covariateGramMatrix {Ω : Type*} [MeasurableSpace Ω] {p : ℕ}
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)} (hu_meas : ∀ s, Measurable (u s)) (L T : ℕ) :
    Measurable (fun ω ↦ covariateGramMatrix (fun s ↦ u s ω) L T) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp_rw [covariateGramMatrix_apply]
  refine Finset.measurable_sum (Finset.Icc L T) fun t _ ↦ ?_
  exact ((PiLp.continuous_apply 2 _ i).measurable.comp (measurable_covariateVec u hu_meas L t)).mul
    ((PiLp.continuous_apply 2 _ j).measurable.comp (measurable_covariateVec u hu_meas L t))

private theorem measurableSet_le_lambdaMin_covariateGramMatrix {Ω : Type*} [MeasurableSpace Ω]
    {p L T : ℕ} (hp : 1 ≤ p) {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    (hu_meas : ∀ s, Measurable (u s)) (c : ℝ) :
    MeasurableSet {ω | c ≤ (covariateGramMatrix (fun s ↦ u s ω) L T).lambdaMin} := by
  have _ : Nonempty (CovariateIdx p L) := nonempty_covariateIdx hp
  let d := CovariateIdx p L
  let S : Set (Matrix d d ℝ) :=
    {M | M.IsSymm} ∩ ⋂ v : d → ℝ, {M | c * (v ⬝ᵥ v) ≤ v ⬝ᵥ (M *ᵥ v)}
  have hS_closed : IsClosed S := by
    have hentry : ∀ i j : d, Continuous (fun M : Matrix d d ℝ ↦ M i j) := fun i j ↦
      (continuous_apply j : Continuous fun r : d → ℝ ↦ r j).comp
        (continuous_apply i : Continuous fun M : d → d → ℝ ↦ M i)
    have hsymm_closed : IsClosed {M : Matrix d d ℝ | M.IsSymm} := by
      have heq : {M : Matrix d d ℝ | M.IsSymm} = ⋂ i : d, ⋂ j : d, {M | M j i = M i j} := by
        ext M
        simp only [Set.mem_ofPred_eq, Set.mem_iInter]
        exact ⟨fun h i j ↦ by change Mᵀ = M at h; rw [← Matrix.transpose_apply M i j, h],
          fun h ↦ by ext i j; exact h i j⟩
      rw [heq]
      exact isClosed_iInter fun i ↦ isClosed_iInter fun j ↦
        isClosed_eq (hentry j i) (hentry i j)
    refine hsymm_closed.inter (isClosed_iInter fun v ↦ ?_)
    have hcont : Continuous (fun M : Matrix d d ℝ ↦ v ⬝ᵥ (M *ᵥ v)) :=
      continuous_finsetSum Finset.univ (f := fun i (M : Matrix d d ℝ) ↦ v i * (M *ᵥ v) i)
        fun i _ ↦ continuous_const.mul
          (continuous_finsetSum Finset.univ (f := fun j (M : Matrix d d ℝ) ↦ M i j * v j)
            fun j _ ↦ (hentry i j).mul continuous_const)
    exact isClosed_le continuous_const hcont
  have hpre : {ω | c ≤ (covariateGramMatrix (fun s ↦ u s ω) L T).lambdaMin} =
      (fun ω ↦ covariateGramMatrix (fun s ↦ u s ω) L T) ⁻¹' S := by
    ext ω
    set M := covariateGramMatrix (fun s ↦ u s ω) L T
    have hsymm : M.IsSymm := isSymm_covariateGramMatrix _ L T
    have hherm : (M - c • (1 : Matrix d d ℝ)).IsHermitian := by
      rw [Matrix.isHermitian_iff_isSymm]
      simpa using hsymm.sub (Matrix.isSymm_one.smul c)
    simp only [Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_inter_iff, Set.mem_iInter, S]
    constructor
    · intro hlam
      refine ⟨hsymm, fun v ↦ ?_⟩
      have hpsd : (M - c • (1 : Matrix d d ℝ)).PosSemidef :=
        Matrix.le_iff.mp ((hsymm.le_lambdaMin_iff_smul_one_le c).mp hlam)
      have hdot := hpsd.re_dotProduct_nonneg v
      simp only [RCLike.re_to_real, star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec,
        Matrix.one_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg] at hdot
      exact hdot
    · rintro ⟨_, hv⟩
      rw [hsymm.le_lambdaMin_iff_smul_one_le c, Matrix.le_iff]
      refine Matrix.posSemidef_iff_dotProduct_mulVec.mpr ⟨hherm, fun v ↦ ?_⟩
      simp only [star_trivial, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
        dotProduct_sub, dotProduct_smul, smul_eq_mul, sub_nonneg]
      exact hv v
  rw [hpre]
  exact hS_closed.measurableSet.preimage (measurable_covariateGramMatrix hu_meas L T)

private theorem measurable_multiplierProcessMatrix_main {Ω : Type*} [MeasurableSpace Ω]
    {n p m : ℕ} (sys : BilinearDynamics n p m) {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} {z : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hu_meas : ∀ s, Measurable (u s)) (hw_meas : ∀ s, Measurable (w s))
    (hz_meas : ∀ s, Measurable (z s)) (L T : ℕ) :
    Measurable (fun ω ↦
      multiplierProcessMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω) L T) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp_rw [multiplierProcessMatrix_apply]
  refine Finset.measurable_sum (Finset.Icc L T) fun t _ ↦ ?_
  have hcov := (PiLp.continuous_apply 2 _ i).measurable.comp (measurable_covariateVec u hu_meas L t)
  have hnoise_vec : Measurable (fun ω ↦
      (sys.noisePropagationMatrix (fun s ↦ u s ω) L t).toEuclideanLin
        (stackedNoiseVec (fun s ↦ w s ω) (fun s ↦ z s ω) L t)) := by
    simp_rw [sys.noisePropagationMatrix_toEuclideanLin_stackedNoiseVec]
    refine (hz_meas t).add (Finset.measurable_sum Finset.univ fun ℓ _ ↦ ?_)
    have hmat : Measurable (fun ω ↦
        sys.C * sys.reverseWordProd (fun s ↦ u s ω) (t - ℓ.1) ℓ.1) :=
      (continuous_mul_left_matrix sys.C).measurable.comp
        (measurable_reverseWordProd_main sys hu_meas (t - ℓ.1) ℓ.1)
    exact (PiLp.continuous_toLp 2 _).measurable.comp (measurable_pi_iff.mpr fun q ↦
      measurable_matrix_toEuclideanLin_apply_main hmat (hw_meas (t - 1 - ℓ.1)) q)
  exact hcov.mul ((PiLp.continuous_apply 2 _ j).measurable.comp hnoise_vec)

private theorem measurable_truncationBiasMatrix_main {Ω : Type*} [MeasurableSpace Ω] {n p m : ℕ}
    (sys : BilinearDynamics n p m) {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)} (hu_meas : ∀ s, Measurable (u s))
    (hw_meas : ∀ s, Measurable (w s)) (L T : ℕ) :
    Measurable (fun ω ↦ truncationBiasMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) L T) := by
  refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun j ↦ ?_
  simp_rw [truncationBiasMatrix_apply]
  refine Finset.measurable_sum (Finset.Icc L T) fun t _ ↦ ?_
  have hcov := (PiLp.continuous_apply 2 _ i).measurable.comp (measurable_covariateVec u hu_meas L t)
  have hmat : Measurable (fun ω ↦
      sys.C * sys.reverseWordProd (fun s ↦ u s ω) (t - L) L) :=
    (continuous_mul_left_matrix sys.C).measurable.comp
      (measurable_reverseWordProd_main sys hu_meas (t - L) L)
  have herr_j : Measurable (fun ω ↦
      sys.truncationError (fun s ↦ u s ω) (fun s ↦ w s ω) L t j) := by
    simp_rw [BilinearDynamics.truncationError_def]
    exact measurable_matrix_toEuclideanLin_apply_main hmat
      (measurable_stateTrajectory_main sys hu_meas hw_meas (t - L)) j
  exact hcov.mul herr_j

private theorem log_div_third_le {x : ℝ} (hx : 2 ≤ x) :
    Real.log (x / ((1 : ℝ) / 3)) ≤ 3 * Real.log x := by
  have hcube : x / ((1 : ℝ) / 3) ≤ x ^ 3 := by
    have h1 : x / ((1 : ℝ) / 3) = 3 * x := by ring
    rw [h1]
    nlinarith only [hx, sq_nonneg x]
  exact (Real.log_le_log (by positivity) hcube).trans_eq (by rw [Real.log_pow]; norm_num)

private theorem map_inner_stdGaussian_main {p : ℕ} (θ : EuclideanSpace ℝ (Fin p)) :
    (stdGaussian (EuclideanSpace ℝ (Fin p))).map (fun x ↦ ⟪θ, x⟫_ℝ) =
      gaussianReal 0 (‖θ‖₊ ^ 2) := by
  refine Measure.ext_of_charFun ?_; ext t
  change charFun ((stdGaussian (EuclideanSpace ℝ (Fin p))).map (innerSL ℝ θ)) t = _
  rw [charFun_map_eq_charFunDual_smul, charFunDual_stdGaussian, charFun_gaussianReal]
  simp only [norm_smul, Real.norm_eq_abs, innerSL_apply_norm, Complex.ofReal_mul,
    Complex.ofReal_zero, mul_zero, zero_mul, NNReal.coe_pow, coe_nnNorm, Complex.ofReal_pow,
    zero_sub]
  congr 1; norm_cast; rw [mul_pow, sq_abs]; ring

private theorem isSubgaussianVec_of_hasLaw_stdGaussian_main {Ω : Type*} [MeasurableSpace Ω]
    {μ : Measure Ω} {p : ℕ} {X : Ω → EuclideanSpace ℝ (Fin p)}
    (hX : HasLaw X (stdGaussian (EuclideanSpace ℝ (Fin p))) μ) :
    IsSubgaussianVec X 1 μ := fun θ ↦ by
  have hlaw : HasLaw (fun ω ↦ ⟪θ, X ω⟫_ℝ) (gaussianReal 0 (‖θ‖₊ ^ 2)) μ :=
    ({ aemeasurable := (innerSL ℝ θ).continuous.aemeasurable,
       map_eq := map_inner_stdGaussian_main θ } :
      HasLaw (fun x ↦ ⟪θ, x⟫_ℝ) (gaussianReal 0 (‖θ‖₊ ^ 2))
        (stdGaussian (EuclideanSpace ℝ (Fin p)))).comp hX
  refine ⟨fun t ↦ ?_, fun t ↦ ?_⟩
  · have hint : Integrable (fun x : ℝ ↦ Real.exp (t * x)) (μ.map (fun ω ↦ ⟪θ, X ω⟫_ℝ)) := by
      rw [hlaw.map_eq]; exact integrable_exp_mul_gaussianReal t
    exact (integrable_map_measure (by fun_prop) hlaw.aemeasurable).mp hint
  · rw [mgf_gaussianReal hlaw t, zero_mul, zero_add]
    exact Real.exp_le_exp.mpr (by simp only [mul_one, NNReal.coe_pow, coe_nnNorm]; rfl)

/-! ### 1. Main Finite-Sample Identification Theorem (`thm:main`) -/

/-- Main finite-sample identification guarantee for the Markov-like parameter matrix
`sys.markovMatrix L` (Theorem 1, `thm:main`, `eq:error bound`,
`eqn:trajectory_size_main_thm`, `main.tex:1449-1458, 2150-2163`): under uniform stability on
`√p · 𝒮^{p-1}`, independent `Uniform(√p · 𝒮^{p-1})` inputs, independent zero-mean
`σ²`-subgaussian noise processes, and the trajectory length condition `hT`, the least-squares
estimator achieves error at most `50 (1 + ‖C‖) (‖B‖ + σ) ((κ² ρ^L + κ) / (1 - ρ)) √(...)` with
probability at least `1 - δ`. -/
theorem measure_norm_leastSquaresEstimator_sub_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {n p m L T : ℕ} (hp : 1 ≤ p) (hL : 1 ≤ L)
    (sys : BilinearDynamics n p m) {κ ρ σ δ : ℝ}
    (hσ : 0 < σ) (hδ0 : 0 < δ) (hδ1 : δ < 1)
    (hstab : sys.IsSphereUniformlyStable κ ρ)
    {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
    {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
    {z : ℕ → Ω → EuclideanSpace ℝ (Fin m)}
    (hu_meas : ∀ t, Measurable (u t))
    (hw_meas : ∀ t, Measurable (w t))
    (hz_meas : ∀ t, Measurable (z t))
    (hu_law : ∀ t, HasLaw (u t) (uniformScaledSphereMeasure p) μ)
    (hu_ind : iIndepFun u μ)
    (hw_subG : ∀ t, IsSubgaussianVec (w t) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (hz_subG : ∀ t, IsSubgaussianVec (z t) ⟨σ ^ 2, sq_nonneg σ⟩ μ)
    (hw_ind : iIndepFun w μ)
    (hz_ind : iIndepFun z μ)
    (hind_wz : IndepFun (fun ω t ↦ w t ω) (fun ω t ↦ z t ω) μ)
    (hind_u_wz : IndepFun (fun ω t ↦ u t ω) (fun ω ↦ (fun t ↦ w t ω, fun t ↦ z t ω)) μ)
    (hT : 48 * (L : ℝ) * (L + 1 : ℝ) * ((3 * (p : ℝ)) / (p + 2)) ^ (L + 1) *
        (Real.log ((L + 1 : ℝ) / δ) +
          (p + 1 : ℝ) ^ (L + 1) * Real.log ((p + 1 : ℝ) ^ (L + 1) / δ)) ≤
      (T : ℝ) - L) :
    1 - δ ≤ μ.real {ω |
      ‖leastSquaresEstimator
            (sys.outputTrajectory (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω))
            (fun s ↦ u s ω) L T -
          sys.markovMatrix L‖ ≤
        (50 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ ^ 2 * ρ ^ L + κ) / (1 - ρ) *
          Real.sqrt (L * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) *
            (Real.log (Real.exp 1 * L / δ) + m + n * L + (p + 1 : ℝ) ^ (L + 1)) /
              ((T : ℝ) - L))} := by
  have hstab_raw := hstab
  rw [BilinearDynamics.isSphereUniformlyStable_iff,
    BilinearDynamics.isUniformlyStable_iff] at hstab
  obtain ⟨hκ, hρ0, hρ1, _, _⟩ := hstab
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hρ1
  have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast hp
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hL
  have hA4 : 4 ≤ (p + 1 : ℝ) ^ (L + 1) :=
    ((by norm_num : (4 : ℝ) = 2 ^ 2).le.trans (pow_le_pow_right₀ (by norm_num) (by omega))).trans
      (pow_le_pow_left₀ (by norm_num) (by linarith only [hp1]) _)
  have hsph_ge1 : 1 ≤ ((3 * (p : ℝ)) / (p + 2)) ^ (L + 1) :=
    one_le_pow₀ ((le_div_iff₀ (by positivity)).mpr (by linarith only [hp1]))
  have hlogL_nn : 0 ≤ Real.log ((L + 1 : ℝ) / δ) :=
    Real.log_nonneg ((one_le_div hδ0).mpr (by linarith only [hL1, hδ1]))
  have hlogA_gt1 : 1 < Real.log ((p + 1 : ℝ) ^ (L + 1) / δ) :=
    (Real.lt_log_iff_exp_lt (by positivity)).mpr <| by
      have hexp := Real.exp_one_lt_d9
      have h4 : 4 < (p + 1 : ℝ) ^ (L + 1) / δ := by
        rw [lt_div_iff₀ hδ0]; nlinarith only [hA4, hδ0, hδ1]
      linarith only [hexp, h4]
  have hT_sub_pos : 1 ≤ (T : ℝ) - L := by
    have h4 : 4 ≤ Real.log ((L + 1 : ℝ) / δ) +
        (p + 1 : ℝ) ^ (L + 1) * Real.log ((p + 1 : ℝ) ^ (L + 1) / δ) := by
      nlinarith only [hA4, hlogL_nn, hlogA_gt1]
    have hLL : 2 ≤ (L : ℝ) * (L + 1 : ℝ) := by nlinarith only [hL1]
    have hmul : 2 ≤ (L : ℝ) * (L + 1 : ℝ) * ((3 * (p : ℝ)) / (p + 2)) ^ (L + 1) := by
      nlinarith only [hLL, hsph_ge1]
    linarith only [hT, mul_le_mul hmul h4 (by norm_num) (by positivity)]
  have hTL_nn : 0 ≤ (T : ℝ) - L := by linarith only [hT_sub_pos]
  have hTLp : 0 < (T : ℝ) - L := by linarith only [hT_sub_pos]
  have hLT : L < T := by
    by_contra h
    have hle : (T : ℝ) ≤ L := by exact_mod_cast Nat.le_of_not_lt h
    linarith only [hT_sub_pos, hle]
  have hT_sub_cast : ((T - L : ℕ) : ℝ) = (T : ℝ) - L := Nat.cast_sub hLT.le
  let δ₃ : ℝ := δ / 3
  have hδ₃_0 : 0 < δ₃ := div_pos hδ0 (by norm_num)
  have hδ₃_1 : δ₃ < 1 := (div_le_self hδ0.le (by norm_num)).trans_lt hδ1
  have hT_pe : 16 * (L : ℝ) * (L + 1 : ℝ) * ((3 * (p : ℝ)) / (p + 2)) ^ (L + 1) *
      (Real.log ((L + 1 : ℝ) / δ₃) +
        (p + 1 : ℝ) ^ (L + 1) * Real.log ((p + 1 : ℝ) ^ (L + 1) / δ₃)) ≤ (T : ℝ) - L := by
    have hlogL3 : Real.log ((L + 1 : ℝ) / δ₃) ≤ 3 * Real.log ((L + 1 : ℝ) / δ) := by
      have hdiv : (L + 1 : ℝ) / δ₃ = ((L + 1 : ℝ) / δ) / ((1 : ℝ) / 3) := by
        simp only [δ₃]; ring
      rw [hdiv]
      exact log_div_third_le ((le_div_iff₀ hδ0).mpr (by nlinarith only [hL1, hδ0, hδ1]))
    have hlogA3 : Real.log ((p + 1 : ℝ) ^ (L + 1) / δ₃) ≤
        3 * Real.log ((p + 1 : ℝ) ^ (L + 1) / δ) := by
      have hdiv : (p + 1 : ℝ) ^ (L + 1) / δ₃ =
          ((p + 1 : ℝ) ^ (L + 1) / δ) / ((1 : ℝ) / 3) := by
        simp only [δ₃]; ring
      rw [hdiv]
      exact log_div_third_le ((le_div_iff₀ hδ0).mpr (by nlinarith only [hA4, hδ0, hδ1]))
    calc 16 * (L : ℝ) * (L + 1 : ℝ) * ((3 * (p : ℝ)) / (p + 2)) ^ (L + 1) *
          (Real.log ((L + 1 : ℝ) / δ₃) +
            (p + 1 : ℝ) ^ (L + 1) * Real.log ((p + 1 : ℝ) ^ (L + 1) / δ₃))
        ≤ 16 * (L : ℝ) * (L + 1 : ℝ) * ((3 * (p : ℝ)) / (p + 2)) ^ (L + 1) *
            (3 * Real.log ((L + 1 : ℝ) / δ) +
              (p + 1 : ℝ) ^ (L + 1) * (3 * Real.log ((p + 1 : ℝ) ^ (L + 1) / δ))) := by gcongr
      _ = 48 * (L : ℝ) * (L + 1 : ℝ) * ((3 * (p : ℝ)) / (p + 2)) ^ (L + 1) *
            (Real.log ((L + 1 : ℝ) / δ) +
              (p + 1 : ℝ) ^ (L + 1) * Real.log ((p + 1 : ℝ) ^ (L + 1) / δ)) := by ring
      _ ≤ (T : ℝ) - L := hT
  have hE1 : 1 - δ₃ ≤ μ.real {ω | (T - L + 1 : ℝ) / 4 ≤
      (covariateGramMatrix (fun s ↦ u s ω) L T).lambdaMin} :=
    measure_lambdaMin_covariateGramMatrix_ge_of_uniformScaledSphere hp hL hδ₃_0 hδ₃_1 hu_meas
      hu_ind hu_law hT_pe
  have hE2 : 1 - δ₃ ≤ μ.real {ω |
      ‖multiplierProcessMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω) L T‖ ≤
        (7 * (1 + ‖sys.C‖) * σ) * (κ / (1 - ρ)) *
          Real.sqrt (L * (T - L : ℝ) * (p + 1 : ℝ) ^ (L + 1) *
            (Real.log (Real.exp 1 * L / δ₃) + m + n * L + (p + 1 : ℝ) ^ (L + 1)))} :=
    measure_norm_multiplierProcessMatrix_le hL hLT sys hσ hδ₃_0 hδ₃_1 hstab_raw hu_meas
      hw_meas hz_meas hu_law hw_subG hz_subG hw_ind hz_ind hind_wz hind_u_wz
  have hind_uw : IndepFun (fun ω t ↦ u t ω) (fun ω t ↦ w t ω) μ :=
    hind_u_wz.comp measurable_id measurable_fst
  have hE3 : 1 - δ₃ ≤ μ.real {ω |
      ‖truncationBiasMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) L T‖ ≤
        (5 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ ^ 2 * ρ ^ L / (1 - ρ)) *
          Real.sqrt ((T - L : ℕ) * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) *
            (Real.log (Real.exp 1 / δ₃) + n + (p + 1 : ℝ) ^ (L + 1)))} :=
    measure_norm_truncationBiasMatrix_le hp hLT.le sys hσ hδ₃_0 hδ₃_1 hstab_raw hu_meas hw_meas
      hu_law hw_subG hu_ind hw_ind hind_uw
  let E₁ : Set Ω := {ω | (T - L + 1 : ℝ) / 4 ≤
    (covariateGramMatrix (fun s ↦ u s ω) L T).lambdaMin}
  let B₂ : ℝ := (7 * (1 + ‖sys.C‖) * σ) * (κ / (1 - ρ)) *
    Real.sqrt (L * (T - L : ℝ) * (p + 1 : ℝ) ^ (L + 1) *
      (Real.log (Real.exp 1 * L / δ₃) + m + n * L + (p + 1 : ℝ) ^ (L + 1)))
  let E₂ : Set Ω := {ω |
    ‖multiplierProcessMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω) L T‖ ≤ B₂}
  let B₃ : ℝ := (5 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ ^ 2 * ρ ^ L / (1 - ρ)) *
    Real.sqrt ((T - L : ℕ) * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) *
      (Real.log (Real.exp 1 / δ₃) + n + (p + 1 : ℝ) ^ (L + 1)))
  let E₃ : Set Ω := {ω | ‖truncationBiasMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) L T‖ ≤ B₃}
  have hm1 : MeasurableSet E₁ :=
    measurableSet_le_lambdaMin_covariateGramMatrix hp hu_meas ((T - L + 1 : ℝ) / 4)
  have hm2 : MeasurableSet E₂ :=
    measurableSet_le (continuous_norm.measurable.comp
      (measurable_multiplierProcessMatrix_main sys hu_meas hw_meas hz_meas L T)) measurable_const
  have hm3 : MeasurableSet E₃ :=
    measurableSet_le (continuous_norm.measurable.comp
      (measurable_truncationBiasMatrix_main sys hu_meas hw_meas L T)) measurable_const
  have hc1 : μ.real E₁ᶜ ≤ δ₃ := by
    have h := probReal_compl_eq_one_sub (μ := μ) hm1; linarith only [h, hE1]
  have hc2 : μ.real E₂ᶜ ≤ δ₃ := by
    have h := probReal_compl_eq_one_sub (μ := μ) hm2; linarith only [h, hE2]
  have hc3 : μ.real E₃ᶜ ≤ δ₃ := by
    have h := probReal_compl_eq_one_sub (μ := μ) hm3; linarith only [h, hE3]
  have hinter_meas : MeasurableSet (E₁ ∩ (E₂ ∩ E₃)) := hm1.inter (hm2.inter hm3)
  have hprob_inter : 1 - δ ≤ μ.real (E₁ ∩ (E₂ ∩ E₃)) := by
    have hcompl_eq : (E₁ ∩ (E₂ ∩ E₃))ᶜ = E₁ᶜ ∪ (E₂ᶜ ∪ E₃ᶜ) := by
      simp only [Set.compl_inter]
    have hcompl_le : μ.real (E₁ ∩ (E₂ ∩ E₃))ᶜ ≤ δ := by
      rw [hcompl_eq]
      calc μ.real (E₁ᶜ ∪ (E₂ᶜ ∪ E₃ᶜ))
          ≤ μ.real E₁ᶜ + μ.real (E₂ᶜ ∪ E₃ᶜ) := measureReal_union_le _ _
        _ ≤ μ.real E₁ᶜ + (μ.real E₂ᶜ + μ.real E₃ᶜ) :=
            add_le_add le_rfl (measureReal_union_le _ _)
        _ ≤ δ₃ + (δ₃ + δ₃) := add_le_add hc1 (add_le_add hc2 hc3)
        _ = δ := by simp only [δ₃]; ring
    have h := probReal_compl_eq_one_sub (μ := μ) hinter_meas
    linarith only [h, hcompl_le]
  let L₀ : ℝ := Real.log (Real.exp 1 * L / δ) + m + n * L + (p + 1 : ℝ) ^ (L + 1)
  have he_gt2 : (2 : ℝ) < Real.exp 1 := by linarith only [Real.exp_one_gt_d9]
  have hlog_eL : 0 < Real.log (Real.exp 1 * L / δ) := Real.log_pos (by
    rw [one_lt_div hδ0]; nlinarith only [he_gt2, hL1, hδ0, hδ1])
  have hL₀_pos : 0 < L₀ := by dsimp only [L₀]; positivity
  have hlog_e3_nn : 0 ≤ Real.log (Real.exp 1 / δ₃) :=
    (Real.log_pos (by rw [one_lt_div hδ₃_0]; linarith only [he_gt2, hδ₃_1])).le
  have hlog_eL3_nn : 0 ≤ Real.log (Real.exp 1 * L / δ₃) :=
    (Real.log_pos (by rw [one_lt_div hδ₃_0]; nlinarith only [he_gt2, hL1, hδ₃_1])).le
  have hL_TL_nn : 0 ≤ (L : ℝ) * ((T : ℝ) - L) := mul_nonneg (Nat.cast_nonneg L) hTL_nn
  have hlog_eL3 : Real.log (Real.exp 1 * L / δ₃) ≤ 3 * Real.log (Real.exp 1 * L / δ) := by
    have hdiv : Real.exp 1 * L / δ₃ = (Real.exp 1 * L / δ) / ((1 : ℝ) / 3) := by
      simp only [δ₃]; ring
    rw [hdiv]
    exact log_div_third_le ((le_div_iff₀ hδ0).mpr (by nlinarith only [he_gt2, hL1, hδ0, hδ1]))
  have hlog_e3 : Real.log (Real.exp 1 / δ₃) ≤ 3 * Real.log (Real.exp 1 * L / δ) := by
    have hle : Real.exp 1 / δ₃ ≤ Real.exp 1 * L / δ₃ :=
      div_le_div_of_nonneg_right (le_mul_of_one_le_right (Real.exp_pos 1).le hL1) hδ₃_0.le
    exact (Real.log_le_log (by positivity) hle).trans hlog_eL3
  have hp2 : (1 : ℝ) ≤ (p : ℝ) ^ 2 := by nlinarith only [hp1]
  have hS_mul : Real.sqrt (L * (T - L : ℝ) * (p + 1 : ℝ) ^ (L + 1) *
        (Real.log (Real.exp 1 * L / δ₃) + m + n * L + (p + 1 : ℝ) ^ (L + 1))) ≤
      Real.sqrt 3 * Real.sqrt (L * (T - L : ℝ) * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) * L₀) := by
    rw [← Real.sqrt_mul (by norm_num)]
    refine Real.sqrt_le_sqrt ?_
    have hm_nn : 0 ≤ (m : ℝ) + n * L + (p + 1 : ℝ) ^ (L + 1) := by positivity
    have hinner_sum : Real.log (Real.exp 1 * L / δ₃) + m + n * L + (p + 1 : ℝ) ^ (L + 1) ≤
        3 * L₀ := by
      dsimp only [L₀]; linarith only [hlog_eL3, hm_nn]
    have hinner_nn : 0 ≤ Real.log (Real.exp 1 * L / δ₃) + m + n * L + (p + 1 : ℝ) ^ (L + 1) :=
      by linarith only [hlog_eL3_nn, hm_nn]
    have hleft_nn : 0 ≤ (L : ℝ) * ((T : ℝ) - L) * ((p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1)) :=
      mul_nonneg hL_TL_nn (by positivity)
    calc L * (T - L : ℝ) * (p + 1 : ℝ) ^ (L + 1) *
          (Real.log (Real.exp 1 * L / δ₃) + m + n * L + (p + 1 : ℝ) ^ (L + 1))
        ≤ L * (T - L : ℝ) * ((p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1)) * (3 * L₀) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_left (le_mul_of_one_le_left (by positivity) hp2) hL_TL_nn)
            hinner_sum hinner_nn hleft_nn
      _ = 3 * (L * (T - L : ℝ) * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) * L₀) := by ring
  have hS_bias : Real.sqrt ((T - L : ℕ) * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) *
        (Real.log (Real.exp 1 / δ₃) + n + (p + 1 : ℝ) ^ (L + 1))) ≤
      Real.sqrt 3 * Real.sqrt (L * (T - L : ℝ) * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) * L₀) := by
    rw [← Real.sqrt_mul (by norm_num), hT_sub_cast]
    refine Real.sqrt_le_sqrt ?_
    have hnL : (n : ℝ) ≤ n * L := le_mul_of_one_le_right (Nat.cast_nonneg n) hL1
    have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
    have hpow_nn : (0 : ℝ) ≤ (p + 1 : ℝ) ^ (L + 1) := by positivity
    have hinner_sum : Real.log (Real.exp 1 / δ₃) + n + (p + 1 : ℝ) ^ (L + 1) ≤ 3 * L₀ := by
      dsimp only [L₀]; linarith only [hlog_e3, hnL, hm_nn, hpow_nn]
    have hinner_nn : 0 ≤ Real.log (Real.exp 1 / δ₃) + n + (p + 1 : ℝ) ^ (L + 1) := by
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      linarith only [hlog_e3_nn, hn_nn, hpow_nn]
    have hleft_nn : 0 ≤ (L : ℝ) * ((T : ℝ) - L) * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) :=
      mul_nonneg (mul_nonneg hL_TL_nn (sq_nonneg _)) hpow_nn
    calc ((T : ℝ) - L) * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) *
          (Real.log (Real.exp 1 / δ₃) + n + (p + 1 : ℝ) ^ (L + 1))
        ≤ (L * ((T : ℝ) - L)) * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) * (3 * L₀) :=
          mul_le_mul
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hTL_nn hL1) (sq_nonneg _))
              hpow_nn)
            hinner_sum hinner_nn hleft_nn
      _ = 3 * (L * (T - L : ℝ) * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) * L₀) := by ring
  have hc28 : 28 * Real.sqrt 3 ≤ 50 := by
    calc 28 * Real.sqrt 3 = Real.sqrt (28 ^ 2) * Real.sqrt 3 := by rw [Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (28 ^ 2 * 3) := (Real.sqrt_mul (by norm_num) 3).symm
      _ ≤ 50 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hc20 : 20 * Real.sqrt 3 ≤ 50 := by
    calc 20 * Real.sqrt 3 = Real.sqrt (20 ^ 2) * Real.sqrt 3 := by rw [Real.sqrt_sq (by norm_num)]
      _ = Real.sqrt (20 ^ 2 * 3) := (Real.sqrt_mul (by norm_num) 3).symm
      _ ≤ 50 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hsqrt_div : Real.sqrt (L * (T - L : ℝ) * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) * L₀) /
        ((T : ℝ) - L) =
      Real.sqrt (L * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) * L₀ / ((T : ℝ) - L)) := by
    calc Real.sqrt (L * (T - L : ℝ) * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) * L₀) / ((T : ℝ) - L)
        = Real.sqrt (L * (T - L : ℝ) * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) * L₀) /
            Real.sqrt (((T : ℝ) - L) ^ 2) := by rw [Real.sqrt_sq hTL_nn]
      _ = Real.sqrt (L * (T - L : ℝ) * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) * L₀ /
            ((T : ℝ) - L) ^ 2) :=
          (Real.sqrt_div (mul_nonneg (mul_nonneg (mul_nonneg hL_TL_nn (sq_nonneg _))
            (by positivity)) hL₀_pos.le) _).symm
      _ = Real.sqrt (L * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) * L₀ / ((T : ℝ) - L)) := by
          congr 1; field_simp [hTLp.ne']
  refine hprob_inter.trans (measureReal_mono ?_ (measure_ne_top μ _))
  rintro ω ⟨hω1, hω2, hω3⟩
  change (T - L + 1 : ℝ) / 4 ≤ (covariateGramMatrix (fun s ↦ u s ω) L T).lambdaMin at hω1
  change ‖multiplierProcessMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω) L T‖ ≤
    B₂ at hω2
  change ‖truncationBiasMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) L T‖ ≤ B₃ at hω3
  have hTL_pos : 0 < (T - L + 1 : ℝ) / 4 := by linarith only [hT_sub_pos]
  obtain ⟨hpos, hpinv⟩ :=
    posDef_and_norm_inv_le_of_lambdaMin_ge_of_pos hp (fun s ↦ u s ω) hTL_pos hω1
  have hpinv_le : ‖(covariateGramMatrix (fun s ↦ u s ω) L T).covariancePseudoInverse‖ ≤
      4 / ((T : ℝ) - L) := by
    refine hpinv.trans ?_
    have hdiv : ((T - L + 1 : ℝ) / 4)⁻¹ = 4 / (T - L + 1 : ℝ) := inv_div _ 4
    rw [hdiv]
    exact div_le_div_of_nonneg_left (by norm_num) hTLp (by linarith)
  have herr := sys.norm_leastSquaresEstimator_sub_le (fun s ↦ u s ω) (fun s ↦ w s ω)
    (fun s ↦ z s ω) hpos
  let S₀ : ℝ := Real.sqrt (L * (T - L : ℝ) * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) * L₀)
  have hB₂_le : B₂ ≤ (7 * Real.sqrt 3 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) *
      (κ / (1 - ρ)) * S₀ := by
    dsimp only [B₂, S₀]
    calc (7 * (1 + ‖sys.C‖) * σ) * (κ / (1 - ρ)) * _
        ≤ (7 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ / (1 - ρ)) *
            (Real.sqrt 3 * Real.sqrt _) := by
          gcongr
          linarith only [norm_nonneg sys.B]
      _ = (7 * Real.sqrt 3 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ / (1 - ρ)) * _ := by ring
  have hB₃_le : B₃ ≤ (5 * Real.sqrt 3 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) *
      (κ ^ 2 * ρ ^ L / (1 - ρ)) * S₀ := by
    dsimp only [B₃, S₀]
    calc (5 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ ^ 2 * ρ ^ L / (1 - ρ)) * _
        ≤ (5 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ ^ 2 * ρ ^ L / (1 - ρ)) *
            (Real.sqrt 3 * Real.sqrt _) := by gcongr
      _ = (5 * Real.sqrt 3 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) *
            (κ ^ 2 * ρ ^ L / (1 - ρ)) * _ := by ring
  have hsum_le : 4 / ((T : ℝ) - L) * (B₂ + B₃) ≤
      (50 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ ^ 2 * ρ ^ L + κ) / (1 - ρ) *
        (S₀ / ((T : ℝ) - L)) := by
    have hS₀_nn : 0 ≤ S₀ / ((T : ℝ) - L) :=
      div_nonneg (Real.sqrt_nonneg _) (by linarith only [hT_sub_pos])
    have hK₁ : (28 * Real.sqrt 3 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ / (1 - ρ)) *
          (S₀ / ((T : ℝ) - L)) ≤
        (50 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ / (1 - ρ)) * (S₀ / ((T : ℝ) - L)) := by
      gcongr
    have hK₂ : (20 * Real.sqrt 3 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) *
          (κ ^ 2 * ρ ^ L / (1 - ρ)) * (S₀ / ((T : ℝ) - L)) ≤
        (50 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ ^ 2 * ρ ^ L / (1 - ρ)) *
          (S₀ / ((T : ℝ) - L)) := by
      gcongr
    calc 4 / ((T : ℝ) - L) * (B₂ + B₃)
        ≤ 4 / ((T : ℝ) - L) *
            ((7 * Real.sqrt 3 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ / (1 - ρ)) * S₀ +
             (5 * Real.sqrt 3 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) *
               (κ ^ 2 * ρ ^ L / (1 - ρ)) * S₀) := by
          gcongr
      _ = (28 * Real.sqrt 3 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ / (1 - ρ)) *
              (S₀ / ((T : ℝ) - L)) +
            (20 * Real.sqrt 3 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) *
              (κ ^ 2 * ρ ^ L / (1 - ρ)) * (S₀ / ((T : ℝ) - L)) := by ring
      _ ≤ (50 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ / (1 - ρ)) * (S₀ / ((T : ℝ) - L)) +
            (50 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ ^ 2 * ρ ^ L / (1 - ρ)) *
              (S₀ / ((T : ℝ) - L)) := add_le_add hK₁ hK₂
      _ = (50 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ ^ 2 * ρ ^ L + κ) / (1 - ρ) *
            (S₀ / ((T : ℝ) - L)) := by ring
  calc ‖leastSquaresEstimator
          (sys.outputTrajectory (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω))
          (fun s ↦ u s ω) L T - sys.markovMatrix L‖
      ≤ ‖(covariateGramMatrix (fun s ↦ u s ω) L T).covariancePseudoInverse‖ *
          (‖multiplierProcessMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω) L T‖ +
            ‖truncationBiasMatrix sys (fun s ↦ u s ω) (fun s ↦ w s ω) L T‖) := herr
    _ ≤ 4 / ((T : ℝ) - L) * (B₂ + B₃) :=
        mul_le_mul hpinv_le (add_le_add hω2 hω3) (by positivity)
          (div_nonneg (by norm_num) (by linarith only [hT_sub_pos]))
    _ ≤ (50 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ ^ 2 * ρ ^ L + κ) / (1 - ρ) *
          (S₀ / ((T : ℝ) - L)) := hsum_le
    _ = (50 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ)) * (κ ^ 2 * ρ ^ L + κ) / (1 - ρ) *
          Real.sqrt (L * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) *
            (Real.log (Real.exp 1 * L / δ) + m + n * L + (p + 1 : ℝ) ^ (L + 1)) /
              ((T : ℝ) - L)) := by rw [hsqrt_div]

/-- Existential constant formulation of `measure_norm_leastSquaresEstimator_sub_le`
(Theorem 1, `thm:main`, `main.tex:1451-1457`): for a fixed system `sys` and noise proxy `σ > 0`,
there exists a positive constant `C` (depending only on `σ`, `‖sys.B‖`, `‖sys.C‖`, and uniform
over `L, T, δ, κ, ρ, Ω, μ, u, w, z`) satisfying the finite-sample estimation error bound. -/
theorem exists_poly_const_measure_norm_leastSquaresEstimator_sub_le
    {n p m : ℕ} (hp : 1 ≤ p) (sys : BilinearDynamics n p m) {σ : ℝ} (hσ : 0 < σ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
      {L T : ℕ}, 1 ≤ L → ∀ {κ ρ δ : ℝ}, 0 < δ → δ < 1 →
      sys.IsSphereUniformlyStable κ ρ →
      ∀ {u : ℕ → Ω → EuclideanSpace ℝ (Fin p)}
        {w : ℕ → Ω → EuclideanSpace ℝ (Fin n)}
        {z : ℕ → Ω → EuclideanSpace ℝ (Fin m)},
        (∀ t, Measurable (u t)) →
        (∀ t, Measurable (w t)) →
        (∀ t, Measurable (z t)) →
        (∀ t, HasLaw (u t) (uniformScaledSphereMeasure p) μ) →
        iIndepFun u μ →
        (∀ t, IsSubgaussianVec (w t) ⟨σ ^ 2, sq_nonneg σ⟩ μ) →
        (∀ t, IsSubgaussianVec (z t) ⟨σ ^ 2, sq_nonneg σ⟩ μ) →
        iIndepFun w μ →
        iIndepFun z μ →
        IndepFun (fun ω t ↦ w t ω) (fun ω t ↦ z t ω) μ →
        IndepFun (fun ω t ↦ u t ω) (fun ω ↦ (fun t ↦ w t ω, fun t ↦ z t ω)) μ →
        48 * (L : ℝ) * (L + 1 : ℝ) * ((3 * (p : ℝ)) / (p + 2)) ^ (L + 1) *
            (Real.log ((L + 1 : ℝ) / δ) +
              (p + 1 : ℝ) ^ (L + 1) * Real.log ((p + 1 : ℝ) ^ (L + 1) / δ)) ≤
          (T : ℝ) - L →
        1 - δ ≤ μ.real {ω |
        ‖leastSquaresEstimator
              (sys.outputTrajectory (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω))
              (fun s ↦ u s ω) L T -
            sys.markovMatrix L‖ ≤
          C * (κ ^ 2 * ρ ^ L + κ) / (1 - ρ) *
            Real.sqrt (L * (p : ℝ) ^ 2 * (p + 1 : ℝ) ^ (L + 1) *
              (Real.log (Real.exp 1 * L / δ) + m + n * L + (p + 1 : ℝ) ^ (L + 1)) /
                ((T : ℝ) - L))} := by
  refine ⟨50 * (1 + ‖sys.C‖) * (‖sys.B‖ + σ), by positivity, ?_⟩
  intro Ω _ μ _ L T hL κ ρ δ hδ0 hδ1 hstab u w z hu_meas hw_meas hz_meas hu_law hu_ind hw_subG
    hz_subG hw_ind hz_ind hind_wz hind_u_wz hT
  exact measure_norm_leastSquaresEstimator_sub_le hp hL sys hσ hδ0 hδ1 hstab hu_meas hw_meas
    hz_meas hu_law hu_ind hw_subG hz_subG hw_ind hz_ind hind_wz hind_u_wz hT

/-! ### 2. Joint Non-Vacuity Witness on a Non-Commuting `Fin 2` System -/

/-- Joint non-vacuity witness for `measure_norm_leastSquaresEstimator_sub_le`: constructs an
infinite-product probability space `(ℕ ⊕ ℕ ⊕ ℕ) → ℝ²` carrying independent uniform spherical
inputs on `√2 · 𝒮¹` and independent `𝒩(0, I₂)` noise processes `(w_t), (z_t)` driving a
non-commuting, uniformly stable `2`-dimensional bilinear system with horizon `L = 1`, `T = 40000`,
and confidence `δ = 1 / 2`, simultaneously satisfying every hypothesis and yielding the
Theorem 1 (`thm:main`) concentration bound. -/
theorem exists_joint_nonvacuous_mainTheorem_witness :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (μ : Measure Ω) (_ : IsProbabilityMeasure μ)
      (sys : BilinearDynamics 2 2 2)
      (u w z : ℕ → Ω → EuclideanSpace ℝ (Fin 2)),
      sys.A₀ ≠ 0 ∧ sys.A 0 ≠ 0 ∧ sys.A 1 ≠ 0 ∧ sys.B ≠ 0 ∧ sys.C ≠ 0 ∧ sys.D ≠ 0 ∧
      sys.A 0 * sys.A 1 ≠ sys.A 1 * sys.A 0 ∧
      sys.IsSphereUniformlyStable 1 (4 / 5) ∧
      (∀ t, Measurable (u t)) ∧ (∀ t, Measurable (w t)) ∧ (∀ t, Measurable (z t)) ∧
      (∀ t, HasLaw (u t) (uniformScaledSphereMeasure 2) μ) ∧
      iIndepFun u μ ∧
      (∀ t, IsSubgaussianVec (w t) 1 μ) ∧
      (∀ t, IsSubgaussianVec (z t) 1 μ) ∧
      iIndepFun w μ ∧ iIndepFun z μ ∧
      IndepFun (fun ω t ↦ w t ω) (fun ω t ↦ z t ω) μ ∧
      IndepFun (fun ω t ↦ u t ω) (fun ω ↦ (fun t ↦ w t ω, fun t ↦ z t ω)) μ ∧
      48 * (1 : ℝ) * (1 + 1 : ℝ) * ((3 * (2 : ℝ)) / (2 + 2)) ^ (1 + 1) *
          (Real.log ((1 + 1 : ℝ) / (1 / 2 : ℝ)) +
            (2 + 1 : ℝ) ^ (1 + 1) * Real.log ((2 + 1 : ℝ) ^ (1 + 1) / (1 / 2 : ℝ))) ≤
        ((40000 : ℕ) : ℝ) - (1 : ℕ) ∧
      (1 - (1 / 2 : ℝ)) ≤ μ.real {ω |
        ‖leastSquaresEstimator
              (sys.outputTrajectory (fun s ↦ u s ω) (fun s ↦ w s ω) (fun s ↦ z s ω))
              (fun s ↦ u s ω) 1 40000 -
            sys.markovMatrix 1‖ ≤
          (50 * (1 + ‖sys.C‖) * (‖sys.B‖ + 1)) *
              ((1 : ℝ) ^ 2 * (4 / 5 : ℝ) ^ (1 : ℕ) + 1) / (1 - (4 / 5 : ℝ)) *
            Real.sqrt ((1 : ℕ) * (2 : ℝ) ^ 2 * (2 + 1 : ℝ) ^ (1 + 1) *
              (Real.log (Real.exp 1 * (1 : ℕ) / (1 / 2 : ℝ)) + (2 : ℕ) +
                (2 : ℕ) * (1 : ℕ) + (2 + 1 : ℝ) ^ (1 + 1)) /
                (((40000 : ℕ) : ℝ) - (1 : ℕ)))} := by
  obtain ⟨sys, hA0, hA_0, hA_1, hB, hC, hD, hnoncomm, hstab⟩ :=
    exists_nontrivial_sphereUniformlyStable_bilinearDynamics
  let P : ℕ ⊕ ℕ ⊕ ℕ → Measure (EuclideanSpace ℝ (Fin 2)) :=
    Sum.elim (fun _ ↦ uniformScaledSphereMeasure 2)
      (Sum.elim (fun _ ↦ stdGaussian (EuclideanSpace ℝ (Fin 2)))
        (fun _ ↦ stdGaussian (EuclideanSpace ℝ (Fin 2))))
  have hP : ∀ i, IsProbabilityMeasure (P i) := fun i ↦ by
    rcases i with _ | (_ | _)
    exacts [isProbabilityMeasure_uniformScaledSphereMeasure (by omega),
      ProbabilityTheory.isProbabilityMeasure_stdGaussian,
      ProbabilityTheory.isProbabilityMeasure_stdGaussian]
  let Ω := (ℕ ⊕ ℕ ⊕ ℕ) → EuclideanSpace ℝ (Fin 2)
  let μ : Measure Ω := Measure.infinitePi P
  let u : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ ω (Sum.inl t)
  let w : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ ω (Sum.inr (Sum.inl t))
  let z : ℕ → Ω → EuclideanSpace ℝ (Fin 2) := fun t ω ↦ ω (Sum.inr (Sum.inr t))
  have hu_meas : ∀ t, Measurable (u t) := fun _ ↦ measurable_pi_apply _
  have hw_meas : ∀ t, Measurable (w t) := fun _ ↦ measurable_pi_apply _
  have hz_meas : ∀ t, Measurable (z t) := fun _ ↦ measurable_pi_apply _
  have hu_law : ∀ t, HasLaw (u t) (uniformScaledSphereMeasure 2) μ := fun t ↦
    ⟨(hu_meas t).aemeasurable, Measure.infinitePi_map_eval P (Sum.inl t)⟩
  have hw_law : ∀ t, HasLaw (w t) (stdGaussian (EuclideanSpace ℝ (Fin 2))) μ := fun t ↦
    ⟨(hw_meas t).aemeasurable, Measure.infinitePi_map_eval P (Sum.inr (Sum.inl t))⟩
  have hz_law : ∀ t, HasLaw (z t) (stdGaussian (EuclideanSpace ℝ (Fin 2))) μ := fun t ↦
    ⟨(hz_meas t).aemeasurable, Measure.infinitePi_map_eval P (Sum.inr (Sum.inr t))⟩
  have hall_ind : iIndepFun (fun i (ω : Ω) ↦ ω i) μ :=
    TauCeti.Probability.iIndepFun_eval_infinitePi P
  have helim_ind : iIndepFun (Sum.elim u (Sum.elim w z)) μ :=
    hall_ind.congr (by rintro (t | (t | t)) <;> exact Filter.Eventually.of_forall fun _ ↦ rfl)
  have hwz_ind : iIndepFun (Sum.elim w z) μ :=
    (hall_ind.precomp Sum.inr_injective).congr
      (by rintro (t | t) <;> exact Filter.Eventually.of_forall fun _ ↦ rfl)
  have hind_wz := hwz_ind.indepFun_fun_sumElim hw_meas hz_meas
  have hind_u_wz : IndepFun (fun ω t ↦ u t ω) (fun ω ↦ (fun t ↦ w t ω, fun t ↦ z t ω)) μ :=
    (helim_ind.indepFun_fun_sumElim hu_meas (Sum.rec hw_meas hz_meas)).comp measurable_id
      (Measurable.prodMk (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (Sum.inl t))
        (measurable_pi_iff.mpr fun t ↦ measurable_pi_apply (Sum.inr t)))
  have hu_ind : iIndepFun u μ := hall_ind.precomp Sum.inl_injective
  have hw_ind : iIndepFun w μ := hall_ind.precomp (Sum.inr_injective.comp Sum.inl_injective)
  have hz_ind : iIndepFun z μ := hall_ind.precomp (Sum.inr_injective.comp Sum.inr_injective)
  have hw_subG : ∀ t, IsSubgaussianVec (w t) 1 μ :=
    fun t ↦ isSubgaussianVec_of_hasLaw_stdGaussian_main (hw_law t)
  have hz_subG : ∀ t, IsSubgaussianVec (z t) 1 μ :=
    fun t ↦ isSubgaussianVec_of_hasLaw_stdGaussian_main (hz_law t)
  have hT : 48 * (1 : ℝ) * (1 + 1 : ℝ) * ((3 * (2 : ℝ)) / (2 + 2)) ^ (1 + 1) *
      (Real.log ((1 + 1 : ℝ) / (1 / 2 : ℝ)) +
        (2 + 1 : ℝ) ^ (1 + 1) * Real.log ((2 + 1 : ℝ) ^ (1 + 1) / (1 / 2 : ℝ))) ≤
      ((40000 : ℕ) : ℝ) - (1 : ℕ) := by
    have hlog1 : Real.log ((1 + 1 : ℝ) / (1 / 2 : ℝ)) ≤ 3 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hlog2 : Real.log ((2 + 1 : ℝ) ^ (1 + 1) / (1 / 2 : ℝ)) ≤ 17 :=
      (Real.log_le_sub_one_of_pos (by norm_num)).trans (by norm_num)
    have hpos : 0 ≤ 48 * (1 : ℝ) * (1 + 1 : ℝ) * ((3 * (2 : ℝ)) / (2 + 2)) ^ (1 + 1) := by
      norm_num
    nlinarith [mul_le_mul_of_nonneg_left (by nlinarith : Real.log ((1 + 1 : ℝ) / (1 / 2 : ℝ)) +
      (2 + 1 : ℝ) ^ (1 + 1) * Real.log ((2 + 1 : ℝ) ^ (1 + 1) / (1 / 2 : ℝ)) ≤ 156) hpos]
  have h1 : (1 : ℝ≥0) = ⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ := Subtype.ext (by norm_num)
  have hmain := measure_norm_leastSquaresEstimator_sub_le (n := 2) (p := 2) (m := 2)
    (L := 1) (T := 40000) (by omega) le_rfl sys (κ := 1) (ρ := 4 / 5) (σ := 1) (δ := 1 / 2)
    one_pos (by norm_num) (by norm_num) hstab hu_meas hw_meas hz_meas hu_law hu_ind
    (fun t ↦ h1 ▸ hw_subG t) (fun t ↦ h1 ▸ hz_subG t) hw_ind hz_ind hind_wz hind_u_wz
    (by simpa using hT)
  refine ⟨Ω, inferInstance, μ, inferInstance, sys, u, w, z, hA0, hA_0, hA_1, hB, hC, hD,
    hnoncomm, hstab, hu_meas, hw_meas, hz_meas, hu_law, hu_ind, hw_subG, hz_subG, hw_ind, hz_ind,
    hind_wz, hind_u_wz, hT, ?_⟩
  simpa using hmain

end Papers.arxiv_2501_07652
