module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saptarshi Saha, Dhruv Vansraj Rathore,
   Utpal Garain, "Cyclic Counterfactuals under Shift-Scale Interventions", arXiv:2510.25005
   (v2), https://arxiv.org/abs/2510.25005v2. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_25005.Concentration
public import PaperLib.Analysis.Matrix.ContinuumStrain

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Concrete Two-Variable Linear Cyclic SCM Example

This module formalizes Section 4 ("Example") of Saha, Rathore, and Garain, "Cyclic
Counterfactuals under Shift-Scale Interventions" (`arXiv:2510.25005v2`,
`neurips_2025.tex:1001-1155`): the two-variable linear cyclic SCM between consumption ($C$) and
income ($I$) with isotropic Gaussian exogenous noise
$\mathcal{N}(\mathbf{0}, 0.04\,\mathbf{I}_2)$, its global $\ell^2$-contraction and simplicity,
exact factual moments and correlation, the shift-scale intervention $\mathrm{ss}(I, 0.8, 1.0)$
with its exact interventional moments and correlation, the twin-SCM counterfactual response
mapping, and a joint non-vacuity witness tying the Section 4 model to all paper theorems. All
results are proved under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2510_25005.exampleA`, `exampleB`, `exampleExMeasure`,
  `exampleExMeasure_eq_pi`, `exampleSCM`, `exampleSCM_isProductExogenous`: model definition and
  product Gaussian exogenous measure.
- `Papers.arxiv_2510_25005.norm_toEuclideanCLM_exampleA_le`, `sqrt_41_div_100_lt_one`,
  `sqrt_41_div_100_bounds`, `exampleSCM_contractive`, `exampleSCM_isSimple`, `exampleInv`,
  `exampleSolMap`, `exampleSCM_isSolution_solMap`, `exampleFactualLaw_eq`, `exampleFactualMean`,
  `exampleFactualCov`, `exampleFactualCorr`: factual contractivity, simplicity, explicit solution
  map, and exact factual Gaussian moments.
- `Papers.arxiv_2510_25005.exampleIntSCM`, `exampleA'`, `exampleB'`,
  `norm_toEuclideanCLM_exampleA'_le`, `sqrt_881_div_50_lt_one`, `sqrt_881_div_50_bounds`,
  `exampleIntSCM_isSimple`, `exampleIntInv`, `exampleIntSolMap`, `exampleIntSCM_isSolution`,
  `exampleIntLaw_eq`, `exampleIntMean`, `exampleIntCov`, `exampleIntCorr`: shift-scale
  intervention $\mathrm{ss}(I, 0.8, 1.0)$ and exact interventional Gaussian moments.
- `Papers.arxiv_2510_25005.exampleTwinSCM`, `exampleTwinSCM_isSimple`, `exampleCFMap`,
  `example_noise_recovery`, `exampleIntSolMap_eq_cfMap`, `exampleTwinSolMap`,
  `exampleTwinSolMap_iff`, `exampleTwinSCM_isSolution`,
  `exampleCounterfactualLaw_pushforward`: twin SCM simplicity, exact noise recovery, affine
  counterfactual response mapping, and recovery of the interventional distribution.
- `Papers.arxiv_2510_25005.exists_joint_paper_witness`: joint non-vacuity witness showing
  simultaneous satisfaction of `IsProductExogenous`, `ℓ²`-contraction, `1`-Lipschitz noise
  dependence, `N(0, 0.04 * I_2)` noise (`σ = 1/5`), `IsSimple`, twin-SCM solution existence, and
  the Proposition 2 sub-Gaussian counterfactual tail bound.
-/

public section

namespace Papers.arxiv_2510_25005

open MeasureTheory ProbabilityTheory Set
open scoped Matrix NNReal ENNReal

private lemma ofLp_toEuclideanCLM {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (v : EuclideanSpace ℝ n) :
    (Matrix.toEuclideanCLM (𝕜 := ℝ) M v).ofLp = M *ᵥ v.ofLp := by
  change ((Matrix.toEuclideanCLM (𝕜 := ℝ) M :
    EuclideanSpace ℝ n →ₗ[ℝ] EuclideanSpace ℝ n) v).ofLp = M *ᵥ v.ofLp
  rw [Matrix.coe_toEuclideanCLM_eq_toEuclideanLin]
  exact Matrix.ofLp_toLpLin (p := 2) (q := 2) M v

private lemma aesm_fin2_apply (μ : Measure (Fin 2 → ℝ)) (i : Fin 2) :
    AEStronglyMeasurable (fun x : Fin 2 → ℝ ↦ x i) μ :=
  (by fun_prop : Measurable (fun x : Fin 2 → ℝ ↦ x i)).aestronglyMeasurable

/-! ### 1. Model Definition and Exogenous Product Measure -/

section ModelDefinition

/-- Structural interaction matrix `A = !![0, 0.50; 0.40, 0]` for the `(C, I)` example. -/
noncomputable def exampleA : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 2 / 5, 0]

theorem exampleA_def : exampleA = !![0, 1 / 2; 2 / 5, 0] := by rfl

@[simp]
theorem exampleA_apply (i j : Fin 2) :
    exampleA i j = !![0, 1 / 2; 2 / 5, 0] i j := by rfl

/-- Structural intercept vector `b = ![1, 0.5]` for the `(C, I)` example. -/
noncomputable def exampleB : Fin 2 → ℝ := ![1, 1 / 2]

theorem exampleB_def : exampleB = ![1, 1 / 2] := by rfl

@[simp]
theorem exampleB_apply (i : Fin 2) : exampleB i = ![1, 1 / 2] i := by rfl

/-- Exogenous noise law `N(0, 0.04 * I_2)` pushed forward to `Fin 2 → ℝ`. -/
noncomputable def exampleExMeasure : Measure (Fin 2 → ℝ) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 25 : ℝ) • 1)).map WithLp.ofLp

theorem exampleExMeasure_def :
    exampleExMeasure =
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 25 : ℝ) • 1)).map
        WithLp.ofLp := by
  rfl

/-- `exampleExMeasure` is a probability measure. -/
theorem isProbabilityMeasure_exampleExMeasure : IsProbabilityMeasure exampleExMeasure := by
  rw [exampleExMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.aemeasurable).2 inferInstance

/-- Product representation `exampleExMeasure = ∏_{i ∈ Fin 2} N(0, 1/25)` showing independent
Gaussian noise coordinates. -/
theorem exampleExMeasure_eq_pi :
    exampleExMeasure = Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 (1 / 25 : ℝ≥0)) := by
  rw [exampleExMeasure_def]
  have hcov : ((1 / 25 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = (1 / 5 : ℝ) ^ 2 • 1 := by
    ext i j
    simp only [Matrix.smul_apply, smul_eq_mul]
    norm_num
  have hscale :
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 25 : ℝ) • 1) =
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).map
          (fun z : EuclideanSpace ℝ (Fin 2) ↦ (1 / 5 : ℝ) • z) := by
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one (0 : EuclideanSpace ℝ (Fin 2))
      (1 / 5 : ℝ)
    rw [hcov]
    simpa using h.symm
  have hpi :
      (Measure.pi fun _ : Fin 2 ↦ gaussianReal 0 1).map (fun x i ↦ (1 / 5 : ℝ) * x i) =
        Measure.pi (fun _ : Fin 2 ↦ gaussianReal 0 (1 / 25 : ℝ≥0)) := by
    rw [Measure.pi_map_pi (f := fun (_ : Fin 2) (x : ℝ) ↦ (1 / 5 : ℝ) * x)
      (fun _ ↦ by fun_prop)]
    refine congrArg Measure.pi (funext fun _ ↦ ?_)
    have hg : (gaussianReal 0 1).map (fun x : ℝ ↦ (1 / 5 : ℝ) * x) =
        gaussianReal 0 (1 / 25 : ℝ≥0) := by
      have h := TauCeti.Probability.gaussianReal_map_const_add_const_mul 0 1 0 (1 / 5 : ℝ)
      simp only [zero_add, mul_zero, mul_one] at h
      rw [h]
      congr 1
      ext; norm_num
    rw [hg]
  have hzero :
      (fun i : Fin 2 ↦ gaussianReal ((0 : EuclideanSpace ℝ (Fin 2)) i) 1) =
        (fun _ : Fin 2 ↦ gaussianReal 0 1) := by
    funext i; simp
  rw [hscale, TauCeti.Probability.multivariateGaussian_one_eq_map_pi, hzero,
    Measure.map_map (by fun_prop) (by fun_prop),
    Measure.map_map (by fun_prop) (by fun_prop)]
  rw [← hpi]
  congr 1

private theorem measurable_exampleMech :
    Measurable (Function.uncurry fun x e : Fin 2 → ℝ ↦ exampleA *ᵥ x + exampleB + e) := by
  rw [measurable_pi_iff]
  intro i
  dsimp only [Function.uncurry]
  simp only [Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  fun_prop

/-- The `(C, I)` linear cyclic SCM of Section 4 (`eq:toy-scm`). -/
noncomputable def exampleSCM : CyclicSCM (Fin 2) (Fin 2) (fun _ ↦ ℝ) (fun _ ↦ ℝ) where
  mech x e := exampleA *ᵥ x + exampleB + e
  measurable_mech := measurable_exampleMech
  exMeasure := exampleExMeasure
  isProbabilityMeasure_exMeasure := isProbabilityMeasure_exampleExMeasure

@[simp]
theorem exampleSCM_mech (x e : Fin 2 → ℝ) :
    exampleSCM.mech x e = exampleA *ᵥ x + exampleB + e := by
  rfl

@[simp]
theorem exampleSCM_exMeasure : exampleSCM.exMeasure = exampleExMeasure := by rfl

/-- `exampleSCM` has product exogenous noise. -/
theorem exampleSCM_isProductExogenous : exampleSCM.IsProductExogenous := by
  rw [CyclicSCM.isProductExogenous_iff, exampleSCM_exMeasure]
  exact ⟨fun _ ↦ gaussianReal 0 (1 / 25 : ℝ≥0), inferInstance, exampleExMeasure_eq_pi⟩

end ModelDefinition

/-! ### 2. Factual Contraction, Simplicity, Solution, and Moments -/

section FactualAnalysis

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_exampleA : ‖exampleA‖ = √(41 / 100) := by
  have hsq : ‖exampleA‖ ^ 2 = 41 / 100 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_two, exampleA_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  rw [← Real.sqrt_sq (norm_nonneg _), hsq]

/-- Spectral norm bound `‖A‖₂ ≤ ‖A‖_F = √(41 / 100)`. -/
theorem norm_toEuclideanCLM_exampleA_le :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) exampleA‖ ≤ √(41 / 100) := by
  open scoped Matrix.Norms.Frobenius in
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) exampleA‖
      ≤ ‖exampleA‖ := Matrix.l2_opNorm_toEuclideanCLM_le_frobenius_norm exampleA
    _ = √(41 / 100) := frobenius_norm_exampleA

/-- `√(41 / 100) < 1`. -/
theorem sqrt_41_div_100_lt_one : √(41 / 100) < 1 :=
  Real.sqrt_lt' one_pos |>.mpr (by norm_num)

/-- Decimal enclosure `0.6403 < √(41 / 100) < 0.6404`. -/
theorem sqrt_41_div_100_bounds :
    (6403 / 10000 : ℝ) < √(41 / 100) ∧ √(41 / 100) < 6404 / 10000 := by
  constructor
  · exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)

/-- Global `ℓ²`-contraction of `exampleSCM` with contraction factor `κ = √(41 / 100)`. -/
theorem exampleSCM_contractive :
    ∀ e (x y : PiLp 2 (fun _ : Fin 2 ↦ ℝ)),
      ‖WithLp.toLp 2 (exampleSCM.mech x.ofLp e) -
          WithLp.toLp 2 (exampleSCM.mech y.ofLp e)‖ ≤
        √(41 / 100) * ‖x - y‖ := by
  intro e x y
  have hdiff :
      WithLp.toLp 2 (exampleSCM.mech x.ofLp e) - WithLp.toLp 2 (exampleSCM.mech y.ofLp e) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) exampleA (x - y) := by
    rw [← WithLp.toLp_sub]
    apply WithLp.ofLp_injective 2
    rw [ofLp_toEuclideanCLM]
    ext i
    change (exampleSCM.mech x.ofLp e - exampleSCM.mech y.ofLp e) i =
      (exampleA *ᵥ (x.ofLp - y.ofLp)) i
    rw [Matrix.mulVec_sub]
    simp only [Pi.sub_apply, exampleSCM_mech, Pi.add_apply]
    ring
  rw [hdiff]
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) exampleA).le_opNorm (x - y)).trans
    (mul_le_mul_of_nonneg_right norm_toEuclideanCLM_exampleA_le (norm_nonneg _))

/-- `exampleSCM` is simple by Theorem 1 (`contraction_isSimple`). -/
theorem exampleSCM_isSimple : exampleSCM.IsSimple :=
  contraction_isSimple exampleSCM_isProductExogenous (p := 2)
    (κ := ⟨√(41 / 100), Real.sqrt_nonneg _⟩)
    (by exact_mod_cast sqrt_41_div_100_lt_one) exampleSCM_contractive

/-- Explicit inverse matrix `(I - A)⁻¹ = !![5 / 4, 5 / 8; 1 / 2, 5 / 4]`. -/
noncomputable def exampleInv : Matrix (Fin 2) (Fin 2) ℝ := !![5 / 4, 5 / 8; 1 / 2, 5 / 4]

theorem exampleInv_def : exampleInv = !![5 / 4, 5 / 8; 1 / 2, 5 / 4] := by rfl

@[simp]
theorem exampleInv_apply (i j : Fin 2) :
    exampleInv i j = !![5 / 4, 5 / 8; 1 / 2, 5 / 4] i j := by rfl

/-- Right-inverse identity `(I - A) * (I - A)⁻¹ = I`. -/
theorem one_sub_exampleA_mul_exampleInv : (1 - exampleA) * exampleInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, exampleA_apply, exampleInv_apply] <;> norm_num

/-- Left-inverse identity `(I - A)⁻¹ * (I - A) = I`. -/
theorem exampleInv_mul_one_sub_exampleA : exampleInv * (1 - exampleA) = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, exampleA_apply, exampleInv_apply] <;> norm_num

/-- Explicit global solution map `Φ(e) = (I - A)⁻¹ (b + e)` for `exampleSCM`. -/
noncomputable def exampleSolMap (e : Fin 2 → ℝ) : Fin 2 → ℝ :=
  exampleInv *ᵥ (exampleB + e)

theorem exampleSolMap_def :
    exampleSolMap = fun e ↦ exampleInv *ᵥ (exampleB + e) := by
  rfl

@[simp]
theorem exampleSolMap_apply (e : Fin 2 → ℝ) :
    exampleSolMap e = exampleInv *ᵥ (exampleB + e) := by
  rfl

@[fun_prop]
private theorem measurable_exampleSolMap : Measurable exampleSolMap := by
  rw [measurable_pi_iff]
  intro i
  simp only [exampleSolMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply]
  fun_prop

/-- Pointwise fixed-point characterization of `exampleSolMap`. -/
theorem exampleSolMap_iff (e x : Fin 2 → ℝ) :
    x = exampleSolMap e ↔ x = exampleSCM.mech x e := by
  constructor <;> intro hx
  · have hmul : (1 - exampleA) *ᵥ x = exampleB + e := by
      rw [hx, exampleSolMap_apply, Matrix.mulVec_mulVec, one_sub_exampleA_mul_exampleInv,
        Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hmul
    rw [exampleSCM_mech, add_assoc]
    exact eq_add_of_sub_eq' hmul
  · have hmul : (1 - exampleA) *ᵥ x = exampleB + e := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      exact sub_eq_of_eq_add' (by simpa [exampleSCM_mech, add_assoc] using hx)
    calc x = (exampleInv * (1 - exampleA)) *ᵥ x := by
          rw [exampleInv_mul_one_sub_exampleA, Matrix.one_mulVec]
      _ = exampleInv *ᵥ ((1 - exampleA) *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = exampleSolMap e := by rw [hmul, exampleSolMap_apply]

/-- `(exampleSolMap, id)` is a solution of `exampleSCM` over `exampleExMeasure`. -/
theorem exampleSCM_isSolution_solMap :
    exampleSCM.IsSolution exampleExMeasure exampleSolMap id := by
  rw [CyclicSCM.isSolution_iff, exampleSCM_exMeasure]
  exact ⟨measurable_exampleSolMap, ⟨aemeasurable_id, Measure.map_id⟩,
    Filter.Eventually.of_forall fun e ↦ (exampleSolMap_iff e (exampleSolMap e)).mp rfl⟩

/-- `exampleSolMap` coincides everywhere with `contractionSolutionMap exampleSCM`. -/
theorem exampleSolMap_eq_contractionSolutionMap :
    exampleSolMap =
      contractionSolutionMap exampleSCM (p := 2)
        (κ := ⟨√(41 / 100), Real.sqrt_nonneg _⟩)
        (by exact_mod_cast sqrt_41_div_100_lt_one) exampleSCM_contractive := by
  funext e
  exact (contractionSolutionMap_iff exampleSCM
    (by exact_mod_cast sqrt_41_div_100_lt_one) exampleSCM_contractive e (exampleSolMap e)).mpr
    ((exampleSolMap_iff e (exampleSolMap e)).mp rfl)

private lemma exampleFactualMean_vec_eq :
    exampleInv *ᵥ exampleB = ![25 / 16, 9 / 8] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, exampleInv_apply, exampleB_apply] <;>
    norm_num

private lemma exampleFactualCov_mat_eq :
    exampleInv * ((1 / 25 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * exampleInvᵀ =
      !![5 / 64, 9 / 160; 9 / 160, 29 / 400] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Matrix.smul_apply, Fin.sum_univ_two, exampleInv_apply] <;> norm_num

private lemma posSemidef_exampleFactualCov :
    (!![5 / 64, 9 / 160; 9 / 160, 29 / 400] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  rw [← exampleFactualCov_mat_eq]
  have hS : ((1 / 25 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same exampleInv

/-- Exact factual distribution `X_obs ~ N(![25/16, 9/8], !![5/64, 9/160; 9/160, 29/400])`. -/
theorem exampleFactualLaw_eq :
    exampleExMeasure.map exampleSolMap =
      (multivariateGaussian (WithLp.toLp 2 ![25 / 16, 9 / 8])
        !![5 / 64, 9 / 160; 9 / 160, 29 / 400]).map WithLp.ofLp := by
  have hS : ((1 / 25 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num)
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) hS exampleInv (WithLp.toLp 2 ![25 / 16, 9 / 8])
  simp only [map_zero, zero_add] at hmap
  rw [exampleFactualCov_mat_eq] at hmap
  rw [exampleExMeasure_def, Measure.map_map (by fun_prop) (by fun_prop), ← hmap,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  ext i
  simp only [Function.comp_apply, exampleSolMap_apply]
  rw [PiLp.add_apply, PiLp.toLp_apply]
  have hlin : (exampleInv.toEuclideanLin z).ofLp = exampleInv *ᵥ z.ofLp := by
    simp [Matrix.toEuclideanLin]
  have hshift := congrFun exampleFactualMean_vec_eq i
  change (exampleInv *ᵥ (exampleB + z.ofLp)) i =
    (exampleInv.toEuclideanLin z).ofLp i + ![25 / 16, 9 / 8] i
  rw [hlin, Matrix.mulVec_add, Pi.add_apply, hshift, add_comm]

/-- Exact factual mean `E[X] = ![25 / 16, 9 / 8]` (`eq:toy-mean`). -/
theorem exampleFactualMean (i : Fin 2) :
    ∫ x, x i ∂(exampleExMeasure.map exampleSolMap) = ![25 / 16, 9 / 8] i := by
  rw [exampleFactualLaw_eq,
    integral_map (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.aemeasurable
      (aesm_fin2_apply _ i)]
  simp [TauCeti.Probability.integral_eval_multivariateGaussian]

/-- Exact factual covariance matrix `Cov(X) = !![5 / 64, 9 / 160; 9 / 160, 29 / 400]`
(`eq:toy-cov`). -/
theorem exampleFactualCov (i j : Fin 2) :
    cov[fun x ↦ x i, fun x ↦ x j; exampleExMeasure.map exampleSolMap] =
      !![5 / 64, 9 / 160; 9 / 160, 29 / 400] i j := by
  rw [exampleFactualLaw_eq,
    covariance_map_fun (aesm_fin2_apply _ i) (aesm_fin2_apply _ j) (by fun_prop)]
  exact covariance_eval_multivariateGaussian posSemidef_exampleFactualCov i j

/-- Exact factual correlation `ρ = 9 / √145` between `C` and `I`. -/
theorem exampleFactualCorr :
    cov[fun x ↦ x 0, fun x ↦ x 1; exampleExMeasure.map exampleSolMap] /
      √(cov[fun x ↦ x 0, fun x ↦ x 0; exampleExMeasure.map exampleSolMap] *
          cov[fun x ↦ x 1, fun x ↦ x 1; exampleExMeasure.map exampleSolMap]) =
      9 / √145 := by
  rw [exampleFactualCov 0 1, exampleFactualCov 0 0, exampleFactualCov 1 1]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hprod : ((5 / 64 : ℝ) * (29 / 400)) = (145 : ℝ) / 160 ^ 2 := by norm_num
  rw [hprod, Real.sqrt_div (by norm_num), Real.sqrt_sq (by norm_num)]
  ring

/-- Decimal approximations reported in Section 4 (`eq:toy-cov` and `ρ ≈ 0.75`). -/
theorem exampleFactualApprox :
    |(5 / 64 : ℝ) - 0.0781| < 1e-4 ∧
      |(9 / 160 : ℝ) - 0.0563| < 1e-4 ∧
      (29 / 400 : ℝ) = 0.0725 ∧
      (745 / 1000 : ℝ) < 9 / √145 ∧
      9 / √145 < 75 / 100 := by
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, ?_⟩
  · rw [lt_div_iff₀ (by positivity)]
    have h1 : (145 : ℝ) < (1800 / 149 : ℝ) ^ 2 := by norm_num
    have h2 : √(145 : ℝ) < 1800 / 149 := Real.sqrt_lt' (by norm_num) |>.mpr h1
    linarith
  · rw [div_lt_iff₀ (by positivity)]
    have h1 : (12 : ℝ) ^ 2 < 145 := by norm_num
    have h2 : (12 : ℝ) < √145 := Real.lt_sqrt_of_sq_lt h1
    linarith

end FactualAnalysis

/-! ### 3. Shift-Scale Intervention on `I` (`α = 4 / 5`, `β = 1`) -/

section InterventionalAnalysis

/-- Intervened SCM `ss(I, 4/5, 1)` applying scale `4/5` and shift `1` to income `I` (`1`). -/
noncomputable def exampleIntSCM : CyclicSCM (Fin 2) (Fin 2) (fun _ ↦ ℝ) (fun _ ↦ ℝ) :=
  shiftScaleIntervene exampleSCM {1} ![1, 4 / 5] ![0, 1]

theorem exampleIntSCM_def :
    exampleIntSCM = shiftScaleIntervene exampleSCM {1} ![1, 4 / 5] ![0, 1] := by
  rfl

@[simp]
theorem exampleIntSCM_exMeasure : exampleIntSCM.exMeasure = exampleExMeasure := by
  rw [exampleIntSCM_def, shiftScaleIntervene_exMeasure, exampleSCM_exMeasure]

/-- Intervened interaction matrix `A' = !![0, 0.50; 0.32, 0]`. -/
noncomputable def exampleA' : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1 / 2; 8 / 25, 0]

theorem exampleA'_def : exampleA' = !![0, 1 / 2; 8 / 25, 0] := by rfl

@[simp]
theorem exampleA'_apply (i j : Fin 2) :
    exampleA' i j = !![0, 1 / 2; 8 / 25, 0] i j := by rfl

/-- Intervened intercept vector `b' = ![1, 1.4]`. -/
noncomputable def exampleB' : Fin 2 → ℝ := ![1, 7 / 5]

theorem exampleB'_def : exampleB' = ![1, 7 / 5] := by rfl

@[simp]
theorem exampleB'_apply (i : Fin 2) : exampleB' i = ![1, 7 / 5] i := by rfl

/-- Explicit intervened mechanism `exampleIntSCM.mech x e = A' x + b' + ![1, 4/5] * e`. -/
theorem exampleIntSCM_mech (x e : Fin 2 → ℝ) :
    exampleIntSCM.mech x e = exampleA' *ᵥ x + exampleB' + ![1, 4 / 5] * e := by
  ext i
  fin_cases i
  · simp [exampleIntSCM_def, shiftScaleIntervene_mech_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, exampleA_apply, exampleA'_apply, exampleB_apply, exampleB'_apply]
  · simp [exampleIntSCM_def, shiftScaleIntervene_mech_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two, exampleA_apply, exampleA'_apply, exampleB_apply, exampleB'_apply]
    ring

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_exampleA' : ‖exampleA'‖ = √881 / 50 := by
  have hsq : ‖exampleA'‖ ^ 2 = 881 / 2500 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_real_inner_eq_sum_mul]
    simp only [Fin.sum_univ_two, exampleA'_apply, Matrix.of_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    norm_num
  have hrt : √(881 / 2500 : ℝ) = √881 / 50 := by
    have h2500 : (2500 : ℝ) = 50 ^ 2 := by norm_num
    rw [Real.sqrt_div (by norm_num), h2500, Real.sqrt_sq (by norm_num)]
  rw [← Real.sqrt_sq (norm_nonneg _), hsq, hrt]

/-- Spectral norm bound `‖A'‖₂ ≤ ‖A'‖_F = √881 / 50`. -/
theorem norm_toEuclideanCLM_exampleA'_le :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) exampleA'‖ ≤ √881 / 50 := by
  open scoped Matrix.Norms.Frobenius in
  calc ‖Matrix.toEuclideanCLM (𝕜 := ℝ) exampleA'‖
      ≤ ‖exampleA'‖ := Matrix.l2_opNorm_toEuclideanCLM_le_frobenius_norm exampleA'
    _ = √881 / 50 := frobenius_norm_exampleA'

/-- `√881 / 50 < 1`. -/
theorem sqrt_881_div_50_lt_one : √881 / 50 < 1 := by
  rw [div_lt_one (by norm_num)]
  exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)

/-- Decimal enclosure `0.5936 < √881 / 50 < 0.5937`. -/
theorem sqrt_881_div_50_bounds :
    (5936 / 10000 : ℝ) < √881 / 50 ∧ √881 / 50 < 5937 / 10000 := by
  constructor
  · rw [lt_div_iff₀ (by norm_num)]
    exact Real.lt_sqrt_of_sq_lt (by norm_num)
  · rw [div_lt_iff₀ (by norm_num)]
    exact Real.sqrt_lt' (by norm_num) |>.mpr (by norm_num)

/-- Global `ℓ²`-contraction of `exampleIntSCM` with factor `√881 / 50`. -/
theorem exampleIntSCM_contractive :
    ∀ e (x y : PiLp 2 (fun _ : Fin 2 ↦ ℝ)),
      ‖WithLp.toLp 2 (exampleIntSCM.mech x.ofLp e) -
          WithLp.toLp 2 (exampleIntSCM.mech y.ofLp e)‖ ≤
        (√881 / 50) * ‖x - y‖ := by
  intro e x y
  have hdiff :
      WithLp.toLp 2 (exampleIntSCM.mech x.ofLp e) -
          WithLp.toLp 2 (exampleIntSCM.mech y.ofLp e) =
        Matrix.toEuclideanCLM (𝕜 := ℝ) exampleA' (x - y) := by
    rw [← WithLp.toLp_sub]
    apply WithLp.ofLp_injective 2
    rw [ofLp_toEuclideanCLM]
    ext i
    change (exampleIntSCM.mech x.ofLp e - exampleIntSCM.mech y.ofLp e) i =
      (exampleA' *ᵥ (x.ofLp - y.ofLp)) i
    rw [Matrix.mulVec_sub]
    simp only [Pi.sub_apply, exampleIntSCM_mech, Pi.add_apply]
    ring
  rw [hdiff]
  exact ((Matrix.toEuclideanCLM (𝕜 := ℝ) exampleA').le_opNorm (x - y)).trans
    (mul_le_mul_of_nonneg_right norm_toEuclideanCLM_exampleA'_le (norm_nonneg _))

/-- `exampleIntSCM` has product exogenous noise. -/
theorem exampleIntSCM_isProductExogenous : exampleIntSCM.IsProductExogenous := by
  simpa [CyclicSCM.isProductExogenous_iff] using exampleSCM_isProductExogenous

/-- `exampleIntSCM` is simple. -/
theorem exampleIntSCM_isSimple : exampleIntSCM.IsSimple :=
  contraction_isSimple exampleIntSCM_isProductExogenous (p := 2)
    (κ := ⟨√881 / 50, by positivity⟩)
    (by exact_mod_cast sqrt_881_div_50_lt_one) exampleIntSCM_contractive

/-- Explicit inverse matrix `(I - A')⁻¹ = !![25 / 21, 25 / 42; 8 / 21, 25 / 21]`. -/
noncomputable def exampleIntInv : Matrix (Fin 2) (Fin 2) ℝ :=
  !![25 / 21, 25 / 42; 8 / 21, 25 / 21]

theorem exampleIntInv_def : exampleIntInv = !![25 / 21, 25 / 42; 8 / 21, 25 / 21] := by rfl

@[simp]
theorem exampleIntInv_apply (i j : Fin 2) :
    exampleIntInv i j = !![25 / 21, 25 / 42; 8 / 21, 25 / 21] i j := by rfl

/-- Right-inverse identity `(I - A') * (I - A')⁻¹ = I`. -/
theorem one_sub_exampleA'_mul_exampleIntInv : (1 - exampleA') * exampleIntInv = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, exampleA'_apply, exampleIntInv_apply] <;> norm_num

/-- Left-inverse identity `(I - A')⁻¹ * (I - A') = I`. -/
theorem exampleIntInv_mul_one_sub_exampleA' : exampleIntInv * (1 - exampleA') = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, exampleA'_apply, exampleIntInv_apply] <;> norm_num

/-- Explicit global solution map `Φ'(e) = (I - A')⁻¹ (b' + ![1, 4/5] * e)` for `exampleIntSCM`.
-/
noncomputable def exampleIntSolMap (e : Fin 2 → ℝ) : Fin 2 → ℝ :=
  exampleIntInv *ᵥ (exampleB' + ![1, 4 / 5] * e)

theorem exampleIntSolMap_def :
    exampleIntSolMap = fun e ↦ exampleIntInv *ᵥ (exampleB' + ![1, 4 / 5] * e) := by
  rfl

@[simp]
theorem exampleIntSolMap_apply (e : Fin 2 → ℝ) :
    exampleIntSolMap e = exampleIntInv *ᵥ (exampleB' + ![1, 4 / 5] * e) := by
  rfl

@[fun_prop]
private theorem measurable_exampleIntSolMap : Measurable exampleIntSolMap := by
  rw [measurable_pi_iff]
  intro i
  simp only [exampleIntSolMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, Pi.add_apply,
    Pi.mul_apply]
  fun_prop

/-- Pointwise fixed-point characterization of `exampleIntSolMap`. -/
theorem exampleIntSolMap_iff (e x : Fin 2 → ℝ) :
    x = exampleIntSolMap e ↔ x = exampleIntSCM.mech x e := by
  constructor <;> intro hx
  · have hmul : (1 - exampleA') *ᵥ x = exampleB' + ![1, 4 / 5] * e := by
      rw [hx, exampleIntSolMap_apply, Matrix.mulVec_mulVec, one_sub_exampleA'_mul_exampleIntInv,
        Matrix.one_mulVec]
    rw [Matrix.sub_mulVec, Matrix.one_mulVec] at hmul
    rw [exampleIntSCM_mech, add_assoc]
    exact eq_add_of_sub_eq' hmul
  · have hmul : (1 - exampleA') *ᵥ x = exampleB' + ![1, 4 / 5] * e := by
      rw [Matrix.sub_mulVec, Matrix.one_mulVec]
      exact sub_eq_of_eq_add' (by simpa [exampleIntSCM_mech, add_assoc] using hx)
    calc x = (exampleIntInv * (1 - exampleA')) *ᵥ x := by
          rw [exampleIntInv_mul_one_sub_exampleA', Matrix.one_mulVec]
      _ = exampleIntInv *ᵥ ((1 - exampleA') *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
      _ = exampleIntSolMap e := by rw [hmul, exampleIntSolMap_apply]

/-- `(exampleIntSolMap, id)` is a solution of `exampleIntSCM` over `exampleExMeasure`. -/
theorem exampleIntSCM_isSolution :
    exampleIntSCM.IsSolution exampleExMeasure exampleIntSolMap id := by
  rw [CyclicSCM.isSolution_iff, exampleIntSCM_exMeasure]
  exact ⟨measurable_exampleIntSolMap, ⟨aemeasurable_id, Measure.map_id⟩,
    Filter.Eventually.of_forall fun e ↦ (exampleIntSolMap_iff e (exampleIntSolMap e)).mp rfl⟩

private noncomputable def exampleIntLin : Matrix (Fin 2) (Fin 2) ℝ :=
  exampleIntInv * Matrix.diagonal ![1, 4 / 5]

private lemma exampleIntMean_vec_eq :
    exampleIntInv *ᵥ exampleB' = ![85 / 42, 43 / 21] := by
  ext i
  fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, exampleIntInv_apply, exampleB'_apply] <;>
    norm_num

private lemma exampleIntCov_mat_eq :
    exampleIntLin * ((1 / 25 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) * exampleIntLinᵀ =
      !![29 / 441, 16 / 441; 16 / 441, 464 / 11025] := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [exampleIntLin, Matrix.mul_apply, Matrix.smul_apply, Matrix.diagonal_apply,
      Fin.sum_univ_two, exampleIntInv_apply] <;> norm_num

private lemma posSemidef_exampleIntCov :
    (!![29 / 441, 16 / 441; 16 / 441, 464 / 11025] : Matrix (Fin 2) (Fin 2) ℝ).PosSemidef := by
  rw [← exampleIntCov_mat_eq]
  have hS : ((1 / 25 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num)
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    hS.mul_mul_conjTranspose_same exampleIntLin

/-- Exact interventional distribution `X_int ~ N(![85/42, 43/21], !![29/441, ...])`. -/
theorem exampleIntLaw_eq :
    exampleExMeasure.map exampleIntSolMap =
      (multivariateGaussian (WithLp.toLp 2 ![85 / 42, 43 / 21])
        !![29 / 441, 16 / 441; 16 / 441, 464 / 11025]).map WithLp.ofLp := by
  have hS : ((1 / 25 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num)
  have hmap := TauCeti.Probability.map_affine_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin 2)) hS exampleIntLin (WithLp.toLp 2 ![85 / 42, 43 / 21])
  simp only [map_zero, zero_add] at hmap
  rw [exampleIntCov_mat_eq] at hmap
  rw [exampleExMeasure_def, Measure.map_map (by fun_prop) (by fun_prop), ← hmap,
    Measure.map_map (by fun_prop) (by fun_prop)]
  congr 1
  funext z
  ext i
  simp only [Function.comp_apply, exampleIntSolMap_apply]
  rw [PiLp.add_apply, PiLp.toLp_apply]
  have hlin : (exampleIntLin.toEuclideanLin z).ofLp = exampleIntLin *ᵥ z.ofLp := by
    simp [Matrix.toEuclideanLin]
  have hdiag : Matrix.diagonal ![1, (4 / 5 : ℝ)] *ᵥ z.ofLp = ![1, (4 / 5 : ℝ)] * z.ofLp := by
    ext k; fin_cases k <;> simp [Matrix.mulVec_diagonal]
  have hshift := congrFun exampleIntMean_vec_eq i
  change (exampleIntInv *ᵥ (exampleB' + ![1, 4 / 5] * z.ofLp)) i =
    (exampleIntLin.toEuclideanLin z).ofLp i + ![85 / 42, 43 / 21] i
  rw [hlin, exampleIntLin, ← Matrix.mulVec_mulVec, hdiag, Matrix.mulVec_add, Pi.add_apply, hshift,
    add_comm]

/-- Exact interventional mean `E[X_int] = ![85 / 42, 43 / 21]` (`eq:cf-mean`). -/
theorem exampleIntMean (i : Fin 2) :
    ∫ x, x i ∂(exampleExMeasure.map exampleIntSolMap) = ![85 / 42, 43 / 21] i := by
  rw [exampleIntLaw_eq,
    integral_map (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.aemeasurable
      (aesm_fin2_apply _ i)]
  simp [TauCeti.Probability.integral_eval_multivariateGaussian]

/-- Exact interventional covariance matrix `Cov(X_int)` (`eq:cf-cov`). -/
theorem exampleIntCov (i j : Fin 2) :
    cov[fun x ↦ x i, fun x ↦ x j; exampleExMeasure.map exampleIntSolMap] =
      !![29 / 441, 16 / 441; 16 / 441, 464 / 11025] i j := by
  rw [exampleIntLaw_eq,
    covariance_map_fun (aesm_fin2_apply _ i) (aesm_fin2_apply _ j) (by fun_prop)]
  exact covariance_eval_multivariateGaussian posSemidef_exampleIntCov i j

/-- Exact interventional correlation `ρ_int = 20 / 29`. -/
theorem exampleIntCorr :
    cov[fun x ↦ x 0, fun x ↦ x 1; exampleExMeasure.map exampleIntSolMap] /
      √(cov[fun x ↦ x 0, fun x ↦ x 0; exampleExMeasure.map exampleIntSolMap] *
          cov[fun x ↦ x 1, fun x ↦ x 1; exampleExMeasure.map exampleIntSolMap]) =
      20 / 29 := by
  rw [exampleIntCov 0 1, exampleIntCov 0 0, exampleIntCov 1 1]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  have hprod : ((29 / 441 : ℝ) * (464 / 11025)) = (116 / 2205 : ℝ) ^ 2 := by norm_num
  rw [hprod, Real.sqrt_sq (by norm_num)]
  norm_num

/-- Decimal approximations reported in Section 4 (`eq:cf-mean` and `eq:cf-cov`). -/
theorem exampleIntApprox :
    |(85 / 42 : ℝ) - 2.024| < 1e-3 ∧
      |(43 / 21 : ℝ) - 2.048| < 1e-3 ∧
      |(29 / 441 : ℝ) - 0.0658| < 1e-4 ∧
      |(16 / 441 : ℝ) - 0.0363| < 1e-4 ∧
      |(464 / 11025 : ℝ) - 0.0421| < 1e-4 ∧
      |(20 / 29 : ℝ) - 0.69| < 5e-4 := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

end InterventionalAnalysis

/-! ### 4. Twin SCM and Counterfactual Response Mapping -/

section CounterfactualAnalysis

/-- Twin SCM with shift-scale intervention `ss(I, 4/5, 1)` on the primed copy. -/
noncomputable def exampleTwinSCM :
    CyclicSCM (Fin 2 ⊕ Fin 2) (Fin 2) (fun _ ↦ ℝ) (fun _ ↦ ℝ) :=
  shiftScaleTwinSecond exampleSCM {1} ![1, 4 / 5] ![0, 1]

theorem exampleTwinSCM_def :
    exampleTwinSCM = shiftScaleTwinSecond exampleSCM {1} ![1, 4 / 5] ![0, 1] := by
  rfl

@[simp]
theorem exampleTwinSCM_exMeasure : exampleTwinSCM.exMeasure = exampleExMeasure := by
  rw [exampleTwinSCM_def, shiftScaleTwinSecond_exMeasure, exampleSCM_exMeasure]

/-- `exampleTwinSCM` is simple by Theorem 2 (`twinSecond_shiftScale_isSimple`). -/
theorem exampleTwinSCM_isSimple : exampleTwinSCM.IsSimple :=
  twinSecond_shiftScale_isSimple exampleSCM_isProductExogenous (p := 2)
    (κ := ⟨√(41 / 100), Real.sqrt_nonneg _⟩)
    (by exact_mod_cast sqrt_41_div_100_lt_one) exampleSCM_contractive
    {1} ![1, 4 / 5] ![0, 1] fun i hi ↦ by
      simp only [Set.mem_singleton_iff] at hi
      subst hi
      norm_num

/-- Closed-form counterfactual response map `(c, i) ↦ (C'(c, i), I'(c, i))` from Section 4. -/
noncomputable def exampleCFMap (c i : ℝ) : Fin 2 → ℝ :=
  ![c + 25 / 42 - 5 / 42 * i, 25 / 21 + 16 / 21 * i]

theorem exampleCFMap_def (c i : ℝ) :
    exampleCFMap c i = ![c + 25 / 42 - 5 / 42 * i, 25 / 21 + 16 / 21 * i] := by
  rfl

@[simp]
theorem exampleCFMap_apply (c i : ℝ) (k : Fin 2) :
    exampleCFMap c i k = ![c + 25 / 42 - 5 / 42 * i, 25 / 21 + 16 / 21 * i] k := by
  rfl

/-- Exact noise recovery (`eq:noise-from-facts`): factual state `x = exampleSolMap e` uniquely
determines `(e 0, e 1) = (x 0 - 0.50 * x 1 - 1, x 1 - 0.40 * x 0 - 0.50)`. -/
theorem example_noise_recovery (x e : Fin 2 → ℝ) :
    x = exampleSolMap e ↔
      e 0 = x 0 - (1 / 2 : ℝ) * x 1 - 1 ∧ e 1 = x 1 - (2 / 5 : ℝ) * x 0 - 1 / 2 := by
  rw [exampleSolMap_iff, funext_iff, Fin.forall_fin_two]
  simp only [exampleSCM_mech, Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
    exampleA_apply, exampleB_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  constructor <;> rintro ⟨h0, h1⟩ <;> constructor <;> linarith

/-- Pointwise agreement of the interventional solution map and `exampleCFMap ∘ exampleSolMap`. -/
theorem exampleIntSolMap_eq_cfMap (e : Fin 2 → ℝ) :
    exampleIntSolMap e = exampleCFMap (exampleSolMap e 0) (exampleSolMap e 1) := by
  obtain ⟨he0, he1⟩ := (example_noise_recovery (exampleSolMap e) e).mp rfl
  rw [funext_iff, Fin.forall_fin_two]
  constructor
  · simp only [exampleIntSolMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pi.add_apply, Pi.mul_apply, exampleIntInv_apply, exampleB'_apply, exampleCFMap_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [he0, he1]
    ring
  · simp only [exampleIntSolMap_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Pi.add_apply, Pi.mul_apply, exampleIntInv_apply, exampleB'_apply, exampleCFMap_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [he0, he1]
    ring

/-- Explicit global solution map of `exampleTwinSCM` pairing factual `exampleSolMap e` and
counterfactual `exampleCFMap (exampleSolMap e 0) (exampleSolMap e 1)`. -/
noncomputable def exampleTwinSolMap (e : Fin 2 → ℝ) : Fin 2 ⊕ Fin 2 → ℝ := fun k ↦
  match k with
  | .inl i => (CyclicSCM.twinSplit (fun _ ↦ ℝ)).symm
      (exampleSolMap e, exampleCFMap (exampleSolMap e 0) (exampleSolMap e 1)) (.inl i)
  | .inr i => (CyclicSCM.twinSplit (fun _ ↦ ℝ)).symm
      (exampleSolMap e, exampleCFMap (exampleSolMap e 0) (exampleSolMap e 1)) (.inr i)

theorem exampleTwinSolMap_def :
    exampleTwinSolMap = fun e k ↦
      match k with
      | .inl i => (CyclicSCM.twinSplit (fun _ ↦ ℝ)).symm
          (exampleSolMap e, exampleCFMap (exampleSolMap e 0) (exampleSolMap e 1)) (.inl i)
      | .inr i => (CyclicSCM.twinSplit (fun _ ↦ ℝ)).symm
          (exampleSolMap e, exampleCFMap (exampleSolMap e 0) (exampleSolMap e 1)) (.inr i) := by
  rfl

@[simp]
theorem exampleTwinSolMap_inl (e : Fin 2 → ℝ) (i : Fin 2) :
    exampleTwinSolMap e (.inl i) = exampleSolMap e i := by
  change (CyclicSCM.twinSplit (fun _ ↦ ℝ)).symm _ (.inl i) = _
  simp only [CyclicSCM.twinSplit_symm_inl]
  rfl

@[simp]
theorem exampleTwinSolMap_inr (e : Fin 2 → ℝ) (i : Fin 2) :
    exampleTwinSolMap e (.inr i) = exampleCFMap (exampleSolMap e 0) (exampleSolMap e 1) i := by
  change (CyclicSCM.twinSplit (fun _ ↦ ℝ)).symm _ (.inr i) = _
  simp only [CyclicSCM.twinSplit_symm_inr]
  rfl

@[fun_prop]
private theorem measurable_exampleCFMap_eval :
    Measurable (fun u : Fin 2 → ℝ ↦ exampleCFMap (u 0) (u 1)) := by
  rw [measurable_pi_iff, Fin.forall_fin_two]
  constructor
  · simp only [exampleCFMap_apply, Matrix.cons_val_zero]; fun_prop
  · simp only [exampleCFMap_apply, Matrix.cons_val_one]; fun_prop

@[fun_prop]
private theorem measurable_exampleTwinSolMap : Measurable exampleTwinSolMap := by
  rw [measurable_pi_iff]
  rintro (i | i)
  · have h : (fun e ↦ exampleTwinSolMap e (.inl i)) = fun e ↦ exampleSolMap e i :=
      funext fun e ↦ exampleTwinSolMap_inl e i
    rw [h]
    exact (measurable_pi_apply i).comp measurable_exampleSolMap
  · have h : (fun e ↦ exampleTwinSolMap e (.inr i)) =
        fun e ↦ exampleCFMap (exampleSolMap e 0) (exampleSolMap e 1) i :=
      funext fun e ↦ exampleTwinSolMap_inr e i
    rw [h]
    exact (measurable_pi_apply i).comp
      (measurable_exampleCFMap_eval.comp measurable_exampleSolMap)

/-- Global fixed-point uniqueness characterization for `exampleTwinSolMap`. -/
theorem exampleTwinSolMap_iff (e : Fin 2 → ℝ) (u : Fin 2 ⊕ Fin 2 → ℝ) :
    u = exampleTwinSolMap e ↔ u = exampleTwinSCM.mech u e := by
  let xL : Fin 2 → ℝ := fun i ↦ u (.inl i)
  let xR : Fin 2 → ℝ := fun i ↦ u (.inr i)
  have hL : xL = exampleSolMap e ↔ ∀ i, u (.inl i) = exampleTwinSCM.mech u e (.inl i) := by
    rw [exampleSolMap_iff e xL, funext_iff]
    refine forall_congr' fun i ↦ ?_
    simp [xL, exampleTwinSCM_def, shiftScaleTwinSecond_mech_inl]
  have hR : xR = exampleIntSolMap e ↔ ∀ i, u (.inr i) = exampleTwinSCM.mech u e (.inr i) := by
    rw [exampleIntSolMap_iff e xR, funext_iff]
    refine forall_congr' fun i ↦ ?_
    simp [xR, exampleTwinSCM_def, shiftScaleTwinSecond_mech_inr, exampleIntSCM_def,
      shiftScaleIntervene_mech_apply]
  have hsplit : u = exampleTwinSolMap e ↔ xL = exampleSolMap e ∧ xR = exampleIntSolMap e := by
    rw [funext_iff, Sum.forall]
    refine ⟨fun ⟨hl, hr⟩ ↦ ⟨funext fun i ↦ by simpa [xL] using hl i,
        funext fun i ↦ by
          simpa only [xR, exampleTwinSolMap_inr, ← exampleIntSolMap_eq_cfMap] using hr i⟩,
      fun ⟨hl, hr⟩ ↦ ⟨fun i ↦ by simpa [xL] using congrFun hl i,
        fun i ↦ by
          simpa only [xR, exampleTwinSolMap_inr, ← exampleIntSolMap_eq_cfMap] using
            congrFun hr i⟩⟩
  rw [hsplit, hL, hR, funext_iff, Sum.forall]

/-- `(exampleTwinSolMap, id)` is the unique global solution of `exampleTwinSCM`. -/
theorem exampleTwinSCM_isSolution :
    exampleTwinSCM.IsSolution exampleExMeasure exampleTwinSolMap id := by
  rw [CyclicSCM.isSolution_iff, exampleTwinSCM_exMeasure]
  exact ⟨measurable_exampleTwinSolMap, ⟨aemeasurable_id, Measure.map_id⟩,
    Filter.Eventually.of_forall fun e ↦ (exampleTwinSolMap_iff e (exampleTwinSolMap e)).mp rfl⟩

/-- The joint counterfactual law `shiftScaleCounterfactualLaw exampleExMeasure exampleTwinSolMap`
equals the pushforward along `(exampleSolMap, exampleCFMap ∘ exampleSolMap)`. -/
theorem exampleShiftScaleCounterfactualLaw_eq :
    shiftScaleCounterfactualLaw exampleExMeasure exampleTwinSolMap =
      exampleExMeasure.map (fun e ↦
        (exampleSolMap e, exampleCFMap (exampleSolMap e 0) (exampleSolMap e 1))) := by
  rw [shiftScaleCounterfactualLaw_apply]
  congr 1
  funext e
  ext i <;> simp

/-- Pushing forward the factual distribution along `(c, i) ↦ exampleCFMap c i` recovers the
interventional distribution `exampleExMeasure.map exampleIntSolMap`. -/
theorem exampleCounterfactualLaw_pushforward :
    (exampleExMeasure.map exampleSolMap).map (fun u ↦ exampleCFMap (u 0) (u 1)) =
      exampleExMeasure.map exampleIntSolMap := by
  rw [Measure.map_map measurable_exampleCFMap_eval measurable_exampleSolMap]
  congr 1
  funext e
  exact (exampleIntSolMap_eq_cfMap e).symm

/-- The counterfactual mean matches the interventional mean `(85 / 42, 43 / 21)`. -/
theorem exampleCounterfactualMean (i : Fin 2) :
    ∫ x, x i ∂((exampleExMeasure.map exampleSolMap).map (fun u ↦ exampleCFMap (u 0) (u 1))) =
      ![85 / 42, 43 / 21] i := by
  rw [exampleCounterfactualLaw_pushforward]
  exact exampleIntMean i

/-- The counterfactual covariance matches the interventional covariance `eq:cf-cov`. -/
theorem exampleCounterfactualCov (i j : Fin 2) :
    cov[fun x ↦ x i, fun x ↦ x j;
        (exampleExMeasure.map exampleSolMap).map (fun u ↦ exampleCFMap (u 0) (u 1))] =
      !![29 / 441, 16 / 441; 16 / 441, 464 / 11025] i j := by
  rw [exampleCounterfactualLaw_pushforward]
  exact exampleIntCov i j

end CounterfactualAnalysis

/-! ### 5. Joint Non-Vacuity Witness -/

section JointWitness

/-- **Joint non-vacuity witness**: the Section 4 `(C, I)` linear cyclic SCM `exampleSCM` and its
shift-scale twin `exampleTwinSCM` jointly satisfy `IsProductExogenous`, `ℓ²`-contraction with
`κ = √(41 / 100) < 1`, `1`-Lipschitz exogenous noise dependence, isotropic Gaussian noise
`N(0, 0.04 * I_2)` (`σ = 1 / 5`), simplicity of both `exampleSCM` and `exampleTwinSCM`, twin
solution existence `(exampleTwinSolMap, id)`, and the sub-Gaussian counterfactual tail bound of
Proposition 2 (`prop_subgauss_counterfactual_tail`). -/
theorem exists_joint_paper_witness :
    √(41 / 100) < 1 ∧ (0 : ℝ) < 1 / 5 ∧
      HasLaw (WithLp.toLp 2 ∘ (id : (Fin 2 → ℝ) → Fin 2 → ℝ))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 25 : ℝ) • 1))
        exampleExMeasure ∧
      exampleSCM.IsProductExogenous ∧
      exampleSCM.IsSimple ∧
      exampleTwinSCM.IsSimple ∧
      exampleTwinSCM.IsSolution exampleExMeasure exampleTwinSolMap id ∧
      (∀ e (x y : EuclideanSpace ℝ (Fin 2)),
        ‖WithLp.toLp 2 (exampleSCM.mech x.ofLp e) -
            WithLp.toLp 2 (exampleSCM.mech y.ofLp e)‖ ≤ √(41 / 100) * ‖x - y‖) ∧
      (∀ x (e₁ e₂ : EuclideanSpace ℝ (Fin 2)),
        ‖WithLp.toLp 2 (exampleSCM.mech x e₁.ofLp) -
            WithLp.toLp 2 (exampleSCM.mech x e₂.ofLp)‖ ≤ ‖e₁ - e₂‖) ∧
      (∀ (h : PiLp 2 (fun _ : Fin 2 ⊕ Fin 2 ↦ ℝ) → ℝ), LipschitzWith 1 h →
        ∀ t : ℝ, 0 ≤ t →
          exampleExMeasure.real {e | t ≤ h (WithLp.toLp 2 (exampleTwinSolMap e)) -
              ∫ e', h (WithLp.toLp 2 (exampleTwinSolMap e')) ∂exampleExMeasure} ≤
            Real.exp (-t ^ 2 / (4 * (1 - √(41 / 100))⁻¹ ^ 2 * (1 / 5 : ℝ) ^ 2))) := by
  have hLaw :
      HasLaw (WithLp.toLp 2 ∘ (id : (Fin 2 → ℝ) → Fin 2 → ℝ))
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) ((1 / 25 : ℝ) • 1))
        exampleExMeasure := by
    refine ⟨(PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).measurable.aemeasurable, ?_⟩
    rw [exampleExMeasure_def, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : ((WithLp.toLp 2 ∘ (id : (Fin 2 → ℝ) → Fin 2 → ℝ)) ∘ WithLp.ofLp) = id :=
      funext fun z ↦ WithLp.toLp_ofLp 2 z
    rw [hcomp, Measure.map_id]
  have hnoise :
      ∀ x (e₁ e₂ : EuclideanSpace ℝ (Fin 2)),
        ‖WithLp.toLp 2 (exampleSCM.mech x e₁.ofLp) -
            WithLp.toLp 2 (exampleSCM.mech x e₂.ofLp)‖ ≤ ‖e₁ - e₂‖ := by
    intro x e₁ e₂
    have hdiff :
        WithLp.toLp 2 (exampleSCM.mech x e₁.ofLp) -
            WithLp.toLp 2 (exampleSCM.mech x e₂.ofLp) = e₁ - e₂ := by
      rw [← WithLp.toLp_sub]
      apply WithLp.ofLp_injective 2
      ext i
      change (exampleSCM.mech x e₁.ofLp - exampleSCM.mech x e₂.ofLp) i = (e₁ - e₂).ofLp i
      simp only [Pi.sub_apply, exampleSCM_mech, Pi.add_apply]
      change (exampleA *ᵥ x) i + exampleB i + e₁.ofLp i -
        ((exampleA *ᵥ x) i + exampleB i + e₂.ofLp i) = e₁.ofLp i - e₂.ofLp i
      ring
    rw [hdiff]
  refine ⟨sqrt_41_div_100_lt_one, by norm_num, hLaw, exampleSCM_isProductExogenous,
    exampleSCM_isSimple, exampleTwinSCM_isSimple, exampleTwinSCM_isSolution,
    exampleSCM_contractive, hnoise, ?_⟩
  intro h hh t ht
  open scoped MatrixOrder in
  have hS : ((1 / 25 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (by norm_num)
  open scoped MatrixOrder in
  have hS_le : (1 / 25 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) ≤
      ((1 / 5 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    have heq : ((1 / 25 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) =
        ((1 / 5 : ℝ) ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
      congr 1; norm_num
    exact le_of_eq heq
  have ha : ∀ j ∈ Sum.inr '' ({1} : Set (Fin 2)),
      |Sum.elim (fun _ : Fin 2 ↦ (1 : ℝ)) ![1, 4 / 5] j| ≤ 1 := by
    rintro j ⟨i, hi, rfl⟩
    simp only [Set.mem_singleton_iff] at hi
    subst hi
    simp only [Sum.elim_inr, Matrix.cons_val_one]
    norm_num
  have hsol : (shiftScaleTwin exampleSCM (Sum.inr '' ({1} : Set (Fin 2)))
      (Sum.elim (fun _ ↦ 1) ![1, 4 / 5]) (Sum.elim (fun _ ↦ 0) ![0, 1])).IsSolution
      exampleExMeasure exampleTwinSolMap id := by
    rw [← shiftScaleTwinSecond_def, ← exampleTwinSCM_def]
    exact exampleTwinSCM_isSolution
  exact prop_subgauss_counterfactual_tail
    (M := exampleSCM) (κ := ⟨√(41 / 100), Real.sqrt_nonneg _⟩)
    (by exact_mod_cast sqrt_41_div_100_lt_one) exampleSCM_contractive
    (Sum.inr '' ({1} : Set (Fin 2))) (Sum.elim (fun _ ↦ 1) ![1, 4 / 5])
    (Sum.elim (fun _ ↦ 0) ![0, 1]) ha hnoise hS (by norm_num) hS_le hsol hLaw hh ht

end JointWitness

end Papers.arxiv_2510_25005
