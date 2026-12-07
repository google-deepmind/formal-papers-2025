module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabiana Camattari, Sabrina Guastavino,
   Francesco Marchetti, and Emma Perracchione, "Feature Understanding and Sparsity Enhancement
   via 2-Layered kernel machines (2L-FUSE)", arXiv:2509.07806 (v1),
   https://arxiv.org/abs/2509.07806v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import PaperLib.NumericalAnalysis.Approximation.PolyharmonicSpline.Basic
public import Papers.arxiv_2509_07806.FeatureReduction

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.ExpDeriv

/-!
# Tikhonov / Ridge Smoothed-Data Equivalence, Remark 3.2 Counterexample, and Concrete Witnesses

Formalization of Remark 3.2 (two-layered Tikhonov / ridge smoothed-data equivalence, its Gaussian
standing-assumption-compliant counterexample to the printed unsubscripted formula), unconditional
strict positive definiteness and $C^\infty$ smoothness of two-layered Gaussian kernels, and
non-degenerate 2D witnesses on `unitCube 2` (rotated spectral rank-1 reduction and diagonal
feature discarding).

## Source correspondence

`MainArXive.tex` (`arXiv:2509.07806v1`, Subsec. 3.2, lines 427–443):
* Remark 3.2 (lines 434–440):
  `smoothedData_twoLayeredKernel_eq_mulVec_ridgeCoeffs`,
  `ridgeMatrix_twoLayeredKernel_mulVec_eq_iff_smoothedData`,
  `nodalInterpolant_twoLayeredKernel_smoothedData_eq`,
  `nodalInterpolant_twoLayeredKernel_smoothedData_eq_of_posDef`,
  `smoothedData_twoLayeredKernel_one`.
* Non-vacuity witnesses for Subsec. 3.2 and Remark 3.1: `rotatedWitnessWeight`,
  `rotatedWitness_spectral_and_rankOne_reduction`, `posDef_colloc_truncated_rotatedWitness`,
  `nodalInterpolant_truncated_rotatedWitness_eval_node`, `diagonalWitness_feature_discarding`.

## Formalization Notes

In `arXiv:2509.07806v1`, Remark 3.2 (line 439) writes the smoothed data
vector for $(\mathsf{K}_{\mathsf{\Sigma}} + \lambda \mathsf{I}) \boldsymbol{c}^{\mathsf{\Sigma}} =
\boldsymbol{f}$ with an unsubscripted factor $\mathsf{K}$ as $\hat{\boldsymbol{f}} =
(\mathsf{K}_{\mathsf{\Sigma}} + \lambda \mathsf{I})^{-1} \mathsf{K} \boldsymbol{f}$ rather than
$(\mathsf{K}_{\mathsf{\Sigma}} + \lambda \mathsf{I})^{-1} \mathsf{K}_{\mathsf{\Sigma}}
\boldsymbol{f}$. The two coincide when $\mathsf{\Sigma} = \mathsf{I}$
(`smoothedData_twoLayeredKernel_one`), whereas for $\mathsf{\Sigma} = 2 \mathsf{I}_1$ with the
Gaussian kernel on `unitCube 1` the printed expression does not reproduce the ridge solution
(`nodalCoeffs_remarkNoisePrintedData_ne_ridgeCoeffs`,
`mulVec_ridgeCoeffs_ne_remarkNoisePrintedData`,
`nodalInterpolant_remarkNoisePrintedData_ne_ridgePredictor`).
-/

public section
noncomputable section
namespace Papers.arxiv_2509_07806

open Matrix Set RadialBasis
open scoped BigOperators InnerProductSpace Matrix

/-! ### 1. Ridge / Tikhonov Smoothed-Data Equivalence and Printed-Formula Counterexample -/

section TwoLayeredSmoothedData
variable {d : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]
/-- Two-layered commutativity identity $\hat{\boldsymbol{f}}_S = \mathsf{K}_S
\boldsymbol{c}^{\mathsf{\Sigma}}$ when $\mathsf{K}_S + \lambda \mathsf{I}$ is nonsingular. -/
theorem smoothedData_twoLayeredKernel_eq_mulVec_ridgeCoeffs {ϕ : ℝ → ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} {x : ι → EuclideanSpace ℝ (Fin d)} {reg : ℝ}
    (hR : IsUnit (ridgeMatrix (kernelCollocMatrix (twoLayeredKernel ϕ S) x) reg).det)
    (fVec : ι → ℝ) :
    smoothedData (twoLayeredKernel ϕ S) x reg fVec =
      kernelCollocMatrix (twoLayeredKernel ϕ S) x *ᵥ
        ridgeCoeffs (twoLayeredKernel ϕ S) x reg fVec := by
  let K := kernelCollocMatrix (twoLayeredKernel ϕ S) x
  let R := ridgeMatrix K reg
  have hcomm : R⁻¹ * K = K * R⁻¹ := by
    calc R⁻¹ * K = R⁻¹ * K * (R * R⁻¹) := by rw [Matrix.mul_nonsing_inv _ hR, Matrix.mul_one]
      _ = R⁻¹ * (K * R) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = R⁻¹ * (R * K) * R⁻¹ := by rw [(commute_ridgeMatrix K reg).eq]
      _ = K * R⁻¹ := by rw [← Matrix.mul_assoc R⁻¹ R K, Matrix.nonsing_inv_mul _ hR, Matrix.one_mul]
  rw [smoothedData_def, ridgeCoeffs_def, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec]
  exact congr_arg (· *ᵥ fVec) hcomm
/-- Two-layered system equivalence $(\mathsf{K}_S + \lambda \mathsf{I}) \boldsymbol{c} =
\boldsymbol{f} \iff \mathsf{K}_S \boldsymbol{c} = \hat{\boldsymbol{f}}_S$ when both $\mathsf{K}_S$
and $\mathsf{K}_S + \lambda \mathsf{I}$ are nonsingular. -/
theorem ridgeMatrix_twoLayeredKernel_mulVec_eq_iff_smoothedData {ϕ : ℝ → ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} {x : ι → EuclideanSpace ℝ (Fin d)} {reg : ℝ}
    (hK : IsUnit (kernelCollocMatrix (twoLayeredKernel ϕ S) x).det)
    (hR : IsUnit (ridgeMatrix (kernelCollocMatrix (twoLayeredKernel ϕ S) x) reg).det)
    (c fVec : ι → ℝ) :
    ridgeMatrix (kernelCollocMatrix (twoLayeredKernel ϕ S) x) reg *ᵥ c = fVec ↔
      kernelCollocMatrix (twoLayeredKernel ϕ S) x *ᵥ c =
        smoothedData (twoLayeredKernel ϕ S) x reg fVec := by
  rw [← eq_ridgeCoeffs_iff_mulVec_eq hR, ← eq_nodalCoeffs_iff_mulVec_eq hK,
    nodalCoeffs_smoothedData_eq_ridgeCoeffs hK hR]
/-- Function-level predictor equivalence between interpolating `smoothedData (twoLayeredKernel ϕ S)`
and `ridgePredictor (twoLayeredKernel ϕ S)` when $\mathsf{K}_S$ and
$\mathsf{K}_S + \lambda \mathsf{I}$ are nonsingular. -/
theorem nodalInterpolant_twoLayeredKernel_smoothedData_eq {ϕ : ℝ → ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} {x : ι → EuclideanSpace ℝ (Fin d)} {reg : ℝ}
    (hK : IsUnit (kernelCollocMatrix (twoLayeredKernel ϕ S) x).det)
    (hR : IsUnit (ridgeMatrix (kernelCollocMatrix (twoLayeredKernel ϕ S) x) reg).det)
    (fVec : ι → ℝ) :
    nodalInterpolant (twoLayeredKernel ϕ S) x
        (smoothedData (twoLayeredKernel ϕ S) x reg fVec) =
      ridgePredictor (twoLayeredKernel ϕ S) x reg fVec :=
  funext fun z ↦ nodalInterpolant_smoothedData_eq_ridgePredictor hK hR fVec z
/-- Positive-definite specialization of smoothed-data commutativity, system equivalence, and
predictor equality when `(kernelCollocMatrix (twoLayeredKernel ϕ S) x).PosDef` and `0 ≤ reg`. -/
theorem nodalInterpolant_twoLayeredKernel_smoothedData_eq_of_posDef {ϕ : ℝ → ℝ}
    {S : Matrix (Fin d) (Fin d) ℝ} {x : ι → EuclideanSpace ℝ (Fin d)} {reg : ℝ}
    (hK_pd : (kernelCollocMatrix (twoLayeredKernel ϕ S) x).PosDef) (hreg : 0 ≤ reg)
    (fVec : ι → ℝ) :
    (smoothedData (twoLayeredKernel ϕ S) x reg fVec =
        kernelCollocMatrix (twoLayeredKernel ϕ S) x *ᵥ
          ridgeCoeffs (twoLayeredKernel ϕ S) x reg fVec) ∧
      (∀ c : ι → ℝ,
        ridgeMatrix (kernelCollocMatrix (twoLayeredKernel ϕ S) x) reg *ᵥ c = fVec ↔
          kernelCollocMatrix (twoLayeredKernel ϕ S) x *ᵥ c =
            smoothedData (twoLayeredKernel ϕ S) x reg fVec) ∧
      (nodalInterpolant (twoLayeredKernel ϕ S) x
          (smoothedData (twoLayeredKernel ϕ S) x reg fVec) =
        ridgePredictor (twoLayeredKernel ϕ S) x reg fVec) := by
  have hK : IsUnit (kernelCollocMatrix (twoLayeredKernel ϕ S) x).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hK_pd.isUnit
  have hR : IsUnit (ridgeMatrix (kernelCollocMatrix (twoLayeredKernel ϕ S) x) reg).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (posDef_ridgeMatrix_of_posDef hK_pd hreg).isUnit
  exact ⟨smoothedData_twoLayeredKernel_eq_mulVec_ridgeCoeffs hR fVec,
    fun c ↦ ridgeMatrix_twoLayeredKernel_mulVec_eq_iff_smoothedData hK hR c fVec,
    nodalInterpolant_twoLayeredKernel_smoothedData_eq hK hR fVec⟩
/-- Identity-matrix specialization ($S = I_d$): `smoothedData (twoLayeredKernel ϕ 1)` equals the
unsubscripted expression $(\mathsf{K}_1 + \lambda \mathsf{I})^{-1} \mathsf{K} \boldsymbol{f}$. -/
theorem smoothedData_twoLayeredKernel_one (ϕ : ℝ → ℝ) (x : ι → EuclideanSpace ℝ (Fin d))
    (reg : ℝ) (fVec : ι → ℝ) :
    smoothedData (twoLayeredKernel ϕ (1 : Matrix (Fin d) (Fin d) ℝ)) x reg fVec =
      (ridgeMatrix (kernelCollocMatrix
        (twoLayeredKernel ϕ (1 : Matrix (Fin d) (Fin d) ℝ)) x) reg)⁻¹ *ᵥ
        (kernelCollocMatrix (isotropicKernel ϕ 1) x *ᵥ fVec) := by
  rw [smoothedData_def]; congr 2; rw [twoLayeredKernel_one_matrix]
end TwoLayeredSmoothedData

section GaussianAndCounterexample
/-- Standard univariate Gaussian radial basis function $\phi_{\mathrm{GA}}(r) = \exp(-r^2)$. -/
def gaussianRBF (r : ℝ) : ℝ := Real.exp (-(r ^ 2))
/-- Definitional formula for `gaussianRBF`. -/
theorem gaussianRBF_def (r : ℝ) : gaussianRBF r = Real.exp (-(r ^ 2)) := by rfl
@[simp, grind =] theorem gaussianRBF_zero : gaussianRBF 0 = 1 := by simp [gaussianRBF_def]
/-- Isotropic radial kernel with `gaussianRBF` and shape parameter `ε` equals
`RadialBasis.gaussianKernel (ε ^ 2)`. -/
theorem isotropicKernel_gaussianRBF_eq_gaussianKernel {d : ℕ} (ε : ℝ) :
    isotropicKernel gaussianRBF ε = gaussianKernel (ε ^ 2) (E := EuclideanSpace ℝ (Fin d)) := by
  ext x y; rw [isotropicKernel_def, gaussianRBF_def, gaussianKernel_def]; congr 1; ring
private lemma posDef_of_isStrictlyCPD_bot {Ω : Type*} {Φ : Ω → Ω → ℝ}
    (hΦ : Matrix.IsStrictlyCPD (⊥ : Submodule ℝ (Ω → ℝ)) Φ) : Matrix.PosDef Φ := by
  classical
  obtain ⟨hsymm, hcpd⟩ := Matrix.isStrictlyCPD_iff.mp hΦ
  refine ⟨Matrix.ext fun x y ↦ hsymm y x, fun w hw ↦ ?_⟩
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero
    (Finset.card_ne_zero.mpr (Finsupp.support_nonempty_iff.mpr hw))
  let e : Fin (N + 1) ≃ w.support := (Fintype.equivFinOfCardEq (by simpa using hN)).symm
  let pts : Fin (N + 1) → Ω := fun j ↦ (e j).1
  let c : Fin (N + 1) → ℝ := fun j ↦ w (pts j)
  have hc : c ≠ 0 := fun hc0 ↦ (Finsupp.mem_support_iff.mp (e 0).2) (congr_fun hc0 0)
  have hpos := hcpd N pts (Subtype.val_injective.comp e.injective) c hc (by simp)
  have hrew : (w.sum fun x wx ↦ w.sum fun y wy ↦ star wx * Φ x y * wy) =
      ∑ j : Fin (N + 1), ∑ k : Fin (N + 1), c j * c k * Φ (pts j) (pts k) := by
    change (∑ x ∈ w.support, ∑ y ∈ w.support, star (w x) * Φ x y * w y) = _
    rw [← Finset.sum_coe_sort w.support]
    conv_lhs => arg 2; ext a; rw [← Finset.sum_coe_sort w.support]
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Equiv.sum_comp e]
    exact Finset.sum_congr rfl fun k _ ↦ by simp only [c, pts, star_trivial]; ring
  rwa [hrew]
/-- Unconditional strict positive definiteness (`Matrix.PosDef`) of `RadialBasis.gaussianKernel t`
on `EuclideanSpace ℝ (Fin d)` for `0 < t`. -/
theorem posDef_gaussianKernel {d : ℕ} {t : ℝ} (ht : 0 < t) :
    Matrix.PosDef (gaussianKernel t (E := EuclideanSpace ℝ (Fin d))) :=
  posDef_of_isStrictlyCPD_bot (isStrictlyCPD_bot_gaussianKernel ht)
/-- For `ε ≠ 0`, `isotropicKernel gaussianRBF ε` is strictly positive definite on
`EuclideanSpace ℝ (Fin d)`. -/
theorem posDef_isotropicKernel_gaussianRBF {d : ℕ} {ε : ℝ} (hε : ε ≠ 0) :
    Matrix.PosDef (isotropicKernel gaussianRBF ε (d := d)) := by
  rw [isotropicKernel_gaussianRBF_eq_gaussianKernel]
  exact posDef_gaussianKernel (sq_pos_of_ne_zero hε)
/-- For every invertible matrix `S` (`IsUnit S.det`), `twoLayeredKernel gaussianRBF S` is strictly
positive definite on `EuclideanSpace ℝ (Fin d)`. -/
theorem posDef_twoLayeredKernel_gaussianRBF {d : ℕ} {S : Matrix (Fin d) (Fin d) ℝ}
    (hS : IsUnit S.det) : Matrix.PosDef (twoLayeredKernel gaussianRBF S) := by
  rw [← pullbackKernel_isotropicKernel_one]
  exact posDef_pullbackKernel_of_isUnit_det (posDef_isotropicKernel_gaussianRBF one_ne_zero) hS
/-- Joint $C^\infty$ smoothness of `(x, z) ↦ twoLayeredKernel gaussianRBF S x z` on
`EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d)`. -/
theorem contDiff_twoLayeredKernel_gaussianRBF {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ ⊤ (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      twoLayeredKernel gaussianRBF S p.1 p.2) := by
  have heq : (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      twoLayeredKernel gaussianRBF S p.1 p.2) = fun p ↦ Real.exp (-∑ i : Fin d,
        (Matrix.toEuclideanCLM (𝕜 := ℝ) S (p.1 - p.2) i) ^ 2) := by
    ext ⟨x, z⟩; rw [twoLayeredKernel_eq_norm, gaussianRBF_def, EuclideanSpace.norm_sq_eq]
    congr 2; refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Matrix.toEuclideanCLM_apply, Real.norm_eq_abs, sq_abs]
  rw [heq]
  refine Real.contDiff_exp.comp (ContDiff.neg (ContDiff.sum fun i _ ↦ ?_))
  exact (((EuclideanSpace.proj (𝕜 := ℝ) i).comp
    (Matrix.toEuclideanCLM (𝕜 := ℝ) S)).contDiff.comp (contDiff_fst.sub contDiff_snd)).pow 2
/-- Pair of distinct interpolation nodes $x_0 = 0, x_1 = e_0$ on `unitCube 1`. -/
def remarkNoiseNodes : Fin 2 → EuclideanSpace ℝ (Fin 1) :=
  fun i ↦ if i = 0 then 0 else EuclideanSpace.single 0 1
/-- Definitional formula for `remarkNoiseNodes`. -/
theorem remarkNoiseNodes_def (i : Fin 2) :
    remarkNoiseNodes i = if i = 0 then 0 else EuclideanSpace.single 0 1 := by rfl
/-- Invertible $1 \times 1$ weight matrix $\mathsf{\Sigma} = 2 I_1$. -/
def remarkNoiseWeight : Matrix (Fin 1) (Fin 1) ℝ := (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
/-- Definitional formula for `remarkNoiseWeight`. -/
theorem remarkNoiseWeight_def :
    remarkNoiseWeight = (2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by rfl
/-- Printed unsubscripted vector $(\mathsf{K}_{\mathsf{\Sigma}} + \lambda \mathsf{I})^{-1}
\mathsf{K} \boldsymbol{f}$ evaluated on `remarkNoiseNodes` at `reg = 1` and `fVec = 1`. -/
def remarkNoisePrintedData : Fin 2 → ℝ :=
  (ridgeMatrix (kernelCollocMatrix (twoLayeredKernel gaussianRBF remarkNoiseWeight)
      remarkNoiseNodes) 1)⁻¹ *ᵥ
    (kernelCollocMatrix (isotropicKernel gaussianRBF 1) remarkNoiseNodes *ᵥ fun _ ↦ 1)
/-- Definitional formula for `remarkNoisePrintedData`. -/
theorem remarkNoisePrintedData_def :
    remarkNoisePrintedData =
      (ridgeMatrix (kernelCollocMatrix (twoLayeredKernel gaussianRBF remarkNoiseWeight)
          remarkNoiseNodes) 1)⁻¹ *ᵥ
        (kernelCollocMatrix (isotropicKernel gaussianRBF 1) remarkNoiseNodes *ᵥ
          fun _ ↦ 1) := by rfl
/-- Both nodes of `remarkNoiseNodes` belong to `unitCube 1`. -/
theorem remarkNoiseNodes_mem_unitCube (i : Fin 2) :
    remarkNoiseNodes i ∈ unitCube 1 := by
  fin_cases i
  · exact zero_mem_unitCube 1
  · rw [mem_unitCube_iff]; intro j; fin_cases j; simp [remarkNoiseNodes_def]
/-- Pairwise distinctness (`Function.Injective`) of `remarkNoiseNodes`. -/
theorem injective_remarkNoiseNodes : Function.Injective remarkNoiseNodes := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | (
    exfalso; have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ v 0) hij
    simp [remarkNoiseNodes_def] at h0)
/-- `remarkNoiseWeight` has invertible determinant ($\det(2 I_1) = 2 \ne 0$). -/
theorem isUnit_det_remarkNoiseWeight : IsUnit remarkNoiseWeight.det := by
  rw [remarkNoiseWeight_def, Matrix.det_smul, Fintype.card_fin, pow_one, Matrix.det_one, mul_one]
  exact isUnit_iff_ne_zero.mpr two_ne_zero
/-- Strict positive definiteness of the two-layered Gaussian collocation matrix on
`remarkNoiseNodes`. -/
theorem posDef_colloc_remarkNoise :
    (kernelCollocMatrix (twoLayeredKernel gaussianRBF remarkNoiseWeight)
      remarkNoiseNodes).PosDef :=
  posDef_kernelCollocMatrix (posDef_twoLayeredKernel_gaussianRBF isUnit_det_remarkNoiseWeight)
    injective_remarkNoiseNodes
/-- Strict positive definiteness of the ridge-shifted Gaussian collocation matrix at `reg = 1`. -/
theorem posDef_ridge_remarkNoise :
    (ridgeMatrix (kernelCollocMatrix (twoLayeredKernel gaussianRBF remarkNoiseWeight)
      remarkNoiseNodes) 1).PosDef :=
  posDef_ridgeMatrix_of_posDef posDef_colloc_remarkNoise zero_le_one
private lemma colloc_gaussian_mulVec_ones (ε : ℝ) :
    kernelCollocMatrix (isotropicKernel gaussianRBF ε) remarkNoiseNodes *ᵥ (fun _ ↦ (1 : ℝ)) =
      (1 + Real.exp (-(ε ^ 2))) • (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  have hnorm : ‖remarkNoiseNodes 0 - remarkNoiseNodes 1‖ = 1 := by
    have hsq : ‖remarkNoiseNodes 0 - remarkNoiseNodes 1‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq]; simp [remarkNoiseNodes_def]
    nlinarith [norm_nonneg (remarkNoiseNodes 0 - remarkNoiseNodes 1)]
  have h01 : isotropicKernel gaussianRBF ε (remarkNoiseNodes 0) (remarkNoiseNodes 1) =
      Real.exp (-(ε ^ 2)) := by
    rw [isotropicKernel_def, hnorm, mul_one, gaussianRBF_def]
  have h10 : isotropicKernel gaussianRBF ε (remarkNoiseNodes 1) (remarkNoiseNodes 0) =
      Real.exp (-(ε ^ 2)) := by rw [isotropicKernel_comm, h01]
  ext i; fin_cases i
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h01]
  · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10]; ring
private lemma colloc_twoLayered_mulVec_ones :
    kernelCollocMatrix (twoLayeredKernel gaussianRBF remarkNoiseWeight)
        remarkNoiseNodes *ᵥ (fun _ ↦ (1 : ℝ)) =
      (1 + Real.exp (-4)) • (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  have hK : kernelCollocMatrix (twoLayeredKernel gaussianRBF remarkNoiseWeight) remarkNoiseNodes =
      kernelCollocMatrix (isotropicKernel gaussianRBF 2) remarkNoiseNodes :=
    kernelCollocMatrix_congr fun i j ↦ by
      rw [remarkNoiseWeight_def]
      exact twoLayeredKernel_smul_one gaussianRBF (by norm_num : (0 : ℝ) ≤ 2) _ _
  rw [hK, colloc_gaussian_mulVec_ones 2]; norm_num
private lemma ridge_inv_mulVec_ones :
    (ridgeMatrix (kernelCollocMatrix (twoLayeredKernel gaussianRBF remarkNoiseWeight)
        remarkNoiseNodes) 1)⁻¹ *ᵥ (fun _ : Fin 2 ↦ (1 : ℝ)) =
      (2 + Real.exp (-4))⁻¹ • (fun _ : Fin 2 ↦ (1 : ℝ)) := by
  let K_S := kernelCollocMatrix (twoLayeredKernel gaussianRBF remarkNoiseWeight) remarkNoiseNodes
  let R_S := ridgeMatrix K_S 1
  let ones : Fin 2 → ℝ := fun _ ↦ 1
  have hR_unit : IsUnit R_S.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp posDef_ridge_remarkNoise.isUnit
  have hR_ones : R_S *ᵥ ones = (2 + Real.exp (-4)) • ones := by
    dsimp only [R_S]
    rw [ridgeMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, one_smul, Matrix.one_mulVec,
      colloc_twoLayered_mulVec_ones]
    ext i; simp [ones]; ring
  have hpos : (2 + Real.exp (-4) : ℝ) ≠ 0 := by positivity
  calc R_S⁻¹ *ᵥ ones = R_S⁻¹ *ᵥ ((2 + Real.exp (-4))⁻¹ • (R_S *ᵥ ones)) := by
        rw [hR_ones, smul_smul, inv_mul_cancel₀ hpos, one_smul]
    _ = (2 + Real.exp (-4))⁻¹ • ((R_S⁻¹ * R_S) *ᵥ ones) := by
        rw [Matrix.mulVec_smul, Matrix.mulVec_mulVec]
    _ = (2 + Real.exp (-4))⁻¹ • ones := by
        rw [Matrix.nonsing_inv_mul _ hR_unit, Matrix.one_mulVec]
private lemma mulVec_ridgeCoeffs_zero_ne_printed :
    (kernelCollocMatrix (twoLayeredKernel gaussianRBF remarkNoiseWeight) remarkNoiseNodes *ᵥ
        ridgeCoeffs (twoLayeredKernel gaussianRBF remarkNoiseWeight) remarkNoiseNodes 1
          (fun _ ↦ 1)) 0 ≠ remarkNoisePrintedData 0 := by
  rw [ridgeCoeffs_def, ridge_inv_mulVec_ones, Matrix.mulVec_smul, colloc_twoLayered_mulVec_ones,
    smul_smul, remarkNoisePrintedData_def, colloc_gaussian_mulVec_ones 1, Matrix.mulVec_smul,
    ridge_inv_mulVec_ones, smul_smul]
  simp only [Pi.smul_apply, smul_eq_mul, mul_one, one_pow]; intro h0
  have hinv_pos : 0 < (2 + Real.exp (-4))⁻¹ := by positivity
  have hexp_lt : Real.exp (-4) < Real.exp (-1) := Real.exp_lt_exp.mpr (by norm_num)
  nlinarith
/-- Under all standing assumptions (`d = 1`, `unitCube 1`, smooth strictly positive-definite
Gaussian kernel, distinct nodes, invertible $S = 2 I_1$, `reg = 1 > 0`), $\mathsf{K}_S
\boldsymbol{c}^{\mathsf{\Sigma}}$ does not equal `remarkNoisePrintedData`. -/
theorem mulVec_ridgeCoeffs_ne_remarkNoisePrintedData :
    kernelCollocMatrix (twoLayeredKernel gaussianRBF remarkNoiseWeight) remarkNoiseNodes *ᵥ
        ridgeCoeffs (twoLayeredKernel gaussianRBF remarkNoiseWeight) remarkNoiseNodes 1
          (fun _ ↦ 1) ≠ remarkNoisePrintedData :=
  fun heq ↦ mulVec_ridgeCoeffs_zero_ne_printed (congr_fun heq 0)
/-- Under all standing assumptions, `nodalCoeffs` applied to `remarkNoisePrintedData` does not
equal `ridgeCoeffs`. -/
theorem nodalCoeffs_remarkNoisePrintedData_ne_ridgeCoeffs :
    nodalCoeffs (twoLayeredKernel gaussianRBF remarkNoiseWeight) remarkNoiseNodes
        remarkNoisePrintedData ≠
      ridgeCoeffs (twoLayeredKernel gaussianRBF remarkNoiseWeight) remarkNoiseNodes 1
        (fun _ ↦ 1) := by
  intro heq
  have hK : IsUnit (kernelCollocMatrix
      (twoLayeredKernel gaussianRBF remarkNoiseWeight) remarkNoiseNodes).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp posDef_colloc_remarkNoise.isUnit
  have hmul := congr_arg
    (kernelCollocMatrix (twoLayeredKernel gaussianRBF remarkNoiseWeight) remarkNoiseNodes *ᵥ ·) heq
  rw [kernelCollocMatrix_mulVec_nodalCoeffs hK] at hmul
  exact mulVec_ridgeCoeffs_ne_remarkNoisePrintedData hmul.symm
/-- Evaluated on `unitCube 1` at `remarkNoiseNodes 0 = 0`, the two-layered nodal interpolant of
`remarkNoisePrintedData` disagrees with `ridgePredictor`. -/
theorem nodalInterpolant_remarkNoisePrintedData_ne_ridgePredictor :
    nodalInterpolant (twoLayeredKernel gaussianRBF remarkNoiseWeight) remarkNoiseNodes
        remarkNoisePrintedData (remarkNoiseNodes 0) ≠
      ridgePredictor (twoLayeredKernel gaussianRBF remarkNoiseWeight) remarkNoiseNodes 1
        (fun _ ↦ 1) (remarkNoiseNodes 0) := by
  have hK : IsUnit (kernelCollocMatrix
      (twoLayeredKernel gaussianRBF remarkNoiseWeight) remarkNoiseNodes).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp posDef_colloc_remarkNoise.isUnit
  have hR : IsUnit (ridgeMatrix (kernelCollocMatrix
      (twoLayeredKernel gaussianRBF remarkNoiseWeight) remarkNoiseNodes) 1).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp posDef_ridge_remarkNoise.isUnit
  rw [nodalInterpolant_eval_node hK, ← nodalInterpolant_smoothedData_eq_ridgePredictor hK hR,
    nodalInterpolant_eval_node hK, smoothedData_twoLayeredKernel_eq_mulVec_ridgeCoeffs hR]
  exact mulVec_ridgeCoeffs_zero_ne_printed.symm
end GaussianAndCounterexample

/-! ### 2. Non-Degenerate 2D Rotated Witness on `unitCube 2` -/

section RotatedWitness
/-- Explicit non-diagonal invertible $2 \times 2$ weight matrix
$S = \bigl(\begin{smallmatrix} 2 & 1 \\ -1 & 1 \end{smallmatrix}\bigr)$ inducing the rotated shape
matrix $\mathsf{\Theta} = S^{\intercal} S =
\bigl(\begin{smallmatrix} 5 & 1 \\ 1 & 2 \end{smallmatrix}\bigr)$. -/
def rotatedWitnessWeight : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    if i = 0 then (if j = 0 then 2 else 1) else (if j = 0 then -1 else 1)
/-- Definitional formula for `rotatedWitnessWeight`. -/
theorem rotatedWitnessWeight_def (i j : Fin 2) :
    rotatedWitnessWeight i j =
      if i = 0 then (if j = 0 then (2 : ℝ) else 1) else (if j = 0 then -1 else 1) := by rfl
/-- Exact determinant $\det S = 3$ of `rotatedWitnessWeight`. -/
theorem det_rotatedWitnessWeight : rotatedWitnessWeight.det = 3 := by
  rw [Matrix.det_fin_two]; simp [rotatedWitnessWeight_def]; norm_num
/-- Invertibility (`IsUnit S.det`) of `rotatedWitnessWeight`. -/
theorem isUnit_det_rotatedWitnessWeight : IsUnit rotatedWitnessWeight.det := by
  rw [det_rotatedWitnessWeight]; exact isUnit_iff_ne_zero.mpr (by norm_num)
/-- `rotatedWitnessWeight` is genuinely non-diagonal (`¬ S.IsDiag`). -/
theorem not_isDiag_rotatedWitnessWeight : ¬ rotatedWitnessWeight.IsDiag := by
  intro hdiag; have h01 : rotatedWitnessWeight 0 1 = 0 := hdiag (by decide)
  simp [rotatedWitnessWeight_def] at h01
/-- The induced shape matrix $S^{\intercal} S =
\bigl(\begin{smallmatrix} 5 & 1 \\ 1 & 2 \end{smallmatrix}\bigr)$ is genuinely non-diagonal. -/
theorem not_isDiag_shapeMatrix_rotatedWitnessWeight :
    ¬ (shapeMatrix rotatedWitnessWeight).IsDiag := by
  intro hdiag; have h01 : shapeMatrix rotatedWitnessWeight 0 1 = 0 := hdiag (by decide)
  rw [shapeMatrix_apply, Fin.sum_univ_two] at h01
  simp [rotatedWitnessWeight_def] at h01; norm_num at h01
/-- Exact closed-form eigenvalues $\lambda_0 = (7 + \sqrt{13}) / 2$ and
$\lambda_1 = (7 - \sqrt{13}) / 2$ of `shapeMatrix rotatedWitnessWeight`. -/
theorem shapeEigenvalues_rotatedWitnessWeight_eq :
    shapeEigenvalues rotatedWitnessWeight 0 = (7 + Real.sqrt 13) / 2 ∧
      shapeEigenvalues rotatedWitnessWeight 1 = (7 - Real.sqrt 13) / 2 := by
  let lam := shapeEigenvalues rotatedWitnessWeight
  have hle : lam 1 ≤ lam 0 :=
    antitone_shapeEigenvalues rotatedWitnessWeight (by decide : (0 : Fin 2) ≤ 1)
  have hsum : lam 0 + lam 1 = 7 := by
    have htr := sum_shapeEigenvalues rotatedWitnessWeight
    rw [Fin.sum_univ_two, Matrix.trace, Fin.sum_univ_two, Matrix.diag_apply, Matrix.diag_apply,
      shapeMatrix_apply, shapeMatrix_apply, Fin.sum_univ_two, Fin.sum_univ_two] at htr
    simpa [lam, rotatedWitnessWeight_def] using
      (htr.trans (by simp [rotatedWitnessWeight_def]; norm_num))
  have hprod : lam 0 * lam 1 = 9 := by
    have hdet := prod_shapeEigenvalues rotatedWitnessWeight
    rw [Fin.prod_univ_two, det_shapeMatrix, det_rotatedWitnessWeight] at hdet
    simpa [lam] using (hdet.trans (by norm_num))
  have hdiff_sq : (lam 0 - lam 1) ^ 2 = 13 := by
    calc (lam 0 - lam 1) ^ 2 = (lam 0 + lam 1) ^ 2 - 4 * (lam 0 * lam 1) := by ring
      _ = 7 ^ 2 - 4 * 9 := by rw [hsum, hprod]
      _ = 13 := by norm_num
  have hdiff : lam 0 - lam 1 = Real.sqrt 13 := by
    rw [← Real.sqrt_sq (sub_nonneg.mpr hle), hdiff_sq]
  exact ⟨by linarith, by linarith⟩
/-- Strict eigenvalue separation $\lambda_0 > \lambda_1 > 0$ for `rotatedWitnessWeight`. -/
theorem shapeEigenvalues_rotatedWitnessWeight_strictAnti :
    0 < shapeEigenvalues rotatedWitnessWeight 1 ∧
      shapeEigenvalues rotatedWitnessWeight 1 < shapeEigenvalues rotatedWitnessWeight 0 := by
  refine ⟨shapeEigenvalues_pos_of_isUnit_det isUnit_det_rotatedWitnessWeight 1, ?_⟩
  obtain ⟨h0, h1⟩ := shapeEigenvalues_rotatedWitnessWeight_eq
  linarith [Real.sqrt_pos.mpr (by norm_num : (0 : ℝ) < 13)]
/-- Three distinct interpolation nodes $(0, 0), (1, 0), (0, 1) \in [0, 1]^2$ on `unitCube 2`. -/
def rotatedWitnessNodes : Fin 3 → EuclideanSpace ℝ (Fin 2)
  | 0 => 0
  | 1 => EuclideanSpace.single 0 1
  | 2 => EuclideanSpace.single 1 1
/-- Definitional characterization of `rotatedWitnessNodes`. -/
theorem rotatedWitnessNodes_def :
    rotatedWitnessNodes 0 = 0 ∧ rotatedWitnessNodes 1 = EuclideanSpace.single 0 1 ∧
      rotatedWitnessNodes 2 = EuclideanSpace.single 1 1 := by exact ⟨rfl, rfl, rfl⟩
/-- Every node in `rotatedWitnessNodes` belongs to `unitCube 2`. -/
theorem rotatedWitnessNodes_mem_unitCube (i : Fin 3) :
    rotatedWitnessNodes i ∈ unitCube 2 := by
  fin_cases i
  · exact zero_mem_unitCube 2
  · rw [mem_unitCube_iff]; intro j; fin_cases j <;> simp [rotatedWitnessNodes]
  · rw [mem_unitCube_iff]; intro j; fin_cases j <;> simp [rotatedWitnessNodes]
/-- Pairwise distinctness (`Function.Injective`) of `rotatedWitnessNodes`. -/
theorem injective_rotatedWitnessNodes : Function.Injective rotatedWitnessNodes := by
  intro i j hij; fin_cases i <;> fin_cases j <;> first | rfl | (
    exfalso; have h0 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hij
    have h1 := congr_arg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hij
    simp [rotatedWitnessNodes] at h0 h1)
/-- Strict positive definiteness of the two-layered Gaussian collocation matrix for the rotated 2D
witness on `unitCube 2`. -/
theorem posDef_colloc_rotatedWitness :
    (kernelCollocMatrix (twoLayeredKernel gaussianRBF rotatedWitnessWeight)
      rotatedWitnessNodes).PosDef :=
  posDef_kernelCollocMatrix (posDef_twoLayeredKernel_gaussianRBF isUnit_det_rotatedWitnessWeight)
    injective_rotatedWitnessNodes
/-- The rank-1 reduced 2L-FUSE feature map preserves pairwise distinctness of `rotatedWitnessNodes`
because the leading eigenvector of $\bigl(\begin{smallmatrix} 5 & 1 \\ 1 & 2 \end{smallmatrix}
\bigr)$ has strictly distinct nonzero coordinates. -/
theorem injective_reducedFeatureMap_rotatedWitnessNodes :
    Function.Injective
      (reducedFeatureMap (Nat.le_succ 1) (shapeEigenbasisMatrix rotatedWitnessWeight)
        (shapeEigenvalues rotatedWitnessWeight) ∘ rotatedWitnessNodes) := by
  let V := shapeEigenbasisMatrix rotatedWitnessWeight
  let lam := shapeEigenvalues rotatedWitnessWeight
  have heig : 5 * V 0 0 + V 1 0 = lam 0 * V 0 0 := by
    have h := congr_fun (shapeMatrix_mulVec_shapeEigenbasisMatrix_col rotatedWitnessWeight 0) 0
    simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, shapeMatrix_apply,
      rotatedWitnessWeight_def, Pi.smul_apply, smul_eq_mul] at h
    norm_num at h; linarith
  have hunit : V 0 0 ^ 2 + V 1 0 ^ 2 = 1 := by
    have h := congr_arg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0)
      (transpose_mul_shapeEigenbasisMatrix rotatedWitnessWeight)
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, Matrix.one_apply_eq] at h
    nlinarith
  have hlam0 : lam 0 = (7 + Real.sqrt 13) / 2 := shapeEigenvalues_rotatedWitnessWeight_eq.1
  have hsqrt_gt : (3 : ℝ) < Real.sqrt 13 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hsqrt_lt : Real.sqrt 13 < 4 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hv1_eq : V 1 0 = (lam 0 - 5) * V 0 0 := by linarith
  have hv0_ne : V 0 0 ≠ 0 := by intro h0; rw [h0, mul_zero] at hv1_eq; nlinarith
  have hv1_ne : V 1 0 ≠ 0 := by rw [hv1_eq]; exact mul_ne_zero (by linarith) hv0_ne
  have hv_ne : V 0 0 ≠ V 1 0 := by
    intro heq; rw [hv1_eq] at heq
    have : (lam 0 - 6) * V 0 0 = 0 := by linarith
    rcases mul_eq_zero.mp this with h | h <;> [linarith; exact hv0_ne h]
  have hrt_pos : 0 < Real.sqrt (lam 0) := Real.sqrt_pos.mpr (by linarith)
  have hmap0 : reducedFeatureMap (Nat.le_succ 1) V lam (rotatedWitnessNodes 0) 0 = 0 := by
    simp [rotatedWitnessNodes_def.1]
  have hmap1 : reducedFeatureMap (Nat.le_succ 1) V lam (rotatedWitnessNodes 1) 0 =
      Real.sqrt (lam 0) * V 0 0 := by
    rw [reducedFeatureMap_one_apply_zero, Fin.sum_univ_two]; simp [rotatedWitnessNodes_def.2.1]
  have hmap2 : reducedFeatureMap (Nat.le_succ 1) V lam (rotatedWitnessNodes 2) 0 =
      Real.sqrt (lam 0) * V 1 0 := by
    rw [reducedFeatureMap_one_apply_zero, Fin.sum_univ_two]; simp [rotatedWitnessNodes_def.2.2]
  have h01 : reducedFeatureMap (Nat.le_succ 1) V lam (rotatedWitnessNodes 0) 0 ≠
      reducedFeatureMap (Nat.le_succ 1) V lam (rotatedWitnessNodes 1) 0 := by
    rw [hmap0, hmap1]; exact (mul_ne_zero hrt_pos.ne' hv0_ne).symm
  have h02 : reducedFeatureMap (Nat.le_succ 1) V lam (rotatedWitnessNodes 0) 0 ≠
      reducedFeatureMap (Nat.le_succ 1) V lam (rotatedWitnessNodes 2) 0 := by
    rw [hmap0, hmap2]; exact (mul_ne_zero hrt_pos.ne' hv1_ne).symm
  have h12 : reducedFeatureMap (Nat.le_succ 1) V lam (rotatedWitnessNodes 1) 0 ≠
      reducedFeatureMap (Nat.le_succ 1) V lam (rotatedWitnessNodes 2) 0 := by
    rw [hmap1, hmap2]; exact fun h ↦ hv_ne (mul_left_cancel₀ hrt_pos.ne' h)
  intro i j hij
  have h0 := congr_arg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hij
  match i, j with
  | 0, 0 | 1, 1 | 2, 2 => rfl
  | 0, 1 => exact absurd h0 h01
  | 0, 2 => exact absurd h0 h02
  | 1, 0 => exact absurd h0.symm h01
  | 1, 2 => exact absurd h0 h12
  | 2, 0 => exact absurd h0.symm h02
  | 2, 1 => exact absurd h0.symm h12
/-- Strict positive definiteness of the rank-1 truncated Gaussian collocation matrix on
`rotatedWitnessNodes`. -/
theorem posDef_colloc_truncated_rotatedWitness :
    (kernelCollocMatrix (twoLayeredKernel gaussianRBF (truncatedShapeFactor 1
      (shapeEigenbasisMatrix rotatedWitnessWeight) (shapeEigenvalues rotatedWitnessWeight)))
      rotatedWitnessNodes).PosDef := by
  have hK : kernelCollocMatrix (twoLayeredKernel gaussianRBF (truncatedShapeFactor 1
      (shapeEigenbasisMatrix rotatedWitnessWeight) (shapeEigenvalues rotatedWitnessWeight)))
      rotatedWitnessNodes = kernelCollocMatrix (isotropicKernel gaussianRBF 1)
      (reducedFeatureMap (Nat.le_succ 1) (shapeEigenbasisMatrix rotatedWitnessWeight)
        (shapeEigenvalues rotatedWitnessWeight) ∘ rotatedWitnessNodes) :=
    kernelCollocMatrix_congr fun i j ↦
      twoLayeredKernel_truncatedShapeFactor_eq_reducedFeatureMap gaussianRBF (Nat.le_succ 1) _
        (fun k ↦ shapeEigenvalues_nonneg rotatedWitnessWeight (Fin.castLE (Nat.le_succ 1) k))
        (rotatedWitnessNodes i) (rotatedWitnessNodes j)
  rw [hK]
  exact posDef_kernelCollocMatrix (posDef_isotropicKernel_gaussianRBF one_ne_zero)
    injective_reducedFeatureMap_rotatedWitnessNodes
/-- Exact rank-1 nodal interpolation on `rotatedWitnessNodes` for the truncated Gaussian kernel. -/
theorem nodalInterpolant_truncated_rotatedWitness_eval_node (fVec : Fin 3 → ℝ) (j : Fin 3) :
    nodalInterpolant (twoLayeredKernel gaussianRBF (truncatedShapeFactor 1
      (shapeEigenbasisMatrix rotatedWitnessWeight) (shapeEigenvalues rotatedWitnessWeight)))
      rotatedWitnessNodes fVec (rotatedWitnessNodes j) = fVec j :=
  nodalInterpolant_eval_node
    ((Matrix.isUnit_iff_isUnit_det _).mp posDef_colloc_truncated_rotatedWitness.isUnit) fVec j
/-- End-to-end instantiation on `unitCube 2` with the non-diagonal rotated matrix
`rotatedWitnessWeight` and smooth strictly positive-definite Gaussian kernel: exact nodal
interpolation, injectivity of spectrally mapped nodes, mapped isotropic interpolant equivalence,
and rank-`p = 1` 2L-FUSE reduction (both nodal and ridge) to `Fin 1`. -/
theorem rotatedWitness_spectral_and_rankOne_reduction (reg : ℝ) (fVec : Fin 3 → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    (∀ j : Fin 3, nodalInterpolant (twoLayeredKernel gaussianRBF rotatedWitnessWeight)
      rotatedWitnessNodes fVec (rotatedWitnessNodes j) = fVec j) ∧
    Function.Injective (spectralFeatureMap (shapeEigenbasisMatrix rotatedWitnessWeight)
      (shapeEigenvalues rotatedWitnessWeight) ∘ rotatedWitnessNodes) ∧
    (nodalInterpolant (twoLayeredKernel gaussianRBF rotatedWitnessWeight)
        rotatedWitnessNodes fVec z =
      nodalInterpolant (isotropicKernel gaussianRBF 1)
        (spectralFeatureMap (shapeEigenbasisMatrix rotatedWitnessWeight)
          (shapeEigenvalues rotatedWitnessWeight) ∘ rotatedWitnessNodes) fVec
        (spectralFeatureMap (shapeEigenbasisMatrix rotatedWitnessWeight)
          (shapeEigenvalues rotatedWitnessWeight) z)) ∧
    (nodalInterpolant (twoLayeredKernel gaussianRBF (truncatedShapeFactor 1
        (shapeEigenbasisMatrix rotatedWitnessWeight) (shapeEigenvalues rotatedWitnessWeight)))
        rotatedWitnessNodes fVec z =
      nodalInterpolant (isotropicKernel gaussianRBF 1)
        (reducedFeatureMap (Nat.le_succ 1) (shapeEigenbasisMatrix rotatedWitnessWeight)
          (shapeEigenvalues rotatedWitnessWeight) ∘ rotatedWitnessNodes) fVec
        (reducedFeatureMap (Nat.le_succ 1) (shapeEigenbasisMatrix rotatedWitnessWeight)
          (shapeEigenvalues rotatedWitnessWeight) z)) ∧
    (ridgePredictor (twoLayeredKernel gaussianRBF (truncatedShapeFactor 1
        (shapeEigenbasisMatrix rotatedWitnessWeight) (shapeEigenvalues rotatedWitnessWeight)))
        rotatedWitnessNodes reg fVec z =
      ridgePredictor (isotropicKernel gaussianRBF 1)
        (reducedFeatureMap (Nat.le_succ 1) (shapeEigenbasisMatrix rotatedWitnessWeight)
          (shapeEigenvalues rotatedWitnessWeight) ∘ rotatedWitnessNodes) reg fVec
        (reducedFeatureMap (Nat.le_succ 1) (shapeEigenbasisMatrix rotatedWitnessWeight)
          (shapeEigenvalues rotatedWitnessWeight) z)) ∧
    (∀ i : Fin 3, reducedFeatureMap (Nat.le_succ 1) (shapeEigenbasisMatrix rotatedWitnessWeight)
        (shapeEigenvalues rotatedWitnessWeight) (rotatedWitnessNodes i) 0 =
      ∑ j : Fin 2, Real.sqrt (shapeEigenvalues rotatedWitnessWeight 0) *
        shapeEigenbasisMatrix rotatedWitnessWeight j 0 * rotatedWitnessNodes i j) := by
  have hK : IsUnit (kernelCollocMatrix
      (twoLayeredKernel gaussianRBF rotatedWitnessWeight) rotatedWitnessNodes).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp posDef_colloc_rotatedWitness.isUnit
  refine ⟨fun j ↦ nodalInterpolant_eval_node hK fVec j,
    (injective_spectralFeatureMap_shapeEigen_comp_iff isUnit_det_rotatedWitnessWeight
      rotatedWitnessNodes).mpr injective_rotatedWitnessNodes,
    nodalInterpolant_twoLayeredKernel_eq_shapeEigen gaussianRBF rotatedWitnessWeight _ fVec z,
    nodalInterpolant_truncatedShapeFactor_shapeEigen gaussianRBF (Nat.le_succ 1) _ _ fVec z,
    ridgePredictor_truncatedShapeFactor_shapeEigen gaussianRBF (Nat.le_succ 1) _ _ reg fVec z,
    fun i ↦ reducedFeatureMap_one_apply_zero (Nat.le_succ 1) _ _ (rotatedWitnessNodes i)⟩
end RotatedWitness

/-! ### 3. Non-Degenerate Diagonal Feature-Discarding Witness on `unitCube 2` -/

section DiagonalWitness
/-- Diagonal weight vector `w = ![2, 0]` for the 2D-to-1D feature-discarding witness. -/
def diagonalWitnessWeight : Fin 2 → ℝ := ![2, 0]
theorem diagonalWitnessWeight_def : diagonalWitnessWeight = ![2, 0] := by rfl
/-- Two distinct nodes `(0, 0)` and `(1, 1/2)` in `unitCube 2` with nonzero discarded second
coordinate on node `1`. -/
def diagonalWitnessNodes : Fin 2 → EuclideanSpace ℝ (Fin 2) :=
  fun i ↦ if i = 0 then 0 else WithLp.toLp 2 ![(1 : ℝ), (1 / 2 : ℝ)]
theorem diagonalWitnessNodes_def (i : Fin 2) :
    diagonalWitnessNodes i = if i = 0 then 0 else WithLp.toLp 2 ![(1 : ℝ), (1 / 2 : ℝ)] := by rfl
/-- Non-degenerate diagonal feature-discarding witness on `unitCube 2` (`d = 2`, `p = 1`,
`w = ![2, 0]`, `gaussianRBF`): unit-cube membership, distinctness of projected nodes, strict
positive definiteness of the reduced collocation matrix, exact diagonal eigenvalue recovery, and
exact nodal/ridge reduction to `Fin 1`. -/
theorem diagonalWitness_feature_discarding (reg : ℝ) (fVec : Fin 2 → ℝ)
    (z : EuclideanSpace ℝ (Fin 2)) :
    (∀ i : Fin 2, diagonalWitnessNodes i ∈ unitCube 2) ∧
    Function.Injective (coordPrefixProj (Nat.le_succ 1) ∘ diagonalWitnessNodes) ∧
    (kernelCollocMatrix (twoLayeredKernel gaussianRBF (Matrix.diagonal
      fun k : Fin 1 ↦ diagonalWitnessWeight (Fin.castLE (Nat.le_succ 1) k)))
      (coordPrefixProj (Nat.le_succ 1) ∘ diagonalWitnessNodes)).PosDef ∧
    (∀ k : Fin 2, shapeEigenvalues (Matrix.diagonal diagonalWitnessWeight) k =
      (diagonalWitnessWeight k) ^ 2) ∧
    (nodalInterpolant (twoLayeredKernel gaussianRBF (Matrix.diagonal diagonalWitnessWeight))
        diagonalWitnessNodes fVec z =
      nodalInterpolant (twoLayeredKernel gaussianRBF (Matrix.diagonal
          fun k : Fin 1 ↦ diagonalWitnessWeight (Fin.castLE (Nat.le_succ 1) k)))
        (coordPrefixProj (Nat.le_succ 1) ∘ diagonalWitnessNodes) fVec
        (coordPrefixProj (Nat.le_succ 1) z)) ∧
    (ridgePredictor (twoLayeredKernel gaussianRBF (Matrix.diagonal diagonalWitnessWeight))
        diagonalWitnessNodes reg fVec z =
      ridgePredictor (twoLayeredKernel gaussianRBF (Matrix.diagonal
          fun k : Fin 1 ↦ diagonalWitnessWeight (Fin.castLE (Nat.le_succ 1) k)))
        (coordPrefixProj (Nat.le_succ 1) ∘ diagonalWitnessNodes) reg fVec
        (coordPrefixProj (Nat.le_succ 1) z)) := by
  have hmem : ∀ i : Fin 2, diagonalWitnessNodes i ∈ unitCube 2 := by
    intro i; fin_cases i
    · simp [diagonalWitnessNodes]
    · rw [mem_unitCube_iff]; intro j; fin_cases j <;> simp [diagonalWitnessNodes]; norm_num
  have hinj : Function.Injective (coordPrefixProj (Nat.le_succ 1) ∘ diagonalWitnessNodes) := by
    intro i j hij
    have h0 := congr_arg (fun u : EuclideanSpace ℝ (Fin 1) ↦ u 0) hij
    fin_cases i <;> fin_cases j <;> first | rfl | (
      exfalso; simp [diagonalWitnessNodes, coordPrefixProj_apply] at h0)
  have hdet : IsUnit (Matrix.diagonal
      fun k : Fin 1 ↦ diagonalWitnessWeight (Fin.castLE (Nat.le_succ 1) k)).det := by
    rw [Matrix.det_diagonal, Fin.prod_univ_one]
    exact isUnit_iff_ne_zero.mpr (by simp [diagonalWitnessWeight])
  have hw_zero : ∀ i : Fin 2, 1 ≤ i.1 → diagonalWitnessWeight i = 0 := by
    intro i hi; fin_cases i
    · simp at hi
    · rfl
  have hw_anti : Antitone fun k : Fin 2 ↦ (diagonalWitnessWeight k) ^ 2 := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [diagonalWitnessWeight] at hij ⊢
  exact ⟨hmem, hinj, posDef_kernelCollocMatrix (posDef_twoLayeredKernel_gaussianRBF hdet) hinj,
    fun k ↦ shapeEigenvalues_diagonal_of_antitone hw_anti k,
    nodalInterpolant_diagonal_eq_coordPrefixProj gaussianRBF (Nat.le_succ 1) hw_zero _ fVec z,
    ridgePredictor_diagonal_eq_coordPrefixProj gaussianRBF (Nat.le_succ 1) hw_zero _ reg fVec z⟩
end DiagonalWitness

end Papers.arxiv_2509_07806
