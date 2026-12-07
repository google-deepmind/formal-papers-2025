module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Malte Londschien, "The exact distribution
   of the conditional likelihood-ratio test in instrumental variables regression",
   arXiv:2509.04144 (v2), https://arxiv.org/abs/2509.04144. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_04144.WeakIVModel

import PaperLib.Probability.CentralLimitTheorem.MatrixSlutsky
import Mathlib.MeasureTheory.Measure.Portmanteau
import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.Topology.Order.LiminfLimsup
import TauCeti.Analysis.Matrix.MeasurableSpace
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Consistency of Nuisance Parameter Estimators under Weak Instruments

Convergence in probability of the degrees-of-freedom-adjusted error variance estimator `σ̂²`,
standard deviation estimator `σ̂`, first-stage projection coefficient vector `γ̂`, and
residualized reduced-form covariance matrix estimator `Ω̂̃_{V_X}` from Malte Londschien, *The
exact distribution of the conditional likelihood-ratio test in instrumental variables regression*
(`arXiv:2509.04144v2`, `main.tex:188-191`).

## Main declarations & source correspondence (`main.tex`)

- `main.tex:188-191`: `tendstoInMeasure_hatSigmaSq`, `tendstoInMeasure_sigmaHat`,
  `tendstoInMeasure_hatGamma`, `tendstoInMeasure_hatTildeOmegaVX`.
-/

public section

open Filter Finset Matrix MeasureTheory ProbabilityTheory Real Set Topology WithLp
open scoped ENNReal MatrixOrder Matrix.Norms.L2Operator NNReal RealInnerProductSpace

namespace Papers.arxiv_2509_04144

noncomputable section

universe u

private lemma annihilatorMat_mul_self_of_posDef {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ}
    (hZ : (Zᵀ * Z).PosDef) : annihilatorMat Z * Z = 0 := by
  rw [annihilatorMat_def, projMat_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc,
    Matrix.mul_assoc, Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hZ.isUnit),
    Matrix.mul_one, sub_self]

private lemma dotProduct_annihilatorMat_eq {n k : ℕ} {Z : Matrix (Fin n) (Fin k) ℝ}
    (hZ : (Zᵀ * Z).PosDef) (u v : Fin n → ℝ) :
    u ⬝ᵥ (annihilatorMat Z).mulVec v =
      u ⬝ᵥ v - (((CFC.sqrt (Zᵀ * Z))⁻¹ * Zᵀ).mulVec u) ⬝ᵥ
        (((CFC.sqrt (Zᵀ * Z))⁻¹ * Zᵀ).mulVec v) := by
  have hsq : ((CFC.sqrt (Zᵀ * Z))⁻¹)ᵀ * (CFC.sqrt (Zᵀ * Z))⁻¹ = (Zᵀ * Z)⁻¹ := by
    rw [hZ.inv_cfc_sqrt_transpose]
    simpa only [hZ.inv_cfc_sqrt_transpose] using hZ.inv_cfc_sqrt_mul_transpose
  have hproj : ((CFC.sqrt (Zᵀ * Z))⁻¹ * Zᵀ)ᵀ * ((CFC.sqrt (Zᵀ * Z))⁻¹ * Zᵀ) = projMat Z := by
    rw [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.mul_assoc,
      ← Matrix.mul_assoc ((CFC.sqrt (Zᵀ * Z))⁻¹ᵀ), hsq, ← Matrix.mul_assoc, projMat_def]
  rw [annihilatorMat_def, Matrix.sub_mulVec, Matrix.one_mulVec, dotProduct_sub, ← hproj,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
    Matrix.transpose_transpose]

private lemma inv_sqrt_n_smul_psi_tendstoInMeasure_zero {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) :
    TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦ (1 / Real.sqrt (M.n N)) • M.vecPsi N (ω N)) atTop (fun _ ↦ 0) := by
  let P_inf := Measure.infinitePi M.P
  let μ0 := ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ ((Unit ⊕ Fin m) × Fin k))
    (Matrix.kronecker A.Omega (1 : Matrix (Fin k) (Fin k) ℝ))
  have hvec_d : TendstoInDistribution (fun N (ω : ∀ N, M.Ω N) ↦ M.vecPsi N (ω N)) atTop id
      (fun _ ↦ P_inf) μ0 :=
    tendstoInDistribution_infinitePi_of M
      ⟨aemeasurable_vecPsi M, A.htendsto_vecPsi.aemeasurable_limit, A.htendsto_vecPsi.tendsto⟩
  have hsc : Tendsto (fun N ↦ 1 / Real.sqrt (M.n N)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp M.hn_tendsto))
  have hslutsky := hvec_d.continuous_comp_prodMk_of_tendstoInMeasure_const
    (g := fun q : EuclideanSpace ℝ ((Unit ⊕ Fin m) × Fin k) × ℝ ↦ q.2 • q.1)
    (continuous_snd.smul continuous_fst)
    (tendstoInMeasure_const_real hsc) (fun _ ↦ aemeasurable_const)
  rw [tendstoInMeasure_iff_measureReal_norm]; intro ε hε
  have hclosed : IsClosed {x : EuclideanSpace ℝ ((Unit ⊕ Fin m) × Fin k) | ε ≤ ‖x‖} :=
    isClosed_le continuous_const continuous_norm
  have hlimsup := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto hslutsky.tendsto hclosed
  simp only [ProbabilityMeasure.coe_mk] at hlimsup
  have hmap0 : Measure.map
      (fun ω : EuclideanSpace ℝ ((Unit ⊕ Fin m) × Fin k) ↦
        (id ω, (0 : ℝ)).2 • (id ω, (0 : ℝ)).1) μ0 =
      Measure.dirac 0 := by simp [Measure.map_const]
  rw [hmap0, Measure.dirac_apply' _ hclosed.measurableSet] at hlimsup
  simp only [Set.indicator_apply, Set.mem_ofPred_eq, norm_zero, not_le.mpr hε, ↓reduceIte]
    at hlimsup
  have hlim_enn : Tendsto
      (fun N ↦ (P_inf.map (fun ω : ∀ N, M.Ω N ↦
        (1 / Real.sqrt (M.n N)) • M.vecPsi N (ω N))) {x | ε ≤ ‖x‖}) atTop (𝓝 0) :=
    tendsto_of_le_liminf_of_limsup_le zero_le hlimsup
  have hmap_eq (N : ℕ) :
      P_inf {ω : ∀ N, M.Ω N | ε ≤ ‖(1 / Real.sqrt (M.n N)) • M.vecPsi N (ω N)‖} =
      (P_inf.map (fun ω : ∀ N, M.Ω N ↦ (1 / Real.sqrt (M.n N)) • M.vecPsi N (ω N)))
        {x | ε ≤ ‖x‖} :=
    (Measure.map_apply_of_aemeasurable
      (f := fun ω : ∀ N, M.Ω N ↦ (1 / Real.sqrt (M.n N)) • M.vecPsi N (ω N))
      ((aemeasurable_eval_inf M (aemeasurable_vecPsi M) N).const_smul (1 / Real.sqrt (M.n N)))
      hclosed.measurableSet).symm
  have hreal : Tendsto (fun N ↦
      ((P_inf.map (fun ω : ∀ N, M.Ω N ↦
        (1 / Real.sqrt (M.n N)) • M.vecPsi N (ω N))) {x | ε ≤ ‖x‖}).toReal)
      atTop (𝓝 0) := by
    simpa only [Function.comp_def, ENNReal.toReal_zero] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hlim_enn
  refine hreal.congr fun N ↦ ?_
  simp only [Measure.real, sub_zero]
  exact congrArg ENNReal.toReal (hmap_eq N).symm

private lemma tendstoInMeasure_inv_n_psi_inner {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) (idx1 idx2 : Unit ⊕ Fin m) :
    TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦
        (1 / (M.n N : ℝ)) *
          ((fun r : Fin k ↦ M.psiMat N (ω N) r idx1) ⬝ᵥ
            (fun r : Fin k ↦ M.psiMat N (ω N) r idx2)))
      atTop (fun _ ↦ 0) := by
  let f : ℕ → (∀ N, M.Ω N) → EuclideanSpace ℝ ((Unit ⊕ Fin m) × Fin k) :=
    fun N ω ↦ (1 / Real.sqrt (M.n N)) • M.vecPsi N (ω N)
  let φ : EuclideanSpace ℝ ((Unit ⊕ Fin m) × Fin k) → ℝ :=
    fun v ↦ ∑ r : Fin k, v.ofLp (idx1, r) * v.ofLp (idx2, r)
  have hcont : Continuous φ :=
    continuous_finsetSum Finset.univ fun r _ ↦
      ((continuous_apply (idx1, r)).comp (PiLp.continuous_ofLp 2 _)).mul
        ((continuous_apply (idx2, r)).comp (PiLp.continuous_ofLp 2 _))
  have h1 := tendstoInMeasure_comp_continuousAt_const
    (E := EuclideanSpace ℝ ((Unit ⊕ Fin m) × Fin k)) (F := ℝ)
    (f := f) (c := (0 : EuclideanSpace ℝ ((Unit ⊕ Fin m) × Fin k))) (φ := φ)
    (fun N ↦ ((aemeasurable_eval_inf M (aemeasurable_vecPsi M) N).const_smul
      (1 / Real.sqrt (M.n N))).aestronglyMeasurable)
    (inv_sqrt_n_smul_psi_tendstoInMeasure_zero A) hcont.measurable hcont.continuousAt
  refine h1.congr' (Eventually.of_forall fun N ↦ ae_of_all _ fun ω ↦ ?_)
    (ae_of_all _ fun _ ↦ by simp [φ])
  simp only [f, φ, WeakIVModel.vecPsi_def, WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul,
    dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  have hsq : (1 / Real.sqrt (M.n N)) * (1 / Real.sqrt (M.n N)) = 1 / (M.n N : ℝ) := by
    rw [← sq, one_div, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _), one_div]
  calc ((1 / Real.sqrt (M.n N)) * M.psiMat N (ω N) r idx1) *
        ((1 / Real.sqrt (M.n N)) * M.psiMat N (ω N) r idx2)
      = ((1 / Real.sqrt (M.n N)) * (1 / Real.sqrt (M.n N))) *
          (M.psiMat N (ω N) r idx1 * M.psiMat N (ω N) r idx2) := by ring
    _ = (1 / (M.n N : ℝ)) * (M.psiMat N (ω N) r idx1 * M.psiMat N (ω N) r idx2) := by rw [hsq]

private lemma aemeasurable_inv_n_annihilator_dot {k m : ℕ} (M : WeakIVModel.{u} k m)
    {u v : ∀ N, M.Ω N → (Fin (M.n N) → ℝ)} (hu : ∀ N, AEMeasurable (u N) (M.P N))
    (hv : ∀ N, AEMeasurable (v N) (M.P N)) (N : ℕ) :
    AEMeasurable (fun x : M.Ω N ↦
      (1 / (M.n N : ℝ)) * (u N x ⬝ᵥ (annihilatorMat (M.Z N x)).mulVec (v N x))) (M.P N) :=
  (aemeasurable_dotProduct (hu N) (aemeasurable_mulVec (aemeasurable_annihilatorMat M N) (hv N))
    ).const_mul _

private lemma tendstoInMeasure_inv_n_annihilator_dot {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) {u v : ∀ N, M.Ω N → (Fin (M.n N) → ℝ)}
    {wu : ∀ N, M.Ω N → (Fin k → ℝ)} {wv : ∀ N, M.Ω N → (Fin k → ℝ)} {c : ℝ}
    (hu_meas : ∀ N, AEMeasurable (u N) (M.P N)) (hv_meas : ∀ N, AEMeasurable (v N) (M.P N))
    (hwu_eq : ∀ N x, wu N x = ((CFC.sqrt ((M.Z N x)ᵀ * M.Z N x))⁻¹ * (M.Z N x)ᵀ).mulVec (u N x))
    (hwv_eq : ∀ N x, wv N x = ((CFC.sqrt ((M.Z N x)ᵀ * M.Z N x))⁻¹ * (M.Z N x)ᵀ).mulVec (v N x))
    (huv_lim : TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦ (1 / (M.n N : ℝ)) * (u N (ω N) ⬝ᵥ v N (ω N))) atTop (fun _ ↦ c))
    (hw_lim : TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦ (1 / (M.n N : ℝ)) * (wu N (ω N) ⬝ᵥ wv N (ω N))) atTop (fun _ ↦ 0)) :
    TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦
        (1 / (M.n N : ℝ)) * (u N (ω N) ⬝ᵥ (annihilatorMat (M.Z N (ω N))).mulVec (v N (ω N))))
      atTop (fun _ ↦ c) := by
  have hwu_meas (N : ℕ) : AEMeasurable (wu N) (M.P N) := by
    rw [show wu N = fun x ↦ ((CFC.sqrt ((M.Z N x)ᵀ * M.Z N x))⁻¹ * (M.Z N x)ᵀ).mulVec (u N x) from
      funext (hwu_eq N)]
    exact aemeasurable_mulVec (aemeasurable_whitenLeft M N) (hu_meas N)
  have hwv_meas (N : ℕ) : AEMeasurable (wv N) (M.P N) := by
    rw [show wv N = fun x ↦ ((CFC.sqrt ((M.Z N x)ᵀ * M.Z N x))⁻¹ * (M.Z N x)ᵀ).mulVec (v N x) from
      funext (hwv_eq N)]
    exact aemeasurable_mulVec (aemeasurable_whitenLeft M N) (hv_meas N)
  have huv_m (N : ℕ) : AEMeasurable
      (fun x : M.Ω N ↦ (1 / (M.n N : ℝ)) * (u N x ⬝ᵥ v N x)) (M.P N) :=
    (aemeasurable_dotProduct (hu_meas N) (hv_meas N)).const_mul _
  have hw_m (N : ℕ) : AEMeasurable
      (fun x : M.Ω N ↦ (1 / (M.n N : ℝ)) * (wu N x ⬝ᵥ wv N x)) (M.P N) :=
    (aemeasurable_dotProduct (hwu_meas N) (hwv_meas N)).const_mul _
  have hdiff := tendstoInMeasure_sub_real
    (aemeasurable_eval_inf M huv_m) (aemeasurable_eval_inf M hw_m) huv_lim hw_lim
  rw [sub_zero] at hdiff
  refine tendstoInMeasure_of_eq_on_posDef_gram A
    (f := fun N x ↦ (1 / (M.n N : ℝ)) * (u N x ⬝ᵥ (annihilatorMat (M.Z N x)).mulVec (v N x)))
    (g := fun N x ↦ (1 / (M.n N : ℝ)) * (u N x ⬝ᵥ v N x) -
      (1 / (M.n N : ℝ)) * (wu N x ⬝ᵥ wv N x))
    (aemeasurable_inv_n_annihilator_dot M hu_meas hv_meas) (fun N ↦ (huv_m N).sub (hw_m N))
    hdiff (Eventually.of_forall fun N x hZ ↦ ?_)
  rw [dotProduct_annihilatorMat_eq hZ, hwu_eq N x, hwv_eq N x, mul_sub]

private lemma annihilatorMat_mulVec_X_col_of_posDef {k m : ℕ} (M : WeakIVModel.{u} k m)
    {N : ℕ} {x : M.Ω N} (hZ : ((M.Z N x)ᵀ * M.Z N x).PosDef) (j : Fin m) :
    (annihilatorMat (M.Z N x)).mulVec ((M.X N x).col j) =
      (annihilatorMat (M.Z N x)).mulVec ((M.V_X N x).col j) := by
  have hcol : (M.X N x).col j =
      (M.Z N x).mulVec ((1 / Real.sqrt (M.n N)) • M.Pi0.col j) + (M.V_X N x).col j := by
    ext i
    simp [WeakIVModel.X_def, Matrix.mul_apply, Matrix.mulVec, dotProduct, smul_eq_mul,
      Finset.mul_sum, add_comm, mul_left_comm]
  rw [hcol, Matrix.mulVec_add, Matrix.mulVec_mulVec, annihilatorMat_mul_self_of_posDef hZ,
    Matrix.zero_mulVec, zero_add]

private lemma tendstoInMeasure_inv_n_eps_annihilator_VX_col {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) (j : Fin m) :
    TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦
        (1 / (M.n N : ℝ)) *
          ((M.eps N (ω N)) ⬝ᵥ (annihilatorMat (M.Z N (ω N))).mulVec ((M.V_X N (ω N)).col j)))
      atTop (fun _ ↦ A.omegaEpsVX j) :=
  tendstoInMeasure_inv_n_annihilator_dot A
    (u := fun N x ↦ M.eps N x) (v := fun N x ↦ (M.V_X N x).col j)
    (wu := fun N x ↦ M.psiEps N x) (wv := fun N x ↦ (M.psiVX N x).col j)
    M.heps_meas (fun N ↦ aemeasurable_matrix_col (M.hVX_meas N) j)
    (fun N x ↦ WeakIVModel.psiEps_def M N x)
    (fun N x ↦ by ext r; simp [WeakIVModel.psiVX_def, Matrix.mul_apply, Matrix.mulVec, dotProduct])
    (A.htendsto_eps_VX j)
    ((tendstoInMeasure_inv_n_psi_inner A (Sum.inl ()) (Sum.inr j)).congr'
      (Eventually.of_forall fun N ↦ ae_of_all _ fun ω ↦ by
        simp only [WeakIVModel.psiMat_def, colConcat_apply_inl, colConcat_apply_inr]; rfl)
      (ae_of_all _ fun _ ↦ rfl))

private lemma tendstoInMeasure_inv_n_eps_annihilator_X_col {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) (j : Fin m) :
    TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦
        (1 / (M.n N : ℝ)) *
          ((M.eps N (ω N)) ⬝ᵥ (annihilatorMat (M.Z N (ω N))).mulVec ((M.X N (ω N)).col j)))
      atTop (fun _ ↦ A.omegaEpsVX j) := by
  refine tendstoInMeasure_of_eq_on_posDef_gram A
    (f := fun N x ↦ (1 / (M.n N : ℝ)) *
      ((M.eps N x) ⬝ᵥ (annihilatorMat (M.Z N x)).mulVec ((M.X N x).col j)))
    (g := fun N x ↦ (1 / (M.n N : ℝ)) *
      ((M.eps N x) ⬝ᵥ (annihilatorMat (M.Z N x)).mulVec ((M.V_X N x).col j)))
    (aemeasurable_inv_n_annihilator_dot M M.heps_meas
      fun N ↦ aemeasurable_matrix_col (aemeasurable_X M N) j)
    (aemeasurable_inv_n_annihilator_dot M M.heps_meas
      fun N ↦ aemeasurable_matrix_col (M.hVX_meas N) j)
    (tendstoInMeasure_inv_n_eps_annihilator_VX_col A j)
    (Eventually.of_forall fun N x hZ ↦ ?_)
  rw [annihilatorMat_mulVec_X_col_of_posDef M hZ j]

private lemma tendsto_n_div_n_sub_k {k m : ℕ} (M : WeakIVModel.{u} k m) :
    Tendsto (fun N ↦ (M.n N : ℝ) / ((M.n N : ℝ) - k)) atTop (𝓝 1) := by
  have hn : Tendsto (fun N ↦ (M.n N : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp M.hn_tendsto
  have h1 : Tendsto (fun N ↦ (1 - (k : ℝ) / (M.n N : ℝ))⁻¹) atTop (𝓝 ((1 - 0)⁻¹)) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div_atTop hn)).inv₀ (by norm_num)
  rw [sub_zero, inv_one] at h1
  refine h1.congr' ((hn.eventually_gt_atTop (k : ℝ)).mono fun N hN ↦ ?_)
  have hn0 : (M.n N : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hnk0 : (M.n N : ℝ) - k ≠ 0 := sub_ne_zero.mpr hN.ne'
  field_simp [hn0, hnk0]

private lemma tendstoInMeasure_inv_n_eps_annihilator_eps {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) :
    TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦
        (1 / (M.n N : ℝ)) *
          ((M.eps N (ω N)) ⬝ᵥ (annihilatorMat (M.Z N (ω N))).mulVec (M.eps N (ω N))))
      atTop (fun _ ↦ A.sigmaSqEps) :=
  tendstoInMeasure_inv_n_annihilator_dot A M.heps_meas M.heps_meas
    (wu := fun N x ↦ M.psiEps N x) (wv := fun N x ↦ M.psiEps N x)
    (fun N x ↦ WeakIVModel.psiEps_def M N x) (fun N x ↦ WeakIVModel.psiEps_def M N x)
    A.htendsto_eps_sq
    ((tendstoInMeasure_inv_n_psi_inner A (Sum.inl ()) (Sum.inl ())).congr'
      (Eventually.of_forall fun N ↦ ae_of_all _ fun ω ↦ by
        simp only [WeakIVModel.psiMat_def, colConcat_apply_inl])
      (ae_of_all _ fun _ ↦ rfl))

private lemma tendstoInMeasure_of_coordwise {α ι : Type*} [Fintype ι] [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {f : ℕ → α → (ι → ℝ)} {c : ι → ℝ}
    (hf : ∀ n, AEMeasurable (f n) μ)
    (hcoord : ∀ j : ι, TendstoInMeasure μ (fun n x ↦ f n x j) atTop (fun _ ↦ c j)) :
    TendstoInMeasure μ f atTop (fun _ ↦ c) := by
  classical
  rw [exists_seq_tendstoInMeasure_atTop_iff fun n ↦ (hf n).aestronglyMeasurable]
  intro ns hns
  have hsub : ∀ s : Finset ι, ∃ ns' : ℕ → ℕ, StrictMono ns' ∧
      ∀ j ∈ s, ∀ᵐ x ∂μ, Tendsto (fun r ↦ f (ns (ns' r)) x j) atTop (𝓝 (c j)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => exact ⟨id, strictMono_id, fun j hj ↦ absurd hj (Finset.notMem_empty j)⟩
    | @insert a s ha ih =>
      obtain ⟨ns₁, hns₁, hae₁⟩ := ih
      have ha_lim := (exists_seq_tendstoInMeasure_atTop_iff fun n ↦
        ((measurable_pi_apply a).comp_aemeasurable (hf n)).aestronglyMeasurable).mp
        (hcoord a) (ns ∘ ns₁) (hns.comp hns₁)
      obtain ⟨ns₂, hns₂, hae₂⟩ := ha_lim
      refine ⟨ns₁ ∘ ns₂, hns₁.comp hns₂, fun j hj ↦ ?_⟩
      rcases Finset.mem_insert.mp hj with rfl | hj_s
      · exact hae₂
      · exact (hae₁ j hj_s).mono fun x hx ↦ hx.comp hns₂.tendsto_atTop
  obtain ⟨ns', hns', hae⟩ := hsub Finset.univ
  refine ⟨ns', hns', ?_⟩
  have hall : ∀ᵐ x ∂μ, ∀ j : ι, Tendsto (fun r ↦ f (ns (ns' r)) x j) atTop (𝓝 (c j)) :=
    ae_all_iff.2 fun j ↦ hae j (Finset.mem_univ j)
  exact hall.mono fun x hx ↦ tendsto_pi_nhds.2 hx

/-- **Consistency of `σ̂²` (`main.tex:188-190`)**: `hatSigmaSq N →_P sigmaSqEps`. -/
theorem tendstoInMeasure_hatSigmaSq {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) :
    TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦ M.hatSigmaSq N (ω N)) atTop (fun _ ↦ A.sigmaSqEps) := by
  have hprod := tendstoInMeasure_mul_real (fun _ ↦ aemeasurable_const)
    (aemeasurable_eval_inf M (aemeasurable_inv_n_annihilator_dot M M.heps_meas M.heps_meas))
    (tendstoInMeasure_const_real (tendsto_n_div_n_sub_k M))
    (tendstoInMeasure_inv_n_eps_annihilator_eps A)
  rw [one_mul] at hprod
  refine hprod.congr' ((tendsto_natCast_atTop_atTop.comp M.hn_tendsto |>.eventually_gt_atTop
    (k : ℝ)).mono fun N hN ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
  dsimp only [Function.comp_apply] at hN
  have hn0 : (M.n N : ℝ) ≠ 0 := by linarith [Nat.cast_nonneg (α := ℝ) k]
  have hnk0 : (M.n N : ℝ) - k ≠ 0 := sub_ne_zero.mpr hN.ne'
  simp only [WeakIVModel.hatSigmaSq_def]; field_simp [hn0, hnk0]

/-- **Consistency of `σ̂ = √(σ̂²)` (`main.tex:188-190`)**: `sigmaHat N →_P √(sigmaSqEps)`. -/
theorem tendstoInMeasure_sigmaHat {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) :
    TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦ M.sigmaHat N (ω N)) atTop (fun _ ↦ Real.sqrt A.sigmaSqEps) := by
  simp only [WeakIVModel.sigmaHat_def]
  exact tendstoInMeasure_comp_continuousAt_const
    (fun N ↦ (aemeasurable_eval_inf M (aemeasurable_hatSigmaSq M) N).aestronglyMeasurable)
    (tendstoInMeasure_hatSigmaSq A) Real.continuous_sqrt.measurable
    Real.continuous_sqrt.continuousAt

/-- **Consistency of `γ̂` (`main.tex:189`)**: `hatGamma N →_P sigmaSqEps⁻¹ • omegaEpsVX`. -/
theorem tendstoInMeasure_hatGamma {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) :
    TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦ M.hatGamma N (ω N)) atTop
      (fun _ ↦ A.sigmaSqEps⁻¹ • A.omegaEpsVX) := by
  refine tendstoInMeasure_of_coordwise
    (aemeasurable_eval_inf M (aemeasurable_hatGamma M)) fun j ↦ ?_
  have hdiv := tendstoInMeasure_div_real A.hsigmaSqEps_pos.ne'
    (aemeasurable_eval_inf M (aemeasurable_inv_n_annihilator_dot M M.heps_meas
      fun K ↦ aemeasurable_matrix_col (aemeasurable_X M K) j))
    (aemeasurable_eval_inf M (aemeasurable_inv_n_annihilator_dot M M.heps_meas M.heps_meas))
    (tendstoInMeasure_inv_n_eps_annihilator_X_col A j)
    (tendstoInMeasure_inv_n_eps_annihilator_eps A)
  rw [div_eq_inv_mul] at hdiv
  refine hdiv.congr' ((tendsto_natCast_atTop_atTop.comp M.hn_tendsto |>.eventually_gt_atTop
    (0 : ℝ)).mono fun N hN ↦ ae_of_all _ fun ω ↦ ?_) (ae_of_all _ fun _ ↦ rfl)
  dsimp only [Function.comp_apply] at hN
  simp only [WeakIVModel.hatGamma_def]
  exact mul_div_mul_left _ _ (one_div_pos.mpr hN).ne'

private lemma hatTildeOmegaVX_entry_of_posDef {k m : ℕ} (M : WeakIVModel.{u} k m)
    {N : ℕ} (hn0 : (M.n N : ℝ) ≠ 0) (hnk0 : (M.n N : ℝ) - k ≠ 0)
    {x : M.Ω N} (hZ : ((M.Z N x)ᵀ * M.Z N x).PosDef) (i j : Fin m) :
    M.hatTildeOmegaVX N x i j =
      ((M.n N : ℝ) / ((M.n N : ℝ) - k)) *
        ((1 / (M.n N : ℝ)) *
          (((M.V_X N x).col i) ⬝ᵥ (annihilatorMat (M.Z N x)).mulVec ((M.V_X N x).col j)) -
        M.hatGamma N x i * ((1 / (M.n N : ℝ)) *
          ((M.eps N x) ⬝ᵥ (annihilatorMat (M.Z N x)).mulVec ((M.V_X N x).col j))) -
        M.hatGamma N x j * ((1 / (M.n N : ℝ)) *
          ((M.eps N x) ⬝ᵥ (annihilatorMat (M.Z N x)).mulVec ((M.V_X N x).col i))) +
        M.hatGamma N x i * (M.hatGamma N x j * ((1 / (M.n N : ℝ)) *
          ((M.eps N x) ⬝ᵥ (annihilatorMat (M.Z N x)).mulVec (M.eps N x))))) := by
  have hx_col (c : Fin m) : (xTilde (M.Z N x) (M.y N x) (M.X N x) M.beta0).col c =
      (M.X N x).col c - M.hatGamma N x c • M.eps N x := by
    rw [xTilde_def, M.y_sub_mulVec_beta0]
    ext r; simp [WeakIVModel.hatGamma_def, Matrix.vecMulVec_apply]; ring
  have hcol_x (c : Fin m) :
      (annihilatorMat (M.Z N x)).mulVec
        ((xTilde (M.Z N x) (M.y N x) (M.X N x) M.beta0).col c) =
      (annihilatorMat (M.Z N x)).mulVec ((M.V_X N x).col c) -
        M.hatGamma N x c • (annihilatorMat (M.Z N x)).mulVec (M.eps N x) := by
    rw [hx_col c, Matrix.mulVec_sub, Matrix.mulVec_smul,
      annihilatorMat_mulVec_X_col_of_posDef M hZ c]
  have hsym (u v : Fin (M.n N) → ℝ) :
      u ⬝ᵥ (annihilatorMat (M.Z N x)).mulVec v = v ⬝ᵥ (annihilatorMat (M.Z N x)).mulVec u := by
    rw [dotProduct_comm, Matrix.dotProduct_mulVec, ← Matrix.vecMul_transpose,
      annihilatorMat_transpose, ← Matrix.dotProduct_mulVec]
  have hVX_shift : ((M.X N x).col i) ⬝ᵥ
      (annihilatorMat (M.Z N x)).mulVec ((M.V_X N x).col j) =
      ((M.V_X N x).col i) ⬝ᵥ (annihilatorMat (M.Z N x)).mulVec ((M.V_X N x).col j) := by
    rw [hsym, annihilatorMat_mulVec_X_col_of_posDef M hZ i, hsym]
  have hVX_eps : ((M.X N x).col i) ⬝ᵥ (annihilatorMat (M.Z N x)).mulVec (M.eps N x) =
      (M.eps N x) ⬝ᵥ (annihilatorMat (M.Z N x)).mulVec ((M.V_X N x).col i) := by
    rw [hsym, annihilatorMat_mulVec_X_col_of_posDef M hZ i]
  have hmat_ij : M.hatTildeOmegaVX N x i j = (1 / ((M.n N : ℝ) - k)) *
      ((xTilde (M.Z N x) (M.y N x) (M.X N x) M.beta0).col i ⬝ᵥ
        (annihilatorMat (M.Z N x)).mulVec
          ((xTilde (M.Z N x) (M.y N x) (M.X N x) M.beta0).col j)) := by
    simp only [WeakIVModel.hatTildeOmegaVX_def, Matrix.smul_apply, Matrix.mul_apply,
      Matrix.transpose_apply, Matrix.col_apply, dotProduct, Matrix.mulVec, smul_eq_mul,
      Finset.mul_sum, Finset.sum_mul]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
  rw [hmat_ij, hcol_x j, hx_col i, sub_dotProduct, dotProduct_sub, dotProduct_sub, smul_dotProduct,
    dotProduct_smul, dotProduct_smul, smul_dotProduct, hVX_shift, hVX_eps]
  simp only [smul_eq_mul]
  field_simp [hn0, hnk0]; ring

private lemma tendstoInMeasure_hatTildeOmegaVX_entry {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) (i j : Fin m)
    (hVX_raw : TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦
        (1 / (M.n N : ℝ)) *
          (((M.V_X N (ω N)).col i) ⬝ᵥ
            (annihilatorMat (M.Z N (ω N))).mulVec ((M.V_X N (ω N)).col j)))
      atTop (fun _ ↦ A.omegaVX i j))
    (hgam_coord : ∀ c : Fin m, TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦ M.hatGamma N (ω N) c) atTop
      (fun _ ↦ A.sigmaSqEps⁻¹ * A.omegaEpsVX c)) :
    TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦ M.hatTildeOmegaVX N (ω N) i j) atTop
      (fun _ ↦ A.tildeOmegaVX i j) := by
  let aF : ∀ N, M.Ω N → ℝ := fun N x ↦ (1 / (M.n N : ℝ)) *
    (((M.V_X N x).col i) ⬝ᵥ (annihilatorMat (M.Z N x)).mulVec ((M.V_X N x).col j))
  let bF (c : Fin m) : ∀ N, M.Ω N → ℝ := fun N x ↦ (1 / (M.n N : ℝ)) *
    ((M.eps N x) ⬝ᵥ (annihilatorMat (M.Z N x)).mulVec ((M.V_X N x).col c))
  let dF : ∀ N, M.Ω N → ℝ := fun N x ↦
    (1 / (M.n N : ℝ)) * ((M.eps N x) ⬝ᵥ (annihilatorMat (M.Z N x)).mulVec (M.eps N x))
  let gF (c : Fin m) : ∀ N, M.Ω N → ℝ := fun N x ↦ M.hatGamma N x c
  let rhsF : ∀ N, M.Ω N → ℝ := fun N x ↦ ((M.n N : ℝ) / ((M.n N : ℝ) - k)) *
    (aF N x - gF i N x * bF j N x - gF j N x * bF i N x +
      gF i N x * (gF j N x * dF N x))
  have ha_m (N : ℕ) : AEMeasurable (aF N) (M.P N) :=
    aemeasurable_inv_n_annihilator_dot M (fun K ↦ aemeasurable_matrix_col (M.hVX_meas K) i)
      (fun K ↦ aemeasurable_matrix_col (M.hVX_meas K) j) N
  have hb_m (c : Fin m) (N : ℕ) : AEMeasurable (bF c N) (M.P N) :=
    aemeasurable_inv_n_annihilator_dot M M.heps_meas
      (fun K ↦ aemeasurable_matrix_col (M.hVX_meas K) c) N
  have hd_m (N : ℕ) : AEMeasurable (dF N) (M.P N) :=
    aemeasurable_inv_n_annihilator_dot M M.heps_meas M.heps_meas N
  have hg_m (c : Fin m) (N : ℕ) : AEMeasurable (gF c N) (M.P N) :=
    (measurable_pi_apply c).comp_aemeasurable (aemeasurable_hatGamma M N)
  have hrhs_m (N : ℕ) : AEMeasurable (rhsF N) (M.P N) :=
    aemeasurable_const.mul
      ((((ha_m N).sub ((hg_m i N).mul (hb_m j N))).sub ((hg_m j N).mul (hb_m i N))).add
        ((hg_m i N).mul ((hg_m j N).mul (hd_m N))))
  have hfull : TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ K, M.Ω K) ↦ rhsF N (ω N)) atTop (fun _ ↦ A.tildeOmegaVX i j) := by
    rw [exists_seq_tendstoInMeasure_atTop_iff fun N ↦
      (aemeasurable_eval_inf M hrhs_m N).aestronglyMeasurable]
    intro ns hns
    obtain ⟨n1, hn1, ha_ae⟩ := (exists_seq_tendstoInMeasure_atTop_iff fun N ↦
      (aemeasurable_eval_inf M ha_m N).aestronglyMeasurable).mp hVX_raw ns hns
    obtain ⟨n2, hn2, hbj_ae⟩ := (exists_seq_tendstoInMeasure_atTop_iff fun N ↦
      (aemeasurable_eval_inf M (hb_m j) N).aestronglyMeasurable).mp
      (tendstoInMeasure_inv_n_eps_annihilator_VX_col A j) (ns ∘ n1) (hns.comp hn1)
    obtain ⟨n3, hn3, hbi_ae⟩ := (exists_seq_tendstoInMeasure_atTop_iff fun N ↦
      (aemeasurable_eval_inf M (hb_m i) N).aestronglyMeasurable).mp
      (tendstoInMeasure_inv_n_eps_annihilator_VX_col A i)
      ((ns ∘ n1) ∘ n2) ((hns.comp hn1).comp hn2)
    obtain ⟨n4, hn4, hd_ae⟩ := (exists_seq_tendstoInMeasure_atTop_iff fun N ↦
      (aemeasurable_eval_inf M hd_m N).aestronglyMeasurable).mp
      (tendstoInMeasure_inv_n_eps_annihilator_eps A)
      (((ns ∘ n1) ∘ n2) ∘ n3) (((hns.comp hn1).comp hn2).comp hn3)
    obtain ⟨n5, hn5, hgi_ae⟩ := (exists_seq_tendstoInMeasure_atTop_iff fun N ↦
      (aemeasurable_eval_inf M (hg_m i) N).aestronglyMeasurable).mp
      (hgam_coord i)
      ((((ns ∘ n1) ∘ n2) ∘ n3) ∘ n4) ((((hns.comp hn1).comp hn2).comp hn3).comp hn4)
    obtain ⟨n6, hn6, hgj_ae⟩ := (exists_seq_tendstoInMeasure_atTop_iff fun N ↦
      (aemeasurable_eval_inf M (hg_m j) N).aestronglyMeasurable).mp
      (hgam_coord j)
      (((((ns ∘ n1) ∘ n2) ∘ n3) ∘ n4) ∘ n5)
      (((((hns.comp hn1).comp hn2).comp hn3).comp hn4).comp hn5)
    let sub := n1 ∘ n2 ∘ n3 ∘ n4 ∘ n5 ∘ n6
    have hsub : StrictMono sub := hn1.comp (hn2.comp (hn3.comp (hn4.comp (hn5.comp hn6))))
    refine ⟨sub, hsub, ?_⟩
    have hsc : Tendsto (fun r ↦ (M.n (ns (sub r)) : ℝ) / ((M.n (ns (sub r)) : ℝ) - k))
        atTop (𝓝 1) :=
      (tendsto_n_div_n_sub_k M).comp (hns.comp hsub).tendsto_atTop
    have hval : 1 * (A.omegaVX i j - (A.sigmaSqEps⁻¹ * A.omegaEpsVX i) * A.omegaEpsVX j -
        (A.sigmaSqEps⁻¹ * A.omegaEpsVX j) * A.omegaEpsVX i +
        (A.sigmaSqEps⁻¹ * A.omegaEpsVX i) *
          ((A.sigmaSqEps⁻¹ * A.omegaEpsVX j) * A.sigmaSqEps)) = A.tildeOmegaVX i j := by
      have hsig : A.sigmaSqEps ≠ 0 := A.hsigmaSqEps_pos.ne'
      simp only [WeakIVAssumption.tildeOmegaVX_def, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.vecMulVec_apply, smul_eq_mul]; field_simp [hsig]; ring
    filter_upwards [ha_ae, hbj_ae, hbi_ae, hd_ae, hgi_ae, hgj_ae] with ω ha hbj hbi hd hgi hgj
    have ha' := ha.comp (hn2.comp (hn3.comp (hn4.comp (hn5.comp hn6)))).tendsto_atTop
    have hbj' := hbj.comp (hn3.comp (hn4.comp (hn5.comp hn6))).tendsto_atTop
    have hbi' := hbi.comp (hn4.comp (hn5.comp hn6)).tendsto_atTop
    have hd' := hd.comp (hn5.comp hn6).tendsto_atTop
    have hgi' := hgi.comp hn6.tendsto_atTop
    rw [← hval]
    exact hsc.mul (((ha'.sub (hgi'.mul hbj')).sub (hgj.mul hbi')).add (hgi'.mul (hgj.mul hd')))
  exact tendstoInMeasure_of_eq_on_posDef_gram A
    (fun N ↦ (Matrix.measurable_apply (i := i) (j := j)).comp_aemeasurable
      (aemeasurable_hatTildeOmegaVX M N))
    hrhs_m hfull
    ((tendsto_natCast_atTop_atTop.comp M.hn_tendsto |>.eventually_gt_atTop
      (k : ℝ)).mono fun N hN x hZ ↦ hatTildeOmegaVX_entry_of_posDef M
      (by dsimp only [Function.comp_apply] at hN; linarith [Nat.cast_nonneg (α := ℝ) k])
      (sub_ne_zero.mpr hN.ne') hZ i j)

/-- **Consistency of `Ω̂̃_{V_X}` (`main.tex:189-191`)**: `hatTildeOmegaVX N →_P tildeOmegaVX`. -/
theorem tendstoInMeasure_hatTildeOmegaVX {k m : ℕ} {M : WeakIVModel.{u} k m}
    (A : WeakIVAssumption M) :
    TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦ M.hatTildeOmegaVX N (ω N)) atTop (fun _ ↦ A.tildeOmegaVX) := by
  have hVX_col (c : Fin m) (N : ℕ) := aemeasurable_matrix_col (M.hVX_meas N) c
  have hVX_raw (i j : Fin m) : TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦
        (1 / (M.n N : ℝ)) *
          (((M.V_X N (ω N)).col i) ⬝ᵥ
            (annihilatorMat (M.Z N (ω N))).mulVec ((M.V_X N (ω N)).col j)))
      atTop (fun _ ↦ A.omegaVX i j) := by
    refine tendstoInMeasure_inv_n_annihilator_dot A
      (u := fun N x ↦ (M.V_X N x).col i) (v := fun N x ↦ (M.V_X N x).col j)
      (wu := fun N x ↦ (M.psiVX N x).col i) (wv := fun N x ↦ (M.psiVX N x).col j)
      (hVX_col i) (hVX_col j)
      (fun N x ↦ by
        ext r; simp [WeakIVModel.psiVX_def, Matrix.mul_apply, Matrix.mulVec, dotProduct])
      (fun N x ↦ by
        ext r; simp [WeakIVModel.psiVX_def, Matrix.mul_apply, Matrix.mulVec, dotProduct])
      ?_ ?_
    · have hij := tendstoInMeasure_comp_continuousAt_const
        (fun N ↦ (aemeasurable_eval_inf M (fun K ↦
          (TauCeti.measurable_matrix_mul.comp_aemeasurable
            ((measurable_matrix_transpose.comp_aemeasurable (M.hVX_meas K)).prodMk
              (M.hVX_meas K))).const_smul (1 / (M.n K : ℝ))) N).aestronglyMeasurable)
        A.htendsto_VX_sq (Continuous.matrix_elem continuous_id i j).measurable
        (Continuous.matrix_elem continuous_id i j).continuousAt
      refine hij.congr' (Eventually.of_forall fun N ↦ ae_of_all _ fun ω ↦ ?_)
        (ae_of_all _ fun _ ↦ rfl)
      simp [Matrix.mul_apply, dotProduct]
    · exact (tendstoInMeasure_inv_n_psi_inner A (Sum.inr i) (Sum.inr j)).congr'
        (Eventually.of_forall fun N ↦ ae_of_all _ fun ω ↦ by
          simp only [WeakIVModel.psiMat_def, colConcat_apply_inr]; rfl)
        (ae_of_all _ fun _ ↦ rfl)
  have hgam_coord (j : Fin m) : TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ N, M.Ω N) ↦ M.hatGamma N (ω N) j) atTop
      (fun _ ↦ A.sigmaSqEps⁻¹ * A.omegaEpsVX j) :=
    tendstoInMeasure_comp_continuousAt_const
      (fun N ↦ (aemeasurable_eval_inf M (aemeasurable_hatGamma M) N).aestronglyMeasurable)
      (tendstoInMeasure_hatGamma A) (continuous_apply j).measurable
      (continuous_apply j).continuousAt
  have hcoords : TendstoInMeasure (Measure.infinitePi M.P)
      (fun N (ω : ∀ K, M.Ω K) (p : Fin m × Fin m) ↦ M.hatTildeOmegaVX N (ω N) p.1 p.2) atTop
      (fun _ p ↦ A.tildeOmegaVX p.1 p.2) :=
    tendstoInMeasure_of_coordwise
      (f := fun N (ω : ∀ K, M.Ω K) (p : Fin m × Fin m) ↦ M.hatTildeOmegaVX N (ω N) p.1 p.2)
      (c := fun p ↦ A.tildeOmegaVX p.1 p.2)
      (aemeasurable_eval_inf M fun K ↦ aemeasurable_pi_iff.2 fun (p : Fin m × Fin m) ↦
        (Matrix.measurable_apply (i := p.1) (j := p.2)).comp_aemeasurable
          (aemeasurable_hatTildeOmegaVX M K))
      fun p ↦ tendstoInMeasure_hatTildeOmegaVX_entry A p.1 p.2 (hVX_raw p.1 p.2) hgam_coord
  rw [exists_seq_tendstoInMeasure_atTop_iff fun N ↦
    (aemeasurable_eval_inf M (aemeasurable_hatTildeOmegaVX M) N).aestronglyMeasurable]
  intro ns hns
  obtain ⟨ns', hns', hae⟩ := (exists_seq_tendstoInMeasure_atTop_iff fun N ↦
    (aemeasurable_eval_inf M (fun K ↦ aemeasurable_pi_iff.2 fun p : Fin m × Fin m ↦
      (Matrix.measurable_apply (i := p.1) (j := p.2)).comp_aemeasurable
        (aemeasurable_hatTildeOmegaVX M K)) N).aestronglyMeasurable).mp hcoords ns hns
  refine ⟨ns', hns', hae.mono fun ω hω ↦ ?_⟩
  have hcont_mat : Continuous fun B : Fin m × Fin m → ℝ ↦
      (Matrix.of fun i j ↦ B (i, j) : Matrix (Fin m) (Fin m) ℝ) :=
    continuous_matrix fun i j ↦ continuous_apply (i, j)
  exact hcont_mat.continuousAt.tendsto.comp hω

end

end Papers.arxiv_2509_04144
