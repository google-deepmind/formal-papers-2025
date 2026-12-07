module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Bernardi, Antonio Canale, Marco
   Stefanucci, "Degrees of Freedom in Penalized Regression: Model Selection with Adaptive
   Penalties", arXiv:2511.21595 (v3), https://arxiv.org/abs/2511.21595. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.LinearModel.DegreesOfFreedom
public import Papers.arxiv_2511_21595.Defs
public import Papers.arxiv_2511_21595.GroupPenalty
public import Papers.arxiv_2511_21595.TechnicalLemmas

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.ImplicitContDiff
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.Topology.Algebra.MetricSpace.Lipschitz
import Mathlib.Topology.MetricSpace.Lipschitz

/-!
# Degrees of Freedom of Adaptive Group Lasso (Pointwise Differentiability)

Formalization of Section 2.3 (`secs/2_theory.tex`, Theorem 6 pointwise differentiability and
Stein divergence) and Appendix A (`secs/5_appendix_A.tex`, proof of Theorem 6) of Mauro Bernardi,
Antonio Canale, and Marco Stefanucci, *"Degrees of Freedom in Penalized Regression: Model
Selection with Adaptive Penalties"*, `arXiv:2511.21595v3`, proved under standard Lean axioms.
Gaussian Stein unbiasedness lives in `Papers.«arxiv-2511.21595».AdaptiveGroupLassoUnbiased`,
Corollaries 6--7 live in `Papers.«arxiv-2511.21595».AdaptiveGroupLassoReciprocal`,
Corollaries 8 and 14 live in `Papers.«arxiv-2511.21595».AdaptiveGroupLassoComparison` and
`Papers.«arxiv-2511.21595».AdaptiveGroupLassoCounterexamples`, and Corollary 15 and the Section 1
information-criterion bridges live in `Papers.«arxiv-2511.21595».AdaptiveGroupLassoSpecialCases`.

## Main declarations

- `thm_df_adaglasso_general_weights_hasFDerivAt`, `thm_df_adaglasso_general_weights_fderiv`,
  `thm_df_adaglasso_ortho_general_weights_fderiv`: Theorem 6 pointwise Fréchet differentiability
  and Stein divergence formulas for general group-norm weights
  $w_g(\lVert \hat{\beta}_g^{\mathsf{LS}} \rVert_2)$ (using `injective_of_gramMatrix_eq_one_ag`
  for orthonormal full-column-rank reduction).

## Source correspondence

- `\label{th:df_adaglasso_general_weights}` (`secs/2_theory.tex:179-192`,
  `secs/5_appendix_A.tex:447-509`): `thm_df_adaglasso_general_weights_hasFDerivAt`,
  `thm_df_adaglasso_general_weights_fderiv`, `thm_df_adaglasso_ortho_general_weights_fderiv`.

## Formalization notes

- In `\label{th:df_adaglasso_general_weights}` (`secs/2_theory.tex:181,190`), two group subscripts
  $g$ on $\hat{\beta}_g^{\mathsf{LS}}$ are omitted in print (as shown by Appendix A
  `secs/5_appendix_A.tex:488-499` and Corollaries 6--8), and in the non-orthonormal proof
  (`secs/5_appendix_A.tex:490`) differentiating $\hat{\beta}_g^{\mathsf{LS}} = P_g^\top y$ uses
  $P_g^\top$ rather than $X_g^\top$. By `trace_one_add_smul_inv_mul_eq` (since $P_S^\top X_S = I$
  and $M_S^\top X_S = I$), the stated trace formula `adaGroupLassoDofEst` remains exact for all
  full-column-rank designs (see also `Papers/arxiv-2511.21595/README.md`
  (`## Formalization Notes`)).
-/

public section

namespace Papers.arxiv_2511_21595

open Filter Matrix MeasureTheory ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Matrix, Calculus, and Active-Set Stability Helpers -/

section Helpers

variable {n G : ℕ} {nGroup : Fin G → ℕ}

/-- An orthonormal matrix (`gramMatrix X = 1`) has injective `X.mulVec`. -/
theorem injective_of_gramMatrix_eq_one_ag {κ : Type*} [Fintype κ] [DecidableEq κ]
    {X : Matrix (Fin n) κ ℝ} (hortho : gramMatrix X = 1) : Function.Injective X.mulVec := by
  rw [← isUnit_det_gramMatrix_iff_injective, hortho, Matrix.det_one]; exact isUnit_one

private theorem continuousAt_finset_sum_ag {α ι : Type*} [TopologicalSpace α] {a₀ : α}
    (s : Finset ι) {f : ι → α → ℝ} (hf : ∀ i ∈ s, ContinuousAt (f i) a₀) :
    ContinuousAt (fun a ↦ ∑ i ∈ s, f i a) a₀ := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuousAt_const
  | insert j s hj ih =>
    simp_rw [Finset.sum_insert hj]
    exact (hf j (Finset.mem_insert_self j s)).add
      (ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))

private theorem vecNorm_eq_sqrt_sum_sq_ag {κ : Type*} [Fintype κ] (v : κ → ℝ) :
    vecNorm v = Real.sqrt (∑ k : κ, v k ^ 2) := by
  rw [← vecNorm_sq, Real.sqrt_sq (vecNorm_nonneg v)]

/-- Any coordinate of `v : κ → ℝ` has absolute value at most `vecNorm v`. -/
theorem vecNorm_coord_le_ag {κ : Type*} [Fintype κ] (v : κ → ℝ) (k : κ) :
    |v k| ≤ vecNorm v := by
  have hsq : v k ^ 2 ≤ vecNorm v ^ 2 := by
    rw [vecNorm_sq]; exact Finset.single_le_sum (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ k)
  rw [← sq_abs] at hsq; nlinarith [abs_nonneg (v k), vecNorm_nonneg v]

private theorem groupActiveDesign_transpose_mulVec (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (S : Finset (Fin G)) (r : Fin n → ℝ) (idx : ActiveGroupIdx nGroup S) :
    ((groupActiveDesign X S)ᵀ *ᵥ r) idx = groupSlice (Xᵀ *ᵥ r) idx.1.1 idx.2 := by
  simp [groupSlice_apply, Matrix.mulVec, dotProduct, groupActiveDesign_apply]

private theorem groupActiveProj_transpose_mul_activeDesign
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (hX : Function.Injective X.mulVec)
    (S : Finset (Fin G)) :
    let P := X * (gramMatrix X)⁻¹
    (groupActiveDesign P S)ᵀ * groupActiveDesign X S = 1 := by
  intro P
  have hX_unit : IsUnit (gramMatrix X).det := (isUnit_det_gramMatrix_iff_injective X).mpr hX
  ext ⟨⟨g₁, hg₁⟩, k₁⟩ ⟨⟨g₂, hg₂⟩, k₂⟩
  have hlhs : ((groupActiveDesign P S)ᵀ * groupActiveDesign X S) ⟨⟨g₁, hg₁⟩, k₁⟩
      ⟨⟨g₂, hg₂⟩, k₂⟩ = (Pᵀ * X) ⟨g₁, k₁⟩ ⟨g₂, k₂⟩ := by simp [Matrix.mul_apply]
  have hPtX : Pᵀ * X = 1 := by
    rw [show Pᵀ * X = ((gramMatrix X)⁻¹)ᵀ * (Xᵀ * X) by
        simp [P, Matrix.transpose_mul, Matrix.mul_assoc],
      Matrix.transpose_nonsing_inv, gramMatrix_transpose, ← gramMatrix_def,
      Matrix.nonsing_inv_mul _ hX_unit]
  rw [hlhs, hPtX, Matrix.one_apply, Matrix.one_apply]
  by_cases h : (⟨⟨g₁, hg₁⟩, k₁⟩ : ActiveGroupIdx nGroup S) = ⟨⟨g₂, hg₂⟩, k₂⟩
  · cases h; simp
  · have h' : (⟨g₁, k₁⟩ : GroupIdx nGroup) ≠ ⟨g₂, k₂⟩ := fun heq ↦ h (by cases heq; rfl)
    simp [h, h']

private theorem groupActiveDesign_mul_gramMatrix_inv_transpose_mul
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (hX : Function.Injective X.mulVec)
    (S : Finset (Fin G)) :
    let X_S := groupActiveDesign X S
    let M_S := X_S * (gramMatrix X_S)⁻¹
    M_Sᵀ * X_S = 1 := by
  intro X_S M_S
  have hG : (gramMatrix X_S).PosDef := posDef_gramMatrix_groupActiveDesign hX S
  have hdet : IsUnit (gramMatrix X_S).det := isUnit_det_gramMatrix_groupActiveDesign hX S
  have hsymm : ((gramMatrix X_S)⁻¹)ᵀ = (gramMatrix X_S)⁻¹ := by
    simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using
      hG.inv.isHermitian
  rw [show M_Sᵀ * X_S = ((gramMatrix X_S)⁻¹)ᵀ * (X_Sᵀ * X_S) by
    simp [M_S, Matrix.transpose_mul, Matrix.mul_assoc], hsymm, ← gramMatrix_def,
    Matrix.nonsing_inv_mul _ hdet]

private theorem groupActiveProj_eq_activeDesign_of_orthonormal
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (hortho : gramMatrix X = 1) (S : Finset (Fin G)) :
    groupActiveDesign (X * (gramMatrix X)⁻¹) S = groupActiveDesign X S := by
  rw [hortho, inv_one, Matrix.mul_one]

private theorem hasFDerivAt_vecNorm {m : ℕ} {v₀ : Fin m → ℝ} (hv₀ : v₀ ≠ 0) :
    HasFDerivAt (fun v : Fin m → ℝ ↦ vecNorm v)
      (∑ k : Fin m, (v₀ k / vecNorm v₀) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k) v₀ := by
  have hr_pos : 0 < vecNorm v₀ := vecNorm_pos_iff.mpr hv₀
  have hterm (k : Fin m) : HasFDerivAt (fun v : Fin m → ℝ ↦ v k ^ 2)
      ((2 * v₀ k) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k) v₀ :=
    (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k).hasFDerivAt
      (x := v₀)).pow 2).congr_fderiv (ContinuousLinearMap.ext fun h ↦ by simp)
  have hsq : HasFDerivAt (fun v : Fin m → ℝ ↦ ∑ k : Fin m, v k ^ 2)
      (∑ k : Fin m, (2 * v₀ k) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin m ↦ ℝ) k) v₀ := by
    convert HasFDerivAt.sum (u := Finset.univ) fun k _ ↦ hterm k using 1
    funext v; simp [Finset.sum_apply]
  have hsum_pos : 0 < ∑ k : Fin m, v₀ k ^ 2 := by rw [← vecNorm_sq]; exact sq_pos_of_pos hr_pos
  have hsqrt := (Real.hasDerivAt_sqrt hsum_pos.ne').comp_hasFDerivAt v₀ hsq
  have hcongr : (fun v : Fin m → ℝ ↦ Real.sqrt (∑ k : Fin m, v k ^ 2)) = vecNorm :=
    funext fun v ↦ (vecNorm_eq_sqrt_sum_sq_ag v).symm
  rw [Function.comp_def, hcongr] at hsqrt
  refine hsqrt.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [smul_apply, sum_apply, ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  rw [(vecNorm_eq_sqrt_sum_sq_ag v₀).symm]
  exact Finset.sum_congr rfl fun k _ ↦ by field_simp [hr_pos.ne']

/-- Continuous linear map extracting group `g`'s OLS estimate slice
`groupSlice (multipleOlsEstimate X z) g`. -/
noncomputable def groupOlsSliceCLM (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (g : Fin G) :
    (Fin n → ℝ) →L[ℝ] (Fin (nGroup g) → ℝ) :=
  ContinuousLinearMap.pi fun k ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : GroupIdx nGroup ↦ ℝ) ⟨g, k⟩).comp
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (X * (gramMatrix X)⁻¹)ᵀ))

/-- Evaluation lemma for `groupOlsSliceCLM`. -/
theorem groupOlsSliceCLM_apply (X : Matrix (Fin n) (GroupIdx nGroup) ℝ) (g : Fin G)
    (z : Fin n → ℝ) : groupOlsSliceCLM X g z = groupSlice (multipleOlsEstimate X z) g := by
  ext k
  change ((X * (gramMatrix X)⁻¹)ᵀ *ᵥ z) ⟨g, k⟩ = groupSlice (multipleOlsEstimate X z) g k
  rw [Matrix.transpose_mul, Matrix.transpose_nonsing_inv, gramMatrix_transpose,
    ← Matrix.mulVec_mulVec, multipleOlsEstimate_def, groupSlice_apply]

private theorem hasFDerivAt_wMag_groupSlice {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    {wMag : Fin G → ℝ → ℝ} {y₀ : Fin n → ℝ} {g : Fin G} {wd : ℝ}
    (hLS : groupSlice (multipleOlsEstimate X y₀) g ≠ 0)
    (hderiv : HasDerivAt (wMag g) wd (vecNorm (groupSlice (multipleOlsEstimate X y₀) g))) :
    HasFDerivAt (fun z : Fin n → ℝ ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g)))
      ((wd / vecNorm (groupSlice (multipleOlsEstimate X y₀) g)) •
        ∑ k : Fin (nGroup g), (groupSlice (multipleOlsEstimate X y₀) g k) •
          ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : GroupIdx nGroup ↦ ℝ) ⟨g, k⟩).comp
            (LinearMap.toContinuousLinearMap (Matrix.toLin' (X * (gramMatrix X)⁻¹)ᵀ)))) y₀ := by
  let L_g := groupOlsSliceCLM X g
  have hLS_L : L_g y₀ ≠ 0 := by rwa [groupOlsSliceCLM_apply]
  have hnorm_z : HasFDerivAt (fun z ↦ vecNorm (L_g z))
      ((∑ k : Fin (nGroup g), (L_g y₀ k / vecNorm (L_g y₀)) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (nGroup g) ↦ ℝ) k).comp L_g) y₀ :=
    (hasFDerivAt_vecNorm hLS_L).comp y₀ L_g.hasFDerivAt
  have hderiv' : HasDerivAt (wMag g) wd (vecNorm (L_g y₀)) := by rwa [groupOlsSliceCLM_apply]
  have hw_fd := hderiv'.comp_hasFDerivAt y₀ hnorm_z
  have hw_eq : (wMag g ∘ fun z ↦ vecNorm (L_g z)) =
      fun z ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g)) :=
    funext fun z ↦ by dsimp only [Function.comp_def, L_g]; rw [groupOlsSliceCLM_apply]
  rw [hw_eq] at hw_fd
  refine hw_fd.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [smul_apply, ContinuousLinearMap.comp_apply, sum_apply,
    ContinuousLinearMap.proj_apply, smul_eq_mul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hL₀ : L_g y₀ k = groupSlice (multipleOlsEstimate X y₀) g k :=
    congrFun (groupOlsSliceCLM_apply X g y₀) k
  have hLh : L_g h k =
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (X * (gramMatrix X)⁻¹)ᵀ)) h ⟨g, k⟩ := rfl
  rw [hL₀, groupOlsSliceCLM_apply, hLh]; ring

private theorem continuousAt_vecNorm_groupSlice_ols (X : Matrix (Fin n) (GroupIdx nGroup) ℝ)
    (g : Fin G) (y₀ : Fin n → ℝ) :
    ContinuousAt (fun z : Fin n → ℝ ↦ vecNorm (groupSlice (multipleOlsEstimate X z) g)) y₀ := by
  simp_rw [← groupOlsSliceCLM_apply]
  exact continuousAt_finset_sum_ag Finset.univ (fun k _ ↦ by
    exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (nGroup g) ↦ ℝ) k).comp
      (groupOlsSliceCLM X g)).continuous.continuousAt).pow 2) |>.sqrt
    |>.congr (Eventually.of_forall fun z ↦ (vecNorm_eq_sqrt_sum_sq_ag _).symm)

private theorem continuousAt_adaGroupLassoEst {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hX : Function.Injective X.mulVec) {wFun : (Fin n → ℝ) → (Fin G → ℝ)} {γ : ℝ}
    (hγ : 0 ≤ γ) (hw : ∀ z g, 0 ≤ wFun z g) {y₀ : Fin n → ℝ}
    (hcont : ∀ g : Fin G, ContinuousAt (fun z ↦ wFun z g) y₀) :
    ContinuousAt (adaGroupLassoEst X wFun γ) y₀ := by
  obtain ⟨C, hC_pos, hlip⟩ := exists_lipschitz_groupLassoEst hX
  rw [continuousAt_pi]; intro idx; rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  let rhs : (Fin n → ℝ) → ℝ := fun z ↦
    C * (vecNorm (z - y₀) + ∑ g : Fin G, |γ * wFun z g - γ * wFun y₀ g|)
  have hc : Continuous (fun z : Fin n → ℝ ↦ vecNorm (z - y₀)) := by
    simp_rw [vecNorm_apply]
    exact continuous_norm.comp
      ((PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp (continuous_id.sub continuous_const))
  have hsum : ContinuousAt (fun z ↦ ∑ g : Fin G, |γ * wFun z g - γ * wFun y₀ g|) y₀ := by
    classical
    have hc' : ∀ s : Finset (Fin G),
        ContinuousAt (fun z ↦ ∑ g ∈ s, |γ * wFun z g - γ * wFun y₀ g|) y₀ := fun s ↦ by
      induction s using Finset.induction_on with
      | empty => simpa using continuousAt_const
      | insert g s hg ih =>
        simp_rw [Finset.sum_insert hg]
        exact (continuous_abs.continuousAt.comp
          ((continuousAt_const.mul (hcont g)).sub continuousAt_const)).add ih
    exact hc' Finset.univ
  have htend : Tendsto rhs (𝓝 y₀) (𝓝 0) :=
    (by simp [rhs] : rhs y₀ = 0) ▸ (continuousAt_const.mul (hc.continuousAt.add hsum)).tendsto
  filter_upwards [Metric.tendsto_nhds.mp htend ε hε] with z hz
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg hC_pos.le (add_nonneg (vecNorm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)))] at hz
  have hb : vecNorm (adaGroupLassoEst X wFun γ z - adaGroupLassoEst X wFun γ y₀) ≤ rhs z := by
    rw [adaGroupLassoEst_apply, adaGroupLassoEst_apply]
    exact hlip z y₀ γ γ (wFun z) (wFun y₀) hγ hγ (hw z) (hw y₀)
  rw [Real.dist_eq]; exact ((vecNorm_coord_le_ag _ idx).trans hb).trans_lt hz

private theorem eventually_adaGroupActiveSet_eq_of_isRegular
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {wFun : (Fin n → ℝ) → (Fin G → ℝ)}
    {y₀ : Fin n → ℝ} {γ : ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ)
    (hw : ∀ z g, 0 ≤ wFun z g) (hcont : ∀ g : Fin G, ContinuousAt (fun z ↦ wFun z g) y₀)
    (hreg : IsRegularGroupLasso X y₀ γ (wFun y₀)) :
    ∀ᶠ y in 𝓝 y₀,
      groupActiveSet (adaGroupLassoEst X wFun γ y) =
        groupActiveSet (adaGroupLassoEst X wFun γ y₀) := by
  have hβ_cont := continuousAt_adaGroupLassoEst hX hγ hw hcont
  have hfit_cont : ContinuousAt (adaGroupLassoFitted X wFun γ) y₀ := by
    have heq : adaGroupLassoFitted X wFun γ = fun z ↦ X *ᵥ adaGroupLassoEst X wFun γ z :=
      funext fun z ↦ by rw [adaGroupLassoFitted_apply, adaGroupLassoEst_apply]
    rw [heq]
    exact (LinearMap.toContinuousLinearMap (Matrix.toLin' X)).continuous.continuousAt.comp hβ_cont
  refine (eventually_all.mpr fun g : Fin G ↦ ?_).mono fun y hy ↦ Finset.ext hy
  have hslice_cont :
      ContinuousAt (fun z ↦ groupSlice (adaGroupLassoEst X wFun γ z) g) y₀ :=
    continuousAt_pi.mpr fun k ↦ by
      simp only [groupSlice_apply]
      exact (continuous_apply (⟨g, k⟩ : GroupIdx nGroup)).continuousAt.comp hβ_cont
  by_cases hg : g ∈ groupActiveSet (adaGroupLassoEst X wFun γ y₀)
  · have hne₀ := mem_groupActiveSet_iff.mp hg
    exact (hslice_cont.eventually_ne hne₀).mono fun y hy ↦ by
      rw [mem_groupActiveSet_iff, mem_groupActiveSet_iff]; exact iff_of_true hy hne₀
  · have hzero₀ : groupSlice (adaGroupLassoEst X wFun γ y₀) g = 0 := by
      simpa [mem_groupActiveSet_iff] using hg
    have hslack₀ : vecNorm (groupSlice (Xᵀ *ᵥ (y₀ - adaGroupLassoFitted X wFun γ y₀)) g) <
        γ * wFun y₀ g := by
      rw [adaGroupLassoFitted_apply, ← groupLassoFitted_def]
      exact (isRegularGroupLasso_iff X y₀ γ (wFun y₀)).mp hreg g
        (by simpa [adaGroupLassoEst_apply] using hzero₀)
    have hdual_cont : ContinuousAt
        (fun z ↦ vecNorm (groupSlice (Xᵀ *ᵥ (z - adaGroupLassoFitted X wFun γ z)) g)) y₀ := by
      simp_rw [vecNorm_eq_sqrt_sum_sq_ag, groupSlice_apply]
      exact Real.continuous_sqrt.continuousAt.comp
        (continuousAt_finset_sum_ag Finset.univ fun k _ ↦
          (((continuous_apply (⟨g, k⟩ : GroupIdx nGroup)).continuousAt.comp
            ((LinearMap.toContinuousLinearMap (Matrix.toLin' Xᵀ)).continuous.continuousAt.comp
              (continuousAt_id.sub hfit_cont))).pow 2))
    have hev_lt : ∀ᶠ z in 𝓝 y₀,
        vecNorm (groupSlice (Xᵀ *ᵥ (z - adaGroupLassoFitted X wFun γ z)) g) < γ * wFun z g := by
      have hdiff_cont : ContinuousAt (fun z ↦ γ * wFun z g -
          vecNorm (groupSlice (Xᵀ *ᵥ (z - adaGroupLassoFitted X wFun γ z)) g)) y₀ :=
        (continuousAt_const.mul (hcont g)).sub hdual_cont
      exact (hdiff_cont.eventually (Ioi_mem_nhds (sub_pos.mpr hslack₀))).mono fun z hz ↦
        sub_pos.mp hz
    exact hev_lt.mono fun z hlt ↦ by
      have hlt' : vecNorm (groupSlice (Xᵀ *ᵥ (z - groupLassoFitted X z γ (wFun z))) g) <
          γ * wFun z g := by
        simpa [adaGroupLassoFitted_apply, groupLassoFitted_def] using hlt
      have hz0 : groupSlice (adaGroupLassoEst X wFun γ z) g = 0 := by
        rw [adaGroupLassoEst_apply]
        exact groupSlice_groupLassoEst_eq_zero_of_dual_lt hX hγ (hw z) hlt'
      rw [mem_groupActiveSet_iff, mem_groupActiveSet_iff, hz0, hzero₀]


private theorem hasFDerivAt_unitVec_block {w : Fin G → ℝ} {β₀ : GroupIdx nGroup → ℝ}
    {S : Finset (Fin G)} (hβ₀ : ∀ g ∈ S, groupSlice β₀ g ≠ 0) :
    HasFDerivAt
      (fun (z : ActiveGroupIdx nGroup S → ℝ) (idx : ActiveGroupIdx nGroup S) ↦
        (w idx.1.1 / Real.sqrt (∑ k : Fin (nGroup idx.1.1), z ⟨idx.1, k⟩ ^ 2)) * z idx)
      (LinearMap.toContinuousLinearMap (Matrix.toLin' (groupPiMatrix w β₀ S)))
      (fun idx ↦ β₀ ⟨idx.1.1, idx.2⟩) := by
  let z₀ : ActiveGroupIdx nGroup S → ℝ := fun idx ↦ β₀ ⟨idx.1.1, idx.2⟩
  let L_Pi := LinearMap.toContinuousLinearMap (Matrix.toLin' (groupPiMatrix w β₀ S))
  have hcoord : ∀ idx : ActiveGroupIdx nGroup S,
      HasFDerivAt (fun z : ActiveGroupIdx nGroup S → ℝ ↦
        (w idx.1.1 / Real.sqrt (∑ k : Fin (nGroup idx.1.1), z ⟨idx.1, k⟩ ^ 2)) * z idx)
        ((ContinuousLinearMap.proj idx).comp L_Pi) z₀ := fun ⟨g, k⟩ ↦ by
    let proj_g : (ActiveGroupIdx nGroup S → ℝ) → (Fin (nGroup g.1) → ℝ) := fun z k' ↦ z ⟨g, k'⟩
    have hproj_z₀ : proj_g z₀ = groupSlice β₀ g.1 := by
      ext k'; simp [proj_g, z₀, groupSlice_apply]
    have hu_g : proj_g z₀ ≠ 0 := hproj_z₀ ▸ hβ₀ g.1 g.2
    let Dproj_g : (ActiveGroupIdx nGroup S → ℝ) →L[ℝ] (Fin (nGroup g.1) → ℝ) :=
      ContinuousLinearMap.pi fun k' ↦
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ActiveGroupIdx nGroup S ↦ ℝ) ⟨g, k'⟩
    have hproj_fd : HasFDerivAt proj_g Dproj_g z₀ := hasFDerivAt_pi.mpr fun k' ↦
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ActiveGroupIdx nGroup S ↦ ℝ)
        ⟨g, k'⟩).hasFDerivAt
    have hunit_g := ((hasFDerivAt_unitVec hu_g).comp z₀ hproj_fd).const_smul (w g.1)
    have hfun_eq : (fun z : ActiveGroupIdx nGroup S → ℝ ↦
        (w g.1 / Real.sqrt (∑ k' : Fin (nGroup g.1), z ⟨g, k'⟩ ^ 2)) * z ⟨g, k⟩) =
        fun z ↦ (w g.1 • ((1 / ‖WithLp.toLp 2 (proj_g z)‖) • proj_g z)) k := funext fun z ↦ by
      have hsqrt : Real.sqrt (∑ k' : Fin (nGroup g.1), z ⟨g, k'⟩ ^ 2) =
          ‖WithLp.toLp 2 (proj_g z)‖ := by rw [← vecNorm_apply, vecNorm_eq_sqrt_sum_sq_ag]
      simp [proj_g, hsqrt, div_eq_mul_inv, mul_assoc]
    rw [hfun_eq]
    refine ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (nGroup g.1) ↦ ℝ)
      k).hasFDerivAt.comp z₀ hunit_g).congr_fderiv (ContinuousLinearMap.ext fun dz ↦ ?_)
    have hrhs_pi : (groupPiMatrix w β₀ S *ᵥ dz) ⟨g, k⟩ =
        (groupPiBlock (w g.1) (groupSlice β₀ g.1) *ᵥ fun k' ↦ dz ⟨g, k'⟩) k := by
      simp only [Matrix.mulVec, dotProduct, Fintype.sum_sigma]; rw [Finset.sum_eq_single g]
      · simp [groupPiMatrix_apply_same]
      · exact fun g' _ hg' ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [groupPiMatrix_apply_of_ne w β₀ S hg'.symm, zero_mul]
      · exact fun hg ↦ absurd (Finset.mem_univ g) hg
    have hDp : Dproj_g dz = fun k' ↦ dz ⟨g, k'⟩ := rfl
    simp only [L_Pi, ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, smul_apply,
      LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply, hDp, hrhs_pi, hproj_z₀,
      groupPiBlock_def, vecNorm_apply, Matrix.smul_mulVec, Pi.smul_apply]
  exact (hasFDerivAt_pi.mpr hcoord).congr_fderiv (by ext dz idx; rfl)

private theorem active_kkt_subgrad_ag {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {z : Fin n → ℝ}
    {γ : ℝ} {w : Fin G → ℝ} {S : Finset (Fin G)} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ)
    (hw : ∀ g, 0 ≤ w g) (hz : ∀ g : S, groupSlice (groupLassoEst X z γ w) g.1 ≠ 0) :
    let actZ : ActiveGroupIdx nGroup S → ℝ := fun idx ↦ groupLassoEst X z γ w ⟨idx.1.1, idx.2⟩
    (groupActiveDesign X S)ᵀ *ᵥ (z - groupLassoFitted X z γ w) =
      fun idx ↦ γ * (w idx.1.1 * (actZ idx /
        Real.sqrt (∑ k : Fin (nGroup idx.1.1), actZ ⟨idx.1, k⟩ ^ 2))) := by
  intro actZ
  have hkkt := (isGroupLassoKKT_iff X z γ w _).mp
    ((eq_groupLassoEst_iff_kkt (y := z) hX hγ hw _).mp rfl)
  ext ⟨g, k⟩
  have hact := congrFun (hkkt.1 g.1 (hz g)) k
  rw [← groupLassoFitted_def] at hact
  have hlhs : ((groupActiveDesign X S)ᵀ *ᵥ (z - groupLassoFitted X z γ w)) ⟨g, k⟩ =
      groupSlice (Xᵀ *ᵥ (z - groupLassoFitted X z γ w)) g.1 k := by
    simp [groupSlice_apply, Matrix.mulVec, dotProduct, groupActiveDesign_apply]
  have hsqrt : Real.sqrt (∑ k' : Fin (nGroup g.1), actZ ⟨g, k'⟩ ^ 2) =
      vecNorm (groupSlice (groupLassoEst X z γ w) g.1) := by
    rw [vecNorm_eq_sqrt_sum_sq_ag]; simp [actZ, groupSlice_apply]
  have hak : actZ ⟨g, k⟩ = groupSlice (groupLassoEst X z γ w) g.1 k :=
    (groupSlice_apply _ _ _).symm
  simp only [hlhs, hact, hsqrt, hak, Pi.smul_apply, smul_eq_mul]; ring

end Helpers

/-! ### 2. Theorem 6: Pointwise Fréchet Derivative and Stein Divergence -/

section Theorem6

variable {n G : ℕ} {nGroup : Fin G → ℕ}

private theorem differentiableAt_adaGroupLassoEst_of_isRegular
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {wMag wDeriv : Fin G → ℝ → ℝ}
    {y₀ : Fin n → ℝ} {γ : ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ)
    (hw : ∀ g r, 0 ≤ r → 0 ≤ wMag g r)
    (hreg : IsRegularGroupLasso X y₀ γ
      (fun g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X y₀) g))))
    (hcont_inact : ∀ g,
      g ∉ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y₀) →
      ContinuousAt (fun z ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))) y₀)
    (hLS_act : ∀ g ∈ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y₀),
      groupSlice (multipleOlsEstimate X y₀) g ≠ 0)
    (hderiv_act : ∀ g ∈ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y₀),
      HasDerivAt (wMag g) (wDeriv g (vecNorm (groupSlice (multipleOlsEstimate X y₀) g)))
        (vecNorm (groupSlice (multipleOlsEstimate X y₀) g))) :
    let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    DifferentiableAt ℝ (adaGroupLassoEst X wFun γ) y₀ ∧
      ∀ g ∉ groupActiveSet (adaGroupLassoEst X wFun γ y₀), ∀ k : Fin (nGroup g),
        fderiv ℝ (fun z ↦ adaGroupLassoEst X wFun γ z ⟨g, k⟩) y₀ = 0 := by
  intro wFun
  set β₀ := adaGroupLassoEst X wFun γ y₀
  set S := groupActiveSet β₀
  set X_S := groupActiveDesign X S
  set G_S := gramMatrix X_S
  set Pi_S := groupPiMatrix (wFun y₀) β₀ S
  have hwFun : ∀ z g, 0 ≤ wFun z g := fun z g ↦ hw g _ (vecNorm_nonneg _)
  have hcont_all : ∀ g : Fin G, ContinuousAt (fun z ↦ wFun z g) y₀ := fun g ↦
    if hg : g ∈ S then by
      have h1 : ContinuousAt (wMag g) (vecNorm (groupSlice (multipleOlsEstimate X y₀) g)) :=
        (hderiv_act g hg).continuousAt
      exact h1.comp (f := fun z ↦ vecNorm (groupSlice (multipleOlsEstimate X z) g))
        (continuousAt_vecNorm_groupSlice_ols X g y₀)
    else hcont_inact g hg
  let P := (Fin n → ℝ) × (S → ℝ)
  let u₀ : S → ℝ := fun g ↦ wFun y₀ g.1
  let z₀ : ActiveGroupIdx nGroup S → ℝ := fun idx ↦ β₀ ⟨idx.1.1, idx.2⟩
  let pt₀ : P × (ActiveGroupIdx nGroup S → ℝ) := ((y₀, u₀), z₀)
  let fstP := ContinuousLinearMap.fst ℝ P (ActiveGroupIdx nGroup S → ℝ)
  let sndP := ContinuousLinearMap.snd ℝ P (ActiveGroupIdx nGroup S → ℝ)
  let fstY := (ContinuousLinearMap.fst ℝ (Fin n → ℝ) (S → ℝ)).comp fstP
  let sndU := (ContinuousLinearMap.snd ℝ (Fin n → ℝ) (S → ℝ)).comp fstP
  let projS (idx : ActiveGroupIdx nGroup S) :=
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ActiveGroupIdx nGroup S ↦ ℝ) idx
  let projU (g : S) := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : S ↦ ℝ) g
  let F : P × (ActiveGroupIdx nGroup S → ℝ) → (ActiveGroupIdx nGroup S → ℝ) := fun p idx ↦
    -(X_Sᵀ *ᵥ (p.1.1 - X_S *ᵥ p.2)) idx +
      γ * (p.1.2 idx.1 * (p.2 idx / Real.sqrt (∑ k : Fin (nGroup idx.1.1), p.2 ⟨idx.1, k⟩ ^ 2)))
  have hcdf : ContDiffAt ℝ 1 F pt₀ := by
    rw [contDiffAt_pi]; intro ⟨g, k⟩
    have hlin : ContDiffAt ℝ 1 (fun p : P × (ActiveGroupIdx nGroup S → ℝ) ↦
        (-(X_Sᵀ *ᵥ (p.1.1 - X_S *ᵥ p.2))) ⟨g, k⟩) pt₀ :=
      ((projS ⟨g, k⟩).comp (-(LinearMap.toContinuousLinearMap (Matrix.toLin' X_Sᵀ)).comp
        (fstY - (LinearMap.toContinuousLinearMap (Matrix.toLin' X_S)).comp
          sndP))).contDiff.contDiffAt
    have hsq : ContDiffAt ℝ 1 (fun p : P × (ActiveGroupIdx nGroup S → ℝ) ↦
        ∑ k' : Fin (nGroup g.1), p.2 ⟨g, k'⟩ ^ 2) pt₀ :=
      ContDiffAt.sum fun k' _ ↦ (((projS ⟨g, k'⟩).comp sndP).contDiff.contDiffAt).pow 2
    have hsq_pos : (∑ k' : Fin (nGroup g.1), pt₀.2 ⟨g, k'⟩ ^ 2) ≠ 0 := by
      have heq_sq : (∑ k' : Fin (nGroup g.1), pt₀.2 ⟨g, k'⟩ ^ 2) =
          vecNorm (groupSlice β₀ g.1) ^ 2 := by rw [vecNorm_sq]; simp [pt₀, z₀, groupSlice_apply]
      rw [heq_sq]; exact pow_ne_zero 2 (vecNorm_pos_iff.mpr (mem_groupActiveSet_iff.mp g.2)).ne'
    have hnorm := (Real.contDiffAt_sqrt hsq_pos).comp pt₀ hsq
    have hnorm_ne : Real.sqrt (∑ k' : Fin (nGroup g.1), pt₀.2 ⟨g, k'⟩ ^ 2) ≠ 0 :=
      (Real.sqrt_pos.mpr (lt_of_le_of_ne (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
        hsq_pos.symm)).ne'
    exact hlin.add (contDiffAt_const.mul (((projU g).comp sndU).contDiff.contDiffAt.mul
      ((((projS ⟨g, k⟩).comp sndP).contDiff.contDiffAt).div hnorm hnorm_ne)))
  let L_inr : (ActiveGroupIdx nGroup S → ℝ) →L[ℝ] (ActiveGroupIdx nGroup S → ℝ) :=
    LinearMap.toContinuousLinearMap (Matrix.toLin' (G_S + γ • Pi_S))
  have hF_inr : fderiv ℝ F pt₀ ∘L
      ContinuousLinearMap.inr ℝ P (ActiveGroupIdx nGroup S → ℝ) = L_inr := by
    let g_sub : (ActiveGroupIdx nGroup S → ℝ) → (ActiveGroupIdx nGroup S → ℝ) := fun z idx ↦
      -(X_Sᵀ *ᵥ (y₀ - X_S *ᵥ z)) idx + γ * (u₀ idx.1 *
        (z idx / Real.sqrt (∑ k : Fin (nGroup idx.1.1), z ⟨idx.1, k⟩ ^ 2)))
    have hg_eq : g_sub = fun z ↦ F ((y₀, u₀), z) := rfl
    have hg_fd : HasFDerivAt g_sub L_inr z₀ := by
      let L1 : (ActiveGroupIdx nGroup S → ℝ) →L[ℝ] (ActiveGroupIdx nGroup S → ℝ) :=
        LinearMap.toContinuousLinearMap (Matrix.toLin' G_S)
      have h1 : HasFDerivAt (fun z ↦ -(X_Sᵀ *ᵥ (y₀ - X_S *ᵥ z))) L1 z₀ := by
        have hL1 : (fun z ↦ -(X_Sᵀ *ᵥ y₀) + L1 z) = fun z ↦ -(X_Sᵀ *ᵥ (y₀ - X_S *ᵥ z)) :=
          funext fun z ↦ funext fun idx ↦ by
            change -(X_Sᵀ *ᵥ y₀) idx + (G_S *ᵥ z) idx = _
            rw [Matrix.mulVec_sub, Matrix.mulVec_mulVec, ← gramMatrix_def]; simp; ring
        rw [← hL1]; exact L1.hasFDerivAt.const_add (-(X_Sᵀ *ᵥ y₀))
      have h2 := (hasFDerivAt_unitVec_block (w := wFun y₀) (β₀ := β₀) (S := S)
        (fun g hg ↦ mem_groupActiveSet_iff.mp hg)).const_smul γ
      have h2_eq : (fun (z : ActiveGroupIdx nGroup S → ℝ) (idx : ActiveGroupIdx nGroup S) ↦
          γ * (u₀ idx.1 * (z idx /
            Real.sqrt (∑ k : Fin (nGroup idx.1.1), z ⟨idx.1, k⟩ ^ 2)))) =
          (γ • fun (z : ActiveGroupIdx nGroup S → ℝ) (idx : ActiveGroupIdx nGroup S) ↦
            (wFun y₀ idx.1.1 /
              Real.sqrt (∑ k : Fin (nGroup idx.1.1), z ⟨idx.1, k⟩ ^ 2)) * z idx) :=
        funext fun z ↦ funext fun idx ↦ by dsimp only [u₀, Pi.smul_apply, smul_eq_mul]; ring
      have h2' : HasFDerivAt (fun (z : ActiveGroupIdx nGroup S → ℝ)
          (idx : ActiveGroupIdx nGroup S) ↦ γ * (u₀ idx.1 * (z idx /
            Real.sqrt (∑ k : Fin (nGroup idx.1.1), z ⟨idx.1, k⟩ ^ 2))))
          (γ • LinearMap.toContinuousLinearMap (Matrix.toLin' Pi_S)) z₀ := by
        rw [h2_eq]; exact h2
      refine (h1.add h2').congr_fderiv (ContinuousLinearMap.ext fun dz ↦ funext fun idx ↦ ?_)
      simp [L1, L_inr]
    have hcomp := (hcdf.differentiableAt (by decide)).hasFDerivAt.comp z₀
      ((hasFDerivAt_const (y₀, u₀) z₀).prodMk (hasFDerivAt_id z₀))
    have hcomp' : HasFDerivAt g_sub
        (fderiv ℝ F pt₀ ∘L ContinuousLinearMap.inr ℝ P (ActiveGroupIdx nGroup S → ℝ)) z₀ := by
      rw [hg_eq]
      exact hcomp.congr_fderiv (ContinuousLinearMap.ext fun _ ↦ rfl)
    exact hcomp'.unique hg_fd
  have hdet : IsUnit (G_S + γ • Pi_S).det := isUnit_iff_isUnit_det _ |>.mp
    (posDef_gramMatrix_add_smul (injective_groupActiveDesign hX S)
      (posSemidef_groupPiMatrix (w := wFun y₀) (fun g _ ↦ hwFun y₀ g)
        (fun g hg ↦ mem_groupActiveSet_iff.mp hg)) hγ).isUnit
  have hif₂ : (fderiv ℝ F pt₀ ∘L
      ContinuousLinearMap.inr ℝ P (ActiveGroupIdx nGroup S → ℝ)).IsInvertible := by
    rw [hF_inr]
    refine ContinuousLinearMap.IsInvertible.of_inverse
      (g := LinearMap.toContinuousLinearMap (Matrix.toLin' (G_S + γ • Pi_S)⁻¹))
      (ContinuousLinearMap.ext fun dz ↦ ?_) (ContinuousLinearMap.ext fun dz ↦ ?_)
    · change (G_S + γ • Pi_S) *ᵥ ((G_S + γ • Pi_S)⁻¹ *ᵥ dz) = dz
      rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
    · change (G_S + γ • Pi_S)⁻¹ *ᵥ ((G_S + γ • Pi_S) *ᵥ dz) = dz
      rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  let ψ := hcdf.implicitFunction (by decide : (1 : ℕ∞ω) ≠ 0) hif₂
  have hψ_diff : DifferentiableAt ℝ ψ (y₀, u₀) :=
    (hcdf.hasStrictFDerivAt_implicitFunction (by decide : (1 : ℕ∞ω) ≠ 0)
      hif₂).hasFDerivAt.differentiableAt
  let φ : (Fin n → ℝ) → P := fun z ↦ (z, fun g : S ↦ wFun z g.1)
  have hφ_diff : DifferentiableAt ℝ φ y₀ := differentiableAt_id.prodMk
    (differentiableAt_pi.mpr fun g ↦
      (hasFDerivAt_wMag_groupSlice (hLS_act g.1 g.2) (hderiv_act g.1 g.2)).differentiableAt)
  let actSol : (Fin n → ℝ) → (ActiveGroupIdx nGroup S → ℝ) :=
    fun z idx ↦ adaGroupLassoEst X wFun γ z ⟨idx.1.1, idx.2⟩
  have hact_grp (z : Fin n → ℝ) :
      actSol z = fun idx ↦ groupLassoEst X z γ (wFun z) ⟨idx.1.1, idx.2⟩ :=
    funext fun idx ↦ by dsimp only [actSol]; rw [adaGroupLassoEst_apply]
  have hcont_actSol : ContinuousAt actSol y₀ := continuousAt_pi.mpr fun idx ↦
    (continuous_apply (⟨idx.1.1, idx.2⟩ : GroupIdx nGroup)).continuousAt.comp
      (continuousAt_adaGroupLassoEst hX hγ hwFun hcont_all)
  have hev_S := eventually_adaGroupActiveSet_eq_of_isRegular hX hγ hwFun hcont_all hreg
  have hF_zero_of_S (z : Fin n → ℝ) (hzS : groupActiveSet (adaGroupLassoEst X wFun γ z) = S) :
      F (φ z, actSol z) = 0 := by
    have hmul : X_S *ᵥ actSol z = adaGroupLassoFitted X wFun γ z := by
      rw [hact_grp, adaGroupLassoFitted_apply]
      exact groupActiveDesign_mulVec_of_support X fun g hg ↦ by
        rw [← hzS, mem_groupActiveSet_iff, not_not, adaGroupLassoEst_apply] at hg; exact hg
    have hkkt_eq := active_kkt_subgrad_ag (S := S) hX hγ (hwFun z) (z := z) fun g ↦ by
      rw [← adaGroupLassoEst_apply]; exact mem_groupActiveSet_iff.mp (hzS.symm ▸ g.2)
    dsimp only [F, φ]; rw [hmul]
    simp only [adaGroupLassoFitted_apply, ← groupLassoFitted_def]
    ext idx; have hidx := congrFun hkkt_eq idx
    change -((X_Sᵀ *ᵥ (z - groupLassoFitted X z γ (wFun z))) idx) +
      γ * (wFun z idx.1.1 * (actSol z idx /
        Real.sqrt (∑ k : Fin (nGroup idx.1.1), actSol z ⟨idx.1, k⟩ ^ 2))) = 0
    rw [← hact_grp z] at hidx; linarith
  have hFpt_zero : F pt₀ = 0 := hF_zero_of_S y₀ rfl
  have hev_pull : ∀ᶠ z in 𝓝 y₀, F (φ z, actSol z) = F pt₀ ↔ ψ (φ z) = actSol z :=
    (hφ_diff.continuousAt.prodMk hcont_actSol).eventually
      (hcdf.eventually_apply_eq_iff_implicitFunction (by decide : (1 : ℕ∞ω) ≠ 0) hif₂)
  have hact_diff : DifferentiableAt ℝ actSol y₀ :=
    (hψ_diff.comp y₀ hφ_diff).congr_of_eventuallyEq (by
      filter_upwards [hev_S, hev_pull] with z hzS hiff
      exact (hiff.mp (by rw [hF_zero_of_S z hzS, hFpt_zero])).symm)
  have hinact_fd : ∀ g, g ∉ S → ∀ k : Fin (nGroup g),
      HasFDerivAt (fun z ↦ adaGroupLassoEst X wFun γ z ⟨g, k⟩) (0 : (Fin n → ℝ) →L[ℝ] ℝ) y₀ :=
    fun g hg k ↦ (hasFDerivAt_const (0 : ℝ) y₀).congr_of_eventuallyEq (by
      filter_upwards [hev_S] with z hzS
      have hg' : g ∉ groupActiveSet (adaGroupLassoEst X wFun γ z) := fun hmem ↦ by
        have hmem' : g ∈ groupActiveSet (adaGroupLassoEst X wFun γ y₀) := hzS ▸ hmem
        exact hg hmem'
      have h0 : groupSlice (adaGroupLassoEst X wFun γ z) g = 0 := by
        simpa [mem_groupActiveSet_iff] using hg'
      simpa only [groupSlice_apply, Pi.zero_apply] using congrFun h0 k)
  refine ⟨differentiableAt_pi.mpr fun ⟨g, k⟩ ↦ ?_, fun g hg k ↦ (hinact_fd g hg k).fderiv⟩
  by_cases hg : g ∈ S
  · exact (differentiableAt_pi.mp hact_diff) ⟨⟨g, hg⟩, k⟩
  · exact (hinact_fd g hg k).differentiableAt

private theorem hasFDerivAt_adaGroupLasso_rhs_coord
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {wMag wDeriv : Fin G → ℝ → ℝ}
    {y₀ : Fin n → ℝ} (γ : ℝ) (βhat : GroupIdx nGroup → ℝ) (S : Finset (Fin G))
    (hLS_act : ∀ g ∈ S, groupSlice (multipleOlsEstimate X y₀) g ≠ 0)
    (hderiv_act : ∀ g ∈ S,
      HasDerivAt (wMag g) (wDeriv g (vecNorm (groupSlice (multipleOlsEstimate X y₀) g)))
        (vecNorm (groupSlice (multipleOlsEstimate X y₀) g)))
    {actSol : (Fin n → ℝ) → (ActiveGroupIdx nGroup S → ℝ)}
    (hact₀ : ∀ idx, actSol y₀ idx = βhat ⟨idx.1.1, idx.2⟩)
    {Dβ_S : (Fin n → ℝ) →L[ℝ] (ActiveGroupIdx nGroup S → ℝ)}
    (hunit_fd : HasFDerivAt
      (fun z idx ↦ actSol z idx / Real.sqrt (∑ k : Fin (nGroup idx.1.1), actSol z ⟨idx.1, k⟩ ^ 2))
      ((LinearMap.toContinuousLinearMap
        (Matrix.toLin' (groupPiMatrix (fun _ ↦ 1) βhat S))).comp Dβ_S) y₀)
    (idx : ActiveGroupIdx nGroup S) :
    let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let βLS := multipleOlsEstimate X y₀
    let P_S := groupActiveDesign (X * (gramMatrix X)⁻¹) S
    let Pi_S := groupPiMatrix (wFun y₀) βhat S
    let Phi_S := groupPhiMatrix wDeriv βhat βLS S
    let projS := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ActiveGroupIdx nGroup S ↦ ℝ) idx
    HasFDerivAt (fun z ↦ γ * (wFun z idx.1.1 *
        (actSol z idx / Real.sqrt (∑ k : Fin (nGroup idx.1.1), actSol z ⟨idx.1, k⟩ ^ 2))))
      ((γ • (projS.comp ((LinearMap.toContinuousLinearMap (Matrix.toLin' Pi_S)).comp Dβ_S))) +
        (γ • (projS.comp ((LinearMap.toContinuousLinearMap (Matrix.toLin' Phi_S)).comp
          (LinearMap.toContinuousLinearMap (Matrix.toLin' P_Sᵀ)))))) y₀ := by
  rcases idx with ⟨g, k₀⟩
  intro wFun βLS P_S Pi_S Phi_S projS
  have hw_fd := hasFDerivAt_wMag_groupSlice (hLS_act g.1 g.2) (hderiv_act g.1 g.2)
  have hu_fd := projS.hasFDerivAt.comp y₀ hunit_fd
  refine ((hw_fd.mul hu_fd).const_mul γ).congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  have hsq : Real.sqrt (∑ k : Fin (nGroup g.1), actSol y₀ ⟨g, k⟩ ^ 2) =
      vecNorm (groupSlice βhat g.1) := by
    rw [vecNorm_eq_sqrt_sum_sq_ag]; simp [hact₀, groupSlice_apply]
  have hunit_val : (projS ∘ fun z idx ↦
        actSol z idx / Real.sqrt (∑ k : Fin (nGroup idx.1.1), actSol z ⟨idx.1, k⟩ ^ 2)) y₀ =
      groupSlice βhat g.1 k₀ / vecNorm (groupSlice βhat g.1) := by
    change actSol y₀ ⟨g, k₀⟩ / Real.sqrt (∑ k : Fin (nGroup g.1), actSol y₀ ⟨g, k⟩ ^ 2) = _
    rw [hsq, hact₀, groupSlice_apply]
  have hpi_val : (Pi_S *ᵥ Dβ_S h) ⟨g, k₀⟩ =
      wFun y₀ g.1 * ((groupPiMatrix (fun _ ↦ 1) βhat S *ᵥ Dβ_S h) ⟨g, k₀⟩) := by
    simp only [Pi_S, Matrix.mulVec, dotProduct, Fintype.sum_sigma]
    have hsum1 : (∑ g' : S, ∑ k : Fin (nGroup g'.1),
        groupPiMatrix (wFun y₀) βhat S ⟨g, k₀⟩ ⟨g', k⟩ * Dβ_S h ⟨g', k⟩) =
        ∑ k : Fin (nGroup g.1),
          groupPiBlock (wFun y₀ g.1) (groupSlice βhat g.1) k₀ k * Dβ_S h ⟨g, k⟩ := by
      rw [Finset.sum_eq_single g]
      · simp only [groupPiMatrix_apply_same]
      · exact fun g' _ hg' ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [groupPiMatrix_apply_of_ne _ βhat S hg'.symm, zero_mul]
      · exact fun hg ↦ absurd (Finset.mem_univ g) hg
    have hsum2 : (∑ g' : S, ∑ k : Fin (nGroup g'.1),
        groupPiMatrix (fun _ ↦ 1) βhat S ⟨g, k₀⟩ ⟨g', k⟩ * Dβ_S h ⟨g', k⟩) =
        ∑ k : Fin (nGroup g.1), groupPiBlock 1 (groupSlice βhat g.1) k₀ k * Dβ_S h ⟨g, k⟩ := by
      rw [Finset.sum_eq_single g]
      · simp only [groupPiMatrix_apply_same]
      · exact fun g' _ hg' ↦ Finset.sum_eq_zero fun _ _ ↦ by
          rw [groupPiMatrix_apply_of_ne _ βhat S hg'.symm, zero_mul]
      · exact fun hg ↦ absurd (Finset.mem_univ g) hg
    rw [hsum1, hsum2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_; simp [groupPiBlock_apply]; ring
  have hphi_val : (Phi_S *ᵥ (P_Sᵀ *ᵥ h)) ⟨g, k₀⟩ =
      (wDeriv g.1 (vecNorm (groupSlice βLS g.1)) / vecNorm (groupSlice βLS g.1)) *
        (∑ k : Fin (nGroup g.1),
          groupSlice βLS g.1 k * ((X * (gramMatrix X)⁻¹)ᵀ *ᵥ h) ⟨g.1, k⟩) *
        (groupSlice βhat g.1 k₀ / vecNorm (groupSlice βhat g.1)) := by
    have hP_mul (k : Fin (nGroup g.1)) :
        (P_Sᵀ *ᵥ h) ⟨g, k⟩ = ((X * (gramMatrix X)⁻¹)ᵀ *ᵥ h) ⟨g.1, k⟩ := by
      simp [P_S, Matrix.mulVec, dotProduct, groupActiveDesign_apply]
    change ∑ idx' : ActiveGroupIdx nGroup S, Phi_S ⟨g, k₀⟩ idx' * (P_Sᵀ *ᵥ h) idx' = _
    rw [Fintype.sum_sigma, Finset.sum_eq_single g]
    · simp only [Phi_S, groupPhiMatrix_apply_same, groupPhiBlock_apply]
      simp_rw [hP_mul, Finset.mul_sum, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ ↦ by ring
    · exact fun g' _ hg' ↦ Finset.sum_eq_zero fun _ _ ↦ by
        simp [Phi_S, groupPhiMatrix_def, Matrix.blockDiagonal'_apply, hg'.symm]
    · exact fun hg ↦ absurd (Finset.mem_univ g) hg
  simp only [add_apply, smul_apply, sum_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.proj_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
    smul_eq_mul]
  rw [hunit_val]
  dsimp only [projS]; simp only [ContinuousLinearMap.proj_apply]
  rw [hpi_val, hphi_val]
  dsimp only [wFun, βLS]; ring

/-- Pointwise Fréchet derivative of `adaGroupLassoFitted` from differentiability of
`adaGroupLassoEst` and vanishing inactive coordinate derivatives. -/
theorem hasFDerivAt_adaGroupLassoFitted_of_diff
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} {wMag wDeriv : Fin G → ℝ → ℝ}
    {y₀ : Fin n → ℝ} {γ : ℝ} (hX : Function.Injective X.mulVec) (hγ : 0 ≤ γ)
    (hw : ∀ g r, 0 ≤ r → 0 ≤ wMag g r)
    (hdiff : DifferentiableAt ℝ
      (adaGroupLassoEst X (fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))) γ)
      y₀)
    (hinact : ∀ g ∉ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y₀),
      ∀ k : Fin (nGroup g), fderiv ℝ (fun z ↦ adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ z ⟨g, k⟩) y₀ = 0)
    (hLS_act : ∀ g ∈ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y₀),
      groupSlice (multipleOlsEstimate X y₀) g ≠ 0)
    (hderiv_act : ∀ g ∈ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y₀),
      HasDerivAt (wMag g) (wDeriv g (vecNorm (groupSlice (multipleOlsEstimate X y₀) g)))
        (vecNorm (groupSlice (multipleOlsEstimate X y₀) g))) :
    let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let βLS := multipleOlsEstimate X y₀; let βhat := adaGroupLassoEst X wFun γ y₀
    let S := groupActiveSet βhat; let X_S := groupActiveDesign X S
    let M_S := X_S * (gramMatrix X_S)⁻¹
    let P_S := groupActiveDesign (X * (gramMatrix X)⁻¹) S
    let A := groupHatMatrix X S; let B := groupShrinkMatrix X (wFun y₀) βhat S
    let Phi_S := groupPhiMatrix wDeriv βhat βLS S
    HasFDerivAt (adaGroupLassoFitted X wFun γ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin'
        (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B)⁻¹ * (A - γ • (M_S * Phi_S * P_Sᵀ))))) y₀ := by
  intro wFun βLS βhat S X_S M_S P_S A B Phi_S
  let G_S := gramMatrix X_S
  let Pi_S := groupPiMatrix (wFun y₀) βhat S
  let Dβ := fderiv ℝ (adaGroupLassoEst X wFun γ) y₀
  let Dβ_S : (Fin n → ℝ) →L[ℝ] (ActiveGroupIdx nGroup S → ℝ) := ContinuousLinearMap.pi fun idx ↦
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : GroupIdx nGroup ↦ ℝ) ⟨idx.1.1, idx.2⟩).comp Dβ
  have hwFun : ∀ z g, 0 ≤ wFun z g := fun z g ↦ hw g _ (vecNorm_nonneg _)
  have hDβ : HasFDerivAt (adaGroupLassoEst X wFun γ) Dβ y₀ := hdiff.hasFDerivAt
  have hcoord_fd (idx : GroupIdx nGroup) : HasFDerivAt (fun z ↦ adaGroupLassoEst X wFun γ z idx)
      ((ContinuousLinearMap.proj idx).comp Dβ) y₀ :=
    (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : GroupIdx nGroup ↦ ℝ) idx).hasFDerivAt.comp
      y₀ hDβ
  let actSol : (Fin n → ℝ) → (ActiveGroupIdx nGroup S → ℝ) :=
    fun z idx ↦ adaGroupLassoEst X wFun γ z ⟨idx.1.1, idx.2⟩
  have hact_fd : HasFDerivAt actSol Dβ_S y₀ :=
    hasFDerivAt_pi.mpr fun idx ↦ hcoord_fd ⟨idx.1.1, idx.2⟩
  have hact₀ : ∀ idx, actSol y₀ idx = βhat ⟨idx.1.1, idx.2⟩ := fun _ ↦ rfl
  have hS_ne : ∀ g ∈ S, groupSlice βhat g ≠ 0 := fun g hg ↦ mem_groupActiveSet_iff.mp hg
  have hXS_mul (h : Fin n → ℝ) : X_S *ᵥ Dβ_S h = X *ᵥ Dβ h :=
    groupActiveDesign_mulVec_of_support X (S := S) (β := Dβ h) fun g hg ↦ funext fun k ↦ by
      rw [groupSlice_apply, Pi.zero_apply]
      have hfd := (hcoord_fd ⟨g, k⟩).fderiv; rw [hinact g hg k] at hfd
      simpa using congrFun (congrArg DFunLike.coe hfd.symm) h
  have hfit_raw : HasFDerivAt (adaGroupLassoFitted X wFun γ)
      ((LinearMap.toContinuousLinearMap (Matrix.toLin' X)).comp Dβ) y₀ := by
    rw [show adaGroupLassoFitted X wFun γ = fun z ↦ X *ᵥ adaGroupLassoEst X wFun γ z from
      funext fun z ↦ by rw [adaGroupLassoFitted_apply, ← adaGroupLassoEst_apply]]
    exact (LinearMap.toContinuousLinearMap (Matrix.toLin' X)).hasFDerivAt.comp y₀ hDβ
  have hev_act : ∀ᶠ z in 𝓝 y₀, ∀ g : S, groupSlice (adaGroupLassoEst X wFun γ z) g.1 ≠ 0 :=
    eventually_all.mpr fun g ↦ (continuousAt_pi.mpr fun k ↦ by
      simp only [groupSlice_apply]; exact (hcoord_fd ⟨g.1, k⟩).continuousAt).eventually_ne
      (hS_ne g.1 g.2)
  let lhsS : (Fin n → ℝ) → (ActiveGroupIdx nGroup S → ℝ) :=
    fun z ↦ X_Sᵀ *ᵥ (z - adaGroupLassoFitted X wFun γ z)
  let unitS : (Fin n → ℝ) → (ActiveGroupIdx nGroup S → ℝ) := fun z idx ↦
    actSol z idx / Real.sqrt (∑ k : Fin (nGroup idx.1.1), actSol z ⟨idx.1, k⟩ ^ 2)
  let rhsS : (Fin n → ℝ) → (ActiveGroupIdx nGroup S → ℝ) :=
    fun z idx ↦ γ * (wFun z idx.1.1 * unitS z idx)
  have heq_nhds : lhsS =ᶠ[𝓝 y₀] rhsS := hev_act.mono fun z hz ↦ by
    have hk := active_kkt_subgrad_ag (S := S) hX hγ (hwFun z) (z := z) fun g ↦ by
      simpa [adaGroupLassoEst_apply] using hz g
    ext idx
    have hidx := congrFun hk idx
    change (X_Sᵀ *ᵥ (z - adaGroupLassoFitted X wFun γ z)) idx = γ * (wFun z idx.1.1 * unitS z idx)
    rw [adaGroupLassoFitted_apply, ← groupLassoFitted_def]
    exact hidx.trans (by simp [unitS, actSol, adaGroupLassoEst_apply])
  have hlhs_fd : HasFDerivAt lhsS
      ((LinearMap.toContinuousLinearMap (Matrix.toLin' X_Sᵀ)).comp
        (ContinuousLinearMap.id ℝ (Fin n → ℝ) -
          (LinearMap.toContinuousLinearMap (Matrix.toLin' X)).comp Dβ)) y₀ :=
    (LinearMap.toContinuousLinearMap (Matrix.toLin' X_Sᵀ)).hasFDerivAt.comp y₀
      ((hasFDerivAt_id y₀).sub hfit_raw)
  have hunit_fd : HasFDerivAt unitS
      ((LinearMap.toContinuousLinearMap (Matrix.toLin' (groupPiMatrix (fun _ ↦ 1) βhat S))).comp
        Dβ_S) y₀ := by
    have hblk := hasFDerivAt_unitVec_block (w := fun _ : Fin G ↦ (1 : ℝ)) (β₀ := βhat) (S := S)
      hS_ne
    have hfun : unitS = (fun (z : ActiveGroupIdx nGroup S → ℝ) (idx : ActiveGroupIdx nGroup S) ↦
        (1 / Real.sqrt (∑ k : Fin (nGroup idx.1.1), z ⟨idx.1, k⟩ ^ 2)) * z idx) ∘ actSol :=
      funext fun z ↦ funext fun idx ↦ by
        dsimp only [unitS, Function.comp_apply]; rw [one_div, div_eq_mul_inv, mul_comm]
    have hact₀_fun : actSol y₀ = fun idx ↦ βhat ⟨idx.1.1, idx.2⟩ := funext hact₀
    rw [← hact₀_fun] at hblk
    rw [hfun]; exact hblk.comp y₀ hact_fd
  have hrhs_fd := hasFDerivAt_pi.mpr fun idx ↦ hasFDerivAt_adaGroupLasso_rhs_coord γ βhat S
    hLS_act hderiv_act hact₀ hunit_fd idx
  have hfd_eq := (hrhs_fd.congr_of_eventuallyEq heq_nhds).unique hlhs_fd
  have hkkt_deriv (h : Fin n → ℝ) : (G_S + γ • Pi_S) *ᵥ (Dβ_S h) =
      X_Sᵀ *ᵥ h - γ • (Phi_S *ᵥ (P_Sᵀ *ᵥ h)) := funext fun idx ↦ by
    have hidx := congrFun (congrFun (congrArg DFunLike.coe hfd_eq) h) idx
    simp only [ContinuousLinearMap.pi_apply, add_apply, smul_apply,
      ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, sub_apply,
      ContinuousLinearMap.id_apply, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      ← hXS_mul h, Matrix.mulVec_sub] at hidx
    rw [Matrix.mulVec_mulVec (Dβ_S h) X_Sᵀ X_S, ← gramMatrix_def] at hidx
    change (γ • (Pi_S *ᵥ (Dβ_S h))) idx + (γ • (Phi_S *ᵥ (P_Sᵀ *ᵥ h))) idx =
      (X_Sᵀ *ᵥ h - G_S *ᵥ (Dβ_S h)) idx at hidx
    simp only [Matrix.add_mulVec, Matrix.smul_mulVec, Pi.add_apply, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul] at hidx ⊢
    linarith
  have hPi_psd := posSemidef_groupPiMatrix (w := wFun y₀) (β := βhat) (S := S)
    (fun g _ ↦ hwFun y₀ g) hS_ne
  have hdet : IsUnit (G_S + γ • Pi_S).det := isUnit_iff_isUnit_det _ |>.mp
    (posDef_gramMatrix_add_smul (injective_groupActiveDesign hX S) hPi_psd hγ).isUnit
  have hDβS_eq (h : Fin n → ℝ) :
      Dβ_S h = (G_S + γ • Pi_S)⁻¹ *ᵥ (X_Sᵀ *ᵥ h - γ • (Phi_S *ᵥ (P_Sᵀ *ᵥ h))) := by
    rw [← hkkt_deriv h, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]
  have hpush : ((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B)⁻¹ * M_S =
      X_S * (G_S + γ • Pi_S)⁻¹ := by
    dsimp only [B, M_S, X_S, G_S, Pi_S]
    rw [groupShrinkMatrix_def]
    exact one_add_smul_inv_mul_eq (injective_groupActiveDesign hX S) hPi_psd hγ
  have hmat : X_S * ((G_S + γ • Pi_S)⁻¹ * X_Sᵀ) -
      γ • (X_S * ((G_S + γ • Pi_S)⁻¹ * (Phi_S * P_Sᵀ))) =
      ((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B)⁻¹ * (A - γ • (M_S * Phi_S * P_Sᵀ)) := by
    calc X_S * ((G_S + γ • Pi_S)⁻¹ * X_Sᵀ) -
          γ • (X_S * ((G_S + γ • Pi_S)⁻¹ * (Phi_S * P_Sᵀ)))
        = (X_S * (G_S + γ • Pi_S)⁻¹) * X_Sᵀ -
            γ • ((X_S * (G_S + γ • Pi_S)⁻¹) * (Phi_S * P_Sᵀ)) := by
          simp only [Matrix.mul_assoc]
      _ = (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B)⁻¹ * M_S) * X_Sᵀ -
            γ • ((((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B)⁻¹ * M_S) * (Phi_S * P_Sᵀ)) := by
          rw [← hpush]
      _ = ((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B)⁻¹ * (A - γ • (M_S * Phi_S * P_Sᵀ)) := by
          rw [Matrix.mul_sub, Matrix.mul_smul]
          congr 1
          · rw [Matrix.mul_assoc]; dsimp only [A, M_S]; rw [groupHatMatrix_def, Matrix.mul_assoc]
          · congr 1; simp only [Matrix.mul_assoc]
  refine hfit_raw.congr_fderiv (ContinuousLinearMap.ext fun h ↦ ?_)
  simp only [ContinuousLinearMap.comp_apply, LinearMap.coe_toContinuousLinearMap',
    Matrix.toLin'_apply]
  rw [← hXS_mul h, hDβS_eq h]
  calc X_S *ᵥ ((G_S + γ • Pi_S)⁻¹ *ᵥ (X_Sᵀ *ᵥ h - γ • (Phi_S *ᵥ (P_Sᵀ *ᵥ h))))
      = (X_S * ((G_S + γ • Pi_S)⁻¹ * X_Sᵀ)) *ᵥ h -
          (γ • (X_S * ((G_S + γ • Pi_S)⁻¹ * (Phi_S * P_Sᵀ)))) *ᵥ h := by
        simp only [Matrix.mulVec_sub, Matrix.mulVec_smul, Matrix.mulVec_mulVec, Matrix.smul_mulVec]
    _ = (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B)⁻¹ * (A - γ • (M_S * Phi_S * P_Sᵀ))) *ᵥ h := by
        rw [← Matrix.sub_mulVec, hmat]

/-- Trace identity equating the Jacobian trace in Theorem 6 (using `P_Sᵀ`) with
`adaGroupLassoDofEst` (using `M_Sᵀ`). -/
theorem trace_adaglasso_jacobian_eq_dof {X : Matrix (Fin n) (GroupIdx nGroup) ℝ}
    (hX : Function.Injective X.mulVec) (wMag wDeriv : Fin G → ℝ → ℝ)
    {γ : ℝ} (hγ : 0 ≤ γ) (hw : ∀ g r, 0 ≤ r → 0 ≤ wMag g r) (y : Fin n → ℝ) :
    let wFun : (Fin n → ℝ) → Fin G → ℝ :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let βLS := multipleOlsEstimate X y; let βhat := adaGroupLassoEst X wFun γ y
    let S := groupActiveSet βhat; let X_S := groupActiveDesign X S
    (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X (wFun y) βhat S)⁻¹ *
      (groupHatMatrix X S - γ • ((X_S * (gramMatrix X_S)⁻¹) *
        groupPhiMatrix wDeriv βhat βLS S *
          (groupActiveDesign (X * (gramMatrix X)⁻¹) S)ᵀ))).trace =
      adaGroupLassoDofEst X wMag wDeriv γ y := by
  intro wFun βLS βhat S X_S
  have hPi_psd := posSemidef_groupPiMatrix (w := wFun y) (β := βhat) (S := S)
    (fun g _ ↦ hw g _ (vecNorm_nonneg _)) (fun g hg ↦ mem_groupActiveSet_iff.mp hg)
  have htr_P := trace_one_add_smul_inv_mul_eq (injective_groupActiveDesign hX S) hPi_psd hγ
    (groupPhiMatrix wDeriv βhat βLS S) (groupActiveProj_transpose_mul_activeDesign hX S)
  have htr_M := trace_one_add_smul_inv_mul_eq (injective_groupActiveDesign hX S) hPi_psd hγ
    (groupPhiMatrix wDeriv βhat βLS S)
    (groupActiveDesign_mul_gramMatrix_inv_transpose_mul hX S)
  rw [adaGroupLassoDofEst_def, Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul]
  dsimp only [X_S, S, βhat, βLS, wFun] at htr_P htr_M ⊢
  rw [Matrix.mul_sub, Matrix.mul_smul, Matrix.trace_sub, Matrix.trace_smul]
  simp only [groupShrinkMatrix_def, groupAdaptMatrix_def] at htr_P htr_M ⊢
  rw [htr_P, htr_M]

/-- **Theorem 6 (Pointwise Fréchet Derivative, General Design)**
(`\label{th:df_adaglasso_general_weights}`): under full column rank, `0 ≤ γ`, regular point `y₀`,
continuity of inactive weights, and nonzero differentiable active OLS group norms,
`adaGroupLassoFitted X wFun γ` has Fréchet derivative
`(I_n + γ B)⁻¹ (A - γ M_S Φ_S P_Sᵀ)` at `y₀`. -/
theorem thm_df_adaglasso_general_weights_hasFDerivAt
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (hX : Function.Injective X.mulVec)
    {wMag wDeriv : Fin G → ℝ → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (hw : ∀ g r, 0 ≤ r → 0 ≤ wMag g r)
    {y₀ : Fin n → ℝ}
    (hreg : IsRegularGroupLasso X y₀ γ
      (fun g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X y₀) g))))
    (hcont_inact : ∀ g,
      g ∉ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y₀) →
      ContinuousAt (fun z ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))) y₀)
    (hLS_act : ∀ g ∈ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y₀),
      groupSlice (multipleOlsEstimate X y₀) g ≠ 0)
    (hderiv_act : ∀ g ∈ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y₀),
      HasDerivAt (wMag g) (wDeriv g (vecNorm (groupSlice (multipleOlsEstimate X y₀) g)))
        (vecNorm (groupSlice (multipleOlsEstimate X y₀) g))) :
    let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let βLS := multipleOlsEstimate X y₀; let βhat := adaGroupLassoEst X wFun γ y₀
    let S := groupActiveSet βhat; let X_S := groupActiveDesign X S
    let M_S := X_S * (gramMatrix X_S)⁻¹
    let P_S := groupActiveDesign (X * (gramMatrix X)⁻¹) S
    let A := groupHatMatrix X S; let B := groupShrinkMatrix X (wFun y₀) βhat S
    let Phi_S := groupPhiMatrix wDeriv βhat βLS S
    HasFDerivAt (adaGroupLassoFitted X wFun γ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin'
        (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • B)⁻¹ * (A - γ • (M_S * Phi_S * P_Sᵀ))))) y₀ := by
  obtain ⟨hdiff, hinact⟩ :=
    differentiableAt_adaGroupLassoEst_of_isRegular hX hγ hw hreg hcont_inact hLS_act hderiv_act
  exact hasFDerivAt_adaGroupLassoFitted_of_diff hX hγ hw hdiff hinact hLS_act hderiv_act

/-- **Theorem 6 (Pointwise Stein Divergence, General Design)**
(`\label{th:df_adaglasso_general_weights}`, `secs/2_theory.tex:179-192`): at any regular response
`y₀`, the Euclidean Adaptive Group Lasso fitted map is Fréchet differentiable and its Stein
divergence equals `adaGroupLassoDofEst X wMag wDeriv γ y₀`. -/
theorem thm_df_adaglasso_general_weights_fderiv
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (hX : Function.Injective X.mulVec)
    {wMag wDeriv : Fin G → ℝ → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (hw : ∀ g r, 0 ≤ r → 0 ≤ wMag g r)
    {y₀ : Fin n → ℝ}
    (hreg : IsRegularGroupLasso X y₀ γ
      (fun g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X y₀) g))))
    (hcont_inact : ∀ g,
      g ∉ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y₀) →
      ContinuousAt (fun z ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))) y₀)
    (hLS_act : ∀ g ∈ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y₀),
      groupSlice (multipleOlsEstimate X y₀) g ≠ 0)
    (hderiv_act : ∀ g ∈ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y₀),
      HasDerivAt (wMag g) (wDeriv g (vecNorm (groupSlice (multipleOlsEstimate X y₀) g)))
        (vecNorm (groupSlice (multipleOlsEstimate X y₀) g))) :
    let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    DifferentiableAt ℝ
        (fun z : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (adaGroupLassoFitted X wFun γ z.ofLp))
        (WithLp.toLp 2 y₀) ∧
      steinDivergence
        (fun z : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (adaGroupLassoFitted X wFun γ z.ofLp))
        (WithLp.toLp 2 y₀) = adaGroupLassoDofEst X wMag wDeriv γ y₀ := by
  intro wFun
  have hfd := thm_df_adaglasso_general_weights_hasFDerivAt hX hγ hw hreg hcont_inact hLS_act
    hderiv_act
  let eLp := PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin n ↦ ℝ)
  set βLS := multipleOlsEstimate X y₀; set βhat := adaGroupLassoEst X wFun γ y₀
  set S := groupActiveSet βhat; set X_S := groupActiveDesign X S
  set M_S := X_S * (gramMatrix X_S)⁻¹
  set P_S := groupActiveDesign (X * (gramMatrix X)⁻¹) S
  let M : Matrix (Fin n) (Fin n) ℝ :=
    ((1 : Matrix (Fin n) (Fin n) ℝ) + γ • groupShrinkMatrix X (wFun y₀) βhat S)⁻¹ *
      (groupHatMatrix X S - γ • (M_S * groupPhiMatrix wDeriv βhat βLS S * P_Sᵀ))
  let L_euclid : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
    eLp.symm.toContinuousLinearMap.comp
      ((LinearMap.toContinuousLinearMap (Matrix.toLin' M)).comp eLp.toContinuousLinearMap)
  have hg_euclid : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (adaGroupLassoFitted X wFun γ z.ofLp))
      L_euclid (WithLp.toLp 2 y₀) :=
    eLp.symm.toContinuousLinearMap.hasFDerivAt.comp (WithLp.toLp 2 y₀)
      (hfd.comp (WithLp.toLp 2 y₀) eLp.toContinuousLinearMap.hasFDerivAt)
  refine ⟨hg_euclid.differentiableAt, ?_⟩
  rw [steinDivergence_apply, hg_euclid.fderiv]
  have htr : (∑ i : Fin n, (L_euclid (EuclideanSpace.single i 1)).ofLp i) = M.trace := by
    rw [Matrix.trace]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have he_single : eLp (EuclideanSpace.single i (1 : ℝ)) = Pi.single i 1 := by
      ext j; simp [eLp, EuclideanSpace.single, PiLp.single_apply, Pi.single_apply]
    simp only [L_euclid, ContinuousLinearMap.comp_apply, ContinuousLinearEquiv.coe_coe,
      he_single, LinearMap.coe_toContinuousLinearMap', Matrix.toLin'_apply,
      Matrix.mulVec_single_one, Matrix.diag_apply]
    rfl
  exact htr.trans (trace_adaglasso_jacobian_eq_dof hX wMag wDeriv hγ hw y₀)

/-- **Theorem 6 (Orthonormal Pointwise Fréchet Derivative and Stein Divergence)**: under
`gramMatrix X = 1`, `P_S = M_S = X_S` and the Jacobian simplifies directly to
`(I_n + γ X_S Π_S X_Sᵀ)⁻¹ (X_S X_Sᵀ - γ X_S Φ_S X_Sᵀ)`. -/
theorem thm_df_adaglasso_ortho_general_weights_fderiv
    {X : Matrix (Fin n) (GroupIdx nGroup) ℝ} (hortho : gramMatrix X = 1)
    {wMag wDeriv : Fin G → ℝ → ℝ} {γ : ℝ} (hγ : 0 ≤ γ) (hw : ∀ g r, 0 ≤ r → 0 ≤ wMag g r)
    {y₀ : Fin n → ℝ}
    (hreg : IsRegularGroupLasso X y₀ γ
      (fun g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X y₀) g))))
    (hcont_inact : ∀ g,
      g ∉ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y₀) →
      ContinuousAt (fun z ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))) y₀)
    (hLS_act : ∀ g ∈ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y₀),
      groupSlice (multipleOlsEstimate X y₀) g ≠ 0)
    (hderiv_act : ∀ g ∈ groupActiveSet (adaGroupLassoEst X
        (fun z k ↦ wMag k (vecNorm (groupSlice (multipleOlsEstimate X z) k))) γ y₀),
      HasDerivAt (wMag g) (wDeriv g (vecNorm (groupSlice (multipleOlsEstimate X y₀) g)))
        (vecNorm (groupSlice (multipleOlsEstimate X y₀) g))) :
    let wFun : (Fin n → ℝ) → (Fin G → ℝ) :=
      fun z g ↦ wMag g (vecNorm (groupSlice (multipleOlsEstimate X z) g))
    let βLS := multipleOlsEstimate X y₀; let βhat := adaGroupLassoEst X wFun γ y₀
    let S := groupActiveSet βhat; let X_S := groupActiveDesign X S
    HasFDerivAt (adaGroupLassoFitted X wFun γ)
      (LinearMap.toContinuousLinearMap (Matrix.toLin'
        (((1 : Matrix (Fin n) (Fin n) ℝ) + γ • (X_S * groupPiMatrix (wFun y₀) βhat S * X_Sᵀ))⁻¹ *
          (X_S * X_Sᵀ - γ • (X_S * groupPhiMatrix wDeriv βhat βLS S * X_Sᵀ))))) y₀ ∧
      steinDivergence
        (fun z : EuclideanSpace ℝ (Fin n) ↦ WithLp.toLp 2 (adaGroupLassoFitted X wFun γ z.ofLp))
        (WithLp.toLp 2 y₀) = adaGroupLassoDofEst X wMag wDeriv γ y₀ := by
  have hX := injective_of_gramMatrix_eq_one_ag hortho
  have hfd := thm_df_adaglasso_general_weights_hasFDerivAt hX hγ hw hreg hcont_inact hLS_act
    hderiv_act
  have hdiv := (thm_df_adaglasso_general_weights_fderiv hX hγ hw hreg hcont_inact hLS_act
    hderiv_act).2
  dsimp only at hfd hdiv ⊢
  rw [groupShrinkMatrix_of_orthonormal hortho, groupHatMatrix_of_orthonormal hortho,
    groupActiveProj_eq_activeDesign_of_orthonormal hortho,
    gramMatrix_groupActiveDesign_of_orthonormal hortho, inv_one, Matrix.mul_one] at hfd
  exact ⟨hfd, hdiv⟩

end Theorem6

end Papers.arxiv_2511_21595
