module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xi Wang, Victor Solo, "Tangent Space
   Parametrization for Stochastic Differential Equations on SO(n)", arXiv:2504.12650 (v1),
   https://arxiv.org/abs/2504.12650v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2504_12650.ConvergenceHelpers
public import Papers.arxiv_2504_12650.OrthogonalityLyapunov
public import Papers.arxiv_2504_12650.SdeExtension
public import PaperLib.Probability.StochasticDifferentialEquation.MultidimLipschitz
public import TauCeti.Probability.Process.Filtration.AmbientNullAugmentation

import Papers.arxiv_2504_12650.ContinuousUpgrade
import PaperLib.Probability.HypoellipticDiffusion.TimeIntegralBounds
import PaperLib.Probability.HypoellipticDiffusion.WienerSpace
import PaperLib.Probability.StochasticCalculus.ItoProcess
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.Approx
import PaperLib.Probability.StochasticCalculus.MultidimItoFormula.OneDimIto
import PaperLib.Probability.StochasticDifferentialEquation.MonotoneCoercive

/-!
# $\mathrm{SO}(n)$-Invariance and Pathwise Uniqueness for the Extended Matrix Itô SDE

This module establishes global strong existence on $\mathrm{SO}(n)$ and pathwise uniqueness for the
Itô matrix SDE on $\mathrm{SO}(n)$ (`Eq. (2)`, `eq:SDE-I`, `main_new.tex`, `lines 113–123`):
$$dR(t) = R(t) B_{o,I}(R(t))\,dt + R(t) \sum_{j=1}^d B_j(R(t))\,dW_j(t), \qquad R(0) = R_0.$$

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Main declarations

- `Papers.arxiv_2504_12650.exists_multidimItoSDESolution_on_SO`:
  globally Lipschitz Euclidean Picard solution of the extended SDE `(soDriftVec, soDiffVec)`
  starting from `matToVec R₀`, together with almost-sure invariance on $\mathrm{SO}(n)$ for all
  $t \ge 0$ via Itô's formula applied to the Frobenius orthogonality Lyapunov function.
- `Papers.arxiv_2504_12650.IsSOItoSDESolution.isMultidimItoSDESolution`:
  every strong $\mathrm{SO}(n)$-valued solution `IsSOItoSDESolution` embeds via `matToVec` as an
  `IsMultidimItoSDESolution` of the globally Lipschitz extended SDE `(soDriftVec, soDiffVec)`.
- `Papers.arxiv_2504_12650.isSOItoSDESolution_indist`:
  pathwise uniqueness up to indistinguishability for any two strong solutions starting at `R₀`.
- `Papers.arxiv_2504_12650.exists_isSOItoSDESolution_ambientNullAugmentation`,
  `Papers.arxiv_2504_12650.exists_unique_isSOItoSDESolution_ambientNullAugmentation`:
  global strong existence and pathwise uniqueness of `IsSOItoSDESolution` on the ambient null
  augmentation `ℱ.ambientNullAugmentation P`.
- `Papers.arxiv_2504_12650.exists_isSOItoSDESolution_of_nullComplete`,
  `Papers.arxiv_2504_12650.exists_unique_isSOItoSDESolution_of_nullComplete`:
  global strong existence and pathwise uniqueness of `IsSOItoSDESolution` on `ℱ` directly when
  `ℱ` contains all ambient-measurable $P$-null sets.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset Set Matrix TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology InnerProductSpace Matrix.Norms.Frobenius

namespace Papers.arxiv_2504_12650

section SdeInvarianceHelpers

private lemma fderiv_orthLyapVec_soDiffVec_eq_zero {n d : ℕ}
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (L C : ℝ) (j : Fin d) (x : EuclideanSpace ℝ (Fin (n * n))) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (n * n)) ↦
        orthLyapMat ((vecToMatCLM n).toContinuousLinearMap y)) x
      (soDiffVec B L C j x) = 0 := by
  rw [fderiv_orthLyapMat_comp_apply]
  change fderiv ℝ (orthLyapMat (n := n)) (vecToMatCLM n x)
    (vecToMatCLM n (soDiffVec B L C j x)) = 0
  rw [vecToMatCLM_apply, vecToMatCLM_apply, soDiffVec_def, vecToMat_matToVec, soDiffMat_def]
  exact fderiv_orthLyapMat_mul_skew (vecToMat x) (truncSkewDiff B L C j (vecToMat x))
    (truncSkewDiff_mem_skewSymmSubmodule B L C j (vecToMat x))

private lemma ito_generator_orthLyapVec_eq_zero {n d : ℕ}
    (BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    (L C : ℝ) (x : EuclideanSpace ℝ (Fin (n * n))) :
    fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (n * n)) ↦
        orthLyapMat ((vecToMatCLM n).toContinuousLinearMap y)) x
      (soDriftVec BoI B L C x) +
      (1 / 2 : ℝ) * ∑ k : Fin d,
        fderiv ℝ (fderiv ℝ (fun y : EuclideanSpace ℝ (Fin (n * n)) ↦
          orthLyapMat ((vecToMatCLM n).toContinuousLinearMap y))) x
          (soDiffVec B L C k x) (soDiffVec B L C k x) = 0 := by
  rw [fderiv_orthLyapMat_comp_apply]
  simp_rw [fderiv2_orthLyapMat_comp_apply]
  change fderiv ℝ (orthLyapMat (n := n)) (vecToMatCLM n x)
      (vecToMatCLM n (soDriftVec BoI B L C x)) +
    (1 / 2 : ℝ) * ∑ k : Fin d,
      fderiv ℝ (fderiv ℝ (orthLyapMat (n := n))) (vecToMatCLM n x)
        (vecToMatCLM n (soDiffVec B L C k x)) (vecToMatCLM n (soDiffVec B L C k x)) = 0
  simp only [vecToMatCLM_apply, soDriftVec_def, soDiffVec_def, vecToMat_matToVec,
    soDriftMat_def, soDiffMat_def]
  exact ito_generator_orthLyapMat_eq_zero (vecToMat x)
    (truncSkewDrift BoI B L C (vecToMat x))
    (fun k ↦ truncSkewDiff B L C k (vecToMat x))
    (truncSkewDrift_mem_skewSymmSubmodule BoI B L C (vecToMat x))
    (fun k ↦ truncSkewDiff_mem_skewSymmSubmodule B L C k (vecToMat x))

private lemma orthLyapMat_eq_zero_of_mem_SO {n : ℕ}
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    orthLyapMat (R₀ : Matrix (Fin n) (Fin n) ℝ) = 0 :=
  (orthLyapMat_eq_zero_iff (R₀ : Matrix (Fin n) (Fin n) ℝ)).mpr
    ((Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp R₀.2.1)

private lemma ae_forall_le_orthLyapMat_eq_zero {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {L C : ℝ} (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ)
    {X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n * n))}
    (hX : IsMultidimItoSDESolution ℱ W P (hW.coord_isFilteredPreBrownianReal)
      (soDriftVec BoI B L C) (soDiffVec B L C) X
      (fun _ ↦ matToVec (R₀ : Matrix (Fin n) (Fin n) ℝ)))
    (T : ℝ≥0) :
    ∀ᵐ ω ∂P, ∀ t ≤ T, orthLyapMat (vecToMat (X t ω)) = 0 := by
  let hcW : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun k ↦ Filter.Eventually.of_forall (hcont k)
  let V : EuclideanSpace ℝ (Fin (n * n)) → ℝ :=
    fun y ↦ orthLyapMat ((vecToMatCLM n).toContinuousLinearMap y)
  have hV : ContDiff ℝ 2 V := contDiff_orthLyapMat_comp (vecToMatCLM n).toContinuousLinearMap
  have hStrong : IsStrongItoSDESolution hW (fun _ ↦ soDriftVec BoI B L C)
      (fun k _ ↦ soDiffVec B L C k)
      (fun _ ↦ matToVec (R₀ : Matrix (Fin n) (Fin n) ℝ)) X :=
    hX.isStrongItoSDESolution hW hcW
  have hito := (hStrong T).ito_formula_contDiff hcW hV
  have hdiff_zero : ∀ k : Fin d,
      (fun s ω' ↦ fderiv ℝ V (X s ω') (if s ≤ T then soDiffVec B L C k (X s ω') else 0)) =
        (0 : ℝ≥0 → Ω → ℝ) := by
    intro k
    ext s ω'
    dsimp only [Pi.zero_apply]
    split_ifs
    · exact fderiv_orthLyapVec_soDiffVec_eq_zero B L C k (X s ω')
    · exact map_zero _
  have hloc_zero : ∀ᵐ ω ∂P, ∀ t : ℝ≥0,
      multiLocalItoIntegral hW
        (fun k s ω' ↦ fderiv ℝ V (X s ω') (if s ≤ T then soDiffVec B L C k (X s ω') else 0))
        t ω = 0 := by
    have hcoord : ∀ k : Fin d,
        (hW.coord_isFilteredPreBrownianReal k).localItoIntegral (0 : ℝ≥0 → Ω → ℝ) ≡ᵐ[P] 0 :=
      fun k ↦ (hW.coord_isFilteredPreBrownianReal k).localItoIntegral_zero_indist (hcW k)
    filter_upwards [ae_all_iff.mpr hcoord] with ω hω t
    rw [multiLocalItoIntegral_apply]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    rw [hdiff_zero k]
    exact hω k t
  filter_upwards [hito, hloc_zero, hX.zero_ae_eq hcW] with ω hω hloc h0 t ht
  have hdrift_int :
      (∫ s in Set.Ioc 0 t, (fderiv ℝ V (X s ω) (soDriftVec BoI B L C (X s ω)) +
        (1 / 2 : ℝ) * ∑ k : Fin d,
          fderiv ℝ (fderiv ℝ V) (X s ω) (soDiffVec B L C k (X s ω))
            (soDiffVec B L C k (X s ω))) ∂nnvolume) = 0 := by
    have hfun : (fun s : ℝ≥0 ↦ fderiv ℝ V (X s ω) (soDriftVec BoI B L C (X s ω)) +
        (1 / 2 : ℝ) * ∑ k : Fin d,
          fderiv ℝ (fderiv ℝ V) (X s ω) (soDiffVec B L C k (X s ω))
            (soDiffVec B L C k (X s ω))) = fun _ ↦ (0 : ℝ) := by
      ext s
      exact ito_generator_orthLyapVec_eq_zero BoI B L C (X s ω)
    rw [hfun, integral_zero]
  have hsub : V (X t ω) - V (X 0 ω) = 0 := by
    rw [hω t ht, hloc t, hdrift_int, add_zero]
  have hV0 : V (X 0 ω) = 0 := by
    rw [h0]
    change orthLyapMat (vecToMatCLM n (matToVec (R₀ : Matrix (Fin n) (Fin n) ℝ))) = 0
    rw [vecToMatCLM_apply, vecToMat_matToVec]
    exact orthLyapMat_eq_zero_of_mem_SO R₀
  have hVt : V (X t ω) = 0 := by linarith
  simpa only [V, ContinuousLinearEquiv.coe_coe, vecToMatCLM_apply] using hVt

private lemma setIntegral_Ioc_nnvolume_eq_real (t : ℝ≥0) (f : ℝ≥0 → ℝ) :
    ∫ s in Set.Ioc 0 t, f s ∂nnvolume = ∫ s in Set.Ioc (0 : ℝ) (t : ℝ), f s.toNNReal := by
  rw [← timeMeasure_eq_nnvolume_restrict t, integral_timeMeasure_eq_setIntegral]

private lemma soDriftVec_matToVec_eq_on_SO {n d : ℕ}
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    soDriftVec BoI B L C (matToVec (R : Matrix (Fin n) (Fin n) ℝ)) =
      matToVec ((R : Matrix (Fin n) (Fin n) ℝ) * BoI (R : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [soDriftVec_def, vecToMat_matToVec, soDriftMat_eq_on_SO hSkew hLip hC R]

private lemma soDiffVec_matToVec_eq_on_SO {n d : ℕ}
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (j : Fin d) (R : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    soDiffVec B L C j (matToVec (R : Matrix (Fin n) (Fin n) ℝ)) =
      matToVec ((R : Matrix (Fin n) (Fin n) ℝ) * B j (R : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [soDiffVec_def, vecToMat_matToVec, soDiffMat_eq_on_SO hSkew hLip hC j R]

private lemma isStronglyPredictable_soDrift_coord {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    {R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ}
    {R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hR : IsSOItoSDESolution ℱ W P BoI B R₀ R) (i : Fin (n * n)) :
    IsStronglyPredictable ℱ
      (fun s ω ↦ (soDriftVec BoI B L C (matToVec (R s ω : Matrix (Fin n) (Fin n) ℝ))).ofLp i) := by
  obtain ⟨K, hK_drift, _⟩ := exists_lipschitzWith_soDrift_soDiff BoI B hLip.1 hC.1
  have hcoord_cont : Continuous (fun v : EuclideanSpace ℝ (Fin (n * n)) ↦ v.ofLp i) :=
    (continuous_apply i).comp (PiLp.continuous_ofLp 2 _)
  have hmap_cont : Continuous
      (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (soDriftVec BoI B L C (matToVec M)).ofLp i) := by
    have hfun : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (soDriftVec BoI B L C (matToVec M)).ofLp i) =
        (fun v : EuclideanSpace ℝ (Fin (n * n)) ↦ v.ofLp i) ∘
          (soDriftVec BoI B L C) ∘ (matToVecCLM n) := by
      ext M
      simp only [Function.comp_apply, matToVecCLM_apply]
    rw [hfun]
    exact hcoord_cont.comp (hK_drift.continuous.comp (matToVecCLM n).continuous)
  have had : StronglyAdapted ℱ
      (fun s ω ↦ (soDriftVec BoI B L C (matToVec (R s ω : Matrix (Fin n) (Fin n) ℝ))).ofLp i) := by
    intro s
    let _ : MeasurableSpace Ω := ℱ s
    exact (hmap_cont.measurable.comp (hR.adapted s)).stronglyMeasurable
  exact had.isStronglyPredictable_of_continuous fun ω ↦ hmap_cont.comp (hR.continuous_paths ω)

private lemma brownianIntegrable_soDrift_coord {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ}
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    {R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ}
    {R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hR : IsSOItoSDESolution ℱ W P BoI B R₀ R) (i : Fin (n * n)) :
    BrownianIntegrable ℱ P
      (fun s ω ↦ (soDriftVec BoI B L C (matToVec (R s ω : Matrix (Fin n) (Fin n) ℝ))).ofLp i) := by
  refine brownianIntegrable_of_bound (isStronglyPredictable_soDrift_coord hLip hC hR i)
    (K := C) fun s ω ↦ ?_
  rw [soDriftVec_matToVec_eq_on_SO hSkew hLip hC (R s ω)]
  change |((R s ω : Matrix (Fin n) (Fin n) ℝ) * BoI (R s ω : Matrix (Fin n) (Fin n) ℝ))
    (finProdFinEquiv.symm i).1 (finProdFinEquiv.symm i).2| ≤ C
  refine (matrix_entry_abs_le_frobenius _ _ _).trans ?_
  rw [frobenius_norm_so_mul (R s ω)]
  exact hC.2.1 (R s ω)

private lemma continuous_soDiffMat_entry {n d : ℕ}
    (B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ)
    {L C : ℝ} (hL : 0 ≤ L) (hC : 0 ≤ C) (j : Fin d) (p q : Fin n) :
    Continuous (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (soDiffMat B L C j M) p q) := by
  obtain ⟨K, _, hK_diff⟩ := exists_lipschitzWith_soDrift_soDiff (fun _ ↦ 0) B hL hC
  have hcomp : (fun M : Matrix (Fin n) (Fin n) ℝ ↦ (soDiffMat B L C j M) p q) =
      fun M ↦ (vecToMatCLM n (soDiffVec B L C j (matToVecCLM n M))) p q := by
    ext M
    rw [matToVecCLM_apply, soDiffVec_def, vecToMatCLM_apply, vecToMat_matToVec,
      vecToMat_matToVec]
  rw [hcomp]
  exact ((continuous_apply q).comp (continuous_apply p)).comp
    ((vecToMatCLM n).continuous.comp ((hK_diff j).continuous.comp (matToVecCLM n).continuous))

private lemma brownianIntegrable_soDiff_coord {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    {R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hR_ad : ∀ t : ℝ≥0, Measurable[ℱ t] (fun ω ↦ (R t ω : Matrix (Fin n) (Fin n) ℝ)))
    (hR_cont : ∀ ω : Ω, Continuous (fun t : ℝ≥0 ↦ (R t ω : Matrix (Fin n) (Fin n) ℝ)))
    (j : Fin d) (p q : Fin n) :
    BrownianIntegrable ℱ P (fun s ω ↦
      ((R s ω : Matrix (Fin n) (Fin n) ℝ) * B j (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q) := by
  have heq : (fun s ω ↦
      ((R s ω : Matrix (Fin n) (Fin n) ℝ) * B j (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q) =
      fun s ω ↦ (soDiffMat B L C j (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q := by
    ext s ω
    rw [soDiffMat_eq_on_SO hSkew hLip hC j (R s ω)]
  rw [heq]
  have hmap_cont := continuous_soDiffMat_entry B hLip.1 hC.1 j p q
  have had : StronglyAdapted ℱ
      (fun s ω ↦ (soDiffMat B L C j (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q) := by
    intro s
    let _ : MeasurableSpace Ω := ℱ s
    exact (hmap_cont.measurable.comp (hR_ad s)).stronglyMeasurable
  have hpred : IsStronglyPredictable ℱ
      (fun s ω ↦ (soDiffMat B L C j (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q) :=
    had.isStronglyPredictable_of_continuous fun ω ↦ hmap_cont.comp (hR_cont ω)
  refine brownianIntegrable_of_bound hpred (K := C) fun s ω ↦ ?_
  rw [soDiffMat_eq_on_SO hSkew hLip hC j (R s ω)]
  refine (matrix_entry_abs_le_frobenius _ p q).trans ?_
  rw [frobenius_norm_so_mul (R s ω)]
  exact hC.2.2 j (R s ω)

end SdeInvarianceHelpers

section MainResults

/-- Global strong existence and $\mathrm{SO}(n)$-invariance for the extended Euclidean matrix Itô
SDE `(soDriftVec, soDiffVec)` starting from `matToVec R₀`. -/
theorem exists_multidimItoSDESolution_on_SO {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∃ X : ℝ≥0 → Ω → EuclideanSpace ℝ (Fin (n * n)),
      IsMultidimItoSDESolution ℱ W P (hW.coord_isFilteredPreBrownianReal)
        (soDriftVec BoI B L C) (soDiffVec B L C) X
        (fun _ ↦ matToVec (R₀ : Matrix (Fin n) (Fin n) ℝ)) ∧
      (∀ᵐ ω ∂P, ∀ t : ℝ≥0, vecToMat (X t ω) ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ) := by
  obtain ⟨L_b, _, hb_lip⟩ := exists_lipschitz_soDriftVec BoI B hLip.1 hC.1
  obtain ⟨L_σ, _, hσ_lip⟩ := exists_lipschitz_soDiffVec B hLip.1 hC.1
  let hcW : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun k ↦ Filter.Eventually.of_forall (hcont k)
  have hX₀_meas : StronglyMeasurable[ℱ 0]
      (fun _ : Ω ↦ matToVec (R₀ : Matrix (Fin n) (Fin n) ℝ)) :=
    stronglyMeasurable_const
  have hX₀_lp : MemLp (fun _ : Ω ↦ matToVec (R₀ : Matrix (Fin n) (Fin n) ℝ)) 2 P :=
    memLp_const _
  obtain ⟨X, hX, _⟩ := ProbabilityTheory.exists_isMultidimItoSDESolution
    (hW := hW.coord_isFilteredPreBrownianReal) hcW hb_lip hσ_lip hX₀_meas hX₀_lp
  refine ⟨X, hX, ?_⟩
  have hlyap_nat : ∀ᵐ ω ∂P, ∀ m : ℕ, ∀ t ≤ (m : ℝ≥0), orthLyapMat (vecToMat (X t ω)) = 0 :=
    ae_all_iff.mpr fun m ↦ ae_forall_le_orthLyapMat_eq_zero hW hcont R₀ hX (m : ℝ≥0)
  filter_upwards [hX.ae_continuous, hX.zero_ae_eq hcW, hlyap_nat] with ω hω_cont hω_zero hω_lyap
  have hφ_cont : Continuous (fun t : ℝ≥0 ↦ vecToMat (X t ω)) := by
    have hfun : (fun t : ℝ≥0 ↦ vecToMat (X t ω)) = fun t ↦ vecToMatCLM n (X t ω) := by
      ext t i j
      rw [vecToMatCLM_apply]
    rw [hfun]
    exact (vecToMatCLM n).continuous.comp hω_cont
  have hφ0 : vecToMat (X 0 ω) ∈ Matrix.specialOrthogonalGroup (Fin n) ℝ := by
    rw [hω_zero, vecToMat_matToVec]
    exact R₀.2
  have hφ_orth : ∀ t : ℝ≥0, (vecToMat (X t ω))ᵀ * vecToMat (X t ω) = 1 := by
    intro t
    have hle : t ≤ (⌈(t : ℝ)⌉₊ : ℝ≥0) := by
      rw [← NNReal.coe_le_coe, NNReal.coe_natCast]
      exact Nat.le_ceil (t : ℝ)
    exact (orthLyapMat_eq_zero_iff (vecToMat (X t ω))).mp (hω_lyap ⌈(t : ℝ)⌉₊ t hle)
  exact specialOrthogonalGroup_of_continuous_orth_eq_one hφ_cont hφ0 hφ_orth

/-- Every strong $\mathrm{SO}(n)$-valued solution `IsSOItoSDESolution` embeds via `matToVec` as an
`IsMultidimItoSDESolution` of the globally Lipschitz extended SDE `(soDriftVec, soDiffVec)`. -/
theorem IsSOItoSDESolution.isMultidimItoSDESolution {n d : ℕ} {Ω : Type*}
    {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    {R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ}
    {R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hR : IsSOItoSDESolution ℱ W P BoI B R₀ R) :
    IsMultidimItoSDESolution ℱ W P (hW.coord_isFilteredPreBrownianReal)
      (soDriftVec BoI B L C) (soDiffVec B L C)
      (fun t ω ↦ matToVec (R t ω : Matrix (Fin n) (Fin n) ℝ))
      (fun _ ↦ matToVec (R₀ : Matrix (Fin n) (Fin n) ℝ)) := by
  rw [isMultidimItoSDESolution_iff, isVectorMultiItoProcess_iff]
  intro i
  rw [isMultiItoProcess_iff]
  let p : Fin n := (finProdFinEquiv.symm i).1
  let q : Fin n := (finProdFinEquiv.symm i).2
  have hX_coord : (fun t ω ↦ (matToVec (R t ω : Matrix (Fin n) (Fin n) ℝ)).ofLp i) =
      fun t ω ↦ (R t ω : Matrix (Fin n) (Fin n) ℝ) p q := rfl
  have hX₀_coord : (fun _ : Ω ↦ (matToVec (R₀ : Matrix (Fin n) (Fin n) ℝ)).ofLp i) =
      fun _ ↦ (R₀ : Matrix (Fin n) (Fin n) ℝ) p q := rfl
  have hdrift_coord :
      (fun s ω ↦ (soDriftVec BoI B L C (matToVec (R s ω : Matrix (Fin n) (Fin n) ℝ))).ofLp i) =
        fun s ω ↦ ((R s ω : Matrix (Fin n) (Fin n) ℝ) *
          BoI (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q := by
    ext s ω
    rw [soDriftVec_matToVec_eq_on_SO hSkew hLip hC (R s ω)]
    rfl
  have hdiff_coord : ∀ j : Fin d,
      (fun s ω ↦ (soDiffVec B L C j (matToVec (R s ω : Matrix (Fin n) (Fin n) ℝ))).ofLp i) =
        fun s ω ↦ ((R s ω : Matrix (Fin n) (Fin n) ℝ) *
          B j (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q := by
    intro j
    ext s ω
    rw [soDiffVec_matToVec_eq_on_SO hSkew hLip hC j (R s ω)]
    rfl
  refine ⟨stronglyMeasurable_const, memLp_const _, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have had : StronglyAdapted ℱ (fun t ω ↦ (R t ω : Matrix (Fin n) (Fin n) ℝ) p q) := by
      intro t
      let _ : MeasurableSpace Ω := ℱ t
      exact ((measurable_pi_apply q).comp ((measurable_pi_apply p).comp
        (hR.adapted t))).stronglyMeasurable
    exact hX_coord ▸ had.isStronglyPredictable_of_continuous fun ω ↦
      (continuous_apply q).comp ((continuous_apply p).comp (hR.continuous_paths ω))
  · exact Filter.Eventually.of_forall fun ω ↦
      (continuous_apply q).comp ((continuous_apply p).comp (hR.continuous_paths ω))
  · intro t
    have hm_t : Measurable[ℱ t] (fun ω ↦ (R t ω : Matrix (Fin n) (Fin n) ℝ) p q) := by
      let _ : MeasurableSpace Ω := ℱ t
      exact (measurable_pi_apply q).comp ((measurable_pi_apply p).comp (hR.adapted t))
    have hm : Measurable (fun ω ↦ (R t ω : Matrix (Fin n) (Fin n) ℝ) p q) :=
      hm_t.mono (ℱ.le t) le_rfl
    refine MemLp.of_bound hm.aestronglyMeasurable (Real.sqrt n)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs]
    exact (matrix_entry_abs_le_frobenius (R t ω : Matrix (Fin n) (Fin n) ℝ) p q).trans_eq
      (frobenius_norm_specialOrthogonalGroup (R t ω))
  · exact brownianIntegrable_soDrift_coord hSkew hLip hC hR i
  · intro j
    rw [hdiff_coord j]
    exact hR.ito_integrable j p q
  · intro t
    have hito_ae : ∀ᵐ ω ∂P, ∀ j : Fin d,
        hR.itoTerm j p q t ω =
          (hW.coord_isFilteredPreBrownianReal j).itoIntegral
            (fun s ω' ↦ ((R s ω' : Matrix (Fin n) (Fin n) ℝ) *
              B j (R s ω' : Matrix (Fin n) (Fin n) ℝ)) p q) t ω := by
      rw [ae_all_iff]
      intro j
      have hind := (hW.coord_isFilteredPreBrownianReal j).indist_of_isBrownianItoIntegral
        (Filter.Eventually.of_forall (hcont j)) (hR.ito_integrable j p q)
        (hR.is_ito_integral j p q)
      exact hind.ae_eq_eval t
    filter_upwards [hR.integral_eq t p q, hito_ae] with ω hω hito
    have hdrift_fun :
        (fun s ↦ (soDriftVec BoI B L C (matToVec (R s ω : Matrix (Fin n) (Fin n) ℝ))).ofLp i) =
          fun s ↦ ((R s ω : Matrix (Fin n) (Fin n) ℝ) *
            BoI (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q :=
      funext fun s ↦ congrFun (congrFun hdrift_coord s) ω
    rw [congrFun (congrFun hX_coord t) ω, congrFun hX₀_coord ω, hdrift_fun]
    simp_rw [hdiff_coord]
    rw [hω, setIntegral_Ioc_nnvolume_eq_real]
    congr 1
    exact Finset.sum_congr rfl fun j _ ↦ hito j

/-- Pathwise uniqueness up to indistinguishability for strong $\mathrm{SO}(n)$-valued solutions of
the Itô matrix SDE on $\mathrm{SO}(n)$. -/
theorem isSOItoSDESolution_indist {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {ℱ : Filtration ℝ≥0 mΩ}
    {W : Fin d → ℝ≥0 → Ω → ℝ} (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    {R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ}
    {R₁ R₂ : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hR₁ : IsSOItoSDESolution ℱ W P BoI B R₀ R₁)
    (hR₂ : IsSOItoSDESolution ℱ W P BoI B R₀ R₂) :
    ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R₁ t ω = R₂ t ω := by
  have hX₁ := hR₁.isMultidimItoSDESolution hW hcont hSkew hLip hC
  have hX₂ := hR₂.isMultidimItoSDESolution hW hcont hSkew hLip hC
  obtain ⟨L_b, _, hb_lip⟩ := exists_lipschitz_soDriftVec BoI B hLip.1 hC.1
  obtain ⟨L_σ, _, hσ_lip⟩ := exists_lipschitz_soDiffVec B hLip.1 hC.1
  have hind := hX₁.indist_of_ae_eq_init (fun j ↦ Filter.Eventually.of_forall (hcont j))
    hb_lip hσ_lip Filter.EventuallyEq.rfl hX₂
  filter_upwards [hind] with ω hω t
  apply Subtype.ext
  have hmat := congrArg vecToMat (hω t)
  simpa only [vecToMat_matToVec] using hmat

/-- Global strong existence of an `IsSOItoSDESolution` on the ambient null augmentation
`ℱ.ambientNullAugmentation P`. -/
theorem exists_isSOItoSDESolution_ambientNullAugmentation
    {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∃ R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
      Nonempty (IsSOItoSDESolution (ℱ.ambientNullAugmentation P) W P BoI B R₀ R) := by
  obtain ⟨X, hX, hX_so⟩ := exists_multidimItoSDESolution_on_SO hW hcont hLip hC R₀
  let hcW : ∀ k : Fin d, ∀ᵐ ω ∂P, Continuous (fun t ↦ W k t ω) :=
    fun k ↦ Filter.Eventually.of_forall (hcont k)
  have hX_ad : ∀ t : ℝ≥0, Measurable[ℱ t] (fun ω ↦ vecToMat (X t ω)) := by
    intro t
    have hfun : (fun ω ↦ vecToMat (X t ω)) = (vecToMatCLM n) ∘ (X t) := by
      ext ω p q
      simp [vecToMatCLM_apply]
    rw [hfun]
    let _ : MeasurableSpace Ω := ℱ t
    exact (vecToMatCLM n).continuous.measurable.comp
      (hX.isStronglyPredictable.stronglyAdapted t).measurable
  have hX_cont : ∀ᵐ ω ∂P, Continuous (fun t : ℝ≥0 ↦ vecToMat (X t ω)) := by
    filter_upwards [hX.ae_continuous] with ω hω
    have hfun : (fun t : ℝ≥0 ↦ vecToMat (X t ω)) = fun t ↦ vecToMatCLM n (X t ω) := by
      ext t p q
      rw [vecToMatCLM_apply]
    rw [hfun]
    exact (vecToMatCLM n).continuous.comp hω
  have hX_zero : ∀ᵐ ω ∂P, vecToMat (X 0 ω) = (R₀ : Matrix (Fin n) (Fin n) ℝ) := by
    filter_upwards [hX.zero_ae_eq hcW] with ω hω
    rw [hω, vecToMat_matToVec]
  obtain ⟨R, hR_init, hR_ad, hR_cont, hR_ae⟩ :=
    exists_continuous_adapted_so_modification_ambientNullAugmentation
      R₀ hX_ad hX_cont hX_zero hX_so
  let ℱ' := ℱ.ambientNullAugmentation P
  let hW' := hW.ambientNullAugmentation
  have hbi : ∀ (j : Fin d) (p q : Fin n),
      BrownianIntegrable ℱ' P (fun s ω ↦
        ((R s ω : Matrix (Fin n) (Fin n) ℝ) * B j (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q) :=
    fun j p q ↦ brownianIntegrable_soDiff_coord hSkew hLip hC hR_ad hR_cont j p q
  refine ⟨R, ⟨⟨hR_init, hR_ad, hR_cont, hbi,
    fun j p q ↦ (hW'.coord_isFilteredPreBrownianReal j).itoIntegral (fun s ω ↦
      ((R s ω : Matrix (Fin n) (Fin n) ℝ) * B j (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q),
    fun j p q ↦ (hW'.coord_isFilteredPreBrownianReal j).isBrownianItoIntegral_itoIntegral
      (hcW j) (hbi j p q),
    ?_⟩⟩⟩
  intro t p q
  let i : Fin (n * n) := finProdFinEquiv (p, q)
  have hito_eq : ∀ j : Fin d,
      (hW.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s ω ↦ (soDiffVec B L C j (X s ω)).ofLp i) ≡ᵐ[P]
      (hW'.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s ω ↦ ((R s ω : Matrix (Fin n) (Fin n) ℝ) *
          B j (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q) := by
    intro j
    have haug := ((hW.coord_isFilteredPreBrownianReal j).itoIntegral_ambientNullAugmentation_indist
      (hcW j) (hX.brownianIntegrable_diff j i)).symm
    refine haug.trans ?_
    refine (hW'.coord_isFilteredPreBrownianReal j).itoIntegral_congr_indist
      (hcW j)
      (brownianIntegrable_mono (ℱ.le_ambientNullAugmentation P) (hX.brownianIntegrable_diff j i))
      (hbi j p q).isStronglyPredictable fun T ↦ ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hR_ae] with ⟨s, ω⟩ hω
    change (soDiffVec B L C j (X s ω)).ofLp i =
      ((R s ω : Matrix (Fin n) (Fin n) ℝ) * B j (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q
    rw [soDiffVec_def, matToVec_apply]
    simp only [i, finProdFinEquiv.symm_apply_apply]
    rw [← hω s, soDiffMat_eq_on_SO hSkew hLip hC j (R s ω)]
  have hito_ae : ∀ᵐ ω ∂P, ∀ j : Fin d,
      (hW.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s ω' ↦ (soDiffVec B L C j (X s ω')).ofLp i) t ω =
      (hW'.coord_isFilteredPreBrownianReal j).itoIntegral
        (fun s ω' ↦ ((R s ω' : Matrix (Fin n) (Fin n) ℝ) *
          B j (R s ω' : Matrix (Fin n) (Fin n) ℝ)) p q) t ω :=
    ae_all_iff.mpr fun j ↦ (hito_eq j).ae_eq_eval t
  filter_upwards [hR_ae, (hX.isVectorMultiItoProcess i).ae_eq t, hito_ae] with
    ω hω_ae hω_eq hω_ito
  have hLHS : (R t ω : Matrix (Fin n) (Fin n) ℝ) p q = (X t ω).ofLp i := by
    rw [hω_ae t, vecToMat_apply]
  have hinit : (matToVec (R₀ : Matrix (Fin n) (Fin n) ℝ)).ofLp i =
      (R₀ : Matrix (Fin n) (Fin n) ℝ) p q := by
    rw [matToVec_apply]
    simp [i]
  have hdrift : (fun s ↦ (soDriftVec BoI B L C (X s ω)).ofLp i) =
      fun s ↦ ((R s ω : Matrix (Fin n) (Fin n) ℝ) *
        BoI (R s ω : Matrix (Fin n) (Fin n) ℝ)) p q := by
    ext s
    rw [soDriftVec_def, matToVec_apply]
    simp only [i, finProdFinEquiv.symm_apply_apply]
    rw [← hω_ae s, soDriftMat_eq_on_SO hSkew hLip hC (R s ω)]
  have hω_eq' : (X t ω).ofLp i =
      (matToVec (R₀ : Matrix (Fin n) (Fin n) ℝ)).ofLp i +
        (∫ s in Set.Ioc 0 t, (soDriftVec BoI B L C (X s ω)).ofLp i ∂nnvolume) +
        ∑ j : Fin d, (hW.coord_isFilteredPreBrownianReal j).itoIntegral
          (fun s ω' ↦ (soDiffVec B L C j (X s ω')).ofLp i) t ω := hω_eq
  rw [hLHS, hω_eq', hinit, hdrift, setIntegral_Ioc_nnvolume_eq_real]
  congr 1
  exact Finset.sum_congr rfl fun j _ ↦ hω_ito j

/-- Global strong existence and pathwise uniqueness of `IsSOItoSDESolution` on the ambient null
augmentation `ℱ.ambientNullAugmentation P`. -/
theorem exists_unique_isSOItoSDESolution_ambientNullAugmentation
    {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ} {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∃ R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
      Nonempty (IsSOItoSDESolution (ℱ.ambientNullAugmentation P) W P BoI B R₀ R) ∧
      ∀ R' : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
        IsSOItoSDESolution (ℱ.ambientNullAugmentation P) W P BoI B R₀ R' →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω = R' t ω := by
  obtain ⟨R, ⟨hR⟩⟩ :=
    exists_isSOItoSDESolution_ambientNullAugmentation hW hcont hSkew hLip hC R₀
  exact ⟨R, ⟨hR⟩, fun R' hR' ↦
    isSOItoSDESolution_indist hW.ambientNullAugmentation hcont hSkew hLip hC hR hR'⟩

/-- Global strong existence of `IsSOItoSDESolution` on `ℱ` directly when `ℱ` contains all
ambient-measurable $P$-null events. -/
theorem exists_isSOItoSDESolution_of_nullComplete
    {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ}
    (hℱ_null : ∀ (t : ℝ≥0) (s : Set Ω), MeasurableSet s → P s = 0 → MeasurableSet[ℱ t] s)
    {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∃ R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
      Nonempty (IsSOItoSDESolution ℱ W P BoI B R₀ R) := by
  obtain ⟨R, ⟨hR⟩⟩ :=
    exists_isSOItoSDESolution_ambientNullAugmentation hW hcont hSkew hLip hC R₀
  rw [ℱ.ambientNullAugmentation_eq_self P hℱ_null] at hR
  exact ⟨R, ⟨hR⟩⟩

/-- Global strong existence and pathwise uniqueness of `IsSOItoSDESolution` on `ℱ` directly when
`ℱ` contains all ambient-measurable $P$-null events. -/
theorem exists_unique_isSOItoSDESolution_of_nullComplete
    {n d : ℕ} {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    {ℱ : Filtration ℝ≥0 mΩ}
    (hℱ_null : ∀ (t : ℝ≥0) (s : Set Ω), MeasurableSet s → P s = 0 → MeasurableSet[ℱ t] s)
    {W : Fin d → ℝ≥0 → Ω → ℝ}
    (hW : IsFilteredIndepPreBrownian ℱ W P)
    (hcont : ∀ j : Fin d, ∀ ω : Ω, Continuous (W j · ω))
    {BoI : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    {B : Fin d → Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ}
    (hSkew : IsSkewTangentCoeff BoI B)
    {L C : ℝ} (hLip : IsFrobeniusLipschitzCoeff BoI B L)
    (hC : IsFrobeniusBoundedCoeff BoI B C)
    (R₀ : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∃ R : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
      Nonempty (IsSOItoSDESolution ℱ W P BoI B R₀ R) ∧
      ∀ R' : ℝ≥0 → Ω → Matrix.specialOrthogonalGroup (Fin n) ℝ,
        IsSOItoSDESolution ℱ W P BoI B R₀ R' →
        ∀ᵐ ω ∂P, ∀ t : ℝ≥0, R t ω = R' t ω := by
  obtain ⟨R, ⟨hR⟩, huniq⟩ :=
    exists_unique_isSOItoSDESolution_ambientNullAugmentation hW hcont hSkew hLip hC R₀
  rw [ℱ.ambientNullAugmentation_eq_self P hℱ_null] at hR huniq
  exact ⟨R, ⟨hR⟩, huniq⟩

end MainResults

end Papers.arxiv_2504_12650
