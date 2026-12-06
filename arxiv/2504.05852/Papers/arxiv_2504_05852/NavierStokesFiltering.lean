module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nikolaj T. Mücke, Benjamin Sanderse,
   "Physics-aware generative models for turbulent fluid flows through energy-consistent
   stochastic interpolants", arXiv:2504.05852 (v1), https://arxiv.org/abs/2504.05852. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Analysis.PDE.ConservativeConvection
public import PaperLib.Analysis.PDE.IncompressibleFluid
public import PaperLib.Analysis.PDE.LinearizedConvection
public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Convolution
public import Mathlib.Probability.Kernel.Composition.MeasureComp
public import Papers.arxiv_2504_05852.NavierStokesEnergy
public import TauCeti.Analysis.Convolution.Basic
public import TauCeti.Probability.MarkovChain.Filtered.Basic
public import TauCeti.Probability.Process.MarkovChain

import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Spatial Convolutional Filtering, Filtered Navier–Stokes Balance, and Forecasting Chains

Formalization of Appendix A.2 (`sections/appendix_NS.tex`, lines 28–47: filtered
divergence-freeness, commutator error, filtered energy balance, and sign-indefiniteness of
subgrid energy exchange) and Section 2.1 discrete DNS/closure and conditional forecasting
(`sections/preliminaries.tex`, Equations (3)–(5), lines 15–36) of
Nikolaj T. Mücke and Benjamin Sanderse (`arXiv:2504.05852v1`) on `EuclideanSpace ℝ (Fin d)` using
`MeasureTheory.convolution`, `TauCeti.PDE`, `Laplacian.laplacian`, and `TauCeti.Probability`.
-/

public section
noncomputable section

namespace Papers.arxiv_2504_05852

open ContinuousLinearMap Filter InnerProductSpace Laplacian MeasureTheory ProbabilityTheory Set
open PaperLib.Analysis.PDE TauCeti.PDE TauCeti.Probability
open scoped Convolution ENNReal NNReal RealInnerProductSpace Topology

/-! ### 1. Convolutional Filter Calculus, Commutation, and Periodic Bounds -/

section ConvolutionalFiltering

variable {d : ℕ}

private lemma int_shift_bdd {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Integrable G volume)
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : Continuous g) {M : ℝ} (hM : ∀ z, ‖g z‖ ≤ M)
    (x : EuclideanSpace ℝ (Fin d)) : Integrable (fun y ↦ G y • g (x - y)) volume :=
  (hG.norm.mul_const (max M 0)).mono'
    (hG.aestronglyMeasurable.smul
      (hg.comp (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (.of_forall fun y ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((hM _).trans (le_max_left M 0)) (norm_nonneg _))

/-- Coordinatewise evaluation of vector convolution `(G ⋆ u) x i = (G ⋆ (fun z ↦ u z i)) x`. -/
theorem convolution_lsmul_euclidean_apply {m : ℕ} {G : EuclideanSpace ℝ (Fin d) → ℝ}
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin m)} {x : EuclideanSpace ℝ (Fin d)}
    (hint : ConvolutionExistsAt G u x (lsmul ℝ ℝ) volume) (i : Fin m) :
    ((G ⋆[lsmul ℝ ℝ, volume] u) x) i =
      (G ⋆[lsmul ℝ ℝ, volume] fun z ↦ u z i) x := by
  simpa [convolution_lsmul] using
    ((EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hint.integrable).symm

private lemma convolutionExists_lsmul_of_continuous_bounded {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Integrable G volume)
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : Continuous g) {M : ℝ} (hM : ∀ z, ‖g z‖ ≤ M) :
    ConvolutionExists G g (lsmul ℝ ℝ) volume :=
  MeasureTheory.convolutionExists_of_integrable_of_ae_norm_le (lsmul ℝ ℝ) hG hg.aestronglyMeasurable
    (.of_forall hM)

/-- Fréchet derivative of `G ⋆ g` equals `G ⋆ (fderiv ℝ g)` for bounded `C¹` `g` with bounded
derivative. -/
theorem hasFDerivAt_convolution_lsmul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Integrable G volume)
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : ContDiff ℝ 1 g) (hgb : ∃ M, ∀ z, ‖g z‖ ≤ M)
    (hg'b : ∃ C, ∀ z, ‖fderiv ℝ g z‖ ≤ C) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (G ⋆[lsmul ℝ ℝ, volume] g)
      ((G ⋆[lsmul ℝ ℝ, volume] fderiv ℝ g) x) x := by
  rcases hgb with ⟨M, hM⟩
  rcases hg'b with ⟨C, hC⟩
  have hsub (z : EuclideanSpace ℝ (Fin d)) : Continuous (fun y ↦ z - y) :=
    continuous_const.sub continuous_id
  have hconv : (G ⋆[lsmul ℝ ℝ, volume] g) = fun z ↦ ∫ y, G y • g (z - y) :=
    funext fun z ↦ convolution_lsmul ..
  have hconv' : (G ⋆[lsmul ℝ ℝ, volume] fderiv ℝ g) x = ∫ y, G y • fderiv ℝ g (x - y) :=
    convolution_lsmul ..
  rw [hconv, hconv']
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun z y ↦ G y • g (z - y))
    (F' := fun z y ↦ G y • fderiv ℝ g (z - y)) (s := univ) univ_mem
    (.of_forall fun z ↦ hG.aestronglyMeasurable.smul
      (hg.continuous.comp (hsub z)).aestronglyMeasurable)
    (int_shift_bdd hG hg.continuous hM x)
    (hG.aestronglyMeasurable.smul
      ((hg.continuous_fderiv one_ne_zero).comp (hsub x)).aestronglyMeasurable)
    (.of_forall fun y z _ ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((hC _).trans (le_max_left C 0)) (norm_nonneg _))
    (hG.norm.mul_const (max C 0))
    (.of_forall fun y z _ ↦ ?_)
  have hsh : HasFDerivAt (fun w : EuclideanSpace ℝ (Fin d) ↦ w - y)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin d))) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).sub_const y
  have hd : HasFDerivAt (fun w ↦ g (w - y)) (fderiv ℝ g (z - y)) z := by
    have h := (hg.differentiable one_ne_zero (z - y)).hasFDerivAt.comp z hsh
    rw [ContinuousLinearMap.comp_id] at h
    exact h
  exact hd.const_smul (G y)

/-- Equality `fderiv ℝ (G ⋆ g) = G ⋆ fderiv ℝ g` for bounded `C¹` `g` with bounded derivative. -/
theorem fderiv_convolution_lsmul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Integrable G volume)
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : ContDiff ℝ 1 g) (hgb : ∃ M, ∀ z, ‖g z‖ ≤ M)
    (hg'b : ∃ C, ∀ z, ‖fderiv ℝ g z‖ ≤ C) :
    fderiv ℝ (G ⋆[lsmul ℝ ℝ, volume] g) = G ⋆[lsmul ℝ ℝ, volume] fderiv ℝ g :=
  funext fun x ↦ (hasFDerivAt_convolution_lsmul hG hg hgb hg'b x).fderiv

/-- Directional derivative of `G ⋆ g` along `v` equals `G ⋆ (fun z ↦ fderiv ℝ g z v)`. -/
theorem fderiv_convolution_lsmul_apply {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Integrable G volume)
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : ContDiff ℝ 1 g) (hgb : ∃ M, ∀ z, ‖g z‖ ≤ M)
    (hg'b : ∃ C, ∀ z, ‖fderiv ℝ g z‖ ≤ C) (x v : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (G ⋆[lsmul ℝ ℝ, volume] g) x v =
      (G ⋆[lsmul ℝ ℝ, volume] fun z ↦ fderiv ℝ g z v) x := by
  rcases hg'b with ⟨C, hC⟩
  rw [fderiv_convolution_lsmul hG hg hgb ⟨C, hC⟩, convolution_lsmul, convolution_lsmul,
    ContinuousLinearMap.integral_apply
      (int_shift_bdd hG (hg.continuous_fderiv one_ne_zero) hC x) v]
  rfl

/-- Spatial convolution `G ⋆ g` is `C¹` when `G ∈ L¹` and `g ∈ C¹` has bounded value and
derivative. -/
theorem contDiff_one_convolution_lsmul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Integrable G volume)
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : ContDiff ℝ 1 g) (hgb : ∃ M, ∀ z, ‖g z‖ ≤ M)
    (hg'b : ∃ C, ∀ z, ‖fderiv ℝ g z‖ ≤ C) :
    ContDiff ℝ 1 (G ⋆[lsmul ℝ ℝ, volume] g) := by
  rcases hg'b with ⟨C, hC⟩
  rw [contDiff_one_iff_fderiv]
  refine ⟨fun x ↦ (hasFDerivAt_convolution_lsmul hG hg hgb ⟨C, hC⟩ x).differentiableAt, ?_⟩
  rw [fderiv_convolution_lsmul hG hg hgb ⟨C, hC⟩,
    show (G ⋆[lsmul ℝ ℝ, volume] fderiv ℝ g) = fun x ↦ ∫ y, G y • fderiv ℝ g (x - y) from
      funext fun x ↦ convolution_lsmul ..]
  refine MeasureTheory.continuous_of_dominated (bound := fun y ↦ ‖G y‖ * max C 0)
    (fun x ↦ hG.aestronglyMeasurable.smul ((hg.continuous_fderiv one_ne_zero).comp
      (continuous_const.sub continuous_id)).aestronglyMeasurable)
    (fun x ↦ .of_forall fun y ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left ((hC _).trans (le_max_left C 0)) (norm_nonneg _))
    (hG.norm.mul_const (max C 0))
    (.of_forall fun y ↦
      ((hg.continuous_fderiv one_ne_zero).comp (continuous_sub_right y)).const_smul (G y))

/-- Spatial convolution `G ⋆ g` is `C²` when `G ∈ L¹` and `g ∈ C²` has bounded value, first,
and second derivatives. -/
theorem contDiff_two_convolution_lsmul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Integrable G volume)
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : ContDiff ℝ 2 g) (hgb : ∃ M, ∀ z, ‖g z‖ ≤ M)
    (hg'b : ∃ C₁, ∀ z, ‖fderiv ℝ g z‖ ≤ C₁)
    (hg''b : ∃ C₂, ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ C₂) :
    ContDiff ℝ 2 (G ⋆[lsmul ℝ ℝ, volume] g) := by
  rw [show (2 : WithTop ℕ∞) = 1 + 1 from rfl, contDiff_succ_iff_fderiv]
  refine ⟨(contDiff_one_convolution_lsmul hG (hg.of_le one_le_two) hgb hg'b).differentiable
    one_ne_zero, by simp, ?_⟩
  rw [fderiv_convolution_lsmul hG (hg.of_le one_le_two) hgb hg'b]
  exact contDiff_one_convolution_lsmul hG (hg.fderiv_right (m := 1) (by norm_num)) hg'b hg''b

/-- Coordinate partial derivatives commute with `G ⋆ ·`:
`∂_j (G ⋆ g) x = (G ⋆ ∂_j g) x`. -/
theorem partialDeriv_convolution_lsmul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Integrable G volume)
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : ContDiff ℝ 1 g) (hgb : ∃ M, ∀ z, ‖g z‖ ≤ M)
    (hg'b : ∃ C, ∀ z, ‖fderiv ℝ g z‖ ≤ C) (j : Fin d) (x : EuclideanSpace ℝ (Fin d)) :
    partialDeriv j (G ⋆[lsmul ℝ ℝ, volume] g) x =
      (G ⋆[lsmul ℝ ℝ, volume] partialDeriv j g) x :=
  fderiv_convolution_lsmul_apply hG hg hgb hg'b x (EuclideanSpace.single j 1)

private lemma norm_euclideanSingle (j : Fin d) :
    ‖EuclideanSpace.single j (1 : ℝ)‖ = 1 :=
  (EuclideanSpace.orthonormal_single (𝕜 := ℝ) (ι := Fin d)).1 j

private lemma partialDeriv_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin d) → F} {C : ℝ} (hC : ∀ z, ‖fderiv ℝ g z‖ ≤ C)
    (j : Fin d) (z : EuclideanSpace ℝ (Fin d)) : ‖partialDeriv j g z‖ ≤ max C 0 := by
  rw [partialDeriv_apply]
  exact ((fderiv ℝ g z).le_opNorm _).trans (by
    simpa [norm_euclideanSingle] using (hC z).trans (le_max_left C 0))

private lemma fderiv_partialDeriv_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : ContDiff ℝ 2 g) {C₂ : ℝ}
    (hC₂ : ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ C₂) (j : Fin d) (z : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (partialDeriv j g) z‖ ≤ max C₂ 0 := by
  let ev : (EuclideanSpace ℝ (Fin d) →L[ℝ] F) →L[ℝ] F :=
    ContinuousLinearMap.apply ℝ F (EuclideanSpace.single j (1 : ℝ))
  have hfd : DifferentiableAt ℝ (fderiv ℝ g) z :=
    (hg.fderiv_right (m := 1) (by norm_num)).differentiable one_ne_zero z
  rw [show partialDeriv j g = ev ∘ fderiv ℝ g from funext fun _ ↦ rfl,
    (ev.hasFDerivAt.comp z hfd.hasFDerivAt).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (le_max_right C₂ 0) fun v ↦ ?_
  calc ‖(fderiv ℝ (fderiv ℝ g) z v) (EuclideanSpace.single j (1 : ℝ))‖
      ≤ ‖fderiv ℝ (fderiv ℝ g) z v‖ * ‖EuclideanSpace.single j (1 : ℝ)‖ :=
        (fderiv ℝ (fderiv ℝ g) z v).le_opNorm _
    _ ≤ (‖fderiv ℝ (fderiv ℝ g) z‖ * ‖v‖) * 1 := by
        gcongr
        · exact (fderiv ℝ (fderiv ℝ g) z).le_opNorm v
        · rw [norm_euclideanSingle]
    _ ≤ max C₂ 0 * ‖v‖ := by
        rw [mul_one]
        exact mul_le_mul_of_nonneg_right ((hC₂ z).trans (le_max_left C₂ 0)) (norm_nonneg v)

/-- Spatial gradient commutes with `G ⋆ ·`: `∇(G ⋆ p) = G ⋆ (∇p)`. -/
theorem spatialGrad_convolution_lsmul {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Integrable G volume)
    {p : EuclideanSpace ℝ (Fin d) → ℝ} (hp : ContDiff ℝ 1 p) (hpb : ∃ M, ∀ z, ‖p z‖ ≤ M)
    (hp'b : ∃ C, ∀ z, ‖fderiv ℝ p z‖ ≤ C) (x : EuclideanSpace ℝ (Fin d)) :
    spatialGrad (G ⋆[lsmul ℝ ℝ, volume] p) x =
      (G ⋆[lsmul ℝ ℝ, volume] spatialGrad p) x := by
  rcases hp'b with ⟨C, hC⟩
  have hgb : ∀ z, ‖spatialGrad p z‖ ≤ (d : ℝ) * max C 0 := fun z ↦ by
    rw [EuclideanSpace.norm_eq]
    have hle : ∑ i : Fin d, ‖spatialGrad p z i‖ ^ 2 ≤ (d : ℝ) * (max C 0) ^ 2 :=
      calc ∑ i : Fin d, ‖spatialGrad p z i‖ ^ 2
          ≤ ∑ _i : Fin d, (max C 0) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi : |partialDeriv i p z| ≤ max C 0 := by
              simpa [Real.norm_eq_abs] using partialDeriv_norm_le hC i z
            simpa [Real.norm_eq_abs, sq_abs] using
              sq_le_sq' (by linarith [abs_nonneg (partialDeriv i p z)]) hi
        _ = (d : ℝ) * (max C 0) ^ 2 := by simp
    have hsq := Real.sqrt_le_sqrt hle
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp at hsq ⊢
    · refine hsq.trans ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (le_max_right C 0)]
      have hds : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
        nlinarith [Real.sqrt_nonneg d, Real.sq_sqrt (Nat.cast_nonneg d),
          show (1 : ℝ) ≤ d from by exact_mod_cast hd]
      exact mul_le_mul_of_nonneg_right hds (le_max_right C 0)
  have hgc : Continuous (spatialGrad p) := by
    rw [show spatialGrad p = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
        fun z i ↦ partialDeriv i p z from funext fun z ↦ by ext i; simp [spatialGrad_apply]]
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp
      (continuous_pi fun i ↦ (hp.partialDeriv (m := 0) (by norm_num) i).continuous)
  have hint := convolutionExists_lsmul_of_continuous_bounded hG hgc hgb x
  ext i
  rw [spatialGrad_apply, convolution_lsmul_euclidean_apply hint i,
    partialDeriv_convolution_lsmul hG hp hpb ⟨C, hC⟩ i x]
  rfl

/-- **Convolutional filter commutes with spatial divergence**: `∇ · (G ⋆ u) = G ⋆ (∇ · u)`. -/
theorem spatialDiv_convolution_lsmul {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Integrable G volume)
    {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)} (hu : ContDiff ℝ 1 u)
    (hub : ∃ M, ∀ z, ‖u z‖ ≤ M) (hu'b : ∃ C, ∀ z, ‖fderiv ℝ u z‖ ≤ C)
    (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (G ⋆[lsmul ℝ ℝ, volume] u) x =
      (G ⋆[lsmul ℝ ℝ, volume] spatialDiv u) x := by
  rcases hub with ⟨M, hM⟩
  rcases hu'b with ⟨C, hC⟩
  have hgu1 : ContDiff ℝ 1 (G ⋆[lsmul ℝ ℝ, volume] u) :=
    contDiff_one_convolution_lsmul hG hu ⟨M, hM⟩ ⟨C, hC⟩
  have hsum : spatialDiv (G ⋆[lsmul ℝ ℝ, volume] u) x =
      ∑ i : Fin d, (G ⋆[lsmul ℝ ℝ, volume] fun z ↦ partialDeriv i (fun w ↦ u w i) z) x := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hint_i := convolutionExists_lsmul_of_continuous_bounded hG
      (hu.partialDeriv (m := 0) (by norm_num) i).continuous (partialDeriv_norm_le hC i) x
    rw [partialDeriv_proj i i (hgu1.differentiable one_ne_zero x),
      partialDeriv_convolution_lsmul hG hu ⟨M, hM⟩ ⟨C, hC⟩ i x,
      convolution_lsmul_euclidean_apply hint_i i]
    refine congrArg (fun fn ↦ (G ⋆[lsmul ℝ ℝ, volume] fn) x) (funext fun z ↦ ?_)
    exact (partialDeriv_proj i i (hu.differentiable one_ne_zero z)).symm
  have hint_c (i : Fin d) (_ : i ∈ Finset.univ) :
      Integrable (fun y ↦ G y • partialDeriv i (fun w ↦ u w i) (x - y)) volume :=
    int_shift_bdd hG ((contDiff_euclidean.mp hu i).partialDeriv
      (m := 0) (by norm_num) i).continuous (fun z ↦ by
      rw [partialDeriv_proj i i (hu.differentiable one_ne_zero z)]
      exact (PiLp.norm_apply_le _ i).trans (partialDeriv_norm_le hC i z)) x
  rw [hsum]
  simp only [convolution_lsmul]
  rw [← integral_finsetSum Finset.univ hint_c]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  simp only [smul_eq_mul]
  rw [spatialDiv_apply, Finset.mul_sum]

/-- **Filtered velocity stays divergence-free**. -/
theorem spatialDiv_convolution_lsmul_eq_zero {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : Integrable G volume) {u : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    (hu : ContDiff ℝ 1 u) (hub : ∃ M, ∀ z, ‖u z‖ ≤ M) (hu'b : ∃ C, ∀ z, ‖fderiv ℝ u z‖ ≤ C)
    (hdiv : ∀ z, spatialDiv u z = 0) (x : EuclideanSpace ℝ (Fin d)) :
    spatialDiv (G ⋆[lsmul ℝ ℝ, volume] u) x = 0 := by
  rw [spatialDiv_convolution_lsmul hG hu hub hu'b x, convolution_lsmul]
  simp_rw [hdiv]
  simp

/-- Vector/scalar Laplacian commutes with `G ⋆ ·`: `Δ(G ⋆ g) = G ⋆ (Δ g)`. -/
theorem laplacian_convolution_lsmul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Integrable G volume)
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : ContDiff ℝ 2 g) (hgb : ∃ M, ∀ z, ‖g z‖ ≤ M)
    (hg'b : ∃ C₁, ∀ z, ‖fderiv ℝ g z‖ ≤ C₁)
    (hg''b : ∃ C₂, ∀ z, ‖fderiv ℝ (fderiv ℝ g) z‖ ≤ C₂) (x : EuclideanSpace ℝ (Fin d)) :
    Δ (G ⋆[lsmul ℝ ℝ, volume] g) x = (G ⋆[lsmul ℝ ℝ, volume] Δ g) x := by
  rcases hg'b with ⟨C₁, hC₁⟩
  rcases hg''b with ⟨C₂, hC₂⟩
  have hgg2 : ContDiff ℝ 2 (G ⋆[lsmul ℝ ℝ, volume] g) :=
    contDiff_two_convolution_lsmul hG hg hgb ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩
  rw [laplacian_eq_sum_partialDeriv_of_contDiffAt hgg2.contDiffAt]
  have hterm (j : Fin d) : partialDeriv j (partialDeriv j (G ⋆[lsmul ℝ ℝ, volume] g)) x =
      (G ⋆[lsmul ℝ ℝ, volume] partialDeriv j (partialDeriv j g)) x := by
    rw [show partialDeriv j (G ⋆[lsmul ℝ ℝ, volume] g) =
        G ⋆[lsmul ℝ ℝ, volume] partialDeriv j g from
      funext fun z ↦ partialDeriv_convolution_lsmul hG (hg.of_le one_le_two) hgb ⟨C₁, hC₁⟩ j z]
    exact partialDeriv_convolution_lsmul hG (hg.partialDeriv (m := 1) (by norm_num) j)
      ⟨max C₁ 0, partialDeriv_norm_le hC₁ j⟩ ⟨max C₂ 0, fderiv_partialDeriv_norm_le hg hC₂ j⟩ j x
  simp_rw [hterm, convolution_lsmul]
  have hint_j (j : Fin d) (_ : j ∈ Finset.univ) :
      Integrable (fun y ↦ G y • partialDeriv j (partialDeriv j g) (x - y)) volume :=
    int_shift_bdd hG
      (((hg.partialDeriv (m := 1) (by norm_num) j).partialDeriv (m := 0) (by norm_num)
        j).continuous)
      (partialDeriv_norm_le (fderiv_partialDeriv_norm_le hg hC₂ j) j) x
  rw [← integral_finsetSum Finset.univ hint_j]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [← Finset.smul_sum, laplacian_eq_sum_partialDeriv_of_contDiffAt hg.contDiffAt]

/-- Space-time Fréchet derivative of `(t, x) ↦ (G ⋆ u t) x` under local-in-time spatial
boundedness of `u` and `fderiv ℝ (Function.uncurry u)`. -/
theorem hasFDerivAt_convolution_lsmul_spacetime {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Integrable G volume)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → F} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hM : ∀ t₀, ∃ M, ∀ t ∈ Metric.ball t₀ 1, ∀ z, ‖u t z‖ ≤ M)
    (hC : ∀ t₀, ∃ C, ∀ t ∈ Metric.ball t₀ 1, ∀ z, ‖fderiv ℝ (Function.uncurry u) (t, z)‖ ≤ C)
    (q₀ : ℝ × EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ (G ⋆[lsmul ℝ ℝ, volume] u q.1) q.2)
      (∫ y, G y • fderiv ℝ (Function.uncurry u) (q₀.1, q₀.2 - y)) q₀ := by
  obtain ⟨M, hM₀⟩ := hM q₀.1
  obtain ⟨C, hC₀⟩ := hC q₀.1
  have hsub (q : ℝ × EuclideanSpace ℝ (Fin d)) :
      Continuous (fun y ↦ (q.1, q.2 - y)) :=
    continuous_const.prodMk (continuous_const.sub continuous_id)
  have hball_t : ∀ q ∈ Metric.ball q₀ 1, q.1 ∈ Metric.ball q₀.1 1 := fun q hq ↦ by
    rw [Metric.mem_ball, Prod.dist_eq] at hq
    exact Metric.mem_ball.mpr (lt_of_le_of_lt (le_max_left _ _) hq)
  simp_rw [convolution_lsmul]
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F' := fun q y ↦ G y • fderiv ℝ (Function.uncurry u) (q.1, q.2 - y))
    (s := Metric.ball q₀ 1) (Metric.ball_mem_nhds q₀ zero_lt_one)
    (.of_forall fun q ↦ hG.aestronglyMeasurable.smul
      (hu.continuous.comp (hsub q)).aestronglyMeasurable)
    (int_shift_bdd hG (hu.continuous.comp (Continuous.prodMk_right q₀.1))
      (hM₀ q₀.1 (Metric.mem_ball_self zero_lt_one)) q₀.2)
    (hG.aestronglyMeasurable.smul
      ((hu.continuous_fderiv one_ne_zero).comp (hsub q₀)).aestronglyMeasurable)
    (.of_forall fun y q hq ↦ by
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        ((hC₀ q.1 (hball_t q hq) (q.2 - y)).trans (le_max_left C 0)) (norm_nonneg _))
    (hG.norm.mul_const (max C 0))
    (.of_forall fun y q _ ↦ ?_)
  have hsh : HasFDerivAt (fun r : ℝ × EuclideanSpace ℝ (Fin d) ↦ (r.1, r.2 - y))
      (ContinuousLinearMap.id ℝ (ℝ × EuclideanSpace ℝ (Fin d))) q := by
    have heq : (fun r : ℝ × EuclideanSpace ℝ (Fin d) ↦ (r.1, r.2 - y)) =
        fun r ↦ r - ((0 : ℝ), y) := by ext <;> simp
    rw [heq]
    exact (hasFDerivAt_id (𝕜 := ℝ) q).sub_const ((0 : ℝ), y)
  exact ((hu.differentiable one_ne_zero (q.1, q.2 - y)).hasFDerivAt.comp q hsh).const_smul (G y)

/-- Space-time `C¹` regularity of `(t, x) ↦ (G ⋆ u t) x`. -/
theorem contDiff_one_convolution_lsmul_spacetime {F : Type*} [NormedAddCommGroup F]
    [NormedSpace ℝ F] {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Integrable G volume)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → F} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hM : ∀ t₀, ∃ M, ∀ t ∈ Metric.ball t₀ 1, ∀ z, ‖u t z‖ ≤ M)
    (hC : ∀ t₀, ∃ C, ∀ t ∈ Metric.ball t₀ 1, ∀ z, ‖fderiv ℝ (Function.uncurry u) (t, z)‖ ≤ C) :
    ContDiff ℝ 1 (Function.uncurry fun t ↦ G ⋆[lsmul ℝ ℝ, volume] u t) := by
  rw [contDiff_one_iff_fderiv]
  have hdf (q : ℝ × EuclideanSpace ℝ (Fin d)) :=
    hasFDerivAt_convolution_lsmul_spacetime hG hu hM hC q
  refine ⟨fun q ↦ (hdf q).differentiableAt, continuous_iff_continuousAt.mpr fun q₀ ↦ ?_⟩
  obtain ⟨C₀, hC₀⟩ := hC q₀.1
  have hfeq : fderiv ℝ (Function.uncurry fun t ↦ G ⋆[lsmul ℝ ℝ, volume] u t) =
      fun q ↦ ∫ y, G y • fderiv ℝ (Function.uncurry u) (q.1, q.2 - y) :=
    funext fun q ↦ (hdf q).fderiv
  rw [hfeq]
  refine MeasureTheory.continuousAt_of_dominated (bound := fun y ↦ ‖G y‖ * max C₀ 0)
    (.of_forall fun q ↦ hG.aestronglyMeasurable.smul
      ((hu.continuous_fderiv one_ne_zero).comp
        (continuous_const.prodMk (continuous_const.sub continuous_id))).aestronglyMeasurable)
    (Metric.eventually_nhds_iff_ball.mpr ⟨1, zero_lt_one, fun q hq ↦ .of_forall fun y ↦ by
      rw [Metric.mem_ball, Prod.dist_eq] at hq
      rw [norm_smul]
      exact mul_le_mul_of_nonneg_left
        ((hC₀ q.1 (Metric.mem_ball.mpr (lt_of_le_of_lt (le_max_left _ _) hq)) (q.2 - y)).trans
          (le_max_left C₀ 0)) (norm_nonneg _)⟩)
    (hG.norm.mul_const (max C₀ 0))
    (.of_forall fun y ↦
      (((hu.continuous_fderiv one_ne_zero).comp
        (continuous_fst.prodMk (continuous_snd.sub continuous_const))).const_smul
          (G y)).continuousAt)

private lemma hasDerivAt_fst_slice {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ × EuclideanSpace ℝ (Fin d) → F} {f' : (ℝ × EuclideanSpace ℝ (Fin d)) →L[ℝ] F}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin d)} (hf : HasFDerivAt f f' (t, x)) :
    HasDerivAt (fun s ↦ f (s, x)) (f' (1, 0)) t := by
  have h : HasFDerivAt (fun s : ℝ ↦ (s, x)) ((ContinuousLinearMap.id ℝ ℝ).prod 0) t :=
    (hasFDerivAt_id t).prodMk (hasFDerivAt_const x t)
  exact (hf.comp t h).hasDerivAt

/-- Time derivative `timeDerivVec` commutes with spatial convolution `G ⋆ ·`. -/
theorem timeDerivVec_convolution_lsmul {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Integrable G volume)
    {u : ℝ → EuclideanSpace ℝ (Fin d) → F} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (hM : ∀ t₀, ∃ M, ∀ t ∈ Metric.ball t₀ 1, ∀ z, ‖u t z‖ ≤ M)
    (hC : ∀ t₀, ∃ C, ∀ t ∈ Metric.ball t₀ 1, ∀ z, ‖fderiv ℝ (Function.uncurry u) (t, z)‖ ≤ C)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    timeDerivVec (Function.uncurry fun s ↦ G ⋆[lsmul ℝ ℝ, volume] u s) t x =
      (G ⋆[lsmul ℝ ℝ, volume] fun y ↦ timeDerivVec (Function.uncurry u) t y) x := by
  obtain ⟨C₀, hC₀⟩ := hC t
  have ht0 : HasDerivAt (fun s ↦ (G ⋆[lsmul ℝ ℝ, volume] u s) x)
      ((∫ y, G y • fderiv ℝ (Function.uncurry u) (t, x - y)) (1, 0)) t :=
    hasDerivAt_fst_slice (hasFDerivAt_convolution_lsmul_spacetime hG hu hM hC (t, x))
  have hint : Integrable (fun y ↦ G y • fderiv ℝ (Function.uncurry u) (t, x - y)) volume :=
    int_shift_bdd hG ((hu.continuous_fderiv one_ne_zero).comp (Continuous.prodMk_right t))
      (hC₀ t (Metric.mem_ball_self zero_lt_one)) x
  rw [timeDerivVec_apply]
  change deriv (fun s ↦ (G ⋆[lsmul ℝ ℝ, volume] u s) x) t = _
  rw [ht0.deriv, ContinuousLinearMap.integral_apply hint (1, 0), convolution_lsmul]
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  have hs : HasDerivAt (fun s ↦ Function.uncurry u (s, x - y))
      (fderiv ℝ (Function.uncurry u) (t, x - y) (1, 0)) t :=
    hasDerivAt_fst_slice ((hu.differentiable one_ne_zero (t, x - y)).hasFDerivAt)
  rw [timeDerivVec_apply, hs.deriv]
  rfl

private lemma periodic_shift_mem_box {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i < b i)
    (x : EuclideanSpace ℝ (Fin d)) :
    let m : Fin d → ℤ := fun i ↦ ⌊(x i - a i) / (b i - a i)⌋
    x - ∑ i : Fin d, m i • ((b i - a i) • EuclideanSpace.single i (1 : ℝ)) ∈ euclideanBox a b := by
  intro m
  rw [mem_euclideanBox_iff]
  intro k
  have hLk : 0 < b k - a k := sub_pos.mpr (hab k)
  have hyk : (x - ∑ i : Fin d, m i • ((b i - a i) • EuclideanSpace.single i (1 : ℝ))) k =
      x k - (m k : ℝ) * (b k - a k) := by
    simp [PiLp.sub_apply, Finset.sum_apply, Pi.single_apply, mul_comm]
  rw [hyk]
  have hfl := Int.floor_le ((x k - a k) / (b k - a k))
  have hlt := Int.lt_floor_add_one ((x k - a k) / (b k - a k))
  rw [le_div_iff₀ hLk] at hfl
  rw [div_lt_iff₀ hLk] at hlt
  constructor <;> linarith

private lemma periodic_sum_eq {F : Type*} {a b : EuclideanSpace ℝ (Fin d)}
    {g : EuclideanSpace ℝ (Fin d) → F}
    (hper : ∀ i : Fin d, Function.Periodic g ((b i - a i) • EuclideanSpace.single i (1 : ℝ)))
    (m : Fin d → ℤ) (s : Finset (Fin d)) (z : EuclideanSpace ℝ (Fin d)) :
    g (z + ∑ i ∈ s, m i • ((b i - a i) • EuclideanSpace.single i (1 : ℝ))) = g z := by
  induction s using Finset.induction generalizing z with
  | empty => simp
  | @insert k s hks ih =>
    rw [Finset.sum_insert hks, ← add_assoc, ih _, (hper k).zsmul (m k) z]

/-- Any continuous function on `EuclideanSpace ℝ (Fin d)` that is periodic along every axis
`(b i - a i) • single i 1` (`a i < b i`) is globally bounded. -/
theorem exists_bound_of_periodic {F : Type*} [NormedAddCommGroup F]
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i < b i)
    {g : EuclideanSpace ℝ (Fin d) → F} (hg : Continuous g)
    (hper : ∀ i : Fin d, Function.Periodic g ((b i - a i) • EuclideanSpace.single i (1 : ℝ))) :
    ∃ M, ∀ x, ‖g x‖ ≤ M := by
  obtain ⟨M, hM⟩ := (isCompact_euclideanBox a b).exists_bound_of_continuousOn hg.continuousOn
  refine ⟨M, fun x ↦ ?_⟩
  let m : Fin d → ℤ := fun i ↦ ⌊(x i - a i) / (b i - a i)⌋
  let y := x - ∑ i : Fin d, m i • ((b i - a i) • EuclideanSpace.single i (1 : ℝ))
  have hy_eq : g x = g y := by
    conv_lhs => rw [← sub_add_cancel x (∑ i : Fin d, m i • ((b i - a i) •
      EuclideanSpace.single i (1 : ℝ)))]
    exact periodic_sum_eq hper m Finset.univ y
  rw [hy_eq]
  exact hM y (periodic_shift_mem_box hab x)

end ConvolutionalFiltering

/-! ### 2. Filtered Navier–Stokes Equations, Commutator Error, and Two-Point Exchange -/

section FilteredNS

variable {d : ℕ}

/-- Nonlinear Navier–Stokes filtering commutator error `𝒞(u, ū)` (`appendix_NS.tex` line 43):
`div (ū ⊗ ū) - filterOp (div (u ⊗ u)) + filterOp (f(u)) - f(ū)`. -/
@[nolint defsWithUnderscore]
def nsCommutatorError
    (filterOp : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u uBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  divOuterProd uBar uBar x - filterOp (divOuterProd u u) x +
    filterOp (fun y ↦ f (u y) y) x - f (uBar x) x

theorem nsCommutatorError_def
    (filterOp : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u uBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) :
    nsCommutatorError filterOp f u uBar x =
      divOuterProd uBar uBar x - filterOp (divOuterProd u u) x +
        filterOp (fun y ↦ f (u y) y) x - f (uBar x) x := by rfl

@[simp, grind =]
theorem nsCommutatorError_apply
    (filterOp : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u uBar : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (x : EuclideanSpace ℝ (Fin d)) (i : Fin d) :
    nsCommutatorError filterOp f u uBar x i =
      divOuterProd uBar uBar x i - filterOp (divOuterProd u u) x i +
        filterOp (fun y ↦ f (u y) y) x i - f (uBar x) x i := by rfl

/-- Regularity-bundled classical filtered incompressible Navier–Stokes system
(`sections/appendix_NS.tex`, lines 30–43). -/
@[nolint defsWithUnderscore]
def IsFilteredNSSolution (invRe : ℝ)
    (filterOp : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (u uBar : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d))
    (pBar : ℝ → EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  ContDiff ℝ 1 (Function.uncurry uBar) ∧
  (∀ t, ContDiff ℝ 1 (u t) ∧ ContDiff ℝ 2 (uBar t) ∧ ContDiff ℝ 1 (pBar t)) ∧
  (∀ t x, spatialDiv (uBar t) x = 0) ∧
  ∀ t x, timeDerivVec (Function.uncurry uBar) t x + divOuterProd (uBar t) (uBar t) x =
    -spatialGrad (pBar t) x + invRe • Δ (uBar t) x + f (uBar t x) x +
    nsCommutatorError filterOp f (u t) (uBar t) x

@[simp, grind =]
theorem isFilteredNSSolution_iff {invRe : ℝ}
    {filterOp : (EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) →
      EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u uBar : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {pBar : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} :
    IsFilteredNSSolution invRe filterOp f u uBar pBar ↔
      ContDiff ℝ 1 (Function.uncurry uBar) ∧
      (∀ t, ContDiff ℝ 1 (u t) ∧ ContDiff ℝ 2 (uBar t) ∧ ContDiff ℝ 1 (pBar t)) ∧
      (∀ t x, spatialDiv (uBar t) x = 0) ∧
      ∀ t x, timeDerivVec (Function.uncurry uBar) t x + divOuterProd (uBar t) (uBar t) x =
        -spatialGrad (pBar t) x + invRe • Δ (uBar t) x + f (uBar t x) x +
        nsCommutatorError filterOp f (u t) (uBar t) x := by rfl

theorem IsFilteredNSSolution.contDiff_uncurry {invRe : ℝ} {filterOp f u uBar pBar}
    (hf : IsFilteredNSSolution (d := d) invRe filterOp f u uBar pBar) :
    ContDiff ℝ 1 (Function.uncurry uBar) := hf.1

theorem IsFilteredNSSolution.contDiff_vel {invRe : ℝ} {filterOp f u uBar pBar}
    (hf : IsFilteredNSSolution (d := d) invRe filterOp f u uBar pBar) (t : ℝ) :
    ContDiff ℝ 2 (uBar t) := (hf.2.1 t).2.1

theorem IsFilteredNSSolution.contDiff_press {invRe : ℝ} {filterOp f u uBar pBar}
    (hf : IsFilteredNSSolution (d := d) invRe filterOp f u uBar pBar) (t : ℝ) :
    ContDiff ℝ 1 (pBar t) := (hf.2.1 t).2.2

theorem IsFilteredNSSolution.spatialDiv_eq_zero {invRe : ℝ} {filterOp f u uBar pBar}
    (hf : IsFilteredNSSolution (d := d) invRe filterOp f u uBar pBar)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) : spatialDiv (uBar t) x = 0 := hf.2.2.1 t x

theorem IsFilteredNSSolution.momentum_eq {invRe : ℝ} {filterOp f u uBar pBar}
    (hf : IsFilteredNSSolution (d := d) invRe filterOp f u uBar pBar)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    timeDerivVec (Function.uncurry uBar) t x + divOuterProd (uBar t) (uBar t) x =
      -spatialGrad (pBar t) x + invRe • Δ (uBar t) x + f (uBar t x) x +
      nsCommutatorError filterOp f (u t) (uBar t) x := hf.2.2.2 t x

private lemma fderiv_slice_norm_le {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {u : ℝ → EuclideanSpace ℝ (Fin d) → F} (hu : ContDiff ℝ 1 (Function.uncurry u))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fderiv ℝ (u t) x‖ ≤ ‖fderiv ℝ (Function.uncurry u) (t, x)‖ := by
  have hi : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (t, y))
      (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin d))) x :=
    (hasFDerivAt_const t x).prodMk (hasFDerivAt_id x)
  rw [show u t = Function.uncurry u ∘ fun y ↦ (t, y) from rfl,
    ((hu.differentiable one_ne_zero (t, x)).hasFDerivAt.comp x hi).fderiv]
  refine ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ ?_
  calc ‖(fderiv ℝ (Function.uncurry u) (t, x)) (0, v)‖
      ≤ ‖fderiv ℝ (Function.uncurry u) (t, x)‖ * ‖((0 : ℝ), v)‖ :=
        (fderiv ℝ (Function.uncurry u) (t, x)).le_opNorm (0, v)
    _ = ‖fderiv ℝ (Function.uncurry u) (t, x)‖ * ‖v‖ := by simp [Prod.norm_def]

/-- **Convolutional filtered Navier–Stokes derivation** (`sections/appendix_NS.tex` lines 28–43):
spatial convolution against any `G ∈ L¹` maps a bounded classical incompressible Navier–Stokes
solution `(u, p)` to a classical filtered solution `(G ⋆ u, G ⋆ p)` with exact commutator error
`nsCommutatorError (G ⋆ ·) f (u t) (G ⋆ u t)`. -/
theorem isFilteredNSSolution_convolution {invRe : ℝ} {G : EuclideanSpace ℝ (Fin d) → ℝ}
    (hG : Integrable G volume)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hns : IsIncompressibleNSSolution invRe f u p)
    (hu_tb : ∀ t₀, ∃ M, ∀ t ∈ Metric.ball t₀ 1, ∀ x, ‖u t x‖ ≤ M)
    (hu_txb : ∀ t₀, ∃ C, ∀ t ∈ Metric.ball t₀ 1, ∀ x,
      ‖fderiv ℝ (Function.uncurry u) (t, x)‖ ≤ C)
    (hu_x2b : ∀ t, ∃ C₂, ∀ x, ‖fderiv ℝ (fderiv ℝ (u t)) x‖ ≤ C₂)
    (hp_xb : ∀ t, ∃ Mp, ∀ x, ‖p t x‖ ≤ Mp)
    (hp_x1b : ∀ t, ∃ Cp, ∀ x, ‖fderiv ℝ (p t) x‖ ≤ Cp) :
    IsFilteredNSSolution invRe (fun v ↦ G ⋆[lsmul ℝ ℝ, volume] v) f u
      (fun t ↦ G ⋆[lsmul ℝ ℝ, volume] u t) (fun t ↦ G ⋆[lsmul ℝ ℝ, volume] p t) := by
  have hu_xb : ∀ t, ∃ M, ∀ x, ‖u t x‖ ≤ M := fun t ↦ by
    obtain ⟨M, hM⟩ := hu_tb t
    exact ⟨M, hM t (Metric.mem_ball_self zero_lt_one)⟩
  have hu_x1b : ∀ t, ∃ C₁, ∀ x, ‖fderiv ℝ (u t) x‖ ≤ C₁ := fun t ↦ by
    obtain ⟨C, hC⟩ := hu_txb t
    exact ⟨C, fun x ↦ (fderiv_slice_norm_le hns.contDiff_uncurry t x).trans
      (hC t (Metric.mem_ball_self zero_lt_one) x)⟩
  refine ⟨contDiff_one_convolution_lsmul_spacetime hG hns.contDiff_uncurry hu_tb hu_txb,
    fun t ↦ ⟨(hns.contDiff_vel t).of_le one_le_two,
      contDiff_two_convolution_lsmul hG (hns.contDiff_vel t) (hu_xb t) (hu_x1b t) (hu_x2b t),
      contDiff_one_convolution_lsmul hG (hns.contDiff_press t) (hp_xb t) (hp_x1b t)⟩,
    fun t x ↦ spatialDiv_convolution_lsmul_eq_zero hG ((hns.contDiff_vel t).of_le one_le_two)
      (hu_xb t) (hu_x1b t) (hns.spatialDiv_eq_zero t) x,
    fun t x ↦ ?_⟩
  obtain ⟨M, hM⟩ := hu_xb t
  obtain ⟨C, hC⟩ := hu_txb t
  obtain ⟨C₁, hC₁⟩ := hu_x1b t
  obtain ⟨C₂, hC₂⟩ := hu_x2b t
  obtain ⟨Cp, hCp⟩ := hp_x1b t
  have hdt_c : Continuous (fun y ↦ timeDerivVec (Function.uncurry u) t y) := by
    have hEq : (fun y ↦ timeDerivVec (Function.uncurry u) t y) =
        fun y ↦ fderiv ℝ (Function.uncurry u) (t, y) (1, 0) := funext fun y ↦ by
      have hs := hasDerivAt_fst_slice
        ((hns.contDiff_uncurry.differentiable one_ne_zero (t, y)).hasFDerivAt)
      rw [timeDerivVec_apply, hs.deriv]
    rw [hEq]
    exact ((hns.contDiff_uncurry.continuous_fderiv one_ne_zero).comp
      (Continuous.prodMk_right t)).clm_apply continuous_const
  have hdt_b : ∀ y, ‖timeDerivVec (Function.uncurry u) t y‖ ≤ max C 0 := fun y ↦ by
    have hs := hasDerivAt_fst_slice
      ((hns.contDiff_uncurry.differentiable one_ne_zero (t, y)).hasFDerivAt)
    rw [timeDerivVec_apply, hs.deriv]
    exact ((fderiv ℝ (Function.uncurry u) (t, y)).le_opNorm (1, 0)).trans (by
      simpa [Prod.norm_def] using (hC t (Metric.mem_ball_self zero_lt_one) y).trans
        (le_max_left C 0))
  have hconv_eq : divOuterProd (u t) (u t) = directionalConvection (u t) (u t) := funext fun y ↦
    divOuterProd_eq_directionalConvection ((hns.contDiff_vel t).differentiable two_ne_zero y)
      ((hns.contDiff_vel t).differentiable two_ne_zero y) (hns.spatialDiv_eq_zero t y)
  have hconv_c : Continuous (divOuterProd (u t) (u t)) := by
    rw [hconv_eq]
    exact ((hns.contDiff_vel t).of_le one_le_two |>.continuous_fderiv one_ne_zero).clm_apply
      (hns.contDiff_vel t).continuous
  have hconv_b : ∀ y, ‖divOuterProd (u t) (u t) y‖ ≤ max C₁ 0 * max M 0 := fun y ↦ by
    rw [hconv_eq]
    exact ((fderiv ℝ (u t) y).le_opNorm (u t y)).trans
      (mul_le_mul ((hC₁ y).trans (le_max_left C₁ 0)) ((hM y).trans (le_max_left M 0))
        (norm_nonneg _) (le_max_right C₁ 0))
  have hgrad_c : Continuous (spatialGrad (p t)) := by
    rw [show spatialGrad (p t) = (EuclideanSpace.equiv (Fin d) ℝ).symm ∘
        fun z i ↦ partialDeriv i (p t) z from funext fun z ↦ by ext i; simp [spatialGrad_apply]]
    exact (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.comp (continuous_pi fun i ↦
      ((hns.contDiff_press t).partialDeriv (m := 0) (by norm_num) i).continuous)
  have hgrad_b : ∀ y, ‖spatialGrad (p t) y‖ ≤ (d : ℝ) * max Cp 0 := fun y ↦ by
    rw [EuclideanSpace.norm_eq]
    have hle : ∑ i : Fin d, ‖spatialGrad (p t) y i‖ ^ 2 ≤ (d : ℝ) * (max Cp 0) ^ 2 :=
      calc ∑ i : Fin d, ‖spatialGrad (p t) y i‖ ^ 2
          ≤ ∑ _i : Fin d, (max Cp 0) ^ 2 := Finset.sum_le_sum fun i _ ↦ by
            have hi : |partialDeriv i (p t) y| ≤ max Cp 0 := by
              simpa [Real.norm_eq_abs] using partialDeriv_norm_le hCp i y
            simpa [Real.norm_eq_abs, sq_abs] using
              sq_le_sq' (by linarith [abs_nonneg (partialDeriv i (p t) y)]) hi
        _ = (d : ℝ) * (max Cp 0) ^ 2 := by simp
    have hsq := Real.sqrt_le_sqrt hle
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp at hsq ⊢
    · refine hsq.trans ?_
      rw [Real.sqrt_mul (Nat.cast_nonneg d), Real.sqrt_sq (le_max_right Cp 0)]
      have hds : Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
        nlinarith [Real.sqrt_nonneg d, Real.sq_sqrt (Nat.cast_nonneg d),
          show (1 : ℝ) ≤ d from by exact_mod_cast hd]
      exact mul_le_mul_of_nonneg_right hds (le_max_right Cp 0)
  have hlap_c : Continuous (Δ (u t)) := (hns.contDiff_vel t).continuous_laplacian
  have hlap_b : ∀ y, ‖Δ (u t) y‖ ≤ (d : ℝ) * max C₂ 0 := fun y ↦
    (TauCeti.norm_laplacian_le (u t) y).trans (by
      simpa using mul_le_mul_of_nonneg_left ((hC₂ y).trans (le_max_left C₂ 0))
        (Nat.cast_nonneg d))
  have hfeq : (fun y ↦ f (u t y) y) = fun y ↦
      timeDerivVec (Function.uncurry u) t y + divOuterProd (u t) (u t) y +
        spatialGrad (p t) y - invRe • Δ (u t) y := funext fun y ↦ by
    have hm := hns.momentum_eq t y
    rw [hm]
    abel
  have hf_c : Continuous (fun y ↦ f (u t y) y) :=
    hfeq ▸ ((hdt_c.add hconv_c).add hgrad_c).sub (hlap_c.const_smul invRe)
  have hf_b : ∀ y, ‖f (u t y) y‖ ≤
      max C 0 + max C₁ 0 * max M 0 + (d : ℝ) * max Cp 0 + |invRe| * ((d : ℝ) * max C₂ 0) :=
    fun y ↦ by
      rw [congrFun hfeq y]
      refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
      · refine (norm_add_le _ _).trans (add_le_add
          ((norm_add_le _ _).trans (add_le_add (hdt_b y) (hconv_b y))) (hgrad_b y))
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hlap_b y) (abs_nonneg _)
  have hint_dt := convolutionExists_lsmul_of_continuous_bounded hG hdt_c hdt_b
  have hint_c := convolutionExists_lsmul_of_continuous_bounded hG hconv_c hconv_b
  have hint_g1 := convolutionExists_lsmul_of_continuous_bounded hG
    (hgrad_c.const_smul (-1 : ℝ)) (fun y ↦ by
      dsimp only [Pi.smul_apply]
      rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]; exact hgrad_b y)
  have hint_l1 := convolutionExists_lsmul_of_continuous_bounded hG
    (hlap_c.const_smul invRe) (fun y ↦ by
      dsimp only [Pi.smul_apply]
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hlap_b y) (abs_nonneg _))
  have hint_gl := convolutionExists_lsmul_of_continuous_bounded hG
    ((hgrad_c.const_smul (-1 : ℝ)).add (hlap_c.const_smul invRe))
    (M := (d : ℝ) * max Cp 0 + |invRe| * ((d : ℝ) * max C₂ 0)) (fun y ↦ by
      dsimp only [Pi.add_apply, Pi.smul_apply]
      refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
      · rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_one, one_mul]; exact hgrad_b y
      · rw [norm_smul, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hlap_b y) (abs_nonneg _))
  have hint_f := convolutionExists_lsmul_of_continuous_bounded hG hf_c hf_b
  have hm_fun : (fun y ↦ timeDerivVec (Function.uncurry u) t y + divOuterProd (u t) (u t) y) =
      (-1 : ℝ) • spatialGrad (p t) + invRe • Δ (u t) + fun y ↦ f (u t y) y := by
    ext y i
    have hm := congrArg (fun v ↦ v i) (hns.momentum_eq t y)
    simpa [neg_one_smul] using hm
  have hcf := congrFun (congrArg (fun v ↦ G ⋆[lsmul ℝ ℝ, volume] v) hm_fun) x
  have hL : (G ⋆[lsmul ℝ ℝ, volume]
      (fun y ↦ timeDerivVec (Function.uncurry u) t y + divOuterProd (u t) (u t) y)) x =
      (G ⋆[lsmul ℝ ℝ, volume] fun y ↦ timeDerivVec (Function.uncurry u) t y) x +
        (G ⋆[lsmul ℝ ℝ, volume] divOuterProd (u t) (u t)) x :=
    (hint_dt x).distrib_add (hint_c x)
  have hR : (G ⋆[lsmul ℝ ℝ, volume]
      ((-1 : ℝ) • spatialGrad (p t) + invRe • Δ (u t) + fun y ↦ f (u t y) y)) x =
      -((G ⋆[lsmul ℝ ℝ, volume] spatialGrad (p t)) x) +
        invRe • (G ⋆[lsmul ℝ ℝ, volume] Δ (u t)) x +
        (G ⋆[lsmul ℝ ℝ, volume] fun y ↦ f (u t y) y) x := by
    rw [(hint_gl x).distrib_add (hint_f x), (hint_g1 x).distrib_add (hint_l1 x),
      convolution_smul, convolution_smul]
    simp
  rw [hL, hR] at hcf
  rw [timeDerivVec_convolution_lsmul hG hns.contDiff_uncurry hu_tb hu_txb t x,
    spatialGrad_convolution_lsmul hG (hns.contDiff_press t) (hp_xb t) (hp_x1b t) x,
    laplacian_convolution_lsmul hG (hns.contDiff_vel t) ⟨M, hM⟩ ⟨C₁, hC₁⟩ ⟨C₂, hC₂⟩ x,
    nsCommutatorError_def]
  linear_combination (norm := abel) hcf

/-- **Periodic convolutional filtered Navier–Stokes derivation**: spatially periodic classical
Navier–Stokes solutions on `euclideanBox a b` (`a i < b i`) automatically satisfy all spatial
bounds, yielding `IsFilteredNSSolution` for any `L¹` filter kernel `G`. -/
theorem isFilteredNSSolution_convolution_of_periodic {invRe : ℝ}
    {G : EuclideanSpace ℝ (Fin d) → ℝ} (hG : Integrable G volume)
    {a b : EuclideanSpace ℝ (Fin d)} (hab : ∀ i, a i < b i)
    {f : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {u : ℝ → EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)}
    {p : ℝ → EuclideanSpace ℝ (Fin d) → ℝ} (hns : IsIncompressibleNSSolution invRe f u p)
    (hpu : ∀ t i, Function.Periodic (u t) ((b i - a i) • EuclideanSpace.single i (1 : ℝ)))
    (hpp : ∀ t i, Function.Periodic (p t) ((b i - a i) • EuclideanSpace.single i (1 : ℝ))) :
    IsFilteredNSSolution invRe (fun v ↦ G ⋆[lsmul ℝ ℝ, volume] v) f u
      (fun t ↦ G ⋆[lsmul ℝ ℝ, volume] u t) (fun t ↦ G ⋆[lsmul ℝ ℝ, volume] p t) := by
  let Lvec : Fin d → EuclideanSpace ℝ (Fin d) := fun i ↦
    (b i - a i) • EuclideanSpace.single i (1 : ℝ)
  have hshift_u (t : ℝ) (z : EuclideanSpace ℝ (Fin d)) (m : Fin d → ℤ)
      (s : Finset (Fin d)) : u t (z + ∑ i ∈ s, m i • Lvec i) = u t z :=
    periodic_sum_eq (hpu t) m s z
  have hu_tb : ∀ t₀, ∃ M, ∀ t ∈ Metric.ball t₀ 1, ∀ x, ‖u t x‖ ≤ M := fun t₀ ↦ by
    obtain ⟨M, hM⟩ := ((isCompact_closedBall t₀ 1).prod (isCompact_euclideanBox a b)
      ).exists_bound_of_continuousOn hns.contDiff_uncurry.continuous.continuousOn
    refine ⟨M, fun t ht x ↦ ?_⟩
    let m : Fin d → ℤ := fun i ↦ ⌊(x i - a i) / (b i - a i)⌋
    let y := x - ∑ i : Fin d, m i • Lvec i
    have hy_eq : u t x = u t y := by
      conv_lhs => rw [← sub_add_cancel x (∑ i : Fin d, m i • Lvec i)]
      exact hshift_u t y m Finset.univ
    rw [hy_eq]
    exact hM (t, y) ⟨Metric.ball_subset_closedBall ht, periodic_shift_mem_box hab x⟩
  have hu_txb : ∀ t₀, ∃ C, ∀ t ∈ Metric.ball t₀ 1, ∀ x,
      ‖fderiv ℝ (Function.uncurry u) (t, x)‖ ≤ C := fun t₀ ↦ by
    obtain ⟨C, hC⟩ := ((isCompact_closedBall t₀ 1).prod (isCompact_euclideanBox a b)
      ).exists_bound_of_continuousOn
        (hns.contDiff_uncurry.continuous_fderiv one_ne_zero).continuousOn
    refine ⟨C, fun t ht x ↦ ?_⟩
    let m : Fin d → ℤ := fun i ↦ ⌊(x i - a i) / (b i - a i)⌋
    let S := ∑ i : Fin d, m i • Lvec i
    let y := x - S
    have hcomp : (fun q : ℝ × EuclideanSpace ℝ (Fin d) ↦ Function.uncurry u (q + ((0 : ℝ), S))) =
        Function.uncurry u := funext fun ⟨s, z⟩ ↦ by
      change u (s + 0) (z + S) = u s z
      rw [add_zero]
      exact hshift_u s z m Finset.univ
    have hfd : fderiv ℝ (Function.uncurry u) (t, x) = fderiv ℝ (Function.uncurry u) (t, y) := by
      have := fderiv_comp_add_right (𝕜 := ℝ) (f := Function.uncurry u) (x := (t, y)) ((0 : ℝ), S)
      rw [hcomp] at this
      simpa [y, sub_add_cancel] using this.symm
    rw [hfd]
    exact hC (t, y) ⟨Metric.ball_subset_closedBall ht, periodic_shift_mem_box hab x⟩
  have hu_x2b : ∀ t, ∃ C₂, ∀ x, ‖fderiv ℝ (fderiv ℝ (u t)) x‖ ≤ C₂ := fun t ↦
    exists_bound_of_periodic hab
      (((hns.contDiff_vel t).fderiv_right (m := 1) (by norm_num)).continuous_fderiv one_ne_zero)
      fun i z ↦ by
        have h1 : fderiv ℝ (fun w ↦ u t (w + Lvec i)) = fderiv ℝ (u t) :=
          congrArg (fderiv ℝ) (funext (hpu t i))
        have h2 : fderiv ℝ (fun w ↦ fderiv ℝ (u t) (w + Lvec i)) z =
            fderiv ℝ (fderiv ℝ (u t)) (z + Lvec i) :=
          fderiv_comp_add_right (𝕜 := ℝ) (f := fderiv ℝ (u t)) (x := z) (Lvec i)
        have h3 : (fun w ↦ fderiv ℝ (u t) (w + Lvec i)) = fderiv ℝ (u t) := by
          ext w v
          rw [← fderiv_comp_add_right (𝕜 := ℝ) (f := u t) (x := w) (Lvec i), h1]
        rw [h3] at h2
        exact h2.symm
  have hp_xb : ∀ t, ∃ Mp, ∀ x, ‖p t x‖ ≤ Mp := fun t ↦
    exists_bound_of_periodic hab (hns.contDiff_press t).continuous (hpp t)
  have hp_x1b : ∀ t, ∃ Cp, ∀ x, ‖fderiv ℝ (p t) x‖ ≤ Cp := fun t ↦
    exists_bound_of_periodic hab ((hns.contDiff_press t).continuous_fderiv one_ne_zero)
      fun i z ↦ by
        have h1 := fderiv_comp_add_right (𝕜 := ℝ) (f := p t) (x := z) (Lvec i)
        rw [show (fun w ↦ p t (w + Lvec i)) = p t from funext (hpp t i)] at h1
        exact h1.symm
  exact isFilteredNSSolution_convolution hG hns hu_tb hu_txb hu_x2b hp_xb hp_x1b

/-- **Filtered Kinetic Energy Evolution** (`sections/appendix_NS.tex` line 45):
`(dĒ/dt)(t) = -invRe * ‖∇ū(t)‖₂² + ⟨f(ū(t)), ū(t)⟩ + ⟨𝒞(u(t), ū(t)), ū(t)⟩`. -/
theorem hasDerivAt_flowKineticEnergy_filtered {invRe : ℝ} {a b : EuclideanSpace ℝ (Fin d)}
    (hab : ∀ i, a i ≤ b i) {filterOp f u uBar pBar}
    (hfns : IsFilteredNSSolution invRe filterOp f u uBar pBar) (t : ℝ)
    (hf_cont : Continuous (fun x ↦ f (uBar t x) x))
    (hcomm_cont : Continuous (nsCommutatorError filterOp f (u t) (uBar t)))
    (hbc : ((∀ i : Fin d, Function.Periodic (uBar t)
          ((b i - a i) • EuclideanSpace.single i (1 : ℝ))) ∧
        (∀ i : Fin d, Function.Periodic (pBar t)
          ((b i - a i) • EuclideanSpace.single i (1 : ℝ)))) ∨
      HasNoSlipBC a b (uBar t)) :
    HasDerivAt (fun s ↦ flowKineticEnergy a b (uBar s))
      (-invRe * gradFrobeniusSq a b (uBar t) + l2BoxInner a b (fun x ↦ f (uBar t x) x) (uBar t) +
        l2BoxInner a b (nsCommutatorError filterOp f (u t) (uBar t)) (uBar t)) t := by
  refine (hasDerivAt_flowKineticEnergy a b hfns.contDiff_uncurry t).congr_deriv ?_
  rw [l2BoxInner_momentum_balance hab (hfns.spatialDiv_eq_zero t)
    (fun x ↦ (hfns.momentum_eq t x).trans (add_assoc _ _ _))
    (hfns.contDiff_vel t) (hfns.contDiff_press t) (hf_cont.add hcomm_cont) hbc]
  have h1 : IntegrableOn (fun x ↦ ⟪f (uBar t x) x, uBar t x⟫_ℝ) (euclideanBox a b) volume :=
    (hf_cont.inner (hfns.contDiff_vel t).continuous).continuousOn.integrableOn_compact
      (isCompact_euclideanBox a b)
  have h2 : IntegrableOn (fun x ↦ ⟪nsCommutatorError filterOp f (u t) (uBar t) x, uBar t x⟫_ℝ)
      (euclideanBox a b) volume :=
    (hcomm_cont.inner (hfns.contDiff_vel t).continuous).continuousOn.integrableOn_compact
      (isCompact_euclideanBox a b)
  have hadd : l2BoxInner a b (fun x ↦ f (uBar t x) x +
      nsCommutatorError filterOp f (u t) (uBar t) x) (uBar t) =
      l2BoxInner a b (fun x ↦ f (uBar t x) x) (uBar t) +
        l2BoxInner a b (nsCommutatorError filterOp f (u t) (uBar t)) (uBar t) := by
    simp_rw [l2BoxInner_def, inner_add_left]
    exact integral_add h1 h2
  rw [hadd, add_assoc]

section TwoPointFilter

/-- Two-point symmetric `x₀`-averaging filter `ū(x) = (1 / 2) • (u(x) + u(x + (π, 0)))` on
`EuclideanSpace ℝ (Fin 2)`. -/
@[nolint defsWithUnderscore]
def twoPointXFilter (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (1 / 2 : ℝ) • (u x + u (x + EuclideanSpace.single 0 Real.pi))

theorem twoPointXFilter_def (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    twoPointXFilter u x = (1 / 2 : ℝ) • (u x + u (x + EuclideanSpace.single 0 Real.pi)) := by rfl

@[simp, grind =]
theorem twoPointXFilter_apply (u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    twoPointXFilter u x i = (1 / 2 : ℝ) * (u x i + u (x + EuclideanSpace.single 0 Real.pi) i) := by
  simp [twoPointXFilter]; ring

/-- `twoPointXFilter` commutes with `spatialDiv` on differentiable 2D velocity fields. -/
theorem spatialDiv_twoPointXFilter {u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hu : Differentiable ℝ u) (x : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv (twoPointXFilter u) x =
      (1 / 2 : ℝ) * (spatialDiv u x + spatialDiv u (x + EuclideanSpace.single 0 Real.pi)) := by
  set v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 Real.pi
  rw [spatialDiv_apply, spatialDiv_apply, spatialDiv_apply, ← Finset.sum_add_distrib,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have h1 : DifferentiableAt ℝ (fun z ↦ u z k) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp x (hu x)
  have h2 : DifferentiableAt ℝ (fun z ↦ u (z + v) k) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) k).differentiableAt.comp x
      ((hu (x + v)).comp x (differentiableAt_id.add_const v))
  have hsum : (fun z ↦ twoPointXFilter u z k) =
      fun z ↦ (1 / 2 : ℝ) • (u z k + u (z + v) k) :=
    funext fun z ↦ by rw [twoPointXFilter_apply, smul_eq_mul]
  have hd : partialDeriv k (fun z ↦ u (z + v) k) x = partialDeriv k (fun z ↦ u z k) (x + v) := by
    have hf := fderiv_comp_add_right (𝕜 := ℝ) (f := fun z ↦ u z k) (x := x) v
    rw [partialDeriv_apply, partialDeriv_apply, hf]
  rw [hsum, partialDeriv_const_smul k (1 / 2 : ℝ) (h1.fun_add h2), partialDeriv_add k h1 h2, hd,
    smul_eq_mul]

/-- Any classical 2D incompressible Navier–Stokes solution produces a classical
`IsFilteredNSSolution` under `twoPointXFilter`. -/
theorem isFilteredNSSolution_twoPointXFilter {invRe : ℝ}
    {f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {u : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    {p : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ} (hns : IsIncompressibleNSSolution invRe f u p) :
    IsFilteredNSSolution invRe twoPointXFilter f u (fun t ↦ twoPointXFilter (u t))
      (fun t x ↦ (1 / 2 : ℝ) * (p t x + p t (x + EuclideanSpace.single 0 Real.pi))) := by
  set v : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 Real.pi
  let uBar : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun t ↦ twoPointXFilter (u t)
  let pBar : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun t x ↦ (1 / 2 : ℝ) * (p t x + p t (x + v))
  have hu_tx : ContDiff ℝ 1 (Function.uncurry uBar) := by
    have hEq : Function.uncurry uBar = fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
        (1 / 2 : ℝ) • (Function.uncurry u q + Function.uncurry u (q + ((0 : ℝ), v))) :=
      funext fun ⟨t, x⟩ ↦ by simp [uBar, v, twoPointXFilter]
    rw [hEq]
    exact (hns.contDiff_uncurry.add
      (hns.contDiff_uncurry.comp (contDiff_id.add contDiff_const))).const_smul (1 / 2 : ℝ)
  have hu_x (t : ℝ) : ContDiff ℝ 2 (uBar t) := by
    have hEq : uBar t = fun x ↦ (1 / 2 : ℝ) • (u t x + u t (x + v)) :=
      funext fun x ↦ rfl
    rw [hEq]
    exact ((hns.contDiff_vel t).add
      ((hns.contDiff_vel t).comp (contDiff_id.add contDiff_const))).const_smul (1 / 2 : ℝ)
  have hp_x (t : ℝ) : ContDiff ℝ 1 (pBar t) :=
    ((hns.contDiff_press t).add
      ((hns.contDiff_press t).comp (contDiff_id.add contDiff_const))).const_smul (1 / 2 : ℝ)
  refine ⟨hu_tx, fun t ↦ ⟨(hns.contDiff_vel t).of_le one_le_two, hu_x t, hp_x t⟩,
    fun t x ↦ by
      rw [spatialDiv_twoPointXFilter ((hns.contDiff_vel t).differentiable two_ne_zero) x,
        hns.spatialDiv_eq_zero t x, hns.spatialDiv_eq_zero t (x + v), add_zero, mul_zero],
    fun t x ↦ ?_⟩
  have hdt : timeDerivVec (Function.uncurry uBar) t x =
      (1 / 2 : ℝ) • (timeDerivVec (Function.uncurry u) t x +
        timeDerivVec (Function.uncurry u) t (x + v)) := by
    have hs1 : HasDerivAt (fun s ↦ u s x) (timeDerivVec (Function.uncurry u) t x) t := by
      have hs := hasDerivAt_fst_slice
        ((hns.contDiff_uncurry.differentiable one_ne_zero (t, x)).hasFDerivAt)
      dsimp only [Function.uncurry] at hs
      rw [timeDerivVec_apply]
      dsimp only [Function.uncurry]
      rw [hs.deriv]
      exact hs
    have hs2 : HasDerivAt (fun s ↦ u s (x + v))
        (timeDerivVec (Function.uncurry u) t (x + v)) t := by
      have hs := hasDerivAt_fst_slice
        ((hns.contDiff_uncurry.differentiable one_ne_zero (t, x + v)).hasFDerivAt)
      dsimp only [Function.uncurry] at hs
      rw [timeDerivVec_apply]
      dsimp only [Function.uncurry]
      rw [hs.deriv]
      exact hs
    rw [timeDerivVec_apply]
    exact ((hs1.add hs2).const_smul (1 / 2 : ℝ)).deriv
  have hgrad : spatialGrad (pBar t) x =
      (1 / 2 : ℝ) • (spatialGrad (p t) x + spatialGrad (p t) (x + v)) := by
    have hpd1 := (hns.contDiff_press t).differentiable one_ne_zero x
    have hpd2 : DifferentiableAt ℝ (fun y ↦ p t (y + v)) x :=
      ((hns.contDiff_press t).differentiable one_ne_zero (x + v)).comp x
        (differentiableAt_id.add_const v)
    ext i
    rw [PiLp.smul_apply, smul_eq_mul, PiLp.add_apply, spatialGrad_apply, spatialGrad_apply,
      spatialGrad_apply,
      show pBar t = fun y ↦ (1 / 2 : ℝ) • (p t y + p t (y + v)) from
        funext fun y ↦ (smul_eq_mul _ _).symm,
      partialDeriv_const_smul i (1 / 2 : ℝ) (hpd1.fun_add hpd2), partialDeriv_add i hpd1 hpd2]
    have hf := fderiv_comp_add_right (𝕜 := ℝ) (f := p t) (x := x) v
    rw [partialDeriv_apply, partialDeriv_apply, partialDeriv_apply, hf, smul_eq_mul]
  have hlap : Δ (uBar t) x = (1 / 2 : ℝ) • (Δ (u t) x + Δ (u t) (x + v)) := by
    rw [laplacian_eq_sum_partialDeriv_of_contDiffAt (hu_x t).contDiffAt,
      laplacian_eq_sum_partialDeriv_of_contDiffAt (hns.contDiff_vel t).contDiffAt,
      laplacian_eq_sum_partialDeriv_of_contDiffAt (hns.contDiff_vel t).contDiffAt,
      ← Finset.sum_add_distrib, Finset.smul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hd1 := ((hns.contDiff_vel t).of_le one_le_two).differentiable one_ne_zero
    have hd2 : ∀ y, DifferentiableAt ℝ (fun z ↦ u t (z + v)) y := fun y ↦
      (hd1 (y + v)).comp y (differentiableAt_id.add_const v)
    have h1j : partialDeriv j (uBar t) = fun y ↦
        (1 / 2 : ℝ) • (partialDeriv j (u t) y + partialDeriv j (u t) (y + v)) := funext fun y ↦ by
      rw [show uBar t = fun z ↦ (1 / 2 : ℝ) • (u t z + u t (z + v)) from funext fun _ ↦ rfl,
        partialDeriv_const_smul j (1 / 2 : ℝ) ((hd1 y).fun_add (hd2 y)),
        partialDeriv_add j (hd1 y) (hd2 y)]
      have hf := fderiv_comp_add_right (𝕜 := ℝ) (f := u t) (x := y) v
      rw [partialDeriv_apply, partialDeriv_apply, hf]; rfl
    have hp1 := ((hns.contDiff_vel t).partialDeriv (m := 1) (by norm_num) j).differentiable
      one_ne_zero x
    have hp2 : DifferentiableAt ℝ (fun y ↦ partialDeriv j (u t) (y + v)) x :=
      ((((hns.contDiff_vel t).partialDeriv (m := 1) (by norm_num) j).differentiable one_ne_zero
        (x + v)).comp x (differentiableAt_id.add_const v))
    rw [h1j, partialDeriv_const_smul j (1 / 2 : ℝ) (hp1.fun_add hp2), partialDeriv_add j hp1 hp2]
    have hf := fderiv_comp_add_right (𝕜 := ℝ) (f := partialDeriv j (u t)) (x := x) v
    rw [partialDeriv_apply, partialDeriv_apply, hf]; rfl
  have hm1 := hns.momentum_eq t x
  have hm2 := hns.momentum_eq t (x + v)
  have hadd := congrArg ((1 / 2 : ℝ) • ·) (congrArg₂ (· + ·) hm1 hm2)
  have hcomm_eq : nsCommutatorError twoPointXFilter f (u t) (uBar t) x =
      divOuterProd (uBar t) (uBar t) x -
        (1 / 2 : ℝ) • (divOuterProd (u t) (u t) x + divOuterProd (u t) (u t) (x + v)) +
        (1 / 2 : ℝ) • (f (u t x) x + f (u t (x + v)) (x + v)) - f (uBar t x) x := by
    simp only [nsCommutatorError_def, twoPointXFilter_def, v]
  rw [hdt, hgrad, hlap]
  dsimp only
  rw [show twoPointXFilter (u t) = uBar t from rfl, hcomm_eq]
  simp only [smul_add, smul_neg] at hadd ⊢
  simp only [smul_comm invRe (1 / 2 : ℝ)]
  linear_combination (norm := abel) hadd

end TwoPointFilter

private lemma setInt_kolmogorov {h : EuclideanSpace ℝ (Fin 2) → ℝ} (hh : Continuous h) :
    ∫ x in kolmogorovBox, h x =
      ∫ x₀ in (0 : ℝ)..2 * Real.pi, ∫ x₁ in (0 : ℝ)..2 * Real.pi,
        h ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₀, x₁]) := by
  let eL : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] (Fin 2 → ℝ) := EuclideanSpace.equiv (Fin 2) ℝ
  let eF := MeasurableEquiv.finTwoArrow (α := ℝ)
  have heL_vol : MeasurePreserving eL volume volume := PiLp.volume_preserving_ofLp (Fin 2)
  have heF_vol : MeasurePreserving eF.symm (volume.prod volume) volume :=
    (volume_preserving_finTwoArrow ℝ).symm
  have hbox_eq : eL ⁻¹' Set.Icc (eL 0) (eL kolmogorovCorner) = kolmogorovBox := by
    ext x
    simp only [kolmogorovBox_def, mem_preimage, mem_euclideanBox_iff, mem_Icc, Pi.le_def,
      forall_and]
    rfl
  have hint : IntegrableOn (fun z : ℝ × ℝ ↦ h (eL.symm (eF.symm z)))
      (Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi)) :=
    ((hh.comp eL.symm.continuous).comp (Homeomorph.finTwoArrow (X := ℝ)).symm.continuous
      ).continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)
  have hp2 : 0 ≤ 2 * Real.pi := by positivity
  rw [show ∫ x in kolmogorovBox, h x =
        ∫ x in eL ⁻¹' Icc (eL 0) (eL kolmogorovCorner), h (eL.symm (eL x)) by
      rw [hbox_eq]; simp,
    heL_vol.setIntegral_preimage_emb eL.toHomeomorph.measurableEmbedding (fun y ↦ h (eL.symm y))
      (Icc (eL 0) (eL kolmogorovCorner)),
    ← heF_vol.setIntegral_preimage_emb eF.symm.measurableEmbedding (fun y ↦ h (eL.symm y))
      (Icc (eL 0) (eL kolmogorovCorner)),
    show eF.symm ⁻¹' Set.Icc (eL 0) (eL kolmogorovCorner) =
        Icc 0 (2 * Real.pi) ×ˢ Icc 0 (2 * Real.pi) by
      ext ⟨x₀, x₁⟩
      simp only [mem_preimage, mem_Icc, mem_prod, eF, eL, MeasurableEquiv.finTwoArrow]
      change (∀ i : Fin 2, 0 ≤ ![x₀, x₁] i) ∧
        (∀ i : Fin 2, ![x₀, x₁] i ≤ kolmogorovCorner i) ↔ _
      rw [Fin.forall_fin_two, Fin.forall_fin_two]; simp; tauto,
    MeasureTheory.setIntegral_prod _ hint, intervalIntegral.integral_of_le hp2,
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
  refine setIntegral_congr_fun measurableSet_Icc fun x₀ _ ↦ ?_
  rw [intervalIntegral.integral_of_le hp2,
    setIntegral_congr_set (Ioc_ae_eq_Icc (α := ℝ) (μ := volume))]
  refine setIntegral_congr_fun measurableSet_Icc fun x₁ _ ↦ ?_
  congr 1

private lemma partialDeriv_coord2 {g : ℝ → ℝ} {i j : Fin 2} {x : EuclideanSpace ℝ (Fin 2)}
    {g' : ℝ} (hg : HasDerivAt g g' (x i)) :
    partialDeriv j (fun y ↦ g (y i)) x = if j = i then g' else 0 := by
  have hd : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ g (y i))
      (g' • EuclideanSpace.proj (𝕜 := ℝ) i) x :=
    hg.comp_hasFDerivAt x (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt
  rw [partialDeriv_apply, hd.fderiv, smul_apply, smul_eq_mul]
  change g' * (Pi.single (M := fun _ ↦ ℝ) j (1 : ℝ) i) = _
  by_cases hji : j = i
  · subst hji; simp
  · simp [hji, Ne.symm hji]

private lemma partialDeriv_sep2 {f g : ℝ → ℝ} {f' g' : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hf : HasDerivAt f f' (x 0)) (hg : HasDerivAt g g' (x 1)) (j : Fin 2) :
    partialDeriv j (fun y ↦ f (y 0) * g (y 1)) x =
      if j = 0 then f' * g (x 1) else f (x 0) * g' := by
  have hd (k : Fin 2) {q : ℝ → ℝ} {q' : ℝ} (hq : HasDerivAt q q' (x k)) :
      DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 2) ↦ q (y k)) x :=
    (hq.hasFDerivAt.comp x (EuclideanSpace.proj (𝕜 := ℝ) k).hasFDerivAt).differentiableAt
  rw [partialDeriv_fun_mul j (hd 0 hf) (hd 1 hg), partialDeriv_coord2 (i := 0) hf,
    partialDeriv_coord2 (i := 1) hg]
  revert j; exact Fin.forall_fin_two.mpr ⟨by simp, by simp⟩

private def sgField (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (WithLp.equiv 2 (Fin 2 → ℝ)).symm
    ![Real.sin (x 1) + (-c * Real.cos (x 0)) * Real.cos (x 1),
      Real.cos (x 0) + (-c * Real.sin (x 0)) * Real.sin (x 1)]

private lemma sgField_zero (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sgField c x 0 = Real.sin (x 1) + (-c * Real.cos (x 0)) * Real.cos (x 1) := rfl

private lemma sgField_one (c : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    sgField c x 1 = Real.cos (x 0) + (-c * Real.sin (x 0)) * Real.sin (x 1) := rfl

private lemma sgField_spec (c : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (sgField c) ∧
    (∀ i : Fin 2, Function.Periodic (sgField c) ((2 * Real.pi) • EuclideanSpace.single i 1)) ∧
    (∀ x, spatialDiv (sgField c) x = 0) ∧
    l2BoxInner 0 kolmogorovCorner
      (nsCommutatorError twoPointXFilter 0 (sgField c) (twoPointXFilter (sgField c)))
      (twoPointXFilter (sgField c)) = -c * Real.pi ^ 2 := by
  let s0 : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := planarShearVelocity Real.sin
  have hx0 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).contDiff
  have hx1 : ContDiff ℝ (⊤ : ℕ∞) (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).contDiff
  have hsm : ContDiff ℝ (⊤ : ℕ∞) (sgField c) := contDiff_euclidean.mpr (Fin.forall_fin_two.mpr
    ⟨(Real.contDiff_sin.comp hx1).add
        ((contDiff_const.mul (Real.contDiff_cos.comp hx0)).mul (Real.contDiff_cos.comp hx1)),
      (Real.contDiff_cos.comp hx0).add
        ((contDiff_const.mul (Real.contDiff_sin.comp hx0)).mul (Real.contDiff_sin.comp hx1))⟩)
  have hp0 y (j : Fin 2) : partialDeriv j (fun z ↦ sgField c z 0) y =
      (if j = 1 then Real.cos (y 1) else 0) +
        (if j = 0 then c * Real.sin (y 0) * Real.cos (y 1) else
          c * Real.cos (y 0) * Real.sin (y 1)) := by
    have h0eq : (fun z ↦ sgField c z 0) =
        fun z ↦ Real.sin (z 1) + (-c * Real.cos (z 0)) * Real.cos (z 1) := rfl
    have hdA : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.sin (z 1)) y :=
      (Real.contDiff_sin.comp hx1).differentiable (by simp) y
    have hdB : DifferentiableAt ℝ
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (-c * Real.cos (z 0)) * Real.cos (z 1)) y :=
      ((contDiff_const.mul (Real.contDiff_cos.comp hx0)).mul
        (Real.contDiff_cos.comp hx1)).differentiable (by simp) y
    rw [h0eq, partialDeriv_add j hdA hdB,
      partialDeriv_coord2 (i := 1) (Real.hasDerivAt_sin _),
      partialDeriv_sep2 ((Real.hasDerivAt_cos _).const_mul (-c)) (Real.hasDerivAt_cos _) j]
    revert j; exact Fin.forall_fin_two.mpr ⟨by simp, by simp⟩
  have hp1 y : partialDeriv 1 (fun z ↦ sgField c z 1) y =
      -c * Real.sin (y 0) * Real.cos (y 1) := by
    have h1eq : (fun z ↦ sgField c z 1) =
        fun z ↦ Real.cos (z 0) + (-c * Real.sin (z 0)) * Real.sin (z 1) := rfl
    have hdA : DifferentiableAt ℝ (fun z : EuclideanSpace ℝ (Fin 2) ↦ Real.cos (z 0)) y :=
      (Real.contDiff_cos.comp hx0).differentiable (by simp) y
    have hdB : DifferentiableAt ℝ
        (fun z : EuclideanSpace ℝ (Fin 2) ↦ (-c * Real.sin (z 0)) * Real.sin (z 1)) y :=
      ((contDiff_const.mul (Real.contDiff_sin.comp hx0)).mul
        (Real.contDiff_sin.comp hx1)).differentiable (by simp) y
    rw [h1eq, partialDeriv_add 1 hdA hdB,
      partialDeriv_coord2 (i := 0) (Real.hasDerivAt_cos _),
      partialDeriv_sep2 ((Real.hasDerivAt_sin _).const_mul (-c)) (Real.hasDerivAt_sin _) 1]
    simp
  refine ⟨hsm, Fin.forall_fin_two.mpr ⟨fun x ↦ by
      ext k; revert k; exact Fin.forall_fin_two.mpr
        ⟨by simp [sgField], by simp [sgField]⟩,
      fun x ↦ by
        ext k; revert k; exact Fin.forall_fin_two.mpr
          ⟨by simp [sgField], by simp [sgField]⟩⟩,
    fun x ↦ by rw [spatialDiv_apply, Fin.sum_univ_two, hp0 x 0, hp1 x]; simp, ?_⟩
  rw [show twoPointXFilter (sgField c) = s0 by
    ext x k; revert k
    dsimp only [s0]
    refine Fin.forall_fin_two.mpr ⟨?_, ?_⟩
    · rw [twoPointXFilter_apply, planarShearVelocity_apply_zero, sgField_zero, sgField_zero,
        PiLp.add_apply, PiLp.add_apply, PiLp.single_apply, PiLp.single_apply]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, Real.cos_add_pi]
      ring
    · rw [twoPointXFilter_apply, planarShearVelocity_apply_one, sgField_one, sgField_one,
        PiLp.add_apply, PiLp.add_apply, PiLp.single_apply, PiLp.single_apply]
      simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte, add_zero, Real.cos_add_pi, Real.sin_add_pi]
      ring]
  have hcu y : divOuterProd (sgField c) (sgField c) y 0 =
      (Real.sin (y 1) - c * Real.cos (y 0) * Real.cos (y 1)) *
        (c * Real.sin (y 0) * Real.cos (y 1)) +
      (Real.cos (y 0) - c * Real.sin (y 0) * Real.sin (y 1)) *
        (Real.cos (y 1) + c * Real.cos (y 0) * Real.sin (y 1)) := by
    have hd i := (contDiff_euclidean.mp hsm i).differentiable (by simp) y
    rw [divOuterProd_apply, Fin.sum_univ_two, partialDeriv_fun_mul 0 (hd 0) (hd 0),
      partialDeriv_fun_mul 1 (hd 0) (hd 1), hp0 y 0, hp0 y 1, hp1 y, sgField_zero, sgField_one]
    simp only [Fin.isValue, Fin.reduceEq, ↓reduceIte]
    ring
  have hpt x : ⟪nsCommutatorError twoPointXFilter 0 (sgField c) s0 x, s0 x⟫_ℝ =
      -c * Real.cos (x 0) ^ 2 * Real.sin (x 1) ^ 2 +
        c ^ 2 * (Real.cos (x 0) * Real.sin (x 0)) * Real.sin (x 1) := by
    have hs0_diff : DifferentiableAt ℝ s0 x :=
      ((contDiff_planarShearVelocity (Real.contDiff_sin (n := 1))).differentiable one_ne_zero) x
    have hdiv_s0 : spatialDiv s0 x = 0 := by
      rw [spatialDiv_eq_pointwiseDiv hs0_diff]
      exact pointwiseDiv_planarShearVelocity (Real.hasDerivAt_sin (x 1)).differentiableAt
    have hcb : divOuterProd s0 s0 x 0 = 0 := by
      rw [divOuterProd_eq_directionalConvection hs0_diff hs0_diff hdiv_s0,
        directionalConvection_planarShearVelocity_self (Real.hasDerivAt_sin (x 1)).differentiableAt]
      rfl
    rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Fin.sum_univ_two]
    dsimp only [s0] at hcb ⊢
    simp only [star_trivial, planarShearVelocity_apply_zero,
      planarShearVelocity_apply_one, mul_zero, add_zero, nsCommutatorError_apply, hcb, zero_sub,
      Pi.zero_apply, PiLp.zero_apply, sub_zero, twoPointXFilter_apply, hcu x,
      hcu (x + EuclideanSpace.single 0 Real.pi), PiLp.add_apply, PiLp.single_apply,
      Fin.isValue, Fin.reduceEq, ↓reduceIte, Real.cos_add_pi, Real.sin_add_pi]
    linear_combination c ^ 2 * (Real.cos (x 0) * Real.sin (x 0)) * Real.sin (x 1) *
      Real.cos_sq_add_sin_sq (x 1)
  rw [l2BoxInner_def]
  simp_rw [hpt]
  rw [← kolmogorovBox_def]
  have hpt_c : Continuous fun x : EuclideanSpace ℝ (Fin 2) ↦
      -c * Real.cos (x 0) ^ 2 * Real.sin (x 1) ^ 2 +
        c ^ 2 * (Real.cos (x 0) * Real.sin (x 0)) * Real.sin (x 1) :=
    ((continuous_const.mul ((Real.continuous_cos.comp hx0.continuous).pow 2)).mul
      ((Real.continuous_sin.comp hx1.continuous).pow 2)).add
      (((continuous_const.mul ((Real.continuous_cos.comp hx0.continuous).mul
        (Real.continuous_sin.comp hx0.continuous))).mul (Real.continuous_sin.comp hx1.continuous)))
  rw [setInt_kolmogorov hpt_c]
  simp_rw [show ∀ x₀ x₁ : ℝ, ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₀, x₁]) 0 = x₀ from
    fun _ _ ↦ rfl]
  simp_rw [show ∀ x₀ x₁ : ℝ, ((WithLp.equiv 2 (Fin 2 → ℝ)).symm ![x₀, x₁]) 1 = x₁ from
    fun _ _ ↦ rfl]
  simp_rw [show ∀ x₀, (∫ x₁ in (0 : ℝ)..2 * Real.pi,
      -c * Real.cos x₀ ^ 2 * Real.sin x₁ ^ 2 +
        c ^ 2 * (Real.cos x₀ * Real.sin x₀) * Real.sin x₁) = (-c * Real.pi) * Real.cos x₀ ^ 2 from
    fun x₀ ↦ by
      rw [intervalIntegral.integral_add (Continuous.intervalIntegrable (by fun_prop) _ _)
        (Continuous.intervalIntegrable (by fun_prop) _ _), intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const_mul,
        show (∫ x₁ in (0 : ℝ)..2 * Real.pi, Real.sin x₁ ^ 2) = Real.pi by
          rw [integral_sin_sq]; simp]
      simp; ring]
  rw [intervalIntegral.integral_const_mul,
    show (∫ x₀ in (0 : ℝ)..2 * Real.pi, Real.cos x₀ ^ 2) = Real.pi by rw [integral_cos_sq]; simp]
  ring

/-- **Sign-indefiniteness of subgrid energy exchange** (`appendix_NS.tex` line 47):
exhibits `C^∞` `2π`-periodic divergence-free 2D fields `uPos, uNeg` whose commutator inner product
`⟨𝒞(u, ū), ū⟩` under `twoPointXFilter` (`f = 0`) is strictly positive and strictly negative. -/
theorem exists_pos_and_neg_subgridEnergyExchange :
    ∃ uPos uNeg : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      ContDiff ℝ (⊤ : ℕ∞) uPos ∧ ContDiff ℝ (⊤ : ℕ∞) uNeg ∧
      (∀ i : Fin 2, Function.Periodic uPos ((2 * Real.pi) • EuclideanSpace.single i 1)) ∧
      (∀ i : Fin 2, Function.Periodic uNeg ((2 * Real.pi) • EuclideanSpace.single i 1)) ∧
      (∀ x, spatialDiv uPos x = 0) ∧ (∀ x, spatialDiv uNeg x = 0) ∧
      0 < l2BoxInner 0 kolmogorovCorner
        (nsCommutatorError twoPointXFilter 0 uPos (twoPointXFilter uPos)) (twoPointXFilter uPos) ∧
      l2BoxInner 0 kolmogorovCorner
        (nsCommutatorError twoPointXFilter 0 uNeg (twoPointXFilter uNeg))
        (twoPointXFilter uNeg) < 0 := by
  have hp := sgField_spec (-1)
  have hn := sgField_spec 1
  exact ⟨sgField (-1), sgField 1, hp.1, hn.1, hp.2.1, hn.2.1, hp.2.2.1, hn.2.2.1,
    by rw [hp.2.2.2]; linarith [sq_pos_of_pos Real.pi_pos],
    by rw [hn.2.2.2]; linarith [sq_pos_of_pos Real.pi_pos]⟩

end FilteredNS

/-! ### 3. Discrete DNS, Reduced Closure, and Stochastic Conditional Forecasting -/

section DiscreteAndForecast

section DiscreteClosure

variable {D d : ℕ} {Θ P : Type*}
  (A : EuclideanSpace ℝ (Fin D) →ₗ[ℝ] EuclideanSpace ℝ (Fin d))
  (F_h : EuclideanSpace ℝ (Fin D) → P → EuclideanSpace ℝ (Fin D))
  (G_h : Θ → EuclideanSpace ℝ (Fin d) → P → EuclideanSpace ℝ (Fin d))
  (θ : Θ) (μ : P) (u u₀ : EuclideanSpace ℝ (Fin D)) (v₀ : EuclideanSpace ℝ (Fin d)) (n : ℕ)

/-- High-fidelity DNS trajectory `u_h^{n+1} = F_h(u_h^n ; μ)`. -/
@[nolint defsWithUnderscore]
def highFidelityTrajectory : ℕ → EuclideanSpace ℝ (Fin D)
  | 0 => u₀
  | n + 1 => F_h (highFidelityTrajectory n) μ

theorem highFidelityTrajectory_def :
    highFidelityTrajectory F_h μ u₀ 0 = u₀ ∧
      ∀ n : ℕ, highFidelityTrajectory F_h μ u₀ (n + 1) =
        F_h (highFidelityTrajectory F_h μ u₀ n) μ := ⟨by rfl, fun _ ↦ by rfl⟩

@[simp, grind =]
theorem highFidelityTrajectory_zero : highFidelityTrajectory F_h μ u₀ 0 = u₀ := by rfl

@[simp, grind =]
theorem highFidelityTrajectory_succ :
    highFidelityTrajectory F_h μ u₀ (n + 1) = F_h (highFidelityTrajectory F_h μ u₀ n) μ := by rfl

/-- Parameterized reduced evolution `v_h^{n+1} = G_h^θ(v_h^n ; μ)`. -/
@[nolint defsWithUnderscore]
def reducedTrajectory : ℕ → EuclideanSpace ℝ (Fin d)
  | 0 => v₀
  | n + 1 => G_h θ (reducedTrajectory n) μ

@[simp, grind =]
theorem reducedTrajectory_zero : reducedTrajectory G_h θ μ v₀ 0 = v₀ := by rfl

@[simp, grind =]
theorem reducedTrajectory_succ :
    reducedTrajectory G_h θ μ v₀ (n + 1) = G_h θ (reducedTrajectory G_h θ μ v₀ n) μ := by rfl

/-- Filtered DNS trajectory `ū_h^n := A u_h^n ∈ ℝ^d` (`sections/preliminaries.tex` line 20). -/
@[nolint defsWithUnderscore]
def filteredDNSTrajectory : EuclideanSpace ℝ (Fin d) := A (highFidelityTrajectory F_h μ u₀ n)

theorem filteredDNSTrajectory_def :
    filteredDNSTrajectory A F_h μ u₀ n = A (highFidelityTrajectory F_h μ u₀ n) := by rfl

/-- Discrete filter-evolution closure defect `A(F_h(u ; μ)) - G_h^θ(A u ; μ)`. -/
@[nolint defsWithUnderscore]
def discreteClosureDefect : EuclideanSpace ℝ (Fin d) := A (F_h u μ) - G_h θ (A u) μ

theorem discreteClosureDefect_def :
    discreteClosureDefect A F_h G_h θ μ u = A (F_h u μ) - G_h θ (A u) μ := by rfl

/-- Exact one-step decomposition of `filteredDNSTrajectory` into reduced prediction + defect. -/
theorem filteredDNSTrajectory_succ_eq :
    filteredDNSTrajectory A F_h μ u₀ (n + 1) =
      G_h θ (filteredDNSTrajectory A F_h μ u₀ n) μ +
        discreteClosureDefect A F_h G_h θ μ (highFidelityTrajectory F_h μ u₀ n) := by
  simp [filteredDNSTrajectory, discreteClosureDefect]

/-- Vanishing `discreteClosureDefect` implies `reducedTrajectory = filteredDNSTrajectory`. -/
theorem reducedTrajectory_eq_filteredDNSTrajectory_of_defect_eq_zero
    (hcomm : ∀ k, discreteClosureDefect A F_h G_h θ μ (highFidelityTrajectory F_h μ u₀ k) = 0)
    (m : ℕ) : reducedTrajectory G_h θ μ (A u₀) m = filteredDNSTrajectory A F_h μ u₀ m := by
  induction m with
  | zero => rfl
  | succ k ih => rw [reducedTrajectory_succ, ih, filteredDNSTrajectory_succ_eq, hcomm k, add_zero]

end DiscreteClosure

/-- Stochastic conditional forecasting process `Ū_h^{n+1} ~ p(ū_h^{n+1} | ū_h^n)`
(`sections/preliminaries.tex`, line 34, Equation (5)). -/
@[nolint defsWithUnderscore]
def IsConditionalForecastChain {d : ℕ} {Ω : Type*} [MeasurableSpace Ω] (P_prob : Measure Ω)
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d)))
    (U : ℕ → Ω → EuclideanSpace ℝ (Fin d)) : Prop :=
  (∀ n, Measurable (U n)) ∧
    ∀ n, P_prob.map (fun ω ↦ (U n ω, U (n + 1) ω)) = (P_prob.map (U n)) ⊗ₘ κ

@[simp, grind =]
theorem isConditionalForecastChain_iff {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P_prob : Measure Ω} {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))}
    {U : ℕ → Ω → EuclideanSpace ℝ (Fin d)} :
    IsConditionalForecastChain P_prob κ U ↔
      (∀ n, Measurable (U n)) ∧
        ∀ n, P_prob.map (fun ω ↦ (U n ω, U (n + 1) ω)) = (P_prob.map (U n)) ⊗ₘ κ := by rfl

/-- Marginal law recursion `Law(U_{n+1}) = κ ∘ₘ Law(U_n)` for a conditional forecast chain. -/
theorem law_succ_of_isConditionalForecastChain {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P_prob : Measure Ω} [IsFiniteMeasure P_prob]
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsSFiniteKernel κ]
    {U : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hU : IsConditionalForecastChain P_prob κ U)
    (n : ℕ) : P_prob.map (U (n + 1)) = κ ∘ₘ (P_prob.map (U n)) := by
  have : IsFiniteMeasure (P_prob.map (U n)) :=
    ⟨by rw [Measure.map_apply (hU.1 n) MeasurableSet.univ]; exact measure_lt_top _ _⟩
  have hs := congrArg Measure.snd (hU.2 n)
  rwa [Measure.snd_compProd, Measure.snd, Measure.map_map measurable_snd
    ((hU.1 n).prodMk (hU.1 (n + 1)))] at hs

/-- Canonical `TauCeti.Probability.markovChainLaw ν κ` satisfies both
`IsConditionalForecastChain` and `TauCeti.Probability.IsMarkovChain`. -/
theorem isConditionalForecastChain_markovChainLaw {d : ℕ}
    (ν : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure ν]
    (κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))) [IsMarkovKernel κ] :
    IsConditionalForecastChain (markovChainLaw ν κ) κ (fun n x ↦ x n) ∧
      IsMarkovChain Filtration.piLE (fun n x ↦ x n) κ (markovChainLaw ν κ) :=
  ⟨⟨fun n ↦ measurable_pi_apply n, fun n ↦ markovChainLaw_map_pair_succ ν κ n⟩,
    isMarkovChain_markovChainLaw ν κ⟩

/-- Any stochastic trajectory whose path law is `TauCeti.Probability.markovChainLaw ν κ` forms a
`IsConditionalForecastChain`. -/
theorem isConditionalForecastChain_of_hasLaw_markovChainLaw {d : ℕ} {Ω : Type*}
    [MeasurableSpace Ω] {P_prob : Measure Ω}
    {ν : Measure (EuclideanSpace ℝ (Fin d))} [IsFiniteMeasure ν]
    {κ : Kernel (EuclideanSpace ℝ (Fin d)) (EuclideanSpace ℝ (Fin d))} [IsMarkovKernel κ]
    {U : ℕ → Ω → EuclideanSpace ℝ (Fin d)} (hUm : ∀ n, Measurable (U n))
    (hLaw : HasLaw (fun ω n ↦ U n ω) (markovChainLaw ν κ) P_prob) :
    IsConditionalForecastChain P_prob κ U := by
  refine ⟨hUm, fun n ↦ ?_⟩
  have hpath : Measurable (fun ω k ↦ U k ω) := measurable_pi_iff.mpr hUm
  have hL : (fun ω ↦ (U n ω, U (n + 1) ω)) =
      (fun x : ℕ → EuclideanSpace ℝ (Fin d) ↦ (x n, x (n + 1))) ∘ (fun ω k ↦ U k ω) := rfl
  have hR : U n = (fun x : ℕ → EuclideanSpace ℝ (Fin d) ↦ x n) ∘ (fun ω k ↦ U k ω) := rfl
  rw [hL, ← Measure.map_map ((measurable_pi_apply n).prodMk (measurable_pi_apply (n + 1))) hpath,
    hLaw.map_eq, markovChainLaw_map_pair_succ ν κ n]
  congr 1
  rw [hR, ← Measure.map_map (measurable_pi_apply n) hpath, hLaw.map_eq]

/-- Deterministic reduced PDE trajectories embed into `IsConditionalForecastChain`. -/
theorem isConditionalForecastChain_reducedTrajectory {d : ℕ} {Θ P Ω : Type*} [MeasurableSpace Ω]
    (P_prob : Measure Ω) [IsFiniteMeasure P_prob]
    (G_h : Θ → EuclideanSpace ℝ (Fin d) → P → EuclideanSpace ℝ (Fin d)) (θ : Θ) (μ : P)
    (hG : Measurable (fun v ↦ G_h θ v μ)) {U₀ : Ω → EuclideanSpace ℝ (Fin d)}
    (hU₀ : Measurable U₀) :
    IsConditionalForecastChain P_prob (Kernel.deterministic (fun v ↦ G_h θ v μ) hG)
      (fun n ω ↦ reducedTrajectory G_h θ μ (U₀ ω) n) := by
  let X n ω := reducedTrajectory G_h θ μ (U₀ ω) n
  have hm n : Measurable (X n) := by
    induction n with
    | zero => exact hU₀
    | succ _ ih => exact hG.comp ih
  refine ⟨hm, fun n ↦ ?_⟩
  have : IsFiniteMeasure (P_prob.map (X n)) :=
    ⟨by rw [Measure.map_apply (hm n) MeasurableSet.univ]; exact measure_lt_top _ _⟩
  ext s hs
  rw [Measure.compProd_apply hs, Measure.map_apply ((hm n).prodMk (hm (n + 1))) hs,
    lintegral_map (Kernel.measurable_kernel_prodMk_left hs) (hm n)]
  simp only [Kernel.deterministic_apply,
    show ∀ ω, Measure.dirac (G_h θ (X n ω) μ) (Prod.mk (X n ω) ⁻¹' s) =
      s.indicator 1 (X n ω, G_h θ (X n ω) μ) from fun _ ↦ by
      rw [Measure.dirac_apply' _ (measurable_prodMk_left hs)]; rfl]
  exact (lintegral_indicator_one (((hm n).prodMk (hm (n + 1))) hs)).symm

end DiscreteAndForecast

end Papers.arxiv_2504_05852
