module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: I. V. Anikin,
   "Complexity of Radon transforms", arXiv:2506.18911 (v2),
   https://arxiv.org/abs/2506.18911 (DOI: 10.54546/NaturalSciRev.100501).
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_18911.FourierSlice
public import Mathlib.Analysis.Fourier.ZMod

import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Hybrid Wigner-Like Transforms and Transverse Reconstruction (`arXiv:2506.18911v2`)

This module formalizes Sections 4--5 of I. V. Anikin, *Complexity of Radon transforms*
(`arXiv:2506.18911v2`, *Natural Sci.Rev.* 2 (2025) 5, 100501), developing the 3D-to-2D slicing
calculus, Schwartz-space lifts of the continuous and discrete hybrid transforms $F$ and
$\widetilde{F}$, commutativity with `radonTransform2D`, non-reality witnesses
($\mathrm{Im} \neq 0$), and exact transverse reconstruction via 1D Fourier inversion, `ZMod` DFT,
and Bohr ergodic means.

## Main declarations

- `Papers.«arxiv-2506.18911».sliceAt`, `Papers.«arxiv-2506.18911».sliceList`,
  `Papers.«arxiv-2506.18911».euclid3SliceCLM`, `Papers.«arxiv-2506.18911».euclid3SliceMap`,
  `Papers.«arxiv-2506.18911».sliceAtSchwartz`, `Papers.«arxiv-2506.18911».schwartzOfReal`:
  transverse slicing and Schwartz lifts along $x_3$-hyperplanes.
- `Papers.«arxiv-2506.18911».continuous_hybridWigner`,
  `Papers.«arxiv-2506.18911».integrable_hybridWigner`,
  `Papers.«arxiv-2506.18911».fourier_hybridWigner_eq`,
  `Papers.«arxiv-2506.18911».hybridWignerSchwartz`,
  `Papers.«arxiv-2506.18911».discreteHybridWignerSchwartz`,
  `Papers.«arxiv-2506.18911».radonTransform2D_hybridWigner`,
  `Papers.«arxiv-2506.18911».radonTransform2D_discreteHybridWigner`: Schwartz regularity, Fourier
  intertwining, and planar Radon transform identities.
- `Papers.«arxiv-2506.18911».exists_hybridWigner_nonreal_witness`,
  `Papers.«arxiv-2506.18911».exists_discreteHybridWigner_nonreal_witness`: non-reality witnesses for
  $F$, $\widetilde{F}$, $\mathcal{R}[F]$, and $\mathcal{R}[\widetilde{F}]$.
- `Papers.«arxiv-2506.18911».eq_inverseFourier_hybridWigner`,
  `Papers.«arxiv-2506.18911».discreteHybridWigner_uniform_eq_dft`,
  `Papers.«arxiv-2506.18911».eq_sum_discreteHybridWigner_uniform`,
  `Papers.«arxiv-2506.18911».tendsto_bohrMean_discreteHybridWigner`,
  `Papers.«arxiv-2506.18911».tendsto_oneSidedBohrMean_discreteHybridWigner`: continuous,
  uniform-DFT, and Bohr-ergodic transverse reconstruction of $f(x_1, x_2, x_3)$.

## Source correspondence

- Section 4 (`\label{Dim-2-3}`, `\label{S-1}`): `sliceAt`, `sliceList`, `euclid3SliceCLM`,
  `euclid3SliceMap`, `sliceAtSchwartz`, `schwartzOfReal`.
- Section 5 (`\label{D-F-1}`, `\label{D-F-2}`, `\label{D-R-F-1}`, `\label{F-1}`):
  `continuous_hybridWigner`, `integrable_hybridWigner`, `fourier_hybridWigner_eq`,
  `hybridWignerSchwartz`, `discreteHybridWignerSchwartz`,
  `integrable_slice_radonTransform2D_hybridWigner`, `radonTransform2D_hybridWigner`,
  `radonTransform2D_discreteHybridWigner`, `exists_hybridWigner_nonreal_witness`,
  `exists_discreteHybridWigner_nonreal_witness`, `eq_inverseFourier_hybridWigner`,
  `discreteHybridWigner_uniform_eq_dft`, `eq_sum_discreteHybridWigner_uniform`,
  `tendsto_bohrMean_discreteHybridWigner`, `tendsto_oneSidedBohrMean_discreteHybridWigner`.
-/

public section

namespace Papers.arxiv_2506_18911

open MeasureTheory Real InnerProductSpace Filter
open scoped Real ENNReal NNReal FourierTransform SchwartzMap Topology

section TransverseSlicing

/-- Transverse 2D slice $f(\cdot, x_3) : \mathbb{R}^2 \to E$ of a 3D function at height
$x_3 \in \mathbb{R}$. -/
noncomputable def sliceAt {E : Type*} (f : EuclideanSpace ℝ (Fin 3) → E) (x₃ : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) : E :=
  f (euclid3Mk xy x₃)

/-- Function-level unfolding of `Papers.«arxiv-2506.18911».sliceAt`. -/
lemma sliceAt_def {E : Type*} (f : EuclideanSpace ℝ (Fin 3) → E) (x₃ : ℝ) :
    sliceAt f x₃ = fun xy ↦ f (euclid3Mk xy x₃) := by rfl

/-- Pointwise evaluation of `Papers.«arxiv-2506.18911».sliceAt`. -/
@[simp]
theorem sliceAt_apply {E : Type*} (f : EuclideanSpace ℝ (Fin 3) → E) (x₃ : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    sliceAt f x₃ xy = f (euclid3Mk xy x₃) := by rfl

/-- Finite family of $N$ transverse 2D slices $n \mapsto f(\cdot, z_n)$ at slice coordinates
`zs : Fin N → ℝ`. -/
noncomputable def sliceList {E : Type*} {N : ℕ} (f : EuclideanSpace ℝ (Fin 3) → E)
    (zs : Fin N → ℝ) : Fin N → EuclideanSpace ℝ (Fin 2) → E :=
  fun n ↦ sliceAt f (zs n)

/-- Function-level unfolding of `Papers.«arxiv-2506.18911».sliceList`. -/
lemma sliceList_def {E : Type*} {N : ℕ} (f : EuclideanSpace ℝ (Fin 3) → E) (zs : Fin N → ℝ) :
    sliceList f zs = fun n ↦ sliceAt f (zs n) := by rfl

/-- Pointwise evaluation of `Papers.«arxiv-2506.18911».sliceList`. -/
@[simp]
theorem sliceList_apply {E : Type*} {N : ℕ} (f : EuclideanSpace ℝ (Fin 3) → E)
    (zs : Fin N → ℝ) (n : Fin N) :
    sliceList f zs n = sliceAt f (zs n) := by rfl

/-- Continuous $\mathbb{R}$-linear isometric inclusion `xy ↦ euclid3Mk xy 0` from $\mathbb{R}^2$
into $\mathbb{R}^3$. -/
noncomputable def euclid3SliceCLM : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  euclid3ToProdCLE.symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.inl ℝ (EuclideanSpace ℝ (Fin 2)) ℝ)

/-- Function-level unfolding of `Papers.«arxiv-2506.18911».euclid3SliceCLM`. -/
lemma euclid3SliceCLM_def :
    (euclid3SliceCLM : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) =
      fun xy ↦ euclid3Mk xy 0 := by rfl

/-- Pointwise evaluation of `Papers.«arxiv-2506.18911».euclid3SliceCLM`. -/
@[simp]
theorem euclid3SliceCLM_apply (xy : EuclideanSpace ℝ (Fin 2)) :
    euclid3SliceCLM xy = euclid3Mk xy 0 := by rfl

/-- Affine slice embedding `xy ↦ euclid3Mk xy x₃` of $\mathbb{R}^2$ into $\mathbb{R}^3$ at fixed
height $x_3 \in \mathbb{R}$. -/
noncomputable def euclid3SliceMap (x₃ : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  euclid3Mk xy x₃

/-- Function-level unfolding of `Papers.«arxiv-2506.18911».euclid3SliceMap`. -/
lemma euclid3SliceMap_def (x₃ : ℝ) :
    euclid3SliceMap x₃ = fun xy ↦ euclid3Mk xy x₃ := by rfl

/-- Pointwise evaluation of `Papers.«arxiv-2506.18911».euclid3SliceMap`. -/
@[simp]
theorem euclid3SliceMap_apply (x₃ : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    euclid3SliceMap x₃ xy = euclid3Mk xy x₃ := by rfl

/-- Affine decomposition `euclid3SliceMap x₃ xy = euclid3SliceCLM xy + euclid3Mk 0 x₃`. -/
theorem euclid3SliceMap_eq (x₃ : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    euclid3SliceMap x₃ xy = euclid3SliceCLM xy + euclid3Mk 0 x₃ := by
  ext i; fin_cases i <;> simp

/-- The affine slice embedding `euclid3SliceMap x₃` has temperate growth. -/
theorem hasTemperateGrowth_euclid3SliceMap (x₃ : ℝ) :
    (euclid3SliceMap x₃).HasTemperateGrowth := by
  have hfun : euclid3SliceMap x₃ = fun xy ↦ euclid3SliceCLM xy + euclid3Mk 0 x₃ :=
    funext (euclid3SliceMap_eq x₃)
  rw [hfun]
  exact euclid3SliceCLM.hasTemperateGrowth.add (.const _)

/-- The affine slice embedding `euclid3SliceMap x₃` is 1-antilipschitz (an isometry). -/
theorem antilipschitz_euclid3SliceMap (x₃ : ℝ) : AntilipschitzWith 1 (euclid3SliceMap x₃) := by
  refine (Isometry.of_dist_eq fun xy₁ xy₂ ↦ ?_).antilipschitzWith
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : euclid3SliceMap x₃ xy₁ - euclid3SliceMap x₃ xy₂ = euclid3Mk (xy₁ - xy₂) 0 := by
    ext i; fin_cases i <;> simp
  rw [hsub]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by rw [norm_sq_euclid3Mk]; ring)

/-- Schwartz-space transverse slice of $f \in \mathcal{S}(\mathbb{R}^3; E)$ at height
$x_3 \in \mathbb{R}$. -/
noncomputable def sliceAtSchwartz {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), E)) (x₃ : ℝ) : 𝓢(EuclideanSpace ℝ (Fin 2), E) :=
  SchwartzMap.compCLMOfAntilipschitz ℂ (hasTemperateGrowth_euclid3SliceMap x₃)
    (antilipschitz_euclid3SliceMap x₃) f

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».sliceAtSchwartz`. -/
lemma sliceAtSchwartz_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), E)) (x₃ : ℝ) :
    sliceAtSchwartz f x₃ =
      SchwartzMap.compCLMOfAntilipschitz ℂ (hasTemperateGrowth_euclid3SliceMap x₃)
        (antilipschitz_euclid3SliceMap x₃) f := by rfl

/-- Pointwise evaluation of `Papers.«arxiv-2506.18911».sliceAtSchwartz`. -/
@[simp]
theorem sliceAtSchwartz_apply {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), E)) (x₃ : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) :
    sliceAtSchwartz f x₃ xy = f (euclid3Mk xy x₃) := by rfl

/-- Coerce a real-valued Schwartz function $f \in \mathcal{S}(V; \mathbb{R})$ to a complex-valued
Schwartz function in $\mathcal{S}(V; \mathbb{C})$. -/
noncomputable def schwartzOfReal {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : 𝓢(V, ℝ)) : 𝓢(V, ℂ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».schwartzOfReal`. -/
lemma schwartzOfReal_def {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (f : 𝓢(V, ℝ)) :
    schwartzOfReal f = SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.ofRealCLM f := by rfl

/-- Pointwise evaluation of `Papers.«arxiv-2506.18911».schwartzOfReal`. -/
@[simp]
theorem schwartzOfReal_apply {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (f : 𝓢(V, ℝ)) (x : V) :
    schwartzOfReal f x = (f x : ℂ) := by rfl

end TransverseSlicing

section SchwartzHybridWigner

private lemma norm_exp_neg_I_mul_mul (k x₃ : ℝ) :
    ‖Complex.exp (-Complex.I * (k : ℂ) * (x₃ : ℂ))‖ = 1 := by
  rw [show -Complex.I * (k : ℂ) * (x₃ : ℂ) = ((-(k * x₃) : ℝ) : ℂ) * Complex.I by
    push_cast; ring, Complex.norm_exp_ofReal_mul_I]

private lemma norm_schwartz_real_le_one_add_pow (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ))
    (m : ℕ) (v : EuclideanSpace ℝ (Fin 3)) :
    (1 + ‖v‖ ^ m) * ‖f v‖ ≤
      SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ m 0 f := by
  rw [add_mul, one_mul]
  exact add_le_add (SchwartzMap.norm_le_seminorm ℝ f v)
    (SchwartzMap.norm_pow_mul_le_seminorm ℝ f m v)

/-- For $f \in \mathcal{S}(\mathbb{R}^3; \mathbb{R})$ and any momentum $k \in \mathbb{R}$, the
continuous hybrid function $x_\perp \mapsto F(x_\perp; k)$ is continuous on $\mathbb{R}^2$. -/
theorem continuous_hybridWigner (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (k : ℝ) :
    Continuous (hybridWigner f k) := by
  rw [hybridWigner_def]
  let M : ℝ := SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 2 0 f
  refine MeasureTheory.continuous_of_dominated
    (bound := fun x₃ : ℝ ↦ M * (1 + x₃ ^ 2)⁻¹) ?_ ?_ (integrable_inv_one_add_sq.const_mul M) ?_
  · intro xy
    have hline : Continuous fun x₃ : ℝ ↦ euclid3ToProdCLE.symm (xy, x₃) :=
      euclid3ToProdCLE.symm.continuous.comp (continuous_const.prodMk continuous_id)
    exact ((Complex.continuous_ofReal.comp (f.continuous.comp hline)).mul
      (by fun_prop)).aestronglyMeasurable
  · intro xy
    refine Filter.Eventually.of_forall fun x₃ ↦ ?_
    have hpos : 0 < 1 + x₃ ^ 2 := by positivity
    rw [norm_mul, Complex.norm_real, norm_exp_neg_I_mul_mul, mul_one, ← div_eq_mul_inv,
      le_div_iff₀ hpos, mul_comm]
    have hsq : 1 + x₃ ^ 2 ≤ 1 + ‖euclid3Mk xy x₃‖ ^ 2 := by
      rw [norm_sq_euclid3Mk]; linarith [sq_nonneg ‖xy‖]
    exact (mul_le_mul_of_nonneg_right hsq (norm_nonneg _)).trans
      (norm_schwartz_real_le_one_add_pow f 2 (euclid3Mk xy x₃))
  · exact Filter.Eventually.of_forall fun x₃ ↦
      (Complex.continuous_ofReal.comp (f.continuous.comp
        (euclid3ToProdCLE.symm.continuous.comp
          (continuous_id.prodMk continuous_const)))).mul continuous_const

/-- For $f \in \mathcal{S}(\mathbb{R}^3; \mathbb{R})$ and any momentum $k \in \mathbb{R}$, the
continuous hybrid function $F(\cdot; k)$ belongs to $L^1(\mathbb{R}^2; \mathbb{C})$. -/
theorem integrable_hybridWigner (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (k : ℝ) :
    Integrable (hybridWigner f k) volume := by
  let g : EuclideanSpace ℝ (Fin 3) → ℂ :=
    fun v ↦ (f v : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (v.ofLp 2 : ℂ))
  have hg_cont : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦
      Complex.exp (-Complex.I * (k : ℂ) * (v.ofLp 2 : ℂ)) :=
    Complex.continuous_exp.comp
      ((continuous_const.mul Complex.continuous_ofReal).comp (PiLp.continuous_apply 2 _ 2))
  have hg : Integrable g volume :=
    (schwartzOfReal f).integrable.mul_bdd hg_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by rw [norm_exp_neg_I_mul_mul])
  let e := euclid3ToProdCLE.symm.toHomeomorph.toMeasurableEquiv
  have hcomp : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ g (e p))
      (volume.prod volume) :=
    (measurePreserving_euclid3ToProdCLE_symm.integrable_comp_emb e.measurableEmbedding).mpr hg
  simpa only [hybridWigner_def, g, e, Homeomorph.toMeasurableEquiv_coe,
    ContinuousLinearEquiv.coe_toHomeomorph, euclid3ToProdCLE_symm_apply,
    euclid3Mk_ofLp_two] using hcomp.integral_prod_left

/-- 2D Fourier intertwining identity for the continuous hybrid transform:
$(\mathcal{F}_{2\mathrm{D}} F(\cdot; k))(\xi') = (\mathcal{F}_{3\mathrm{D}} f)(\xi', k / (2\pi))$.
-/
theorem fourier_hybridWigner_eq (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (k : ℝ)
    (ξ' : EuclideanSpace ℝ (Fin 2)) :
    𝓕 (hybridWigner f k) ξ' = 𝓕 (schwartzOfReal f) (euclid3Mk ξ' (k / (2 * Real.pi))) := by
  let w : EuclideanSpace ℝ (Fin 3) := euclid3Mk ξ' (k / (2 * Real.pi))
  let H : EuclideanSpace ℝ (Fin 3) → ℂ := fun v ↦ (𝐞 (-⟪v, w⟫_ℝ) : ℂ) • schwartzOfReal f v
  have hH_cont : Continuous fun v : EuclideanSpace ℝ (Fin 3) ↦ (𝐞 (-⟪v, w⟫_ℝ) : ℂ) :=
    continuous_subtype_val.comp (Real.continuous_fourierChar.comp
      (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg)
  have hH_int : Integrable H volume := by
    rw [show H = fun v ↦ schwartzOfReal f v * (𝐞 (-⟪v, w⟫_ℝ) : ℂ) from
      funext fun v ↦ by simp [H, smul_eq_mul, mul_comm]]
    exact (schwartzOfReal f).integrable.mul_bdd hH_cont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun v ↦ by rw [Circle.norm_coe])
  let e := euclid3ToProdCLE.symm.toHomeomorph.toMeasurableEquiv
  have hmp : MeasurePreserving e (volume.prod volume) volume :=
    measurePreserving_euclid3ToProdCLE_symm
  have hH_comp : Integrable (fun p : EuclideanSpace ℝ (Fin 2) × ℝ ↦ H (e p))
      (volume.prod volume) :=
    (hmp.integrable_comp_emb e.measurableEmbedding).mpr hH_int
  have hsplit : ∀ (xy : EuclideanSpace ℝ (Fin 2)) (x₃ : ℝ), H (euclid3Mk xy x₃) =
      (𝐞 (-⟪xy, ξ'⟫_ℝ) : ℂ) * ((f (euclid3Mk xy x₃) : ℂ) *
        Complex.exp (-Complex.I * (k : ℂ) * (x₃ : ℂ))) := fun xy x₃ ↦ by
    simp only [H, smul_eq_mul, schwartzOfReal_apply, Real.fourierChar_apply, w, inner_euclid3Mk]
    have hexp :
        Complex.exp (↑(2 * Real.pi * -(⟪xy, ξ'⟫_ℝ + x₃ * (k / (2 * Real.pi)))) * Complex.I) =
          Complex.exp (↑(2 * Real.pi * -⟪xy, ξ'⟫_ℝ) * Complex.I) *
            Complex.exp (-Complex.I * (k : ℂ) * (x₃ : ℂ)) := by
      rw [← Complex.exp_add]
      congr 1
      rw [show 2 * Real.pi * -(⟪xy, ξ'⟫_ℝ + x₃ * (k / (2 * Real.pi))) =
          2 * Real.pi * -⟪xy, ξ'⟫_ℝ - k * x₃ by field_simp [Real.two_pi_pos.ne']; ring]
      push_cast; ring
    rw [hexp]; ring
  calc
    𝓕 (hybridWigner f k) ξ'
      = ∫ xy : EuclideanSpace ℝ (Fin 2), (𝐞 (-⟪xy, ξ'⟫_ℝ) : ℂ) * hybridWigner f k xy := by
          simp_rw [Real.fourier_eq, Circle.smul_def, smul_eq_mul]
    _ = ∫ xy : EuclideanSpace ℝ (Fin 2), ∫ x₃ : ℝ, (𝐞 (-⟪xy, ξ'⟫_ℝ) : ℂ) *
          ((f (euclid3Mk xy x₃) : ℂ) * Complex.exp (-Complex.I * (k : ℂ) * (x₃ : ℂ))) := by
          congr 1 with xy; rw [hybridWigner_apply, ← integral_const_mul]
    _ = ∫ xy : EuclideanSpace ℝ (Fin 2), ∫ x₃ : ℝ, H (e (xy, x₃)) := by
          congr 1 with xy; congr 1 with x₃; exact (hsplit xy x₃).symm
    _ = ∫ p : EuclideanSpace ℝ (Fin 2) × ℝ, H (e p) := (integral_prod _ hH_comp).symm
    _ = ∫ v : EuclideanSpace ℝ (Fin 3), H v := hmp.integral_comp' H
    _ = 𝓕 (schwartzOfReal f) w := by rw [SchwartzMap.fourier_coe, Real.fourier_eq]; rfl

/-- The continuous hybrid transform $F(\cdot; k)$ packaged in
$\mathcal{S}(\mathbb{R}^2; \mathbb{C})$ for $f \in \mathcal{S}(\mathbb{R}^3; \mathbb{R})$. -/
noncomputable def hybridWignerSchwartz (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (k : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
  𝓕⁻ (sliceAtSchwartz (𝓕 (schwartzOfReal f)) (k / (2 * Real.pi)))

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».hybridWignerSchwartz`. -/
lemma hybridWignerSchwartz_def (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (k : ℝ) :
    hybridWignerSchwartz f k =
      𝓕⁻ (sliceAtSchwartz (𝓕 (schwartzOfReal f)) (k / (2 * Real.pi))) := by rfl

/-- Pointwise identification of `hybridWignerSchwartz f k` with `hybridWigner f k`. -/
@[simp]
theorem hybridWignerSchwartz_apply (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (k : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    hybridWignerSchwartz f k xy = hybridWigner f k xy := by
  have hF_eq : 𝓕 (hybridWigner f k) =
      (sliceAtSchwartz (𝓕 (schwartzOfReal f)) (k / (2 * Real.pi)) :
        EuclideanSpace ℝ (Fin 2) → ℂ) := by
    ext ξ'
    rw [fourier_hybridWigner_eq f k ξ', sliceAtSchwartz_apply, SchwartzMap.fourier_coe]
  have hF_int : Integrable (𝓕 (hybridWigner f k)) volume := by
    rw [hF_eq]; exact (sliceAtSchwartz (𝓕 (schwartzOfReal f)) (k / (2 * Real.pi))).integrable
  calc
    hybridWignerSchwartz f k xy
      = (𝓕⁻ (sliceAtSchwartz (𝓕 (schwartzOfReal f)) (k / (2 * Real.pi)) :
          EuclideanSpace ℝ (Fin 2) → ℂ)) xy := by
          rw [hybridWignerSchwartz_def, SchwartzMap.fourierInv_coe]
    _ = (𝓕⁻ (𝓕 (hybridWigner f k))) xy := by rw [← hF_eq]
    _ = hybridWigner f k xy :=
          congrFun ((continuous_hybridWigner f k).fourierInv_fourier_eq
            (integrable_hybridWigner f k) hF_int) xy

/-- Function-level coercion identity for `hybridWignerSchwartz`. -/
theorem coe_hybridWignerSchwartz (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (k : ℝ) :
    (hybridWignerSchwartz f k : EuclideanSpace ℝ (Fin 2) → ℂ) = hybridWigner f k :=
  funext (hybridWignerSchwartz_apply f k)

/-- The discrete-slice hybrid transform $\widetilde{F}(\cdot; k)$ packaged in
$\mathcal{S}(\mathbb{R}^2; \mathbb{C})$ for $f \in \mathcal{S}(\mathbb{R}^3; \mathbb{R})$. -/
noncomputable def discreteHybridWignerSchwartz {N : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (zs : Fin N → ℝ) (k : ℝ) :
    𝓢(EuclideanSpace ℝ (Fin 2), ℂ) :=
  ∑ n : Fin N, Complex.exp (-Complex.I * (k : ℂ) * (zs n : ℂ)) •
    sliceAtSchwartz (schwartzOfReal f) (zs n)

/-- Definitional unfolding of `Papers.«arxiv-2506.18911».discreteHybridWignerSchwartz`. -/
lemma discreteHybridWignerSchwartz_def {N : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (zs : Fin N → ℝ) (k : ℝ) :
    discreteHybridWignerSchwartz f zs k =
      ∑ n : Fin N, Complex.exp (-Complex.I * (k : ℂ) * (zs n : ℂ)) •
        sliceAtSchwartz (schwartzOfReal f) (zs n) := by rfl

private lemma schwartz_sum_apply {ι E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F] (s : Finset ι) (g : ι → 𝓢(E, F)) (x : E) :
    (∑ i ∈ s, g i) x = ∑ i ∈ s, g i x := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, add_apply, ih]

/-- Pointwise identification of `discreteHybridWignerSchwartz f zs k` with
`discreteHybridWigner f zs k`. -/
@[simp]
theorem discreteHybridWignerSchwartz_apply {N : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (zs : Fin N → ℝ) (k : ℝ)
    (xy : EuclideanSpace ℝ (Fin 2)) :
    discreteHybridWignerSchwartz f zs k xy = discreteHybridWigner f zs k xy := by
  rw [discreteHybridWignerSchwartz_def, schwartz_sum_apply, discreteHybridWigner_apply]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [smul_apply, smul_eq_mul, sliceAtSchwartz_apply, schwartzOfReal_apply, mul_comm]

/-- Function-level coercion identity for `discreteHybridWignerSchwartz`. -/
theorem coe_discreteHybridWignerSchwartz {N : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (zs : Fin N → ℝ) (k : ℝ) :
    (discreteHybridWignerSchwartz f zs k : EuclideanSpace ℝ (Fin 2) → ℂ) =
      discreteHybridWigner f zs k :=
  funext (discreteHybridWignerSchwartz_apply f zs k)

private lemma integrable_radonLine_hybridWigner_prod
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (k τ φ : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦
      (f (euclid3Mk (τ • radonDir φ + p.1 • radonPerp φ) p.2) : ℂ) *
        Complex.exp (-Complex.I * (k : ℂ) * (p.2 : ℂ))) (volume.prod volume) := by
  let M : ℝ := 2 * (SchwartzMap.seminorm ℝ 0 0 f + SchwartzMap.seminorm ℝ 4 0 f)
  have hcont : Continuous fun p : ℝ × ℝ ↦
      (f (euclid3Mk (τ • radonDir φ + p.1 • radonPerp φ) p.2) : ℂ) *
        Complex.exp (-Complex.I * (k : ℂ) * (p.2 : ℂ)) :=
    (Complex.continuous_ofReal.comp (f.continuous.comp (euclid3ToProdCLE.symm.continuous.comp
      ((continuous_const.add (continuous_fst.smul continuous_const)).prodMk
        continuous_snd)))).mul (by fun_prop)
  have hdom : Integrable (fun p : ℝ × ℝ ↦ M * ((1 + p.1 ^ 2)⁻¹ * (1 + p.2 ^ 2)⁻¹))
      (volume.prod volume) :=
    (integrable_inv_one_add_sq.mul_prod integrable_inv_one_add_sq).const_mul M
  refine hdom.mono' hcont.aestronglyMeasurable (Filter.Eventually.of_forall fun p ↦ ?_)
  have hden_pos : 0 < (1 + p.1 ^ 2) * (1 + p.2 ^ 2) := by positivity
  rw [norm_mul, Complex.norm_real, norm_exp_neg_I_mul_mul, mul_one, ← mul_inv,
    ← div_eq_mul_inv, le_div_iff₀ hden_pos, mul_comm]
  let v := euclid3Mk (τ • radonDir φ + p.1 • radonPerp φ) p.2
  have hv_sq : p.1 ^ 2 + p.2 ^ 2 ≤ ‖v‖ ^ 2 := by
    have h2 : ‖τ • radonDir φ + p.1 • radonPerp φ‖ ^ 2 = τ ^ 2 + p.1 ^ 2 := by
      simpa only [radonCoordLinearEquiv_apply] using norm_radonCoordLinearEquiv_sq φ τ p.1
    rw [norm_sq_euclid3Mk (τ • radonDir φ + p.1 • radonPerp φ) p.2, h2]
    linarith [sq_nonneg τ]
  have hpoly : (1 + p.1 ^ 2) * (1 + p.2 ^ 2) ≤ 2 * (1 + ‖v‖ ^ 4) := by
    have hp1 : p.1 ^ 2 ≤ ‖v‖ ^ 2 := le_trans (le_add_of_nonneg_right (sq_nonneg p.2)) hv_sq
    have hp2 : p.2 ^ 2 ≤ ‖v‖ ^ 2 := le_trans (le_add_of_nonneg_left (sq_nonneg p.1)) hv_sq
    exact (mul_le_mul (add_le_add le_rfl hp1) (add_le_add le_rfl hp2)
      (by positivity) (by positivity)).trans (by nlinarith [sq_nonneg (‖v‖ ^ 2 - 1)])
  calc
    (1 + p.1 ^ 2) * (1 + p.2 ^ 2) * ‖f v‖
      ≤ 2 * (1 + ‖v‖ ^ 4) * ‖f v‖ := mul_le_mul_of_nonneg_right hpoly (norm_nonneg _)
    _ = 2 * ((1 + ‖v‖ ^ 4) * ‖f v‖) := by ring
    _ ≤ M := mul_le_mul_of_nonneg_left (norm_schwartz_real_le_one_add_pow f 4 v) zero_le_two

/-- For $f \in \mathcal{S}(\mathbb{R}^3; \mathbb{R})$ and fixed $(k, \tau, \varphi)$, the
transverse Radon slice function
$x_3 \mapsto \mathcal{R}[f(\cdot, x_3)](\tau, \varphi)\,e^{-i k x_3}$ is integrable over
$\mathbb{R}$. -/
theorem integrable_slice_radonTransform2D_hybridWigner
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (k τ φ : ℝ) :
    Integrable
      (fun x₃ : ℝ ↦
        radonTransform2D (fun xy ↦ (f (euclid3Mk xy x₃) : ℂ)) τ φ *
          Complex.exp (-Complex.I * (k : ℂ) * (x₃ : ℂ))) volume := by
  refine ((integrable_radonLine_hybridWigner_prod f k τ φ).integral_prod_right).congr
    (Filter.Eventually.of_forall fun x₃ ↦ ?_)
  dsimp only; rw [integral_mul_const, radonTransform2D_eq_integral]

/-- Commutativity of the 2D planar Radon transform with the continuous hybrid transform
$\mathcal{R}[F(\cdot; k)](\tau, \varphi) =
\int_{\mathbb{R}} \mathcal{R}[f(\cdot, x_3)](\tau, \varphi)\,e^{-i k x_3}\,dx_3$. -/
theorem radonTransform2D_hybridWigner (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (k τ φ : ℝ) :
    radonTransform2D (hybridWigner f k) τ φ =
      ∫ x₃ : ℝ, radonTransform2D (fun xy ↦ (f (euclid3Mk xy x₃) : ℂ)) τ φ *
        Complex.exp (-Complex.I * (k : ℂ) * (x₃ : ℂ)) := by
  rw [radonTransform2D_eq_integral]
  simp_rw [hybridWigner_apply]
  rw [integral_integral_swap (integrable_radonLine_hybridWigner_prod f k τ φ)]
  congr 1 with x₃; rw [integral_mul_const, radonTransform2D_eq_integral]

/-- Linearity of the 2D planar Radon transform on the discrete-slice hybrid transform
$\mathcal{R}[\widetilde{F}(\cdot; k)](\tau, \varphi) =
\sum_{n=0}^{N-1} \mathcal{R}[f(\cdot, z_n)](\tau, \varphi)\,e^{-i k z_n}$. -/
theorem radonTransform2D_discreteHybridWigner {N : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (zs : Fin N → ℝ) (k τ φ : ℝ) :
    radonTransform2D (discreteHybridWigner f zs k) τ φ =
      ∑ n : Fin N, radonTransform2D (fun xy ↦ (f (euclid3Mk xy (zs n)) : ℂ)) τ φ *
        Complex.exp (-Complex.I * (k : ℂ) * (zs n : ℂ)) := by
  rw [radonTransform2D_eq_integral]
  simp_rw [discreteHybridWigner_apply]
  have hint : ∀ n ∈ (Finset.univ : Finset (Fin N)),
      Integrable (fun s : ℝ ↦
        (f (euclid3Mk (τ • radonDir φ + s • radonPerp φ) (zs n)) : ℂ) *
          Complex.exp (-Complex.I * (k : ℂ) * (zs n : ℂ))) volume := fun n _ ↦ by
    let g := sliceAtSchwartz (schwartzOfReal f) (zs n)
    let M : ℝ := SchwartzMap.seminorm ℂ 0 0 g + SchwartzMap.seminorm ℂ 2 0 g
    have hcont : Continuous fun s : ℝ ↦
        g (τ • radonDir φ + s • radonPerp φ) *
          Complex.exp (-Complex.I * (k : ℂ) * (zs n : ℂ)) :=
      (g.continuous.comp (continuous_const.add (continuous_id.smul continuous_const))).mul
        continuous_const
    refine (integrable_inv_one_add_sq.const_mul M).mono' hcont.aestronglyMeasurable
      (Filter.Eventually.of_forall fun s ↦ ?_)
    have hpos : 0 < 1 + s ^ 2 := by positivity
    rw [norm_mul, norm_exp_neg_I_mul_mul, mul_one, ← div_eq_mul_inv, le_div_iff₀ hpos, mul_comm]
    have h2 : 1 + s ^ 2 ≤ 1 + ‖τ • radonDir φ + s • radonPerp φ‖ ^ 2 := by
      have hcoord : ‖τ • radonDir φ + s • radonPerp φ‖ ^ 2 = τ ^ 2 + s ^ 2 := by
        simpa only [radonCoordLinearEquiv_apply] using norm_radonCoordLinearEquiv_sq φ τ s
      rw [hcoord]; linarith [sq_nonneg τ]
    have hg_le : (1 + ‖τ • radonDir φ + s • radonPerp φ‖ ^ 2) *
        ‖g (τ • radonDir φ + s • radonPerp φ)‖ ≤ M := by
      rw [add_mul, one_mul]
      exact add_le_add (SchwartzMap.norm_le_seminorm ℂ g _)
        (SchwartzMap.norm_pow_mul_le_seminorm ℂ g 2 _)
    exact (mul_le_mul_of_nonneg_right h2 (norm_nonneg _)).trans hg_le
  rw [MeasureTheory.integral_finsetSum _ hint]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [integral_mul_const, radonTransform2D_eq_integral]

end SchwartzHybridWigner

section NonRealityWitnesses

private noncomputable def shiftedGaussian3D : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ) :=
  SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM
    ((SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 3)) (b := 1) (by norm_num)).compSubConstCLM ℝ
      (euclid3Mk 0 1))

private lemma shiftedGaussian3D_apply (xy : EuclideanSpace ℝ (Fin 2)) (x₃ : ℝ) :
    shiftedGaussian3D (euclid3Mk xy x₃) = Real.exp (-‖xy‖ ^ 2) * Real.exp (-(x₃ - 1) ^ 2) := by
  have hsub : euclid3Mk xy x₃ - euclid3Mk 0 1 = euclid3Mk xy (x₃ - 1) := by
    ext i; fin_cases i <;> simp
  have hsq : ‖euclid3Mk xy x₃ - euclid3Mk 0 1‖ ^ 2 = ‖xy‖ ^ 2 + (x₃ - 1) ^ 2 := by
    rw [hsub, norm_sq_euclid3Mk]
  simp only [shiftedGaussian3D, SchwartzMap.postcompCLM_apply, SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.gaussian_apply, Complex.reCLM_apply, one_mul, neg_mul]
  rw [← Complex.ofReal_pow, ← Complex.ofReal_neg, ← Complex.ofReal_exp, Complex.ofReal_re, hsq,
    neg_add, Real.exp_add]

private lemma exp_neg_I_im : (Complex.exp (-Complex.I)).im = -Real.sin 1 := by
  rw [show -Complex.I = ((-1 : ℝ) : ℂ) * Complex.I by push_cast; ring,
    Complex.exp_ofReal_mul_I_im, Real.sin_neg]

private lemma radonTransform2D_gauss_zero (F : EuclideanSpace ℝ (Fin 2) → ℂ)
    (hperp : ∀ s : ℝ, F (s • radonPerp 0) = (Real.exp (-s ^ 2) : ℂ) * F 0) :
    radonTransform2D F 0 0 = (Real.sqrt Real.pi : ℂ) * F 0 := by
  rw [radonTransform2D_eq_integral]
  simp_rw [zero_smul, zero_add, hperp, integral_mul_const]
  congr 1
  have h := Complex.ofRealCLM.integral_comp_comm (integrable_exp_neg_mul_sq zero_lt_one)
  have hg := integral_gaussian (1 : ℝ)
  simp only [Complex.ofRealCLM_apply, neg_mul, one_mul] at h
  simp only [neg_mul, one_mul, div_one] at hg
  rw [h, hg]

private lemma hybridWigner_shiftedGaussian3D_zero :
    hybridWigner shiftedGaussian3D 1 0 =
      Complex.exp (-Complex.I) * ((Real.sqrt Real.pi * Real.exp (-(1 / 4 : ℝ)) : ℝ) : ℂ) := by
  rw [hybridWigner_apply]
  have h0 : ∀ x₃ : ℝ, (shiftedGaussian3D (euclid3Mk 0 x₃) : ℂ) *
      Complex.exp (-Complex.I * ((1 : ℝ) : ℂ) * (x₃ : ℂ)) =
      (Real.exp (-(x₃ - 1) ^ 2) : ℂ) * Complex.exp (-Complex.I * (x₃ : ℂ)) := fun x₃ ↦ by
    rw [shiftedGaussian3D_apply, norm_zero, zero_pow two_ne_zero, neg_zero, Real.exp_zero,
      one_mul, Complex.ofReal_one, mul_one]
  simp_rw [h0]
  let g : ℝ → ℂ := fun x₃ ↦ (Real.exp (-(x₃ - 1) ^ 2) : ℂ) * Complex.exp (-Complex.I * (x₃ : ℂ))
  change (∫ x₃ : ℝ, g x₃) = _
  rw [← integral_add_right_eq_self g 1]
  have hshift : ∀ u : ℝ, g (u + 1) = Complex.exp (-Complex.I) *
      (Complex.exp (Complex.I * (-1 : ℂ) * (u : ℂ)) * Complex.exp (-(1 : ℂ) * (u : ℂ) ^ 2)) :=
    fun u ↦ by
      dsimp only [g]
      rw [add_sub_cancel_right, Complex.ofReal_exp, Complex.ofReal_neg, Complex.ofReal_pow,
        ← Complex.exp_add, ← Complex.exp_add, ← Complex.exp_add]
      congr 1; push_cast; ring
  simp_rw [hshift, integral_const_mul,
    fourierIntegral_gaussian (b := (1 : ℂ)) (by norm_num) (-1 : ℂ)]
  congr 1
  rw [div_one, show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow Real.pi_pos.le, ← Real.sqrt_eq_rpow,
    show -(-1 : ℂ) ^ 2 / (4 * 1) = ((-(1 / 4 : ℝ) : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_exp, Complex.ofReal_mul]

/-- Non-reality witness for the continuous hybrid transform $F$ and its planar Radon transform
$\mathcal{R}[F]$: there exist $f \in \mathcal{S}(\mathbb{R}^3; \mathbb{R})$ and $(k, x_\perp, \tau,
\varphi)$ with $\mathrm{Im}\,F(x_\perp; k) \neq 0$ and
$\mathrm{Im}\,\mathcal{R}[F](\tau, \varphi; k) \neq 0$. -/
theorem exists_hybridWigner_nonreal_witness :
    ∃ (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (k : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) (τ φ : ℝ),
      (hybridWigner f k xy).im ≠ 0 ∧ (radonTransform2D (hybridWigner f k) τ φ).im ≠ 0 := by
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have him0_ne : (hybridWigner shiftedGaussian3D 1 0).im ≠ 0 := by
    rw [hybridWigner_shiftedGaussian3D_zero, Complex.mul_im, Complex.ofReal_re,
      Complex.ofReal_im, mul_zero, zero_add, exp_neg_I_im]
    exact mul_ne_zero (neg_ne_zero.mpr hsin.ne')
      (mul_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne' (Real.exp_pos _).ne')
  refine ⟨shiftedGaussian3D, 1, 0, 0, 0, him0_ne, ?_⟩
  have hrad := radonTransform2D_gauss_zero (hybridWigner shiftedGaussian3D 1) fun s ↦ by
    rw [hybridWigner_apply, hybridWigner_apply, ← integral_const_mul]
    congr 1 with x₃
    have hnorm : ‖s • radonPerp 0‖ ^ 2 = s ^ 2 := by
      rw [norm_smul, norm_radonPerp, mul_one, Real.norm_eq_abs, sq_abs]
    rw [shiftedGaussian3D_apply, shiftedGaussian3D_apply, norm_zero, zero_pow two_ne_zero,
      neg_zero, Real.exp_zero, one_mul, hnorm, Complex.ofReal_mul]; ring
  rw [hrad, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne' him0_ne

/-- Non-reality witness for the discrete-slice hybrid transform $\widetilde{F}$ and its planar
Radon transform $\mathcal{R}[\widetilde{F}]$: there exist $N \neq 0$,
$f \in \mathcal{S}(\mathbb{R}^3; \mathbb{R})$, slice positions `zs`, and $(k, x_\perp, \tau,
\varphi)$ with $\mathrm{Im}\,\widetilde{F}(x_\perp; k) \neq 0$ and
$\mathrm{Im}\,\mathcal{R}[\widetilde{F}](\tau, \varphi; k) \neq 0$. -/
theorem exists_discreteHybridWigner_nonreal_witness :
    ∃ (N : ℕ) (_ : NeZero N) (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ)) (zs : Fin N → ℝ)
      (k : ℝ) (xy : EuclideanSpace ℝ (Fin 2)) (τ φ : ℝ),
      (discreteHybridWigner f zs k xy).im ≠ 0 ∧
        (radonTransform2D (discreteHybridWigner f zs k) τ φ).im ≠ 0 := by
  have hsin : 0 < Real.sin 1 :=
    Real.sin_pos_of_pos_of_lt_pi zero_lt_one (by linarith [Real.two_le_pi])
  have hzero : discreteHybridWigner shiftedGaussian3D ![0, 1] 1 0 =
      (Real.exp (-1) : ℂ) + Complex.exp (-Complex.I) := by
    rw [discreteHybridWigner_apply, Fin.sum_univ_two]
    simp only [Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      shiftedGaussian3D_apply, norm_zero, zero_pow two_ne_zero, neg_zero, Real.exp_zero, one_mul,
      zero_sub, sub_self]
    norm_num
  have him0_ne : (discreteHybridWigner shiftedGaussian3D ![0, 1] 1 0).im ≠ 0 := by
    rw [hzero, Complex.add_im, Complex.ofReal_im, zero_add, exp_neg_I_im]
    exact neg_ne_zero.mpr hsin.ne'
  refine ⟨2, inferInstance, shiftedGaussian3D, ![0, 1], 1, 0, 0, 0, him0_ne, ?_⟩
  have hrad := radonTransform2D_gauss_zero (discreteHybridWigner shiftedGaussian3D ![0, 1] 1)
    fun s ↦ by
      rw [discreteHybridWigner_apply, discreteHybridWigner_apply, Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      have hnorm : ‖s • radonPerp 0‖ ^ 2 = s ^ 2 := by
        rw [norm_smul, norm_radonPerp, mul_one, Real.norm_eq_abs, sq_abs]
      rw [shiftedGaussian3D_apply, shiftedGaussian3D_apply, norm_zero, zero_pow two_ne_zero,
        neg_zero, Real.exp_zero, one_mul, hnorm, Complex.ofReal_mul]; ring
  rw [hrad, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero]
  exact mul_ne_zero (Real.sqrt_pos.mpr Real.pi_pos).ne' him0_ne

end NonRealityWitnesses

section TransverseReconstruction

private noncomputable def euclid3LineMap (xy : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    EuclideanSpace ℝ (Fin 3) :=
  euclid3Mk xy t

private lemma hasTemperateGrowth_euclid3LineMap (xy : EuclideanSpace ℝ (Fin 2)) :
    (euclid3LineMap xy).HasTemperateGrowth := by
  have hfun : euclid3LineMap xy = fun t ↦
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (euclid3Mk 0 1)) t + euclid3Mk xy 0 :=
    funext fun t ↦ by ext i; fin_cases i <;> simp [euclid3LineMap]
  rw [hfun]
  exact ((ContinuousLinearMap.id ℝ ℝ).smulRight (euclid3Mk 0 1)).hasTemperateGrowth.add (.const _)

private lemma antilipschitz_euclid3LineMap (xy : EuclideanSpace ℝ (Fin 2)) :
    AntilipschitzWith 1 (euclid3LineMap xy) := by
  refine (Isometry.of_dist_eq fun t₁ t₂ ↦ ?_).antilipschitzWith
  rw [dist_eq_norm, dist_eq_norm]
  have hsub : euclid3LineMap xy t₁ - euclid3LineMap xy t₂ = euclid3Mk 0 (t₁ - t₂) := by
    ext i; fin_cases i <;> simp [euclid3LineMap]
  rw [hsub]
  refine (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [norm_sq_euclid3Mk, norm_zero, zero_pow two_ne_zero, zero_add, Real.norm_eq_abs, sq_abs]

/-- Continuous 1D inverse Fourier reconstruction of the 3D Schwartz outset function
$f(x_1, x_2, x_3)$ from its continuous hybrid transform $F(x_1, x_2; k)$:
$f(x_\perp, x_3) = (2\pi)^{-1} \int_{\mathbb{R}} e^{i k x_3}\,F(x_\perp; k)\,dk$. -/
theorem eq_inverseFourier_hybridWigner (f : 𝓢(EuclideanSpace ℝ (Fin 3), ℝ))
    (xy : EuclideanSpace ℝ (Fin 2)) (x₃ : ℝ) :
    (f (euclid3Mk xy x₃) : ℂ) =
      ((2 * Real.pi : ℂ))⁻¹ *
        ∫ k : ℝ, Complex.exp (Complex.I * (k : ℂ) * (x₃ : ℂ)) * hybridWigner f k xy := by
  let g : 𝓢(ℝ, ℂ) :=
    SchwartzMap.compCLMOfAntilipschitz ℂ (hasTemperateGrowth_euclid3LineMap xy)
      (antilipschitz_euclid3LineMap xy) (schwartzOfReal f)
  have hg_apply : ∀ t : ℝ, (g : ℝ → ℂ) t = (f (euclid3Mk xy t) : ℂ) := fun _ ↦ rfl
  have hFg_eq : ∀ k : ℝ, 𝓕 (g : ℝ → ℂ) (k / (2 * Real.pi)) = hybridWigner f k xy := fun k ↦ by
    rw [Real.fourier_real_eq_integral_exp_smul, hybridWigner_apply]
    congr 1 with t
    rw [hg_apply, smul_eq_mul, mul_comm (f (euclid3Mk xy t) : ℂ)]
    congr 2
    rw [show -2 * Real.pi * t * (k / (2 * Real.pi)) = -(k * t) by
      field_simp [Real.two_pi_pos.ne']]
    push_cast; ring
  have hFg_int : Integrable (𝓕 (g : ℝ → ℂ)) volume := by
    rw [← SchwartzMap.fourier_coe]; exact (𝓕 g).integrable
  have hinv : 𝓕⁻ (𝓕 (g : ℝ → ℂ)) x₃ = (f (euclid3Mk xy x₃) : ℂ) := by
    rw [← hg_apply x₃]
    exact congrFun (g.continuous.fourierInv_fourier_eq g.integrable hFg_int) x₃
  let H : ℝ → ℂ := fun v ↦
    Complex.exp ((↑(2 * Real.pi * ⟪v, x₃⟫_ℝ) * Complex.I)) • 𝓕 (g : ℝ → ℂ) v
  have hscale := Measure.integral_comp_inv_smul_of_nonneg (μ := volume) H Real.two_pi_pos.le
  rw [Module.finrank_self] at hscale
  have hH_eq : (fun k : ℝ ↦ H ((2 * Real.pi)⁻¹ • k)) =
      fun k : ℝ ↦ Complex.exp (Complex.I * (k : ℂ) * (x₃ : ℂ)) * hybridWigner f k xy := by
    ext k; dsimp only [H, smul_eq_mul]
    rw [show ((2 * Real.pi)⁻¹ * k : ℝ) = k / (2 * Real.pi) by ring, hFg_eq k]
    congr 2
    rw [RCLike.inner_apply, conj_trivial, show 2 * Real.pi * (x₃ * (k / (2 * Real.pi))) =
      k * x₃ by field_simp [Real.two_pi_pos.ne']]
    push_cast; ring
  rw [← hH_eq, hscale, ← Real.fourierInv_eq' (𝓕 (g : ℝ → ℂ)) x₃, hinv, pow_one,
    Complex.real_smul]
  have h2pi_c : (2 * (Real.pi : ℂ)) ≠ 0 := by exact_mod_cast Real.two_pi_pos.ne'
  rw [Complex.ofReal_mul, Complex.ofReal_ofNat, ← mul_assoc, inv_mul_cancel₀ h2pi_c, one_mul]

private lemma zmod_finEquiv_eq_natCast {N : ℕ} [NeZero N] (j : Fin N) :
    ZMod.finEquiv N j = (j.val : ZMod N) := by
  rcases N with _ | n
  · exact absurd rfl (NeZero.ne 0)
  · exact (Fin.cast_val_eq_self j).symm

private lemma zmod_finEquiv_val {N : ℕ} [NeZero N] (j : Fin N) :
    (ZMod.finEquiv N j).val = j.val := by
  rw [zmod_finEquiv_eq_natCast, ZMod.val_natCast_of_lt j.isLt]

private lemma stdAddChar_finEquiv_mul {N : ℕ} [NeZero N] (a b : Fin N) :
    ZMod.stdAddChar (ZMod.finEquiv N a * ZMod.finEquiv N b) =
      Complex.exp (2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / (N : ℂ)) := by
  rw [zmod_finEquiv_eq_natCast a, zmod_finEquiv_eq_natCast b, ← Nat.cast_mul,
    ← Int.cast_natCast, ZMod.stdAddChar_coe, Int.cast_natCast]

private lemma stdAddChar_neg_finEquiv_mul {N : ℕ} [NeZero N] (a b : Fin N) :
    ZMod.stdAddChar (-(ZMod.finEquiv N a * ZMod.finEquiv N b)) =
      Complex.exp (-(2 * Real.pi * Complex.I * ((a.val * b.val : ℕ) : ℂ) / (N : ℂ))) := by
  rw [zmod_finEquiv_eq_natCast a, zmod_finEquiv_eq_natCast b, ← Nat.cast_mul,
    ← Int.cast_natCast, ← Int.cast_neg, ZMod.stdAddChar_coe, Int.cast_neg, Int.cast_natCast]
  congr 1; ring

/-- Bridge between the discrete-slice hybrid transform on a uniform grid $z_j = z_0 + \Delta j$
and `ZMod.dft` at frequency $k_m = \frac{2\pi}{N \Delta} m$. -/
theorem discreteHybridWigner_uniform_eq_dft {N : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (z₀ : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0)
    (xy : EuclideanSpace ℝ (Fin 2)) (m : Fin N) :
    discreteHybridWigner f (fun j : Fin N ↦ z₀ + Δ * (j : ℝ))
        ((2 * Real.pi / ((N : ℝ) * Δ)) * (m : ℝ)) xy =
      Complex.exp (-Complex.I * (((2 * Real.pi / ((N : ℝ) * Δ)) * (m : ℝ) : ℝ) : ℂ) *
          (z₀ : ℂ)) *
        ZMod.dft (fun j : ZMod N ↦ (f (euclid3Mk xy (z₀ + Δ * (j.val : ℝ))) : ℂ))
          (ZMod.finEquiv N m) := by
  let kGrid : Fin N → ℝ := fun r ↦ (2 * Real.pi / ((N : ℝ) * Δ)) * (r : ℝ)
  rw [discreteHybridWigner_apply, ZMod.dft_apply, Finset.mul_sum]
  refine Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun j ↦ ?_
  change _ = _ * (ZMod.stdAddChar (-(ZMod.finEquiv N j * ZMod.finEquiv N m)) •
    (f (euclid3Mk xy (z₀ + Δ * ((ZMod.finEquiv N j).val : ℝ))) : ℂ))
  rw [zmod_finEquiv_val, smul_eq_mul]
  have hphase :
      Complex.exp (-Complex.I * (kGrid m : ℂ) * ((z₀ + Δ * (j : ℝ) : ℝ) : ℂ)) =
        Complex.exp (-Complex.I * (kGrid m : ℂ) * (z₀ : ℂ)) *
          ZMod.stdAddChar (-(ZMod.finEquiv N j * ZMod.finEquiv N m)) := by
    rw [stdAddChar_neg_finEquiv_mul, ← Complex.exp_add]; congr 1
    have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have hΔc : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ
    dsimp only [kGrid]; push_cast; field_simp [hN, hΔc]; ring
  rw [hphase]; ring

/-- Finite $N$-mode DFT reconstruction of $f(x_\perp, z_n)$ on a uniform transverse slice grid
$z_j = z_0 + \Delta j$ ($\Delta \neq 0$) from $\widetilde{F}$ sampled at
$k_m = \frac{2\pi}{N \Delta} m$. -/
theorem eq_sum_discreteHybridWigner_uniform {N : ℕ} [NeZero N]
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (z₀ : ℝ) {Δ : ℝ} (hΔ : Δ ≠ 0)
    (xy : EuclideanSpace ℝ (Fin 2)) (n : Fin N) :
    (f (euclid3Mk xy (z₀ + Δ * (n : ℝ))) : ℂ) =
      ((N : ℂ))⁻¹ * ∑ m : Fin N,
        Complex.exp (Complex.I * (((2 * Real.pi / ((N : ℝ) * Δ)) * (m : ℝ) : ℝ) : ℂ) *
            ((z₀ + Δ * (n : ℝ) : ℝ) : ℂ)) *
          discreteHybridWigner f (fun j : Fin N ↦ z₀ + Δ * (j : ℝ))
            ((2 * Real.pi / ((N : ℝ) * Δ)) * (m : ℝ)) xy := by
  let Φ : ZMod N → ℂ := fun j ↦ (f (euclid3Mk xy (z₀ + Δ * (j.val : ℝ))) : ℂ)
  have hstep : ∀ m : Fin N,
      Complex.exp (Complex.I * (((2 * Real.pi / ((N : ℝ) * Δ)) * (m : ℝ) : ℝ) : ℂ) *
          ((z₀ + Δ * (n : ℝ) : ℝ) : ℂ)) *
        discreteHybridWigner f (fun j : Fin N ↦ z₀ + Δ * (j : ℝ))
          ((2 * Real.pi / ((N : ℝ) * Δ)) * (m : ℝ)) xy =
      ZMod.stdAddChar (ZMod.finEquiv N m * ZMod.finEquiv N n) •
        ZMod.dft Φ (ZMod.finEquiv N m) := fun m ↦ by
    rw [discreteHybridWigner_uniform_eq_dft f z₀ hΔ xy m, smul_eq_mul, stdAddChar_finEquiv_mul,
      ← mul_assoc, ← Complex.exp_add]
    congr 1; congr 1
    have hN : (N : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne N
    have hΔc : (Δ : ℂ) ≠ 0 := by exact_mod_cast hΔ
    push_cast; field_simp [hN, hΔc]; ring
  simp_rw [hstep]
  have hsum :
      (∑ m : Fin N, ZMod.stdAddChar (ZMod.finEquiv N m * ZMod.finEquiv N n) •
          ZMod.dft Φ (ZMod.finEquiv N m)) =
        ∑ m' : ZMod N, ZMod.stdAddChar (m' * ZMod.finEquiv N n) • ZMod.dft Φ m' :=
    Fintype.sum_equiv (ZMod.finEquiv N).toEquiv _ _ fun _ ↦ rfl
  rw [hsum, ← smul_eq_mul (N : ℂ)⁻¹ _, ← ZMod.invDFT_apply (ZMod.dft Φ) (ZMod.finEquiv N n),
    LinearEquiv.symm_apply_apply]
  dsimp only [Φ]; rw [zmod_finEquiv_val]

private lemma norm_intervalIntegral_exp_I_mul_le {a b ω : ℝ} (hω : ω ≠ 0) :
    ‖∫ k in a..b, Complex.exp (Complex.I * (ω : ℂ) * (k : ℂ))‖ ≤ 2 / |ω| := by
  have hc : Complex.I * (ω : ℂ) ≠ 0 :=
    mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hω)
  change ‖∫ k in a..b, Complex.exp ((Complex.I * (ω : ℂ)) * (k : ℂ))‖ ≤ 2 / |ω|
  rw [integral_exp_mul_complex hc, norm_div]
  have hnorm1 : ∀ t : ℝ, ‖Complex.exp (Complex.I * (ω : ℂ) * (t : ℂ))‖ = 1 := fun t ↦ by
    rw [show Complex.I * (ω : ℂ) * (t : ℂ) = ((ω * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I]
  have hnum : ‖Complex.exp (Complex.I * (ω : ℂ) * (b : ℂ)) -
      Complex.exp (Complex.I * (ω : ℂ) * (a : ℂ))‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [hnorm1 b, hnorm1 a]; norm_num)
  rw [show ‖Complex.I * (ω : ℂ)‖ = |ω| by
    rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]]
  exact div_le_div_of_nonneg_right hnum (abs_nonneg ω)

private lemma discreteHybridWigner_intervalIntegral_eq {N : ℕ}
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) (zs : Fin N → ℝ) (n : Fin N)
    (xy : EuclideanSpace ℝ (Fin 2)) (a b : ℝ) :
    (∫ k in a..b,
        Complex.exp (Complex.I * (k : ℂ) * (zs n : ℂ)) * discreteHybridWigner f zs k xy) =
      ∑ m : Fin N, (f (euclid3Mk xy (zs m)) : ℂ) *
        ∫ k in a..b, Complex.exp (Complex.I * ((zs n - zs m : ℝ) : ℂ) * (k : ℂ)) := by
  have hexp : ∀ k : ℝ,
      Complex.exp (Complex.I * (k : ℂ) * (zs n : ℂ)) * discreteHybridWigner f zs k xy =
        ∑ m : Fin N, (f (euclid3Mk xy (zs m)) : ℂ) *
          Complex.exp (Complex.I * ((zs n - zs m : ℝ) : ℂ) * (k : ℂ)) := fun k ↦ by
    rw [discreteHybridWigner_apply, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    have hmul : Complex.exp (Complex.I * (k : ℂ) * (zs n : ℂ)) *
        Complex.exp (-Complex.I * (k : ℂ) * (zs m : ℂ)) =
        Complex.exp (Complex.I * ((zs n - zs m : ℝ) : ℂ) * (k : ℂ)) := by
      rw [← Complex.exp_add]; congr 1; push_cast; ring
    rw [← hmul]; ring
  simp_rw [hexp]
  rw [intervalIntegral.integral_finsetSum fun m _ ↦ Continuous.intervalIntegrable (by fun_prop) _ _]
  exact Finset.sum_congr rfl fun m _ ↦ intervalIntegral.integral_const_mul _ _

private lemma tendsto_bohrMean_gen {N : ℕ}
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) {zs : Fin N → ℝ} (hzs : Function.Injective zs)
    (n : Fin N) (xy : EuclideanSpace ℝ (Fin 2)) (a b c : ℝ → ℝ)
    (hc_pos : ∀ᶠ K in atTop, 0 < c K)
    (hc_eq : ∀ᶠ K in atTop, ((b K - a K : ℝ) : ℂ) = (c K : ℂ))
    (hc_inv : Tendsto (fun K : ℝ ↦ (c K)⁻¹) atTop (𝓝 0)) :
    Tendsto (fun K : ℝ ↦ (c K : ℂ)⁻¹ * ∫ k in (a K)..(b K),
        Complex.exp (Complex.I * (k : ℂ) * (zs n : ℂ)) * discreteHybridWigner f zs k xy)
      atTop (𝓝 (f (euclid3Mk xy (zs n)) : ℂ)) := by
  have hrewrite :
      (fun K : ℝ ↦ (c K : ℂ)⁻¹ * ∫ k in (a K)..(b K),
          Complex.exp (Complex.I * (k : ℂ) * (zs n : ℂ)) * discreteHybridWigner f zs k xy) =
        fun K : ℝ ↦ ∑ m : Fin N, (c K : ℂ)⁻¹ * ((f (euclid3Mk xy (zs m)) : ℂ) *
          ∫ k in (a K)..(b K), Complex.exp (Complex.I * ((zs n - zs m : ℝ) : ℂ) * (k : ℂ))) :=
    funext fun K ↦ by rw [discreteHybridWigner_intervalIntegral_eq, Finset.mul_sum]
  rw [hrewrite, show (f (euclid3Mk xy (zs n)) : ℂ) =
      ∑ m : Fin N, if m = n then (f (euclid3Mk xy (zs n)) : ℂ) else 0 by simp]
  refine tendsto_finsetSum Finset.univ fun m _ ↦ ?_
  by_cases hmn : m = n
  · subst hmn
    simp only [↓reduceIte, sub_self, Complex.ofReal_zero, mul_zero, zero_mul, Complex.exp_zero,
      intervalIntegral.integral_const, Complex.real_smul, mul_one]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hc_pos, hc_eq] with K hKc hKe
    rw [hKe, mul_comm (f (euclid3Mk xy (zs m)) : ℂ) (c K : ℂ), ← mul_assoc,
      inv_mul_cancel₀ (by exact_mod_cast hKc.ne'), one_mul]
  · simp only [hmn, ↓reduceIte]
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hω : zs n - zs m ≠ 0 := sub_ne_zero.mpr (hzs.ne (Ne.symm hmn))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
      (by simpa using hc_inv.mul_const (‖f (euclid3Mk xy (zs m))‖ * (2 / |zs n - zs m|)))
      (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_
    filter_upwards [hc_pos] with K hKc
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hKc.le,
      Complex.norm_real]
    exact mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left (norm_intervalIntegral_exp_I_mul_le hω) (norm_nonneg _))
      (inv_nonneg.mpr hKc.le)

/-- Universal symmetric Bohr ergodic mean reconstruction of $f(x_\perp, z_n)$ from
$\widetilde{F}(x_\perp; k)$ for arbitrary injective slice positions `zs : Fin N → ℝ`. -/
theorem tendsto_bohrMean_discreteHybridWigner {N : ℕ}
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) {zs : Fin N → ℝ} (hzs : Function.Injective zs)
    (n : Fin N) (xy : EuclideanSpace ℝ (Fin 2)) :
    Tendsto
      (fun K : ℝ ↦ (2 * K : ℂ)⁻¹ * ∫ k in (-K)..K,
        Complex.exp (Complex.I * (k : ℂ) * (zs n : ℂ)) * discreteHybridWigner f zs k xy)
      atTop (𝓝 (f (euclid3Mk xy (zs n)) : ℂ)) := by
  simpa only [Complex.ofReal_mul, Complex.ofReal_ofNat] using
    tendsto_bohrMean_gen f hzs n xy (fun K ↦ -K) (fun K ↦ K) (fun K ↦ 2 * K)
      ((eventually_gt_atTop (0 : ℝ)).mono fun _ hK ↦ mul_pos two_pos hK)
      (Eventually.of_forall fun K ↦ by push_cast; ring)
      (by simpa [mul_inv, mul_comm, mul_zero] using tendsto_inv_atTop_zero.const_mul (2 : ℝ)⁻¹)

/-- Universal one-sided Bohr ergodic mean reconstruction of $f(x_\perp, z_n)$ from
$\widetilde{F}(x_\perp; k)$ on $[0, K]$ for arbitrary injective slice positions
`zs : Fin N → ℝ`. -/
theorem tendsto_oneSidedBohrMean_discreteHybridWigner {N : ℕ}
    (f : EuclideanSpace ℝ (Fin 3) → ℝ) {zs : Fin N → ℝ} (hzs : Function.Injective zs)
    (n : Fin N) (xy : EuclideanSpace ℝ (Fin 2)) :
    Tendsto
      (fun K : ℝ ↦ (K : ℂ)⁻¹ * ∫ k in (0 : ℝ)..K,
        Complex.exp (Complex.I * (k : ℂ) * (zs n : ℂ)) * discreteHybridWigner f zs k xy)
      atTop (𝓝 (f (euclid3Mk xy (zs n)) : ℂ)) :=
  tendsto_bohrMean_gen f hzs n xy (fun _ ↦ 0) (fun K ↦ K) (fun K ↦ K)
    (eventually_gt_atTop (0 : ℝ)) (Eventually.of_forall fun _ ↦ by simp) tendsto_inv_atTop_zero

end TransverseReconstruction

end Papers.arxiv_2506_18911
