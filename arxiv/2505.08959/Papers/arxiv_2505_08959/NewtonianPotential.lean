module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antonello Tamburrino, Antonio Corbo
   Esposito, Gianpaolo Piscitelli, "Monotonicity of the Laplace transform for tomography in
   dissipative systems", arXiv:2505.08959, https://arxiv.org/abs/2505.08959, DOI:
   https://doi.org/10.1088/1361-6420/ae4823. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Mathlib.Analysis.Normed.Operator.Compact.Basic
public import Mathlib.MeasureTheory.Function.L2Space
public import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Basic
public import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Basic

import Mathlib.Analysis.Distribution.TemperedDistribution
import TauCeti.Analysis.PDE.FundamentalSolution.Euclidean.Distribution
import TauCeti.MeasureTheory.Function.Lp.Operator.Compact
import TauCeti.MeasureTheory.Function.Lp.Operator.Integral.Adjoint

/-!
# Three-Dimensional Bounded-Domain Newtonian Vector Potential Operators

This module formalizes the three-dimensional bounded-domain Newtonian vector potential integral
operators acting between $L^2(\Omega_2; \mathbb{R}^3)$ and $L^2(\Omega_1; \mathbb{R}^3)$ for
bounded open subsets $\Omega_1, \Omega_2 \subseteq \mathbb{R}^3$:
$$(\mathcal{A}_{\Omega_1, \Omega_2} \mathbf{v})(\mathbf{x})
  = \frac{\mu_0}{4\pi} \int_{\Omega_2}
      \frac{\mathbf{v}(\mathbf{y})}{\|\mathbf{y} - \mathbf{x}\|}\,\mathrm{d}\mathbf{y}.$$
Using local integrability of the three-dimensional Newtonian kernel and Schur's test on $L^2$, we
construct `newtonianOp` as a continuous linear operator, establish its pointwise
almost-everywhere integral formula, Hilbert-space adjointness, double-integral pairing formula,
self-adjointness, compactness via truncated continuous-kernel approximation, strict positivity on
$L^2(\Omega; \mathbb{R}^3)$ for $\mu_0 > 0$ via Gaussian-Fourier representation, and strict
positivity of coaxial toroidal mutual coupling on vertically separated balls.

## Main declarations

- `newtonianOpKernel`, `newtonianOpKernel_def`,
  `newtonianOpKernel_apply`, `newtonianSchurBound`:
  operator-valued 3D Newtonian kernel and uniform Schur slice bound on bounded open domains.
- `newtonianOp`, `newtonianOp_def`,
  `coeFn_newtonianOp`, `ae_integrable_newtonianOp_integrand`,
  `newtonianOp_zero_left`, `newtonianOp_smul_left`:
  bounded $L^2$ Newtonian integral operator, almost-everywhere evaluation formula, slice
  integrability, and permeability scaling laws.
- `adjoint_newtonianOp`, `inner_newtonianOp_eq`,
  `integrableOn_newtonianOp_double_integral`,
  `inner_newtonianOp_eq_double_integral`,
  `isSelfAdjoint_newtonianOp`, `isCompactOperator_newtonianOp`:
  Hilbert-space adjoint swap, inner-product symmetry, double-integral pairing formula,
  self-adjointness, and compactness.
- `inner_newtonianOp_self_pos`,
  `inner_newtonianOp_self_nonneg`, `injective_newtonianOp`,
  `ker_newtonianOp_eq_bot`: strict positivity, nonnegativity, and injectivity of
  the self-interaction Newtonian operator.
- `horizReflect`, `horizReflect_def`,
  `inner_newtonianOp_coaxial_toroidal_pos`,
  `exists_coaxial_toroidal_coupling_pos`: horizontal coordinate reflection
  isometry, strict positivity of coaxial disjoint-ball toroidal coupling, and concrete
  cutoff-toroidal benchmark witnesses.

## Source correspondence

- Equations (230), and (243) (`Main_02.tex`):
  `newtonianOp`, `coeFn_newtonianOp`,
  `ae_integrable_newtonianOp_integrand`.
- `\label{rmk:sym}` (`Main_02.tex`):
  `adjoint_newtonianOp`, `inner_newtonianOp_eq`,
  `inner_newtonianOp_eq_double_integral`,
  `isSelfAdjoint_newtonianOp`.
- Compactness and spectral positivity of $\mathcal{A}_{cc}$ (`Main_02.tex`, Section 2.3):
  `isCompactOperator_newtonianOp`,
  `inner_newtonianOp_self_nonneg`, `inner_newtonianOp_self_pos`,
  `injective_newtonianOp`, `ker_newtonianOp_eq_bot`.
- Coaxial source-conductor coupling benchmark (`Main_02.tex`, Sections 2–4):
  `horizReflect`, `inner_newtonianOp_coaxial_toroidal_pos`,
  `exists_coaxial_toroidal_coupling_pos`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ContinuousLinearMap Filter Function InnerProductSpace MeasureTheory Metric Set
open TopologicalSpace
open scoped ENNReal NNReal Pointwise RealInnerProductSpace Topology FourierTransform SchwartzMap

namespace Papers.arxiv_2505_08959

private abbrev Vec3 := EuclideanSpace ℝ (Fin 3)

private lemma volume_restrict_prod (A B : Set Vec3) :
    volume.restrict (A ×ˢ B) = (volume.restrict A).prod (volume.restrict B) :=
  (Measure.prod_restrict A B).symm

/-! ### Section 1: 3D Newtonian Operator Kernel, Schur Bounds, and `newtonianOp` -/

section NewtonianOperator

/-- The operator-valued 3D Newtonian kernel
$(x, y) \mapsto (\mu_0 G_3(x - y)) \mathrm{id}_{\mathbb{R}^3}$ on $\mathbb{R}^3$. -/
def newtonianOpKernel (μ₀ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (μ₀ * TauCeti.newtonianKernel 3 (x - y)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))

/-- Definitional formula for `newtonianOpKernel`. -/
theorem newtonianOpKernel_def (μ₀ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    newtonianOpKernel μ₀ x y = (μ₀ * TauCeti.newtonianKernel 3 (x - y)) •
      ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3)) := by rfl

@[simp, grind =]
theorem newtonianOpKernel_apply (μ₀ : ℝ) (x y v : EuclideanSpace ℝ (Fin 3)) :
    newtonianOpKernel μ₀ x y v = (μ₀ * TauCeti.newtonianKernel 3 (x - y)) • v := by rfl

@[simp]
theorem newtonianOpKernel_zero_left (x y : EuclideanSpace ℝ (Fin 3)) :
    newtonianOpKernel 0 x y = 0 := by simp [newtonianOpKernel_def]

/-- Scalar homogeneity of `newtonianOpKernel` in $\mu_0$. -/
theorem newtonianOpKernel_smul_left (c μ₀ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    newtonianOpKernel (c * μ₀) x y = c • newtonianOpKernel μ₀ x y := by
  rw [newtonianOpKernel_def, newtonianOpKernel_def, mul_assoc, mul_smul]

/-- Symmetry of the 3D Newtonian operator kernel under swapping $x$ and $y$. -/
theorem newtonianOpKernel_comm (μ₀ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    newtonianOpKernel μ₀ x y = newtonianOpKernel μ₀ y x := by
  rw [newtonianOpKernel_def, newtonianOpKernel_def, TauCeti.newtonianKernel_sub_comm]

@[simp]
theorem adjoint_newtonianOpKernel (μ₀ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    (newtonianOpKernel μ₀ x y).adjoint = newtonianOpKernel μ₀ y x := by
  rw [newtonianOpKernel_def, map_smul, ContinuousLinearMap.adjoint_id,
    ← newtonianOpKernel_def, newtonianOpKernel_comm]

private lemma newtonianKernel_three_nonneg (z : Vec3) : 0 ≤ TauCeti.newtonianKernel 3 z := by
  rw [TauCeti.newtonianKernel_three]; positivity

private lemma enorm_smul_id_vec3 (c : ℝ) : ‖c • ContinuousLinearMap.id ℝ Vec3‖ₑ = ‖c‖ₑ := by
  rw [eNorm_smul, ← ofReal_norm (ContinuousLinearMap.id ℝ Vec3), ContinuousLinearMap.norm_id,
    ENNReal.ofReal_one, mul_one]

@[simp]
theorem enorm_newtonianOpKernel (μ₀ : ℝ) (x y : EuclideanSpace ℝ (Fin 3)) :
    ‖newtonianOpKernel μ₀ x y‖ₑ = ‖μ₀ * TauCeti.newtonianKernel 3 (x - y)‖ₑ := by
  rw [newtonianOpKernel_def, enorm_smul_id_vec3]

/-- Uniform Schur slice bound $|\mu_0| \int_{\Omega_1 - \Omega_2} G_3(z)\,\mathrm{d}z$ for the
3D Newtonian operator kernel between open domains $\Omega_1, \Omega_2 \subseteq \mathbb{R}^3$. -/
def newtonianSchurBound (μ₀ : ℝ) (Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3))) : ℝ≥0 :=
  (|μ₀| * ∫ z in (Ω₁ : Set Vec3) - (Ω₂ : Set Vec3), TauCeti.newtonianKernel 3 z).toNNReal

/-- Definitional formula for `newtonianSchurBound`. -/
theorem newtonianSchurBound_def (μ₀ : ℝ) (Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3))) :
    newtonianSchurBound μ₀ Ω₁ Ω₂ = (|μ₀| * ∫ z in (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))) -
      (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))), TauCeti.newtonianKernel 3 z).toNNReal := by rfl

/-- Product-measure almost-everywhere strong measurability of `newtonianOpKernel`. -/
theorem aestronglyMeasurable_newtonianOpKernel (μ₀ : ℝ)
    (Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3))) :
    AEStronglyMeasurable (uncurry (newtonianOpKernel μ₀))
      ((volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 3)))).prod
        (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))))) := by
  have hk_sub : AEStronglyMeasurable (fun p : Vec3 × Vec3 ↦
      TauCeti.newtonianKernel 3 (p.1 - p.2)) (volume.prod volume) :=
    (TauCeti.locallyIntegrable_newtonianKernel 3).aestronglyMeasurable.comp_quasiMeasurePreserving
      (quasiMeasurePreserving_sub volume volume)
  have hcont : Continuous fun r : ℝ ↦ (μ₀ * r) • ContinuousLinearMap.id ℝ Vec3 :=
    (continuous_const.mul continuous_id).smul continuous_const
  rw [Measure.prod_restrict]
  exact (hcont.comp_aestronglyMeasurable hk_sub).mono_measure Measure.restrict_le_self

/-- Uniform Schur row bound for `newtonianOpKernel` on bounded open domains in $\mathbb{R}^3$. -/
theorem ae_lintegral_enorm_newtonianOpKernel_row_le (μ₀ : ℝ)
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ₁ : Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))))
    (hΩ₂ : Bornology.IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∀ᵐ x ∂volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))),
      ∫⁻ y, ‖newtonianOpKernel μ₀ x y‖ₑ
        ∂volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))) ≤
          newtonianSchurBound μ₀ Ω₁ Ω₂ := by
  obtain ⟨R, hR⟩ := (hΩ₁.sub hΩ₂).subset_closedBall (0 : Vec3)
  have hk_int : IntegrableOn (TauCeti.newtonianKernel 3) ((Ω₁ : Set Vec3) - (Ω₂ : Set Vec3))
      volume := ((TauCeti.locallyIntegrable_newtonianKernel 3).integrableOn_isCompact
    (isCompact_closedBall 0 R)).mono_set hR
  filter_upwards [ae_restrict_mem Ω₁.isOpen.measurableSet] with x hx
  have himg : (fun y ↦ x - y) '' (Ω₂ : Set Vec3) ⊆ (Ω₁ : Set Vec3) - (Ω₂ : Set Vec3) := by
    rintro _ ⟨y, hy, rfl⟩; exact sub_mem_sub hx hy
  have hmp := (Measure.measurePreserving_sub_left volume x).restrict_image_emb
    (measurableEmbedding_subLeft x) (Ω₂ : Set Vec3)
  have hslice_int : IntegrableOn (fun y ↦ μ₀ * TauCeti.newtonianKernel 3 (x - y))
      (Ω₂ : Set Vec3) volume :=
    ((hmp.integrable_comp_emb (measurableEmbedding_subLeft x)).mpr
      (hk_int.mono_set himg)).const_mul μ₀
  simp_rw [enorm_newtonianOpKernel]
  rw [← ofReal_integral_norm_eq_lintegral_eNorm hslice_int, ← ENNReal.ofReal_coe_nnreal]
  refine ENNReal.ofReal_le_ofReal (le_trans ?_ (Real.le_coe_toNNReal _))
  calc
    ∫ y in (Ω₂ : Set Vec3), ‖μ₀ * TauCeti.newtonianKernel 3 (x - y)‖
      = |μ₀| * ∫ z in (fun y ↦ x - y) '' (Ω₂ : Set Vec3), ‖TauCeti.newtonianKernel 3 z‖ := by
        simp_rw [norm_mul, Real.norm_eq_abs μ₀, integral_const_mul]
        rw [hmp.integral_comp (measurableEmbedding_subLeft x)
          (fun z ↦ ‖TauCeti.newtonianKernel 3 z‖)]
    _ ≤ |μ₀| * ∫ z in (Ω₁ : Set Vec3) - (Ω₂ : Set Vec3), ‖TauCeti.newtonianKernel 3 z‖ :=
        mul_le_mul_of_nonneg_left (setIntegral_mono_set hk_int.norm
          (Eventually.of_forall fun _ ↦ norm_nonneg _) (Eventually.of_forall himg)) (abs_nonneg μ₀)
    _ = |μ₀| * ∫ z in (Ω₁ : Set Vec3) - (Ω₂ : Set Vec3), TauCeti.newtonianKernel 3 z := by
        congr 1; exact integral_congr_ae (Eventually.of_forall fun z ↦
          Real.norm_of_nonneg (newtonianKernel_three_nonneg z))

/-- Uniform Schur column bound for `newtonianOpKernel` on bounded open domains in $\mathbb{R}^3$. -/
theorem ae_lintegral_enorm_newtonianOpKernel_col_le (μ₀ : ℝ)
    {Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3))}
    (hΩ₁ : Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))))
    (hΩ₂ : Bornology.IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 3)))) :
    ∀ᵐ y ∂volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))),
      ∫⁻ x, ‖newtonianOpKernel μ₀ x y‖ₑ
        ∂volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))) ≤
          newtonianSchurBound μ₀ Ω₂ Ω₁ := by
  filter_upwards [ae_lintegral_enorm_newtonianOpKernel_row_le μ₀ hΩ₂ hΩ₁] with y hy
  simpa only [newtonianOpKernel_comm μ₀ _ y] using hy

/-- The bounded-domain 3D Newtonian vector potential integral operator
$\mathcal{A}_{\Omega_1, \Omega_2} \colon L^2(\Omega_2; \mathbb{R}^3) \to
L^2(\Omega_1; \mathbb{R}^3)$ with permeability $\mu_0 \in \mathbb{R}$, sending $\mathbf{v}$ almost
everywhere on $\Omega_1$ to $\frac{\mu_0}{4\pi} \int_{\Omega_2} \|\mathbf{y} - \mathbf{x}\|^{-1}
\mathbf{v}(\mathbf{y})\,\mathrm{d}\mathbf{y}$. -/
def newtonianOp (μ₀ : ℝ) (Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩ₁ : Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))))
    (hΩ₂ : Bornology.IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 3)))) :
    Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 3)))) →L[ℝ]
    Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 3)))) :=
  TauCeti.integralOperatorLp (newtonianOpKernel μ₀) 2
    (aestronglyMeasurable_newtonianOpKernel μ₀ Ω₁ Ω₂)
    (ae_lintegral_enorm_newtonianOpKernel_row_le μ₀ hΩ₁ hΩ₂)
    (ae_lintegral_enorm_newtonianOpKernel_col_le μ₀ hΩ₁ hΩ₂)

/-- Definitional formula for `newtonianOp` via `TauCeti.integralOperatorLp`. -/
theorem newtonianOp_def (μ₀ : ℝ) (Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩ₁ : Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))))
    (hΩ₂ : Bornology.IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 3)))) :
    newtonianOp μ₀ Ω₁ Ω₂ hΩ₁ hΩ₂ = TauCeti.integralOperatorLp (newtonianOpKernel μ₀) 2
      (aestronglyMeasurable_newtonianOpKernel μ₀ Ω₁ Ω₂)
      (ae_lintegral_enorm_newtonianOpKernel_row_le μ₀ hΩ₁ hΩ₂)
      (ae_lintegral_enorm_newtonianOpKernel_col_le μ₀ hΩ₁ hΩ₂) := by rfl

private lemma newtonianOpKernel_apply_eq_inv_norm (μ₀ : ℝ) (x y v : Vec3) :
    newtonianOpKernel μ₀ x y v = (μ₀ / (4 * Real.pi)) • (‖y - x‖⁻¹ • v) := by
  rw [newtonianOpKernel_apply, TauCeti.newtonianKernel_three, norm_sub_rev, smul_smul]
  congr 1; rw [mul_inv, div_eq_mul_inv, mul_assoc]

/-- Pointwise almost-everywhere evaluation formula for `newtonianOp`. -/
theorem coeFn_newtonianOp (μ₀ : ℝ) (Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩ₁ : Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))))
    (hΩ₂ : Bornology.IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))))
    (v : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))))) :
    (newtonianOp μ₀ Ω₁ Ω₂ hΩ₁ hΩ₂ v :
      EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)) =ᵐ[
        volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 3)))]
      fun x ↦ (μ₀ / (4 * Real.pi)) •
        ∫ y in (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))), ‖y - x‖⁻¹ • v y := by
  rw [newtonianOp_def]
  filter_upwards [TauCeti.coeFn_integralOperatorLp
    (hK := aestronglyMeasurable_newtonianOpKernel μ₀ Ω₁ Ω₂)
    (hA := ae_lintegral_enorm_newtonianOpKernel_row_le μ₀ hΩ₁ hΩ₂)
    (hB := ae_lintegral_enorm_newtonianOpKernel_col_le μ₀ hΩ₁ hΩ₂) v] with x hx
  rw [hx]; simp_rw [newtonianOpKernel_apply_eq_inv_norm, integral_smul]

/-- For every $v \in L^2(\Omega_2; \mathbb{R}^3)$ and almost every $x \in \Omega_1$, the
Newtonian integrand $y \mapsto \|y - x\|^{-1} v(y)$ is Bochner integrable on $\Omega_2$. -/
theorem ae_integrable_newtonianOp_integrand (Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩ₁ : Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))))
    (hΩ₂ : Bornology.IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))))
    (v : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))))) :
    ∀ᵐ x ∂volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))),
      IntegrableOn (fun y ↦ ‖y - x‖⁻¹ • v y)
        (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))) volume := by
  have h4pi : 4 * Real.pi / (4 * Real.pi) = 1 := div_self (by positivity)
  filter_upwards [TauCeti.ae_integrable_apply_of_memLp
    (aestronglyMeasurable_newtonianOpKernel (4 * Real.pi) Ω₁ Ω₂) (Lp.memLp v) one_le_two
    (ae_lintegral_enorm_newtonianOpKernel_row_le (4 * Real.pi) hΩ₁ hΩ₂)
    (ae_lintegral_enorm_newtonianOpKernel_col_le (4 * Real.pi) hΩ₁ hΩ₂)] with x hx
  refine hx.congr (Eventually.of_forall fun y ↦ ?_)
  dsimp only; rw [newtonianOpKernel_apply_eq_inv_norm, h4pi, one_smul]

@[simp]
theorem newtonianOp_zero_left (Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩ₁ : Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))))
    (hΩ₂ : Bornology.IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 3)))) :
    newtonianOp 0 Ω₁ Ω₂ hΩ₁ hΩ₂ = 0 := by
  refine ContinuousLinearMap.ext fun v ↦ Lp.ext ?_
  filter_upwards [coeFn_newtonianOp 0 Ω₁ Ω₂ hΩ₁ hΩ₂ v,
    Lp.coeFn_zero Vec3 2 (volume.restrict (Ω₁ : Set Vec3))] with x hx h0
  rw [zero_apply, h0, Pi.zero_apply, hx, zero_div, zero_smul]

/-- Permeability scalar homogeneity of `newtonianOp`. -/
theorem newtonianOp_smul_left (c μ₀ : ℝ) (Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩ₁ : Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))))
    (hΩ₂ : Bornology.IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 3)))) :
    newtonianOp (c * μ₀) Ω₁ Ω₂ hΩ₁ hΩ₂ = c • newtonianOp μ₀ Ω₁ Ω₂ hΩ₁ hΩ₂ := by
  refine ContinuousLinearMap.ext fun v ↦ Lp.ext ?_
  filter_upwards [coeFn_newtonianOp (c * μ₀) Ω₁ Ω₂ hΩ₁ hΩ₂ v,
    Lp.coeFn_smul c (newtonianOp μ₀ Ω₁ Ω₂ hΩ₁ hΩ₂ v),
    coeFn_newtonianOp μ₀ Ω₁ Ω₂ hΩ₁ hΩ₂ v] with x hcx hsmul hx
  rw [hcx, smul_apply, hsmul, Pi.smul_apply, hx, mul_div_assoc, mul_smul]

/-- Schur operator norm bound for `newtonianOp`. -/
theorem norm_newtonianOp_le (μ₀ : ℝ) (Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩ₁ : Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))))
    (hΩ₂ : Bornology.IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 3)))) :
    ‖newtonianOp μ₀ Ω₁ Ω₂ hΩ₁ hΩ₂‖ ≤
      max (newtonianSchurBound μ₀ Ω₁ Ω₂ : ℝ) (newtonianSchurBound μ₀ Ω₂ Ω₁ : ℝ) := by
  rw [newtonianOp_def]; exact TauCeti.norm_integralOperatorLp_le_max

end NewtonianOperator

/-! ### Section 2: Adjointness, Symmetry, Double-Integral Pairing, and Compactness -/

section AdjointAndCompactness

private lemma inner_newtonianOpKernel_eq (μ₀ : ℝ) (x y w z : Vec3) :
    ⟪newtonianOpKernel μ₀ x y w, z⟫_ℝ = (μ₀ / (4 * Real.pi * ‖y - x‖)) * ⟪w, z⟫_ℝ := by
  rw [newtonianOpKernel_apply, real_inner_smul_left, TauCeti.newtonianKernel_three,
    norm_sub_rev, div_eq_mul_inv]

/-- Absolute integrability of the Newtonian double-integral pairing kernel on
$\Omega_1 \times \Omega_2$. -/
theorem integrableOn_newtonianOp_double_integral (μ₀ : ℝ)
    (Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩ₁ : Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))))
    (hΩ₂ : Bornology.IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))))
    (v : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 3)))))
    (u : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))))) :
    IntegrableOn (fun p : EuclideanSpace ℝ (Fin 3) × EuclideanSpace ℝ (Fin 3) ↦
        (μ₀ / (4 * Real.pi * ‖p.2 - p.1‖)) * ⟪v p.2, u p.1⟫_ℝ)
      ((Ω₁ : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ (Ω₂ : Set (EuclideanSpace ℝ (Fin 3)))) volume := by
  change Integrable _ (volume.restrict ((Ω₁ : Set Vec3) ×ˢ (Ω₂ : Set Vec3)))
  rw [volume_restrict_prod]
  exact (TauCeti.integrable_inner_apply_kernel
    (aestronglyMeasurable_newtonianOpKernel μ₀ Ω₁ Ω₂)
    (ae_lintegral_enorm_newtonianOpKernel_row_le μ₀ hΩ₁ hΩ₂)
    (ae_lintegral_enorm_newtonianOpKernel_col_le μ₀ hΩ₁ hΩ₂)
    (Lp.memLp v) (Lp.memLp u)).congr
    (Eventually.of_forall fun p ↦ inner_newtonianOpKernel_eq μ₀ p.1 p.2 (v p.2) (u p.1))

/-- Double-integral formula for the $L^2$ pairing of `newtonianOp`. -/
theorem inner_newtonianOp_eq_double_integral (μ₀ : ℝ)
    (Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩ₁ : Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))))
    (hΩ₂ : Bornology.IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))))
    (v : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 3)))))
    (u : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))))) :
    ⟪newtonianOp μ₀ Ω₁ Ω₂ hΩ₁ hΩ₂ v, u⟫_ℝ =
      ∫ p in (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))) ×ˢ (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))),
        (μ₀ / (4 * Real.pi * ‖p.2 - p.1‖)) * ⟪v p.2, u p.1⟫_ℝ := by
  rw [newtonianOp_def, TauCeti.inner_integralOperatorLp, Measure.prod_restrict]
  exact integral_congr_ae (Eventually.of_forall fun p ↦
    inner_newtonianOpKernel_eq μ₀ p.1 p.2 (v p.2) (u p.1))

/-- Mutual $L^2$ inner-product symmetry between $\mathcal{A}_{\Omega_2, \Omega_1}$ and
$\mathcal{A}_{\Omega_1, \Omega_2}$. -/
theorem inner_newtonianOp_eq (μ₀ : ℝ) (Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩ₁ : Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))))
    (hΩ₂ : Bornology.IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))))
    (u : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω₁ : Set (EuclideanSpace ℝ (Fin 3)))))
    (v : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω₂ : Set (EuclideanSpace ℝ (Fin 3))))) :
    ⟪newtonianOp μ₀ Ω₂ Ω₁ hΩ₂ hΩ₁ u, v⟫_ℝ = ⟪u, newtonianOp μ₀ Ω₁ Ω₂ hΩ₁ hΩ₂ v⟫_ℝ := by
  rw [real_inner_comm _ u, inner_newtonianOp_eq_double_integral,
    inner_newtonianOp_eq_double_integral, volume_restrict_prod, volume_restrict_prod,
    ← integral_prod_swap]
  exact integral_congr_ae (Eventually.of_forall fun p ↦ by
    simp only [Prod.fst_swap, Prod.snd_swap, norm_sub_rev, real_inner_comm])

/-- The Hilbert-space adjoint of $\mathcal{A}_{\Omega_1, \Omega_2}$ is
$\mathcal{A}_{\Omega_2, \Omega_1}$. -/
@[simp]
theorem adjoint_newtonianOp (μ₀ : ℝ) (Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩ₁ : Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))))
    (hΩ₂ : Bornology.IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 3)))) :
    (newtonianOp μ₀ Ω₁ Ω₂ hΩ₁ hΩ₂).adjoint = newtonianOp μ₀ Ω₂ Ω₁ hΩ₂ hΩ₁ :=
  ((ContinuousLinearMap.eq_adjoint_iff _ _).mpr fun u v ↦
    inner_newtonianOp_eq μ₀ Ω₁ Ω₂ hΩ₁ hΩ₂ u v).symm

/-- Self-adjointness of $\mathcal{A}_{\Omega, \Omega}$ on $L^2(\Omega; \mathbb{R}^3)$. -/
theorem isSelfAdjoint_newtonianOp (μ₀ : ℝ) (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :
    IsSelfAdjoint (newtonianOp μ₀ Ω Ω hΩ hΩ) := by
  rw [ContinuousLinearMap.isSelfAdjoint_iff', adjoint_newtonianOp]

private def truncatedNewtonianScalar (δ : ℝ) (z : Vec3) : ℝ := (4 * Real.pi * max ‖z‖ δ)⁻¹

private lemma continuous_truncatedNewtonianScalar {δ : ℝ} (hδ : 0 < δ) :
    Continuous (truncatedNewtonianScalar δ) :=
  Continuous.inv₀ (continuous_const.mul (continuous_norm.max continuous_const)) fun z ↦ by
    have : 0 < max ‖z‖ δ := lt_max_of_lt_right hδ; positivity

private lemma truncatedNewtonianScalar_nonneg {δ : ℝ} (hδ : 0 < δ) (z : Vec3) :
    0 ≤ truncatedNewtonianScalar δ z := by
  have : 0 < max ‖z‖ δ := lt_max_of_lt_right hδ; rw [truncatedNewtonianScalar]; positivity

private lemma truncatedNewtonianScalar_le {δ : ℝ} (hδ : 0 < δ) (z : Vec3) :
    truncatedNewtonianScalar δ z ≤ (4 * Real.pi * δ)⁻¹ := by
  have : 0 < max ‖z‖ δ := lt_max_of_lt_right hδ
  rw [truncatedNewtonianScalar, inv_le_inv₀ (by positivity) (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity)

private lemma abs_newtonianKernel_sub_truncated_le {δ : ℝ} (hδ : 0 < δ) {z : Vec3} (hz : z ≠ 0) :
    |TauCeti.newtonianKernel 3 z - truncatedNewtonianScalar δ z| ≤
      (Metric.ball (0 : Vec3) δ).indicator (TauCeti.newtonianKernel 3) z := by
  by_cases hball : z ∈ Metric.ball (0 : Vec3) δ
  · rw [indicator_of_mem hball]
    have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz
    have hmax : 0 < max ‖z‖ δ := lt_max_of_lt_right hδ
    have hsub_nn : 0 ≤ TauCeti.newtonianKernel 3 z - truncatedNewtonianScalar δ z := by
      rw [TauCeti.newtonianKernel_three, truncatedNewtonianScalar, sub_nonneg,
        inv_le_inv₀ (by positivity) (by positivity)]
      exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by positivity)
    rw [abs_of_nonneg hsub_nn]; linarith [truncatedNewtonianScalar_nonneg hδ z]
  · rw [indicator_of_notMem hball]
    have hge : δ ≤ ‖z‖ := not_lt.mp (by simpa [mem_ball_zero_iff] using hball)
    rw [TauCeti.newtonianKernel_three, truncatedNewtonianScalar, max_eq_left hge, sub_self,
      abs_zero]

private lemma tendsto_integral_ball_newtonianKernel_zero :
    Tendsto (fun n : ℕ ↦ ∫ z in Metric.ball (0 : Vec3) ((n : ℝ) + 1)⁻¹,
      TauCeti.newtonianKernel 3 z) atTop (𝓝 0) := by
  simp_rw [← integral_indicator measurableSet_ball]
  have hG_int : Integrable ((Metric.closedBall (0 : Vec3) 1).indicator
      (TauCeti.newtonianKernel 3)) volume :=
    ((TauCeti.locallyIntegrable_newtonianKernel 3).integrableOn_isCompact
      (isCompact_closedBall 0 1)).integrable_indicator measurableSet_closedBall
  have hlim : Tendsto (fun n : ℕ ↦ ∫ z : Vec3,
      (Metric.ball (0 : Vec3) ((n : ℝ) + 1)⁻¹).indicator (TauCeti.newtonianKernel 3) z)
      atTop (𝓝 (∫ _ : Vec3, (0 : ℝ))) := by
    refine tendsto_integral_of_dominated_convergence _
      (fun _ ↦ (TauCeti.locallyIntegrable_newtonianKernel 3).aestronglyMeasurable.indicator
        measurableSet_ball)
      hG_int (fun n ↦ Eventually.of_forall fun z ↦ ?_) (Eventually.of_forall fun z ↦ ?_)
    · have hsub : Metric.ball (0 : Vec3) ((n : ℝ) + 1)⁻¹ ⊆ Metric.closedBall 0 1 :=
        ball_subset_closedBall.trans (closedBall_subset_closedBall
          (inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])))
      by_cases hz : z ∈ Metric.ball (0 : Vec3) ((n : ℝ) + 1)⁻¹
      · rw [indicator_of_mem hz, indicator_of_mem (hsub hz),
          Real.norm_of_nonneg (newtonianKernel_three_nonneg z)]
      · rw [indicator_of_notMem hz, norm_zero]
        exact indicator_nonneg (fun w _ ↦ newtonianKernel_three_nonneg w) z
    · by_cases hz0 : z = 0
      · subst hz0; refine tendsto_const_nhds.congr fun n ↦ ?_
        rw [indicator_of_mem (mem_ball_self (by positivity)), TauCeti.newtonianKernel_zero]
      · have hpos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
        obtain ⟨N, hN⟩ := exists_nat_gt ‖z‖⁻¹
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [Filter.Ici_mem_atTop N] with n hn
        have hinv_le : ((n : ℝ) + 1)⁻¹ ≤ ‖z‖ := (inv_le_comm₀ (by positivity) hpos).mpr
          (by linarith [show (N : ℝ) ≤ n from Nat.cast_le.mpr hn])
        exact (indicator_of_notMem (by rw [mem_ball_zero_iff, not_lt]; exact hinv_le) _).symm
  simpa only [integral_zero] using hlim

private def truncatedNewtonianOpKernel (μ₀ δ : ℝ) (s₁ s₂ : Set Vec3) (x y : Vec3) :
    Vec3 →L[ℝ] Vec3 :=
  s₁.indicator (fun _ ↦ s₂.indicator (fun _ ↦
    (μ₀ * truncatedNewtonianScalar δ (x - y)) • ContinuousLinearMap.id ℝ Vec3) y) x

private lemma ae_lintegral_newtonianSubTruncated_row_le (μ₀ : ℝ) {δ : ℝ} (hδ : 0 < δ)
    (Ω₁ Ω₂ : Opens Vec3) :
    ∀ᵐ x ∂volume.restrict (Ω₁ : Set Vec3),
      ∫⁻ y, ‖newtonianOpKernel μ₀ x y - truncatedNewtonianOpKernel μ₀ δ
        (closure (Ω₁ : Set Vec3)) (closure (Ω₂ : Set Vec3)) x y‖ₑ
        ∂volume.restrict (Ω₂ : Set Vec3) ≤
        ((|μ₀| * ∫ z in Metric.ball (0 : Vec3) δ, TauCeti.newtonianKernel 3 z).toNNReal :
          ℝ≥0∞) := by
  have hball_int : Integrable ((Metric.ball (0 : Vec3) δ).indicator
      (TauCeti.newtonianKernel 3)) volume :=
    ((TauCeti.locallyIntegrable_newtonianKernel 3).integrableOn_isCompact
      (isCompact_closedBall 0 δ) |>.mono_set ball_subset_closedBall).integrable_indicator
      measurableSet_ball
  filter_upwards [ae_restrict_mem Ω₁.isOpen.measurableSet] with x hx
  have hne : ∀ᵐ y ∂volume.restrict (Ω₂ : Set Vec3), y ≠ x :=
    ae_restrict_of_ae (ae_iff.mpr (by simp))
  let dom : Vec3 → ℝ := fun y ↦
    |μ₀| * (Metric.ball (0 : Vec3) δ).indicator (TauCeti.newtonianKernel 3) (x - y)
  have hdom_int : Integrable dom volume := (hball_int.comp_sub_left x).const_mul |μ₀|
  have hdom_nn : ∀ y, 0 ≤ dom y := fun _ ↦
    mul_nonneg (abs_nonneg μ₀) (indicator_nonneg (fun z _ ↦ newtonianKernel_three_nonneg z) _)
  have hle_ae : ∀ᵐ y ∂volume.restrict (Ω₂ : Set Vec3),
      ‖newtonianOpKernel μ₀ x y - truncatedNewtonianOpKernel μ₀ δ
        (closure (Ω₁ : Set Vec3)) (closure (Ω₂ : Set Vec3)) x y‖ₑ ≤ ENNReal.ofReal (dom y) := by
    filter_upwards [ae_restrict_mem Ω₂.isOpen.measurableSet, hne] with y hy hyx
    have hK_eq : newtonianOpKernel μ₀ x y - truncatedNewtonianOpKernel μ₀ δ
        (closure (Ω₁ : Set Vec3)) (closure (Ω₂ : Set Vec3)) x y =
        (μ₀ * (TauCeti.newtonianKernel 3 (x - y) - truncatedNewtonianScalar δ (x - y))) •
          ContinuousLinearMap.id ℝ Vec3 := by
      simp only [newtonianOpKernel_def, truncatedNewtonianOpKernel,
        indicator_of_mem (subset_closure hx), indicator_of_mem (subset_closure hy),
        ← sub_smul, mul_sub]
    rw [hK_eq, enorm_smul_id_vec3, ← ofReal_norm, Real.norm_eq_abs, abs_mul]
    exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
      (abs_newtonianKernel_sub_truncated_le hδ (sub_ne_zero.mpr hyx.symm)) (abs_nonneg μ₀))
  calc
    ∫⁻ y, ‖newtonianOpKernel μ₀ x y - truncatedNewtonianOpKernel μ₀ δ
        (closure (Ω₁ : Set Vec3)) (closure (Ω₂ : Set Vec3)) x y‖ₑ ∂volume.restrict (Ω₂ : Set Vec3)
      ≤ ∫⁻ y, ENNReal.ofReal (dom y) ∂volume.restrict (Ω₂ : Set Vec3) := lintegral_mono_ae hle_ae
    _ ≤ ∫⁻ y, ENNReal.ofReal (dom y) ∂volume := lintegral_mono' Measure.restrict_le_self le_rfl
    _ = ENNReal.ofReal (∫ y, dom y) :=
        (ofReal_integral_eq_lintegral_ofReal hdom_int (Eventually.of_forall hdom_nn)).symm
    _ = ENNReal.ofReal (|μ₀| * ∫ z in Metric.ball (0 : Vec3) δ, TauCeti.newtonianKernel 3 z) := by
        congr 1; dsimp only [dom]
        rw [integral_const_mul, integral_sub_left_eq_self _ volume x,
          integral_indicator measurableSet_ball]
    _ ≤ _ := by
        rw [← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal (Real.le_coe_toNNReal _)

/-- Compactness of the bounded-domain 3D Newtonian integral operator
$\mathcal{A}_{\Omega_1, \Omega_2} \colon L^2(\Omega_2; \mathbb{R}^3) \to
L^2(\Omega_1; \mathbb{R}^3)$ for any bounded open domains $\Omega_1, \Omega_2 \subseteq
\mathbb{R}^3$. -/
theorem isCompactOperator_newtonianOp (μ₀ : ℝ)
    (Ω₁ Ω₂ : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩ₁ : Bornology.IsBounded (Ω₁ : Set (EuclideanSpace ℝ (Fin 3))))
    (hΩ₂ : Bornology.IsBounded (Ω₂ : Set (EuclideanSpace ℝ (Fin 3)))) :
    IsCompactOperator (newtonianOp μ₀ Ω₁ Ω₂ hΩ₁ hΩ₂) := by
  let s₁ : Set Vec3 := closure (Ω₁ : Set Vec3)
  let s₂ : Set Vec3 := closure (Ω₂ : Set Vec3)
  have hs₁ : IsCompact s₁ := hΩ₁.isCompact_closure
  have hs₂ : IsCompact s₂ := hΩ₂.isCompact_closure
  have hs₁_meas : MeasurableSet s₁ := isClosed_closure.measurableSet
  have hs₂_meas : MeasurableSet s₂ := isClosed_closure.measurableSet
  have hμ₁_lt : (volume.restrict (Ω₁ : Set Vec3)) s₁ < ∞ :=
    (Measure.restrict_apply_le _ _).trans_lt hs₁.measure_lt_top
  have hμ₂_lt : (volume.restrict (Ω₂ : Set Vec3)) s₂ < ∞ :=
    (Measure.restrict_apply_le _ _).trans_lt hs₂.measure_lt_top
  refine isClosed_setOfPred_isCompactOperator.closure_subset (Metric.mem_closure_iff.2
    fun ε hε ↦ ?_)
  have htend : Tendsto (fun n : ℕ ↦ |μ₀| *
      ∫ z in Metric.ball (0 : Vec3) ((n : ℝ) + 1)⁻¹, TauCeti.newtonianKernel 3 z)
      atTop (𝓝 0) := by
    simpa only [mul_zero] using tendsto_integral_ball_newtonianKernel_zero.const_mul |μ₀|
  obtain ⟨n, hn⟩ := (htend.eventually (gt_mem_nhds hε)).exists
  let δ : ℝ := ((n : ℝ) + 1)⁻¹
  have hδ : 0 < δ := by positivity
  let Kδ := truncatedNewtonianOpKernel μ₀ δ s₁ s₂
  let Kδ_raw : Vec3 × Vec3 → Vec3 →L[ℝ] Vec3 := fun p ↦
    (μ₀ * truncatedNewtonianScalar δ (p.1 - p.2)) • ContinuousLinearMap.id ℝ Vec3
  have hKδ_raw_cont : Continuous Kδ_raw :=
    ((continuous_const.mul ((continuous_truncatedNewtonianScalar hδ).comp
      (continuous_fst.sub continuous_snd))).smul continuous_const)
  have hKδ_uncurry : uncurry Kδ = (s₁ ×ˢ s₂).indicator Kδ_raw := by
    funext ⟨x, y⟩; dsimp only [uncurry, Kδ, truncatedNewtonianOpKernel, Kδ_raw]
    by_cases hx : x ∈ s₁ <;> by_cases hy : y ∈ s₂
    · rw [indicator_of_mem hx, indicator_of_mem hy, indicator_of_mem (mk_mem_prod hx hy)]
    · rw [indicator_of_mem hx, indicator_of_notMem hy,
        indicator_of_notMem (fun h ↦ hy (mem_prod.mp h).2)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun h ↦ hx (mem_prod.mp h).1)]
    · rw [indicator_of_notMem hx, indicator_of_notMem (fun h ↦ hx (mem_prod.mp h).1)]
  have hKδ_contOn : ContinuousOn (uncurry Kδ) (s₁ ×ˢ s₂) := by
    rw [hKδ_uncurry]; exact hKδ_raw_cont.continuousOn.congr fun p hp ↦ indicator_of_mem hp _
  have hKδ_zero : ∀ x y, (x, y) ∉ s₁ ×ˢ s₂ → Kδ x y = 0 := fun x y hxy ↦ by
    change uncurry Kδ (x, y) = 0; rw [hKδ_uncurry, indicator_of_notMem hxy]
  have hKδ_meas : AEStronglyMeasurable (uncurry Kδ)
      ((volume.restrict (Ω₁ : Set Vec3)).prod (volume.restrict (Ω₂ : Set Vec3))) := by
    rw [hKδ_uncurry]; exact hKδ_raw_cont.aestronglyMeasurable.indicator (hs₁_meas.prod hs₂_meas)
  let Mδ : ℝ≥0 := ⟨|μ₀| * (4 * Real.pi * δ)⁻¹, by positivity⟩
  have hKδ_ind (x y : Vec3) :
      ‖Kδ x y‖ₑ ≤ s₁.indicator (fun _ ↦ s₂.indicator (fun _ ↦ (Mδ : ℝ≥0∞)) y) x := by
    by_cases hx : x ∈ s₁
    · by_cases hy : y ∈ s₂
      · simp only [Kδ, truncatedNewtonianOpKernel, indicator_of_mem hx, indicator_of_mem hy,
          enorm_smul_id_vec3]
        rw [← ofReal_norm, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (truncatedNewtonianScalar_nonneg hδ _), ← ENNReal.ofReal_coe_nnreal]
        exact ENNReal.ofReal_le_ofReal
          (mul_le_mul_of_nonneg_left (truncatedNewtonianScalar_le hδ _) (abs_nonneg μ₀))
      · simp [Kδ, truncatedNewtonianOpKernel, hx, hy]
    · simp [Kδ, truncatedNewtonianOpKernel, hx]
  have hAδ : ∀ᵐ x ∂volume.restrict (Ω₁ : Set Vec3),
      ∫⁻ y, ‖Kδ x y‖ₑ ∂volume.restrict (Ω₂ : Set Vec3) ≤
        ((Mδ * ((volume.restrict (Ω₂ : Set Vec3)) s₂).toNNReal : ℝ≥0) : ℝ≥0∞) :=
    Eventually.of_forall fun x ↦
      (TauCeti.lintegral_enorm_row_le_of_le_indicator hs₂_meas hKδ_ind x).trans_eq
        (by rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hμ₂_lt.ne])
  have hBδ : ∀ᵐ y ∂volume.restrict (Ω₂ : Set Vec3),
      ∫⁻ x, ‖Kδ x y‖ₑ ∂volume.restrict (Ω₁ : Set Vec3) ≤
        ((Mδ * ((volume.restrict (Ω₁ : Set Vec3)) s₁).toNNReal : ℝ≥0) : ℝ≥0∞) :=
    Eventually.of_forall fun y ↦
      (TauCeti.lintegral_enorm_column_le_of_le_indicator hs₁_meas hKδ_ind y).trans_eq
        (by rw [ENNReal.coe_mul, ENNReal.coe_toNNReal hμ₁_lt.ne])
  have hdiff_col : ∀ᵐ y ∂volume.restrict (Ω₂ : Set Vec3),
      ∫⁻ x, ‖newtonianOpKernel μ₀ x y - Kδ x y‖ₑ ∂volume.restrict (Ω₁ : Set Vec3) ≤
        ((|μ₀| * ∫ z in Metric.ball (0 : Vec3) δ, TauCeti.newtonianKernel 3 z).toNNReal :
          ℝ≥0∞) := by
    filter_upwards [ae_lintegral_newtonianSubTruncated_row_le μ₀ hδ Ω₂ Ω₁] with y hy
    have hsymm : ∀ x : Vec3, Kδ x y = truncatedNewtonianOpKernel μ₀ δ s₂ s₁ y x := fun x ↦ by
      by_cases hx : x ∈ s₁ <;> by_cases hy' : y ∈ s₂ <;>
        simp [Kδ, truncatedNewtonianOpKernel, truncatedNewtonianScalar, norm_sub_rev, hx, hy']
    simpa only [newtonianOpKernel_comm μ₀ _ y, hsymm] using hy
  refine ⟨TauCeti.integralOperatorLp Kδ 2 hKδ_meas hAδ hBδ,
    TauCeti.isCompactOperator_integralOperatorLp_of_continuousOn hs₁ hs₂ hKδ_contOn hKδ_zero, ?_⟩
  rw [dist_eq_norm, newtonianOp_def, TauCeti.integralOperatorLp_sub
    (hK := (aestronglyMeasurable_newtonianOpKernel μ₀ Ω₁ Ω₂).sub hKδ_meas)
    (hA := ae_lintegral_newtonianSubTruncated_row_le μ₀ hδ Ω₁ Ω₂) (hB := hdiff_col)]
  have hη_nn : 0 ≤ |μ₀| * ∫ z in Metric.ball (0 : Vec3) δ, TauCeti.newtonianKernel 3 z :=
    mul_nonneg (abs_nonneg μ₀) (integral_nonneg fun z ↦ newtonianKernel_three_nonneg z)
  exact (TauCeti.norm_integralOperatorLp_le_max.trans_eq
    ((max_self _).trans (Real.coe_toNNReal _ hη_nn))).trans_lt hn

end AdjointAndCompactness

/-! ### Section 3: Strict Positivity and Injectivity of `newtonianOp μ₀ Ω Ω` -/

section Positivity

private lemma ae_eq_zero_of_fourier_eq_zero_l1
    {f : Vec3 → ℂ} (hf : Integrable f volume) (hF : 𝓕 f = 0) : f =ᵐ[volume] 0 := by
  let f₁ : Lp ℂ 1 (volume : Measure Vec3) := (memLp_one_iff_integrable.mpr hf).toLp f
  have hdist_fourier : 𝓕 (f₁ : 𝓢'(Vec3, ℂ)) = 0 := by
    ext ψ
    rw [TemperedDistribution.fourier_apply, Lp.toTemperedDistribution_apply]
    have hcongr : ∫ x, (𝓕 ψ) x • f₁ x = ∫ x, (𝓕 (ψ : Vec3 → ℂ)) x • f x := by
      refine integral_congr_ae ?_
      filter_upwards [(memLp_one_iff_integrable.mpr hf).coeFn_toLp] with x hx
      rw [hx, SchwartzMap.fourier_coe]
    rw [hcongr]
    have hswap := VectorFourier.integral_fourierIntegral_smul_eq_flip
      (L := innerₗ Vec3) Real.continuous_fourierChar continuous_inner
      (ψ.integrable (μ := volume)) hf
    have hflip : (innerₗ Vec3).flip = innerₗ Vec3 := by ext x y; exact real_inner_comm x y
    rw [hflip] at hswap
    change ∫ x, (𝓕 (ψ : Vec3 → ℂ)) x • f x = ∫ ξ, ψ ξ • (𝓕 f) ξ at hswap
    rw [hswap, hF]; simp
  have hdist_zero : (f₁ : 𝓢'(Vec3, ℂ)) = 0 := by
    ext φ
    have hφ : 𝓕 (𝓕⁻ φ : 𝓢(Vec3, ℂ)) = φ := FourierTransform.fourier_fourierInv_eq φ
    rw [← hφ, ← TemperedDistribution.fourier_apply, hdist_fourier]; rfl
  have hf₁_mem_ker : f₁ ∈ (Lp.toTemperedDistributionCLM ℂ (volume : Measure Vec3) 1).ker := by
    rw [LinearMap.mem_ker, ContinuousLinearMap.coe_coe, Lp.toTemperedDistributionCLM_apply]
    exact hdist_zero
  rw [Lp.ker_toTemperedDistributionCLM_eq_bot, Submodule.mem_bot] at hf₁_mem_ker
  refine ((memLp_one_iff_integrable.mpr hf).coeFn_toLp).symm.trans ?_
  change (f₁ : Vec3 → ℂ) =ᵐ[volume] 0
  rw [hf₁_mem_ker]; exact Lp.coeFn_zero ℂ 1 _

private lemma gaussian_representation_newtonianKernel_three {z : Vec3} (hz : z ≠ 0) :
    (2 * Real.pi)⁻¹ * ∫ t in Set.Ioi (0 : ℝ), Real.exp (-Real.pi * t ^ 2 * ‖z‖ ^ 2) =
      (4 * Real.pi * ‖z‖)⁻¹ := by
  have hnorm_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz
  have heq : (fun t : ℝ ↦ Real.exp (-Real.pi * t ^ 2 * ‖z‖ ^ 2)) =
      fun t : ℝ ↦ Real.exp (-(Real.pi * ‖z‖ ^ 2) * t ^ 2) := funext fun _ ↦ by ring_nf
  rw [heq, integral_gaussian_Ioi (Real.pi * ‖z‖ ^ 2)]
  have hdiv : Real.pi / (Real.pi * ‖z‖ ^ 2) = (‖z‖ ^ 2)⁻¹ := by field_simp [Real.pi_ne_zero]
  rw [hdiv, Real.sqrt_inv, Real.sqrt_sq hnorm_pos.le]
  field_simp [Real.pi_ne_zero, hnorm_pos.ne']; ring

private lemma ae_prod_ne_diagonal (Ω : Opens Vec3) :
    ∀ᵐ p : Vec3 × Vec3 ∂(volume.restrict (Ω : Set Vec3)).prod (volume.restrict (Ω : Set Vec3)),
      p.1 ≠ p.2 := by
  have hdiag_meas : MeasurableSet {p : Vec3 × Vec3 | p.1 = p.2} :=
    (isClosed_eq continuous_fst continuous_snd).measurableSet
  have hvol_zero : (volume.prod volume) {p : Vec3 × Vec3 | p.1 = p.2} = 0 := by
    rw [Measure.prod_apply hdiag_meas]; simp
  rw [ae_iff]; simp only [not_ne_iff]; rw [Measure.prod_restrict]
  exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans_eq hvol_zero)

private lemma integrable_gaussian_vec3 {t : ℝ} (ht : 0 < t) :
    Integrable (fun ξ : Vec3 ↦ Real.exp (-(Real.pi / t ^ 2) * ‖ξ‖ ^ 2)) volume := by
  let b : ℂ := ((Real.pi / t ^ 2 : ℝ) : ℂ)
  have hb : 0 < b.re := by simp only [b, Complex.ofReal_re]; positivity
  have hcexp := GaussianFourier.integrable_cexp_neg_mul_sq_norm_add (V := Vec3) hb 0 0
  refine (Complex.reCLM.integrable_comp hcexp).congr (Eventually.of_forall fun ξ ↦ ?_)
  dsimp only [Function.comp_def, b]
  have hexp : -(((Real.pi / t ^ 2 : ℝ) : ℂ)) * (‖ξ‖ : ℂ) ^ 2 + 0 * ⟪(0 : Vec3), ξ⟫_ℝ =
      ((-(Real.pi / t ^ 2) * ‖ξ‖ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [hexp, ← Complex.ofReal_exp, Complex.reCLM_apply, Complex.ofReal_re]

private lemma fourier_gaussian_vec3_eq {t : ℝ} (ht : 0 < t) (w : Vec3) :
    ∫ ξ : Vec3, Complex.exp (-(Real.pi / t ^ 2 : ℝ) * (‖ξ‖ : ℂ) ^ 2) *
        Complex.exp ((-2 * Real.pi * ⟪ξ, w⟫_ℝ : ℝ) * Complex.I) =
      ((t ^ 3 * Real.exp (-Real.pi * t ^ 2 * ‖w‖ ^ 2) : ℝ) : ℂ) := by
  let b : ℂ := ((Real.pi / t ^ 2 : ℝ) : ℂ)
  have hb_re : 0 < b.re := by simp only [b, Complex.ofReal_re]; positivity
  have hfg := fourier_gaussian_innerProductSpace (V := Vec3) hb_re w
  rw [Real.fourier_eq'] at hfg
  have hlhs : (∫ v : Vec3, Complex.exp (((-2 * Real.pi * ⟪v, w⟫_ℝ : ℝ) : ℂ) * Complex.I) •
      Complex.exp (-b * (‖v‖ : ℂ) ^ 2)) = ∫ ξ : Vec3,
      Complex.exp (-(Real.pi / t ^ 2 : ℝ) * (‖ξ‖ : ℂ) ^ 2) *
        Complex.exp ((-2 * Real.pi * ⟪ξ, w⟫_ℝ : ℝ) * Complex.I) :=
    integral_congr_ae (Eventually.of_forall fun _ ↦ by simp only [b, smul_eq_mul, mul_comm])
  rw [← hlhs, hfg, finrank_euclideanSpace_fin]
  have hdiv : (Real.pi : ℂ) / b = ((t ^ 2 : ℝ) : ℂ) := by
    dsimp only [b]; rw [← Complex.ofReal_div]; congr 1; field_simp [Real.pi_ne_zero, ht.ne']
  have hexp : -(Real.pi : ℂ) ^ 2 * (‖w‖ : ℂ) ^ 2 / b =
      ((-Real.pi * t ^ 2 * ‖w‖ ^ 2 : ℝ) : ℂ) := by
    dsimp only [b]; push_cast; field_simp [Real.pi_ne_zero, ht.ne']
  have hpow : (((t ^ 2 : ℝ) : ℂ) ^ ((3 : ℕ) / 2 : ℂ)) = (((t ^ 3 : ℝ)) : ℂ) := by
    have h32 : ((3 : ℕ) / 2 : ℂ) = (((3 / 2 : ℝ)) : ℂ) := by push_cast; ring
    have hexp2 : ((2 : ℕ) : ℝ) * (3 / 2 : ℝ) = ((3 : ℕ) : ℝ) := by norm_num
    rw [h32, ← Complex.ofReal_cpow (sq_nonneg t)]
    congr 1; rw [← Real.rpow_natCast t 2, ← Real.rpow_mul ht.le, hexp2, Real.rpow_natCast]
  rw [hdiv, hexp, hpow, ← Complex.ofReal_exp, ← Complex.ofReal_mul]

private lemma gaussian_coord_integral_eq_fourier_sq {S : Set Vec3} (hS_meas : MeasurableSet S)
    {v : Vec3 → ℝ} (hv_int : Integrable v (volume.restrict S)) {t : ℝ} (ht : 0 < t) :
    ∫ p : Vec3 × Vec3, t ^ 3 * Real.exp (-Real.pi * t ^ 2 * ‖p.1 - p.2‖ ^ 2) * (v p.2 * v p.1)
        ∂(volume.restrict S).prod (volume.restrict S) =
      ∫ ξ : Vec3, Real.exp (-(Real.pi / t ^ 2) * ‖ξ‖ ^ 2) *
        ‖𝓕 (S.indicator fun x ↦ (v x : ℂ)) ξ‖ ^ 2 := by
  let μS := volume.restrict S
  let vC : Vec3 → ℂ := S.indicator fun x ↦ (v x : ℂ)
  let g : Vec3 → ℝ := fun ξ ↦ Real.exp (-(Real.pi / t ^ 2) * ‖ξ‖ ^ 2)
  have hg_int : Integrable g volume := integrable_gaussian_vec3 ht
  let e : Vec3 → Vec3 → ℂ := fun x ξ ↦ Complex.exp (((-2 * Real.pi * ⟪x, ξ⟫_ℝ : ℝ) : ℂ) * Complex.I)
  have he_sub : ∀ x y ξ, Complex.exp ((-2 * Real.pi * ⟪ξ, y - x⟫_ℝ : ℝ) * Complex.I) =
      e y ξ * starRingEnd ℂ (e x ξ) := fun x y ξ ↦ by
    dsimp only [e]
    rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, mul_neg,
      ← Complex.exp_add]
    congr 1; rw [← real_inner_comm ξ (y - x), inner_sub_left]; push_cast; ring
  let H : (Vec3 × Vec3) → Vec3 → ℂ := fun p ξ ↦
    (g ξ : ℂ) * (e p.2 ξ * (v p.2 : ℂ)) * (starRingEnd ℂ (e p.1 ξ) * (v p.1 : ℂ))
  have hH_int : Integrable (uncurry H) ((μS.prod μS).prod volume) := by
    have hp_int : Integrable (fun p : Vec3 × Vec3 ↦ ‖v p.2‖ * ‖v p.1‖) (μS.prod μS) := by
      simpa only [mul_comm] using hv_int.norm.mul_prod hv_int.norm
    have he_cont : Continuous (fun q : (Vec3 × Vec3) × Vec3 ↦
        (g q.2 : ℂ) * e q.1.2 q.2 * starRingEnd ℂ (e q.1.1 q.2)) := by dsimp only [g, e]; fun_prop
    have hv2 : AEStronglyMeasurable (fun q : (Vec3 × Vec3) × Vec3 ↦ (v q.1.2 : ℂ))
        ((μS.prod μS).prod volume) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hv_int.aestronglyMeasurable.comp_snd).comp_fst
    have hv1 : AEStronglyMeasurable (fun q : (Vec3 × Vec3) × Vec3 ↦ (v q.1.1 : ℂ))
        ((μS.prod μS).prod volume) :=
      (Complex.continuous_ofReal.comp_aestronglyMeasurable
        hv_int.aestronglyMeasurable.comp_fst).comp_fst
    refine (hp_int.mul_prod hg_int).mono'
      ((he_cont.aestronglyMeasurable.mul (hv2.mul hv1)).congr
        (Eventually.of_forall fun q ↦ by dsimp only [uncurry, H, Pi.mul_apply]; ring))
      (Eventually.of_forall fun q ↦ ?_)
    dsimp only [uncurry, H, g, e]
    simp only [norm_mul, RCLike.norm_conj, Complex.norm_exp_ofReal_mul_I, Complex.norm_real,
      Real.norm_of_nonneg (Real.exp_nonneg _)]
    ring_nf; exact le_rfl
  have hC : ∫ p : Vec3 × Vec3,
      ((t ^ 3 * Real.exp (-Real.pi * t ^ 2 * ‖p.1 - p.2‖ ^ 2) * (v p.2 * v p.1) : ℝ) : ℂ)
        ∂(μS.prod μS) = ∫ ξ : Vec3, ((g ξ * ‖𝓕 vC ξ‖ ^ 2 : ℝ) : ℂ) := by
    have hlhs : ∫ p : Vec3 × Vec3,
        ((t ^ 3 * Real.exp (-Real.pi * t ^ 2 * ‖p.1 - p.2‖ ^ 2) * (v p.2 * v p.1) : ℝ) : ℂ)
          ∂(μS.prod μS) = ∫ p, (∫ ξ, H p ξ) ∂(μS.prod μS) := by
      refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
      dsimp only
      have hgauss := fourier_gaussian_vec3_eq ht (p.2 - p.1)
      rw [norm_sub_rev] at hgauss
      have hmul : ((t ^ 3 * Real.exp (-Real.pi * t ^ 2 * ‖p.1 - p.2‖ ^ 2) *
          (v p.2 * v p.1) : ℝ) : ℂ) =
          ((t ^ 3 * Real.exp (-Real.pi * t ^ 2 * ‖p.1 - p.2‖ ^ 2) : ℝ) : ℂ) *
            ((v p.2 : ℂ) * (v p.1 : ℂ)) := by push_cast; ring
      rw [hmul, ← hgauss, ← integral_mul_const]
      refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
      dsimp only [H, g]; rw [he_sub p.1 p.2 ξ, Complex.ofReal_exp]; push_cast; ring
    rw [hlhs, integral_integral_swap hH_int]
    refine integral_congr_ae (Eventually.of_forall fun ξ ↦ ?_)
    dsimp only
    have hf_xi : ∫ y, e y ξ * (v y : ℂ) ∂μS = 𝓕 vC ξ := by
      dsimp only [μS]; rw [Real.fourier_eq', ← integral_indicator hS_meas]
      refine integral_congr_ae (Eventually.of_forall fun y ↦ ?_)
      dsimp only [vC, e, smul_eq_mul]
      by_cases hy : y ∈ S
      · rw [indicator_of_mem hy, indicator_of_mem hy]
      · rw [indicator_of_notMem hy, indicator_of_notMem hy, mul_zero]
    have hf_conj : ∫ x, starRingEnd ℂ (e x ξ) * (v x : ℂ) ∂μS = starRingEnd ℂ (𝓕 vC ξ) := by
      rw [← hf_xi, ← integral_conj]
      refine integral_congr_ae (Eventually.of_forall fun x ↦ ?_)
      dsimp only; rw [map_mul, Complex.conj_ofReal]
    have hfactor : (fun p : Vec3 × Vec3 ↦ H p ξ) = fun p ↦
        (g ξ : ℂ) * ((starRingEnd ℂ (e p.1 ξ) * (v p.1 : ℂ)) * (e p.2 ξ * (v p.2 : ℂ))) :=
      funext fun _ ↦ by dsimp only [H]; ring
    rw [hfactor, integral_const_mul,
      integral_prod_mul (f := fun x ↦ starRingEnd ℂ (e x ξ) * (v x : ℂ))
        (g := fun y ↦ e y ξ * (v y : ℂ)),
      hf_xi, hf_conj, Complex.conj_mul', ← Complex.ofReal_pow, ← Complex.ofReal_mul]
  rw [integral_complex_ofReal, integral_complex_ofReal] at hC
  exact Complex.ofReal_inj.mp hC

private lemma gaussian_double_integral_eq_fourier_sum (Ω : Opens Vec3)
    (hΩ : Bornology.IsBounded (Ω : Set Vec3))
    (u : Lp Vec3 2 (volume.restrict (Ω : Set Vec3))) {t : ℝ} (ht : 0 < t) :
    ∫ p in (Ω : Set Vec3) ×ˢ (Ω : Set Vec3),
        Real.exp (-Real.pi * t ^ 2 * ‖p.1 - p.2‖ ^ 2) * ⟪u p.2, u p.1⟫_ℝ =
      (t ^ 3)⁻¹ * ∑ i : Fin 3, ∫ ξ : Vec3, Real.exp (-(Real.pi / t ^ 2) * ‖ξ‖ ^ 2) *
        ‖𝓕 ((Ω : Set Vec3).indicator fun x ↦ (u x i : ℂ)) ξ‖ ^ 2 := by
  let S : Set Vec3 := Ω
  have : IsFiniteMeasure (volume.restrict S) :=
    isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  have hu_int : Integrable (u : Vec3 → Vec3) (volume.restrict S) :=
    (Lp.memLp u).integrable one_le_two
  have hu_coord : ∀ i : Fin 3, Integrable (fun x ↦ u x i) (volume.restrict S) := fun i ↦
    (EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hu_int
  have hint_prod : ∀ i : Fin 3, Integrable (fun p : Vec3 × Vec3 ↦
      Real.exp (-Real.pi * t ^ 2 * ‖p.1 - p.2‖ ^ 2) * (u p.2 i * u p.1 i))
      ((volume.restrict S).prod (volume.restrict S)) := fun i ↦ by
    have hp : Integrable (fun p : Vec3 × Vec3 ↦ ‖u p.2 i‖ * ‖u p.1 i‖)
        ((volume.restrict S).prod (volume.restrict S)) := by
      simpa only [mul_comm] using (hu_coord i).norm.mul_prod (hu_coord i).norm
    refine hp.mono' ?_ (Eventually.of_forall fun p ↦ ?_)
    · have hexp_cont : Continuous (fun p : Vec3 × Vec3 ↦
          Real.exp (-Real.pi * t ^ 2 * ‖p.1 - p.2‖ ^ 2)) := by fun_prop
      exact hexp_cont.aestronglyMeasurable.mul
        ((hu_coord i).aestronglyMeasurable.comp_snd.mul
          (hu_coord i).aestronglyMeasurable.comp_fst)
    · have hnn : 0 ≤ Real.pi * t ^ 2 * ‖p.1 - p.2‖ ^ 2 := by positivity
      have hexp_le : Real.exp (-Real.pi * t ^ 2 * ‖p.1 - p.2‖ ^ 2) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      dsimp only; rw [norm_mul, norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _)]
      exact (mul_le_mul_of_nonneg_right hexp_le (by positivity)).trans_eq (one_mul _)
  change ∫ p, _ ∂volume.restrict (S ×ˢ S) = _; rw [volume_restrict_prod]
  have hinner : ∀ p : Vec3 × Vec3, ⟪u p.2, u p.1⟫_ℝ = ∑ i : Fin 3, u p.2 i * u p.1 i := fun p ↦ by
    rw [PiLp.inner_apply]; exact Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
  have hterm : ∀ i : Fin 3,
      ∫ p : Vec3 × Vec3, Real.exp (-Real.pi * t ^ 2 * ‖p.1 - p.2‖ ^ 2) * (u p.2 i * u p.1 i)
        ∂(volume.restrict S).prod (volume.restrict S) =
      (t ^ 3)⁻¹ * ∫ ξ : Vec3, Real.exp (-(Real.pi / t ^ 2) * ‖ξ‖ ^ 2) *
        ‖𝓕 (S.indicator fun x ↦ (u x i : ℂ)) ξ‖ ^ 2 := fun i ↦ by
    rw [← gaussian_coord_integral_eq_fourier_sq Ω.isOpen.measurableSet (hu_coord i) ht,
      ← integral_const_mul]
    refine integral_congr_ae (Eventually.of_forall fun p ↦ ?_)
    dsimp only; field_simp [ht.ne']
  let term : Fin 3 → Vec3 × Vec3 → ℝ := fun i p ↦
    Real.exp (-Real.pi * t ^ 2 * ‖p.1 - p.2‖ ^ 2) * (u p.2 i * u p.1 i)
  have hexpand : (fun p : Vec3 × Vec3 ↦
      Real.exp (-Real.pi * t ^ 2 * ‖p.1 - p.2‖ ^ 2) * ⟪u p.2, u p.1⟫_ℝ) =
      fun p ↦ (term 0 + term 1) p + term 2 p := by
    ext p; simp only [hinner, Fin.sum_univ_three, term, Pi.add_apply]; ring
  have hint01 : Integrable (fun p ↦ (term 0 + term 1) p)
      ((volume.restrict S).prod (volume.restrict S)) := (hint_prod 0).add (hint_prod 1)
  have h01 : ∫ p, (term 0 + term 1) p ∂(volume.restrict S).prod (volume.restrict S) =
      (∫ p, term 0 p ∂(volume.restrict S).prod (volume.restrict S)) +
        ∫ p, term 1 p ∂(volume.restrict S).prod (volume.restrict S) :=
    integral_add (hint_prod 0) (hint_prod 1)
  rw [hexpand, integral_add hint01 (hint_prod 2), h01, hterm 0, hterm 1, hterm 2,
    Fin.sum_univ_three]
  ring

/-- Strict positivity of the self-interaction 3D Newtonian operator on a bounded open domain
$\Omega \subseteq \mathbb{R}^3$: for $\mu_0 > 0$ and any nonzero $u \in L^2(\Omega; \mathbb{R}^3)$,
$\langle \mathcal{A}_{\Omega, \Omega} u, u \rangle_{L^2(\Omega)} > 0$. -/
theorem inner_newtonianOp_self_pos {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    {u : Lp (EuclideanSpace ℝ (Fin 3)) 2 (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))}
    (hu : u ≠ 0) : 0 < ⟪newtonianOp μ₀ Ω Ω hΩ hΩ u, u⟫_ℝ := by
  have hscale : newtonianOp μ₀ Ω Ω hΩ hΩ = μ₀ • newtonianOp 1 Ω Ω hΩ hΩ := by
    simpa only [mul_one] using newtonianOp_smul_left μ₀ 1 Ω Ω hΩ hΩ
  rw [hscale, smul_apply, real_inner_smul_left]; refine mul_pos hμ₀ ?_
  let S : Set Vec3 := Ω
  have hS_meas : MeasurableSet S := Ω.isOpen.measurableSet
  have : IsFiniteMeasure (volume.restrict S) := isFiniteMeasure_restrict.mpr hΩ.measure_lt_top.ne
  let ν := (volume.restrict S).prod (volume.restrict S)
  let μt := volume.restrict (Set.Ioi (0 : ℝ))
  let F : (Vec3 × Vec3) → ℝ → ℝ := fun p t ↦
    (2 * Real.pi)⁻¹ * Real.exp (-Real.pi * t ^ 2 * ‖p.1 - p.2‖ ^ 2) * ⟪u p.2, u p.1⟫_ℝ
  have hF_meas : AEStronglyMeasurable (uncurry F) (ν.prod μt) := by
    have hexp : Continuous (fun q : (Vec3 × Vec3) × ℝ ↦
        (2 * Real.pi)⁻¹ * Real.exp (-Real.pi * q.2 ^ 2 * ‖q.1.1 - q.1.2‖ ^ 2)) := by fun_prop
    exact hexp.aestronglyMeasurable.mul (((Lp.memLp u).aestronglyMeasurable.comp_snd.inner
      (Lp.memLp u).aestronglyMeasurable.comp_fst).comp_fst)
  have hF_int : Integrable (uncurry F) (ν.prod μt) := by
    rw [integrable_prod_iff hF_meas]; refine ⟨?_, ?_⟩
    · filter_upwards [ae_prod_ne_diagonal Ω] with p hp
      have hpos : 0 < ‖p.1 - p.2‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hp)
      have heq : (fun t : ℝ ↦ Real.exp (-Real.pi * t ^ 2 * ‖p.1 - p.2‖ ^ 2)) =
          fun t : ℝ ↦ Real.exp (-(Real.pi * ‖p.1 - p.2‖ ^ 2) * t ^ 2) := funext fun _ ↦ by ring_nf
      have hexp_int : IntegrableOn (fun t : ℝ ↦ Real.exp (-Real.pi * t ^ 2 * ‖p.1 - p.2‖ ^ 2))
          (Set.Ioi 0) volume := by
        rw [heq]; exact integrableOn_Ioi_exp_neg_mul_sq_iff.mpr (by positivity)
      exact (hexp_int.const_mul (2 * Real.pi)⁻¹).mul_const ⟪u p.2, u p.1⟫_ℝ
    · have hdom_int : Integrable (fun p : Vec3 × Vec3 ↦
          ‖(1 / (4 * Real.pi * ‖p.2 - p.1‖)) * ⟪u p.2, u p.1⟫_ℝ‖) ν := by
        dsimp only [ν]; rw [← volume_restrict_prod]
        exact (integrableOn_newtonianOp_double_integral 1 Ω Ω hΩ hΩ u u).norm
      refine hdom_int.congr ?_
      filter_upwards [ae_prod_ne_diagonal Ω] with p hp
      dsimp only [uncurry, F, μt]
      have hexp_nn : ∀ t : ℝ, ‖(2 * Real.pi)⁻¹ * Real.exp (-Real.pi * t ^ 2 * ‖p.1 - p.2‖ ^ 2) *
          ⟪u p.2, u p.1⟫_ℝ‖ = ((2 * Real.pi)⁻¹ * Real.exp (-Real.pi * t ^ 2 * ‖p.1 - p.2‖ ^ 2)) *
            ‖⟪u p.2, u p.1⟫_ℝ‖ := fun _ ↦ by rw [norm_mul, Real.norm_of_nonneg (by positivity)]
      simp_rw [hexp_nn]
      rw [integral_mul_const, integral_const_mul,
        gaussian_representation_newtonianKernel_three (sub_ne_zero.mpr hp), norm_mul, one_div,
        norm_sub_rev, Real.norm_of_nonneg (by positivity : 0 ≤ (4 * Real.pi * ‖p.1 - p.2‖)⁻¹)]
  have hdouble_eq : ⟪newtonianOp 1 Ω Ω hΩ hΩ u, u⟫_ℝ = ∫ t in Set.Ioi (0 : ℝ), ∫ p, F p t ∂ν := by
    rw [inner_newtonianOp_eq_double_integral]; change ∫ p, _ ∂volume.restrict (S ×ˢ S) = _
    rw [volume_restrict_prod]
    have hcongr : ∫ p, (1 / (4 * Real.pi * ‖p.2 - p.1‖)) * ⟪u p.2, u p.1⟫_ℝ ∂ν =
        ∫ p, (∫ t, F p t ∂μt) ∂ν := by
      refine integral_congr_ae ?_
      filter_upwards [ae_prod_ne_diagonal Ω] with p hp
      dsimp only [F, μt]; rw [integral_mul_const, integral_const_mul,
        gaussian_representation_newtonianKernel_three (sub_ne_zero.mpr hp), one_div, norm_sub_rev]
    rw [hcongr, integral_integral_swap hF_int]
  rw [hdouble_eq]
  have hu_int : Integrable (u : Vec3 → Vec3) (volume.restrict S) :=
    (Lp.memLp u).integrable one_le_two
  let uC : Fin 3 → Vec3 → ℂ := fun i ↦ S.indicator fun x ↦ (u x i : ℂ)
  have huC_int : ∀ i : Fin 3, Integrable (uC i) volume := fun i ↦
    (integrable_indicator_iff hS_meas).mpr
      (Complex.ofRealCLM.integrable_comp ((EuclideanSpace.proj (𝕜 := ℝ) i).integrable_comp hu_int))
  obtain ⟨i₀, ξ₀, hξ₀⟩ : ∃ i₀ : Fin 3, ∃ ξ₀ : Vec3, 𝓕 (uC i₀) ξ₀ ≠ 0 := by
    by_contra! h_all_zero
    have hae_coord : ∀ i : Fin 3, uC i =ᵐ[volume] 0 := fun i ↦
      ae_eq_zero_of_fourier_eq_zero_l1 (huC_int i) (funext (h_all_zero i))
    have hae_all : ∀ᵐ x ∂volume, ∀ i : Fin 3, S.indicator (fun y ↦ u y i) x = 0 := by
      rw [ae_all_iff]; intro i
      filter_upwards [hae_coord i] with x hx
      by_cases hxS : x ∈ S
      · simpa only [uC, indicator_of_mem hxS, Pi.zero_apply, Complex.ofReal_eq_zero] using hx
      · simp [hxS]
    have hae_S : (u : Vec3 → Vec3) =ᵐ[volume.restrict S] 0 := by
      rw [EventuallyEq, ae_restrict_iff' hS_meas]
      filter_upwards [hae_all] with x hx hxS
      ext i; simpa only [indicator_of_mem hxS, Pi.zero_apply, PiLp.zero_apply] using hx i
    exact hu (Lp.ext (hae_S.trans (Lp.coeFn_zero _ 2 _).symm))
  have hslice_pos : ∀ t ∈ Set.Ioi (0 : ℝ), 0 < ∫ p, F p t ∂ν := fun t ht ↦ by
    have ht_pos : 0 < t := ht
    have hpull : ∫ p, F p t ∂ν = (2 * Real.pi)⁻¹ *
        ∫ p in S ×ˢ S, Real.exp (-Real.pi * t ^ 2 * ‖p.1 - p.2‖ ^ 2) * ⟪u p.2, u p.1⟫_ℝ := by
      rw [volume_restrict_prod]; dsimp only [F, ν]; simp_rw [mul_assoc, integral_const_mul]
    rw [hpull, gaussian_double_integral_eq_fourier_sum Ω hΩ u ht_pos]
    refine mul_pos (by positivity) (mul_pos (by positivity) ?_)
    refine Finset.sum_pos'
      (fun _ _ ↦ integral_nonneg fun _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))
      ⟨i₀, Finset.mem_univ i₀, ?_⟩
    let f₀ : Vec3 → ℝ := fun ξ ↦ Real.exp (-(Real.pi / t ^ 2) * ‖ξ‖ ^ 2) * ‖𝓕 (uC i₀) ξ‖ ^ 2
    have hf₀_cont : Continuous f₀ :=
      (Real.continuous_exp.comp (continuous_const.mul (continuous_norm.pow 2))).mul
        ((VectorFourier.fourierIntegral_continuous Real.continuous_fourierChar
          (innerSL ℝ).continuous₂ (huC_int i₀)).norm.pow 2)
    have hf₀_int : Integrable f₀ volume :=
      ((integrable_gaussian_vec3 ht_pos).mul_const ((∫ x, ‖uC i₀ x‖) ^ 2)).mono'
        hf₀_cont.aestronglyMeasurable (Eventually.of_forall fun ξ ↦ by
          dsimp only [f₀]
          rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (sq_nonneg _))]
          exact mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (Real.norm_fourier_le_integral_norm (uC i₀) ξ) 2)
            (Real.exp_nonneg _))
    exact integral_pos_of_integrable_nonneg_ne_zero hf₀_cont hf₀_int
      (fun _ ↦ mul_nonneg (Real.exp_nonneg _) (sq_nonneg _)) (x := ξ₀)
      (mul_ne_zero (Real.exp_ne_zero _) (pow_ne_zero 2 (norm_ne_zero_iff.mpr hξ₀)))
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    ((ae_restrict_mem measurableSet_Ioi).mono fun t ht ↦ (hslice_pos t ht).le)
    hF_int.integral_prod_right]
  have hsub : Set.Ioo (1 : ℝ) 2 ⊆ Function.support (fun t ↦ ∫ p, F p t ∂ν) ∩ Set.Ioi 0 :=
    fun t ht ↦ ⟨(hslice_pos t (lt_trans zero_lt_one ht.1)).ne', lt_trans zero_lt_one ht.1⟩
  exact (IsOpen.measure_pos volume isOpen_Ioo ⟨3 / 2, by norm_num⟩).trans_le (measure_mono hsub)

/-- Nonnegativity of the self-interaction 3D Newtonian operator on a bounded open domain
$\Omega \subseteq \mathbb{R}^3$ for $\mu_0 \ge 0$. -/
theorem inner_newtonianOp_self_nonneg {μ₀ : ℝ} (hμ₀ : 0 ≤ μ₀)
    (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3))))
    (u : Lp (EuclideanSpace ℝ (Fin 3)) 2
      (volume.restrict (Ω : Set (EuclideanSpace ℝ (Fin 3))))) :
    0 ≤ ⟪newtonianOp μ₀ Ω Ω hΩ hΩ u, u⟫_ℝ := by
  rcases eq_or_lt_of_le hμ₀ with rfl | hμ₀_pos
  · simp
  · rcases eq_or_ne u 0 with rfl | hu
    · simp
    · exact (inner_newtonianOp_self_pos hμ₀_pos Ω hΩ hu).le

/-- Injectivity of the self-interaction 3D Newtonian operator $\mathcal{A}_{\Omega, \Omega}$ on
$L^2(\Omega; \mathbb{R}^3)$ for $\mu_0 > 0$. -/
theorem injective_newtonianOp {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :
    Function.Injective (newtonianOp μ₀ Ω Ω hΩ hΩ) := by
  intro u v huv; by_contra hne
  have hpos := inner_newtonianOp_self_pos hμ₀ Ω hΩ (sub_ne_zero.mpr hne)
  rw [map_sub, sub_eq_zero.mpr huv, inner_zero_left] at hpos
  exact lt_irrefl 0 hpos

/-- Triviality of the kernel of $\mathcal{A}_{\Omega, \Omega}$ for $\mu_0 > 0$. -/
@[simp]
theorem ker_newtonianOp_eq_bot {μ₀ : ℝ} (hμ₀ : 0 < μ₀)
    (Ω : Opens (EuclideanSpace ℝ (Fin 3)))
    (hΩ : Bornology.IsBounded (Ω : Set (EuclideanSpace ℝ (Fin 3)))) :
    (newtonianOp μ₀ Ω Ω hΩ hΩ).ker = ⊥ :=
  LinearMap.ker_eq_bot.mpr (injective_newtonianOp hμ₀ Ω hΩ)

end Positivity

/-! ### Section 4: Coaxial Disjoint-Ball Toroidal Coupling Positivity -/

section CoaxialToroidalCoupling

/-- Horizontal reflection $(x_0, x_1, x_2) \mapsto (-x_0, -x_1, x_2)$ on $\mathbb{R}^3$ as a
linear isometric equivalence. -/
def horizReflect : EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun x := WithLp.toLp 2 ![-x 0, -x 1, x 2]
  invFun x := WithLp.toLp 2 ![-x 0, -x 1, x 2]
  map_add' x y := by ext i; fin_cases i <;> simp [add_comm]
  map_smul' c x := by ext i; fin_cases i <;> simp [mul_neg]
  left_inv x := by ext i; fin_cases i <;> simp
  right_inv x := by ext i; fin_cases i <;> simp
  norm_map' x := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.real_norm_sq_eq,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_three, Fin.sum_univ_three]
    simp

/-- Definitional formula for `horizReflect`. -/
theorem horizReflect_def (x : EuclideanSpace ℝ (Fin 3)) :
    horizReflect x = WithLp.toLp 2 ![-x 0, -x 1, x 2] := by rfl

@[simp, grind =]
theorem horizReflect_apply_zero (x : EuclideanSpace ℝ (Fin 3)) : horizReflect x 0 = -x 0 := by rfl

@[simp, grind =]
theorem horizReflect_apply_one (x : EuclideanSpace ℝ (Fin 3)) : horizReflect x 1 = -x 1 := by rfl

@[simp, grind =]
theorem horizReflect_apply_two (x : EuclideanSpace ℝ (Fin 3)) : horizReflect x 2 = x 2 := by rfl

@[simp]
theorem horizReflect_symm : horizReflect.symm = horizReflect := by rfl

@[simp]
theorem horizReflect_horizReflect (x : EuclideanSpace ℝ (Fin 3)) :
    horizReflect (horizReflect x) = x := horizReflect.left_inv x

private lemma norm_sub_horizReflect_sq_sub_norm_sub_sq (x y : Vec3) :
    ‖y - horizReflect x‖ ^ 2 - ‖y - x‖ ^ 2 = 4 * (x 0 * y 0 + x 1 * y 1) := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq,
    Fin.sum_univ_three, Fin.sum_univ_three]
  simp only [PiLp.sub_apply, horizReflect_apply_zero, horizReflect_apply_one,
    horizReflect_apply_two, sub_neg_eq_add]; ring

private lemma coaxial_closedBall_dist_lower_bound {R₁ R₂ z₀ : ℝ} {x y : Vec3}
    (hx : x ∈ Metric.closedBall (0 : Vec3) R₁)
    (hy : y ∈ Metric.closedBall (WithLp.toLp 2 ![0, 0, z₀]) R₂) :
    |z₀| - R₁ - R₂ ≤ ‖y - x‖ := by
  let c₂ : Vec3 := WithLp.toLp 2 ![0, 0, z₀]
  have hc₂_norm : ‖c₂‖ = |z₀| := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]; simp [c₂, Real.sqrt_sq_eq_abs]
  have hx_le : ‖x‖ ≤ R₁ := mem_closedBall_zero_iff.mp hx
  have hy_le : ‖y - c₂‖ ≤ R₂ := mem_closedBall_iff_norm.mp hy
  have htri : ‖c₂‖ ≤ ‖y - x‖ + ‖y - c₂‖ + ‖x‖ := calc
    ‖c₂‖ = ‖(y - x) - (y - c₂) + x‖ := congrArg norm (by abel)
    _ ≤ ‖(y - x) - (y - c₂)‖ + ‖x‖ := norm_add_le _ _
    _ ≤ ‖y - x‖ + ‖y - c₂‖ + ‖x‖ := by gcongr; exact norm_sub_le _ _
  linarith

private lemma toroidal_symmetrized_kernel_identity {μ₀ : ℝ}
    {φ₁ φ₂ : Vec3 → ℝ} (hφ₁_symm : ∀ x, φ₁ (horizReflect x) = φ₁ x)
    {x y : Vec3} (ha_pos : 0 < ‖y - x‖) (hb_pos : 0 < ‖y - horizReflect x‖) :
    ((μ₀ / (4 * Real.pi * ‖y - x‖)) * (φ₁ x * φ₂ y * (x 0 * y 0 + x 1 * y 1)) +
      (μ₀ / (4 * Real.pi * ‖y - horizReflect x‖)) *
        (φ₁ (horizReflect x) * φ₂ y * (horizReflect x 0 * y 0 + horizReflect x 1 * y 1))) / 2 =
      (μ₀ / (2 * Real.pi)) * φ₁ x * φ₂ y * (x 0 * y 0 + x 1 * y 1) ^ 2 /
        (‖y - x‖ * ‖y - horizReflect x‖ * (‖y - x‖ + ‖y - horizReflect x‖)) := by
  have hab_pos : 0 < ‖y - x‖ + ‖y - horizReflect x‖ := add_pos ha_pos hb_pos
  have hsq := norm_sub_horizReflect_sq_sub_norm_sub_sq x y
  rw [hφ₁_symm x, horizReflect_apply_zero, horizReflect_apply_one]
  have hdiff : (‖y - x‖⁻¹ - ‖y - horizReflect x‖⁻¹) =
      4 * (x 0 * y 0 + x 1 * y 1) /
        (‖y - x‖ * ‖y - horizReflect x‖ * (‖y - x‖ + ‖y - horizReflect x‖)) := by
    rw [inv_sub_inv ha_pos.ne' hb_pos.ne', div_eq_div_iff (mul_ne_zero ha_pos.ne' hb_pos.ne')
      (mul_ne_zero (mul_ne_zero ha_pos.ne' hb_pos.ne') hab_pos.ne')]
    linear_combination ‖y - x‖ * ‖y - horizReflect x‖ * hsq
  calc
    ((μ₀ / (4 * Real.pi * ‖y - x‖)) * (φ₁ x * φ₂ y * (x 0 * y 0 + x 1 * y 1)) +
        (μ₀ / (4 * Real.pi * ‖y - horizReflect x‖)) *
          (φ₁ x * φ₂ y * (-x 0 * y 0 + -x 1 * y 1))) / 2
      = (μ₀ / (8 * Real.pi)) * φ₁ x * φ₂ y * (x 0 * y 0 + x 1 * y 1) *
          (‖y - x‖⁻¹ - ‖y - horizReflect x‖⁻¹) := by
        field_simp [Real.pi_ne_zero, ha_pos.ne', hb_pos.ne']; ring
    _ = (μ₀ / (2 * Real.pi)) * φ₁ x * φ₂ y * (x 0 * y 0 + x 1 * y 1) ^ 2 /
          (‖y - x‖ * ‖y - horizReflect x‖ * (‖y - x‖ + ‖y - horizReflect x‖)) := by
        rw [hdiff]; field_simp [Real.pi_ne_zero, ha_pos.ne', hb_pos.ne', hab_pos.ne']; ring

/-- Strict positivity of the mutual Newtonian coupling between coaxial azimuthal toroidal vector
fields $u_1(x) = (-x_1 \varphi_1(x), x_0 \varphi_1(x), 0)$ and
$u_2(y) = (-y_1 \varphi_2(y), y_0 \varphi_2(y), 0)$ supported on vertically separated balls
$B(0, R_1)$ and $B((0, 0, z_0), R_2)$ with $R_1 + R_2 < |z_0|$. -/
theorem inner_newtonianOp_coaxial_toroidal_pos
    {μ₀ R₁ R₂ z₀ : ℝ} (hμ₀ : 0 < μ₀) (hz₀ : R₁ + R₂ < |z₀|)
    {φ₁ φ₂ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hφ₁_cont : Continuous φ₁) (hφ₂_cont : Continuous φ₂)
    (hφ₁_nonneg : ∀ x, 0 ≤ φ₁ x) (hφ₂_nonneg : ∀ y, 0 ≤ φ₂ y)
    (hφ₁_symm : ∀ x, φ₁ (horizReflect x) = φ₁ x)
    {x₀ y₀ : EuclideanSpace ℝ (Fin 3)}
    (hx₀ : x₀ ∈ Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)
    (hy₀ : y₀ ∈ Metric.ball (WithLp.toLp 2 ![0, 0, z₀]) R₂)
    (hφ₁_pos : 0 < φ₁ x₀) (hφ₂_pos : 0 < φ₂ y₀)
    (hxy₀ : x₀ 0 * y₀ 0 + x₀ 1 * y₀ 1 ≠ 0)
    {u₁ : Lp (EuclideanSpace ℝ (Fin 3)) 2
      (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁))}
    {u₂ : Lp (EuclideanSpace ℝ (Fin 3)) 2
      (volume.restrict (Metric.ball (WithLp.toLp 2 ![0, 0, z₀]) R₂))}
    (hu₁ : (u₁ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      =ᵐ[volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)]
      fun x ↦ WithLp.toLp 2 ![-x 1 * φ₁ x, x 0 * φ₁ x, 0])
    (hu₂ : (u₂ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
      =ᵐ[volume.restrict (Metric.ball (WithLp.toLp 2 ![0, 0, z₀]) R₂)]
      fun y ↦ WithLp.toLp 2 ![-y 1 * φ₂ y, y 0 * φ₂ y, 0]) :
    0 < ⟪newtonianOp μ₀ ⟨Metric.ball 0 R₁, Metric.isOpen_ball⟩
      ⟨Metric.ball (WithLp.toLp 2 ![0, 0, z₀]) R₂, Metric.isOpen_ball⟩
      Metric.isBounded_ball Metric.isBounded_ball u₂, u₁⟫_ℝ := by
  let c₂ : Vec3 := WithLp.toLp 2 ![0, 0, z₀]
  let B₁ : Set Vec3 := Metric.ball 0 R₁
  let B₂ : Set Vec3 := Metric.ball c₂ R₂
  let K₁ : Set Vec3 := Metric.closedBall 0 R₁
  let K₂ : Set Vec3 := Metric.closedBall c₂ R₂
  have hsep : 0 < |z₀| - R₁ - R₂ := by linarith
  have hv_inner : ∀ x y : Vec3, ⟪(WithLp.toLp 2 ![-y 1 * φ₂ y, y 0 * φ₂ y, 0] : Vec3),
      (WithLp.toLp 2 ![-x 1 * φ₁ x, x 0 * φ₁ x, 0] : Vec3)⟫_ℝ =
        φ₁ x * φ₂ y * (x 0 * y 0 + x 1 * y 1) := fun x y ↦ by
    simp [EuclideanSpace.inner_toLp_toLp, dotProduct, Fin.sum_univ_three]; ring
  let f : Vec3 × Vec3 → ℝ := fun p ↦
    (μ₀ / (4 * Real.pi * ‖p.2 - p.1‖)) * (φ₁ p.1 * φ₂ p.2 * (p.1 0 * p.2 0 + p.1 1 * p.2 1))
  have hf_contOn : ContinuousOn f (K₁ ×ˢ K₂) := by
    refine ContinuousOn.mul (continuousOn_const.div
      (continuousOn_const.mul (continuous_snd.sub continuous_fst).norm.continuousOn)
      fun p hp ↦ ?_) ?_
    · have hpos : 0 < ‖p.2 - p.1‖ := hsep.trans_le (coaxial_closedBall_dist_lower_bound hp.1 hp.2)
      positivity
    · have hc0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).continuous
      have hc1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 3)).continuous
      exact ((hφ₁_cont.comp continuous_fst).mul (hφ₂_cont.comp continuous_snd) |>.mul
        (((hc0.comp continuous_fst).mul (hc0.comp continuous_snd)).add
          ((hc1.comp continuous_fst).mul (hc1.comp continuous_snd)))).continuousOn
  have hf_int : IntegrableOn f (B₁ ×ˢ B₂) volume :=
    (hf_contOn.integrableOn_compact
      ((isCompact_closedBall 0 R₁).prod (isCompact_closedBall c₂ R₂))).mono_set
      (prod_mono ball_subset_closedBall ball_subset_closedBall)
  have hI_eq : ⟪newtonianOp μ₀ ⟨B₁, Metric.isOpen_ball⟩ ⟨B₂, Metric.isOpen_ball⟩
      Metric.isBounded_ball Metric.isBounded_ball u₂, u₁⟫_ℝ = ∫ p in B₁ ×ˢ B₂, f p := by
    rw [inner_newtonianOp_eq_double_integral]
    change ∫ p, _ ∂volume.restrict (B₁ ×ˢ B₂) = ∫ p, f p ∂volume.restrict (B₁ ×ˢ B₂)
    rw [volume_restrict_prod]; refine integral_congr_ae ?_
    filter_upwards [
      QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_fst hu₁,
      QuasiMeasurePreserving.ae_eq_comp Measure.quasiMeasurePreserving_snd hu₂] with p hp₁ hp₂
    dsimp only [Function.comp_apply] at hp₁ hp₂
    dsimp only [f]; rw [hp₁, hp₂, hv_inner]
  let T : Vec3 × Vec3 ≃ᵐ Vec3 × Vec3 :=
    horizReflect.toHomeomorph.toMeasurableEquiv.prodCongr (MeasurableEquiv.refl _)
  have hB₁_pre : horizReflect ⁻¹' B₁ = B₁ := by ext x; simp [B₁]
  have hmp_B₁ : MeasurePreserving horizReflect (volume.restrict B₁) (volume.restrict B₁) := by
    simpa only [hB₁_pre] using horizReflect.measurePreserving.restrict_preimage_emb
      horizReflect.toHomeomorph.measurableEmbedding B₁
  have hmp_T : MeasurePreserving T
      ((volume.restrict B₁).prod (volume.restrict B₂))
      ((volume.restrict B₁).prod (volume.restrict B₂)) :=
    hmp_B₁.prod (MeasurePreserving.id (volume.restrict B₂))
  have hI_refl : ∫ p in B₁ ×ˢ B₂, f p = ∫ p in B₁ ×ˢ B₂, f (horizReflect p.1, p.2) := by
    rw [volume_restrict_prod]; exact (hmp_T.integral_comp T.measurableEmbedding f).symm
  let G : Vec3 × Vec3 → ℝ := fun p ↦
    (μ₀ / (2 * Real.pi)) * φ₁ p.1 * φ₂ p.2 * (p.1 0 * p.2 0 + p.1 1 * p.2 1) ^ 2 /
      (‖p.2 - p.1‖ * ‖p.2 - horizReflect p.1‖ * (‖p.2 - p.1‖ + ‖p.2 - horizReflect p.1‖))
  have hpos_pair : ∀ {x y : Vec3}, x ∈ B₁ → y ∈ B₂ → 0 < ‖y - x‖ ∧ 0 < ‖y - horizReflect x‖ :=
    fun {x y} hx hy ↦
      ⟨hsep.trans_le (coaxial_closedBall_dist_lower_bound (ball_subset_closedBall hx)
          (ball_subset_closedBall hy)),
        hsep.trans_le (coaxial_closedBall_dist_lower_bound
          (by rw [mem_closedBall_zero_iff, horizReflect.norm_map]
              exact (mem_ball_zero_iff.mp hx).le)
          (ball_subset_closedBall hy))⟩
  have hf_avg : ∀ p ∈ B₁ ×ˢ B₂, (f p + f (horizReflect p.1, p.2)) / 2 = G p := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    exact toroidal_symmetrized_kernel_identity hφ₁_symm (hpos_pair hx hy).1 (hpos_pair hx hy).2
  have hf_refl_int : IntegrableOn (fun p : Vec3 × Vec3 ↦ f (horizReflect p.1, p.2))
      (B₁ ×ˢ B₂) volume := by
    change Integrable _ (volume.restrict (B₁ ×ˢ B₂)); rw [volume_restrict_prod]
    exact (hmp_T.integrable_comp_emb T.measurableEmbedding).mpr (by
      rw [← volume_restrict_prod]; exact hf_int)
  have hB_meas : MeasurableSet (B₁ ×ˢ B₂) :=
    (Metric.isOpen_ball.prod Metric.isOpen_ball).measurableSet
  have hG_int : IntegrableOn G (B₁ ×ˢ B₂) volume :=
    ((hf_int.add hf_refl_int).div_const 2).congr ((ae_restrict_mem hB_meas).mono hf_avg)
  have hI_eq_G : ∫ p in B₁ ×ˢ B₂, f p = ∫ p in B₁ ×ˢ B₂, G p := by
    have hsum : ∫ p in B₁ ×ˢ B₂, G p =
        ((∫ p in B₁ ×ˢ B₂, f p) + ∫ p in B₁ ×ˢ B₂, f (horizReflect p.1, p.2)) / 2 := by
      rw [← integral_add hf_int hf_refl_int, ← integral_div]
      exact setIntegral_congr_fun hB_meas fun p hp ↦ (hf_avg p hp).symm
    rw [hsum, ← hI_refl, add_self_div_two]
  rw [hI_eq, hI_eq_G]
  have hG_contOn : ContinuousOn G (B₁ ×ˢ B₂) := by
    refine (ContinuousOn.div_const (ContinuousOn.add
      (hf_contOn.mono (prod_mono ball_subset_closedBall ball_subset_closedBall))
      (hf_contOn.comp
        ((horizReflect.continuous.comp continuous_fst).prodMk continuous_snd).continuousOn ?_))
      2).congr fun p hp ↦ (hf_avg p hp).symm
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    refine ⟨?_, ball_subset_closedBall hy⟩
    dsimp only [Function.comp_apply]
    rw [mem_closedBall_zero_iff, horizReflect.norm_map]; exact (mem_ball_zero_iff.mp hx).le
  have hG_nonneg : ∀ p ∈ B₁ ×ˢ B₂, 0 ≤ G p := by
    rintro ⟨x, y⟩ ⟨hx, hy⟩
    obtain ⟨ha_pos, hb_pos⟩ := hpos_pair hx hy
    have := hφ₁_nonneg x; have := hφ₂_nonneg y
    dsimp only [G]; positivity
  have hG_pos_star : 0 < G (x₀, y₀) := by
    obtain ⟨ha_pos, hb_pos⟩ := hpos_pair hx₀ hy₀
    have hsq_pos : 0 < (x₀ 0 * y₀ 0 + x₀ 1 * y₀ 1) ^ 2 := sq_pos_of_ne_zero hxy₀
    dsimp only [G]; positivity
  rw [setIntegral_pos_iff_support_of_nonneg_ae ((ae_restrict_mem hB_meas).mono hG_nonneg) hG_int]
  let U : Set (Vec3 × Vec3) := (B₁ ×ˢ B₂) ∩ G ⁻¹' Set.Ioi 0
  have hU_open : IsOpen U :=
    hG_contOn.isOpen_inter_preimage (Metric.isOpen_ball.prod Metric.isOpen_ball) isOpen_Ioi
  exact (IsOpen.measure_pos volume hU_open ⟨(x₀, y₀), ⟨hx₀, hy₀⟩, hG_pos_star⟩).trans_le
    (measure_mono fun p hp ↦ ⟨hp.2.ne', hp.1⟩)

private lemma continuous_toroidalVec (φ : Vec3 → ℝ) (hφ : Continuous φ) :
    Continuous fun x : Vec3 ↦ (WithLp.toLp 2 ![-x 1 * φ x, x 0 * φ x, 0] : Vec3) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i
  · exact ((EuclideanSpace.proj (𝕜 := ℝ) 1).continuous.neg).mul hφ
  · exact (EuclideanSpace.proj (𝕜 := ℝ) 0).continuous.mul hφ
  · exact continuous_const

/-- Concrete non-vacuity witness for `inner_newtonianOp_coaxial_toroidal_pos`:
for any $\mu_0 > 0$, $R_1, R_2 > 0$, and $z_0 \in \mathbb{R}$ with $R_1 + R_2 < |z_0|$, the
compactly supported azimuthal toroidal fields with radial cutoffs
$\varphi_1(x) = \max(0, R_1^2 - \|x\|^2)$ and $\varphi_2(y) = \max(0, R_2^2 - \|y - c_2\|^2)$
have strictly positive mutual Newtonian coupling. -/
theorem exists_coaxial_toroidal_coupling_pos
    {μ₀ R₁ R₂ z₀ : ℝ} (hμ₀ : 0 < μ₀) (hR₁ : 0 < R₁) (hR₂ : 0 < R₂) (hz₀ : R₁ + R₂ < |z₀|) :
    ∃ (u₁ : Lp (EuclideanSpace ℝ (Fin 3)) 2
        (volume.restrict (Metric.ball (0 : EuclideanSpace ℝ (Fin 3)) R₁)))
      (u₂ : Lp (EuclideanSpace ℝ (Fin 3)) 2
        (volume.restrict (Metric.ball (WithLp.toLp 2 ![0, 0, z₀]) R₂))),
      0 < ⟪newtonianOp μ₀ ⟨Metric.ball 0 R₁, Metric.isOpen_ball⟩
        ⟨Metric.ball (WithLp.toLp 2 ![0, 0, z₀]) R₂, Metric.isOpen_ball⟩
        Metric.isBounded_ball Metric.isBounded_ball u₂, u₁⟫_ℝ := by
  let c₂ : Vec3 := WithLp.toLp 2 ![0, 0, z₀]
  let φ₁ : Vec3 → ℝ := fun x ↦ max 0 (R₁ ^ 2 - ‖x‖ ^ 2)
  let φ₂ : Vec3 → ℝ := fun y ↦ max 0 (R₂ ^ 2 - ‖y - c₂‖ ^ 2)
  have hφ₁_cont : Continuous φ₁ :=
    continuous_const.max (continuous_const.sub (continuous_norm.pow 2))
  have hφ₂_cont : Continuous φ₂ :=
    continuous_const.max (continuous_const.sub ((continuous_id.sub continuous_const).norm.pow 2))
  let w₁ : Vec3 → Vec3 := fun x ↦ WithLp.toLp 2 ![-x 1 * φ₁ x, x 0 * φ₁ x, 0]
  let w₂ : Vec3 → Vec3 := fun y ↦ WithLp.toLp 2 ![-y 1 * φ₂ y, y 0 * φ₂ y, 0]
  have hw₁_cs : HasCompactSupport w₁ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0 : Vec3) R₁) fun x hx ↦ by
      by_contra hnot
      have hgt : R₁ < ‖x‖ := not_le.mp (by simpa [mem_closedBall_zero_iff] using hnot)
      have hφ0 : φ₁ x = 0 := max_eq_left (by nlinarith [hR₁])
      exact hx (by ext i; fin_cases i <;> simp [w₁, hφ0])
  have hw₂_cs : HasCompactSupport w₂ :=
    HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall c₂ R₂) fun y hy ↦ by
      by_contra hnot
      rw [mem_closedBall_iff_norm, not_le] at hnot
      have hφ0 : φ₂ y = 0 := max_eq_left (by nlinarith [hR₂])
      exact hy (by ext i; fin_cases i <;> simp [w₂, hφ0])
  have hw₁_mem : MemLp w₁ 2 (volume.restrict (Metric.ball (0 : Vec3) R₁)) :=
    (continuous_toroidalVec φ₁ hφ₁_cont).memLp_of_hasCompactSupport hw₁_cs
  have hw₂_mem : MemLp w₂ 2 (volume.restrict (Metric.ball c₂ R₂)) :=
    (continuous_toroidalVec φ₂ hφ₂_cont).memLp_of_hasCompactSupport hw₂_cs
  refine ⟨hw₁_mem.toLp w₁, hw₂_mem.toLp w₂, ?_⟩
  let x₀ : Vec3 := WithLp.toLp 2 ![R₁ / 2, 0, 0]
  let y₀ : Vec3 := WithLp.toLp 2 ![R₂ / 2, 0, z₀]
  have hx₀_norm : ‖x₀‖ = R₁ / 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (half_pos hR₁).le, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    simp [x₀]
  have hy₀_norm : ‖y₀ - c₂‖ = R₂ / 2 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (half_pos hR₂).le, EuclideanSpace.real_norm_sq_eq,
      Fin.sum_univ_three]
    simp [y₀, c₂]
  exact inner_newtonianOp_coaxial_toroidal_pos hμ₀ hz₀ hφ₁_cont hφ₂_cont
    (fun _ ↦ le_max_left _ _) (fun _ ↦ le_max_left _ _)
    (fun x ↦ by simp [φ₁, horizReflect.norm_map])
    (by rw [mem_ball_zero_iff, hx₀_norm]; linarith)
    (by rw [mem_ball_iff_norm, hy₀_norm]; linarith)
    (lt_max_of_lt_right (by rw [hx₀_norm]; nlinarith))
    (lt_max_of_lt_right (by rw [hy₀_norm]; nlinarith))
    (by simpa [x₀, y₀] using ⟨hR₁.ne', hR₂.ne'⟩)
    hw₁_mem.coeFn_toLp hw₂_mem.coeFn_toLp

end CoaxialToroidalCoupling

end Papers.arxiv_2505_08959

end
