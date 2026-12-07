module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joakim Beck, Yang Liu, Erik von Schwerin,
   Raúl Tempone, "Goal-Oriented Adaptive Finite Element Multilevel Quasi-Monte Carlo",
   arXiv:2508.02925, https://arxiv.org/abs/2508.02925. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.RandomShift
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import TauCeti.Analysis.InnerProductSpace.LaxMilgram
public import TauCeti.Probability.Distributions.Gaussian.Pi
import Mathlib.MeasureTheory.Constructions.Pi
import TauCeti.Probability.Distributions.Tilted

/-!
# Lognormal Elliptic Random PDEs, $y_1$-Marginalization, and Parametric Regularity

This module formalizes the mathematical formulation and parametric regularity analysis of the
mixed Dirichlet--Neumann linear elliptic random partial differential equation (RPDE) with
lognormal diffusivity coefficient from Sections 1--3 of Beck, Liu, von Schwerin, and Tempone,
*Goal-Oriented Adaptive Finite Element Multilevel Quasi-Monte Carlo* (`arXiv:2508.02925`):

1. **Pathwise Lax--Milgram weak formulation** (`ellipticBilinForm`, `ellipticWeakSolution`):
   for any real Hilbert space $V$ equipped with a linear isometric gradient map
   $\nabla_V : V \toL[\mathbb{R}] L^2(\mathcal{D}; \mathbb{R}^d)$ and any measurable diffusivity
   $a : \mathcal{D} \to \mathbb{R}$ satisfying $0 < a_{\min} \le a(\mathbf{x}) \le a_{\max}$
   on $\mathcal{D}$, the bilinear form
   $B_a(u, v) = \int_{\mathcal{D}} a(\mathbf{x}) \langle \nabla_V u(\mathbf{x}),
   \nabla_V v(\mathbf{x}) \rangle_{\mathbb{R}^d}\,\mathrm{d}\mathbf{x}$ is continuous and
   coercive, yielding a unique weak solution $u(a) \in V$ for every continuous linear forcing
   $F \in V^*$ with $c^{-1}$-homogeneity $u(c \cdot a) = c^{-1} u(a)$ ($c > 0$).
2. **Lognormal Karhunen--Loève expansion and $y_1$-marginalization** (`lognormalDiffusivity`,
   `lognormalWeakSolution`): for $a(\mathbf{x}; \mathbf{y}) = \exp(y_1 + \sum_{j=2}^s
   y_j \psi_j(\mathbf{x}))$, pathwise coercivity holds for every $\mathbf{y} \in \mathbb{R}^s$
   without a deterministic uniform lower bound, any linear quantity of interest $Q$ factors as
   $Q(u(\mathbf{y})) = e^{-y_1} \tilde{Q}(\mathbf{y}_{-1})$, and its standard Gaussian
   expectation reduces to $\mathbb{E}[Q(u(\mathbf{y}))] = e^{1/2}\,\mathbb{E}[\tilde{Q}]$.
3. **Parametric derivative bounds and inverse-CDF boundary growth**
   (`factorial_logTwo_bound_of_submultiplicative_rec`,
   `unitCube_mixedDeriv_sub_bound`): combinatorial recursion for mixed partial derivatives
   $|\partial^{\mathfrak{u}} Q(\mathbf{y})| \le C \frac{|\mathfrak{u}|!}{(\log 2)^{|\mathfrak{u}|}}
   (\prod_{j \in \mathfrak{u}} b_j) (\prod_{j=1}^s e^{b_j |y_j|})$ and composition with
   $\mathbf{y} = \Phi^{-1}(\mathbf{t})$ on $(0, 1)^s$ yielding Owen boundary growth
   $\prod_{j=1}^s \min(t_j, 1 - t_j)^{-\mathbb{I}_{j \in \mathfrak{u}} - \delta}$.
4. **Optimal mesh function and adaptive level work scaling** (`optimalMeshFunction`,
   `adaptiveMeshFunction`, `integral_adaptiveMeshFunction_rpow_neg_eq`): exact bias
   equidistribution for $h^*$ and $C_k = \int_{\mathcal{D}} h_k^{-d}\,\mathrm{d}\mathbf{x} =
   \mathrm{TOL}_k^{-d/p}(\int_{\mathcal{D}} \rho_0^{d/(p+d)}\,\mathrm{d}\mathbf{x})^{(p+d)/p}$.

## Main declarations

- `Papers.arxiv_2508_02925.ellipticBilinForm`,
  `Papers.arxiv_2508_02925.isCoercive_ellipticBilinForm`,
  `Papers.arxiv_2508_02925.ellipticWeakSolution`,
  `Papers.arxiv_2508_02925.ellipticWeakSolution_smul`
- `Papers.arxiv_2508_02925.lognormalDiffusivity`,
  `Papers.arxiv_2508_02925.lognormalWeakSolution`,
  `Papers.arxiv_2508_02925.qoi_lognormalWeakSolution_cons`,
  `Papers.arxiv_2508_02925.integral_qoi_lognormalWeakSolution_eq`
- `Papers.arxiv_2508_02925.factorial_logTwo_bound_of_submultiplicative_rec`,
  `Papers.arxiv_2508_02925.unitCube_mixedDeriv_sub_bound`
- `Papers.arxiv_2508_02925.optimalMeshFunction`,
  `Papers.arxiv_2508_02925.integral_rho_mul_optimalMeshFunction_rpow_eq`,
  `Papers.arxiv_2508_02925.adaptiveMeshFunction`,
  `Papers.arxiv_2508_02925.integral_adaptiveMeshFunction_rpow_neg_eq`

## Source correspondence

- `intro_MLQMC.tex`: Section 1, Eqs. (1)--(2).
- `problem_MLQMC.tex`: Section 2, Eqs. (3), (6)--(7); Section 3.3, Eqs. (43)--(44).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2508_02925

/-! ### Pathwise Elliptic Bilinear Form and Lax--Milgram Solution -/

section EllipticWeakForm

variable {d : ℕ} {D : Set (Fin d → ℝ)}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

private lemma memLp_two_grad
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D)) (u : V) :
    MemLp (grad u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d))
      (ENNReal.ofReal 2) (volume.restrict D) := by
  simpa using Lp.memLp (grad u)

private lemma integrable_inner_grad
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D)) (u v : V) :
    Integrable (fun x ↦ inner ℝ ((grad u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
      ((grad v : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)) (volume.restrict D) :=
  ((Lp.memLp (grad u)).norm.integrable_mul (Lp.memLp (grad v)).norm).mono'
    ((Lp.aestronglyMeasurable (grad u)).inner (Lp.aestronglyMeasurable (grad v)))
    (ae_of_all _ fun x ↦ by rw [Real.norm_eq_abs]; exact abs_real_inner_le_norm _ _)

private lemma integrable_diffusivity_inner_grad
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    {a : (Fin d → ℝ) → ℝ} (ha_meas : AEStronglyMeasurable a (volume.restrict D))
    {amax : ℝ} (ha_upper : ∀ᵐ x ∂(volume.restrict D), |a x| ≤ amax)
    (u v : V) :
    Integrable (fun x ↦ a x * inner ℝ ((grad u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
      ((grad v : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)) (volume.restrict D) := by
  have huv := integrable_inner_grad grad u v
  refine (huv.norm.const_mul (max amax 0)).mono'
    (ha_meas.mul huv.aestronglyMeasurable) ?_
  filter_upwards [ha_upper] with x hx
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  exact mul_le_mul_of_nonneg_right (hx.trans (le_max_left _ _)) (abs_nonneg _)

/-- The weighted elliptic energy bilinear form
$B_a(u, v) = \int_{\mathcal{D}} a(\mathbf{x})\,\langle \nabla_V u(\mathbf{x}),
\nabla_V v(\mathbf{x}) \rangle_{\mathbb{R}^d}\,\mathrm{d}\mathbf{x}$ on a real Hilbert space $V$
equipped with an isometric gradient embedding into $L^2(\mathcal{D}; \mathbb{R}^d)$. -/
@[expose]
def ellipticBilinForm
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖)
    (a : (Fin d → ℝ) → ℝ) (ha_meas : AEStronglyMeasurable a (volume.restrict D))
    {amax : ℝ} (ha_upper : ∀ᵐ x ∂(volume.restrict D), |a x| ≤ amax) :
    V →L[ℝ] V →L[ℝ] ℝ :=
  LinearMap.mkContinuous₂
    { toFun := fun u ↦
        { toFun := fun v ↦ ∫ x in D,
            a x * inner ℝ ((grad u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
              ((grad v : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
          map_add' := fun v₁ v₂ ↦ by
            have h1 := integrable_diffusivity_inner_grad grad ha_meas ha_upper u v₁
            have h2 := integrable_diffusivity_inner_grad grad ha_meas ha_upper u v₂
            rw [← integral_add h1 h2]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_add (grad v₁) (grad v₂)] with x hx
            rw [map_add, hx, Pi.add_apply, inner_add_right, mul_add]
          map_smul' := fun c v ↦ by
            simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
            refine integral_congr_ae ?_
            filter_upwards [Lp.coeFn_smul c (grad v)] with x hx
            rw [map_smul, hx, Pi.smul_apply, inner_smul_right]
            ring }
      map_add' := fun u₁ u₂ ↦ by
        ext v
        have h1 := integrable_diffusivity_inner_grad grad ha_meas ha_upper u₁ v
        have h2 := integrable_diffusivity_inner_grad grad ha_meas ha_upper u₂ v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply]
        rw [← integral_add h1 h2]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add (grad u₁) (grad u₂)] with x hx
        rw [map_add, hx, Pi.add_apply, inner_add_left, mul_add]
      map_smul' := fun c u ↦ by
        ext v
        simp only [LinearMap.coe_mk, AddHom.coe_mk, RingHom.id_apply, LinearMap.smul_apply,
          smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c (grad u)] with x hx
        rw [map_smul, hx, Pi.smul_apply, inner_smul_left, starRingEnd_apply, star_trivial]
        ring }
    (max amax 0)
    fun u v ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hint_inner : Integrable (fun x ↦
          ‖(grad u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖ *
            ‖(grad v : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖) (volume.restrict D) :=
        (Lp.memLp (grad u)).norm.integrable_mul (Lp.memLp (grad v)).norm
      have hdom : ∀ᵐ x ∂(volume.restrict D),
          ‖a x * inner ℝ ((grad u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
            ((grad v : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)‖ ≤
            max amax 0 * (‖(grad u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖ *
              ‖(grad v : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖) := by
        filter_upwards [ha_upper] with x hx
        rw [Real.norm_eq_abs, abs_mul]
        exact mul_le_mul (hx.trans (le_max_left _ _)) (abs_real_inner_le_norm _ _)
          (abs_nonneg _) (le_max_right _ _)
      have h_holder :
          (∫ x in D, ‖(grad u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖ *
            ‖(grad v : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖) ≤
          ‖grad u‖ * ‖grad v‖ := by
        have h1 := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two
          (memLp_two_grad grad u) (memLp_two_grad grad v)
        have hnorm_eq : ∀ w : V,
            (∫ x in D, ‖(grad w : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖ ^ (2 : ℝ)) ^
              (1 / 2 : ℝ) = ‖grad w‖ := fun w ↦ by
          rw [Lp.norm_def]
          have he := (Lp.memLp (grad w)).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
          simp only [ENNReal.toReal_ofNat] at he
          rw [he, ENNReal.toReal_ofReal (by positivity), one_div]
        rwa [hnorm_eq u, hnorm_eq v] at h1
      calc ‖∫ x in D, a x * inner ℝ ((grad u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
              ((grad v : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)‖
          ≤ ∫ x in D, ‖a x * inner ℝ ((grad u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
              ((grad v : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)‖ :=
            norm_integral_le_integral_norm _
        _ ≤ ∫ x in D, max amax 0 * (‖(grad u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖ *
              ‖(grad v : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖) :=
            integral_mono_ae
              ((integrable_diffusivity_inner_grad grad ha_meas ha_upper u v).norm)
              (hint_inner.const_mul _) hdom
        _ = max amax 0 * ∫ x in D, ‖(grad u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖ *
              ‖(grad v : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖ :=
            integral_const_mul _ _
        _ ≤ max amax 0 * (‖grad u‖ * ‖grad v‖) :=
            mul_le_mul_of_nonneg_left h_holder (le_max_right _ _)
        _ = max amax 0 * ‖u‖ * ‖v‖ := by rw [hgrad u, hgrad v]; ring

/-- Evaluation formula for `ellipticBilinForm`. -/
@[simp]
theorem ellipticBilinForm_apply
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖)
    (a : (Fin d → ℝ) → ℝ) (ha_meas : AEStronglyMeasurable a (volume.restrict D))
    {amax : ℝ} (ha_upper : ∀ᵐ x ∂(volume.restrict D), |a x| ≤ amax) (u v : V) :
    ellipticBilinForm grad hgrad a ha_meas ha_upper u v =
      ∫ x in D, a x * inner ℝ ((grad u : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
        ((grad v : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x) := rfl

/-- Coercivity of `ellipticBilinForm` when $0 < a_{\min} \le a(\mathbf{x})$ almost everywhere on
$\mathcal{D}$. -/
theorem isCoercive_ellipticBilinForm
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖)
    (a : (Fin d → ℝ) → ℝ) (ha_meas : AEStronglyMeasurable a (volume.restrict D))
    {amin amax : ℝ} (hamin : 0 < amin)
    (ha_lower : ∀ᵐ x ∂(volume.restrict D), amin ≤ a x)
    (ha_upper : ∀ᵐ x ∂(volume.restrict D), |a x| ≤ amax) :
    IsCoercive (ellipticBilinForm grad hgrad a ha_meas ha_upper) := by
  refine ⟨amin, hamin, fun v ↦ ?_⟩
  rw [ellipticBilinForm_apply]
  have hnorm_sq : ‖v‖ ^ 2 = ∫ x in D,
      ‖(grad v : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x‖ ^ 2 := by
    rw [← hgrad v, Lp.norm_def]
    have he := (Lp.memLp (grad v)).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
    simp only [ENNReal.toReal_ofNat, Real.rpow_two] at he
    rw [he, ENNReal.toReal_ofReal (by positivity),
      ← Real.rpow_two, ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
    norm_num
  have h_lhs : amin * ‖v‖ * ‖v‖ = amin * ‖v‖ ^ 2 := by ring
  rw [h_lhs, hnorm_sq, ← integral_const_mul]
  refine integral_mono_ae
    (((Lp.memLp (grad v)).integrable_norm_pow (by norm_num)).const_mul amin)
    (integrable_diffusivity_inner_grad grad ha_meas ha_upper v v) ?_
  filter_upwards [ha_lower] with x hx
  rw [real_inner_self_eq_norm_sq]
  exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)

variable [CompleteSpace V]

/-- Unique Lax--Milgram weak solution $u(a) \in V$ of $-\nabla \cdot (a \nabla u) = F$ with mixed
Dirichlet--Neumann boundary conditions encoded in $V$. -/
def ellipticWeakSolution
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖)
    (a : (Fin d → ℝ) → ℝ) (ha_meas : AEStronglyMeasurable a (volume.restrict D))
    {amin amax : ℝ} (hamin : 0 < amin)
    (ha_lower : ∀ᵐ x ∂(volume.restrict D), amin ≤ a x)
    (ha_upper : ∀ᵐ x ∂(volume.restrict D), |a x| ≤ amax) :
    StrongDual ℝ V →L[ℝ] V :=
  (isCoercive_ellipticBilinForm grad hgrad a ha_meas hamin ha_lower ha_upper).solutionOfFunctional

/-- Variational characterization of `ellipticWeakSolution`. -/
theorem ellipticBilinForm_ellipticWeakSolution
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖)
    (a : (Fin d → ℝ) → ℝ) (ha_meas : AEStronglyMeasurable a (volume.restrict D))
    {amin amax : ℝ} (hamin : 0 < amin)
    (ha_lower : ∀ᵐ x ∂(volume.restrict D), amin ≤ a x)
    (ha_upper : ∀ᵐ x ∂(volume.restrict D), |a x| ≤ amax)
    (F : StrongDual ℝ V) (v : V) :
    ellipticBilinForm grad hgrad a ha_meas ha_upper
        (ellipticWeakSolution grad hgrad a ha_meas hamin ha_lower ha_upper F) v = F v :=
  (isCoercive_ellipticBilinForm grad hgrad a ha_meas hamin ha_lower
    ha_upper).apply_solutionOfFunctional_eq F v

/-- Positive scalar homogeneity: scaling the diffusivity $a$ by $c > 0$ scales the weak solution
by $c^{-1}$, i.e., $u(c \cdot a) = c^{-1} u(a)$. -/
theorem ellipticWeakSolution_smul
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖)
    (a : (Fin d → ℝ) → ℝ) (ha_meas : AEStronglyMeasurable a (volume.restrict D))
    {amin amax : ℝ} (hamin : 0 < amin)
    (ha_lower : ∀ᵐ x ∂(volume.restrict D), amin ≤ a x)
    (ha_upper : ∀ᵐ x ∂(volume.restrict D), |a x| ≤ amax)
    {c : ℝ} (hc : 0 < c)
    (hca_meas : AEStronglyMeasurable (fun x ↦ c * a x) (volume.restrict D))
    (hca_lower : ∀ᵐ x ∂(volume.restrict D), c * amin ≤ c * a x)
    (hca_upper : ∀ᵐ x ∂(volume.restrict D), |c * a x| ≤ c * amax)
    (F : StrongDual ℝ V) :
    ellipticWeakSolution grad hgrad (fun x ↦ c * a x) hca_meas (mul_pos hc hamin)
        hca_lower hca_upper F =
      c⁻¹ • ellipticWeakSolution grad hgrad a ha_meas hamin ha_lower ha_upper F := by
  rw [ellipticWeakSolution]
  symm
  exact (isCoercive_ellipticBilinForm grad hgrad (fun x ↦ c * a x) hca_meas
    (mul_pos hc hamin) hca_lower hca_upper).eq_solutionOfFunctional fun v ↦ by
    rw [map_smul, smul_apply, smul_eq_mul, ellipticBilinForm_apply]
    have heq : (∫ x in D, (c * a x) *
        inner ℝ ((grad (ellipticWeakSolution grad hgrad a ha_meas hamin ha_lower ha_upper F) :
          (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
          ((grad v : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)) =
        c * ∫ x in D, a x *
          inner ℝ ((grad (ellipticWeakSolution grad hgrad a ha_meas hamin ha_lower ha_upper F) :
            (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
            ((grad v : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x ↦ by ring)
    rw [heq, ← ellipticBilinForm_apply grad hgrad a ha_meas ha_upper,
      ellipticBilinForm_ellipticWeakSolution, ← mul_assoc, inv_mul_cancel₀ hc.ne', one_mul]

/-- Proof-irrelevance congruence for `ellipticWeakSolution` with respect to diffusivity equality
almost everywhere on $\mathcal{D}$. -/
theorem ellipticWeakSolution_congr_ae
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖)
    {a₁ a₂ : (Fin d → ℝ) → ℝ}
    (ha₁_meas : AEStronglyMeasurable a₁ (volume.restrict D))
    (ha₂_meas : AEStronglyMeasurable a₂ (volume.restrict D))
    {amin₁ amax₁ amin₂ amax₂ : ℝ} (hamin₁ : 0 < amin₁) (hamin₂ : 0 < amin₂)
    (ha₁_lower : ∀ᵐ x ∂(volume.restrict D), amin₁ ≤ a₁ x)
    (ha₁_upper : ∀ᵐ x ∂(volume.restrict D), |a₁ x| ≤ amax₁)
    (ha₂_lower : ∀ᵐ x ∂(volume.restrict D), amin₂ ≤ a₂ x)
    (ha₂_upper : ∀ᵐ x ∂(volume.restrict D), |a₂ x| ≤ amax₂)
    (ha_eq : a₁ =ᵐ[volume.restrict D] a₂) (F : StrongDual ℝ V) :
    ellipticWeakSolution grad hgrad a₁ ha₁_meas hamin₁ ha₁_lower ha₁_upper F =
      ellipticWeakSolution grad hgrad a₂ ha₂_meas hamin₂ ha₂_lower ha₂_upper F := by
  rw [ellipticWeakSolution]
  symm
  exact (isCoercive_ellipticBilinForm grad hgrad a₁ ha₁_meas hamin₁ ha₁_lower
    ha₁_upper).eq_solutionOfFunctional fun v ↦ by
    rw [ellipticBilinForm_apply]
    have heq : (∫ x in D, a₁ x * inner ℝ
        ((grad (ellipticWeakSolution grad hgrad a₂ ha₂_meas hamin₂ ha₂_lower ha₂_upper F) :
          (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
        ((grad v : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)) =
        ∫ x in D, a₂ x * inner ℝ
          ((grad (ellipticWeakSolution grad hgrad a₂ ha₂_meas hamin₂ ha₂_lower ha₂_upper F) :
            (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x)
          ((grad v : (Fin d → ℝ) → EuclideanSpace ℝ (Fin d)) x) := by
      refine integral_congr_ae ?_
      filter_upwards [ha_eq] with x hx
      rw [hx]
    rw [heq, ← ellipticBilinForm_apply grad hgrad a₂ ha₂_meas ha₂_upper,
      ellipticBilinForm_ellipticWeakSolution]

end EllipticWeakForm

/-! ### Lognormal Coefficient Field and $y_1$-Marginalization -/

section LognormalKL

variable {d s : ℕ} {D : Set (Fin d → ℝ)}
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [CompleteSpace V]

/-- Finite-dimensional lognormal diffusivity field
$a(\mathbf{x}; \mathbf{y}) = \exp(\sum_{j=0}^{s-1} y_j \psi_j(\mathbf{x}))$, where taking
$\psi_0 \equiv 1$ recovers $a(\mathbf{x}; \mathbf{y}) =
\exp(y_1 + \sum_{j=2}^s y_j \psi_j(\mathbf{x}))$. -/
@[expose]
def lognormalDiffusivity (ψ : Fin s → (Fin d → ℝ) → ℝ) (y : Fin s → ℝ) (x : Fin d → ℝ) : ℝ :=
  Real.exp (∑ j : Fin s, y j * ψ j x)

/-- Defining formula for `lognormalDiffusivity`. -/
lemma lognormalDiffusivity_def (ψ : Fin s → (Fin d → ℝ) → ℝ) (y : Fin s → ℝ) (x : Fin d → ℝ) :
    lognormalDiffusivity ψ y x = Real.exp (∑ j : Fin s, y j * ψ j x) := rfl

lemma aestronglyMeasurable_lognormalDiffusivity
    {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D)) (y : Fin s → ℝ) :
    AEStronglyMeasurable (lognormalDiffusivity ψ y) (volume.restrict D) := by
  have hsum : AEMeasurable (fun x ↦ ∑ j : Fin s, y j * ψ j x) (volume.restrict D) :=
    Finset.aemeasurable_fun_sum _ fun j _ ↦ (hψ_meas j).aemeasurable.const_mul (y j)
  exact (Real.measurable_exp.comp_aemeasurable hsum).aestronglyMeasurable

/-- Splitting off the leading coordinate $y_0$ when $\psi_0 \equiv 1$:
$a(\mathbf{x}; (y_0, \mathbf{y}_{-1})) = \exp(y_0)\,a(\mathbf{x}; (0, \mathbf{y}_{-1}))$. -/
theorem lognormalDiffusivity_cons_of_zero_eq_one {ψ : Fin (s + 1) → (Fin d → ℝ) → ℝ}
    (hψ0 : ∀ x, ψ 0 x = 1) (y₀ : ℝ) (yRest : Fin s → ℝ) (x : Fin d → ℝ) :
    lognormalDiffusivity ψ (Fin.cons y₀ yRest) x =
      Real.exp y₀ * lognormalDiffusivity ψ (Fin.cons 0 yRest) x := by
  simp only [lognormalDiffusivity_def, Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, hψ0,
    mul_one, zero_add, Real.exp_add]

/-- Pathwise positive lower bound $\exp(-\sum_j |y_j| b_j) \le a(\mathbf{x}; \mathbf{y})$ when
$|\psi_j(\mathbf{x})| \le b_j$ on $\mathcal{D}$. -/
theorem lognormalDiffusivity_lower_bound {ψ : Fin s → (Fin d → ℝ) → ℝ} {b : Fin s → ℝ}
    (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j) (y : Fin s → ℝ)
    {x : Fin d → ℝ} (hx : x ∈ D) :
    Real.exp (-∑ j : Fin s, |y j| * b j) ≤ lognormalDiffusivity ψ y x := by
  rw [lognormalDiffusivity_def, Real.exp_le_exp, ← sum_neg_distrib]
  refine sum_le_sum fun j _ ↦ ?_
  have habs : |y j * ψ j x| ≤ |y j| * b j := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hψ_bd j x hx) (abs_nonneg _)
  linarith [neg_abs_le (y j * ψ j x)]

/-- Pathwise upper bound $|a(\mathbf{x}; \mathbf{y})| \le \exp(\sum_j |y_j| b_j)$ when
$|\psi_j(\mathbf{x})| \le b_j$ on $\mathcal{D}$. -/
theorem lognormalDiffusivity_upper_bound {ψ : Fin s → (Fin d → ℝ) → ℝ} {b : Fin s → ℝ}
    (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j) (y : Fin s → ℝ)
    {x : Fin d → ℝ} (hx : x ∈ D) :
    |lognormalDiffusivity ψ y x| ≤ Real.exp (∑ j : Fin s, |y j| * b j) := by
  rw [lognormalDiffusivity_def, abs_of_pos (Real.exp_pos _), Real.exp_le_exp]
  refine sum_le_sum fun j _ ↦ ?_
  calc y j * ψ j x ≤ |y j * ψ j x| := le_abs_self _
    _ = |y j| * |ψ j x| := abs_mul _ _
    _ ≤ |y j| * b j := mul_le_mul_of_nonneg_left (hψ_bd j x hx) (abs_nonneg _)

/-- Pathwise Lax--Milgram weak solution $u(\mathbf{y}) \in V$ for the lognormal diffusivity
$a(\mathbf{x}; \mathbf{y})$. -/
@[expose]
def lognormalWeakSolution
    (hD : MeasurableSet D)
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖)
    {ψ : Fin s → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin s → ℝ} (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (y : Fin s → ℝ) (F : StrongDual ℝ V) : V :=
  ellipticWeakSolution grad hgrad (lognormalDiffusivity ψ y)
    (aestronglyMeasurable_lognormalDiffusivity hψ_meas y)
    (Real.exp_pos _)
    ((ae_restrict_mem hD).mono fun _ hx ↦ lognormalDiffusivity_lower_bound hψ_bd y hx)
    ((ae_restrict_mem hD).mono fun _ hx ↦ lognormalDiffusivity_upper_bound hψ_bd y hx)
    F

/-- Exact $y_1$-factorization of the weak solution and linear quantity of interest $Q$:
$Q(u(y_0, \mathbf{y}_{-1})) = e^{-y_0}\,Q(u(0, \mathbf{y}_{-1}))$ when $\psi_0 \equiv 1$. -/
theorem qoi_lognormalWeakSolution_cons
    (hD : MeasurableSet D)
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖)
    {ψ : Fin (s + 1) → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin (s + 1) → ℝ} (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (hψ0 : ∀ x, ψ 0 x = 1) (Q : V →ₗ[ℝ] ℝ) (y₀ : ℝ) (yRest : Fin s → ℝ)
    (F : StrongDual ℝ V) :
    Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd (Fin.cons y₀ yRest) F) =
      Real.exp (-y₀) *
        Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd (Fin.cons 0 yRest) F) := by
  have ha_eq : lognormalDiffusivity ψ (Fin.cons y₀ yRest) =
      fun x ↦ Real.exp y₀ * lognormalDiffusivity ψ (Fin.cons 0 yRest) x :=
    funext (lognormalDiffusivity_cons_of_zero_eq_one hψ0 y₀ yRest)
  have hmeas0 := aestronglyMeasurable_lognormalDiffusivity hψ_meas (Fin.cons 0 yRest)
  have hmeas_smul : AEStronglyMeasurable
      (fun x ↦ Real.exp y₀ * lognormalDiffusivity ψ (Fin.cons 0 yRest) x)
      (volume.restrict D) :=
    hmeas0.const_mul _
  have hsol_eq :
      lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd (Fin.cons y₀ yRest) F =
        (Real.exp y₀)⁻¹ •
          lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd (Fin.cons 0 yRest) F := by
    calc lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd (Fin.cons y₀ yRest) F
        = ellipticWeakSolution grad hgrad
            (fun x ↦ Real.exp y₀ * lognormalDiffusivity ψ (Fin.cons 0 yRest) x)
            hmeas_smul (mul_pos (Real.exp_pos y₀) (Real.exp_pos _))
            ((ae_restrict_mem hD).mono fun _ hx ↦ mul_le_mul_of_nonneg_left
              (lognormalDiffusivity_lower_bound hψ_bd (Fin.cons 0 yRest) hx)
              (Real.exp_pos y₀).le)
            ((ae_restrict_mem hD).mono fun _ hx ↦ by
              rw [abs_mul, abs_of_pos (Real.exp_pos y₀)]
              exact mul_le_mul_of_nonneg_left
                (lognormalDiffusivity_upper_bound hψ_bd (Fin.cons 0 yRest) hx)
                (Real.exp_pos y₀).le)
            F := ellipticWeakSolution_congr_ae grad hgrad _ hmeas_smul _ _ _ _ _ _
              (ae_of_all _ fun x ↦ congrFun ha_eq x) F
      _ = (Real.exp y₀)⁻¹ •
            lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd (Fin.cons 0 yRest) F :=
          ellipticWeakSolution_smul grad hgrad _ hmeas0 (Real.exp_pos _) _ _
            (Real.exp_pos y₀) hmeas_smul _ _ F
  rw [hsol_eq, map_smul, smul_eq_mul, Real.exp_neg]

/-- Exact Gaussian $y_1$-marginalization identity:
$\mathbb{E}_{\varphi}[Q(u(\mathbf{y}))] =
e^{1/2}\,\mathbb{E}_{\varphi_{-1}}[\tilde{Q}(\mathbf{y}_{-1})]$. -/
theorem integral_qoi_lognormalWeakSolution_eq
    (hD : MeasurableSet D)
    (grad : V →L[ℝ] Lp (EuclideanSpace ℝ (Fin d)) 2 (volume.restrict D))
    (hgrad : ∀ v : V, ‖grad v‖ = ‖v‖)
    {ψ : Fin (s + 1) → (Fin d → ℝ) → ℝ}
    (hψ_meas : ∀ j, AEStronglyMeasurable (ψ j) (volume.restrict D))
    {b : Fin (s + 1) → ℝ} (hψ_bd : ∀ j (x : Fin d → ℝ), x ∈ D → |ψ j x| ≤ b j)
    (hψ0 : ∀ x, ψ 0 x = 1) (Q : V →ₗ[ℝ] ℝ) (F : StrongDual ℝ V) :
    ∫ y : Fin (s + 1) → ℝ,
        Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd y F)
        ∂QMC.stdGaussianPi (s + 1) =
      Real.exp (1 / 2) * ∫ yRest : Fin s → ℝ,
        Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd (Fin.cons 0 yRest) F)
        ∂QMC.stdGaussianPi s := by
  have hpi : QMC.stdGaussianPi (s + 1) =
      (Measure.pi fun _ : Fin (s + 1) ↦ gaussianReal 0 1) := rfl
  have hmp := measurePreserving_piFinSuccAbove
    (fun _ : Fin (s + 1) ↦ gaussianReal 0 1) 0
  have hcomp := hmp.integral_comp' (fun p : ℝ × (Fin s → ℝ) ↦
    Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd (Fin.cons p.1 p.2) F))
  have hlhs_eq :
      (∫ y : Fin (s + 1) → ℝ,
        Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd
          (Fin.cons (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0 y).1
            (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0 y).2) F)
        ∂Measure.pi fun _ : Fin (s + 1) ↦ gaussianReal 0 1) =
      ∫ y : Fin (s + 1) → ℝ,
        Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd y F)
        ∂Measure.pi fun _ : Fin (s + 1) ↦ gaussianReal 0 1 := by
    refine integral_congr_ae (ae_of_all _ fun y ↦ ?_)
    have hcons : Fin.cons
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0 y).1
        (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (s + 1) ↦ ℝ) 0 y).2 = y := by
      ext i
      refine Fin.cases ?_ ?_ i
      · simp [MeasurableEquiv.piFinSuccAbove]
      · intro j; simp [MeasurableEquiv.piFinSuccAbove, Fin.tail]
    dsimp only
    rw [hcons]
  rw [hpi, ← hlhs_eq, hcomp]
  have h1d : ∫ y₀ : ℝ, Real.exp (-y₀) ∂gaussianReal 0 1 = Real.exp (1 / 2) := by
    have h := TauCeti.Probability.setIntegral_exp_mul_gaussianReal 0 1 (-1) univ
    simp only [Measure.restrict_univ, neg_one_mul, zero_mul, NNReal.coe_one, one_mul,
      neg_sq, zero_add] at h
    have hprob : (gaussianReal (-1) 1).real univ = 1 := by
      rw [Measure.real, measure_univ, ENNReal.toReal_one]
    rw [h, hprob, mul_one]
    congr 1; norm_num
  have hprod_fn :
      (fun p : ℝ × (Fin s → ℝ) ↦
        Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd (Fin.cons p.1 p.2) F)) =
      fun p : ℝ × (Fin s → ℝ) ↦
        Real.exp (-p.1) *
          Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd (Fin.cons 0 p.2) F) :=
    funext fun p ↦ qoi_lognormalWeakSolution_cons hD grad hgrad hψ_meas hψ_bd hψ0 Q p.1 p.2 F
  have hpis : (Measure.pi fun _ : Fin s ↦ gaussianReal 0 1) = QMC.stdGaussianPi s := rfl
  rw [hprod_fn, hpis, integral_prod_mul (fun y₀ : ℝ ↦ Real.exp (-y₀))
    (fun yRest : Fin s → ℝ ↦
      Q (lognormalWeakSolution hD grad hgrad hψ_meas hψ_bd (Fin.cons 0 yRest) F)), h1d]

end LognormalKL

/-! ### Multi-Index Derivative Recursion and Unit-Cube Boundary Growth -/

section ParametricRegularity

private lemma prod_le_prod_of_nonneg {ι : Type*} (s : Finset ι) {f g : ι → ℝ}
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
        (fun i hi ↦ hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi ↦ hf i (Finset.mem_insert_of_mem hi))
      ((hf a (Finset.mem_insert_self a s)).trans (hfg a (Finset.mem_insert_self a s)))

/-- Combinatorial identity $\sum_{k=1}^m \binom{m}{k} (m - k)! (\log 2)^k \le m!$ for $m \ge 1$,
arising from the truncated exponential series
$\sum_{k=1}^m (\log 2)^k / k! \le e^{\log 2} - 1 = 1$. -/
theorem sum_choose_mul_factorial_mul_logTwo_pow_le {m : ℕ} (hm : 1 ≤ m) :
    ∑ k ∈ Finset.Icc 1 m,
      (m.choose k : ℝ) * ((m - k).factorial : ℝ) * (Real.log 2) ^ k ≤
        (m.factorial : ℝ) := by
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hterm : ∀ k ∈ Finset.Icc 1 m,
      (m.choose k : ℝ) * ((m - k).factorial : ℝ) * (Real.log 2) ^ k =
        (m.factorial : ℝ) * ((Real.log 2) ^ k / (k.factorial : ℝ)) := fun k hk ↦ by
    have hkm : k ≤ m := (Finset.mem_Icc.mp hk).2
    have hch : (m.choose k : ℝ) * (k.factorial : ℝ) * ((m - k).factorial : ℝ) =
        (m.factorial : ℝ) := by
      exact_mod_cast Nat.choose_mul_factorial_mul_factorial hkm
    have hk_ne : (k.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hk_ne]
    nlinarith [pow_nonneg hlog_pos.le k]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
  have hsum_le : ∑ k ∈ Finset.Icc 1 m, (Real.log 2) ^ k / (k.factorial : ℝ) ≤ 1 := by
    have hico_eq : Finset.Ico 1 (m + 1) = Finset.Icc 1 m := by
      ext k; simp only [Finset.mem_Ico, Finset.mem_Icc]; omega
    have hsplit : ∑ k ∈ Finset.range (m + 1), (Real.log 2) ^ k / (k.factorial : ℝ) =
        1 + ∑ k ∈ Finset.Icc 1 m, (Real.log 2) ^ k / (k.factorial : ℝ) := by
      rw [Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot (by omega : 0 < m + 1), hico_eq]
      simp
    have hexp := Real.sum_le_exp_of_nonneg hlog_pos.le (m + 1)
    rw [Real.exp_log zero_lt_two] at hexp
    linarith
  exact mul_le_of_le_one_right (Nat.cast_nonneg _) hsum_le

/-- Multi-index inductive bound for lognormal PDE parametric derivatives: if $D(\mathfrak{u}) \ge 0$
satisfies the Leibniz recursion
$D(\mathfrak{u}) \le \sum_{\emptyset \neq \mathfrak{v} \subseteq \mathfrak{u}}
(\prod_{j \in \mathfrak{v}} b_j)\,D(\mathfrak{u} \setminus \mathfrak{v})$ for
$\mathfrak{u} \neq \emptyset$, then
$D(\mathfrak{u}) \le \frac{|\mathfrak{u}|!}{(\log 2)^{|\mathfrak{u}|}}
(\prod_{j \in \mathfrak{u}} b_j)\,D(\emptyset)$. -/
theorem factorial_logTwo_bound_of_submultiplicative_rec {s : ℕ}
    {D : Finset (Fin s) → ℝ} {b : Fin s → ℝ}
    (hD0 : 0 ≤ D ∅) (hb : ∀ j, 0 ≤ b j)
    (hrec : ∀ u : Finset (Fin s), u.Nonempty →
      D u ≤ ∑ v ∈ u.powerset.erase ∅, (∏ j ∈ v, b j) * D (u \ v))
    (u : Finset (Fin s)) :
    D u ≤ ((u.card.factorial : ℝ) / (Real.log 2) ^ u.card) *
      (∏ j ∈ u, b j) * D ∅ := by
  classical
  have hlog_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  induction hn : u.card using Nat.strong_induction_on generalizing u with
  | ind n ih =>
    rcases u.eq_empty_or_nonempty with rfl | hu
    · rw [Finset.card_empty] at hn; subst hn; simp
    · have hn_pos : 1 ≤ n := by rw [← hn]; exact Finset.card_pos.mpr hu
      have h_ih_term : ∀ v ∈ u.powerset.erase ∅,
          (∏ j ∈ v, b j) * D (u \ v) ≤
            (((u \ v).card.factorial : ℝ) / (Real.log 2) ^ (u \ v).card) *
              (∏ j ∈ u, b j) * D ∅ := fun v hv ↦ by
        have hv_sub : v ⊆ u := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hv)
        have hv_ne : v ≠ ∅ := (Finset.mem_erase.mp hv).1
        have hv_pos : 0 < v.card := Finset.card_pos.mpr (Finset.nonempty_iff_ne_empty.mpr hv_ne)
        have hcard_lt : (u \ v).card < n := by
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hv_sub, ← hn]; omega
        have hprod_split : (∏ j ∈ v, b j) * (∏ j ∈ u \ v, b j) = ∏ j ∈ u, b j := by
          rw [mul_comm]; exact Finset.prod_sdiff hv_sub
        calc (∏ j ∈ v, b j) * D (u \ v)
            ≤ (∏ j ∈ v, b j) *
                ((((u \ v).card.factorial : ℝ) / (Real.log 2) ^ (u \ v).card) *
                  (∏ j ∈ u \ v, b j) * D ∅) :=
              mul_le_mul_of_nonneg_left (ih (u \ v).card hcard_lt (u \ v) rfl)
                (Finset.prod_nonneg fun j _ ↦ hb j)
          _ = (((u \ v).card.factorial : ℝ) / (Real.log 2) ^ (u \ v).card) *
                ((∏ j ∈ v, b j) * (∏ j ∈ u \ v, b j)) * D ∅ := by ring
          _ = (((u \ v).card.factorial : ℝ) / (Real.log 2) ^ (u \ v).card) *
                (∏ j ∈ u, b j) * D ∅ := by rw [hprod_split]
      have hgroup :
          ∑ v ∈ u.powerset.erase ∅,
              (((u \ v).card.factorial : ℝ) / (Real.log 2) ^ (u \ v).card) =
            ∑ k ∈ Finset.Icc 1 n,
              (n.choose k : ℝ) * (((n - k).factorial : ℝ) / (Real.log 2) ^ (n - k)) := by
        have hbij :
            ∑ v ∈ u.powerset.erase ∅,
                (((u \ v).card.factorial : ℝ) / (Real.log 2) ^ (u \ v).card) =
              ∑ k ∈ Finset.Icc 1 n,
                ∑ v ∈ (u.powerset.erase ∅).filter (fun v ↦ v.card = k),
                  (((u \ v).card.factorial : ℝ) / (Real.log 2) ^ (u \ v).card) := by
          rw [← Finset.sum_fiberwise_of_maps_to (g := Finset.card)]
          intro v hv
          have hv_sub : v ⊆ u := Finset.mem_powerset.mp (Finset.mem_of_mem_erase hv)
          have hv_ne : v ≠ ∅ := (Finset.mem_erase.mp hv).1
          rw [Finset.mem_Icc]
          exact ⟨Finset.one_le_card.mpr (Finset.nonempty_iff_ne_empty.mpr hv_ne),
            hn ▸ Finset.card_le_card hv_sub⟩
        rw [hbij]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        have hk1 : 1 ≤ k := (Finset.mem_Icc.mp hk).1
        have hflt : (u.powerset.erase ∅).filter (fun v ↦ v.card = k) = u.powersetCard k := by
          ext v
          rw [Finset.mem_filter, Finset.mem_erase, Finset.mem_powerset, Finset.mem_powersetCard]
          refine ⟨fun ⟨⟨_, hsub⟩, hcard⟩ ↦ ⟨hsub, hcard⟩, fun ⟨hsub, hcard⟩ ↦ ⟨⟨?_, hsub⟩, hcard⟩⟩
          intro hve; subst hve; simp at hcard; omega
        rw [hflt]
        have hconst : ∀ v ∈ u.powersetCard k,
            (((u \ v).card.factorial : ℝ) / (Real.log 2) ^ (u \ v).card) =
              (((n - k).factorial : ℝ) / (Real.log 2) ^ (n - k)) := fun v hv ↦ by
          obtain ⟨hsub, hcard⟩ := Finset.mem_powersetCard.mp hv
          rw [Finset.card_sdiff, Finset.inter_eq_left.mpr hsub, hn, hcard]
        rw [Finset.sum_congr rfl hconst, Finset.sum_const, Finset.card_powersetCard, hn,
          nsmul_eq_mul]
      have hfact_bound :
          ∑ k ∈ Finset.Icc 1 n,
              (n.choose k : ℝ) * (((n - k).factorial : ℝ) / (Real.log 2) ^ (n - k)) ≤
            (n.factorial : ℝ) / (Real.log 2) ^ n := by
        rw [le_div_iff₀ (pow_pos hlog_pos n), Finset.sum_mul]
        have hrew : ∀ k ∈ Finset.Icc 1 n,
            (n.choose k : ℝ) * (((n - k).factorial : ℝ) / (Real.log 2) ^ (n - k)) *
                (Real.log 2) ^ n =
              (n.choose k : ℝ) * ((n - k).factorial : ℝ) * (Real.log 2) ^ k := fun k hk ↦ by
          have hkm : k ≤ n := (Finset.mem_Icc.mp hk).2
          have hpow : (Real.log 2) ^ n = (Real.log 2) ^ (n - k) * (Real.log 2) ^ k := by
            rw [← pow_add, Nat.sub_add_cancel hkm]
          have hne : (Real.log 2) ^ (n - k) ≠ 0 := pow_ne_zero _ hlog_pos.ne'
          rw [hpow]
          field_simp [hne]
        rw [Finset.sum_congr rfl hrew]
        exact sum_choose_mul_factorial_mul_logTwo_pow_le hn_pos
      have h_end :
          ((n.factorial : ℝ) / (Real.log 2) ^ n) * ((∏ j ∈ u, b j) * D ∅) =
            ((n.factorial : ℝ) / (Real.log 2) ^ n * ∏ j ∈ u, b j) * D ∅ := by
        ring
      have hcalc : D u ≤ ((n.factorial : ℝ) / (Real.log 2) ^ n) * ((∏ j ∈ u, b j) * D ∅) := by
        calc D u
            ≤ ∑ v ∈ u.powerset.erase ∅, (∏ j ∈ v, b j) * D (u \ v) := hrec u hu
          _ ≤ ∑ v ∈ u.powerset.erase ∅,
                ((((u \ v).card.factorial : ℝ) / (Real.log 2) ^ (u \ v).card) *
                  (∏ j ∈ u, b j) * D ∅) := Finset.sum_le_sum h_ih_term
          _ = (∑ v ∈ u.powerset.erase ∅,
                (((u \ v).card.factorial : ℝ) / (Real.log 2) ^ (u \ v).card)) *
                ((∏ j ∈ u, b j) * D ∅) := by
              simp_rw [mul_assoc]
              rw [← Finset.sum_mul]
          _ ≤ ((n.factorial : ℝ) / (Real.log 2) ^ n) * ((∏ j ∈ u, b j) * D ∅) :=
              mul_le_mul_of_nonneg_right (by rw [hgroup]; exact hfact_bound)
                (mul_nonneg (Finset.prod_nonneg fun j _ ↦ hb j) hD0)
      exact hcalc.trans_eq h_end

/-- Owen-type unit-cube mixed derivative bound under the standard Gaussian inverse-CDF map
$\mathbf{y} = \Phi^{-1}(\mathbf{t})$ on $(0, 1)^s$: combining
$|\partial^{\mathfrak{u}}(Q - Q_h)(\mathbf{y})| \le M_{\mathfrak{u}} \prod_{j=1}^s e^{b_j |y_j|}$
with $|\partial_j \Phi^{-1}(t_j)| \le \sqrt{2\pi e}\min(t_j, 1 - t_j)^{-1}$ and
$e^{b_j |\Phi^{-1}(t_j)|} \le e^{b_j^2/(2\delta)} \min(t_j, 1 - t_j)^{-\delta}$ yields
$|\partial^{\mathfrak{u}}(Q - Q_h)(\Phi^{-1}(\mathbf{t}))| \prod_{j \in \mathfrak{u}}
|\partial_j \Phi^{-1}(t_j)| \le C_{s, \delta} \prod_{j=1}^s
\min(t_j, 1 - t_j)^{-\mathbb{I}_{j \in \mathfrak{u}} - \delta}$. -/
theorem unitCube_mixedDeriv_sub_bound {s : ℕ} {dQ : (Fin s → ℝ) → ℝ}
    {b : Fin s → ℝ} (hb : ∀ j, 0 ≤ b j) {M : ℝ} (hM : 0 ≤ M)
    {δ : ℝ} (hδ : 0 < δ) (u : Finset (Fin s))
    (hdQ : ∀ y : Fin s → ℝ, |dQ y| ≤ M * ∏ j : Fin s, Real.exp (b j * |y j|))
    {t : Fin s → ℝ} (ht : ∀ j : Fin s, t j ∈ Ioo (0 : ℝ) 1) :
    |dQ (QMC.gaussianQuantileVec (fun _ ↦ 1) t)| *
        (∏ j ∈ u, |deriv (fun r ↦ (gaussianReal 0 1).quantile r) (t j)|) ≤
      (M * (∏ j : Fin s, Real.exp (b j ^ 2 / (2 * δ))) *
          (Real.sqrt (2 * Real.pi * Real.exp 1)) ^ u.card) *
        ∏ j : Fin s, (min (t j) (1 - t j)) ^ (-(if j ∈ u then (1 : ℝ) else 0) - δ) := by
  have hmin_pos : ∀ j : Fin s, 0 < min (t j) (1 - t j) := fun j ↦
    lt_min (ht j).1 (sub_pos.mpr (ht j).2)
  have hq_eq : ∀ j : Fin s,
      QMC.gaussianQuantileVec (fun _ ↦ 1) t j = (gaussianReal 0 1).quantile (t j) := fun j ↦ by
    simp [QMC.gaussianQuantileVec_apply]
  have hexp_prod :
      ∏ j : Fin s, Real.exp (b j * |QMC.gaussianQuantileVec (fun _ ↦ 1) t j|) ≤
        (∏ j : Fin s, Real.exp (b j ^ 2 / (2 * δ))) *
          (∏ j : Fin s, (min (t j) (1 - t j)) ^ (-δ)) := by
    rw [← Finset.prod_mul_distrib]
    refine prod_le_prod_of_nonneg Finset.univ (fun j _ ↦ (Real.exp_pos _).le) fun j _ ↦ ?_
    rw [hq_eq j]
    exact QMC.exp_mul_abs_quantile_gaussianReal_zero_one_le (hb j) hδ (ht j)
  have hderiv_at : ∀ j : Fin s,
      |deriv (fun r ↦ (gaussianReal 0 1).quantile r) (t j)| ≤
        Real.sqrt (2 * Real.pi * Real.exp 1) * (min (t j) (1 - t j)) ^ (-1 : ℝ) := fun j ↦ by
    rw [(QMC.hasDerivAt_quantile_gaussianReal_zero_one (ht j)).deriv,
      abs_of_pos (inv_pos.mpr (gaussianPDFReal_pos 0 1 _ one_ne_zero)), Real.rpow_neg_one]
    exact QMC.abs_deriv_quantile_gaussianReal_zero_one_le (ht j)
  have hderiv_prod :
      ∏ j ∈ u, |deriv (fun r ↦ (gaussianReal 0 1).quantile r) (t j)| ≤
        (Real.sqrt (2 * Real.pi * Real.exp 1)) ^ u.card *
          ∏ j : Fin s, (min (t j) (1 - t j)) ^ (-(if j ∈ u then (1 : ℝ) else 0)) := by
    have h1 : ∏ j ∈ u, |deriv (fun r ↦ (gaussianReal 0 1).quantile r) (t j)| ≤
        ∏ j ∈ u, Real.sqrt (2 * Real.pi * Real.exp 1) * (min (t j) (1 - t j)) ^ (-1 : ℝ) :=
      prod_le_prod_of_nonneg u (fun _ _ ↦ abs_nonneg _) fun j _ ↦ hderiv_at j
    rw [Finset.prod_mul_distrib, Finset.prod_const] at h1
    refine h1.trans_eq ?_
    congr 1
    rw [← Finset.prod_subset (Finset.subset_univ u)]
    · refine Finset.prod_congr rfl fun j hj ↦ ?_
      simp [hj]
    · intro j _ hju
      simp [hju]
  have hrpow_combine :
      (∏ j : Fin s, (min (t j) (1 - t j)) ^ (-(if j ∈ u then (1 : ℝ) else 0))) *
        (∏ j : Fin s, (min (t j) (1 - t j)) ^ (-δ)) =
      ∏ j : Fin s, (min (t j) (1 - t j)) ^ (-(if j ∈ u then (1 : ℝ) else 0) - δ) := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [← Real.rpow_add (hmin_pos j)]
    rfl
  calc |dQ (QMC.gaussianQuantileVec (fun _ ↦ 1) t)| *
          (∏ j ∈ u, |deriv (fun r ↦ (gaussianReal 0 1).quantile r) (t j)|)
      ≤ (M * ∏ j : Fin s, Real.exp (b j * |QMC.gaussianQuantileVec (fun _ ↦ 1) t j|)) *
          ((Real.sqrt (2 * Real.pi * Real.exp 1)) ^ u.card *
            ∏ j : Fin s, (min (t j) (1 - t j)) ^ (-(if j ∈ u then (1 : ℝ) else 0))) :=
        mul_le_mul (hdQ _) hderiv_prod (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _)
          (mul_nonneg hM (Finset.prod_nonneg fun _ _ ↦ (Real.exp_pos _).le))
    _ ≤ (M * ((∏ j : Fin s, Real.exp (b j ^ 2 / (2 * δ))) *
            (∏ j : Fin s, (min (t j) (1 - t j)) ^ (-δ)))) *
          ((Real.sqrt (2 * Real.pi * Real.exp 1)) ^ u.card *
            ∏ j : Fin s, (min (t j) (1 - t j)) ^ (-(if j ∈ u then (1 : ℝ) else 0))) := by
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left hexp_prod hM) ?_
        exact mul_nonneg (pow_nonneg (Real.sqrt_nonneg _) _)
          (Finset.prod_nonneg fun j _ ↦ Real.rpow_nonneg (hmin_pos j).le _)
    _ = (M * (∏ j : Fin s, Real.exp (b j ^ 2 / (2 * δ))) *
          (Real.sqrt (2 * Real.pi * Real.exp 1)) ^ u.card) *
          ((∏ j : Fin s, (min (t j) (1 - t j)) ^ (-(if j ∈ u then (1 : ℝ) else 0))) *
            (∏ j : Fin s, (min (t j) (1 - t j)) ^ (-δ))) := by ring
    _ = (M * (∏ j : Fin s, Real.exp (b j ^ 2 / (2 * δ))) *
          (Real.sqrt (2 * Real.pi * Real.exp 1)) ^ u.card) *
          ∏ j : Fin s, (min (t j) (1 - t j)) ^ (-(if j ∈ u then (1 : ℝ) else 0) - δ) := by
        rw [hrpow_combine]
end ParametricRegularity

/-! ### Optimal Mesh Function and Deterministic Adaptive Hierarchy Work Scaling -/

section AdaptiveMeshHierarchy

variable {d : ℕ} {D : Set (Fin d → ℝ)}

/-- Sample-dependent optimal mesh-size function
$h^*(\mathbf{x}; \mathbf{y}) = \mathrm{TOL}_{\mathrm{bias}}^{1/p}
\rho(\mathbf{x}; \mathbf{y})^{-1/(p+d)} / Z_\rho^{1/p}$. -/
@[expose]
def optimalMeshFunction (tol p dReal Zρ : ℝ) (ρ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  tol ^ (1 / p) * (ρ x ^ (-(1 / (p + dReal))) / Zρ ^ (1 / p))

/-- Defining formula for `optimalMeshFunction`. -/
lemma optimalMeshFunction_def (tol p dReal Zρ : ℝ) (ρ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    optimalMeshFunction tol p dReal Zρ ρ x =
      tol ^ (1 / p) * (ρ x ^ (-(1 / (p + dReal))) / Zρ ^ (1 / p)) := rfl

/-- Sample-dependent bias equidistribution identity for $h^*$:
$\int_{\mathcal{D}} \rho(\mathbf{x}; \mathbf{y}) h^*(\mathbf{x}; \mathbf{y})^p\,\mathrm{d}\mathbf{x}
= \mathrm{TOL}_{\mathrm{bias}} \frac{\int_{\mathcal{D}}
\rho(\mathbf{x}; \mathbf{y})^{d/(p+d)}\,\mathrm{d}\mathbf{x}}{Z_\rho}$. -/
theorem integral_rho_mul_optimalMeshFunction_rpow_eq
    (hD : MeasurableSet D) {tol p dReal Zρ : ℝ} (htol : 0 ≤ tol) (hp : 0 < p) (hd : 0 < dReal)
    (hZ : 0 < Zρ) {ρ : (Fin d → ℝ) → ℝ} (hρ_pos : ∀ x ∈ D, 0 < ρ x) :
    ∫ x in D, ρ x * (optimalMeshFunction tol p dReal Zρ ρ x) ^ p =
      tol * ((∫ x in D, ρ x ^ (dReal / (p + dReal))) / Zρ) := by
  have hpd : 0 < p + dReal := add_pos hp hd
  have hpointwise : ∀ x ∈ D,
      ρ x * (optimalMeshFunction tol p dReal Zρ ρ x) ^ p =
        (tol / Zρ) * ρ x ^ (dReal / (p + dReal)) := fun x hx ↦ by
    have hρx := hρ_pos x hx
    rw [optimalMeshFunction_def,
      Real.mul_rpow (Real.rpow_nonneg htol _)
        (div_nonneg (Real.rpow_nonneg hρx.le _) (Real.rpow_nonneg hZ.le _)),
      Real.div_rpow (Real.rpow_nonneg hρx.le _) (Real.rpow_nonneg hZ.le _),
      ← Real.rpow_mul htol, ← Real.rpow_mul hρx.le, ← Real.rpow_mul hZ.le,
      one_div_mul_cancel hp.ne', Real.rpow_one, Real.rpow_one]
    have hexp : 1 + -(1 / (p + dReal)) * p = dReal / (p + dReal) := by
      field_simp [hpd.ne']; ring
    calc ρ x * (tol * (ρ x ^ (-(1 / (p + dReal)) * p) / Zρ))
        = (tol / Zρ) * (ρ x ^ (1 : ℝ) * ρ x ^ (-(1 / (p + dReal)) * p)) := by
          rw [Real.rpow_one]; ring
      _ = (tol / Zρ) * ρ x ^ (1 + -(1 / (p + dReal)) * p) := by
          rw [← Real.rpow_add hρx]
      _ = (tol / Zρ) * ρ x ^ (dReal / (p + dReal)) := by rw [hexp]
  have hcongr : (∫ x in D, ρ x * (optimalMeshFunction tol p dReal Zρ ρ x) ^ p) =
      ∫ x in D, (tol / Zρ) * ρ x ^ (dReal / (p + dReal)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hD] with x hx
    exact hpointwise x hx
  rw [hcongr, integral_const_mul]
  ring

/-- Deterministic $h$-adaptive mesh-size function on level $k$:
$h_k(\mathbf{x}) = \mathrm{TOL}_k^{1/p} \rho_0(\mathbf{x})^{-1/(p+d)} /
(\int_{\mathcal{D}} \rho_0(\mathbf{x})^{d/(p+d)}\,\mathrm{d}\mathbf{x})^{1/p}$. -/
@[expose]
def adaptiveMeshFunction (tolk p dReal Z₀ : ℝ) (ρ₀ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) : ℝ :=
  optimalMeshFunction tolk p dReal Z₀ ρ₀ x

/-- Defining formula for `adaptiveMeshFunction`. -/
lemma adaptiveMeshFunction_def (tolk p dReal Z₀ : ℝ) (ρ₀ : (Fin d → ℝ) → ℝ) (x : Fin d → ℝ) :
    adaptiveMeshFunction tolk p dReal Z₀ ρ₀ x =
      tolk ^ (1 / p) * (ρ₀ x ^ (-(1 / (p + dReal))) / Z₀ ^ (1 / p)) := rfl

/-- Work-per-sample scaling law on the deterministic adaptive mesh $h_k$:
$C_k = \int_{\mathcal{D}} h_k(\mathbf{x})^{-d}\,\mathrm{d}\mathbf{x} =
\mathrm{TOL}_k^{-d/p}
(\int_{\mathcal{D}} \rho_0(\mathbf{x})^{d/(p+d)}\,\mathrm{d}\mathbf{x})^{(p+d)/p}$. -/
theorem integral_adaptiveMeshFunction_rpow_neg_eq
    (hD : MeasurableSet D) {tolk p dReal : ℝ} (htolk : 0 < tolk) (hp : 0 < p)
    {ρ₀ : (Fin d → ℝ) → ℝ} (hρ₀_pos : ∀ x ∈ D, 0 < ρ₀ x)
    (hZ₀ : 0 < ∫ x in D, ρ₀ x ^ (dReal / (p + dReal))) :
    let Z₀ := ∫ x in D, ρ₀ x ^ (dReal / (p + dReal))
    ∫ x in D, (adaptiveMeshFunction tolk p dReal Z₀ ρ₀ x) ^ (-dReal) =
      tolk ^ (-(dReal / p)) * Z₀ ^ ((p + dReal) / p) := by
  intro Z₀
  have hZ₀' : 0 < Z₀ := hZ₀
  have hpointwise : ∀ x ∈ D,
      (adaptiveMeshFunction tolk p dReal Z₀ ρ₀ x) ^ (-dReal) =
        (tolk ^ (-(dReal / p)) * Z₀ ^ (dReal / p)) * ρ₀ x ^ (dReal / (p + dReal)) :=
    fun x hx ↦ by
      have hρx := hρ₀_pos x hx
      rw [adaptiveMeshFunction_def,
        Real.mul_rpow (Real.rpow_nonneg htolk.le _)
          (div_nonneg (Real.rpow_nonneg hρx.le _) (Real.rpow_nonneg hZ₀'.le _)),
        Real.div_rpow (Real.rpow_nonneg hρx.le _) (Real.rpow_nonneg hZ₀'.le _),
        ← Real.rpow_mul htolk.le, ← Real.rpow_mul hρx.le, ← Real.rpow_mul hZ₀'.le]
      have he1 : 1 / p * (-dReal) = -(dReal / p) := by ring
      have he2 : -(1 / (p + dReal)) * (-dReal) = dReal / (p + dReal) := by ring
      rw [he1, he2, Real.rpow_neg hZ₀'.le, div_inv_eq_mul]
      ring
  have hcongr : (∫ x in D, (adaptiveMeshFunction tolk p dReal Z₀ ρ₀ x) ^ (-dReal)) =
      ∫ x in D, (tolk ^ (-(dReal / p)) * Z₀ ^ (dReal / p)) * ρ₀ x ^ (dReal / (p + dReal)) := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_mem hD] with x hx
    exact hpointwise x hx
  have hZ_def : (∫ x in D, ρ₀ x ^ (dReal / (p + dReal))) = Z₀ := rfl
  have hZ_pow : Z₀ ^ (dReal / p) * Z₀ = Z₀ ^ ((p + dReal) / p) := by
    conv_lhs =>
      arg 2
      rw [← Real.rpow_one Z₀]
    rw [← Real.rpow_add hZ₀']
    congr 1
    field_simp [hp.ne']
    ring
  rw [hcongr, integral_const_mul, hZ_def, mul_assoc, hZ_pow]

end AdaptiveMeshHierarchy

end Papers.arxiv_2508_02925
