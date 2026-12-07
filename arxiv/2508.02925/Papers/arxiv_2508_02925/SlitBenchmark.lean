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

public import PaperLib.NumericalAnalysis.QuasiMonteCarlo.Multilevel
public import Papers.arxiv_2508_02925.MLMCAndMLQMC
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.Prod

/-!
# 2-D Slit Benchmark Domain, Mollified QoI Functional, and Adaptive Rate Advantage

This module formalizes the benchmark problem geometry, goal-oriented quantity of interest (QoI),
and asymptotic work-rate comparison of Section 5 of Beck, Liu, von Schwerin, and Tempone,
*Goal-Oriented Adaptive Finite Element Multilevel Quasi-Monte Carlo* (`arXiv:2508.02925`):

1. **2-D slit domain and target subregion** (`slitDomain`, `slitDomainClosed`,
   `slitNeumannBoundary`, `slitDirichletBoundary`, `slitTargetSubregion`):
   formalizes $\mathcal{D} = (-1, 1) \times (-1, 0)$ (with $\mathrm{vol}(\mathcal{D}) = 2$),
   the homogeneous Neumann slit $[-1, 0] \times \{0\}$, the Dirichlet boundary
   $\partial\mathcal{D}_1 = \partial\mathcal{D} \setminus ([-1, 0] \times \{0\})$, and the target
   subregion $[0.25, 0.5] \times [-0.5, -0.25]$ (with area $1/16$).
2. **Normalized 2-D Gaussian mollifier and bounded linear QoI** (`slitGaussianKernel`,
   `integral_slitGaussianKernel_eq_one`, `slitQoIWeight`, `slitQoIWeight_nonneg`,
   `slitQoIWeight_le_one`, `slitQoIFunctional`):
   proves that $\varphi(\mathbf{x}) = \frac{8}{\pi} \exp(-8\|\mathbf{x}\|^2)$ integrates to $1$
   on $\mathbb{R}^2$, shows
   $0 \le (\mathbbm{1}_{[0.25, 0.5] \times [-0.5, -0.25]} * \varphi)(\mathbf{x}) \le 1$,
   and constructs the bounded linear QoI functional
   $Q : L^2(\mathcal{D}) \toL[\mathbb{R}] \mathbb{R}$ of Eq. (65) with operator norm
   $\|Q\| \le \sqrt{2}$.
3. **Uniform vs. adaptive $Q_1$-FEM asymptotic complexity comparison**
   (`slitUniformRates`, `slitAdaptiveRates`, `slitUniformRatesDim`, `slitAdaptiveRatesDim`,
   `isMLQMCAssumptions_slitUniform`, `isMLQMCAssumptions_slitAdaptive`,
   `exists_isMLQMCAssumptions_slitUniform`, `exists_isMLQMCAssumptions_slitAdaptive_two`,
   `exists_isMLQMCAssumptions_slitAdaptive_ge_three`, `slitAdaptive_beats_slitUniform_mlmc`,
   `slitAdaptive_beats_slitUniform_mlqmc`, `slitAdaptive_beats_slitUniform_mlqmc_asymptotic`,
   `slitTable1_twoD_mlqmc_complexity_and_mse`, `slitTable1_threeD_mlqmc_complexity_and_mse`,
   `slitTable1_dD_mlqmc_complexity_and_mse`):
   formalizes the benchmark exponents ($\alpha = 1, \beta = 2, \chi_U = d$ for uniform meshes
   vs.\ $\alpha = 1, \beta = 2, \chi_A = d / 2$ for adaptive meshes with $p = 1$ and
   $\lambda = 2 - \epsilon$),
   verifies `QMC.IsMLQMCAssumptions` with non-vacuous witnesses, and instantiates the full
   randomly shifted (`rpdeMLQMCEstimator`) and Owen-scrambled Sobol'
   (`rpdeScrambledSobolMLQMCEstimator`) MSE + KSSSU complexity theorems on all Table 2 rows
   ($d = 2$, $d = 3$, and general $d \ge 3$).

## Main declarations

- `Papers.arxiv_2508_02925.slitDomain`,
  `Papers.arxiv_2508_02925.slitDomainClosed`,
  `Papers.arxiv_2508_02925.slitNeumannBoundary`,
  `Papers.arxiv_2508_02925.slitDirichletBoundary`,
  `Papers.arxiv_2508_02925.slitTargetSubregion`,
  `Papers.arxiv_2508_02925.volume_real_slitDomain`,
  `Papers.arxiv_2508_02925.volume_real_slitTargetSubregion`
- `Papers.arxiv_2508_02925.slitGaussianKernel`,
  `Papers.arxiv_2508_02925.integral_slitGaussianKernel_eq_one`,
  `Papers.arxiv_2508_02925.slitQoIWeight`,
  `Papers.arxiv_2508_02925.slitQoIWeight_le_one`,
  `Papers.arxiv_2508_02925.slitQoIFunctional`,
  `Papers.arxiv_2508_02925.norm_slitQoIFunctional_le`
- `Papers.arxiv_2508_02925.slitUniformRates`,
  `Papers.arxiv_2508_02925.slitAdaptiveRates`,
  `Papers.arxiv_2508_02925.slitUniformRatesDim`,
  `Papers.arxiv_2508_02925.slitAdaptiveRatesDim`,
  `Papers.arxiv_2508_02925.isMLQMCAssumptions_slitUniform`,
  `Papers.arxiv_2508_02925.isMLQMCAssumptions_slitAdaptive`,
  `Papers.arxiv_2508_02925.exists_isMLQMCAssumptions_slitUniform`,
  `Papers.arxiv_2508_02925.exists_isMLQMCAssumptions_slitAdaptive_two`,
  `Papers.arxiv_2508_02925.exists_isMLQMCAssumptions_slitAdaptive_ge_three`,
  `Papers.arxiv_2508_02925.slitAdaptive_beats_slitUniform_mlmc`,
  `Papers.arxiv_2508_02925.slitAdaptive_beats_slitUniform_mlqmc`,
  `Papers.arxiv_2508_02925.slitAdaptive_beats_slitUniform_mlqmc_asymptotic`,
  `Papers.arxiv_2508_02925.slitTable1_twoD_mlqmc_complexity_and_mse`,
  `Papers.arxiv_2508_02925.slitTable1_threeD_mlqmc_complexity_and_mse`,
  `Papers.arxiv_2508_02925.slitTable1_dD_mlqmc_complexity_and_mse`

## Source correspondence

- `problem_MLQMC.tex`: Section 3.3, Table 2, and Eq. (46).
- `numex_MLQMC.tex`: Section 5.1, Section 5.2 (Eq. (65), Tables 3--4).
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal Topology
open Finset MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2508_02925

/-! ### 2-D Slit Domain, Boundary Partition, and Target QoI Subregion -/

section SlitDomainSetup

/-- Open 2-D slit domain $\mathcal{D} = (-1, 1) \times (-1, 0) \subset \mathbb{R}^2$. -/
def slitDomain : Set (Fin 2 → ℝ) :=
  Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Set.Ioo (-1 : ℝ) 1 else Set.Ioo (-1 : ℝ) 0

/-- Closed 2-D slit domain
$\overline{\mathcal{D}} = [-1, 1] \times [-1, 0] \subset \mathbb{R}^2$. -/
def slitDomainClosed : Set (Fin 2 → ℝ) :=
  Set.univ.pi fun i : Fin 2 ↦ if i = 0 then Set.Icc (-1 : ℝ) 1 else Set.Icc (-1 : ℝ) 0

/-- Homogeneous Neumann slit segment $[-1, 0] \times \{0\} \subset \partial\mathcal{D}$. -/
def slitNeumannBoundary : Set (Fin 2 → ℝ) :=
  {x : Fin 2 → ℝ | x 0 ∈ Set.Icc (-1 : ℝ) 0 ∧ x 1 = 0}

/-- Dirichlet boundary
$\partial\mathcal{D}_1 = \partial\mathcal{D} \setminus ([-1, 0] \times \{0\})$. -/
def slitDirichletBoundary : Set (Fin 2 → ℝ) :=
  frontier slitDomain \ slitNeumannBoundary

/-- Target subregion $[0.25, 0.5] \times [-0.5, -0.25] \subset \mathcal{D}$ for the convolved
quantity of interest in Eq. (65). -/
def slitTargetSubregion : Set (Fin 2 → ℝ) :=
  Set.univ.pi fun i : Fin 2 ↦
    if i = 0 then Set.Icc (1 / 4 : ℝ) (1 / 2) else Set.Icc (-1 / 2 : ℝ) (-1 / 4)

/-- Measurability of `slitDomain`. -/
lemma measurableSet_slitDomain : MeasurableSet slitDomain :=
  MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Ioo

/-- Measurability of `slitTargetSubregion`. -/
lemma measurableSet_slitTargetSubregion : MeasurableSet slitTargetSubregion :=
  MeasurableSet.univ_pi fun i ↦ by fin_cases i <;> exact measurableSet_Icc

/-- The target subregion $[0.25, 0.5] \times [-0.5, -0.25]$ lies strictly inside `slitDomain`. -/
theorem slitTargetSubregion_subset_slitDomain : slitTargetSubregion ⊆ slitDomain := by
  intro x hx
  simp only [slitTargetSubregion, slitDomain, Set.mem_univ_pi] at hx ⊢
  intro i
  fin_cases i
  · have h0 : x 0 ∈ Set.Icc (1 / 4 : ℝ) (1 / 2) := by simpa using hx 0
    simp only [Fin.zero_eta, ↓reduceIte, Set.mem_Ioo]
    exact ⟨by linarith [h0.1], by linarith [h0.2]⟩
  · have h1 : x 1 ∈ Set.Icc (-1 / 2 : ℝ) (-1 / 4) := by simpa using hx 1
    simp only [Fin.mk_one, Fin.isValue, one_ne_zero, ↓reduceIte, Set.mem_Ioo]
    exact ⟨by linarith [h1.1], by linarith [h1.2]⟩

/-- Lebesgue measure of the 2-D slit domain: $\mathrm{vol}(\mathcal{D}) = 2$. -/
theorem volume_real_slitDomain : volume.real slitDomain = 2 := by
  rw [Measure.real, slitDomain, MeasureTheory.volume_pi_pi]
  simp only [Fin.prod_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero, Real.volume_Ioo]
  norm_num

/-- Lebesgue measure of the QoI target subregion:
$\mathrm{vol}([0.25, 0.5] \times [-0.5, -0.25]) = 1 / 16$. -/
theorem volume_real_slitTargetSubregion : volume.real slitTargetSubregion = 1 / 16 := by
  rw [Measure.real, slitTargetSubregion, MeasureTheory.volume_pi_pi]
  simp only [Fin.prod_univ_two, ↓reduceIte, Fin.isValue, one_ne_zero, Real.volume_Icc]
  norm_num

end SlitDomainSetup

/-! ### Normalized 2-D Gaussian Mollifier and Bounded Linear QoI Functional -/

section SlitQoIFunctional

/-- Normalized 2-D Gaussian mollification kernel
$\varphi(\mathbf{x}) = \frac{8}{\pi} \exp(-8 \mathbf{x}^T \mathbf{x})$ of Section 5.2. -/
@[expose]
def slitGaussianKernel (x : Fin 2 → ℝ) : ℝ :=
  (8 / Real.pi) * Real.exp (-8 * (x 0 ^ 2 + x 1 ^ 2))

/-- Defining formula for `slitGaussianKernel`. -/
lemma slitGaussianKernel_def (x : Fin 2 → ℝ) :
    slitGaussianKernel x = (8 / Real.pi) * Real.exp (-8 * (x 0 ^ 2 + x 1 ^ 2)) := rfl

/-- Positivity of `slitGaussianKernel` everywhere on $\mathbb{R}^2$. -/
lemma slitGaussianKernel_pos (x : Fin 2 → ℝ) : 0 < slitGaussianKernel x :=
  mul_pos (div_pos (by norm_num) Real.pi_pos) (Real.exp_pos _)

/-- Continuity of `slitGaussianKernel`. -/
lemma continuous_slitGaussianKernel : Continuous slitGaussianKernel := by
  unfold slitGaussianKernel
  fun_prop

/-- Unit-mass normalization of the 2-D Gaussian kernel on $\mathbb{R}^2$:
$\int_{\mathbb{R}^2} \varphi(\mathbf{x})\,\mathrm{d}\mathbf{x} = 1$. -/
theorem integral_slitGaussianKernel_eq_one :
    ∫ x : Fin 2 → ℝ, slitGaussianKernel x = 1 := by
  let f : Fin 2 → ℝ → ℝ := fun i t ↦
    if i = 0 then (8 / Real.pi) * Real.exp (-8 * t ^ 2) else Real.exp (-8 * t ^ 2)
  have hprod_fn :
      (fun x : Fin 2 → ℝ ↦ slitGaussianKernel x) =
      fun x : Fin 2 → ℝ ↦ ∏ i, f i (x i) := by
    ext x
    rw [slitGaussianKernel_def, Fin.prod_univ_two]
    simp only [f, ↓reduceIte, Fin.isValue, one_ne_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  have hpi : (volume : Measure (Fin 2 → ℝ)) = Measure.pi fun _ : Fin 2 ↦ volume := rfl
  rw [hprod_fn, hpi, MeasureTheory.integral_fintype_prod_eq_prod f, Fin.prod_univ_two]
  simp only [f, ↓reduceIte, Fin.isValue, one_ne_zero, integral_const_mul]
  have h1d : (∫ t : ℝ, Real.exp (-8 * t ^ 2)) = Real.sqrt (Real.pi / 8) := by
    simpa [neg_mul] using integral_gaussian (8 : ℝ)
  rw [h1d, mul_assoc, Real.mul_self_sqrt (div_nonneg Real.pi_pos.le (by norm_num)),
    div_mul_div_cancel₀ Real.pi_pos.ne', div_self (by norm_num)]

/-- Convolved QoI spatial weight function
$w(\mathbf{x}) = (\mathbbm{1}_{[0.25, 0.5] \times [-0.5, -0.25]} * \varphi)(\mathbf{x}) =
\int_{[0.25, 0.5] \times [-0.5, -0.25]} \varphi(\mathbf{x} - \mathbf{z})\,\mathrm{d}\mathbf{z}$
from Eq. (65). -/
@[expose]
def slitQoIWeight (x : Fin 2 → ℝ) : ℝ :=
  ∫ z in slitTargetSubregion, slitGaussianKernel (x - z)

/-- Defining formula for `slitQoIWeight`. -/
lemma slitQoIWeight_def (x : Fin 2 → ℝ) :
    slitQoIWeight x = ∫ z in slitTargetSubregion, slitGaussianKernel (x - z) := rfl

/-- Nonnegativity of `slitQoIWeight`. -/
lemma slitQoIWeight_nonneg (x : Fin 2 → ℝ) : 0 ≤ slitQoIWeight x :=
  setIntegral_nonneg measurableSet_slitTargetSubregion fun _ _ ↦ (slitGaussianKernel_pos _).le

private lemma integrable_slitGaussianKernel : Integrable slitGaussianKernel volume := by
  let f : Fin 2 → ℝ → ℝ := fun i t ↦
    if i = 0 then (8 / Real.pi) * Real.exp (-8 * t ^ 2) else Real.exp (-8 * t ^ 2)
  have hprod_fn : slitGaussianKernel = fun x : Fin 2 → ℝ ↦ ∏ i, f i (x i) := by
    ext x
    rw [slitGaussianKernel_def, Fin.prod_univ_two]
    simp only [f, ↓reduceIte, Fin.isValue, one_ne_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2; ring
  rw [hprod_fn]
  have h0 : Integrable (f 0) volume :=
    (integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 8)).const_mul _
  have h1 : Integrable (f 1) volume :=
    integrable_exp_neg_mul_sq (by norm_num : (0 : ℝ) < 8)
  have hpi : (volume : Measure (Fin 2 → ℝ)) = Measure.pi fun _ : Fin 2 ↦ volume := rfl
  rw [hpi]
  exact Integrable.fintype_prod (f := f) fun i : Fin 2 ↦ by fin_cases i <;> assumption

/-- Upper bound `slitQoIWeight x ≤ 1` for every $\mathbf{x} \in \mathbb{R}^2$. -/
theorem slitQoIWeight_le_one (x : Fin 2 → ℝ) : slitQoIWeight x ≤ 1 := by
  have hint_shift : Integrable (fun z : Fin 2 → ℝ ↦ slitGaussianKernel (x - z)) volume :=
    integrable_slitGaussianKernel.comp_sub_left x
  calc slitQoIWeight x
      = ∫ z in slitTargetSubregion, slitGaussianKernel (x - z) := rfl
    _ ≤ ∫ z : Fin 2 → ℝ, slitGaussianKernel (x - z) :=
        setIntegral_le_integral hint_shift (ae_of_all _ fun _ ↦ (slitGaussianKernel_pos _).le)
    _ = ∫ y : Fin 2 → ℝ, slitGaussianKernel y := integral_sub_left_eq_self _ _ x
    _ = 1 := integral_slitGaussianKernel_eq_one

/-- Boundedness of `slitQoIWeight` on `slitDomain`: $|w(\mathbf{x})| \le 1$. -/
lemma abs_slitQoIWeight_le_one (x : Fin 2 → ℝ) : |slitQoIWeight x| ≤ 1 := by
  rw [abs_of_nonneg (slitQoIWeight_nonneg x)]
  exact slitQoIWeight_le_one x

private lemma isFiniteMeasure_restrict_slitTargetSubregion :
    IsFiniteMeasure (volume.restrict slitTargetSubregion) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  have hvol := volume_real_slitTargetSubregion
  by_contra htop
  rw [not_lt_top_iff] at htop
  simp [Measure.real, htop] at hvol

/-- Measurability of `slitQoIWeight`. -/
lemma measurable_slitQoIWeight : Measurable slitQoIWeight := by
  have : IsFiniteMeasure (volume.restrict slitTargetSubregion) :=
    isFiniteMeasure_restrict_slitTargetSubregion
  have h_comp :
      StronglyMeasurable (fun p : (Fin 2 → ℝ) × (Fin 2 → ℝ) ↦ slitGaussianKernel (p.1 - p.2)) :=
    (continuous_slitGaussianKernel.comp (continuous_fst.sub continuous_snd)).stronglyMeasurable
  exact (MeasureTheory.StronglyMeasurable.integral_prod_right' h_comp).measurable

private lemma isFiniteMeasure_restrict_slitDomain :
    IsFiniteMeasure (volume.restrict slitDomain) := by
  refine ⟨?_⟩
  rw [Measure.restrict_apply_univ]
  have hvol := volume_real_slitDomain
  by_contra htop
  rw [not_lt_top_iff] at htop
  simp [Measure.real, htop] at hvol

/-- The goal-oriented linear quantity of interest functional of Eq. (65):
$Q(u) = \int_{\mathcal{D}} u(\mathbf{x})\,
(\mathbbm{1}_{[0.25, 0.5] \times [-0.5, -0.25]} * \varphi)(\mathbf{x})\,\mathrm{d}\mathbf{x}$
as a bounded linear functional on $L^2(\mathcal{D})$. -/
def slitQoIFunctional : Lp ℝ 2 (volume.restrict slitDomain) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ∫ x in slitDomain, (u : (Fin 2 → ℝ) → ℝ) x * slitQoIWeight x
      map_add' := fun u v ↦ by
        have : IsFiniteMeasure (volume.restrict slitDomain) :=
          isFiniteMeasure_restrict_slitDomain
        have hw_mem : MemLp slitQoIWeight 2 (volume.restrict slitDomain) :=
          MemLp.of_bound measurable_slitQoIWeight.aestronglyMeasurable 1
            (ae_of_all _ abs_slitQoIWeight_le_one)
        have hu : Integrable (fun x ↦ (u : (Fin 2 → ℝ) → ℝ) x * slitQoIWeight x)
            (volume.restrict slitDomain) :=
          ((Lp.memLp u).norm.integrable_mul hw_mem.norm).mono'
            ((Lp.aestronglyMeasurable u).mul hw_mem.aestronglyMeasurable)
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul]; exact le_rfl)
        have hv : Integrable (fun x ↦ (v : (Fin 2 → ℝ) → ℝ) x * slitQoIWeight x)
            (volume.restrict slitDomain) :=
          ((Lp.memLp v).norm.integrable_mul hw_mem.norm).mono'
            ((Lp.aestronglyMeasurable v).mul hw_mem.aestronglyMeasurable)
            (ae_of_all _ fun x ↦ by
              rw [Real.norm_eq_abs, abs_mul]; exact le_rfl)
        rw [← integral_add hu hv]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_add u v] with x hx
        rw [hx, Pi.add_apply, add_mul]
      map_smul' := fun c u ↦ by
        simp only [RingHom.id_apply, smul_eq_mul, ← integral_const_mul]
        refine integral_congr_ae ?_
        filter_upwards [Lp.coeFn_smul c u] with x hx
        rw [hx, Pi.smul_apply, smul_eq_mul]
        ring }
    (Real.sqrt 2)
    fun u ↦ by
      simp only [LinearMap.coe_mk, AddHom.coe_mk]
      have : IsFiniteMeasure (volume.restrict slitDomain) :=
        isFiniteMeasure_restrict_slitDomain
      have hw_mem : MemLp slitQoIWeight (ENNReal.ofReal 2) (volume.restrict slitDomain) :=
        MemLp.of_bound measurable_slitQoIWeight.aestronglyMeasurable 1
          (ae_of_all _ abs_slitQoIWeight_le_one)
      have hu_mem :
          MemLp (u : (Fin 2 → ℝ) → ℝ) (ENNReal.ofReal 2) (volume.restrict slitDomain) := by
        rw [ENNReal.ofReal_ofNat]
        exact Lp.memLp u
      have h1 := integral_mul_norm_le_Lp_mul_Lq Real.HolderConjugate.two_two hu_mem hw_mem
      have hnorm_u :
          (∫ x in slitDomain, ‖(u : (Fin 2 → ℝ) → ℝ) x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) = ‖u‖ := by
        rw [Lp.norm_def]
        have he := (Lp.memLp u).eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)
        simp only [ENNReal.toReal_ofNat] at he
        rw [he, ENNReal.toReal_ofReal (by positivity), one_div]
      have hnorm_w :
          (∫ x in slitDomain, ‖slitQoIWeight x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) ≤ Real.sqrt 2 := by
        have hle : (∫ x in slitDomain, ‖slitQoIWeight x‖ ^ (2 : ℝ)) ≤ 2 := by
          calc (∫ x in slitDomain, ‖slitQoIWeight x‖ ^ (2 : ℝ))
              ≤ ∫ _x in slitDomain, (1 : ℝ) := by
                refine integral_mono_ae
                  (by simpa using hw_mem.integrable_norm_rpow (by norm_num) (by norm_num))
                  (integrable_const _) (ae_of_all _ fun x ↦ ?_)
                dsimp only
                rw [Real.norm_eq_abs, Real.rpow_two]
                nlinarith [abs_nonneg (slitQoIWeight x), abs_slitQoIWeight_le_one x]
            _ = 2 := by
                simp only [setIntegral_const, smul_eq_mul, mul_one, volume_real_slitDomain]
        rw [Real.sqrt_eq_rpow]
        exact Real.rpow_le_rpow (integral_nonneg fun _ ↦ Real.rpow_nonneg (norm_nonneg _) _)
          hle (by norm_num)
      calc ‖∫ x in slitDomain, (u : (Fin 2 → ℝ) → ℝ) x * slitQoIWeight x‖
          ≤ ∫ x in slitDomain, ‖(u : (Fin 2 → ℝ) → ℝ) x * slitQoIWeight x‖ :=
            norm_integral_le_integral_norm _
        _ = ∫ x in slitDomain, ‖(u : (Fin 2 → ℝ) → ℝ) x‖ * ‖slitQoIWeight x‖ := by
            refine integral_congr_ae (ae_of_all _ fun x ↦ norm_mul _ _)
        _ ≤ (∫ x in slitDomain, ‖(u : (Fin 2 → ℝ) → ℝ) x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) *
              (∫ x in slitDomain, ‖slitQoIWeight x‖ ^ (2 : ℝ)) ^ (1 / 2 : ℝ) := h1
        _ ≤ ‖u‖ * Real.sqrt 2 := by
            rw [hnorm_u]
            exact mul_le_mul_of_nonneg_left hnorm_w (norm_nonneg _)
        _ = Real.sqrt 2 * ‖u‖ := by ring

/-- Operator norm bound `‖slitQoIFunctional‖ ≤ √2` on $L^2(\mathcal{D})$. -/
theorem norm_slitQoIFunctional_le : ‖slitQoIFunctional‖ ≤ Real.sqrt 2 :=
  LinearMap.mkContinuous_norm_le _ (Real.sqrt_nonneg _) _

end SlitQoIFunctional

/-! ### Uniform vs. Adaptive Asymptotic Complexity Rates on the 2-D Slit Domain -/

section SlitComplexityRates

/-- Asymptotic $Q_1$-FEM convergence exponents $(\alpha_U, \beta_U, \chi_U) = (1, 2, 2)$ on
uniform meshes for the 2-D re-entrant slit domain ($\gamma_U = 1$, $d = 2$,
$\chi_U = \gamma_U d = 2$). -/
def slitUniformRates : ℝ × ℝ × ℝ := (1, 2, 2)

/-- Asymptotic $Q_1$-FEM convergence exponents $(\alpha_A, \beta_A, \chi_A) = (1, 2, 1)$ on
goal-oriented $h$-adaptive meshes for the 2-D slit domain ($\gamma_A = 1/2$, $d = 2$,
$\chi_A = \gamma_A d = 1$). -/
def slitAdaptiveRates : ℝ × ℝ × ℝ := (1, 2, 1)

/-- **MLMC Asymptotic Rate Advantage of Adaptive Meshes on the 2-D Slit Benchmark**
(Section 3.1, Eq. (16)): uniform meshes lie in the borderline regime $\beta_U = \chi_U = 2$ with
complexity $\mathcal{O}(\mathrm{TOL}^{-2}(\log \mathrm{TOL}^{-1})^2)$, whereas goal-oriented
adaptive meshes lie in the optimal regime $\beta_A = 2 > 1 = \chi_A$ with complexity
$\mathcal{O}(\mathrm{TOL}^{-2})$, removing the squared logarithmic factor. -/
theorem slitAdaptive_beats_slitUniform_mlmc :
    let (αU, βU, χU) := slitUniformRates
    let (αA, βA, χA) := slitAdaptiveRates
    ((1 / 2 : ℝ) * min βU χU ≤ αU ∧ βU = χU ∧ -2 * (1 + (χU - βU) / (2 * αU)) = -2) ∧
    ((1 / 2 : ℝ) * min βA χA ≤ αA ∧ χA < βA) := by
  dsimp [slitUniformRates, slitAdaptiveRates]
  norm_num

/-- **MLQMC Rate Advantage of Adaptive Meshes at Pre-Asymptotic Slope $\lambda = 1.6$**
(Section 5.2, $\lambda = 8/5$): uniform meshes satisfy $\beta_U < \lambda \chi_U$ with MLQMC
complexity exponent $-2/\lambda - (\lambda\chi_U - \beta_U)/(\alpha_U \lambda) = -2$
($\mathcal{O}(\mathrm{TOL}^{-2})$), whereas adaptive meshes lie in the optimal regime
$\lambda \chi_A < \beta_A$ with MLQMC complexity exponent $-2/\lambda = -5/4$
($\mathcal{O}(\mathrm{TOL}^{-1.25})$). -/
theorem slitAdaptive_beats_slitUniform_mlqmc :
    let (αU, βU, χU) := slitUniformRates
    let (_αA, βA, χA) := slitAdaptiveRates
    (βU < (8 / 5 : ℝ) * χU ∧
      -2 / (8 / 5 : ℝ) - ((8 / 5 : ℝ) * χU - βU) / (αU * (8 / 5 : ℝ)) = -2) ∧
    ((8 / 5 : ℝ) * χA < βA ∧ -2 / (8 / 5 : ℝ) = -5 / 4 ∧ (-2 : ℝ) < -5 / 4) := by
  dsimp [slitUniformRates, slitAdaptiveRates]
  norm_num

/-- **Asymptotic MLQMC Rate Advantage on the 2-D Slit Benchmark**
(Section 3.3, Eq. (46), and Table 2): for every $\epsilon \in (0, 1)$ with RQMC rate
$\lambda = 2 - \epsilon$, uniform meshes lie in the work-dominated regime $\beta_U < \lambda \chi_U$
with complexity exponent $-2/\lambda - (\lambda\chi_U - \beta_U)/(\alpha_U \lambda) = -2$
($\mathcal{O}(\mathrm{TOL}^{-2})$), whereas goal-oriented adaptive meshes lie in the optimal
regime $\lambda \chi_A < \beta_A$ with complexity exponent $-2/(2 - \epsilon) > -2$
($\mathcal{O}(\mathrm{TOL}^{-2/(2-\epsilon)})$). -/
theorem slitAdaptive_beats_slitUniform_mlqmc_asymptotic {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    let (αU, βU, χU) := slitUniformRates
    let (_αA, βA, χA) := slitAdaptiveRates
    let lam : ℝ := 2 - ε
    (βU < lam * χU ∧ -2 / lam - (lam * χU - βU) / (αU * lam) = -2) ∧
    (lam * χA < βA ∧ (-2 : ℝ) < -2 / lam) := by
  dsimp [slitUniformRates, slitAdaptiveRates]
  have hlam_pos : 0 < 2 - ε := by linarith
  refine ⟨⟨by linarith, ?_⟩, ⟨by linarith, ?_⟩⟩
  · field_simp [hlam_pos.ne']
    ring
  · rw [lt_div_iff₀ hlam_pos]
    linarith

/-- Dimension-indexed $Q_1$-FEM convergence exponents $(\alpha_U, \beta_U, \chi_U) = (1, 2, d)$
on uniform meshes ($\gamma_U = 1$, $\chi_U = d$). -/
@[expose]
def slitUniformRatesDim (d : ℕ) : ℝ × ℝ × ℝ := (1, 2, (d : ℝ))

/-- At $d = 2$, `slitUniformRatesDim` agrees with `slitUniformRates`. -/
@[simp]
lemma slitUniformRatesDim_two : slitUniformRatesDim 2 = slitUniformRates := by
  norm_num [slitUniformRatesDim, slitUniformRates]

/-- Dimension-indexed $Q_1$-FEM convergence exponents $(\alpha_A, \beta_A, \chi_A) = (1, 2, d / 2)$
on adaptive meshes ($\gamma_A = 1 / 2$, $\chi_A = d / 2$). -/
@[expose]
def slitAdaptiveRatesDim (d : ℕ) : ℝ × ℝ × ℝ := (1, 2, (d : ℝ) / 2)

/-- At $d = 2$, `slitAdaptiveRatesDim` agrees with `slitAdaptiveRates`. -/
@[simp]
lemma slitAdaptiveRatesDim_two : slitAdaptiveRatesDim 2 = slitAdaptiveRates := by
  norm_num [slitAdaptiveRatesDim, slitAdaptiveRates]

/-- Verification of `QMC.IsMLQMCAssumptions` for any $d$-dimensional ($d \ge 2$) uniform $Q_1$-FEM
hierarchy with rates $(\alpha, \beta, \chi, \lambda) = (1, 2, d, 2 - \epsilon)$
($0 < \epsilon < 1$). -/
theorem isMLQMCAssumptions_slitUniform {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε < 1)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) {B VQ Cost : ℕ → ℝ}
    (hB : ∀ k, |B k| ≤ c₁ * (2 : ℝ) ^ (-(1 : ℝ) * (k : ℝ)))
    (hV : ∀ k, 0 < VQ k ∧ VQ k ≤ c₂ * (2 : ℝ) ^ (-(2 : ℝ) * (k : ℝ)))
    (hC : ∀ k, 0 < Cost k ∧ Cost k ≤ c₃ * (2 : ℝ) ^ ((d : ℝ) * (k : ℝ))) :
    QMC.IsMLQMCAssumptions 1 2 (d : ℝ) (2 - ε) c₁ c₂ c₃ B VQ Cost := by
  have hd_pos : (0 : ℝ) < d := by exact_mod_cast Nat.lt_of_lt_of_le (by norm_num) hd
  exact ⟨zero_lt_one, zero_lt_two, hd_pos, by linarith,
    by linarith [min_le_left (2 : ℝ) ((2 - ε) * (d : ℝ))], hc₁, hc₂, hc₃, hB, hV, hC⟩

/-- Verification of `QMC.IsMLQMCAssumptions` for any $d$-dimensional ($d \ge 2$) adaptive $Q_1$-FEM
hierarchy with rates $(\alpha, \beta, \chi, \lambda) = (1, 2, d / 2, 2 - \epsilon)$
($0 < \epsilon < 1$). -/
theorem isMLQMCAssumptions_slitAdaptive {d : ℕ} (hd : 2 ≤ d) {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε < 1)
    {c₁ c₂ c₃ : ℝ} (hc₁ : 0 < c₁) (hc₂ : 0 < c₂) (hc₃ : 0 < c₃) {B VQ Cost : ℕ → ℝ}
    (hB : ∀ k, |B k| ≤ c₁ * (2 : ℝ) ^ (-(1 : ℝ) * (k : ℝ)))
    (hV : ∀ k, 0 < VQ k ∧ VQ k ≤ c₂ * (2 : ℝ) ^ (-(2 : ℝ) * (k : ℝ)))
    (hC : ∀ k, 0 < Cost k ∧ Cost k ≤ c₃ * (2 : ℝ) ^ (((d : ℝ) / 2) * (k : ℝ))) :
    QMC.IsMLQMCAssumptions 1 2 ((d : ℝ) / 2) (2 - ε) c₁ c₂ c₃ B VQ Cost := by
  have hd_pos : (0 : ℝ) < (d : ℝ) / 2 := by
    have : (2 : ℝ) ≤ d := by exact_mod_cast hd
    linarith
  exact ⟨zero_lt_one, zero_lt_two, hd_pos, by linarith,
    by linarith [min_le_left (2 : ℝ) ((2 - ε) * ((d : ℝ) / 2))], hc₁, hc₂, hc₃, hB, hV, hC⟩

/-- Non-vacuity witness for `QMC.IsMLQMCAssumptions` on the $d$-dimensional ($d \ge 2$) uniform
row of Table 2 in the work-dominated regime $\beta < \lambda \chi$. -/
theorem exists_isMLQMCAssumptions_slitUniform {d : ℕ} (hd : 2 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c₁ c₂ c₃ B VQ Cost,
      QMC.IsMLQMCAssumptions 1 2 (d : ℝ) (2 - ε) c₁ c₂ c₃ B VQ Cost ∧
        2 < (2 - ε) * (d : ℝ) := by
  have hd2 : (2 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨1, 1, 1, fun k ↦ (2 : ℝ) ^ (-(1 : ℝ) * (k : ℝ)),
    fun k ↦ (2 : ℝ) ^ (-(2 : ℝ) * (k : ℝ)), fun k ↦ (2 : ℝ) ^ ((d : ℝ) * (k : ℝ)),
    isMLQMCAssumptions_slitUniform hd hε0 hε1 zero_lt_one zero_lt_one zero_lt_one
      (fun k ↦ by rw [abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _)]; simp)
      (fun k ↦ ⟨Real.rpow_pos_of_pos zero_lt_two _, by simp⟩)
      (fun k ↦ ⟨Real.rpow_pos_of_pos zero_lt_two _, by simp⟩),
    ?_⟩
  nlinarith

/-- Non-vacuity witness for `QMC.IsMLQMCAssumptions` on the 2-D adaptive row of Table 2 in the
optimal regime $\lambda \chi < \beta$. -/
theorem exists_isMLQMCAssumptions_slitAdaptive_two {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ c₁ c₂ c₃ B VQ Cost,
      QMC.IsMLQMCAssumptions 1 2 1 (2 - ε) c₁ c₂ c₃ B VQ Cost ∧
        (2 - ε) * 1 < 2 := by
  refine ⟨1, 1, 1, fun k ↦ (2 : ℝ) ^ (-(1 : ℝ) * (k : ℝ)),
    fun k ↦ (2 : ℝ) ^ (-(2 : ℝ) * (k : ℝ)), fun k ↦ (2 : ℝ) ^ (((2 : ℕ) : ℝ) / 2 * (k : ℝ)),
    ?_, by linarith⟩
  have h := isMLQMCAssumptions_slitAdaptive (d := 2) le_rfl hε0 hε1
    (B := fun k ↦ (2 : ℝ) ^ (-(1 : ℝ) * (k : ℝ)))
    (VQ := fun k ↦ (2 : ℝ) ^ (-(2 : ℝ) * (k : ℝ)))
    (Cost := fun k ↦ (2 : ℝ) ^ (((2 : ℕ) : ℝ) / 2 * (k : ℝ)))
    zero_lt_one zero_lt_one zero_lt_one
    (fun k ↦ by rw [abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _)]; simp)
    (fun k ↦ ⟨Real.rpow_pos_of_pos zero_lt_two _, by simp⟩)
    (fun k ↦ ⟨Real.rpow_pos_of_pos zero_lt_two _, by simp⟩)
  simpa using h

/-- Non-vacuity witness for `QMC.IsMLQMCAssumptions` on the $d$-dimensional ($d \ge 3$) adaptive
row of Table 2 in the work-dominated regime $\beta < \lambda \chi$. -/
theorem exists_isMLQMCAssumptions_slitAdaptive_ge_three {d : ℕ} (hd : 3 ≤ d) {ε : ℝ}
    (hε0 : 0 < ε) (hε23 : ε < 2 / 3) :
    ∃ c₁ c₂ c₃ B VQ Cost,
      QMC.IsMLQMCAssumptions 1 2 ((d : ℝ) / 2) (2 - ε) c₁ c₂ c₃ B VQ Cost ∧
        2 < (2 - ε) * ((d : ℝ) / 2) := by
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  refine ⟨1, 1, 1, fun k ↦ (2 : ℝ) ^ (-(1 : ℝ) * (k : ℝ)),
    fun k ↦ (2 : ℝ) ^ (-(2 : ℝ) * (k : ℝ)), fun k ↦ (2 : ℝ) ^ (((d : ℝ) / 2) * (k : ℝ)),
    isMLQMCAssumptions_slitAdaptive (le_trans (by norm_num) hd) hε0 (by linarith)
      zero_lt_one zero_lt_one zero_lt_one
      (fun k ↦ by rw [abs_of_pos (Real.rpow_pos_of_pos zero_lt_two _)]; simp)
      (fun k ↦ ⟨Real.rpow_pos_of_pos zero_lt_two _, by simp⟩)
      (fun k ↦ ⟨Real.rpow_pos_of_pos zero_lt_two _, by simp⟩),
    ?_⟩
  nlinarith

private lemma slit_worst_regime_exponent {lam χ : ℝ} (hlam : lam ≠ 0) :
    -2 / lam - (lam * χ - 2) / (1 * lam) = -χ := by
  field_simp [hlam]; ring

/-- **Table 2 (2-D Slit Benchmark) End-to-End MLQMC MSE and Complexity Instantiation**:
for $d = 2$ and $\lambda = 2 - \epsilon$ ($\epsilon \in (0, 1)$), any uniform hierarchy
($\alpha = 1, \beta = 2, \chi = 2$) and adaptive hierarchy ($\alpha = 1, \beta = 2, \chi = 1$)
achieve $\mathrm{MSE} < \mathrm{TOL}^2$ with complexities $\mathcal{O}(\mathrm{TOL}^{-2})$
and $\mathcal{O}(\mathrm{TOL}^{-2/(2-\epsilon)})$ respectively, for both randomly shifted QMC
(`rpdeMLQMCEstimator`) and dyadic Owen-scrambled Sobol' nets
(`rpdeScrambledSobolMLQMCEstimator`). -/
theorem slitTable1_twoD_mlqmc_complexity_and_mse
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℕ} (hs : 1 ≤ s) {VU VA : ℕ → Type*}
    (QU : ∀ k : ℕ, VU k → ℝ) (uU : ∀ k : ℕ, (Fin (s + 1) → ℝ) → VU k) (qTU : (Fin s → ℝ) → ℝ)
    (QA : ∀ k : ℕ, VA k → ℝ) (uA : ∀ k : ℕ, (Fin (s + 1) → ℝ) → VA k) (qTA : (Fin s → ℝ) → ℝ)
    {ε c₁U c₂U c₃U c₁A c₂A c₃A : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1)
    (hc₁U : 0 < c₁U) (hc₂U : 0 < c₂U) (hc₃U : 0 < c₃U)
    (hc₁A : 0 < c₁A) (hc₂A : 0 < c₂A) (hc₃A : 0 < c₃A)
    {VQU CostU VQA CostA : ℕ → ℝ}
    (hBU : ∀ ℓ, |∫ yRest, (reducedLevelQoI QU uU ℓ yRest - qTU yRest) ∂QMC.stdGaussianPi s| ≤
      c₁U * (2 : ℝ) ^ (-(1 : ℝ) * (ℓ : ℝ)))
    (hVU : ∀ ℓ, 0 < VQU ℓ ∧ VQU ℓ ≤ c₂U * (2 : ℝ) ^ (-(2 : ℝ) * (ℓ : ℝ)))
    (hCU : ∀ ℓ, 0 < CostU ℓ ∧ CostU ℓ ≤ c₃U * (2 : ℝ) ^ ((2 : ℝ) * (ℓ : ℝ)))
    (hBA : ∀ ℓ, |∫ yRest, (reducedLevelQoI QA uA ℓ yRest - qTA yRest) ∂QMC.stdGaussianPi s| ≤
      c₁A * (2 : ℝ) ^ (-(1 : ℝ) * (ℓ : ℝ)))
    (hVA : ∀ ℓ, 0 < VQA ℓ ∧ VQA ℓ ≤ c₂A * (2 : ℝ) ^ (-(2 : ℝ) * (ℓ : ℝ)))
    (hCA : ∀ ℓ, 0 < CostA ℓ ∧ CostA ℓ ≤ c₃A * (2 : ℝ) ^ ((1 : ℝ) * (ℓ : ℝ)))
    {R : ℕ} (hR : 1 ≤ R) :
    let lam : ℝ := 2 - ε
    let t₀ := ∑ j : Fin s, j.1
    ((∀ tol : ℝ, 0 < tol → ∀ pts : ℕ → ℕ → ℕ → Fin s → ℝ, ∀ shifts : ℕ → ℕ → Ω → Fin s → ℝ,
        let KU := ⌈Real.logb 2 (2 * c₁U / tol) / 1⌉₊
        let NU := QMC.mlqmcOptimalSampleCount (KU + 1) R (tol ^ 2) lam VQU CostU
        (∀ ℓ < KU + 1, Integrable (reducedLevelQoI QU uU ℓ) (QMC.stdGaussianPi s)) →
        Integrable qTU (QMC.stdGaussianPi s) →
        (∀ ℓ < KU + 1, ∀ r < R, MemLp (fun ω ↦ QMC.qmcEstimate (NU ℓ)
          (fun i ↦ QMC.unitCubeShift (pts ℓ r i) (shifts ℓ r ω))
          (fun t ↦ reducedLevelDiff QU uU ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) 2 P) →
        (↑(Finset.range (KU + 1) ×ˢ Finset.range R) : Set (ℕ × ℕ)).Pairwise
          (fun p q ↦ IndepFun
            (fun ω ↦ QMC.qmcEstimate (NU p.1)
              (fun i ↦ QMC.unitCubeShift (pts p.1 p.2 i) (shifts p.1 p.2 ω))
              (fun t ↦ reducedLevelDiff QU uU p.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t)))
            (fun ω ↦ QMC.qmcEstimate (NU q.1)
              (fun i ↦ QMC.unitCubeShift (pts q.1 q.2 i) (shifts q.1 q.2 ω))
              (fun t ↦ reducedLevelDiff QU uU q.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) P) →
        (∀ ℓ < KU + 1, ∀ r < R,
          ∫ ω, QMC.qmcEstimate (NU ℓ) (fun i ↦ QMC.unitCubeShift (pts ℓ r i) (shifts ℓ r ω))
            (fun t ↦ reducedLevelDiff QU uU ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ∂P =
            ∫ yRest, reducedLevelDiff QU uU ℓ yRest ∂QMC.stdGaussianPi s) →
        (∀ ℓ < KU + 1, ∀ r < R,
          variance (fun ω ↦ QMC.qmcEstimate (NU ℓ)
            (fun i ↦ QMC.unitCubeShift (pts ℓ r i) (shifts ℓ r ω))
            (fun t ↦ reducedLevelDiff QU uU ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) P ≤
            VQU ℓ / (NU ℓ : ℝ) ^ lam) →
        meanSquaredError (rpdeMLQMCEstimator QU uU KU R NU pts shifts)
          (∫ yRest, qTU yRest ∂QMC.stdGaussianPi s) P < tol ^ 2) ∧
      (∀ tol : ℝ, 0 < tol →
        let KU := ⌈Real.logb 2 (2 * c₁U / tol) / 1⌉₊
        let mU := fun ℓ ↦
          max t₀ (Nat.clog 2 (QMC.mlqmcOptimalSampleCount (KU + 1) R (tol ^ 2) lam VQU CostU ℓ))
        (∀ ℓ ≤ KU, QMC.IsTMSNet 2 t₀ (mU ℓ) s (sobolPrefixNet s (mU ℓ))) ∧
        (∀ ωs : ℕ → ℕ → Ω → QMC.OwenSpace 2 s,
          (∀ ℓ < KU + 1, Integrable (reducedLevelQoI QU uU ℓ) (QMC.stdGaussianPi s)) →
          Integrable qTU (QMC.stdGaussianPi s) →
          (∀ ℓ < KU + 1, ∀ r < R,
            MemLp (fun ω ↦ QMC.scrambledQMC 2 (mU ℓ) s (sobolPrefixNet s (mU ℓ))
              (fun t ↦ reducedLevelDiff QU uU ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
              (ωs ℓ r ω)) 2 P) →
          (↑(Finset.range (KU + 1) ×ˢ Finset.range R) : Set (ℕ × ℕ)).Pairwise
            (fun p q ↦ IndepFun
              (fun ω ↦ QMC.scrambledQMC 2 (mU p.1) s (sobolPrefixNet s (mU p.1))
                (fun t ↦ reducedLevelDiff QU uU p.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
                (ωs p.1 p.2 ω))
              (fun ω ↦ QMC.scrambledQMC 2 (mU q.1) s (sobolPrefixNet s (mU q.1))
                (fun t ↦ reducedLevelDiff QU uU q.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
                (ωs q.1 q.2 ω)) P) →
          (∀ ℓ < KU + 1, ∀ r < R,
            ∫ ω, QMC.scrambledQMC 2 (mU ℓ) s (sobolPrefixNet s (mU ℓ))
              (fun t ↦ reducedLevelDiff QU uU ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
              (ωs ℓ r ω) ∂P =
              ∫ yRest, reducedLevelDiff QU uU ℓ yRest ∂QMC.stdGaussianPi s) →
          (∀ ℓ < KU + 1, ∀ r < R,
            variance (fun ω ↦ QMC.scrambledQMC 2 (mU ℓ) s (sobolPrefixNet s (mU ℓ))
              (fun t ↦ reducedLevelDiff QU uU ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
              (ωs ℓ r ω)) P ≤
              VQU ℓ / ((2 ^ (mU ℓ) : ℕ) : ℝ) ^ lam) →
          meanSquaredError (rpdeScrambledSobolMLQMCEstimator QU uU KU R mU ωs)
            (∫ yRest, qTU yRest ∂QMC.stdGaussianPi s) P < tol ^ 2)) ∧
      (∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
        let KU := ⌈Real.logb 2 (2 * c₁U / tol) / 1⌉₊
        QMC.mlqmcTotalCost (KU + 1) R
          (QMC.mlqmcOptimalSampleCount (KU + 1) R (tol ^ 2) lam VQU CostU) CostU ≤
          C₀ * tol ^ (-2 : ℝ)) ∧
      (∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
        let KU := ⌈Real.logb 2 (2 * c₁U / tol) / 1⌉₊
        let mU := fun ℓ ↦
          max t₀ (Nat.clog 2 (QMC.mlqmcOptimalSampleCount (KU + 1) R (tol ^ 2) lam VQU CostU ℓ))
        QMC.mlqmcTotalCost (KU + 1) R (fun ℓ ↦ 2 ^ (mU ℓ)) CostU ≤ C₀ * tol ^ (-2 : ℝ))) ∧
    ((∀ tol : ℝ, 0 < tol → ∀ pts : ℕ → ℕ → ℕ → Fin s → ℝ, ∀ shifts : ℕ → ℕ → Ω → Fin s → ℝ,
        let KA := ⌈Real.logb 2 (2 * c₁A / tol) / 1⌉₊
        let NA := QMC.mlqmcOptimalSampleCount (KA + 1) R (tol ^ 2) lam VQA CostA
        (∀ ℓ < KA + 1, Integrable (reducedLevelQoI QA uA ℓ) (QMC.stdGaussianPi s)) →
        Integrable qTA (QMC.stdGaussianPi s) →
        (∀ ℓ < KA + 1, ∀ r < R, MemLp (fun ω ↦ QMC.qmcEstimate (NA ℓ)
          (fun i ↦ QMC.unitCubeShift (pts ℓ r i) (shifts ℓ r ω))
          (fun t ↦ reducedLevelDiff QA uA ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) 2 P) →
        (↑(Finset.range (KA + 1) ×ˢ Finset.range R) : Set (ℕ × ℕ)).Pairwise
          (fun p q ↦ IndepFun
            (fun ω ↦ QMC.qmcEstimate (NA p.1)
              (fun i ↦ QMC.unitCubeShift (pts p.1 p.2 i) (shifts p.1 p.2 ω))
              (fun t ↦ reducedLevelDiff QA uA p.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t)))
            (fun ω ↦ QMC.qmcEstimate (NA q.1)
              (fun i ↦ QMC.unitCubeShift (pts q.1 q.2 i) (shifts q.1 q.2 ω))
              (fun t ↦ reducedLevelDiff QA uA q.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) P) →
        (∀ ℓ < KA + 1, ∀ r < R,
          ∫ ω, QMC.qmcEstimate (NA ℓ) (fun i ↦ QMC.unitCubeShift (pts ℓ r i) (shifts ℓ r ω))
            (fun t ↦ reducedLevelDiff QA uA ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ∂P =
            ∫ yRest, reducedLevelDiff QA uA ℓ yRest ∂QMC.stdGaussianPi s) →
        (∀ ℓ < KA + 1, ∀ r < R,
          variance (fun ω ↦ QMC.qmcEstimate (NA ℓ)
            (fun i ↦ QMC.unitCubeShift (pts ℓ r i) (shifts ℓ r ω))
            (fun t ↦ reducedLevelDiff QA uA ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) P ≤
            VQA ℓ / (NA ℓ : ℝ) ^ lam) →
        meanSquaredError (rpdeMLQMCEstimator QA uA KA R NA pts shifts)
          (∫ yRest, qTA yRest ∂QMC.stdGaussianPi s) P < tol ^ 2) ∧
      (∀ tol : ℝ, 0 < tol →
        let KA := ⌈Real.logb 2 (2 * c₁A / tol) / 1⌉₊
        let mA := fun ℓ ↦
          max t₀ (Nat.clog 2 (QMC.mlqmcOptimalSampleCount (KA + 1) R (tol ^ 2) lam VQA CostA ℓ))
        (∀ ℓ ≤ KA, QMC.IsTMSNet 2 t₀ (mA ℓ) s (sobolPrefixNet s (mA ℓ))) ∧
        (∀ ωs : ℕ → ℕ → Ω → QMC.OwenSpace 2 s,
          (∀ ℓ < KA + 1, Integrable (reducedLevelQoI QA uA ℓ) (QMC.stdGaussianPi s)) →
          Integrable qTA (QMC.stdGaussianPi s) →
          (∀ ℓ < KA + 1, ∀ r < R,
            MemLp (fun ω ↦ QMC.scrambledQMC 2 (mA ℓ) s (sobolPrefixNet s (mA ℓ))
              (fun t ↦ reducedLevelDiff QA uA ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
              (ωs ℓ r ω)) 2 P) →
          (↑(Finset.range (KA + 1) ×ˢ Finset.range R) : Set (ℕ × ℕ)).Pairwise
            (fun p q ↦ IndepFun
              (fun ω ↦ QMC.scrambledQMC 2 (mA p.1) s (sobolPrefixNet s (mA p.1))
                (fun t ↦ reducedLevelDiff QA uA p.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
                (ωs p.1 p.2 ω))
              (fun ω ↦ QMC.scrambledQMC 2 (mA q.1) s (sobolPrefixNet s (mA q.1))
                (fun t ↦ reducedLevelDiff QA uA q.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
                (ωs q.1 q.2 ω)) P) →
          (∀ ℓ < KA + 1, ∀ r < R,
            ∫ ω, QMC.scrambledQMC 2 (mA ℓ) s (sobolPrefixNet s (mA ℓ))
              (fun t ↦ reducedLevelDiff QA uA ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
              (ωs ℓ r ω) ∂P =
              ∫ yRest, reducedLevelDiff QA uA ℓ yRest ∂QMC.stdGaussianPi s) →
          (∀ ℓ < KA + 1, ∀ r < R,
            variance (fun ω ↦ QMC.scrambledQMC 2 (mA ℓ) s (sobolPrefixNet s (mA ℓ))
              (fun t ↦ reducedLevelDiff QA uA ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
              (ωs ℓ r ω)) P ≤
              VQA ℓ / ((2 ^ (mA ℓ) : ℕ) : ℝ) ^ lam) →
          meanSquaredError (rpdeScrambledSobolMLQMCEstimator QA uA KA R mA ωs)
            (∫ yRest, qTA yRest ∂QMC.stdGaussianPi s) P < tol ^ 2)) ∧
      (∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
        let KA := ⌈Real.logb 2 (2 * c₁A / tol) / 1⌉₊
        QMC.mlqmcTotalCost (KA + 1) R
          (QMC.mlqmcOptimalSampleCount (KA + 1) R (tol ^ 2) lam VQA CostA) CostA ≤
          C₀ * tol ^ (-2 / lam)) ∧
      (∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
        let KA := ⌈Real.logb 2 (2 * c₁A / tol) / 1⌉₊
        let mA := fun ℓ ↦
          max t₀ (Nat.clog 2 (QMC.mlqmcOptimalSampleCount (KA + 1) R (tol ^ 2) lam VQA CostA ℓ))
        QMC.mlqmcTotalCost (KA + 1) R (fun ℓ ↦ 2 ^ (mA ℓ)) CostA ≤ C₀ * tol ^ (-2 / lam))) := by
  intro lam t₀
  have hAU := isMLQMCAssumptions_slitUniform (d := 2) le_rfl hε0 hε1 hc₁U hc₂U hc₃U hBU hVU hCU
  have hAA : QMC.IsMLQMCAssumptions 1 2 1 lam c₁A c₂A c₃A
      (fun ℓ ↦ ∫ yRest, (reducedLevelQoI QA uA ℓ yRest - qTA yRest) ∂QMC.stdGaussianPi s)
      VQA CostA := by
    simpa using isMLQMCAssumptions_slitAdaptive (d := 2) le_rfl hε0 hε1 hc₁A hc₂A hc₃A hBA hVA
      (fun k ↦ by simpa using hCA k)
  have hU_sh := rpdeMLQMCEstimator_complexity_and_mse (P := P) QU uU qTU hAU hR
  have hU_sb := rpdeScrambledSobolMLQMCEstimator_complexity_and_mse (P := P) hs QU uU qTU hAU hR
  have hA_sh := rpdeMLQMCEstimator_complexity_and_mse (P := P) QA uA qTA hAA hR
  have hA_sb := rpdeScrambledSobolMLQMCEstimator_complexity_and_mse (P := P) hs QA uA qTA hAA hR
  have hlam0 : (2 - ε) ≠ 0 := by linarith
  have hexpU : -2 / (2 - ε) - ((2 - ε) * ((2 : ℕ) : ℝ) - 2) / (1 * (2 - ε)) = (-2 : ℝ) :=
    slit_worst_regime_exponent hlam0
  have hregU : (2 : ℝ) < (2 - ε) * ((2 : ℕ) : ℝ) := by norm_num; linarith
  have hregA : (2 - ε) * 1 < (2 : ℝ) := by linarith
  refine ⟨⟨hU_sh.1, hU_sb.1, ?_, ?_⟩, ⟨hA_sh.1, hA_sb.1, hA_sh.2.1 hregA, hA_sb.2.1 hregA⟩⟩
  · have h := hU_sh.2.2.2 hregU; rw [hexpU] at h; exact h
  · have h := hU_sb.2.2.2 hregU; rw [hexpU] at h; exact h

/-- **Table 2 ($d$-D Slit Benchmark, $d \ge 3$) End-to-End MLQMC MSE and Complexity Instantiation**:
for $d \ge 3$ and $\lambda = 2 - \epsilon$ ($\epsilon \in (0, 2/3)$), uniform meshes
($\alpha = 1, \beta = 2, \chi_U = d$) achieve $\mathcal{O}(\mathrm{TOL}^{-d})$ and adaptive meshes
($\alpha = 1, \beta = 2, \chi_A = d / 2$) achieve $\mathcal{O}(\mathrm{TOL}^{-d/2})$, jointly with
$\mathrm{MSE} < \mathrm{TOL}^2$ for both randomly shifted QMC (`rpdeMLQMCEstimator`) and dyadic
Owen-scrambled Sobol' nets (`rpdeScrambledSobolMLQMCEstimator`). -/
theorem slitTable1_dD_mlqmc_complexity_and_mse
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {d s : ℕ} (hd : 3 ≤ d) (hs : 1 ≤ s) {VU VA : ℕ → Type*}
    (QU : ∀ k : ℕ, VU k → ℝ) (uU : ∀ k : ℕ, (Fin (s + 1) → ℝ) → VU k) (qTU : (Fin s → ℝ) → ℝ)
    (QA : ∀ k : ℕ, VA k → ℝ) (uA : ∀ k : ℕ, (Fin (s + 1) → ℝ) → VA k) (qTA : (Fin s → ℝ) → ℝ)
    {ε c₁U c₂U c₃U c₁A c₂A c₃A : ℝ} (hε0 : 0 < ε) (hε23 : ε < 2 / 3)
    (hc₁U : 0 < c₁U) (hc₂U : 0 < c₂U) (hc₃U : 0 < c₃U)
    (hc₁A : 0 < c₁A) (hc₂A : 0 < c₂A) (hc₃A : 0 < c₃A)
    {VQU CostU VQA CostA : ℕ → ℝ}
    (hBU : ∀ ℓ, |∫ yRest, (reducedLevelQoI QU uU ℓ yRest - qTU yRest) ∂QMC.stdGaussianPi s| ≤
      c₁U * (2 : ℝ) ^ (-(1 : ℝ) * (ℓ : ℝ)))
    (hVU : ∀ ℓ, 0 < VQU ℓ ∧ VQU ℓ ≤ c₂U * (2 : ℝ) ^ (-(2 : ℝ) * (ℓ : ℝ)))
    (hCU : ∀ ℓ, 0 < CostU ℓ ∧ CostU ℓ ≤ c₃U * (2 : ℝ) ^ ((d : ℝ) * (ℓ : ℝ)))
    (hBA : ∀ ℓ, |∫ yRest, (reducedLevelQoI QA uA ℓ yRest - qTA yRest) ∂QMC.stdGaussianPi s| ≤
      c₁A * (2 : ℝ) ^ (-(1 : ℝ) * (ℓ : ℝ)))
    (hVA : ∀ ℓ, 0 < VQA ℓ ∧ VQA ℓ ≤ c₂A * (2 : ℝ) ^ (-(2 : ℝ) * (ℓ : ℝ)))
    (hCA : ∀ ℓ, 0 < CostA ℓ ∧ CostA ℓ ≤ c₃A * (2 : ℝ) ^ (((d : ℝ) / 2) * (ℓ : ℝ)))
    {R : ℕ} (hR : 1 ≤ R) :
    let lam : ℝ := 2 - ε
    let t₀ := ∑ j : Fin s, j.1
    ((∀ tol : ℝ, 0 < tol → ∀ pts : ℕ → ℕ → ℕ → Fin s → ℝ, ∀ shifts : ℕ → ℕ → Ω → Fin s → ℝ,
        let KU := ⌈Real.logb 2 (2 * c₁U / tol) / 1⌉₊
        let NU := QMC.mlqmcOptimalSampleCount (KU + 1) R (tol ^ 2) lam VQU CostU
        (∀ ℓ < KU + 1, Integrable (reducedLevelQoI QU uU ℓ) (QMC.stdGaussianPi s)) →
        Integrable qTU (QMC.stdGaussianPi s) →
        (∀ ℓ < KU + 1, ∀ r < R, MemLp (fun ω ↦ QMC.qmcEstimate (NU ℓ)
          (fun i ↦ QMC.unitCubeShift (pts ℓ r i) (shifts ℓ r ω))
          (fun t ↦ reducedLevelDiff QU uU ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) 2 P) →
        (↑(Finset.range (KU + 1) ×ˢ Finset.range R) : Set (ℕ × ℕ)).Pairwise
          (fun p q ↦ IndepFun
            (fun ω ↦ QMC.qmcEstimate (NU p.1)
              (fun i ↦ QMC.unitCubeShift (pts p.1 p.2 i) (shifts p.1 p.2 ω))
              (fun t ↦ reducedLevelDiff QU uU p.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t)))
            (fun ω ↦ QMC.qmcEstimate (NU q.1)
              (fun i ↦ QMC.unitCubeShift (pts q.1 q.2 i) (shifts q.1 q.2 ω))
              (fun t ↦ reducedLevelDiff QU uU q.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) P) →
        (∀ ℓ < KU + 1, ∀ r < R,
          ∫ ω, QMC.qmcEstimate (NU ℓ) (fun i ↦ QMC.unitCubeShift (pts ℓ r i) (shifts ℓ r ω))
            (fun t ↦ reducedLevelDiff QU uU ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ∂P =
            ∫ yRest, reducedLevelDiff QU uU ℓ yRest ∂QMC.stdGaussianPi s) →
        (∀ ℓ < KU + 1, ∀ r < R,
          variance (fun ω ↦ QMC.qmcEstimate (NU ℓ)
            (fun i ↦ QMC.unitCubeShift (pts ℓ r i) (shifts ℓ r ω))
            (fun t ↦ reducedLevelDiff QU uU ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) P ≤
            VQU ℓ / (NU ℓ : ℝ) ^ lam) →
        meanSquaredError (rpdeMLQMCEstimator QU uU KU R NU pts shifts)
          (∫ yRest, qTU yRest ∂QMC.stdGaussianPi s) P < tol ^ 2) ∧
      (∀ tol : ℝ, 0 < tol →
        let KU := ⌈Real.logb 2 (2 * c₁U / tol) / 1⌉₊
        let mU := fun ℓ ↦
          max t₀ (Nat.clog 2 (QMC.mlqmcOptimalSampleCount (KU + 1) R (tol ^ 2) lam VQU CostU ℓ))
        (∀ ℓ ≤ KU, QMC.IsTMSNet 2 t₀ (mU ℓ) s (sobolPrefixNet s (mU ℓ))) ∧
        (∀ ωs : ℕ → ℕ → Ω → QMC.OwenSpace 2 s,
          (∀ ℓ < KU + 1, Integrable (reducedLevelQoI QU uU ℓ) (QMC.stdGaussianPi s)) →
          Integrable qTU (QMC.stdGaussianPi s) →
          (∀ ℓ < KU + 1, ∀ r < R,
            MemLp (fun ω ↦ QMC.scrambledQMC 2 (mU ℓ) s (sobolPrefixNet s (mU ℓ))
              (fun t ↦ reducedLevelDiff QU uU ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
              (ωs ℓ r ω)) 2 P) →
          (↑(Finset.range (KU + 1) ×ˢ Finset.range R) : Set (ℕ × ℕ)).Pairwise
            (fun p q ↦ IndepFun
              (fun ω ↦ QMC.scrambledQMC 2 (mU p.1) s (sobolPrefixNet s (mU p.1))
                (fun t ↦ reducedLevelDiff QU uU p.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
                (ωs p.1 p.2 ω))
              (fun ω ↦ QMC.scrambledQMC 2 (mU q.1) s (sobolPrefixNet s (mU q.1))
                (fun t ↦ reducedLevelDiff QU uU q.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
                (ωs q.1 q.2 ω)) P) →
          (∀ ℓ < KU + 1, ∀ r < R,
            ∫ ω, QMC.scrambledQMC 2 (mU ℓ) s (sobolPrefixNet s (mU ℓ))
              (fun t ↦ reducedLevelDiff QU uU ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
              (ωs ℓ r ω) ∂P =
              ∫ yRest, reducedLevelDiff QU uU ℓ yRest ∂QMC.stdGaussianPi s) →
          (∀ ℓ < KU + 1, ∀ r < R,
            variance (fun ω ↦ QMC.scrambledQMC 2 (mU ℓ) s (sobolPrefixNet s (mU ℓ))
              (fun t ↦ reducedLevelDiff QU uU ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
              (ωs ℓ r ω)) P ≤
              VQU ℓ / ((2 ^ (mU ℓ) : ℕ) : ℝ) ^ lam) →
          meanSquaredError (rpdeScrambledSobolMLQMCEstimator QU uU KU R mU ωs)
            (∫ yRest, qTU yRest ∂QMC.stdGaussianPi s) P < tol ^ 2)) ∧
      (∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
        let KU := ⌈Real.logb 2 (2 * c₁U / tol) / 1⌉₊
        QMC.mlqmcTotalCost (KU + 1) R
          (QMC.mlqmcOptimalSampleCount (KU + 1) R (tol ^ 2) lam VQU CostU) CostU ≤
          C₀ * tol ^ (-(d : ℝ))) ∧
      (∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
        let KU := ⌈Real.logb 2 (2 * c₁U / tol) / 1⌉₊
        let mU := fun ℓ ↦
          max t₀ (Nat.clog 2 (QMC.mlqmcOptimalSampleCount (KU + 1) R (tol ^ 2) lam VQU CostU ℓ))
        QMC.mlqmcTotalCost (KU + 1) R (fun ℓ ↦ 2 ^ (mU ℓ)) CostU ≤ C₀ * tol ^ (-(d : ℝ)))) ∧
    ((∀ tol : ℝ, 0 < tol → ∀ pts : ℕ → ℕ → ℕ → Fin s → ℝ, ∀ shifts : ℕ → ℕ → Ω → Fin s → ℝ,
        let KA := ⌈Real.logb 2 (2 * c₁A / tol) / 1⌉₊
        let NA := QMC.mlqmcOptimalSampleCount (KA + 1) R (tol ^ 2) lam VQA CostA
        (∀ ℓ < KA + 1, Integrable (reducedLevelQoI QA uA ℓ) (QMC.stdGaussianPi s)) →
        Integrable qTA (QMC.stdGaussianPi s) →
        (∀ ℓ < KA + 1, ∀ r < R, MemLp (fun ω ↦ QMC.qmcEstimate (NA ℓ)
          (fun i ↦ QMC.unitCubeShift (pts ℓ r i) (shifts ℓ r ω))
          (fun t ↦ reducedLevelDiff QA uA ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) 2 P) →
        (↑(Finset.range (KA + 1) ×ˢ Finset.range R) : Set (ℕ × ℕ)).Pairwise
          (fun p q ↦ IndepFun
            (fun ω ↦ QMC.qmcEstimate (NA p.1)
              (fun i ↦ QMC.unitCubeShift (pts p.1 p.2 i) (shifts p.1 p.2 ω))
              (fun t ↦ reducedLevelDiff QA uA p.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t)))
            (fun ω ↦ QMC.qmcEstimate (NA q.1)
              (fun i ↦ QMC.unitCubeShift (pts q.1 q.2 i) (shifts q.1 q.2 ω))
              (fun t ↦ reducedLevelDiff QA uA q.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) P) →
        (∀ ℓ < KA + 1, ∀ r < R,
          ∫ ω, QMC.qmcEstimate (NA ℓ) (fun i ↦ QMC.unitCubeShift (pts ℓ r i) (shifts ℓ r ω))
            (fun t ↦ reducedLevelDiff QA uA ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ∂P =
            ∫ yRest, reducedLevelDiff QA uA ℓ yRest ∂QMC.stdGaussianPi s) →
        (∀ ℓ < KA + 1, ∀ r < R,
          variance (fun ω ↦ QMC.qmcEstimate (NA ℓ)
            (fun i ↦ QMC.unitCubeShift (pts ℓ r i) (shifts ℓ r ω))
            (fun t ↦ reducedLevelDiff QA uA ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))) P ≤
            VQA ℓ / (NA ℓ : ℝ) ^ lam) →
        meanSquaredError (rpdeMLQMCEstimator QA uA KA R NA pts shifts)
          (∫ yRest, qTA yRest ∂QMC.stdGaussianPi s) P < tol ^ 2) ∧
      (∀ tol : ℝ, 0 < tol →
        let KA := ⌈Real.logb 2 (2 * c₁A / tol) / 1⌉₊
        let mA := fun ℓ ↦
          max t₀ (Nat.clog 2 (QMC.mlqmcOptimalSampleCount (KA + 1) R (tol ^ 2) lam VQA CostA ℓ))
        (∀ ℓ ≤ KA, QMC.IsTMSNet 2 t₀ (mA ℓ) s (sobolPrefixNet s (mA ℓ))) ∧
        (∀ ωs : ℕ → ℕ → Ω → QMC.OwenSpace 2 s,
          (∀ ℓ < KA + 1, Integrable (reducedLevelQoI QA uA ℓ) (QMC.stdGaussianPi s)) →
          Integrable qTA (QMC.stdGaussianPi s) →
          (∀ ℓ < KA + 1, ∀ r < R,
            MemLp (fun ω ↦ QMC.scrambledQMC 2 (mA ℓ) s (sobolPrefixNet s (mA ℓ))
              (fun t ↦ reducedLevelDiff QA uA ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
              (ωs ℓ r ω)) 2 P) →
          (↑(Finset.range (KA + 1) ×ˢ Finset.range R) : Set (ℕ × ℕ)).Pairwise
            (fun p q ↦ IndepFun
              (fun ω ↦ QMC.scrambledQMC 2 (mA p.1) s (sobolPrefixNet s (mA p.1))
                (fun t ↦ reducedLevelDiff QA uA p.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
                (ωs p.1 p.2 ω))
              (fun ω ↦ QMC.scrambledQMC 2 (mA q.1) s (sobolPrefixNet s (mA q.1))
                (fun t ↦ reducedLevelDiff QA uA q.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
                (ωs q.1 q.2 ω)) P) →
          (∀ ℓ < KA + 1, ∀ r < R,
            ∫ ω, QMC.scrambledQMC 2 (mA ℓ) s (sobolPrefixNet s (mA ℓ))
              (fun t ↦ reducedLevelDiff QA uA ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
              (ωs ℓ r ω) ∂P =
              ∫ yRest, reducedLevelDiff QA uA ℓ yRest ∂QMC.stdGaussianPi s) →
          (∀ ℓ < KA + 1, ∀ r < R,
            variance (fun ω ↦ QMC.scrambledQMC 2 (mA ℓ) s (sobolPrefixNet s (mA ℓ))
              (fun t ↦ reducedLevelDiff QA uA ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t))
              (ωs ℓ r ω)) P ≤
              VQA ℓ / ((2 ^ (mA ℓ) : ℕ) : ℝ) ^ lam) →
          meanSquaredError (rpdeScrambledSobolMLQMCEstimator QA uA KA R mA ωs)
            (∫ yRest, qTA yRest ∂QMC.stdGaussianPi s) P < tol ^ 2)) ∧
      (∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
        let KA := ⌈Real.logb 2 (2 * c₁A / tol) / 1⌉₊
        QMC.mlqmcTotalCost (KA + 1) R
          (QMC.mlqmcOptimalSampleCount (KA + 1) R (tol ^ 2) lam VQA CostA) CostA ≤
          C₀ * tol ^ (-(d : ℝ) / 2)) ∧
      (∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
        let KA := ⌈Real.logb 2 (2 * c₁A / tol) / 1⌉₊
        let mA := fun ℓ ↦
          max t₀ (Nat.clog 2 (QMC.mlqmcOptimalSampleCount (KA + 1) R (tol ^ 2) lam VQA CostA ℓ))
        QMC.mlqmcTotalCost (KA + 1) R (fun ℓ ↦ 2 ^ (mA ℓ)) CostA ≤ C₀ * tol ^ (-(d : ℝ) / 2))) := by
  intro lam t₀
  have hd2 : 2 ≤ d := le_trans (by norm_num) hd
  have hd3 : (3 : ℝ) ≤ d := by exact_mod_cast hd
  have hε1 : ε < 1 := by linarith
  have hAU := isMLQMCAssumptions_slitUniform hd2 hε0 hε1 hc₁U hc₂U hc₃U hBU hVU hCU
  have hAA := isMLQMCAssumptions_slitAdaptive hd2 hε0 hε1 hc₁A hc₂A hc₃A hBA hVA hCA
  have hU_sh := rpdeMLQMCEstimator_complexity_and_mse (P := P) QU uU qTU hAU hR
  have hU_sb := rpdeScrambledSobolMLQMCEstimator_complexity_and_mse (P := P) hs QU uU qTU hAU hR
  have hA_sh := rpdeMLQMCEstimator_complexity_and_mse (P := P) QA uA qTA hAA hR
  have hA_sb := rpdeScrambledSobolMLQMCEstimator_complexity_and_mse (P := P) hs QA uA qTA hAA hR
  have hlam0 : (2 - ε) ≠ 0 := by linarith
  have hexpU : -2 / (2 - ε) - ((2 - ε) * (d : ℝ) - 2) / (1 * (2 - ε)) = -(d : ℝ) :=
    slit_worst_regime_exponent hlam0
  have hexpA : -2 / (2 - ε) - ((2 - ε) * ((d : ℝ) / 2) - 2) / (1 * (2 - ε)) = -(d : ℝ) / 2 := by
    rw [slit_worst_regime_exponent hlam0]; ring
  have hregU : (2 : ℝ) < (2 - ε) * (d : ℝ) := by nlinarith
  have hregA : (2 : ℝ) < (2 - ε) * ((d : ℝ) / 2) := by nlinarith
  refine ⟨⟨hU_sh.1, hU_sb.1, ?_, ?_⟩, ⟨hA_sh.1, hA_sb.1, ?_, ?_⟩⟩
  · have h := hU_sh.2.2.2 hregU; rw [hexpU] at h; exact h
  · have h := hU_sb.2.2.2 hregU; rw [hexpU] at h; exact h
  · have h := hA_sh.2.2.2 hregA; rw [hexpA] at h; exact h
  · have h := hA_sb.2.2.2 hregA; rw [hexpA] at h; exact h

/-- **Table 2 (3-D Slit Benchmark) End-to-End MLQMC MSE and Complexity Instantiation**:
specializes `slitTable1_dD_mlqmc_complexity_and_mse` to $d = 3$, yielding
$\mathcal{O}(\mathrm{TOL}^{-3})$ for uniform meshes and $\mathcal{O}(\mathrm{TOL}^{-1.5})$ for
adaptive meshes jointly with $\mathrm{MSE} < \mathrm{TOL}^2$. -/
theorem slitTable1_threeD_mlqmc_complexity_and_mse
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {s : ℕ} (hs : 1 ≤ s) {VU VA : ℕ → Type*}
    (QU : ∀ k : ℕ, VU k → ℝ) (uU : ∀ k : ℕ, (Fin (s + 1) → ℝ) → VU k) (qTU : (Fin s → ℝ) → ℝ)
    (QA : ∀ k : ℕ, VA k → ℝ) (uA : ∀ k : ℕ, (Fin (s + 1) → ℝ) → VA k) (qTA : (Fin s → ℝ) → ℝ)
    {ε c₁U c₂U c₃U c₁A c₂A c₃A : ℝ} (hε0 : 0 < ε) (hε23 : ε < 2 / 3)
    (hc₁U : 0 < c₁U) (hc₂U : 0 < c₂U) (hc₃U : 0 < c₃U)
    (hc₁A : 0 < c₁A) (hc₂A : 0 < c₂A) (hc₃A : 0 < c₃A)
    {VQU CostU VQA CostA : ℕ → ℝ}
    (hBU : ∀ ℓ, |∫ yRest, (reducedLevelQoI QU uU ℓ yRest - qTU yRest) ∂QMC.stdGaussianPi s| ≤
      c₁U * (2 : ℝ) ^ (-(1 : ℝ) * (ℓ : ℝ)))
    (hVU : ∀ ℓ, 0 < VQU ℓ ∧ VQU ℓ ≤ c₂U * (2 : ℝ) ^ (-(2 : ℝ) * (ℓ : ℝ)))
    (hCU : ∀ ℓ, 0 < CostU ℓ ∧ CostU ℓ ≤ c₃U * (2 : ℝ) ^ ((3 : ℝ) * (ℓ : ℝ)))
    (hBA : ∀ ℓ, |∫ yRest, (reducedLevelQoI QA uA ℓ yRest - qTA yRest) ∂QMC.stdGaussianPi s| ≤
      c₁A * (2 : ℝ) ^ (-(1 : ℝ) * (ℓ : ℝ)))
    (hVA : ∀ ℓ, 0 < VQA ℓ ∧ VQA ℓ ≤ c₂A * (2 : ℝ) ^ (-(2 : ℝ) * (ℓ : ℝ)))
    (hCA : ∀ ℓ, 0 < CostA ℓ ∧ CostA ℓ ≤ c₃A * (2 : ℝ) ^ ((3 / 2 : ℝ) * (ℓ : ℝ)))
    {R : ℕ} (hR : 1 ≤ R) :
    let lam : ℝ := 2 - ε
    let t₀ := ∑ j : Fin s, j.1
    ((∀ tol : ℝ, 0 < tol → ∀ qmcEst : ℕ → ℕ → ((Fin s → ℝ) → ℝ) → Ω → ℝ,
        let KU := ⌈Real.logb 2 (2 * c₁U / tol) / 1⌉₊
        let NU := QMC.mlqmcOptimalSampleCount (KU + 1) R (tol ^ 2) lam VQU CostU
        (∀ ℓ < KU + 1, Integrable (reducedLevelQoI QU uU ℓ) (QMC.stdGaussianPi s)) →
        Integrable qTU (QMC.stdGaussianPi s) →
        (∀ ℓ < KU + 1, ∀ r < R, MemLp (fun ω ↦ qmcEst ℓ r
          (fun t ↦ reducedLevelDiff QU uU ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω) 2 P) →
        (↑(Finset.range (KU + 1) ×ˢ Finset.range R) : Set (ℕ × ℕ)).Pairwise
          (fun p q ↦ IndepFun
            (fun ω ↦ qmcEst p.1 p.2
              (fun t ↦ reducedLevelDiff QU uU p.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω)
            (fun ω ↦ qmcEst q.1 q.2
              (fun t ↦ reducedLevelDiff QU uU q.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω) P) →
        (∀ ℓ < KU + 1, ∀ r < R,
          ∫ ω, qmcEst ℓ r
            (fun t ↦ reducedLevelDiff QU uU ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω ∂P =
            ∫ yRest, reducedLevelDiff QU uU ℓ yRest ∂QMC.stdGaussianPi s) →
        (∀ ℓ < KU + 1, ∀ r < R,
          variance (fun ω ↦ qmcEst ℓ r
            (fun t ↦ reducedLevelDiff QU uU ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω) P ≤
            VQU ℓ / (NU ℓ : ℝ) ^ lam) →
        meanSquaredError (rpdeGeneralMLQMCEstimator QU uU KU R qmcEst)
          (∫ yRest, qTU yRest ∂QMC.stdGaussianPi s) P < tol ^ 2) ∧
      (∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
        let KU := ⌈Real.logb 2 (2 * c₁U / tol) / 1⌉₊
        QMC.mlqmcTotalCost (KU + 1) R
          (QMC.mlqmcOptimalSampleCount (KU + 1) R (tol ^ 2) lam VQU CostU) CostU ≤
          C₀ * tol ^ (-3 : ℝ)) ∧
      (∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
        let KU := ⌈Real.logb 2 (2 * c₁U / tol) / 1⌉₊
        let mU := fun ℓ ↦
          max t₀ (Nat.clog 2 (QMC.mlqmcOptimalSampleCount (KU + 1) R (tol ^ 2) lam VQU CostU ℓ))
        QMC.mlqmcTotalCost (KU + 1) R (fun ℓ ↦ 2 ^ (mU ℓ)) CostU ≤ C₀ * tol ^ (-3 : ℝ))) ∧
    ((∀ tol : ℝ, 0 < tol → ∀ qmcEst : ℕ → ℕ → ((Fin s → ℝ) → ℝ) → Ω → ℝ,
        let KA := ⌈Real.logb 2 (2 * c₁A / tol) / 1⌉₊
        let NA := QMC.mlqmcOptimalSampleCount (KA + 1) R (tol ^ 2) lam VQA CostA
        (∀ ℓ < KA + 1, Integrable (reducedLevelQoI QA uA ℓ) (QMC.stdGaussianPi s)) →
        Integrable qTA (QMC.stdGaussianPi s) →
        (∀ ℓ < KA + 1, ∀ r < R, MemLp (fun ω ↦ qmcEst ℓ r
          (fun t ↦ reducedLevelDiff QA uA ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω) 2 P) →
        (↑(Finset.range (KA + 1) ×ˢ Finset.range R) : Set (ℕ × ℕ)).Pairwise
          (fun p q ↦ IndepFun
            (fun ω ↦ qmcEst p.1 p.2
              (fun t ↦ reducedLevelDiff QA uA p.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω)
            (fun ω ↦ qmcEst q.1 q.2
              (fun t ↦ reducedLevelDiff QA uA q.1 (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω) P) →
        (∀ ℓ < KA + 1, ∀ r < R,
          ∫ ω, qmcEst ℓ r
            (fun t ↦ reducedLevelDiff QA uA ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω ∂P =
            ∫ yRest, reducedLevelDiff QA uA ℓ yRest ∂QMC.stdGaussianPi s) →
        (∀ ℓ < KA + 1, ∀ r < R,
          variance (fun ω ↦ qmcEst ℓ r
            (fun t ↦ reducedLevelDiff QA uA ℓ (QMC.gaussianQuantileVec (fun _ ↦ 1) t)) ω) P ≤
            VQA ℓ / (NA ℓ : ℝ) ^ lam) →
        meanSquaredError (rpdeGeneralMLQMCEstimator QA uA KA R qmcEst)
          (∫ yRest, qTA yRest ∂QMC.stdGaussianPi s) P < tol ^ 2) ∧
      (∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
        let KA := ⌈Real.logb 2 (2 * c₁A / tol) / 1⌉₊
        QMC.mlqmcTotalCost (KA + 1) R
          (QMC.mlqmcOptimalSampleCount (KA + 1) R (tol ^ 2) lam VQA CostA) CostA ≤
          C₀ * tol ^ (-3 / 2 : ℝ)) ∧
      (∃ C₀ > 0, ∀ tol ∈ Ioo (0 : ℝ) (1 / 2),
        let KA := ⌈Real.logb 2 (2 * c₁A / tol) / 1⌉₊
        let mA := fun ℓ ↦
          max t₀ (Nat.clog 2 (QMC.mlqmcOptimalSampleCount (KA + 1) R (tol ^ 2) lam VQA CostA ℓ))
        QMC.mlqmcTotalCost (KA + 1) R (fun ℓ ↦ 2 ^ (mA ℓ)) CostA ≤ C₀ * tol ^ (-3 / 2 : ℝ))) := by
  intro lam t₀
  have hε1 : ε < 1 := by linarith
  have hAU : QMC.IsMLQMCAssumptions 1 2 ((3 : ℕ) : ℝ) (2 - ε) c₁U c₂U c₃U _ VQU CostU :=
    isMLQMCAssumptions_slitUniform (d := 3) (by norm_num) hε0 hε1 hc₁U hc₂U hc₃U hBU hVU hCU
  have hAA : QMC.IsMLQMCAssumptions 1 2 (((3 : ℕ) : ℝ) / 2) (2 - ε) c₁A c₂A c₃A _ VQA CostA :=
    isMLQMCAssumptions_slitAdaptive (d := 3) (by norm_num) hε0 hε1 hc₁A hc₂A hc₃A hBA hVA
      (fun ℓ ↦ by simpa using hCA ℓ)
  have hU_gen := rpdeGeneralMLQMCEstimator_complexity_and_mse (P := P) QU uU qTU hAU hR
  have hA_gen := rpdeGeneralMLQMCEstimator_complexity_and_mse (P := P) QA uA qTA hAA hR
  have hd3 := slitTable1_dD_mlqmc_complexity_and_mse (P := P) (d := 3) le_rfl hs QU uU qTU QA uA qTA
    hε0 hε23 hc₁U hc₂U hc₃U hc₁A hc₂A hc₃A hBU hVU hCU hBA hVA (fun ℓ ↦ by simpa using hCA ℓ) hR
  refine ⟨⟨hU_gen.1, ?_, ?_⟩, ⟨hA_gen.1, ?_, ?_⟩⟩
  · simpa using hd3.1.2.2.1
  · simpa using hd3.1.2.2.2
  · simpa using hd3.2.2.2.1
  · simpa using hd3.2.2.2.2

end SlitComplexityRates

end Papers.arxiv_2508_02925
