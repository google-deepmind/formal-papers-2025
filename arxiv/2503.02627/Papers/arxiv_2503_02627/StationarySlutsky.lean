module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gabriel Mastrilli, "Asymptotic fluctuations
   of smooth linear statistics of independently perturbed lattices", arXiv:2503.02627,
   https://arxiv.org/abs/2503.02627. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_02627.StationaryCoupling

import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.Probability.Moments.Variance
import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

/-!
# Stationary Slutsky Transfer and Degenerate-Perturbation Counterexample

Formalizes the Slutsky transfer theorems passing limit distributions from the non-stationary
linear statistic $T_r^0$ to the stationary linear statistic $T_r^1$ under general $L^2$
negligibility, standard-deviation normalization, and $1$-dimensional $\alpha$-stable scaling, as
well as the counterexample (`README.md`) showing that non-degeneracy of the perturbation law is
essential in Lemma 5.2, from Gabriel Mastrilli, *Asymptotic fluctuations
of smooth linear statistics of independently perturbed lattices*, `arXiv:2503.02627v1`, under
standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_02627.tendstoInDistribution_stat_of_L2_diff_zero`: general Slutsky transfer
  from $T_r^0$ to $T_r^1$ when $a_i^2 \mathbb{E}[(T_{r_i}^0 - T_{r_i}^1)^2] \to 0$.
- `Papers.arxiv_2503_02627.tendstoInDistribution_stat_of_var_norm`: Slutsky transfer under
  standard-deviation normalization $\mathrm{Var}[T_r^0]^{-1/2} (T_r^i - b_r)$.
- `Papers.arxiv_2503_02627.tendstoInDistribution_stat_of_rpow_norm`: $1$-dimensional Slutsky
  transfer on `EuclideanSpace ℝ (Fin 1)` under $r^{(\alpha - 1)/\alpha}$ scaling.
- `Papers.arxiv_2503_02627.tendstoInDistribution_stat1D_of_rpow_norm`: $1$-dimensional Slutsky
  transfer from `nonStatLinearStat1D` to `statLinearStat1D`.
- `Papers.arxiv_2503_02627.not_lemma_diff_non_stat_stat_of_const`: counterexample
  (`README.md` `## Formalization Notes`) for constant perturbations $\xi_x \equiv 0$.

## Source correspondence

- `main.tex`:
  - Section 5, Theorem 5.1:
    `tendstoInDistribution_stat_of_L2_diff_zero`, `tendstoInDistribution_stat_of_var_norm`,
    `tendstoInDistribution_stat_of_rpow_norm`, `tendstoInDistribution_stat1D_of_rpow_norm`.
- `Papers/arxiv_2503_02627/README.md` (`## Formalization Notes`):
  `not_lemma_diff_non_stat_stat_of_const`.
-/

public section

namespace Papers.arxiv_2503_02627

open Asymptotics Complex Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal FourierTransform NNReal Real RealInnerProductSpace SchwartzMap Topology

/-! ### 1. Slutsky Transfer from Non-Stationary to Stationary Statistics -/

/-- General Slutsky transfer from $T_r^0$ to $T_r^1$: if the rescaled $L^2$ difference
$a_i^2 \mathbb{E}[(T_{r_i}^0 - T_{r_i}^1)^2] \to 0$ and $a_i (T_{r_i}^0 - b_i) \Rightarrow Z$,
then $a_i (T_{r_i}^1 - b_i) \Rightarrow Z$. -/
theorem tendstoInDistribution_stat_of_L2_diff_zero {d : ℕ} {ι Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ))
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU_meas : AEMeasurable U P) (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P)
    {r a b : ι → ℝ} {Z : Ω' → ℝ}
    (h_int : ∀ᶠ i in l,
      Integrable (fun ω ↦ (nonStatLinearStat f ξ (r i) ω - statLinearStat f ξ U (r i) ω) ^ 2) P)
    (h_L2 : Tendsto (fun i ↦ a i ^ 2 *
      ∫ ω, (nonStatLinearStat f ξ (r i) ω - statLinearStat f ξ U (r i) ω) ^ 2 ∂P) l (𝓝 0))
    (h_dist : TendstoInDistribution (fun i ω ↦ a i * (nonStatLinearStat f ξ (r i) ω - b i))
      l Z (fun _ ↦ P) P') :
    TendstoInDistribution (fun i ω ↦ a i * (statLinearStat f ξ U (r i) ω - b i))
      l Z (fun _ ↦ P) P' := by
  let X : ι → Ω → ℝ := fun i ω ↦ a i * (nonStatLinearStat f ξ (r i) ω - b i)
  let Y : ι → Ω → ℝ := fun i ω ↦ a i * (statLinearStat f ξ U (r i) ω - b i)
  have hY_meas : ∀ i, AEMeasurable (Y i) P := fun i ↦
    ((aemeasurable_statLinearStat f hξ_id hU_meas hU_indep (r i)).sub_const (b i)).const_mul (a i)
  have hX₀_meas : ∀ i, AEMeasurable (nonStatLinearStat f ξ (r i)) P := fun i ↦ by
    have hstat0 : statLinearStat f ξ (fun _ ↦ (0 : EuclideanSpace ℝ (Fin d))) (r i) =
        nonStatLinearStat f ξ (r i) := by
      ext ω; simp [statLinearStat_def, nonStatLinearStat_def]
    rw [← hstat0]
    exact aemeasurable_statLinearStat f hξ_id aemeasurable_const (indepFun_const_left _ _) (r i)
  have hdiff_asm : ∀ i, AEStronglyMeasurable
      (fun ω ↦ -a i * (nonStatLinearStat f ξ (r i) ω - statLinearStat f ξ U (r i) ω)) P :=
    fun i ↦ (((hX₀_meas i).sub
      (aemeasurable_statLinearStat f hξ_id hU_meas hU_indep (r i))).const_mul
      (-a i)).aestronglyMeasurable
  have hYX_meas : TendstoInMeasure P (Y - X) l 0 := by
    refine tendstoInMeasure_of_tendsto_eLpNorm (p := 2) (by norm_num : (2 : ℝ≥0∞) ≠ 0) ?_
    have hsqrt : Tendsto (fun i ↦ Real.sqrt (a i ^ 2 *
        ∫ ω, (nonStatLinearStat f ξ (r i) ω - statLinearStat f ξ U (r i) ω) ^ 2 ∂P))
        l (𝓝 0) := by
      simpa only [Function.comp_def, Real.sqrt_zero] using
        (Real.continuous_sqrt.tendsto 0).comp h_L2
    have hrhs : Tendsto (fun i ↦
        ENNReal.ofReal (Real.sqrt (a i ^ 2 *
          ∫ ω, (nonStatLinearStat f ξ (r i) ω - statLinearStat f ξ U (r i) ω) ^ 2 ∂P)))
        l (𝓝 0) := by
      simpa only [Function.comp_def, ENNReal.ofReal_zero] using
        (ENNReal.continuous_ofReal.tendsto 0).comp hsqrt
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hrhs
      (Filter.Eventually.of_forall fun _ ↦ bot_le) ?_
    filter_upwards [h_int] with i hi
    rw [sub_zero]
    change eLpNorm (fun ω ↦ Y i ω - X i ω) 2 P ≤ _
    have hdiff_eq : (fun ω ↦ Y i ω - X i ω) =
        fun ω ↦ -a i * (nonStatLinearStat f ξ (r i) ω - statLinearStat f ξ U (r i) ω) :=
      funext fun ω ↦ by dsimp only [X, Y]; ring
    rw [hdiff_eq]
    have hsq_eq : ∀ ω, ‖-a i * (nonStatLinearStat f ξ (r i) ω -
        statLinearStat f ξ U (r i) ω)‖ₑ ^ (2 : ℝ) =
        ENNReal.ofReal (a i ^ 2 *
          (nonStatLinearStat f ξ (r i) ω - statLinearStat f ξ U (r i) ω) ^ 2) := fun ω ↦ by
      rw [Real.eNorm_eq_ofReal_abs,
        ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) zero_le_two, Real.rpow_two, sq_abs]
      congr 1; ring
    rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal (by norm_num : (2 : ℝ≥0∞) ≠ 0) (by norm_num)
      (hdiff_asm i)]
    simp only [ENNReal.toReal_ofNat, one_div]
    simp_rw [hsq_eq]
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.const_mul (a i ^ 2))
      (Filter.Eventually.of_forall fun _ ↦ mul_nonneg (sq_nonneg _) (sq_nonneg _)),
      integral_const_mul, ENNReal.ofReal_rpow_of_nonneg
        (mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) (by norm_num),
      Real.sqrt_eq_rpow, one_div]
  exact tendstoInDistribution_of_tendstoInMeasure_sub Y Z h_dist hYX_meas hY_meas

/-- Slutsky transfer from $T_r^0$ to $T_r^1$ under standard-deviation normalization
$\mathrm{Var}[T_r^0]^{-1/2} (T_r^i - b_r)$ (covering both $r \to \infty$ and diverging
subsequences). -/
theorem tendstoInDistribution_stat_of_var_norm {d : ℕ} (hd : 1 ≤ d) {ι Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    {l : Filter ι} [l.IsCountablyGenerated]
    (f : 𝓢(EuclideanSpace ℝ (Fin d), ℝ)) (hf : ∃ x₀, f x₀ ≠ 0)
    {ξ : (Fin d → ℤ) → Ω → EuclideanSpace ℝ (Fin d)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    (hξ_nonconst : ¬ ∃ c : EuclideanSpace ℝ (Fin d), ∀ᵐ ω ∂P, ξ 0 ω = c)
    {U : Ω → EuclideanSpace ℝ (Fin d)}
    (hU_meas : AEMeasurable U P) (hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P)
    (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P)
    {r b : ι → ℝ} (hr_top : Tendsto r l atTop) {Z : Ω' → ℝ}
    (h_dist : TendstoInDistribution
      (fun i ω ↦ (Real.sqrt (variance (nonStatLinearStat f ξ (r i)) P))⁻¹ *
        (nonStatLinearStat f ξ (r i) ω - b i))
      l Z (fun _ ↦ P) P') :
    TendstoInDistribution
      (fun i ω ↦ (Real.sqrt (variance (nonStatLinearStat f ξ (r i)) P))⁻¹ *
        (statLinearStat f ξ U (r i) ω - b i))
      l Z (fun _ ↦ P) P' := by
  rcases integral_sq_sub_nonStat_stat_le f hξ_indep hξ_id zero_lt_one with ⟨_, _, hsq_ub⟩
  have h_int : ∀ᶠ i in l,
      Integrable (fun ω ↦ (nonStatLinearStat f ξ (r i) ω - statLinearStat f ξ U (r i) ω) ^ 2) P :=
    (hr_top.eventually (eventually_ge_atTop (1 : ℝ))).mono fun i hi ↦
      (hsq_ub hU_meas hU_int hU_indep hi).1
  have h_L2 : Tendsto (fun i ↦
      ((Real.sqrt (variance (nonStatLinearStat f ξ (r i)) P))⁻¹) ^ 2 *
        ∫ ω, (nonStatLinearStat f ξ (r i) ω - statLinearStat f ξ U (r i) ω) ^ 2 ∂P) l (𝓝 0) := by
    have hdiff := (lemma_diff_non_stat_stat hd f hf hξ_indep hξ_id hξ_nonconst hU_meas hU_int
      hU_indep).comp hr_top
    refine hdiff.congr fun i ↦ ?_
    dsimp only [Function.comp_apply]
    rw [inv_pow, Real.sq_sqrt (variance_nonneg _ _), div_eq_inv_mul]
  exact tendstoInDistribution_stat_of_L2_diff_zero f hξ_id hU_meas hU_indep h_int h_L2 h_dist

/-- Slutsky transfer from $T_r^0$ to $T_r^1$ on `EuclideanSpace ℝ (Fin 1)` under the
$\alpha$-stable scaling $r^{(\alpha - 1)/\alpha}$ ($\alpha \in (1, 2]$). -/
theorem tendstoInDistribution_stat_of_rpow_norm {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ))
    {ξ : (Fin 1 → ℤ) → Ω → EuclideanSpace ℝ (Fin 1)}
    (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P)
    {α c : ℝ} (hα : α ∈ Ioc 1 2) (hc : 0 < c)
    (hφ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ 0) P) α (fun _ ↦ c))
    {U : Ω → EuclideanSpace ℝ (Fin 1)}
    (hU_meas : AEMeasurable U P) (hU_int : Integrable (fun ω ↦ ‖U ω‖ ^ 2) P)
    (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P)
    {b : ℝ → ℝ} {Z : Ω' → ℝ}
    (h_dist : TendstoInDistribution
      (fun r ω ↦ r ^ ((α - 1) / α) * (nonStatLinearStat f ξ r ω - b r))
      atTop Z (fun _ ↦ P) P') :
    TendstoInDistribution
      (fun r ω ↦ r ^ ((α - 1) / α) * (statLinearStat f ξ U r ω - b r))
      atTop Z (fun _ ↦ P) P' := by
  have hα_pos : 0 < α := zero_lt_one.trans hα.1
  rcases integral_sq_sub_nonStat_stat_le f hξ_indep hξ_id zero_lt_one with ⟨_, _, hsq_ub⟩
  rcases sq_diff_nonStatLinearStat_statLinearStat_le_of_hasCharFunRadialAsymptotic_const f
    hξ_indep hξ_id hα_pos hc hφ hU_meas hU_int hU_indep with ⟨C, hC0, hC⟩
  have h_int : ∀ᶠ r : ℝ in atTop,
      Integrable (fun ω ↦ (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2) P :=
    (eventually_ge_atTop (1 : ℝ)).mono fun r hr ↦ (hsq_ub hU_meas hU_int hU_indep hr).1
  have hexp_pos : 0 < (α ^ 2 - α + 2) / α := div_pos (by nlinarith) hα_pos
  have h_L2 : Tendsto (fun r : ℝ ↦ (r ^ ((α - 1) / α)) ^ 2 *
      ∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ U r ω) ^ 2 ∂P) atTop (𝓝 0) := by
    refine squeeze_zero' (Filter.Eventually.of_forall fun r ↦
        mul_nonneg (sq_nonneg _) (integral_nonneg fun _ ↦ sq_nonneg _)) ?_
      (by simpa using (tendsto_rpow_neg_atTop hexp_pos).const_mul C)
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with r hr1
    have hr : 0 < r := zero_lt_one.trans_le hr1
    refine (mul_le_mul_of_nonneg_left (hC hr1) (sq_nonneg _)).trans_eq ?_
    rw [← Real.rpow_natCast (r ^ ((α - 1) / α)) 2, ← Real.rpow_mul hr.le, mul_comm C,
      ← mul_assoc, ← Real.rpow_add hr, mul_comm _ C]
    congr 2; push_cast; field_simp [hα_pos.ne']; ring
  exact tendstoInDistribution_stat_of_L2_diff_zero f hξ_id hU_meas hU_indep h_int h_L2 h_dist

/-- One-dimensional Slutsky transfer from `nonStatLinearStat1D` to `statLinearStat1D` under the
$\alpha$-stable scaling $r^{(\alpha - 1)/\alpha}$ ($\alpha \in (1, 2]$). -/
theorem tendstoInDistribution_stat1D_of_rpow_norm {Ω Ω' : Type*}
    [MeasurableSpace Ω] [MeasurableSpace Ω']
    {P : Measure Ω} [IsProbabilityMeasure P] {P' : Measure Ω'} [IsProbabilityMeasure P']
    (f : 𝓢(ℝ, ℝ))
    {ξ : ℤ → Ω → ℝ} (hξ_indep : iIndepFun ξ P) (hξ_id : ∀ x : ℤ, IdentDistrib (ξ x) (ξ 0) P P)
    {α c : ℝ} (hα : α ∈ Ioc 1 2) (hc : 0 < c)
    (hφ : HasCharFun1DAsymptotic (perturbationCharFun1D (ξ 0) P) α c)
    {U : Ω → ℝ} (hU_meas : AEMeasurable U P) (hU_int : Integrable (fun ω ↦ U ω ^ 2) P)
    (hU_indep : IndepFun U (fun ω x ↦ ξ x ω) P)
    {b : ℝ → ℝ} {Z : Ω' → ℝ}
    (h_dist : TendstoInDistribution
      (fun r ω ↦ r ^ ((α - 1) / α) * (nonStatLinearStat1D f ξ r ω - b r))
      atTop Z (fun _ ↦ P) P') :
    TendstoInDistribution
      (fun r ω ↦ r ^ ((α - 1) / α) * (statLinearStat1D f ξ U r ω - b r))
      atTop Z (fun _ ↦ P) P' := by
  let f₁ : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ) := schwartzOneEquiv.symm f
  let ξ₁ : (Fin 1 → ℤ) → Ω → EuclideanSpace ℝ (Fin 1) :=
    fun x ω ↦ euclideanOneEquiv.symm (ξ (x 0) ω)
  let U₁ : Ω → EuclideanSpace ℝ (Fin 1) := fun ω ↦ euclideanOneEquiv.symm (U ω)
  have hξ₁_indep : iIndepFun ξ₁ P :=
    (hξ_indep.precomp (g := fun x : Fin 1 → ℤ ↦ x 0) (fun x y (h : x 0 = y 0) ↦ funext fun i ↦ by
      have hi : i = 0 := Subsingleton.elim i 0; rw [hi, h])).comp
      (fun _ t ↦ euclideanOneEquiv.symm t) fun _ ↦ euclideanOneEquiv.symm.continuous.measurable
  have hξ₁_id : ∀ x, IdentDistrib (ξ₁ x) (ξ₁ 0) P P := fun x ↦
    (hξ_id (x 0)).comp euclideanOneEquiv.symm.continuous.measurable
  have hφ₁ : HasCharFunRadialAsymptotic (perturbationCharFun (ξ₁ 0) P) α (fun _ ↦ c) := by
    have hcoord : (fun ω ↦ ξ₁ 0 ω 0) = ξ 0 := funext fun ω ↦ by
      dsimp only [ξ₁]; rw [euclideanOneEquiv_symm_apply]; rfl
    exact hasCharFun1DAsymptotic_coord_iff_radial.mp (by rwa [hcoord])
  have hU₁_meas : AEMeasurable U₁ P :=
    euclideanOneEquiv.symm.continuous.measurable.comp_aemeasurable hU_meas
  have hU₁_int : Integrable (fun ω ↦ ‖U₁ ω‖ ^ 2) P :=
    hU_int.congr (Filter.Eventually.of_forall fun ω ↦ by
      dsimp only [U₁]; rw [euclideanOneEquiv.symm.norm_map, Real.norm_eq_abs, sq_abs])
  have hU₁_indep : IndepFun U₁ (fun ω x ↦ ξ₁ x ω) P := by
    let ψ : (ℤ → ℝ) → ((Fin 1 → ℤ) → EuclideanSpace ℝ (Fin 1)) :=
      fun η x ↦ euclideanOneEquiv.symm (η (x 0))
    have hψ_m : Measurable ψ := Measurable.of_eval fun x ↦
      euclideanOneEquiv.symm.continuous.measurable.comp (measurable_pi_apply (x 0))
    exact hU_indep.comp euclideanOneEquiv.symm.continuous.measurable hψ_m
  have hstat0 : ∀ r ω, nonStatLinearStat f₁ ξ₁ r ω = nonStatLinearStat1D f ξ r ω := fun r ω ↦ by
    have h := nonStatLinearStat_dim_one_eq f₁ ξ₁ r ω
    simpa [f₁, ξ₁, euclideanOneEquiv_symm_apply] using h
  have hstat1 : ∀ r ω, statLinearStat f₁ ξ₁ U₁ r ω = statLinearStat1D f ξ U r ω := fun r ω ↦ by
    have h := statLinearStat_dim_one_eq f₁ ξ₁ U₁ r ω
    simpa [f₁, ξ₁, U₁, euclideanOneEquiv_symm_apply] using h
  have hdist₁ : TendstoInDistribution
      (fun r ω ↦ r ^ ((α - 1) / α) * (nonStatLinearStat f₁ ξ₁ r ω - b r))
      atTop Z (fun _ ↦ P) P' :=
    h_dist.congr (fun r ↦ Filter.Eventually.of_forall fun ω ↦ by dsimp only; rw [hstat0])
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact (tendstoInDistribution_stat_of_rpow_norm f₁ hξ₁_indep hξ₁_id hα hc hφ₁ hU₁_meas hU₁_int
    hU₁_indep hdist₁).congr (fun r ↦ Filter.Eventually.of_forall fun ω ↦ by
      dsimp only; rw [hstat1])
    (Filter.Eventually.of_forall fun _ ↦ rfl)

/-! ### 2. Counterexample for Degenerate Perturbations (`README.md`) -/

/-- Counterexample showing the stationary-to-non-stationary coupling lemma fails without a
non-degeneracy assumption on the
perturbation distribution (`README.md` `## Formalization Notes`): when $\xi_x \equiv 0$, $d = 1$,
and $f(x) = e^{-\pi \|x\|^2}$, we have $\mathrm{Var}[T_r^0] = 0$ and
$\mathbb{E}[(T_r^0 - T_r^1)^2] > 0$ for every $r > 0$, so
$\mathbb{E}[(T_r^0 - T_r^1)^2] \neq o(\mathrm{Var}[T_r^0])$. -/
theorem not_lemma_diff_non_stat_stat_of_const :
    ∃ (f : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ)), (∃ x₀, f x₀ ≠ 0) ∧
      ∃ (ξ : (Fin 1 → ℤ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)),
        iIndepFun ξ (uniformUnitCubeMeasure 1) ∧
        (∀ x, IdentDistrib (ξ x) (ξ 0)
          (uniformUnitCubeMeasure 1) (uniformUnitCubeMeasure 1)) ∧
        HasLaw (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
          (uniformUnitCubeMeasure 1) (uniformUnitCubeMeasure 1) ∧
        IndepFun (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
          (fun ω x ↦ ξ x ω) (uniformUnitCubeMeasure 1) ∧
        (∀ r > 0, variance (nonStatLinearStat f ξ r) (uniformUnitCubeMeasure 1) = 0 ∧
          0 < ∫ ω, (nonStatLinearStat f ξ r ω -
            statLinearStat f ξ id r ω) ^ 2 ∂(uniformUnitCubeMeasure 1)) ∧
        ¬ (fun r : ℝ ↦ ∫ ω, (nonStatLinearStat f ξ r ω -
            statLinearStat f ξ id r ω) ^ 2 ∂(uniformUnitCubeMeasure 1)) =o[atTop]
          (fun r : ℝ ↦ variance (nonStatLinearStat f ξ r) (uniformUnitCubeMeasure 1)) := by
  let P : Measure (EuclideanSpace ℝ (Fin 1)) := uniformUnitCubeMeasure 1
  let g : 𝓢(EuclideanSpace ℝ (Fin 1), ℂ) :=
    SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin 1)) (b := (Real.pi : ℂ))
      (by simp [Real.pi_pos])
  let f : 𝓢(EuclideanSpace ℝ (Fin 1), ℝ) := SchwartzMap.postcompCLM (𝕜 := ℝ) Complex.reCLM g
  have hf_apply : ∀ x : EuclideanSpace ℝ (Fin 1),
      f x = Real.exp (-Real.pi * ‖x‖ ^ 2) := fun x ↦ by
    dsimp only [f, g]
    rw [SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply, Complex.reCLM_apply]
    rw [show -(Real.pi : ℂ) * (‖x‖ : ℂ) ^ 2 =
        ((-Real.pi * ‖x‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
      ← Complex.ofReal_exp, Complex.ofReal_re]
  have hf_ne : ∃ x₀, f x₀ ≠ 0 := ⟨0, by rw [hf_apply]; simp⟩
  let ξ : (Fin 1 → ℤ) → EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1) := fun _ _ ↦ 0
  have hξ_indep : iIndepFun ξ P := by
    rw [iIndepFun_iff]
    intro S s hs
    have h01 : ∀ i ∈ S, s i = ∅ ∨ s i = Set.univ := fun i hi ↦ by
      rcases hs i hi with ⟨t, _, ht⟩
      rw [← ht]
      by_cases h0 : (0 : EuclideanSpace ℝ (Fin 1)) ∈ t <;> simp [ξ, h0]
    by_cases hempty : ∃ i ∈ S, s i = ∅
    · rcases hempty with ⟨i₀, hi₀, hs₀⟩
      have hinter : (⋂ i ∈ S, s i) = ∅ := Set.eq_empty_iff_forall_notMem.mpr fun ω hω ↦ by
        have hmem := Set.mem_iInter₂.mp hω i₀ hi₀
        rw [hs₀] at hmem; exact hmem
      rw [hinter, measure_empty, Finset.prod_eq_zero hi₀ (by rw [hs₀, measure_empty])]
    · push Not at hempty
      have huniv : ∀ i ∈ S, s i = Set.univ :=
        fun i hi ↦ (h01 i hi).resolve_left (hempty i hi).ne_empty
      have hinter : (⋂ i ∈ S, s i) = Set.univ :=
        Set.eq_univ_iff_forall.mpr fun ω ↦ Set.mem_iInter₂.mpr fun i hi ↦ by
          rw [huniv i hi]; exact Set.mem_univ ω
      rw [hinter, measure_univ, Finset.prod_congr rfl fun i hi ↦ by rw [huniv i hi, measure_univ],
        Finset.prod_const_one]
  have hξ_id : ∀ x, IdentDistrib (ξ x) (ξ 0) P P :=
    fun _ ↦ IdentDistrib.refl measurable_const.aemeasurable
  have hU_law : HasLaw (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)) P P :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hU_indep : IndepFun (id : EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1))
      (fun ω x ↦ ξ x ω) P :=
    indepFun_const_right id (fun _ : Fin 1 → ℤ ↦ (0 : EuclideanSpace ℝ (Fin 1)))
  have hF_eval : ∀ k : EuclideanSpace ℝ (Fin 1),
      fourierPaperReal f k = ((Real.exp (-Real.pi * (k 0) ^ 2) : ℝ) : ℂ) := fun k ↦ by
    have hf_coe : (fun x : EuclideanSpace ℝ (Fin 1) ↦ (f x : ℂ)) =
        (g : EuclideanSpace ℝ (Fin 1) → ℂ) := by
      ext x
      rw [hf_apply, SchwartzMap.gaussian_apply, Complex.ofReal_exp]
      congr 1; push_cast; ring
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hnorm : ‖k‖ ^ 2 = (k 0) ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_one, Real.norm_eq_abs, sq_abs]
    rw [fourierPaperReal_def, fourierPaper_eq_fourierInv, hf_coe, ← SchwartzMap.fourierInv_coe,
      SchwartzMap.fourierInv_gaussian (V := EuclideanSpace ℝ (Fin 1)) (b := (Real.pi : ℂ))
        (by simp [Real.pi_pos]) k,
      finrank_euclideanSpace, Fintype.card_fin, Nat.cast_one, div_self hpi, Complex.one_cpow,
      one_mul, Complex.ofReal_exp]
    congr 1
    rw [show (‖k‖ : ℂ) ^ 2 = ((k 0 ^ 2 : ℝ) : ℂ) by exact_mod_cast hnorm]
    push_cast; field_simp [hpi]
  have hpoint : ∀ r > 0, variance (nonStatLinearStat f ξ r) P = 0 ∧
      0 < ∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ id r ω) ^ 2 ∂P := by
    intro r hr
    have hconst : nonStatLinearStat f ξ r =
        fun _ ↦ ∑' x : Fin 1 → ℤ, f (r⁻¹ • intLatticeVec x) := by
      ext ω; simp [nonStatLinearStat_def, ξ]
    have hvar0 : variance (nonStatLinearStat f ξ r) P = 0 := by
      rw [hconst, variance_eq_integral aemeasurable_const, integral_const, probReal_univ,
        one_smul]
      simp
    refine ⟨hvar0, ?_⟩
    have hmean0_c := integral_nonStatLinearStat_shiftSchwartz_complex f hξ_indep hξ_id hr 0
    have hsh0 : shiftSchwartz f (r⁻¹ • (0 : EuclideanSpace ℝ (Fin 1))) = f := by
      ext x; simp [shiftSchwartz_apply]
    rw [hsh0] at hmean0_c
    have hφ0 : ∀ y, perturbationCharFun (ξ 0) P y = 1 := fun y ↦ by
      simp [perturbationCharFun_def, ξ]
    have hmean0 : (∫ ω, nonStatLinearStat f ξ r ω ∂P) =
        r * ∑' x : Fin 1 → ℤ, Real.exp (-Real.pi * (r * (x 0 : ℝ)) ^ 2) := by
      apply Complex.ofReal_injective
      rw [hmean0_c, pow_one, Complex.ofReal_mul]
      congr 1
      have hterm : ∀ x : Fin 1 → ℤ,
          Complex.exp (2 * Real.pi * Complex.I * ⟪(0 : EuclideanSpace ℝ (Fin 1)),
            intLatticeVec x⟫) *
          starRingEnd ℂ (fourierPaperReal f (r • intLatticeVec x)) *
          perturbationCharFun (ξ 0) P (intLatticeVec x) =
          ((Real.exp (-Real.pi * (r * (x 0 : ℝ)) ^ 2) : ℝ) : ℂ) := fun x ↦ by
        rw [inner_zero_left, Complex.ofReal_zero, mul_zero, Complex.exp_zero, one_mul, hφ0,
          mul_one, hF_eval, Complex.conj_ofReal]
        simp [intLatticeVec_apply]
      simp_rw [hterm, Complex.ofReal_tsum]
    have hmean1 : (∫ ω, statLinearStat f ξ id r ω ∂P) = r := by
      have h1 := lemma_exp_exp_stat f hξ_indep hξ_id hU_law hU_indep hr
      have hint_f : ∫ x : EuclideanSpace ℝ (Fin 1), f x = 1 := by
        apply Complex.ofReal_injective
        rw [← integral_complex_ofReal, ← fourierPaperReal_zero, hF_eval 0]; simp
      rw [h1, pow_one, hint_f, mul_one]
    have hsum_exp : Summable (fun x : Fin 1 → ℤ ↦ Real.exp (-Real.pi * (r * (x 0 : ℝ)) ^ 2)) := by
      have h1 : Summable (fun x : Fin 1 → ℤ ↦ ‖fourierPaperReal f (r • intLatticeVec x)‖) := by
        rcases lemma_tail_of_norm_le_one (le_refl 1) (fun _ : Fin 1 ↦ f) zero_lt_one with
          ⟨_, _, ht⟩
        have hnz := (ht hr (φ := fun _ ↦ 1) (fun _ ↦ by simp)).1
        have hnz' : Summable (fun x : {x : Fin 1 → ℤ // x ≠ 0} ↦
            ‖fourierPaperReal f (r • intLatticeVec x.1)‖) := by
          have heq : ∀ x : {x : Fin 1 → ℤ // x ≠ 0},
              ‖iteratedConv 1 (fun _ y ↦
                starRingEnd ℂ (fourierPaperReal (dilateSchwartz f hr.ne') y) * 1)
                (intLatticeVec x.1)‖ =
                r * ‖fourierPaperReal f (r • intLatticeVec x.1)‖ := fun x ↦ by
            rw [iteratedConv_one, mul_one, RCLike.norm_conj, fourierPaperReal_dilateSchwartz f hr,
              pow_one, norm_mul, Complex.norm_real, Real.norm_of_nonneg hr.le]
          exact ((hnz.congr heq).mul_left r⁻¹).congr fun x ↦ by
            rw [← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
        have hind : Summable (({0} : Set (Fin 1 → ℤ))ᶜ.indicator fun x ↦
            ‖fourierPaperReal f (r • intLatticeVec x)‖) :=
          summable_subtype_iff_indicator.mp hnz'
        exact (hind.add (hasSum_ite_eq (0 : Fin 1 → ℤ)
            ‖fourierPaperReal f (r • intLatticeVec 0)‖).summable).congr fun x ↦ by
          by_cases hx : x = 0 <;> simp [Set.indicator, hx]
      exact h1.congr fun x ↦ by
        rw [hF_eval, Complex.norm_real, Real.norm_of_nonneg (Real.exp_pos _).le]
        simp [intLatticeVec_apply]
    have hmean_gt : r < ∫ ω, nonStatLinearStat f ξ r ω ∂P := by
      rw [hmean0]
      let e₁ : Fin 1 → ℤ := fun _ ↦ 1
      have hne : (0 : Fin 1 → ℤ) ≠ e₁ := fun h ↦ by
        have := congrFun h 0; norm_num [e₁] at this
      have hpair_le : Real.exp (-Real.pi * (r * ((0 : Fin 1 → ℤ) 0 : ℝ)) ^ 2) +
          Real.exp (-Real.pi * (r * (e₁ 0 : ℝ)) ^ 2) ≤
          ∑' x : Fin 1 → ℤ, Real.exp (-Real.pi * (r * (x 0 : ℝ)) ^ 2) := by
        have hfs := hsum_exp.sum_le_tsum ({0, e₁} : Finset (Fin 1 → ℤ))
          (fun _ _ ↦ (Real.exp_pos _).le)
        rwa [Finset.sum_pair hne] at hfs
      have hexp0 : Real.exp (-Real.pi * (r * ((0 : Fin 1 → ℤ) 0 : ℝ)) ^ 2) = 1 := by simp
      have hexp1 : 0 < Real.exp (-Real.pi * (r * (e₁ 0 : ℝ)) ^ 2) := Real.exp_pos _
      nlinarith
    have hint0 : Integrable (nonStatLinearStat f ξ r) P := by
      simpa using integrable_pow_nonStatLinearStat f hξ_indep hξ_id hr 1
    have hint1 : Integrable (statLinearStat f ξ id r) P := by
      simpa using integrable_pow_statLinearStat f hξ_indep hξ_id hU_law hU_indep hr 1
    have hdiff_mem2 :
        MemLp (fun ω ↦ nonStatLinearStat f ξ r ω - statLinearStat f ξ id r ω) 2 P := by
      have h0 : MemLp (nonStatLinearStat f ξ r) 2 P :=
        (memLp_two_iff_integrable_sq hint0.aestronglyMeasurable).mpr
          (integrable_pow_nonStatLinearStat f hξ_indep hξ_id hr 2)
      have h1 : MemLp (statLinearStat f ξ id r) 2 P :=
        (memLp_two_iff_integrable_sq hint1.aestronglyMeasurable).mpr
          (integrable_pow_statLinearStat f hξ_indep hξ_id hU_law hU_indep hr 2)
      exact h0.sub h1
    have hvar_sub := variance_eq_sub hdiff_mem2
    have hvar_nn :
        0 ≤ variance (fun ω ↦ nonStatLinearStat f ξ r ω - statLinearStat f ξ id r ω) P :=
      variance_nonneg _ _
    have hmean_diff : 0 < ∫ ω, (nonStatLinearStat f ξ r ω - statLinearStat f ξ id r ω) ∂P := by
      rw [integral_sub hint0 hint1, hmean1]; linarith
    dsimp only [Pi.pow_apply] at hvar_sub
    nlinarith [sq_pos_of_pos hmean_diff]
  refine ⟨f, hf_ne, ξ, hξ_indep, hξ_id, hU_law, hU_indep, hpoint, fun hlo ↦ ?_⟩
  have h1 := (Asymptotics.isLittleO_iff.mp hlo) zero_lt_one
  rcases (Filter.eventually_atTop.mp h1) with ⟨R, hR⟩
  have hpos := hpoint (max R 1) (lt_of_lt_of_le zero_lt_one (le_max_right R 1))
  have hle := hR (max R 1) (le_max_left R 1)
  rw [hpos.1, norm_zero, mul_zero, Real.norm_of_nonneg hpos.2.le] at hle
  linarith [hpos.2]

end Papers.arxiv_2503_02627
